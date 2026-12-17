module
public meta import Lean
public meta import Smgmt.Solver

public meta section
/-!
# Time budget of one `smt` call, and heartbeat isolation

`smt.budget` is the wall-clock budget of one call of the tactic. Every phase draws on it: each
solver call is given `min (its own limit) (remaining budget)`, each reconstruction stage
`min smt.reconstructTimeout (remaining budget)`, normalisation and the mapping of instances back to
Lean stop at the deadline, and a phase is skipped once (almost) nothing is left. The tactic then
fails with a message saying so, and what the solver had answered.

The internal stages (`grind` replays, normalisation) are bounded by wall-clock time, not by
heartbeats; `withIsolatedHeartbeats` keeps the heartbeats they consume from counting against the
enclosing declaration's `maxHeartbeats` (Lean's heartbeat counter is per thread and monotone, and
`maxHeartbeats` is checked against it from the start of the declaration, so `withCurrHeartbeats`
alone only gives the stage a fresh limit: whatever the stage consumed would still be charged to the
declaration, which can then fail with "(deterministic) timeout" in a later, unrelated step).
-/
namespace Smgmt
open Lean

register_option smt.budget : Nat := {
  defValue := 0
  descr := "overall wall-clock budget (s) of one `smt` call, shared by all its phases (solver \
    calls, ground checks, re-asks, normalisation, mapping instances back, every reconstruction \
    stage, the normalised attempt). Phases are cut to the remaining budget and skipped when it is \
    exhausted; the tactic then fails. 0 = 2 × `smt.timeout` (20 s by default)"
}

/-- Below this many milliseconds of remaining budget, a phase is not started. -/
def minPhaseMs : Nat := 50

/-- The goal as the user stated it, at the tactic's entry: what a counterexample must refute
(`Smgmt/Counterexample.lean`). Its binders are introduced once, at the entry (`intros`), so that
they are locals of every preprocessed goal: `ctx` and then `intros` are the locals the claim
`¬ ∀ ctx, target` quantifies over (the target being `∀ intros, body`) — except the locals whose
value the problem has (`let`, and `have` of a value that is not a proof, `revealHaves`), which
stay `let`s with their values (`statement`). -/
structure CexOrigin where
  /-- the user's local context, as it was at the tactic's entry (before anything changed it:
  the values of `have`s revealed, `intros`) -/
  userLCtx : LocalContext
  userInsts : LocalInstances
  /-- the local context after `intros` (the user's locals, then the introduced ones) -/
  lctx : LocalContext
  insts : LocalInstances
  /-- the user's locals (not implementation details), in order -/
  ctx : Array FVarId
  /-- the user's target (before `intros`) -/
  target : Expr
  /-- the locals introduced from the target's binders, in order -/
  intros : Array FVarId
  /-- the target after `intros` -/
  body : Expr

/-- Whether the local `d` is a proof (its type a proposition): such a local is never made a `let`
(`revealHaves`). Decided at `.all` transparency, independently of the caller's: a proposition
behind an irreducible synonym is one too. (A wrong `false` only makes a proof a `let`, which is
safe; `true` means that the type is a proposition.) -/
def isProofLocal (d : LocalDecl) : MetaM Bool :=
  Meta.withTransparency .all (Meta.isProp d.type)

/-- The local context `lctx` (the current one) with every `have` of a value that is not a proof
made a `let`, and whether there were any. Lean 4.37's `have` (tactic and term) gives a local with
a *nondependent* value (`nondep := true`), which `LocalDecl.value?`, `isLet`, `zetaReduce`,
`isDefEq` and `mkForallFVars` treat as a local without a value by default; but the proof term
binds it by `have k := 7; …`, whose value the kernel substitutes (it does not distinguish `have`
from `let`). Unconditionally: the elaborator checked the value against the type, and whether a
check here succeeds must not decide what the claim of a counterexample says (a check of
`isDefEq (inferType v) type` at the caller's transparency failed for `have k : Nat := w7` with
`w7 : Word`, `Word := Nat`, under `with_reducible`; the local then stayed a `∀` of the claim, which
`k := 0` "refuted" although the goal `k = 7` is true). Were a value ever ill-typed, the kernel
rejects the claim built on it: then nothing is claimed. A `have h : P := pf` stays a hypothesis
`h : P` (`isProofLocal`): by proof irrelevance `∀ h : P, G` holds iff `G[pf/h]` does (`h` and
`pf` are definitionally equal, also in the values and types of later locals), so a refutation of
the one is one of the other; and the proof may not be known yet (`suffices h : P by smt`: a
metavariable) or be `sorry`. With `wellScopedOnly` (the problem, `revealHaveValues`), a value
that mentions a local not in `lctx` (Lean's `clear` leaves such values) stays hidden: the
problem cannot use it; the claim (`CexOrigin.statement`) then mentions that local, and there is no
claim. The rule for both the problem and the claim of a counterexample. -/
def revealHaves (lctx : LocalContext) (wellScopedOnly := false) : MetaM (LocalContext × Bool) := do
  let mut out := lctx
  let mut changed := false
  for d in lctx do
    if d.isImplementationDetail || !d.isNondep then continue
    let some v := d.value? (allowNondep := true) | continue
    if ← isProofLocal d then continue
    if wellScopedOnly && (v.find? fun e => e.isFVar && !lctx.contains e.fvarId!).isSome then continue
    out := out.modifyLocalDecl d.fvarId (·.setNondep false)
    changed := true
  return (out, changed)

/-- The user's goal as a closed proposition, the one statement that a counterexample refutes:
`∀ x₁ … xₙ, target` over the user's locals `ctx` in their context at the tactic's entry
(`userLCtx`), each local with a value (a `let`; a `have` of a value that is not a proof,
`revealHaves`) a `let` with that value, the others (a `have` of a proof among them) `∀`s.
(By default `mkForallFVars` makes every `have` a `∀`, and `∀ k, k = 7` is not the goal `k = 7` of
`have k : Nat := 7`.) One binder for each local of `ctx`, in order (unused `let`s too), so that
`checkStatement` can check this. The kernel-checked claim is `¬` this, verbatim (`Cex.Claim`): a
proof built for another statement (a value quantified over, a hypothesis dropped) is rejected by
the kernel. May contain free variables (implementation details) or metavariables: then there is
no claim. -/
def CexOrigin.statement (o : CexOrigin) : MetaM Expr :=
  Meta.withLCtx o.userLCtx o.userInsts do
    let (lctx, _) ← revealHaves o.userLCtx
    Meta.withLCtx lctx o.userInsts do
      instantiateMVars (← Meta.mkForallFVars (o.ctx.map mkFVar) (← instantiateMVars o.target)
        (usedLetOnly := false))

/-- The check, where the claim of a counterexample is formed (`Cex.Claim.ofOrigin`), that its
statement `s` (`statement`) quantifies over no local that has a value: `s` has one binder for
each local of `ctx`, in order, and that of a local with a value (`value? (allowNondep := true)`),
unless it is a proof (`isProofLocal`), is a `let`. Independent of how `statement` is built: a
local with a value that is a `∀` of the claim would make the claim one about every value of the
local, not the user's goal. `none` if it holds, otherwise why not. -/
def CexOrigin.checkStatement (o : CexOrigin) (s : Expr) : MetaM (Option MessageData) :=
  Meta.withLCtx o.userLCtx o.userInsts do
    let mut s := s
    for id in o.ctx do
      let some d := o.userLCtx.find? id | return some m!"a local of the goal is missing"
      let isLet ← match s with
        | .letE _ _ _ b _ => s := b; pure true
        | .forallE _ _ b _ => s := b; pure false
        | _ => return some m!"the statement does not bind `{d.userName}`"
      if !isLet && (d.value? (allowNondep := true)).isSome && !(← isProofLocal d) then
        return some m!"the statement quantifies over `{d.userName}`, which has a value"
    return none

/-- The time budget of one `smt` call. -/
structure Budget where
  /-- start (`IO.monoMsNow`) -/
  start : Nat
  /-- the budget in ms -/
  totalMs : Nat
  /-- set when a phase was skipped or cut short because the budget ran out -/
  exhaustedRef : IO.Ref Bool
  /-- end (`IO.monoMsNow`) of the time for reconstruction steps, if earlier than the deadline
  (`share`) -/
  replayEnd : Option Nat := none
  /-- `(w, start)`: reconstruction steps also end `w` ms after the first of them (whose time is
  recorded in `start`; `withReplayWindow`) -/
  replayWindow : Option (Nat × IO.Ref (Option Nat)) := none
  /-- answers of the solver in this call (`sat`/`unsat` only), by a key of the query: an attempt
  made again on the same problem (the deferred replay of the original problem, after the
  normalised one) does not ask the solver again -/
  answers : IO.Ref (Std.HashMap String ((SolverResult × String) × Nat))
  /-- `unknown` answers (also time-outs) of the solver in this call, with the time limit of the
  query (`cached` with `limitMs`): the same query again within at most that limit gets the same
  answer (`auto`'s instance route after the certificate route's `unknown`) -/
  unknowns : IO.Ref (Std.HashMap String (((SolverResult × String) × Nat) × Nat))
  /-- set when a deferred replay of an original answer succeeded after the speculative attempt on
  the normalised problem failed (`evalSmtCore`) -/
  originalWins : IO.Ref Bool
  /-- the budget and exhaustion flag before `capped` -/
  uncappedTotal : Option (Nat × IO.Ref Bool) := none
  /-- set (from `capped` on) when the cap or the replay window, not the whole budget, cut a phase
  short or skipped it: a speculative attempt that failed this way may succeed with more time -/
  cutRef : Option (IO.Ref Bool) := none
  /-- the cap of `capped` is firm: `unspeculative` keeps it (`auto`'s capped first attempt of the
  instance route, `smt.autoWholeFirst`) -/
  firmCap : Bool := false
  /-- set when the solver proved the goal (`unsat`) in this call (`smt.reconstruction auto`: the
  instances are tried only after an `unsat` whose proof could not be replayed) -/
  provedRef : IO.Ref Bool
  /-- set by `auto`'s proof route on a small problem: the instance route first (`evalSmtCore`) -/
  deferredRef : IO.Ref Bool
  /-- set by `auto`'s proof route after an `unsat` on a large problem: the instance route's
  whole-goal attempt first, capped (`evalSmtCore`) -/
  wholeFirstRef : IO.Ref Bool
  /-- set when the replay of a proof certificate failed in a way that does not depend on the
  certificate (a hypothesis without a bridge, a symbol or operator without a reading, a
  certificate above `smt.proofMaxSteps`): the later phases of this call skip the certificate
  (`auto`: the instance route next, without solving the larger problems first) -/
  proofDeadRef : IO.Ref (Option String)
  /-- the counterexample messages of this call's final `sat` answers, by problem (script):
  `auto`'s instance route comes back to the proof route's problem -/
  cexCache : IO.Ref (Std.HashMap String MessageData)
  /-- the last final `unknown` answer of this call: its failure message (as a string) and the
  search for a candidate counterexample, run only if the call fails with that message
  (`smt.counterexampleUnknownTimeout`) -/
  unknownRef : IO.Ref (Option (String × MetaM (Option MessageData)))
  /-- the goal as the user stated it (`evalSmtCore`), for counterexamples -/
  origin : Option CexOrigin := none
  /-- the user-given facts that a problem of this call could not use, with the reason (the
  first one), and those that a problem used: a failing call names the facts in the first and
  not in the second (`evalSmtCore`), whose warnings the restored states of its attempts drop -/
  unusedFacts : IO.Ref (Array (String × MessageData))
  usedFacts : IO.Ref (Std.HashSet String)

namespace Budget

/-- The budget of the current call: `smt.budget`, or `2 × smt.timeout` if that is 0. -/
def new (budgetS timeoutS : Nat) : IO Budget := do
  let s := if budgetS == 0 then 2 * timeoutS else budgetS
  return { start := ← IO.monoMsNow, totalMs := s * 1000, exhaustedRef := ← IO.mkRef false,
           answers := ← IO.mkRef {}, unknowns := ← IO.mkRef {}, originalWins := ← IO.mkRef false, provedRef := ← IO.mkRef false,
           deferredRef := ← IO.mkRef false, wholeFirstRef := ← IO.mkRef false,
           proofDeadRef := ← IO.mkRef none, cexCache := ← IO.mkRef {},
           unknownRef := ← IO.mkRef none, unusedFacts := ← IO.mkRef #[],
           usedFacts := ← IO.mkRef {} }

def deadline (b : Budget) : Nat := b.start + b.totalMs

def elapsedMs (b : Budget) : IO Nat := return (← IO.monoMsNow) - b.start

def remainingMs (b : Budget) : IO Nat := return b.deadline - (← IO.monoMsNow)

def markExhausted (b : Budget) : IO Unit := b.exhaustedRef.set true

def exhausted (b : Budget) : IO Bool := b.exhaustedRef.get

/-- The deadline without the cap of `capped`. -/
def uncappedDeadline (b : Budget) : Nat :=
  match b.uncappedTotal with
  | some (t, _) => b.start + t
  | none => b.deadline

private def limitUntil (b : Budget) (endMs wantMs : Nat) : IO (Option (Nat × Bool)) := do
  let rem := endMs - (← IO.monoMsNow)
  -- (only running out of the whole budget counts as exhausting it, not the end of a `share`)
  let overall := endMs ≥ b.deadline
  -- (a phase cut short by the cap or the replay window of a speculative attempt: `cutRef`)
  if rem < minPhaseMs || (wantMs != 0 && rem < wantMs) then
    if let some r := b.cutRef then
      if endMs < b.uncappedDeadline then r.set true
  if rem < minPhaseMs then
    if overall then b.markExhausted
    return none
  if wantMs == 0 || rem < wantMs then return some (rem, overall)
  return some (wantMs, false)

/-- The time limit (ms) for a phase that wants `wantMs` (0 = unlimited): `none` if the budget is
exhausted (then this is recorded), otherwise the smaller of the two. `cut` tells whether the
budget, not `wantMs`, is the limit. -/
def limit (b : Budget) (wantMs : Nat) : IO (Option (Nat × Bool)) :=
  b.limitUntil b.deadline wantMs

/-- `limit` for reconstruction steps, which also end at `replayEnd` and at the end of the
`replayWindow`. -/
def replayLimit (b : Budget) (wantMs : Nat) : IO (Option (Nat × Bool)) := do
  let mut e := min b.deadline (b.replayEnd.getD b.deadline)
  if let some (w, start) := b.replayWindow then
    let s ← match ← start.get with
      | some s => pure s
      | none => do let now ← IO.monoMsNow; start.set (some now); pure now
    e := min e (s + w)
  b.limitUntil e wantMs

/-- `run` (a solver call, with the name of the configuration that answered), or its answer to an
earlier identical query `key` of this call (`answers`), with the time (ms) it took then. Only
`sat` and `unsat` are remembered, and, with `limitMs` (the query's time limit), `unknown`: a
solver's `unknown` is its answer to the query, and after a time-out with a limit of at least
`limitMs` the query would run into this limit as well (not after running out of memory). -/
def cached {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadLiftT (ST IO.RealWorld) m]
    (b : Budget) (key : String) (run : m (SolverResult × String)) (limitMs : Option Nat := none) :
    m ((SolverResult × String) × Nat) := do
  if let some r := (← b.answers.get)[key]? then return r
  if let some l := limitMs then
    if let some (r, l₀) := (← b.unknowns.get)[key]? then
      if !r.1.1.timedOut || l ≤ l₀ then return (({ r.1.1 with reused := true }, r.1.2), r.2)
  let t0 ← IO.monoMsNow
  let r ← run
  let ms := (← IO.monoMsNow) - t0
  if r.1.status == "sat" || r.1.status == "unsat" then b.answers.modify (·.insert key (r, ms))
  else if let some l := limitMs then
    if r.1.status == "unknown" && !r.1.memOut then b.unknowns.modify (·.insert key ((r, ms), l))
  return (r, ms)

/-- `limit` for phases that need no time limit of their own. -/
def check (b : Budget) : IO Bool := return (← b.limit 0).isSome

/-- `replayLimit` for reconstruction steps that need no time limit of their own. -/
def replayCheck (b : Budget) : IO Bool := return (← b.replayLimit 0).isSome

/-- `b`, with reconstruction limited to `num/den` of the remaining time (solver calls keep the
whole budget): for an attempt that must leave time to the one after it. -/
def share (b : Budget) (num den : Nat) : IO Budget := do
  let now ← IO.monoMsNow
  return { b with replayEnd := some (now + (b.deadline - now) * num / den) }

/-- `b`, ending (for everything) at most `ms` from now; running out of it does not count as
exhausting `b`. `firm`: `unspeculative` keeps the cap. -/
def capped (b : Budget) (ms : Nat) (firm := false) : IO Budget := do
  let now ← IO.monoMsNow
  return { b with totalMs := min b.totalMs (now + ms - b.start), exhaustedRef := ← IO.mkRef false,
                  uncappedTotal := b.uncappedTotal <|> some (b.totalMs, b.exhaustedRef),
                  cutRef := b.cutRef <|> some (← IO.mkRef false), firmCap := b.firmCap || firm }

/-- Did the cap (`capped`) or the replay window (`withReplayWindow`) cut a phase short? -/
def wasCut (b : Budget) : IO Bool :=
  match b.cutRef with
  | some r => r.get
  | none => pure false

/-- `b` without the cap (`capped`) and the replay window (`withReplayWindow`) of a speculative
attempt: for a step of it that is not speculative any more. -/
def unspeculative (b : Budget) : Budget :=
  -- (a firm cap stays, `capped`)
  if b.firmCap then { b with replayWindow := none } else
  let b := { b with replayWindow := none, cutRef := none }
  match b.uncappedTotal with
  | some (t, r) => { b with totalMs := t, exhaustedRef := r, uncappedTotal := none }
  | none => b

/-- `b`, with all reconstruction steps ending `ms` after the first of them (for a speculative
attempt, whose successful replays are quick). -/
def withReplayWindow (b : Budget) (ms : Nat) : IO Budget :=
  return { b with replayWindow := some (ms, ← IO.mkRef none) }

end Budget

/-- Run `x` with a cancellation token that a watchdog sets at `deadline` (`IO.monoMsNow`), or
when the outer computation is cancelled (that is rethrown). `none` if `x` was interrupted at the
deadline; the caller restores the state. -/
def withDeadline {α : Type} (deadline : Nat) (x : MetaM α) : MetaM (Option α) := do
  let outerTk? := (← readThe Core.Context).cancelTk?
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      let outer ← match outerTk? with | some t => t.isSet | none => pure false
      if outer || (← IO.monoMsNow) ≥ deadline then
        tk.set
        return
      IO.sleep 10
  let r ← controlAt (EIO Exception) fun runInBase =>
    (runInBase (withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) x)).toBaseIO
  done.set true
  match r with
  | .ok a => return some a
  | .error ex =>
    if ex.isInterrupt then
      if let some t := outerTk? then
        if ← t.isSet then throw ex
      return none
    throw ex

/-- Run `x` without charging the heartbeats it consumes to the enclosing declaration: `x` gets
a fresh heartbeat count (`withCurrHeartbeats`), and afterwards — also after an exception — the
thread's heartbeat counter is set back to its value before `x`. For steps bounded by wall-clock
time, whose heartbeat consumption is not deterministic anyway. -/
def withIsolatedHeartbeats {m : Type → Type} {α : Type} [Monad m] [MonadControlT CoreM m]
    [MonadLiftT BaseIO m] [MonadFinally m] (x : m α) : m α := do
  let n0 ← IO.getNumHeartbeats
  try withCurrHeartbeats x
  finally IO.setNumHeartbeats n0

end Smgmt
