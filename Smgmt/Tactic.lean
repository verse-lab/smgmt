module
public meta import Lean
public meta import Smgmt.Attr
public meta import Smgmt.Translate
public meta import Smgmt.Mono
public meta import Smgmt.Solver
public meta import Smgmt.Reconstruct
public meta import Smgmt.Budget
public meta import Smgmt.Counterexample
public meta import Smgmt.Normalize
public meta import Smgmt.Trust
public meta import Smgmt.Instances
public meta import Smgmt.Preprocess
public meta import Smgmt.Portfolio
public meta import Smgmt.SortCheck
public meta import Smgmt.Z3Proof
public meta import Smgmt.Atoms
public meta import Smgmt.Proof.Replay

public meta section
/-!
# The `smgmt` tactic (also `smt`, from `Smgmt/SmtSyntax.lean`)

```
smt                 -- hypotheses + relevant @[smt] lemmas
smt [h, foo, bar x] -- additionally these facts (theorems, definitions = their equations, terms)
smt only [foo]      -- hypotheses + exactly these facts
```

Pipeline: collect facts → monomorphise → translate → solver → unsat core + instantiations →
re-instantiate in Lean → close the ground problem with `grind only` (no E-matching needed), falling
back to `grind only [core lemmas]`.

All phases share one wall-clock budget, `smt.budget` (`Smgmt/Budget.lean`): solver calls and
replay stages are cut to what is left, and phases are skipped once it is used up.
-/
namespace Smgmt
open Lean Meta Elab Tactic

initialize registerTraceClass `smgmt
initialize registerTraceClass `smgmt.script
initialize registerTraceClass `smgmt.reconstruct
initialize registerTraceClass `smgmt.profile

/-- Run `x`, adding its wall time (ms) to the profile log under `label`. -/
def profiled {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] [MonadLiftT (ST IO.RealWorld) m] {α : Type}
    (log : IO.Ref (Array (String × Float))) (label : String) (x : m α) : m α := do
  let t0 ← IO.monoNanosNow
  let r ← x
  let t1 ← IO.monoNanosNow
  log.modify (·.push (label, (t1 - t0).toFloat / 1e6))
  return r

register_option smt.checkSorts : Bool := {
  defValue := false
  descr := "sort-check the SMT-LIB script before sending it (`Smgmt/SortCheck.lean`): an \
    ill-sorted term is a translation bug, reported as an error. Also on with the environment \
    variable `SMT_CHECK_SORTS=1` (tests, benchmark runs)"
}

/-- `smt.checkSorts`, or the environment variable `SMT_CHECK_SORTS=1`. -/
def checkSortsOn (opts : Options) : IO Bool := do
  if smt.checkSorts.get opts then return true
  return (← IO.getEnv "SMT_CHECK_SORTS") == some "1"

/-- The sort errors of the script of `st` and `asserts` (see `Smgmt.SortCheck`). -/
def sortErrors (st : TransState) (asserts : Array SExpr) : Array String :=
  SortCheck.checkCommands (st.decls ++ st.auxAsserts.map (fun a => .list [.atom "assert", a]) ++ asserts)

register_option smt.mapSkolems : Bool := {
  defValue := true
  descr := "map cvc5's quantifier skolems (`@quantifiers_skolemize`) back to Lean witnesses \
    (`Classical.epsilon` of the formula of ours they come from, with its proved property) and the \
    instances of quantifiers nested in our formulas to proved lemmas, so that instances that \
    mention them can be replayed (`Smgmt/Reconstruct.lean`); false: such instances are dropped"
}

register_option smt.pipeline : String := {
  defValue := "whole"
  descr := "`whole`: first the whole goal as one problem (hypotheses clausified), its answer \
    replayed with the solver's quantifier skolems mapped back (`smt.mapSkolems`); only if that \
    fails, the goal split at propositional `if`s and disjunctive hypotheses and the normalised \
    problems (`split`). `split`: only the latter (the behaviour before `whole`)"
}

register_option smt.wholeReplayWindow : Nat := {
  defValue := 2000
  descr := "with `smt.pipeline \"whole\"`: time (ms) of all replay steps together of the \
    attempt on the whole goal, before the fallback to the split and normalised problems"
}

register_option smt.wholeSolverWindow : Nat := {
  defValue := 1000
  descr := "with `smt.pipeline \"whole\"`: time limit (ms) of the solver on the whole goal when the \
    split pipeline would split it (`splitGoal`, `splitHyps`; otherwise the split pipeline's first \
    problem is the same and reuses the answer, and the whole time limit applies; also not with \
    `smt.wholeFallback false`). 0: no limit of its own"
}

register_option smt.wholeFallback : Bool := {
  defValue := true
  descr := "with `smt.pipeline \"whole\"`: if the whole goal fails, try the split and normalised \
    problems (false: fail; for measuring the whole-goal attempt alone)"
}

register_option smt.maxInstances : Nat := {
  defValue := 5000
  descr := "maximal number of solver instantiations replayed in Lean (per reconstruction attempt)"
}

register_option smt.reconstructTimeout : Nat := {
  defValue := 10000
  descr := "wall-clock limit (ms) of each step of proof reconstruction (each `grind` call); it \
    bounds the time a failing reconstruction takes. 0 = no limit"
}

register_option smt.grindLimits : String := {
  defValue := "(splits := 100000) (liaSteps := 1000000) (instances := 20000) (gen := 32)"
  descr := "`grind` configuration used for proof reconstruction. The solver has already found a \
    proof, so grind's default search limits (tuned for interactive use) are raised; \
    `smt.reconstructTimeout` bounds the time instead"
}

register_option smt.kernelCheckReplay : Bool := {
  defValue := false
  descr := "(v4.35 branch) run each reconstruction step with `Elab.async false`, so that the \
    auxiliary lemmas `grind` creates are kernel-checked during the step, and a step whose proof \
    the kernel rejects counts as a failed step (the next one is tried). Needed on Lean v4.35, \
    whose `grind` produces ill-typed proofs in some cases (e.g. heterogeneous \
    `HAdd Nat Foo Foo`, `OfNat.ofNat (OfNat.ofNat 0)`: both are now avoided before the \
    replay); otherwise the kernel error is only reported when the user's declaration is \
    checked. Off by default: a synchronous kernel check first waits for all pending \
    asynchronous kernel checks of the file, which with many proofs elaborated in parallel \
    (Veil) costs seconds per step and makes steps time out"
}

register_option smt.ematchFallback : Bool := {
  defValue := true
  descr := "if false, reconstruction only uses `grind (ematch := 0) only` on the replayed solver \
    instances (no E-matching fallbacks); for testing that the instances are complete"
}

register_option smt.monoRounds : Nat := {
  defValue := 2
  descr := "rounds of monomorphisation of polymorphic lemmas (in the final, full attempt)"
}

register_option smt.fastTimeout : Nat := {
  defValue := 300
  descr := "time limit (ms) of the solver in the first, cheap attempt (strict relevance filter, \
    one round of monomorphisation); 0 disables that attempt"
}

register_option smt.trust : Bool := {
  defValue := false
  descr := "DEBUGGING ONLY, UNSOUND: if true, a goal the solver answers `unsat` for is closed \
    with the axiom `Smgmt.smtTrusted`, without proof reconstruction (and a warning). It is easy \
    to prove `False` this way: only kernel-checked proofs count"
}

register_option smt.groundCheckProofInstances : Bool := {
  defValue := true
  descr := "(v4.35 branch) when the instances of cvc5's proof (`smt.proofInstances`) are all \
    replayable, still run the ground check on them and replay only those in its unsat core: \
    v4.35's `grind` is several times slower than v4.37's on the extra instances"
}

register_option smt.reconstruction : String := {
  defValue := "auto"
  descr := "how a solver's `unsat` is turned into a Lean proof: `proof` (replay cvc5's proof \
    certificate step by step, `Smgmt/Proof/`), `instances` (replay the solver's quantifier \
    instances and close the ground problem with `grind`), or `auto` (the proof first, the \
    instances if that fails)"
}

register_option smt.proofFallback : Bool := {
  defValue := true
  descr := "replay steps of a cvc5 proof that have no reconstruction of their own (or whose \
    reconstruction fails) by a small tactic (`smt.reconstruction`); false: fail (for tests)"
}

register_option smt.autoCertSize : Nat := {
  defValue := 20000
  descr := "`smt.reconstruction auto`: on scripts of at most this many characters, cvc5 produces \
    the proof certificate with its answer (one call); on larger ones, the certificate is asked \
    for on the unsat core in a second call (producing it can make cvc5 much slower)"
}

register_option smt.autoInstances : Bool := {
  defValue := false
  descr := "(internal) set by `smt.reconstruction auto` for its instance route"
}

register_option smt.autoWindowed : Bool := {
  defValue := false
  descr := "(internal) set by `smt.reconstruction auto` for its proof route on a goal that the \
    split pipeline splits: the solver's time limit is `smt.wholeSolverWindow`"
}

register_option smt.autoInstancesFirst : Nat := {
  defValue := 4000
  descr := "`smt.reconstruction auto`: on scripts of at most this many characters, the instance \
    route first, the proof certificate after it (if the instances' replay failed in time)"
}

register_option smt.autoWholeFirst : Nat := {
  defValue := 400
  descr := "`smt.reconstruction auto` on a larger problem (`smt.autoInstancesFirst`): after cvc5's \
    `unsat` with a certificate of more than `smt.autoWholeFirstSteps` steps, the instance route's \
    attempt on the whole goal first, within this many ms (on the same answer), then the \
    certificate, then the instance route in full. 0: the certificate first"
}

register_option smt.autoWholeFirstSteps : Nat := {
  defValue := 700
  descr := "`smt.autoWholeFirst` applies to certificates of more than this many steps (their replay \
    takes 0.3 s and more; the instance route's whole-goal attempt often replays the same answer in \
    0.1–0.2 s: a protocol benchmark, median 877 steps; 90 of its VCs in \
    28.5 s with 1000, 17.9 s with 700, 17.2 s with 500; the 20 slow Veil goals in 8.2, 8.9, 9.1 s). \
    0: every `unsat` (slow Veil goals, 600-ms cap: 21.0 s instead of 16.4 s)"
}

register_option smt.autoProofForce : Bool := {
  defValue := false
  descr := "(internal) `auto`'s proof route after the instance route"
}

register_option smt.autoProof : Bool := {
  defValue := false
  descr := "(internal) set by `smt.reconstruction auto` for its proof route: the solver runs with \
    the instance route's options (its answer is reused), the certificate is asked for on the \
    unsat core"
}

register_option smt.proofMaxSteps : Nat := {
  defValue := 8000
  descr := "replay of a cvc5 proof: fail fast on certificates with more steps than this (0: no \
    limit); with `smt.reconstruction auto`, the instances are replayed instead. (The replay is \
    linear in the certificate; the kernel's check of arithmetic certificates over deep sums is \
    not: scaling's `scale_chain_128`, 7 074 steps, 15 s; `scale_unroll_256`, 9 595 steps, 73 s.)"
}

register_option smt.autoProofMaxSteps : Nat := {
  defValue := 3000
  descr := "`smt.reconstruction auto`: a certificate of more steps than this (counted before it \
    is read) is replayed only if the instance route, with the whole budget, fails on the same \
    answer: certificates of 3 000–8 000 steps take 1–15 s to replay and check, the instances \
    0.2–4 s (scaling; SMT-LIB's `DutchFlag`, 4 330 steps: 1.9 s vs 2.9 s). 0: no such limit"
}

register_option smt.proofAuxSteps : Bool := {
  defValue := false
  descr := "(experimental, slower) replay of a cvc5 proof: the steps substituted into one term \
    (a DAG of their proofs) instead of a `let` per step"
}

register_option smt.proofStepTimeout : Nat := {
  defValue := 2000
  descr := "time limit (ms) of the fallback tactic of one step of a replayed cvc5 proof \
    (`smt.reconstruction`)"
}

/-- cvc5's options (with `--produce-proofs`) for an elaborated proof, not printed: its
instantiations include those of the rewriter's proofs (`--dump-instantiations`). -/
def elaborateArgs : Array String := #["--check-proofs", "--proof-check=none"]

/-- cvc5's options for a proof certificate (CPC, every step with its conclusion). -/
def certArgs : Array String :=
  #["--produce-proofs", "--dump-proofs", "--proof-format-mode=cpc", "--proof-print-conclusion"]

register_option smt.portfolio : Bool := {
  defValue := true
  descr := "with `smt.solver \"cvc5\"`: if cvc5 has not answered after `smt.portfolioDelay` (or \
    gave up), also run z3 on the same problem; the first definite answer wins. A z3 `unsat` is \
    reconstructed from the instances in z3's proof of the unsat core, or from cvc5's on the core \
    (`smt.portfolioReplay`)"
}

register_option smt.portfolioDelay : Nat := {
  defValue := 200
  descr := "milliseconds without an answer from cvc5 before z3 is started (`smt.portfolio`); at \
    most half of the solver's time limit"
}

register_option smt.portfolioReplay : String := {
  defValue := "auto"
  descr := "instances for the replay of a z3 `unsat` (`smt.portfolio`): `proof` (z3 is asked for a \
    proof of the unsat core, whose quantifier instantiation steps give the instances), `cvc5` \
    (cvc5 on the unsat core, with its instantiations), `auto` (`proof`, then `cvc5` if that \
    replay fails), `none` (no instances: `grind` E-matching on the core facts)"
}

/-- The SMT tactic (`smgmt`, also available as `smt` with `import Smgmt`): `smgmt`, `smgmt [facts]`,
`smgmt only [facts]`. This module (and `Smgmt.Core`) declares only the keyword `smgmt`, which does
not clash with lean-smt's `smt`; `Smgmt/SmtSyntax.lean` adds `smt` with the same syntax and
elaborator. -/
syntax (name := smgmtTac) "smgmt" (&" only")? (" [" term,* "]")? : tactic

/-- A translated, named fact. -/
structure NamedFact where
  name : String
  fact : Fact

/-- The label (and `:qid`) of the `i`-th fact, a symbol of the registry (`freshName`): a label
shares the namespace of the declared symbols, so a local `H0_h` clashed with the label of the
hypothesis `h` (verse-lab/smgmt#3). -/
private def factName (i : Nat) (o : Origin) : TransM String := do
  match o with
  | .const n => freshName s!"L{i}_{n}"
  | .fvar id => freshName s!"H{i}_{(← id.getDecl).userName.eraseMacroScopes}"
  | .term _ => freshName s!"T{i}"

/-- Elaborate the user-supplied fact list. Returns global names and local facts. -/
def elabFactArgs (args : Array Term) : TacticM (Array Name × Array Fact) := do
  let mut names := #[]
  let mut facts := #[]
  for a in args do
    if a.raw.isIdent then
      let id := a.raw.getId
      if let some ldecl := (← getLCtx).findFromUserName? id then
        -- (a local that is not a proof is not a fact: `x : Nat`, `p : Prop`; as for other terms)
        let ty ← instantiateMVars ldecl.type
        unless ← isProp ty do throwErrorAt a "smt: expected a proof, got a term of type{indentExpr ty}"
        facts := facts.push { proof := ldecl.toExpr, type := ldecl.type, origin := .fvar ldecl.fvarId, forced := true }
        continue
      if let some n ← (try some <$> realizeGlobalConstNoOverloadWithInfo a catch _ => pure none) then
        names := names ++ (← factsOfConst n)
        continue
    let e ← Term.elabTerm a none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let ty ← instantiateMVars (← inferType e)
    unless ← isProp ty do throwErrorAt a "smt: expected a proof, got a term of type{indentExpr ty}"
    let (e, ty) ← dischargeInstArgs e ty
    facts := facts.push { proof := e, type := ty, origin := .term e, forced := true }
    let tu ← unfoldPiHead ty
    if tu != ty then facts := facts.push { proof := e, type := tu, origin := .term e, forced := true }
  return (names, facts)

/-- Log the warning `msg`, unless the same warning was logged already (the tactic may translate
the same facts in several attempts). -/
def logWarningOnce (msg : MessageData) : CoreM Unit := do
  let s ← msg.toString
  for m in (← Core.getMessageLog).toList do
    if m.severity == .warning && (← m.data.toString) == s then return
  logWarning msg

/-- A warning that the user-given fact `o` is not used, and why (the text avoids the string
`error:`, which would read as an error in logs). -/
def warnUnusedFact (o : Origin) (why : MessageData) : MetaM Unit := do
  let why := ((← why.toString).replace "error:" "error -")
  logWarningOnce m!"smt: the given fact {o} is not used: {why}"

/-- Build the SMT-LIB script. `userGiven`: facts the user named explicitly, which get a warning
if they cannot be translated. The proved facts that handlers add (`addFact`) are translated
after the others. -/
def buildProblem (goalTy : Expr) (facts : Array Fact) (userGiven : Fact → Bool := fun _ => false) :
    TransM (Array NamedFact × Array SExpr) := do
  let mut named := #[]
  let mut asserts := #[]
  let mut facts := facts
  let mut i := 0
  let mut goalDone := false
  repeat
    if h : i < facts.size then
      -- (lemmas and handler facts: projections of constructor applications reduced, as in the
      -- goal, `zetaGoal`; the replay instantiates the fact at this type, which is defeq)
      let f := facts[i]
      let f := { f with type := ← reduceProjCtors f.type }
      let nm ← factName i f.origin
      i := i + 1
      -- (`TransM` keeps its state across exceptions: a fact that cannot be translated must not
      -- leave the declarations and axioms of the parts translated before the failure, e.g. the
      -- datatype axioms of a sort only it mentions, which can make the solver fail)
      let saved ← get
      try
        let s ← transFact f.type nm
        named := named.push { name := nm, fact := f }
        asserts := asserts.push (.list [.atom "assert", s])
      catch ex =>
        set saved
        trace[smgmt] "dropping {f.origin}: {ex.toMessageData}"
        if userGiven f then warnUnusedFact f.origin ex.toMessageData
    else if !goalDone then
      goalDone := true
      unless goalTy.isFalse do
        let g ← trans goalTy
        let gn ← freshName "goal"
        modify fun st => { st with goalName := gn }
        asserts := asserts.push (.list [.atom "assert",
          .list [.atom "!", .list [.atom "not", g], .atom ":named", .atom gn]])
    else
      -- facts added by handlers during the translation, and extensionality of lambdas
      discard addExtFacts
      let extra := (← get).extraFacts
      let known := facts.filterMap fun f => if f.origin matches .term _ then some f.proof else none
      let new ← extra.filterM fun p => return !known.contains p
      if new.isEmpty then break
      for p in new do
        facts := facts.push { proof := p, type := ← instantiateMVars (← inferType p), origin := .term p }
  -- the `Nat` fields of SMT-LIB datatypes, on the problem's terms
  let st ← get
  for g in natFieldGuards st.decls (asserts ++ st.auxAsserts) st.dtNatSels do
    modify fun st => { st with auxAsserts := st.auxAsserts.push g }
  return (named, asserts)

/-- Does the problem contain quantifiers? -/
def isQuantified (st : TransState) (asserts : Array SExpr) : Bool :=
  asserts.any (·.hasQuant) || st.auxAsserts.any (·.hasQuant)

/--
SMT-LIB logic of the problem. With `(set-logic ALL)`, cvc5 times out on quantifier-free if-chains
that it solves in milliseconds when told the problem is quantifier-free (e.g. 32 nested `if`s:
> 60 s with `ALL`, `QF_ALL` or `UFLIA`; 0.37 s with `QF_UFLIA`; 0.05 s with `QF_UFNIA`). For
non-linear quantifier-free problems, however, `QF_UFNIA` selects a non-linear strategy that can
be much worse than `ALL`'s (`a % b = 1` with variable `b`: timeout vs. 0 s), so those get
`QF_ALL`, as do problems with theories other than UF and integer arithmetic.
-/
def problemLogic (st : TransState) (asserts : Array SExpr) (solver : Solver := .cvc5) : String :=
  if isQuantified st asserts then "ALL" else
  -- (a theory's SORT counts too, not only its operations: `x = y` over `(_ BitVec 2)` is a
  -- bitvector atom, which `QF_UFNIA` rejects; likewise its literals, `#b01`, `#x0f`)
  let exotic (a : String) : Bool :=
    ["select", "store", "Array", "Real", "to_real", "to_int", "is_int", "/", "declare-datatype",
      "declare-datatypes", "declare-codatatypes", "BitVec", "Set", "Bag", "Seq", "String",
      "RegLan", "FloatingPoint", "RoundingMode", "Float16", "Float32", "Float64", "Float128",
      "FiniteField", "Tuple", "UnitTuple", "Relation"].contains a ||
    a.startsWith "str." || a.startsWith "seq." || a.startsWith "bv" || a.startsWith "set." ||
    a.startsWith "#b" || a.startsWith "#x" || a.startsWith "re." || a.startsWith "fp." ||
    a.startsWith "bag." || a.startsWith "ff." || a.startsWith "rel." || a.startsWith "tuple"
  let all := asserts ++ st.decls ++ st.auxAsserts
  if all.any (·.anyAtom exotic) || all.any (·.hasNonlinear) then
    if solver == .z3 then "ALL" else "QF_ALL"  -- z3 does not know `QF_ALL`
  -- linear `mod`/`div` (by numerals): cvc5's non-linear strategy (`QF_UFNIA`, also `ALL`) times
  -- out on `x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3`, which `QF_UFLIA` refutes at once
  else if all.any (·.anyAtom fun a => a == "mod" || a == "div") then "QF_UFLIA"
  else "QF_UFNIA"

/-- The SMT-LIB script of the problem. With `models := some terms`: the model query of a
counterexample (`Smgmt/Counterexample.lean`), which asks for the values of `terms` and the model
instead of the unsat core. -/
def renderScript (st : TransState) (asserts : Array SExpr) (solver : Solver := .cvc5)
    (models : Option (Array SExpr) := none) : String :=
  let header := (if models.isSome then ["(set-option :produce-models true)"] else []) ++ [
    "(set-option :produce-unsat-cores true)",
    s!"(set-logic {problemLogic st asserts solver})"]
  let body := st.decls.toList.map toString ++
    st.auxAsserts.toList.map (fun a => s!"(assert {a})") ++
    asserts.toList.map toString
  let tail := match models with
    | none => ["(check-sat)", "(get-unsat-core)", ""]
    | some ts => ["(check-sat)"] ++
        (if ts.isEmpty then [] else [s!"(get-value ({" ".intercalate (ts.toList.map toString)}))"]) ++
        ["(get-model)", ""]
  "\n".intercalate (header ++ body ++ tail)

/-- Recursion depth for internal reconstruction steps. The replayed problems can be large and
deeply nested (e.g. long implication chains from verification conditions), and the solver has
already shown that a proof exists, so Lean's default `maxRecDepth` (512) is too low. -/
def reconstructRecDepth : Nat := 20000

/-- Run `x`, catching every exception, including interrupts (which `try … catch` and
`tryCatchRuntimeEx` rethrow). The monad stack's state lives in references, so it survives. -/
def catchAll {α : Type} (x : TacticM α) : TacticM (Except Exception α) :=
  controlAt (EIO Exception) fun runInBase => (runInBase x).toBaseIO

/--
Run `x` as one bounded reconstruction step:
* with a raised `maxRecDepth`;
* with the wall-clock limit `smt.reconstructTimeout`, cut to the remaining time budget `bud`
  (skipped if that is exhausted), enforced by a cancellation token (grind's own limits, and
  heartbeats, do not bound its time well: its `ring` solver can run for minutes);
* without a heartbeat limit (the wall clock bounds it), and without charging the heartbeats it
  consumes to the enclosing declaration (`withIsolatedHeartbeats`: otherwise a long replay can make
  the user's declaration fail with "(deterministic) timeout" later);
* turning *all* exceptions — including the runtime exceptions "maximum recursion depth" and
  "heartbeats exhausted", which `try … catch` does not catch — into failure (`none`).

The state is restored on failure. A cancellation from outside (e.g. the editor) is rethrown.
-/
def boundedStep {α : Type} (bud : Budget) (x : TacticM α) (limitMs? : Option Nat := none) :
    TacticM (Option α) := do
  let opts ← getOptions
  let kcheck := smt.kernelCheckReplay.get opts
  let some (limitMs, cut) ← bud.replayLimit (limitMs?.getD (smt.reconstructTimeout.get opts))
    | trace[smgmt.reconstruct] "skipped: time budget exhausted"; return none
  let s ← saveState
  let depth := max (maxRecDepth.get opts) reconstructRecDepth
  let outerTk? := (← readThe Core.Context).cancelTk?
  let tk ← IO.CancelToken.new
  let done ← IO.mkRef false
  let deadline := (← IO.monoMsNow) + limitMs
  -- watchdog: cancels `x` at the deadline, or when the outer computation is cancelled
  let _ ← IO.asTask (prio := .dedicated) do
    while !(← done.get) do
      let outer ← match outerTk? with | some t => t.isSet | none => pure false
      if outer || (← IO.monoMsNow) ≥ deadline then
        tk.set
        return
      IO.sleep 10
  let x : TacticM α :=
    withOptions (fun o => (maxRecDepth.set o depth) |> fun o =>
        if kcheck then Elab.async.set o false else o) <|
    withTheReader Core.Context (fun c => { c with
        maxRecDepth := max c.maxRecDepth depth
        maxHeartbeats := 0
        cancelTk? := some tk }) <|
      withIsolatedHeartbeats x
  let r ← catchAll x
  done.set true
  match r with
  | .ok a => return some a
  | .error ex =>
    if ex.isInterrupt then
      if let some t := outerTk? then
        if ← t.isSet then throw ex
      if cut then bud.markExhausted
      trace[smgmt.reconstruct] "interrupted after {limitMs}ms ({if cut then "time budget `smt.budget`" else "`smt.reconstructTimeout`"})"
    else
      trace[smgmt.reconstruct] "failed: {ex.toMessageData}"
    s.restore
    return none

/-- A constant's name in a tactic script (`tryTacticStr`): a private name (`_private.M.0.x`, which
does not parse; e.g. every non-`public` declaration of a `module`) is written as its user name,
which resolves to it in its module. -/
def constNameStr (n : Name) : String := toString (privateToUserName n.eraseMacroScopes)

/-- Try a tactic (given as a string) on goal `g` as a bounded step (see `boundedStep`);
on failure restore the state. -/
def tryTacticStr (bud : Budget) (g : MVarId) (tac : String) (limitMs? : Option Nat := none) :
    TacticM Bool := do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `tactic tac with
    | .ok stx => pure stx
    | .error e => trace[smgmt.reconstruct] "parse error in `{tac}`: {e}"; return false
  let s ← saveState
  let r ← boundedStep bud (limitMs? := limitMs?) do
    setGoals [g]
    withEnableInfoTree false (evalTactic stx)
    return (← getUnsolvedGoals).isEmpty
  if r == some true then return true
  if r == some false then trace[smgmt.reconstruct] "`{tac}` left goals"
  else trace[smgmt.reconstruct] "`{tac}` failed"
  s.restore
  return false

/-- `∃ x, p x` where `x` ranges over a value type (not a type or a proof). -/
private def isValueExists? (e : Expr) : MetaM (Option (Level × Expr × Expr)) := do
  match (← instantiateMVars e).cleanupAnnotations with
  | .app (.app (.const ``Exists [u]) α) p@(.lam ..) =>
    if (← isTypeUniverse α) || (← isProp' α) then return none
    return some (u, α, p)
  | _ => return none

/--
For a goal `∃ x₁ … xₙ, B`, prove `∀ x₁ … xₙ, ¬ B` from `hng : ¬ goal` and return both.
This turns the negated goal into an ordinary universally quantified fact, whose solver
instantiations (the witnesses) can be replayed like those of any other fact.
-/
private partial def negExistsGoal (goal hng : Expr) : MetaM (Option (Expr × Expr)) := do
  let rec go (e : Expr) (xs : Array Expr) (intros : Array (Level × Expr × Expr)) :
      MetaM (Option (Expr × Expr)) := do
    if let some (u, α, p) ← isValueExists? e then
      let .lam n _ _ _ := p | return none
      withLocalDeclD n α fun x => go (p.beta #[x]) (xs.push x) (intros.push (u, α, p))
    else if xs.isEmpty then return none
    else
      withLocalDeclD `hb e fun hb => do
        let mut pf := hb
        for i in [0:xs.size] do
          let j := xs.size - 1 - i
          let (u, α, p) := intros[j]!
          pf := mkApp4 (mkConst ``Exists.intro [u]) α p xs[j]! pf
        let prf ← mkLambdaFVars (xs.push hb) (mkApp hng pf)
        let ty ← mkForallFVars xs (mkNot e)
        return some (ty, prf)
  go goal #[] #[]

/-- Zeta-reduce `e`: `let` expressions and let-bound local variables are replaced by their
values. (Lean elaborates list literals of more than ~32 elements into nested `let`s.) -/
def zetaFull (e : Expr) : MetaM Expr := do
  let lctx ← getLCtx
  let isLetFVar (x : Expr) : Bool := x.isFVar && (lctx.find? x.fvarId!).any (·.isLet)
  if (e.find? fun x => x.isLet || isLetFVar x).isNone then return e
  Meta.transform e (pre := fun e => do
    match e with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .fvar id =>
      if let some v := (← id.getDecl).value? then return .visit v else return .done e
    | _ => return .continue)

/-- (v4.35 branch) Numerals `@OfNat.ofNat α (@OfNat.ofNat Nat n (instOfNatNat n)) inst`, whose
`Nat` argument is itself a numeral instead of a raw literal (what `OfNat.ofNat 0` elaborates to,
e.g. in Veil's goals), are replaced by the standard `@OfNat.ofNat α n inst` (definitionally
equal). Lean v4.35's `grind` treats the two forms of `0` as distinct literal values and "proves"
`False` from `x = OfNat.ofNat 0`, `x = 0` with a proof the kernel rejects; v4.37's does not. -/
def normNumerals (e : Expr) : Expr :=
  if (e.find? isNested).isNone then e else
  e.replace fun x =>
    if isNested x then
      let a := x.appFn!.appArg!
      let n := if isNatNumeral a then a.appFn!.appArg! else a
      -- the instance mentions the `Nat` numeral too (`@instOfNat (OfNat.ofNat 0)`)
      let inst := x.appArg!.replace fun y => if isNatNumeral y then some y.appFn!.appArg! else none
      some (mkApp3 x.appFn!.appFn!.appFn! x.appFn!.appFn!.appArg! n inst)
    else none
where
  isNatNumeral (a : Expr) : Bool :=
    a.isAppOfArity ``OfNat.ofNat 3 && a.appFn!.appFn!.appArg!.isConstOf ``Nat &&
      a.appFn!.appArg!.isRawNatLit && a.appArg!.isAppOfArity ``instOfNatNat 1
  isNested (x : Expr) : Bool :=
    x.isAppOfArity ``OfNat.ofNat 3 &&
      (isNatNumeral x.appFn!.appArg! ||
        (x.appFn!.appArg!.isRawNatLit && (x.appArg!.find? isNatNumeral).isSome))

/-- Zeta-reduce the target and the hypotheses (`let`s in them, and let-bound locals), and reduce
projections of constructor applications in them (`reduceProjCtors`). The translator does the
same with `let`s, but this way the replayed instances and `grind` see the same terms.
(On the v4.35 branch, also `normNumerals`.) -/
def zetaGoal (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let t ← instantiateMVars (← g.getType)
  let t' := normNumerals (← reduceProjCtors (← zetaFull t))
  if t' != t then g ← g.replaceTargetDefEq t'
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail || ldecl.isLet then continue
    let ty ← instantiateMVars ldecl.type
    unless ← isProp ty do continue
    let ty' := normNumerals (← reduceProjCtors (← zetaFull ty))
    if ty' != ty then g ← g.replaceLocalDeclDefEq ldecl.fvarId ty'
  return g

/-- Normalise the goal: introduce binders, negate an existential goal into a `∀`-hypothesis,
and destructure existential hypotheses (so that their witnesses are named constants). -/
def preprocess (g : MVarId) : MetaM (Option MVarId) := do
  let (_, g) ← g.intros
  let mut g ← zetaGoal g
  -- existential goal
  let goalTy ← instantiateMVars (← g.getType)
  -- (`intros` may have introduced locals: work in the new goal's context)
  if (← g.withContext (isValueExists? goalTy)).isSome then
    if let some g' ← g.byContra? then
      -- (inaccessible names: `smt [hneg]` must mean the user's `hneg`, not these)
      let (hng, g') ← g'.intro (← mkFreshUserName `hng)
      let r ← g'.withContext do negExistsGoal goalTy (mkFVar hng)
      if let some (ty, prf) := r then
        let (_, g'') ← g'.note (← mkFreshUserName `hneg) prf ty
        g := (← try g''.clear hng catch _ => pure g'')
      else g := g'
  -- existential hypotheses (and clauses of the hypotheses, `Smgmt/Preprocess.lean`)
  let clausify := smt.clausify.get (← getOptions)
  for _ in [0:64] do
    if clausify then g ← clausifyHyps g
    let some h ← g.withContext do
        (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail then return none
          return if (← isValueExists? d.type).isSome then some d.fvarId else none
      | break
    let some sg ← (try some <$> g.cases h catch _ => pure none) | break
    let #[sg] := sg | break
    g := sg.mvarId
  return some g

/-- The second attempt's preprocessing (`smt.normalize`): a goal with nested quantifiers is
negated into a hypothesis, and hypotheses with nested quantifiers are normalised
(`normalizeHyps`). Returns `none` if this closed the goal, and whether anything changed. -/
def normalizeGoal (g : MVarId) (budgetMs : Nat := normalizeBudgetMs) :
    MetaM (Option (MVarId × Bool)) := do
  let mut g := g
  let mut changed := false
  let goalTy ← instantiateMVars (← g.getType)
  if !goalTy.isFalse && hasNestedQuant goalTy && !goalTy.hasMVar then
    let saved ← saveState
    if let some g' ← g.byContra? then
      let (hng, g') ← g'.intro (← mkFreshUserName `hng)
      match ← g'.withContext (normalizeHyps g' (only := some hng) (budgetMs := budgetMs)) with
      | none => return none
      | some (g'', true) => g := g''; changed := true
      | some (_, false) => saved.restore
  let some (g', c) ← g.withContext (normalizeHyps g (budgetMs := budgetMs)) | return none
  return some (g', changed || c)

/-- Does the goal (or a hypothesis) have quantifiers nested below its leading `∀`s, i.e. would
`normalizeGoal` change something? -/
def hasNestedQuantifiers (g : MVarId) : MetaM Bool := g.withContext do
  let goalTy ← instantiateMVars (← g.getType)
  if !goalTy.isFalse && hasNestedQuant goalTy && !goalTy.hasMVar then return true
  (← getLCtx).anyM fun d => do
    if d.isImplementationDetail || d.isLet then return false
    if !(← isProp d.type) then return false
    needsNormalization d.type

/-- Does a hypothesis (or the negated goal) have an existential under a universal quantifier
(`hasExistsUnderForall`), which the solver would skolemise into a function? -/
def hasSkolemFunctions (g : MVarId) : MetaM Bool := g.withContext do
  let goalTy ← instantiateMVars (← g.getType)
  if hasExistsUnderForall goalTy (pos := false) then return true
  (← getLCtx).anyM fun d => do
    if d.isImplementationDetail || d.isLet then return false
    if !(← isProp d.type) then return false
    return hasExistsUnderForall (← instantiateMVars d.type)
/-- With `--finite-model-find` in `smt.solverArgs`: after this many milliseconds without an
answer, cvc5 is also run without it (`race`, `Smgmt/Portfolio.lean`). -/
def fmfStaggerMs : Nat := 100

/-- With `--enum-inst-interleave` in `smt.solverArgs`: after this many milliseconds without an
answer, cvc5 is also run with its default quantifier strategy (neither that nor
`--finite-model-find`; `race`, `Smgmt/Portfolio.lean`). -/
def defaultStaggerMs : Nat := 500

/-- Time (ms) of all replay steps together of the speculative attempt on the normalised problem
when the original answer's replay was deferred (`evalSmtMain`), from the first of them. Its
successful replays take < 0.6 s on Veil's VCs; when it fails, the original answer's replay
(which may need E-matching: SMT-LIB's `Arrow_Order_838474`, `tokeneer_checkcardstate_7`) comes
next. -/
def deferredWindowMs : Nat := 1000

register_option smt.specReplayWindow : Nat := {
  defValue := deferredWindowMs
  descr := "time (ms) of all replay steps together of the speculative attempt on the normalised \
    problem (made before the replay of an original answer that needs solver skolems); if it is \
    cut short and that replay fails, the attempt is made again with the rest of the budget"
}

/-- Time (ms) of the speculative attempt on the normalised problem when the original answer's
replay was deferred (`evalSmtCore`), if the original answer took `solvedMs` and `remainingMs` of
the budget are left: 4 × that, at least 4 s, at most half of what is left. (With at least 2 s,
Veil's `nodeDecide_agreement` failed under load: its original answer, in 40 ms, needs solver
skolems and its replay fails; the normalised problem's answer takes ~1.8 s, 2 s under load, and
its ground check and replay 0.5 s.) -/
def specCapMs (remainingMs solvedMs : Nat) : Nat :=
  min (remainingMs / 2) (max 4000 (4 * solvedMs))

/-- `specCapMs` with the remaining time of `bud`. -/
def specMs (bud : Budget) (solvedMs : Nat) : IO Nat := do
  return specCapMs (← bud.remainingMs) solvedMs

/-- At most this many instances (of facts in the unsat core) are replayed without the ground
check first (`evalSmtMain`). -/
def quickReplayMax : Nat := 16

/-- Profile log: `(label, milliseconds)`. -/
abbrev ProfileLog := IO.Ref (Array (String × Float))

/-- Does `e` mention `min`/`max` (which the translator interprets natively)? -/
private def hasMinMax (e : Expr) : Bool :=
  (e.find? fun x => x.isConstOf ``Min.min || x.isConstOf ``Max.max).isSome

/-- (v4.35 branch) Is `x` a heterogeneous arithmetic operation `@HAdd.hAdd α β γ _ a b` (or `-`,
`*`, `/`, `%`) whose types are not all the same (e.g. a user `HAdd Nat Foo Foo`)? -/
private def isHeteroArith (x : Expr) : Bool :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod].any (x.isAppOfArity · 6) &&
    !(x.getArg! 0 == x.getArg! 1 && x.getArg! 1 == x.getArg! 2)

/-- (v4.35 branch) The closed heterogeneous arithmetic subterms of `e` (`isHeteroArith`). The
translator treats them as uninterpreted; Lean v4.35's `grind` handles `n + f` with `n : Nat` as
`Nat` addition in its normalisation and produces proofs the kernel rejects
(`RArray.leaf (n + f)`). -/
private partial def heteroArith (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if (e.find? isHeteroArith).isNone then acc else go e acc
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    if isHeteroArith e && !e.hasLooseBVars then (if acc.contains e then acc else acc.push e) else
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- Does the proposition `e` contain a quantifier over values (a dependent `∀`), i.e. something
`grind` could E-match? -/
private def hasValueForall (e : Expr) : Bool :=
  (e.find? fun x => x.isForall && x.bindingBody!.hasLooseBVars).isSome

/-- Head constants (other than logical/arithmetic built-ins) of the left-hand sides of the
`@[smt_replay]` rewrite rules `rules`: reconstruction rewrites with them when one occurs. -/
def replayHeads (rules : List Name) : MetaM NameSet := do
  let mut heads : NameSet := {}
  for n in rules do
    let some info := (← getEnv).find? n | continue
    let lhs? ← forallTelescope info.type fun _ body => do
      if let some (l, _) := body.iff? then return some l
      if let some (_, l, _) := body.eq? then return some l
      return none
    if let some lhs := lhs? then
      if let some c := lhs.getAppFn.constName? then
        unless builtinConsts.contains c do heads := heads.insert c
  return heads

/-- The outermost closed `Classical.epsilon` terms in `es` (the skolems' witnesses,
`canonWitness`). -/
partial def epsilonTerms (es : Array Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut visited : Std.HashSet Expr := {}
  let mut stack := es
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if visited.contains x then continue
    visited := visited.insert x
    if x.isAppOfArity ``Classical.epsilon 3 && !x.hasLooseBVars then
      unless seen.contains x do seen := seen.insert x; out := out.push x
      continue
    match x with
    | .app f a => stack := stack.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return out

/-- `s` with its quantified subformulas replaced by propositional atoms, the same formula by the
same atom (`m`: formula ↦ atom). The atoms are new symbols (`freshSymbol`; the state's set: the
symbols of the script). -/
partial def abstractSmtQuants (s : SExpr) :
    StateM (Std.HashMap SExpr String × Std.HashSet String) SExpr := do
  match s with
  | .atom _ => return s
  | .list [.atom "not", .list [.atom "not", x]] => abstractSmtQuants x
  | .list [.atom "exists", bs, b] =>
    -- (`∃ x, b` as `¬∀ x, ¬b`, as `grind` normalises the Lean side)
    abstractSmtQuants (.list [.atom "not", .list [.atom "forall", bs, .list [.atom "not", b]]])
  | .list (.atom q :: _) =>
    if q == "forall" then
      let k := canon s
      let (m, used) ← get
      if let some a := m[k]? then return .atom a
      let a := freshSymbol used s!"_smt_qa{m.size}"
      set (m.insert k a, used.insert a)
      return .atom a
    return .list (← (match s with | .list xs => xs | _ => []).mapM abstractSmtQuants)
  | .list xs => return .list (← xs.mapM abstractSmtQuants)
where
  /-- Up to the names of bound variables, `∃` as `¬∀¬`, double negations. -/
  canon (s : SExpr) : SExpr := (go s).run' (({} : Std.HashMap String String), 0)
  go : SExpr → StateM (Std.HashMap String String × Nat) SExpr
    | .atom a => return .atom ((← get).1.getD a a)
    | .list [.atom "not", .list [.atom "not", x]] => go x
    | .list [.atom "exists", bs, b] =>
      go (.list [.atom "not", .list [.atom "forall", bs, .list [.atom "not", b]]])
    | .list [.atom "forall", .list bs, b] => do
      let bs' ← bs.mapM fun
        | .list [.atom v, srt] => do
          let (m, k) ← get
          set (m.insert v s!"_b{k}", k + 1)
          return SExpr.list [.atom s!"_b{k}", srt]
        | x => return x
      return .list [.atom "forall", .list bs', ← go b]
    | .list xs => return .list (← xs.mapM go)

/-- The solver's unsat core (the hypotheses) of the goal `g` as a ground problem: its quantified
subformulas as propositional atoms (`abstractSmtQuants`, as `smgmt_abstract_quantifiers` does
in Lean) and the skolems' witnesses as constants (`epsilonTerms`); `none` if not unsat. -/
def abstractedUnsatCore (bud : Budget) (solver : Solver) (g : MVarId) (extra : Array String := #[])
    (limitMs : Nat := 2000) : TacticM (Option (Array FVarId)) := g.withContext do
  let mut hyps : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if !(← isProp ty) || ty.hasMVar then continue
    hyps := hyps.push (d.fvarId, ty)
  let goalTy ← instantiateMVars (← g.getType)
  let eps := epsilonTerms (hyps.map (·.2) |>.push goalTy)
  let epsTys ← eps.mapM fun e => inferType e
  let decls := epsTys.mapIdx fun i ty => (Name.mkSimple s!"_smt_w{i}", fun (_ : Array Expr) => pure ty)
  withLocalDeclsD decls fun ws => do
    let m : Std.HashMap Expr Expr := (eps.zip ws).foldl (fun m (e, w) => m.insert e w) {}
    let gen (e : Expr) : Expr := e.replace fun x => m[x]?
    let facts := hyps.map fun (id, ty) => ({ proof := mkFVar id, type := gen ty, origin := .fvar id } : Fact)
    try
      let ((named, asserts), st) ← (buildProblem (gen goalTy) facts).run {}
      let (asserts, (qs, _)) := (asserts.mapM abstractSmtQuants).run ({}, st.usedNames)
      let qdecls := qs.toArray.map fun (_, a) => SExpr.list [.atom "declare-fun", .atom a, .list [], .atom "Bool"]
      let st := { st with decls := st.decls ++ qdecls }
      let some (ms, _) ← bud.replayLimit limitMs | return none
      let r ← runSolverM solver ms (renderScript st asserts solver) (isQuantified st asserts) extra
      trace[smgmt.reconstruct] "abstracted replay context: {r.status}, core of {r.core.size} of {named.size} hypotheses"
      if r.status != "unsat" then return none
      return some (named.filterMap fun nf =>
        if r.core.contains nf.name then (match nf.fact.origin with | .fvar id => some id | _ => none)
        else none)
    catch ex =>
      trace[smgmt.reconstruct] "abstracted replay context: {ex.toMessageData}"
      return none

/-- A disjunction without quantifiers (a case split of `groundSplit`). -/
private def isGroundOr (e : Expr) : Bool :=
  e.cleanupAnnotations.isAppOfArity ``Or 2 && !hasNestedQuant e

/-- At most this many nodes in `groundSplit`'s case tree. -/
def groundSplitMaxNodes : Nat := 64
/-- Time limit (ms) of `grind` at each node of `groundSplit`. -/
def groundSplitStepMs : Nat := 150
/-- `groundSplit` is tried first when the replay context has at least this many disjunctions. -/
def groundSplitMinOrs : Nat := 8

/--
Close the ground goal `g` (instances replayed, the solver's ground check says they refute the
problem) by case splits guided by the solver. `grind` has no clause learning: on verification
conditions with many disjunctive instances it can explore millions of branches where the solver
needs a few dozen conflicts (a GRASShopper VC: 48 facts, 26 of them disjunctions; cvc5: 22
conflicts, `grind`: no proof in 60 s). At each node: the solver's unsat core of the node's ground
hypotheses (minimal at the root, `--minimal-unsat-cores`) selects the hypotheses kept, `grind`
gets a short try (`groundSplitStepMs`), and otherwise the largest disjunction of the core is
split (`cases`); every branch has a smaller core. At most `groundSplitMaxNodes` nodes.
-/
partial def groundSplit (bud : Budget) (solver : Solver) (g : MVarId) (tac : String)
    (abstract := false) : TacticM Bool := do
  let nodes ← IO.mkRef 0
  let rec go (g : MVarId) : TacticM Bool := do
    if (← nodes.get) ≥ groundSplitMaxNodes then return false
    unless ← bud.replayCheck do return false
    nodes.modify (· + 1)
    -- 1. the minimal unsat core of the ground hypotheses (with `abstract`: of all hypotheses,
    -- quantified subformulas as atoms, `abstractedUnsatCore`)
    let minimal := (← nodes.get) == 1
    let r? ← if abstract then
        abstractedUnsatCore bud solver g (if minimal then #["--minimal-unsat-cores"] else #[])
          (smt.timeout.get (← getOptions) * 1000)
      else g.withContext do
      let mut facts : Array Fact := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.isLet then continue
        let ty ← instantiateMVars d.type
        if !(← isProp ty) || hasNestedQuant ty || ty.hasMVar then continue
        facts := facts.push { proof := d.toExpr, type := ty, origin := .fvar d.fvarId }
      let goalTy ← instantiateMVars (← g.getType)
      try
        let ((named, asserts), st) ← (buildProblem goalTy facts).run {}
        -- (the encoding's axioms may be quantified: `∀ x, f x ≥ 0` for a `Nat`-valued `f`)
        if asserts.any (·.hasQuant) then
          trace[smgmt.reconstruct] "ground split: quantified hypotheses"; return none
        let some (ms, _) ← bud.replayLimit (smt.timeout.get (← getOptions) * 1000) | return none
        -- (a minimal core at the root; below, cvc5's ordinary cores of the small problems are
        -- nearly minimal and much cheaper)
        let minimal := (← nodes.get) == 1
        let r ← runSolverM solver ms (renderScript st asserts solver) (isQuantified st asserts)
          (if minimal then #["--minimal-unsat-cores"] else #[])
        if r.status != "unsat" then
          trace[smgmt.reconstruct] "ground split: the solver says {r.status} ({facts.size} hypotheses)"; return none
        return some (named.filterMap fun nf =>
          if r.core.contains nf.name then (match nf.fact.origin with | .fvar id => some id | _ => none)
          else none)
      catch ex => trace[smgmt.reconstruct] "ground split: {ex.toMessageData}"; return none
    let some keepArr := r? | return false
    let keep : Std.HashSet FVarId := keepArr.foldl (·.insert ·) {}
    -- 2. only the core's hypotheses
    let g ← g.withContext do
      let mut toClear := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || keep.contains d.fvarId then continue
        if ← isProp d.type then toClear := toClear.push d.fvarId
      g.tryClearMany toClear
    -- 3. `grind`; otherwise split the largest disjunction of the core (on the GRASShopper VC:
    -- 29 nodes; the narrowest first: 101, a SAT solver's decision on the most frequent atom:
    -- more than 112)
    let best ← g.withContext do
      let mut best : Option (FVarId × Nat) := none
      for d in ← getLCtx do
        if d.isImplementationDetail || !keep.contains d.fvarId then continue
        let ty ← instantiateMVars d.type
        unless isGroundOr ty || (abstract && ty.cleanupAnnotations.isAppOfArity ``Or 2) do continue
        let w := exprSize ty
        if best.all (·.2 < w) then best := some (d.fvarId, w)
      return best
    if ← tryTacticStr bud g tac (limitMs? := some groundSplitStepMs) then return true
    let gs? : Option (Array MVarId) ← match best with
      | some (h, _) => try (fun cs => some (cs.map (·.mvarId))) <$> g.cases h catch _ => pure none
      | none => pure none
    let some gs := gs? | return false
    trace[smgmt.reconstruct] "ground split (node {← nodes.get}): {gs.size} cases"
    for sg in gs do
      unless ← go sg do return false
    return true
  let s ← saveState
  if ← go g then
    trace[smgmt.reconstruct] "ground split: closed with {← nodes.get} nodes"
    return true
  trace[smgmt.reconstruct] "ground split failed after {← nodes.get} nodes"
  s.restore
  return false

/--
The replay of an answer with the solver's skolems (`reconstruct`, `nSk > 0`) on goal `g`: the
solver's unsat core of the replay context as a ground problem — its closed quantified
subformulas as propositional atoms (as `smgmt_abstract_quantifiers` does), the skolems'
witnesses as constants — selects the hypotheses that `tacs` (ground `grind` stages) get. `grind`
has no clause learning, and these contexts have many disjunctive lemmas (Veil's FloodSet
`node_round2_settled`: 76 instances and lemmas, no proof in 3 s; cvc5: 30 ms). `false` (state
restored) if the problem is not unsat or no stage closes the core.
-/
def abstractedCore (bud : Budget) (solver : Solver) (g : MVarId) (tac : String) :
    TacticM Bool := do
  let s ← saveState
  let some core ← abstractedUnsatCore bud solver g | s.restore; return false
  -- the core's hypotheses only
  let keep : Std.HashSet FVarId := core.foldl (·.insert ·) {}
  let g' ← g.withContext do
    let mut toClear := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || keep.contains d.fvarId then continue
      if ← isProp d.type then toClear := toClear.push d.fvarId
    g.tryClearMany toClear
  -- `grind` on it, its quantified subformulas as atoms (also below propositional `if`s), with
  -- case splits guided by the solver (`groundSplit`)
  let tac := s!"((try simp only [Smgmt.Sk.ite_prop_eq] at *) <;> (try smgmt_abstract_quantifiers) <;> {tac})"
  if ← groundSplit bud solver g' tac (abstract := true) then
    trace[smgmt] "reconstructed by solver-guided case splits on the unsat core of the abstracted replay context"
    return true
  s.restore
  return false

/--
Replay the solver's instantiations in Lean and close the (now ground) goal `g`.
With `coreOnly`, only instances of facts in the unsat core are replayed, and the local
hypotheses outside the core are cleared: the solver's refutation does not use them, and a smaller
context makes `grind` faster and more robust. With `quick`, only the first stage (ground
reasoning, no E-matching) is tried. Returns `true` on success (the goal is then assigned).
-/
def reconstruct (bud : Budget) (g : MVarId) (named : Array NamedFact) (st : TransState)
    (res : SolverResult) (coreOnly : Bool) (plog : ProfileLog) (quick := false)
    (groundSat := false) (splitWith : Option Solver := none) (direct := false) :
    TacticM Bool := g.withContext do
  let s ← saveState
  if ← go then return true
  -- `assertHypotheses` assigned `g`: undo, so that the caller may try again
  s.restore
  return false
where
  go : TacticM Bool := g.withContext do
    let opts ← getOptions
    let tMap0 ← IO.monoNanosNow
    let byName : Std.HashMap String Fact := named.foldl (fun m nf => m.insert nf.name nf.fact) {}
    let coreSet : Std.HashSet String := res.core.foldl (·.insert ·) {}
    let coreFacts := res.core.filterMap (byName[·]?)
    let maxInst := smt.maxInstances.get opts
    let mut instHyps : Array Hypothesis := #[]
    let mut seenTys : Std.HashSet Expr := {}
    -- (building the reverse maps traverses every translated term: only when needed)
    let mapSk := smt.mapSkolems.get opts
    let needMap := (mapSk && !res.nested.isEmpty) || res.insts.any fun (q, ts) =>
      !ts.isEmpty && byName.contains q && (!coreOnly || coreSet.contains q)
    let ctx := if needMap then MapCtx.ofState st else { st }
    -- the solver's quantifier skolems as Lean witnesses (`skolemTerm`)
    let ctx ← if mapSk then ctx.withSkolems res.skolems else pure ctx
    let mut dropped := 0
    for (qid, tuples) in res.insts do
      let some f := byName[qid]? | continue
      if coreOnly && !coreSet.contains qid then continue
      let some tys ← valueBinderTypes f | continue
      for tup in tuples do
        if instHyps.size ≥ maxInst then break
        -- (mapping back can take long for many large instances)
        unless ← bud.replayCheck do
          trace[smgmt.reconstruct] "time budget exhausted while mapping instances back"
          return false
        if tup.size != tys.size then continue
        -- solver-internal symbols (e.g. `@quantifiers_skolemize_3`) have no Lean counterpart,
        -- except the quantifier skolems with `smt.mapSkolems` (`skolemTerm`)
        if tup.any (·.anyAtom fun a => isSolverInternal a && !ctx.skDefs.contains a) then
          dropped := dropped + 1
          trace[smgmt.reconstruct] "dropping instance {tup.toList} of {qid}: solver-internal symbol"
          continue
        let terms? ← (tup.zip tys).mapM (fun (s, ty) => toLean s ty) |>.run ctx
        -- (v4.35 branch: the numerals of terms rebuilt from solver constants, e.g. a `BitVec`
        -- literal `@OfNat.ofNat (BitVec 1) 0 (@BitVec.instOfNat (OfNat.ofNat 1) 0)`, in the form
        -- `normNumerals` gave the goal; v4.35's `grind` takes the two forms for different
        -- literals and builds a proof the kernel rejects, `Tests/BitVec.lean`)
        let terms := (terms?.filterMap id).map normNumerals
        if terms.size != tup.size then
          dropped := dropped + 1
          trace[smgmt.reconstruct] "could not map back instance {tup.toList} of {qid}"
          continue
        let some (prf, ty) ← instantiateFact f terms | continue
        if seenTys.contains ty then continue
        seenTys := seenTys.insert ty
        trace[smgmt.reconstruct] "instance of {qid}: {ty}"
        instHyps := instHyps.push { userName := Name.mkSimple s!"_smt_{qid}_{instHyps.size}", type := ty, value := prf }
    -- instances of the quantifiers nested in our formulas, and the properties of the skolems'
    -- witnesses (`nestedInstanceLemmas`, `skolemTerm`)
    let mut nSk : Nat := 0
    if mapSk then
      let mut lemmas := #[]
      for (q, tuples) in res.nested do
        unless ← bud.replayCheck do
          trace[smgmt.reconstruct] "time budget exhausted while mapping instances back"
          return false
        let (ls, d) : Array (Expr × Expr) × Nat ← (nestedInstanceLemmas q tuples).run ctx
        if d > 0 then trace[smgmt.reconstruct] "could not map back {d} instances of {q}"
        dropped := dropped + d
        lemmas := lemmas ++ ls
      -- (also the skolems that no instance mentions: the solver may have used their
      -- properties propositionally)
      for (a, d) in res.skolems.toArray.qsort (·.1 < ·.1) do
        if let .list (.atom "@quantifiers_skolemize" :: _) := d then
          discard <| (skolemTerm a).run ctx
      lemmas := lemmas ++ (← ctx.collected)
      if !res.skolems.isEmpty || !res.nested.isEmpty then
        let mut hs := instHyps.map (·.type) ++ lemmas.map (·.2)
        for d in ← getLCtx do
          if !d.isImplementationDetail && (← isProp d.type) then hs := hs.push d.type
        lemmas := lemmas ++ (← subformulaSkolemLemmas #[← g.getType] hs)
      let mut nl : Nat := 0
      for (prf, ty) in lemmas do
        if instHyps.size ≥ maxInst then break
        let ty ← instantiateMVars ty
        if seenTys.contains ty then continue
        -- (built by construction; checked, so that a bug costs this hypothesis, not the proof)
        let ok ← try
            Meta.check prf
            isDefEq (← inferType prf) ty
          catch _ => pure false
        unless ok do
          trace[smgmt.reconstruct] "ill-typed skolem lemma {ty}"
          continue
        seenTys := seenTys.insert ty
        trace[smgmt.reconstruct] "skolem/nested lemma: {ty}"
        instHyps := instHyps.push { userName := Name.mkSimple s!"_smt_sk_{instHyps.size}", type := ty, value := prf }
        nl := nl + 1
      if nl > 0 then trace[smgmt.reconstruct] "{nl} lemmas of nested quantifiers and skolems"
      nSk := nl
    let nInsts := instHyps.size
    -- ground (binder-free) global lemmas and term facts from the core must be available as
    -- hypotheses too: the solver reports no instantiation for them
    for f in coreFacts do
      if f.origin matches .fvar _ then continue
      let some tys ← valueBinderTypes f | continue
      unless tys.isEmpty do continue
      let some (prf, ty) ← instantiateFact f #[] | continue
      if seenTys.contains ty then continue
      seenTys := seenTys.insert ty
      instHyps := instHyps.push { userName := Name.mkSimple s!"_smt_fact_{instHyps.size}", type := ty, value := prf }
    plog.modify (·.push (s!"map back{if quick then " (quick)" else if coreOnly then " (core only)" else ""}: {instHyps.size} hyps{if dropped > 0 then s!", {dropped} dropped" else ""}",
      ((← IO.monoNanosNow) - tMap0).toFloat / 1e6))
    trace[smgmt.reconstruct] "replaying {instHyps.size} instances{if coreOnly then " (core only)" else ""}"
    let (instFVars, g') ← g.assertHypotheses instHyps
    -- with `coreOnly`: clear the local hypotheses outside the unsat core (`tryClearMany` keeps
    -- those that something else depends on)
    let g' ← if !coreOnly then pure g' else g'.withContext do
      let coreFVars : Std.HashSet FVarId := coreFacts.foldl (init := {}) fun acc f =>
        match f.origin with | .fvar id => acc.insert id | _ => acc
      let mut toClear := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || coreFVars.contains d.fvarId then continue
        if instFVars.contains d.fvarId then continue
        if ← isProp' d.type then toClear := toClear.push d.fvarId
      trace[smgmt.reconstruct] "clearing {toClear.size} hypotheses outside the unsat core"
      g'.tryClearMany toClear
    -- the skolems' witnesses (`Classical.epsilon` of whole formulas, nested) generalised to
    -- local constants: `grind` treats them as opaque terms anyway, and internalising them is slow
    let g' ← if nSk == 0 then pure g' else
      try generalizeTerms g' (·.isAppOfArity ``Classical.epsilon 3) catch _ => pure g'
    let coreNames := coreFacts.filterMap fun f => match f.origin with
      | .const n => some n | _ => none
    let coreNames := coreNames.foldl (fun (acc : Array Name) n => if acc.contains n then acc else acc.push n) #[]
    let lemmaList := ", ".intercalate (coreNames.toList.map constNameStr)
    -- 1. purely ground reasoning over the replayed instances (no E-matching at all);
    -- 2. `grind only`, which may also E-match local quantified hypotheses;
    -- 3. `grind only [core lemmas]`, for instances the solver did not report / we could not map.
    -- The translator interprets `min`/`max` natively but `grind only` does not: unfold them first,
    -- so that the trusted side has the same theory as the solver (`<;>`: `simp` may close the
    -- goal).
    let minMax ← g'.withContext do
      return hasMinMax (← instantiateMVars (← g'.getType)) ||
        (← getLCtx).any fun d => !d.isImplementationDetail && hasMinMax d.type
    let prelude := if minMax then
      "(try simp only [Nat.min_def, Nat.max_def, Int.min_def, Int.max_def] at *) <;> " else ""
    -- the same for constants interpreted by term handlers (`@[smt_replay]` rewrite rules), if
    -- the problem mentions one of them
    let replay := (← getSmtReplayLemmas).toList
    let useReplay ← if replay.isEmpty then pure false else g'.withContext do
      let heads ← replayHeads replay
      let mentions (e : Expr) : Bool := (e.find? fun x => match x with
        | .const n _ => heads.contains n | _ => false).isSome
      return mentions (← instantiateMVars (← g'.getType)) ||
        (← getLCtx).any fun d => !d.isImplementationDetail && mentions d.type
    -- (and the rewrite rules of the active theories and the `@[smt_inline]` equations used)
    let replay := (if useReplay then replay else []) ++ (st.replayRules ++ st.usedInlines).toList
    let prelude := if replay.isEmpty then prelude else
      s!"(try simp only [{", ".intercalate (replay.eraseDups.map constNameStr)}] at *) <;> {prelude}"
    let lim := smt.grindLimits.get opts
    let fallback := smt.ematchFallback.get opts
    let ground := s!"grind (ematch := 0) {lim} only"
    -- (E-matching needs quantifiers in the goal or hypotheses; without, `grind only` = stage 1;
    -- the replay rewrite rules may unfold a predicate into a `∀`)
    -- (and `grind` instantiates `match` equations by E-matching too: with `(ematch := 0)` it
    -- cannot relate `match x …` to `match 0 …` when `x = 0`)
    let quantHyps ← g'.withContext do
      return !replay.isEmpty || !st.matchEqnTypes.isEmpty || hasValueForall (← instantiateMVars (← g'.getType)) ||
        (← getLCtx).any fun d => !d.isImplementationDetail && hasValueForall d.type
    -- `grind` case-splits on an implication `p → q` only for arithmetic `p` unless `+splitImp`:
    -- replayed instances `A a → B a` sometimes need a split on `A a` (a ground stage with it is
    -- tried only when plain propagation fails, as it can branch much more)
    let groundImp := s!"grind (ematch := 0) +splitImp {lim} only"
    -- no instance of a quantified core fact could be replayed: the ground stages would only
    -- repeat what E-matching does anyway
    let noInsts := fallback && quantHyps && nInsts == 0 &&
      (← coreFacts.anyM fun f => do return (← valueBinderTypes f).any (!·.isEmpty))
    -- The ground check found the replayable instances satisfiable (with the ground facts and the
    -- goal): ground reasoning over them is unlikely to succeed (only where `grind` knows more
    -- than the translation, e.g. constructors of library types), E-matching comes first. Its
    -- stage `grind only` also does everything the plain ground stage does: only the stage with
    -- `+splitImp` is kept, after it. (`InstanceOfExpr_203`: 5.7 s of failing ground stages
    -- before E-matching succeeded.)
    let ematchFirst := groundSat && quantHyps && !noInsts
    -- (after the ground stage: the same with the closed quantified subformulas as
    -- propositional atoms, `Smgmt/Atoms.lean`; it fails at once if there are none)
    -- (with lemmas of nested quantifiers and skolems, whose formulas are such atoms: first, and
    -- also below propositional `if`s, rewritten into implications)
    let atoms := if nSk > 0 then
        s!"((try simp only [Smgmt.Sk.ite_prop_eq] at *) <;> smgmt_abstract_quantifiers; {ground})"
      else s!"(smgmt_abstract_quantifiers; {ground})"
    let atomStages := if quantHyps then #[atoms] else #[]
    let groundStages := if noInsts || ematchFirst then #[] else
      if nSk > 0 then atomStages ++ #[ground, groundImp] else #[ground] ++ atomStages ++ #[groundImp]
    -- (the whole goal's answer with skolems, `direct`: only the stages that close such replays,
    -- the fallback comes next)
    let attempts := if direct && nSk > 0 then atomStages ++ #[ground]
      else if quick then (if noInsts then #[] else #[ground] ++ atomStages)
      else if !fallback then (if nSk > 0 then atomStages ++ #[ground, groundImp] else #[ground, groundImp]) else groundStages ++
      (if quantHyps then #[s!"grind {lim} only"] else #[]) ++
      (if ematchFirst then #[groundImp] else #[]) ++
      (if coreNames.isEmpty then #[] else #[s!"grind {lim} only [{lemmaList}]"])
    let attempts := attempts.map fun t => (t, s!"({prelude}{t})")
    -- the theory's rewrite rules as E-matching lemmas (e.g. `(m.wr a v).rd b = …` at terms that
    -- only arise from the instances)
    let thyRules := (st.replayRules ++ st.usedInlines).toList.eraseDups
    let attempts := if quick || direct || !fallback || thyRules.isEmpty then attempts else
      let t := s!"grind {lim} only [{", ".intercalate (thyRules.map constNameStr)}]"
      attempts.push (t, s!"({prelude}{t})")
    -- the replay tactics of the active theories (e.g. an extensionality step), run before the
    -- rewriting and `grind`
    let attempts := if quick || direct then attempts else attempts ++ st.replayTactics.foldl (init := #[]) fun acc tac =>
      acc ++ #[ground, s!"grind {lim} only"].map fun t => (s!"{tac}; {t}", s!"(({tac}) <;> {prelude}{t})")
    -- (v4.35 branch) heterogeneous arithmetic (`isHeteroArith`), which the translation treats as
    -- uninterpreted and v4.35's `grind` mishandles (kernel-rejected proofs): first the stages on
    -- the goal with these terms generalised to fresh variables
    let (ts, hyps) ← g'.withContext do
      let mut ts := heteroArith (← instantiateMVars (← g'.getType))
      let mut hyps := #[]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          let ty ← instantiateMVars d.type
          if (ty.find? isHeteroArith).isSome then
            hyps := hyps.push d.fvarId
            ts := heteroArith ty ts
      return (ts, hyps)
    unless ts.isEmpty do
      let s ← saveState
      if let some (_, _, g'') ← observing? <| g'.generalizeHyp (ts.map ({ expr := · })) hyps then
        for (t, tac) in attempts do
          if ← profiled plog s!"{t}, {ts.size} heterogeneous terms generalised" <| tryTacticStr bud g'' tac then
            trace[smgmt] "reconstructed with `{tac}`, {ts.size} heterogeneous arithmetic terms generalised"
            return true
      s.restore
    -- lemmas of skolems and nested quantifiers: the unsat core of the abstracted context first
    if nSk > 0 && !quick then
      if ← profiled plog "abstracted core" <| abstractedCore bud .cvc5 g' s!"({prelude}{ground})" then
        return true
    -- many disjunctions, and instances that refute the problem (`splitWith`: from the ground
    -- check's core): case splits guided by the solver first (`groundSplit`)
    if let some solver := splitWith then
      if coreOnly && !quick && fallback && solver == .cvc5 then
        let nOrs ← g'.withContext do
          return (← getLCtx).foldl (init := 0) fun n d =>
            if !d.isImplementationDetail && isGroundOr d.type then n + 1 else n
        if nOrs ≥ groundSplitMinOrs then
          if ← profiled plog s!"ground split ({nOrs} disjunctions)" <|
              groundSplit bud solver g' s!"({prelude}{ground})" then
            trace[smgmt] "reconstructed by solver-guided case splits"
            return true
    for (t, tac) in attempts do
      if ← profiled plog t <| tryTacticStr bud g' tac then
        trace[smgmt] "reconstructed with `{tac}`"
        return true
    -- 4. equations between non-literal `Bool`s, which the solver decides by `Bool`'s two values
    -- (`p ≠ x`, `x ≠ c` give `p = c`) and `grind` does not: add the case splits `t = true ∨
    -- t = false` of their sides (`boolCaseHelpers`; a stage of its own, as the splits can make
    -- the stages above slower where they succeed without them)
    if !quick && !direct then
      let bs ← g'.withContext do
        let mut es := #[← instantiateMVars (← g'.getType)]
        for d in ← getLCtx do
          unless d.isImplementationDetail do es := es.push d.type
        boolCaseHelpers es
      unless bs.isEmpty do
        let hs := bs.mapIdx fun i (prf, ty) =>
          ({ userName := Name.mkSimple s!"_smt_bool_{i}", type := ty, value := prf } : Hypothesis)
        let (_, g'') ← g'.assertHypotheses hs
        for t in #[ground, groundImp] ++ (if fallback && quantHyps then #[s!"grind {lim} only"] else #[]) do
          let tac := s!"({prelude}{t})"
          if ← profiled plog s!"{t} + {hs.size} Bool case splits" <| tryTacticStr bud g'' tac then
            trace[smgmt] "reconstructed with `{tac}` and {hs.size} `Bool` case splits"
            return true
    -- 5. non-linear arithmetic, which the solver decides but `grind` does not: add sign rules of
    -- products and the range of `%` at the non-linear subterms (see `NL`)
    if coreOnly && !quick && !direct then
      let helpers ← g'.withContext do
        let mut es := #[← instantiateMVars (← g'.getType)]
        for d in ← getLCtx do
          unless d.isImplementationDetail do es := es.push d.type
        nonlinearHelpers es
      unless helpers.isEmpty do
        let hs := helpers.mapIdx fun i (prf, ty) =>
          ({ userName := Name.mkSimple s!"_smt_nl_{i}", type := ty, value := prf } : Hypothesis)
        let (_, g'') ← g'.assertHypotheses hs
        for t in #[ground, groundImp] ++ (if fallback && quantHyps then #[s!"grind {lim} only"] else #[]) do
          let tac := s!"({prelude}{t})"
          if ← profiled plog s!"{t} + {hs.size} non-linear facts" <| tryTacticStr bud g'' tac then
            trace[smgmt] "reconstructed with `{tac}` and {hs.size} non-linear facts"
            return true
    return false

/-- Reconstruction from one solver answer: first from the instances of the unsat core facts only
(in a context cleared of the other hypotheses), then — if that is a different problem — from all
instances in the full context. `instCore?`: the answer restricted to the unsat core of its ground
problem (`groundCheck`), replayed instead in the first step. -/
def reconstructAll (bud : Budget) (g : MVarId) (named : Array NamedFact) (st : TransState)
    (res : SolverResult) (plog : ProfileLog) (instCore? : Option SolverResult := none)
    (groundSat := false) (solver : Solver := .cvc5) : TacticM Bool := do
  -- (instances that refute the problem, by the ground check: their replay is not speculative,
  -- the time limits of a speculative attempt do not apply to it; it still leaves half of the
  -- remaining time to the replay of the original answer, `tokeneer_checkcardstate_7`)
  let budCore ← if instCore?.isSome && bud.uncappedTotal.isSome then do
      let b := bud.unspeculative
      b.capped ((← b.remainingMs) / 2)
    else pure bud
  if ← reconstruct budCore g named st (instCore?.getD res) (coreOnly := true) plog (groundSat := groundSat)
      (splitWith := instCore?.map fun _ => solver) then
    return true
  unless ← bud.replayCheck do return false
  let coreSet : Std.HashSet String := res.core.foldl (·.insert ·) {}
  let coreFVars : Std.HashSet FVarId := named.foldl (init := {}) fun acc nf =>
    match nf.fact.origin with
    | .fvar id => if coreSet.contains nf.name then acc.insert id else acc
    | _ => acc
  -- The hypotheses outside the core are not needed for the solver's proof; a quantified one
  -- may still help `grind`'s E-matching (when instances could not be mapped back).
  let otherHyps ← g.withContext do
    return (← getLCtx).any fun d =>
      !d.isImplementationDetail && !coreFVars.contains d.fvarId && hasValueForall d.type
  if otherHyps || res.insts.any (!coreSet.contains ·.1) then
    return ← reconstruct bud g named st res (coreOnly := false) plog (groundSat := groundSat)
  return false

/-- Is there a quantified fact in the unsat core for which the solver reported no instance? -/
def missingInstances (named : Array NamedFact) (res : SolverResult) : MetaM Bool := do
  for nf in named do
    unless res.core.contains nf.name do continue
    if res.insts.any fun (q, ts) => q == nf.name && !ts.isEmpty then continue
    if let some tys ← valueBinderTypes nf.fact then
      if !tys.isEmpty then return true
  return false

/-- The answer of the solver to the ground problem of an answer's instances (`groundCheck`). -/
inductive GroundCheck where
  /-- unsat: the answer restricted to the instances (and facts) in the ground problem's unsat core -/
  | core (res : SolverResult)
  /-- the instances we can replay do not refute the problem -/
  | sat
  | unknown

def GroundCheck.core? : GroundCheck → Option SolverResult
  | .core r => some r
  | _ => none

/--
Are the replayable instances of `res` (per fact, see `FactBinders.forFacts`), with the ground
facts and the goal, already contradictory? The solver answers the ground problem in which every
quantified fact is replaced by these instances (`FactBinders.groundProblem`); its unsat core
selects the instances to replay. cvc5 reports every instance it tried, and enumerative
instantiation many useless ones: replaying only the needed ones keeps `grind`'s problem small
(a Veil VC: 22 of 122 instances).
-/
def groundCheck (solver : Solver) (st : TransState) (fb : FactBinders) (asserts : Array SExpr)
    (res : SolverResult) (timeoutMs : Nat) (userArgs : Array String) : MetaM GroundCheck := do
  let (decls, gasserts, names) := fb.groundProblem st.usedNames asserts res.insts
  -- (range axioms of `Nat`-valued symbols as ground instances: `groundRangeAxioms`)
  let st' := { st with decls := st.decls ++ decls,
                       auxAsserts := groundRangeAxioms fb.declared st.auxAsserts gasserts }
  let script := renderScript st' gasserts solver
  trace[smgmt.script] "ground problem of the instances:\n{script}"
  -- (an auxiliary query: a solver error, e.g. on a term of the answer it cannot read back, only
  -- makes it inconclusive)
  let r ← try runSolverM solver timeoutMs script (isQuantified st' gasserts) (user := userArgs)
    catch ex => trace[smgmt] "ground check failed: {ex.toMessageData}"; return .unknown
  trace[smgmt] "ground check of the instances: {r.status}, core: {r.core}"
  if r.status == "sat" then return .sat
  if r.status != "unsat" then return .unknown
  let mut insts : Std.HashMap String (Array (Array SExpr)) := {}
  let mut core : Array String := #[]
  for n in r.core do
    match names.get? n with
    | some (q, t) =>
      unless insts.contains q do core := core.push q
      insts := insts.insert q (insts.getD q #[] |>.push t)
    | none => core := core.push n
  return .core { res with core, insts := core.filterMap fun q => insts.get? q |>.map (q, ·) }

/--
Do the instances of a solver's proof (`res.fromProof`: cvc5 with `smt.proofInstances` reports
only the instances its refutation uses) refute the problem by ground reasoning, as the ground
check (`groundCheck`) would find? Yes if they can all be replayed: every quantifier the solver
instantiated maps back to one of our facts (`fi`: no rewritten quantifier left over, none mapped
only approximately), no instance has a solver-internal symbol (a skolem; an arbitrary element is
fine), every instantiated fact has a quantifier-free body, and every quantified assertion of the
unsat core is such a fact with at least one instance (cvc5 can refute a quantified fact by
preprocessing, without an instance). Otherwise the ground check decides.
-/
def proofInstancesSuffice (fb : FactBinders) (asserts : Array SExpr) (res : SolverResult)
    (fi : FactInstances) : Bool := Id.run do
  if !res.fromProof || fi.unmapped || !fi.approx.isEmpty then return false
  -- (as `FactBinders.groundProblem`: an arbitrary element is replayable as a whole element)
  let replayable : SExpr → Bool
    | .atom e => isArbitraryElem e || !(e.startsWith "@" || isSolverInternal e)
    | t => !t.anyAtom fun a => a.startsWith "@" || isSolverInternal a
  for (_, ts) in res.insts do
    for t in ts do
      unless t.all replayable do return false
  let mut count : Std.HashMap String Nat := {}
  for (q, ts) in fi.exact do
    let some (vs, _, body) := fb.facts.get? q | return false
    if body.hasQuant || ts.any (·.size != vs.size) then return false
    count := count.insert q (count.getD q 0 + ts.size)
  let core : Std.HashSet String := res.core.foldl (·.insert ·) {}
  for a in asserts do
    let .list [.atom "assert", .list [.atom "!", f, .atom ":named", .atom q]] := a | continue
    if core.contains q && f.hasQuant && count.getD q 0 == 0 then return false
  return true

/-- The assertions of the problem restricted to the unsat core `core` (the unnamed auxiliary
assertions of the encoding stay). -/
def coreAsserts (asserts : Array SExpr) (core : Array String) : Array SExpr :=
  let cs : Std.HashSet String := core.foldl (·.insert ·) {}
  asserts.filter fun
    | .list [.atom "assert", .list [.atom "!", _, .atom ":named", .atom q]] => cs.contains q
    | _ => true

/-- z3's answer to the problem restricted to the unsat core `core` of its answer, with the
instances of our facts in its proof (`z3ProofInstances`) and its (possibly smaller) unsat core;
`none` if z3 does not prove it in time or fails. -/
def z3CoreProof (st : TransState) (fb : FactBinders) (asserts : Array SExpr) (core : Array String)
    (timeoutMs : Nat) : MetaM (Option SolverResult) := do
  let script := "(set-option :produce-proofs true)\n" ++
    renderScript st (coreAsserts asserts core) .z3 ++ "(get-proof)\n"
  trace[smgmt.script] "z3 proof of the unsat core:\n{script}"
  -- (without destructive equality resolution, which eliminates bound variables, so that the
  -- instances are complete; `recoverMissing` is only a fallback)
  let r ← try runSolverM .z3 timeoutMs script (user := #["rewriter.enable_der=false"])
    catch ex => trace[smgmt] "z3 proof failed: {ex.toMessageData}"; return none
  unless r.status == "unsat" do
    trace[smgmt] "z3 on the unsat core with proofs: {r.status}"; return none
  let .ok sexps := SExpr.parseAll r.raw | return none
  let insts := z3ProofInstances fb sexps
  return some { r with insts, core := if r.core.isEmpty then core else r.core, raw := "" }

/-- Why an attempt (`evalSmtMain`) failed. -/
structure AttemptFailure where
  err : MessageData := m!"smt: no attempt was made"
  /-- the solver proved the goal (in some phase), so the failure was the reconstruction's -/
  proved : Bool := false
  /-- the solver's last answer (`""`: none yet) and the unsat core of the last `unsat` -/
  status : String := ""
  core : Array String := #[]
  /-- the replay was skipped (`defer`) -/
  deferred : Bool := false
  /-- time (ms) of the solver's answer of a deferred replay -/
  solvedMs : Nat := 0
  /-- the counterexample of a final `sat` (`smt.counterexample`; also in `err`) -/
  cex : Option MessageData := none

/-- The problem of the last `sat` answer of an attempt (`evalSmtMain`), for its counterexample. -/
structure SatProblem where
  st : TransState
  asserts : Array SExpr
  /-- the configuration that answered: solver and options -/
  solver : Solver
  userArgs : Array String
  quantified : Bool
  solvedMs : Nat
  /-- the answer is the attempt's final one (the full problem's) -/
  final : Bool
  /-- the answer: `sat` or `unknown` -/
  status : String
  /-- the problem's goal and facts (`buildProblem`), for an encoding with SMT-LIB datatypes
  (`counterexample`) -/
  goalTy : Expr
  facts : Array Fact
  userGiven : Fact → Bool
  replayRules : Array Name
  replayTactics : Array String

/-- A replay failure that does not depend on the certificate (`Budget.proofDeadRef`): a hypothesis
without a bridge, a symbol, operator or sort without a reading, an encoding axiom without a proof,
too many steps (a larger problem's certificate has more). Such a failure in the cheap phase
repeats in the full one (a protocol's VCs: "cannot bridge", 4.4 s and 1.7 s; another's:
"unsupported operator `-`", `Tests/ProofReconRoute.lean`). -/
def proofFailureRepeats (msg : String) : Bool :=
  ["cannot bridge", "unsupported operator", "unknown symbol", "unknown sort", "cannot cast",
   "cannot pass a term", "the certificate has", "cannot prove the encoding axiom",
   "skolem without a skolemize step", "free variables"].any fun p => (msg.splitOn p).length > 1

/-- One attempt of the tactic on goal `g`. Returns `none` on success. With `defer`, an answer
whose replayable instances do not refute the problem (`groundCheck` says `sat`) and that has
instances with solver skolems is not replayed: the caller normalises the hypotheses first, which
is usually much cheaper than the E-matching such a replay needs. With `reaskDeferred := false`,
such an answer is deferred without asking the solver again without quantifier rewriting. -/
def evalSmtMain (only : Bool) (args : Array Term) (solver : Solver) (g : MVarId)
    (plog : ProfileLog) (bud : Budget) (defer := false) (reaskDeferred := true) (direct := false)
    (wholeSplits := false) :
    TacticM (Option AttemptFailure) :=
    g.withContext do
  let opts ← getOptions
  if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] main"
  let (userNames, userFacts) ← profiled plog "elab facts" <| elabFactArgs args
  -- local hypotheses
  let mut hyps : Array Fact := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← isProp ldecl.type then
      if userFacts.any (·.origin == .fvar ldecl.fvarId) then continue
      let ty ← instantiateMVars ldecl.type
      hyps := hyps.push { proof := ldecl.toExpr, type := ty, origin := .fvar ldecl.fvarId, forced := true }
      -- `h : Function.Injective f`: also the unfolded `∀`
      let tu ← unfoldPiHead ty
      if tu != ty then
        hyps := hyps.push { proof := ldecl.toExpr, type := tu, origin := .fvar ldecl.fvarId, forced := true }
  let goalTy ← instantiateMVars (← g.getType)
  let base := hyps ++ userFacts ++ #[{ proof := default, type := goalTy, origin := .term goalTy }]
  -- global lemmas: user-given ones (always), plus @[smt] ones (relevance filtered)
  let cands ← profiled plog "lemma candidates" do
    let mut cands : Array Name := #[]
    unless only do
      for n in (← getSmtLemmas).toList do
        cands := cands ++ (← try factsOfConst n catch _ => pure #[])
    return cands
  let cands := cands.filter (!userNames.contains ·)
  -- the facts registered in this file (the user's theory) and `@[smt always]` (`selectLemmas`)
  let expand (ns : NameSet) : MetaM NameSet := ns.toList.foldlM (init := {}) fun acc n => do
    return (← try factsOfConst n catch _ => pure #[]).foldl (·.insert ·) (acc.insert n)
  let preferred ← if only then pure {} else expand (← getSmtLocal)
  let always ← if only then pure {} else expand (← getSmtAlways)
  let guarded ← if only then pure {} else expand (← getSmtGuarded)
  -- Phases: first a cheap problem (strict relevance filter, one round of monomorphisation, i.e.
  -- lemmas only at the types occurring in the problem itself, and a short solver time limit),
  -- then the full problem. Most goals need few lemmas, and a smaller problem makes every step
  -- (monomorphisation, translation, solver, replay) faster. The cheap problem is a subset of the
  -- full one and the last phase is exactly the full problem, so the cheap phase can only cost
  -- time (at most `smt.fastTimeout`), never a solved goal.
  let rounds := smt.monoRounds.get opts
  let timeoutMs := smt.timeout.get opts * 1000
  -- (the whole goal of a goal that the split pipeline splits: `smt.wholeSolverWindow`; cvc5 can
  -- need much longer for it than for all the split problems together, Veil's PaxosFirstOrder
  -- `propose_choosable_proposal`: 5–7 s instead of 0.4 + 0.4–3 s)
  let wholeMs := smt.wholeSolverWindow.get opts
  -- (also `auto`'s proof route on such a goal, `smt.autoWindowed`)
  let windowed := (direct && wholeSplits) || smt.autoWindowed.get opts
  let timeoutMs := if windowed && wholeMs > 0 then min wholeMs timeoutMs else timeoutMs
  if windowed && wholeMs > 0 then
    trace[smgmt] "the whole goal: solver time limit {timeoutMs}ms (the split pipeline splits it)"
  let fastMs := smt.fastTimeout.get opts
  -- (monomorphisation rounds, strict relevance, solver time limit)
  let phases : List (Nat × Bool × Nat) :=
    if fastMs > 0 then [(min 1 rounds, true, min fastMs timeoutMs), (rounds, false, timeoutMs)]
    else [(rounds, false, timeoutMs)]
  -- size of the previous phase's problem, unless the solver timed out on it
  let mut prevFacts : Option Nat := none
  let mut fail : AttemptFailure := {}
  -- the problem of the last `sat` answer (its counterexample, after the phases)
  let mut lastSat : Option SatProblem := none
  -- set when a phase's problem is already the full one
  let mut fullDone := false
  for (r, strict, tl0) in phases do
    unless ← bud.check do break
    if fullDone then break
    -- (the certificate's replay failed in an earlier phase in a way that would repeat: `auto`
    -- goes on to the instance route, `proof` gives up)
    if smt.reconstruction.get opts == "proof" && solver == .cvc5 then
      if let some why ← bud.proofDeadRef.get then
        trace[smgmt] "the proof certificate route is not retried: {why}"
        if smt.autoProof.get opts then throwError "smt: auto: the proof certificate route failed: {why}"
        break
    let pfx := s!"[rounds {r}{if strict then ", strict" else ""}] "
    let forcedLemmas ← profiled plog s!"{pfx}mono (forced)" <|
      selectLemmas userNames base (relevance := false) (rounds := r)
    for n in userNames do
      unless forcedLemmas.any (·.origin == .const n) do
        warnUnusedFact (.const n) m!"no instance at the types of the problem"
    -- (the user-given lemmas are part of the problem for the relevance filter)
    let lemmas ← profiled plog s!"{pfx}relevance+mono" <|
      selectLemmas cands (base ++ forcedLemmas) (rounds := r) (strict := strict) (always := always)
        (preferred := preferred) (guarded := guarded)
    -- the theories active in the problem (`Smgmt/Theory.lean`): their axioms, replay rules, tactics
    let (thyFacts, replayRules, replayTactics) ←
      theoryContributions (base ++ forcedLemmas ++ lemmas) r
    -- polymorphic local facts are not supported: monomorphise trivially (they are fixed)
    let facts := hyps ++ userFacts ++ forcedLemmas ++ lemmas ++ thyFacts
    -- the same problem again (or a smaller one) can't do better, except with more time
    -- (a `sat` answer to it is then the final one)
    if prevFacts.any (facts.size ≤ ·) then
      lastSat := lastSat.map ({ · with final := true })
      continue
    -- the cheap problem is the full one (no lemma is selected, and none shares a constant with
    -- the problem, so none would be in later rounds either, as in Veil's VCs): solved once, with
    -- the full time limit (instead of a second time after a timeout of the cheap attempt).
    -- (Computing the full problem itself to compare can cost 50 ms with the lemma libraries.)
    let mut tlWant := tl0
    if strict && userNames.isEmpty && forcedLemmas.isEmpty && lemmas.isEmpty && thyFacts.isEmpty then
      unless ← profiled plog s!"{pfx}full problem size" <| anyCandidateShares cands base do
        tlWant := timeoutMs
        fullDone := true
    let userGiven (f : Fact) : Bool := match f.origin with
      | .const n => userNames.contains n
      | o => userFacts.any (·.origin == o)
    let ((named, asserts), st) ← profiled plog s!"{pfx}translate ({facts.size} facts)" <|
      (buildProblem goalTy facts userGiven).run { replayRules, replayTactics }
    if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] translated"
    let script := renderScript st asserts solver
    trace[smgmt.script] "{script}"
    if ← checkSortsOn opts then
      let errs := sortErrors st asserts
      unless errs.isEmpty do
        throwError "smt: translation bug, the SMT-LIB script is ill-sorted ({errs.size} errors):\n{"\n".intercalate (errs.toList.take 5)}"
    let dump := smt.dump.get opts
    let userArgs := splitSolverArgs (smt.solverArgs.get opts)
    -- (a debugging aid: a file that cannot be written costs a warning, not the proof)
    unless dump.isEmpty do
      try IO.FS.writeFile dump script
      catch ex => logWarningOnce m!"smt: cannot write the script to `smt.dump` ({dump}): {ex.toMessageData}"
    let quantified := isQuantified st asserts
    let portfolio := smt.portfolio.get opts && solver == .cvc5
    -- the solver's time limit, cut to the remaining budget
    let some (tl, cut) ← bud.limit tlWant | break
    -- finite model finding (`smt.solverArgs`) can run into the time limit on problems that cvc5's
    -- default strategy refutes at once, and vice versa: if it has not answered after
    -- `fmfStaggerMs`, the solver is also run without it, and the first answer wins (`race`)
    -- (an answer to the same query earlier in this call is reused, `Budget.cached`)
    let fmf := "--finite-model-find"
    let noFmf := userArgs.filter (· != fmf)
    -- `--enum-inst-interleave` (Veil passes it with `--finite-model-find`) likewise: with it,
    -- cvc5 needs > 60 s on the normalised problem of Veil's SCP
    -- `receive_accept_commit_intertwined_safe`, without it (E-matching before enumerative
    -- instantiation, our default) 0.5 s; on the full problem of FloodSet's
    -- `net_next_round_settled` it is the other way round (0.4 s, 22 s). With it in
    -- `smt.solverArgs`, cvc5 is also run with neither after `defaultStaggerMs`.
    let eii := "--enum-inst-interleave"
    let dfltArgs := noFmf.filter (· != eii)
    -- the race (`Smgmt/Portfolio.lean`): the solver; with `--finite-model-find`, cvc5 without
    -- it after `fmfStaggerMs`; with `smt.portfolio`, z3 after `smt.portfolioDelay`. The cvc5
    -- racers with `--produce-proofs` (`smt.proofInstances`): they report only the instances
    -- their refutation uses.
    let proofs := smt.proofInstances.get opts && solver == .cvc5 && quantified
    let mem := smt.solverMemory.get opts
    let solve (pArgs : Array String) (tl : Nat) : TacticM ((SolverResult × String) × Nat) := do
      let mut cfgs : Array (RaceCfg × String) := #[]
      let (c0, a0) ← solverCmd solver tl quantified (extra := pArgs) (user := userArgs) (memMB := mem)
      cfgs := cfgs.push ({ cmd := c0, args := a0, script, userArgs := !userArgs.isEmpty }, "")
      if quantified && solver == .cvc5 && userArgs.contains fmf then
        let (c, a) ← solverCmd solver tl quantified (extra := pArgs) (user := noFmf) (memMB := mem)
        cfgs := cfgs.push ({ cmd := c, args := a, script, delayMs := fmfStaggerMs, userArgs := !noFmf.isEmpty },
          s!"without {fmf}")
      if quantified && solver == .cvc5 && userArgs.contains eii then
        let (c, a) ← solverCmd solver tl quantified (extra := pArgs) (user := dfltArgs) (memMB := mem)
        let cfg : RaceCfg :=
          { cmd := c, args := a, script, delayMs := defaultStaggerMs, userArgs := !dfltArgs.isEmpty }
        cfgs := cfgs.push (cfg, s!"without {fmf} and {eii}")
      if portfolio then
        let (c, a) ← solverCmd .z3 tl quantified (memMB := mem)
        let delayMs := min (smt.portfolioDelay.get opts) (tl / 2)
        cfgs := cfgs.push ({ cmd := c, args := a, script := Thunk.mk fun _ => renderScript st asserts .z3, delayMs }, "z3")
      cfgs := #[cfgs[0]!] ++ (cfgs.extract 1 cfgs.size).qsort (·.1.delayMs < ·.1.delayMs)
      let key := s!"{repr solver} {portfolio} {pArgs} {userArgs}\n{script}"
      bud.cached key (limitMs := some tl) do
        if cfgs.size == 1 then do
          let run := runSolverM solver tl script quantified (extra := pArgs) (user := userArgs)
          -- (with proofs, a solver error is answered by the call without them, below)
          let r ← profiled plog s!"{pfx}solver ({tl}ms limit)" <| if pArgs.isEmpty then run else
            try run catch ex => do
              if ex.isInterrupt || ex.isRuntime then throw ex
              pure { status := "error", raw := ← ex.toMessageData.toString }
          pure ({ r with fromProof := !pArgs.isEmpty }, "")
        else do
          let label := ", ".intercalate (cfgs.toList.drop 1 |>.map fun (c, n) => s!"{n} after {c.delayMs}ms")
          let (r, w) ← profiled plog s!"{pfx}solver ({tl}ms limit; {label})" <| raceM (cfgs.map (·.1)) tl
          let n := cfgs[w]!.2
          if w > 0 then plog.modify (·.push (s!"{pfx}winner: {n}", 0))
          pure ({ r with fromProof := !pArgs.isEmpty && n != "z3" }, n)
    -- (cvc5 with a proof certificate, for `smt.reconstruction proof`; `auto` runs as `proof`,
    -- then as `instances`, see `evalSmtCore`)
    let recMode := smt.reconstruction.get opts
    -- (`proof`: the certificate with the answer; `auto`'s proof route (`smt.autoProof`): the
    -- instance route's options, whose answer is cached for it (`Budget.cached`), and the
    -- certificate by a second call on the unsat core: producing the certificate (elaborating the
    -- rewrite steps) can make cvc5 much slower, also `unknown` where it proves the goal without)
    -- (on a small problem, `auto` gets the certificate with the answer, in both routes)
    let small := script.length ≤ smt.autoCertSize.get opts
    if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"script {script.length} atoms {(st.decls ++ asserts).foldl (· + ·.atomCount) 0} facts {facts.size}"
    -- (`auto` on a small problem: the instance route first, whose replay with `grind` is
    -- usually faster than the certificate's; the proof route after it, `evalSmtCore`)
    if smt.autoProof.get opts && !smt.autoProofForce.get opts &&
        script.length ≤ smt.autoInstancesFirst.get opts then
      bud.deferredRef.set true
      throwError "smt: auto: the instance route first on a small problem"
    let autoProof := smt.autoProof.get opts && !small
    let wantProof := (recMode != "instances" || (smt.autoInstances.get opts && small)) &&
      solver == .cvc5 && !smt.trust.get opts && !autoProof
    if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] solve"
    let ((res, winner), solvedMs) ← solve (if wantProof then certArgs else if proofs then proofArgs else #[]) tl
    if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] solved {res.status}"
    -- (cvc5 failed with proofs, e.g. on a feature its proofs do not support, or ran out of
    -- memory: the same again without them)
    let retry := proofs && (res.status == "error" || res.memOut)
    let ((res, winner), solvedMs) ← if retry then do
        trace[smgmt] "solver with proofs: {if res.memOut then "out of memory" else res.raw}; again without proofs"
        let some (tl', _) ← bud.limit tlWant | pure ((res, winner), solvedMs)
        solve #[] tl'
      else pure ((res, winner), solvedMs)
    -- (the later cvc5 calls on this problem, with proofs if this one worked with them)
    let pArgs := if proofs && !retry then proofArgs else #[]
    if res.status == "error" then throwError res.raw
    trace[smgmt] "solver{if winner.isEmpty then "" else s!" ({winner})"}: {res.status}{if res.memOut then " (out of memory)" else ""}, core: {res.core}{if res.fromProof then s!", {res.insts.foldl (· + ·.2.size) 0} instances in its proof" else ""}"
    -- (a z3 answer: the portfolio's, or z3 as the solver, `smt.solver "z3"`, whose answer has no
    -- instances either and is replayed from z3's proof of the core likewise)
    let fromZ3 := winner == "z3" || solver == .z3
    -- (the later calls with the winner's options. With the user's `--finite-model-find` instead,
    -- the ground check answers `sat` instead of `unknown` on 17 of 159 ground problems of 20
    -- Veil VCs, and in 15–130 ms instead of running into its time limit on two; but a `sat`
    -- makes the answer's re-ask or its normalisation come first, which on these VCs costs more
    -- than it saves: 31.0 s instead of 30.2 s in all, `bench/veil-main/slow`.)
    let userArgs := if winner == s!"without {fmf}" then noFmf
      else if winner == s!"without {fmf} and {eii}" then dfltArgs else userArgs
    if res.timedOut && cut && !res.reused then bud.markExhausted
    prevFacts := if res.timedOut then none else some facts.size
    lastSat := if res.status == "sat" || res.status == "unknown" then
        some { st, asserts, solver := if fromZ3 then .z3 else solver,
               userArgs := if fromZ3 && solver != .z3 then #[] else userArgs, quantified, solvedMs,
               final := !strict || fullDone, status := res.status, goalTy, facts, userGiven,
               replayRules, replayTactics }
      else none
    unless res.status == "unsat" do
      -- (an earlier phase's `unsat` is kept as the reason of the failure)
      unless fail.proved do
        fail := { fail with
          err := m!"smt: solver returned `{res.status}`{if res.status == "sat" then " (the goal may be false, or more lemmas are needed)" else if res.memOut then s!" (out of memory, `smt.solverMemory` {mem} MB)" else ""}"
          status := res.status }
      continue
    bud.provedRef.set true
    if smt.trust.get opts then
      -- debugging/benchmarking only: trust the solver (and the translation), no reconstruction
      logWarning m!"smt.trust: the goal was closed by the axiom `Smgmt.smtTrusted`, WITHOUT a \
        proof checked by the Lean kernel. Trust mode is for debugging only: with it, it is easy \
        to prove `False` (a solver bug, a translation bug, or an encoding that differs from \
        Lean's semantics is enough). Remove `set_option smt.trust true` to get a real proof."
      g.assign (mkApp (mkConst ``smtTrusted) (← g.getType))
      return none
    -- the proof certificate (`smt.reconstruction`): cvc5's proof, replayed step by step
    -- (`auto` on a large problem: the instance route's attempt on the whole goal first, capped,
    -- on this (cached) answer; the certificate after it, `evalSmtCore`)
    -- (not after z3's answer: the instance route needs a proof of it, z3's or cvc5's, and the
    -- certificate cvc5's: Veil's PaxosFirstOrder `decide_coherence`)
    if recMode != "instances" && solver == .cvc5 then
      let facts : Std.HashMap String Expr := named.foldl (init := {}) fun m nf => m.insert nf.name nf.fact.proof
      -- (a z3 answer, or `auto`: cvc5's proof of the unsat core)
      let out? ← if !fromZ3 && !autoProof then pure (some res.raw) else do
        -- (a quarter of what is left at most: after a failure, the instances need the rest)
        let quarter := (← bud.remainingMs) / 4
        let some (pMs, _) ← bud.limit (min quarter (min tl (max 1000 (2 * solvedMs)))) | pure none
        let ca := coreAsserts asserts res.core
        let cs := renderScript st ca solver
        -- (cached: `auto` comes back to this answer after the instance route's whole-goal attempt)
        let ((r, _), _) ← bud.cached s!"core certificate {repr solver} {userArgs}\n{cs}" (limitMs := some pMs) do
          let r ← profiled plog s!"{pfx}cvc5 proof of the unsat core ({pMs}ms limit)" <|
            try runSolverM solver pMs cs (isQuantified st ca) (extra := certArgs) (user := userArgs)
            catch ex => do trace[smgmt] "solver failed: {ex.toMessageData}"; pure { status := "unknown" }
          pure (r, "")
        pure (if r.status == "unsat" then some r.raw else none)
      if let some out := out? then
        -- (`auto`, a large certificate: the instance route's attempt on the whole goal first,
        -- capped, on this (cached) answer; the certificate after it, `evalSmtCore`. Not after z3's
        -- answer: the instance route needs a proof of it, z3's or cvc5's, and the certificate
        -- cvc5's, Veil's PaxosFirstOrder `decide_coherence`. A protocol benchmark: certificates of
        -- 1 000–1 400 steps, 0.5 s to replay; the whole-goal attempt 0.1 s.)
        let ws := smt.autoWholeFirstSteps.get opts
        -- (the steps the replay would process, by a scan of the certificate's lines: a
        -- certificate above `smt.proofMaxSteps` is rejected before it is read, and `auto` goes
        -- to the instance route at once, without its capped whole-goal attempt first: scaling's
        -- `scale_unroll_256`, 9 581 steps, read and rejected after that attempt, out of budget)
        let nSteps := Proof.certificateSteps out
        let maxSteps := smt.proofMaxSteps.get opts
        if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then Smgmt.Proof.dbgLog s!"certificate steps {nSteps}"
        -- (`auto`, a large certificate: the instance route first, with the whole budget; the
        -- certificate only if that fails, `evalSmtCore`)
        let am := smt.autoProofMaxSteps.get opts
        if smt.autoProof.get opts && !smt.autoProofForce.get opts && !fromZ3 && am > 0 &&
            nSteps > am && (maxSteps == 0 || nSteps ≤ maxSteps) then
          trace[smgmt] "auto: a certificate of {nSteps} steps (`smt.autoProofMaxSteps` {am}): the instance route first"
          bud.deferredRef.set true
          throwError "smt: auto: the instance route first on a certificate of {nSteps} steps"
        if smt.autoProof.get opts && !smt.autoProofForce.get opts && smt.autoWholeFirst.get opts > 0 &&
            smt.pipeline.get opts == "whole" && !fromZ3 && (ws == 0 || nSteps > ws) &&
            (maxSteps == 0 || nSteps ≤ maxSteps) then
          bud.wholeFirstRef.set true
          throwError "smt: auto: the instance route's whole goal first"
        -- (`auto` runs this as `proof` with the replay steps ending at half of the budget)
        let now ← IO.monoMsNow
        let dl := now + ((← bud.replayLimit 0).map (·.1)).getD 0
        let r ← if maxSteps > 0 && nSteps > maxSteps then
            pure (Except.error m!"smt proof: the certificate has {nSteps} steps (`smt.proofMaxSteps` {maxSteps})")
          else
            profiled plog s!"{pfx}proof replay" <| withIsolatedHeartbeats <|
              withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <|
              Proof.reconstructFromProof g st asserts facts out dl
                (stepMs := smt.proofStepTimeout.get opts) (fallbackOn := smt.proofFallback.get opts)
                (auxSteps := smt.proofAuxSteps.get opts) (maxSteps := maxSteps)
        match r with
        | .ok (pf, stats) =>
          trace[smgmt] "proof replayed: {stats.steps} steps, {stats.fallbacks} by fallback tactics, {stats.scopeScanned} locals scanned by the scopes"
          let fb := stats.byRule.filter (·.2.2 > 0) |>.map fun (r, _, f) => s!"{r}×{f}"
          trace[smgmt] "fallbacks: {", ".intercalate fb.toList}; ms: {stats.times}"
          trace[smgmt.proof] "rules: {stats.byRule.map fun (r, n, f) => s!"{r} {n}/{f}"}"
          g.assign pf
          return none
        | .error msg =>
          trace[smgmt] "proof replay failed: {msg}"
          let msgS ← msg.toString
          if proofFailureRepeats msgS then bud.proofDeadRef.set (some msgS)
          if recMode == "proof" then
            fail := { err := m!"smt: the solver proved the goal (unsat core: {res.core}), but the replay of its proof failed: {msg}", proved := true, status := "unsat", core := res.core }
            continue
      else if recMode == "proof" then
        -- (`auto`: cvc5 could not prove the unsat core of z3's answer in its time limit; in the
        -- next phase, with more facts, it would hardly do better: the instance route next, which
        -- replays z3's proof of the core. A distributed-protocol VC: 2.5 s instead of
        -- master's 0.55 s, the second phase solved and its core tried for 1 s)
        if smt.autoProof.get opts && fromZ3 then
          bud.proofDeadRef.set (some "no proof certificate for z3's answer (cvc5 on its unsat core)")
        fail := { err := m!"smt: the solver proved the goal, but no proof certificate was obtained (z3's answer)", proved := true, status := "unsat", core := res.core }
        continue
    -- cvc5's preprocessing can refute a quantified fact without instantiating it (e.g. variable
    -- elimination turns `∀ x, x ≥ 0 → x < 0` into `false`), or rewrite it into different
    -- quantifiers (miniscoping pulls ground parts out of `∀ x, b ∧ p x → q x` and splits
    -- variable-disjoint disjunctions) whose instances are reported under those quantifiers'
    -- bodies instead of our `:qid`. The latter are mapped back to our facts (`forFacts`), and the
    -- ground check tells whether the replayable instances suffice; if not, cvc5 is asked again
    -- without those rewrites.
    let mapSk := smt.mapSkolems.get opts
    let reaskOpts := #["--no-var-elim-quant", "--no-var-ineq-elim-quant", "--miniscope-quant=off",
      "--cond-var-split-quant=off"]
    -- (the question was answered already: allow a few times the time of the first answer)
    let reaskMs := min tl (max 1000 (3 * solvedMs))
    let cvc5q := solver == .cvc5 && quantified
    -- the instances per fact (also those of quantifiers cvc5 rewrote), and whether the ones we
    -- can replay refute the problem (`groundCheck`)
    let fb := FactBinders.ofProblem st.decls asserts
    -- a z3 answer (`smt.portfolio`) has no instances: those of z3's proof of the unsat core
    -- (`smt.portfolioReplay`); cvc5 on the core is the re-ask below
    let replayMode := smt.portfolioReplay.get opts
    let res ← if !(fromZ3 && quantified && (replayMode == "proof" || replayMode == "auto")) then pure res else do
      let some (pMs, _) ← bud.limit reaskMs | pure res
      let some r ← profiled plog s!"{pfx}z3 proof of the core ({pMs}ms limit)" <|
          z3CoreProof st fb asserts res.core pMs | pure res
      trace[smgmt] "z3 proof of the core: {r.insts.foldl (· + ·.2.size) 0} instances of {r.insts.size} facts, core: {r.core}"
      pure r
    let check (res : SolverResult) : TacticM (SolverResult × Bool × GroundCheck) := do
      if !cvc5q then return (res, false, .unknown)
      let fi := fb.forFacts res (keepSkolems := mapSk)
      let res' := { res with insts := fi.exact, nested := if mapSk then fi.nested else #[] }
      -- the instances of the solver's proof, all replayable: they refute the problem (the
      -- ground check would say so, and select from them)
      if res.fromProof && proofInstancesSuffice fb asserts res fi then
        -- (v4.35 branch, `smt.groundCheckProofInstances`) the ground check selects from them
        if smt.groundCheckProofInstances.get opts then
          if let some (gcMs, _) ← bud.limit (min tl (max 1000 (2 * solvedMs))) then
            let gc ← profiled plog s!"{pfx}ground check of the proof's instances" <|
              groundCheck solver st fb asserts res' gcMs userArgs
            if let .core r := gc then
              trace[smgmt] "ground check of the {fi.exact.foldl (· + ·.2.size) 0} instances of the solver's proof: {r.insts.foldl (· + ·.2.size) 0} in its core"
              return (r, false, .core r)
        trace[smgmt] "ground check skipped: the {fi.exact.foldl (· + ·.2.size) 0} instances of the solver's proof are replayable"
        plog.modify (·.push (s!"{pfx}ground check skipped (proof instances)", 0))
        return (res', false, .core res')
      let some (gcMs, _) ← bud.limit (min tl (max 1000 (2 * solvedMs)))
        | return (res', fi.unmapped, .unknown)
      let gc ← profiled plog s!"{pfx}ground check of the instances" <|
        groundCheck solver st fb asserts { res' with insts := fi.exact ++ fi.approx } gcMs userArgs
      return (res', fi.unmapped, gc)
    -- instances with solver skolems: replaying such an answer needs E-matching (if it works at
    -- all), normalising the hypotheses gives instances without them. (A proof's instance of a fact
    -- with a nested quantifier: the proof goes on with that instance's skolem or instances,
    -- which cvc5 does not always report, as in Veil's ReliableBroadcast VCs.)
    let skolems (r : SolverResult) : Bool := r.insts.any fun (q, ts) =>
      ts.any (·.any hasSolverSymbol) ||
        (r.fromProof && !ts.isEmpty && (fb.facts.get? q).any (·.2.2.hasQuant))
    let sk := skolems res
    -- Quick replay: few instances, all of them our facts' own (no solver skolems, nothing cvc5
    -- rewrote): replayed at once by ground reasoning, before (and instead of) the ground check,
    -- which costs a solver call (the usual case on Veil's VCs: 1–10 instances). If that fails,
    -- the ground check and the full replay follow.
    if cvc5q && !sk then
      let fi := fb.forFacts res
      let n := fi.exact.foldl (· + ·.2.size) 0
      -- (instances of a proof that suffice: no ground check either, and the full replay below
      -- starts with the quick replay's stage)
      if !fi.unmapped && fi.approx.isEmpty && n ≤ quickReplayMax &&
          !proofInstancesSuffice fb asserts res fi then
        if ← reconstruct bud g named st { res with insts := fi.exact } (coreOnly := true) plog
            (quick := true) then
          return none
    -- The whole goal (`direct`, `smt.pipeline "whole"`): an answer whose instances mention the
    -- solver's quantifier skolems, or that instantiates quantifiers nested in our formulas, is
    -- replayed at once, with those mapped back (`skolemTerm`, `nestedInstanceLemmas`); the ground
    -- check (which leaves them out) and the re-ask without quantifier rewriting are skipped. If
    -- the replay fails, the caller falls back to the split and normalised problems.
    if direct && cvc5q && mapSk then
      let fi := fb.forFacts res (keepSkolems := true)
      if sk || !fi.nested.isEmpty then
        let mut cand : SolverResult := { res with insts := fi.exact, nested := fi.nested }
        -- Variables that cvc5's prenexing and miniscoping copied (`BOUND_VARIABLE_k`) are mapped
        -- to ours by a heuristic (`SkMap.qBinders`); without those rewrites (and with cvc5's
        -- default strategy, `--finite-model-find` can be slow without miniscoping) there are
        -- none: on Veil's `node_recv2_*` and FloodSet VCs the answer takes 20–70 ms.
        let renamed (r : SolverResult) (fi : FactInstances) : Bool :=
          r.skolems.toArray.any (·.2.anyAtom (·.startsWith "BOUND_VARIABLE")) ||
            fi.nested.any (·.1.anyAtom (·.startsWith "BOUND_VARIABLE"))
        if renamed res fi then
          if let some (rMs, _) ← bud.limit reaskMs then
            let opts' := reaskOpts.push "--prenex-quant=none"
            let r2 ← profiled plog s!"{pfx}solver, no quantifier rewriting nor prenexing ({rMs}ms limit)" <|
              try do
                let ((r, _), _) ← bud.cached s!"{repr solver} {opts'} {dfltArgs}\n{script}"
                  (return (← runSolverM solver rMs script quantified opts' dfltArgs, ""))
                pure r
              catch ex => do trace[smgmt] "solver failed: {ex.toMessageData}"; pure { status := "unknown" }
            trace[smgmt] "solver (no quantifier rewriting nor prenexing): {r2.status}, core: {r2.core}"
            if r2.status == "unsat" then
              let fi2 := fb.forFacts r2 (keepSkolems := true)
              cand := { r2 with insts := fi2.exact, nested := fi2.nested }
        trace[smgmt] "replaying with the solver's skolems and nested instances mapped back"
        if ← reconstruct bud g named st cand (coreOnly := true) plog (direct := true) then
          return none
        let err := m!"smt: the solver proved the goal (unsat core: {res.core}), but reconstruction failed. Try `set_option trace.smgmt.reconstruct true`."
        return some { err, proved := true, status := "unsat", core := res.core, solvedMs }
    -- The whole goal of a goal that the split pipeline splits, and an answer that needs neither
    -- the skolem mapping nor nested instances: its replay (ground check, re-ask, E-matching) is
    -- left to the smaller split problems, unless the instances of the solver's proof suffice
    -- (then it is ground). (Veil's VerticalPaxos `propose_complete_choosable_decision`: the
    -- replay ran into the 2-s window, E-matching, before the split problems were solved in 0.1 s.)
    if direct && wholeSplits then
      let fi := fb.forFacts res (keepSkolems := mapSk)
      unless cvc5q && res.fromProof && proofInstancesSuffice fb asserts res fi do
        trace[smgmt] "the whole goal's answer needs no skolem mapping: left to the split problems"
        plog.modify (·.push ("whole goal: answer left to the split problems", 0))
        let err := m!"smt: the solver proved the whole goal (unsat core: {res.core}), its replay is left to the split problems"
        return some { err, proved := true, status := "unsat", core := res.core, solvedMs }
    let (res, unnamed, gc) ← check res
    -- replay an answer (`none`: deferred, see `evalSmtMain`). (Without solver skolems, the
    -- re-ask comes first, `reaskFirst`: an answer whose instances still do not refute the
    -- problem is deferred too; its replay needs E-matching, which can take the whole budget on
    -- large problems, and normalisation usually gives instances that do, e.g. by pulling a `∀`
    -- out of a disjunction, GRASShopper's `insert_postcondition_of_insert_49_4`.)
    let replay (r : SolverResult) (gc : GroundCheck) (_sk : Bool) : TacticM (Option Bool) := do
      if defer && !reaskDeferred && gc matches .sat then return none
      return some (← reconstructAll bud g named st r plog gc.core? (groundSat := gc matches .sat)
        (solver := solver))
    -- (`none`: no unsat answer, otherwise the outcome of its `replay`)
    let reask : TacticM (Option (Option Bool)) := do
      let some (reaskMs, _) ← bud.limit reaskMs | return none
      let res' ← if fromZ3 then
          -- a z3 answer: cvc5 (with its instances) on z3's unsat core
          if !(replayMode == "cvc5" || replayMode == "auto") then return none
          let ca := coreAsserts asserts res.core
          profiled plog s!"{pfx}cvc5 on the z3 core ({reaskMs}ms limit)" <|
            try do
              let q := isQuantified st ca
              let pa := if q then pArgs else #[]
              let r ← runSolverM solver reaskMs (renderScript st ca solver) q (extra := pa) (user := userArgs)
              pure { r with fromProof := !pa.isEmpty }
            catch ex => do trace[smgmt] "solver failed: {ex.toMessageData}"; pure { status := "unknown" }
        else
          profiled plog s!"{pfx}solver, no quantifier rewriting ({reaskMs}ms limit)" <|
            try do
              let ((r, _), _) ← bud.cached s!"{repr solver} {reaskOpts} {pArgs} {userArgs}\n{script}"
                (return (← runSolverM solver reaskMs script quantified (reaskOpts ++ pArgs) userArgs, ""))
              pure { r with fromProof := !pArgs.isEmpty }
            catch ex => do trace[smgmt] "solver failed: {ex.toMessageData}"; pure { status := "unknown" }
      trace[smgmt] "solver ({if fromZ3 then "cvc5 on the z3 core" else "no quantifier rewriting"}): {res'.status}, core: {res'.core}"
      if res'.status != "unsat" then return none
      let sk' := skolems res'
      let (res', _, gc') ← check res'
      return some (← replay res' gc' sk')
    -- cvc5's rewriter can refute a fact with an instantiation of its own, which only the
    -- elaborated proof shows: `∀ x y, f x = y` is split into `∀ x, ∀ y, y = f x`, and the inner
    -- quantifier is false at `y := f x - 1` (variable elimination); without that rewrite cvc5
    -- answers `unknown` (it tries `y := 0` only). The answer with the proof elaborated
    -- (`--check-proofs`, not checked) reports these instances (mapped back by `forFacts`, the
    -- free `x` at an arbitrary element), unless the first answer came with a certificate
    -- (`wantProof`: elaborated already). Tests/QuantifiedInstance.lean.
    let elaborated : TacticM (Option (Option Bool)) := do
      unless cvc5q && !fromZ3 && !wantProof && !pArgs.isEmpty do return none
      let some (eMs, _) ← bud.limit reaskMs | return none
      let eArgs := pArgs ++ elaborateArgs
      let r ← profiled plog s!"{pfx}solver, instances of the elaborated proof ({eMs}ms limit)" <|
        try do
          let ((r, _), _) ← bud.cached s!"{repr solver} {eArgs} {userArgs}\n{script}"
            (return (← runSolverM solver eMs script quantified eArgs userArgs, ""))
          pure { r with fromProof := true }
        catch ex => do trace[smgmt] "solver failed: {ex.toMessageData}"; pure { status := "unknown" }
      trace[smgmt] "solver (elaborated proof): {r.status}, core: {r.core}, {r.insts.foldl (fun n x => n + x.2.size) (0 : Nat)} instances"
      if r.status != "unsat" then return none
      let (r, _, gc) ← check r
      return some (← replay r gc (skolems r))
    -- the re-ask, then (if it gave no replayed or deferred answer) the elaborated proof's instances
    let reask : TacticM (Option (Option Bool)) := do
      match ← reask with
      | some (some true) => return some (some true)
      | some none => return some none
      | r => return (← elaborated).orElse fun _ => r
    -- The answer's replayable instances do not refute the problem (they need solver skolems, or
    -- are reported under quantifiers we cannot map back): ask again without quantifier
    -- rewriting first (the replay of this answer would likely fail, and slowly). If the ground
    -- check is inconclusive: the same if some instances could not be mapped back, otherwise after
    -- a failed replay if a core fact has no instances.
    let reaskFirst := cvc5q && match gc with | .sat => true | .unknown => unnamed | .core _ => false
    let errProved := m!"smt: the solver proved the goal (unsat core: {res.core}), but reconstruction failed. Try `set_option trace.smgmt.reconstruct true`."
    -- an answer that needs solver skolems, deferred without `reaskDeferred` (the attempt on the
    -- original problem): the re-ask would only remove the quantifier rewriting, not the
    -- skolemisation, and can take as long as the first answer. The normalised problem comes next,
    -- and the original attempt — with the re-ask — after it if that fails. (In the speculative
    -- attempt on the normalised problem, the re-ask often gives an answer without skolems.)
    if defer && !reaskDeferred && sk && gc matches .sat then
      return some { err := errProved, proved := true, status := "unsat", core := res.core, deferred := true, solvedMs }
    if reaskFirst then
      match ← reask with
      | some (some true) => return none
      | some none => return some { err := errProved, proved := true, status := "unsat", core := res.core, deferred := true, solvedMs }
      | _ => pure ()
    match ← replay res gc sk with
    | some true => return none
    | some false => pure ()
    | none => return some { err := errProved, proved := true, status := "unsat", core := res.core, deferred := true, solvedMs }
    -- (a z3 answer whose proof's instances did not suffice: cvc5's on the core next)
    if !reaskFirst && cvc5q && ((fromZ3 && replayMode == "auto") ||
        (gc matches .unknown && (← missingInstances named res))) then
      if (← reask) == some (some true) then return none
    -- The replay of the instances of cvc5's proof failed: the solver's answer without proofs,
    -- with every instance it tried. Instances of facts outside the unsat core can help `grind`'s
    -- E-matching in the full context (the default library's `(l.insert a).all f = (f a &&
    -- l.all f)`, `Tests/Basic.lean`).
    if res.fromProof then
      if let some (tl', _) ← bud.limit tlWant then
        let ((r, _), _) ← solve #[] tl'
        trace[smgmt] "solver (without proofs): {r.status}, core: {r.core}"
        if r.status == "unsat" then
          let (r, _, gc) ← check r
          match ← replay r gc (skolems r) with
          | some true => return none
          | some false => pure ()
          | none => return some { err := errProved, proved := true, status := "unsat", core := res.core, deferred := true, solvedMs }
    fail := { err := errProved, proved := true, status := "unsat", core := res.core }
  -- the solver's final answer is `sat`: its model, a counterexample (`smt.counterexample`)
  if let some sp := lastSat then
    if sp.final && sp.status == "sat" && fail.status == "sat" && !fail.proved &&
        smt.counterexample.get opts then
      let msg ← profiled plog "counterexample" <| counterexample sp
      fail := { fail with err := msg, cex := some msg }
    -- `unknown`: a candidate model, searched for only if the call fails with this message
    -- (`evalSmtCore`), shown only if its check confirms it (`smt.counterexampleUnknownTimeout`)
    if sp.final && sp.status == "unknown" && fail.status == "unknown" && !fail.proved &&
        smt.counterexample.get opts && smt.counterexampleUnknownTimeout.get opts > 0 then
      let target ← instantiateMVars (← g.getType)
      bud.unknownRef.set (some (← fail.err.toString,
        unknownCandidate sp (← getLCtx) (← getLocalInstances) target))
  return some fail
where
  /-- A counterexample for the goal (local context `lctx`, target `target`) of the problem of
  `sp`, whose answer was `unknown`: candidate models of the same problem (cvc5 with
  `--finite-model-find`, z3), and of the problem with SMT-LIB datatypes if it has abstract
  inductive types (`datatypesModel`), each solver call an equal share of what is left of
  `smt.counterexampleUnknownTimeout`; a candidate's check gets `smt.counterexampleTimeout`
  (what is left of it). The message only of a confirmed one. -/
  unknownCandidate (sp : SatProblem) (lctx : LocalContext) (insts : LocalInstances)
      (target : Expr) : MetaM (Option MessageData) := do
    let opts ← getOptions
    let t0 ← IO.monoMsNow
    let solverEnd := t0 + smt.counterexampleUnknownTimeout.get opts
    let checkEnd := solverEnd + smt.counterexampleTimeout.get opts
    let g := (← mkFreshExprMVarAt lctx insts target).mvarId!
    let fmf := "--finite-model-find"
    -- (problem, solver, its options)
    let mut cands : Array (TransState × Array SExpr × Solver × Array String) := #[]
    if ← Cex.hasAbstractInductive sp.st then
      let opts' := smt.datatypesLibrary.set (smt.datatypes.set opts "smt") true
      let dt? ← tryCatchRuntimeEx (withOptions (fun _ => opts') do
          let ((_, asserts), st) ← (buildProblem sp.goalTy sp.facts sp.userGiven).run
            { replayRules := sp.replayRules, replayTactics := sp.replayTactics }
          pure (some (st, asserts)))
        fun ex => do if ex.isInterrupt then throw ex else pure none
      if let some (st, asserts) := dt? then
        cands := cands.push (st, asserts, .z3, #[]) |>.push (st, asserts, .cvc5, #[fmf])
    unless sp.solver == .cvc5 && sp.userArgs.contains fmf do
      cands := cands.push (sp.st, sp.asserts, .cvc5, #[fmf])
    cands := cands.push (sp.st, sp.asserts, .z3, #[])
    let mut left := cands.size
    for (st, asserts, solver, user) in cands do
      let now ← IO.monoMsNow
      left := left - 1
      if now + 100 ≥ solverEnd then break
      let limitMs := (solverEnd - now) / (left + 1)
      let quantified := isQuantified st asserts
      let run (script : String) : MetaM SolverResult := do
        try runSolverM solver limitMs script quantified (user := user)
        catch ex =>
          if ex.isInterrupt || ex.isRuntime then throw ex
          pure { status := "error", raw := ← ex.toMessageData.toString }
      let r ← tryCatchRuntimeEx (do
          let now ← IO.monoMsNow
          let checkMs := min (smt.counterexampleTimeout.get opts) (checkEnd - min checkEnd (now + limitMs))
          withOptions (smt.counterexampleTimeout.set · checkMs) <|
            counterexampleMessage g st bud.origin (fun ts => renderScript st asserts solver (some ts)) run
              (accept := fun s => s == "sat" || s == "unknown"))
        fun ex => do if ex.isInterrupt then throw ex else pure (none, m!"")
      match r with
      | (some (.confirmed _), msg) =>
        trace[smgmt.counterexample] "`unknown`: a candidate model of {repr solver} {user} is a counterexample"
        return some msg
      | (v, msg) =>
        trace[smgmt.counterexample] "`unknown`: no counterexample from {repr solver} {user}: {if v.isNone then msg else m!"not confirmed"}"
    return none
  /-- The counterexample message for the `sat` problem `sp` of goal `g` (cached per call: `auto`
  comes back to the same problem). The model query gets a few times the time of the answer
  (at most `smt.timeout`); it and the check (`smt.counterexampleTimeout`) are not limited by
  the budget: they come after the final answer. -/
  counterexample (sp : SatProblem) : TacticM MessageData := do
    let opts ← getOptions
    let key := renderScript sp.st sp.asserts sp.solver
    if let some m := (← bud.cexCache.get)[key]? then return m
    let limitMs := min (smt.timeout.get opts * 1000) (max 1000 (3 * sp.solvedMs + 500))
    let run (quantified : Bool) (script : String) : MetaM SolverResult := do
      try runSolverM sp.solver limitMs script quantified (user := sp.userArgs)
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        pure { status := "error", raw := ← ex.toMessageData.toString }
    -- (any failure, also a runtime exception, costs the counterexample, not the `sat` message;
    -- an interrupt is the elaboration's cancellation)
    let (v, msg) ← tryCatchRuntimeEx
      (counterexampleMessage g sp.st bud.origin (fun ts => renderScript sp.st sp.asserts sp.solver (some ts))
        (run sp.quantified))
      fun ex => do
        if ex.isInterrupt then throw ex
        pure (none, m!"smt: solver returned `sat` (the goal may be false, or more lemmas are \
          needed); no counterexample: {ex.toMessageData}")
    -- values of abstract sorts of inductive types (`List Int`; a user inductive in the `axioms`
    -- encoding): the model of the same problem with SMT-LIB datatypes (constructor terms), if
    -- its check decides; otherwise the first message
    let msg ← if !(v matches some (.unchecked _)) then pure msg else do
      match ← datatypesModel sp run with
      | some (some (.confirmed _), m) => pure m
      | some (some (.refuted _), m) => pure m
      | some (some (.empty ..), m) => pure m
      | _ => pure msg
    bud.cexCache.modify (·.insert key msg)
    return msg
  /-- The counterexample of the problem of `sp` encoded with SMT-LIB datatypes (`smt.datatypes
  "smt"`, `smt.datatypesLibrary`): `none` if the encoding is the same or cannot be built. -/
  datatypesModel (sp : SatProblem) (run : Bool → String → MetaM SolverResult) :
      TacticM (Option (Option Cex.Verdict × MessageData)) := do
    let opts ← getOptions
    if smt.datatypes.get opts == "smt" && smt.datatypesLibrary.get opts then return none
    unless ← Cex.hasAbstractInductive sp.st do return none
    let opts' := smt.datatypesLibrary.set (smt.datatypes.set opts "smt") true
    tryCatchRuntimeEx (withOptions (fun _ => opts') do
        let ((_, asserts), st) ← (buildProblem sp.goalTy sp.facts sp.userGiven).run
          { replayRules := sp.replayRules, replayTactics := sp.replayTactics }
        if (renderScript st asserts sp.solver) == renderScript sp.st sp.asserts sp.solver then
          return none
        trace[smgmt.counterexample] "the model of the problem with SMT-LIB datatypes"
        some <$> counterexampleMessage g st bud.origin (fun ts => renderScript st asserts sp.solver (some ts))
          (run (isQuantified st asserts)))
      fun ex => do
        if ex.isInterrupt then throw ex
        trace[smgmt.counterexample] "no model with SMT-LIB datatypes: {ex.toMessageData}"
        return none

register_option smt.normalizeFirst : Bool := {
  defValue := false
  descr := "if a hypothesis or the negated goal has an existential under a universal quantifier \
    (which the solver skolemises into a function: its instances cannot be replayed), and \
    `smt.normalize` is on: make the attempt on the normalised problem first, and the one on the \
    original problem only if the solver proved the normalised one but its replay failed. \
    Otherwise the normalised attempt is made second, after the solver proved the original goal \
    and its replay failed"
}

/-- The error for a failed call: `f`'s, or — if the time budget ran out — one saying so and what
the solver had answered. -/
def failureMessage (bud : Budget) (f : AttemptFailure) : TacticM MessageData := do
  unless ← bud.exhausted do return f.err
  -- (a `sat` answer that ended the call, with its counterexample)
  if let some m := f.cex then return m
  let el ← bud.elapsedMs
  let what :=
    if f.proved then
      s!"the solver said `unsat` (unsat core of {f.core.size} facts) — reconstruction incomplete"
    else if f.status == "" then "no answer from the solver yet"
    else s!"the solver returned `{f.status}`"
  return m!"smt: time budget exhausted after {el / 1000}.{el % 1000 / 100}s (`smt.budget` \
    {bud.totalMs / 1000}s); {what}"

/-- The user-given monomorphic lemmas with nested quantifiers (`Mem.ext : ∀ m m', (∀ j, m.rd j =
m'.rd j) → m = m'`), added as hypotheses so that the second attempt normalises them too; they
are removed from the arguments. -/
def nestedLemmaHyps (g : MVarId) (args : Array Term) : TacticM (MVarId × Array Term) := g.withContext do
  let mut g := g
  let mut rest := #[]
  for a in args do
    rest := rest.push a
    unless a.raw.isIdent do continue
    if ((← getLCtx).findFromUserName? a.raw.getId).isSome then continue
    let some n ← (try some <$> realizeGlobalConstNoOverload a catch _ => pure none) | continue
    let fs ← (try factsOfConst n catch _ => pure #[])
    unless fs.size == 1 do continue
    for f in fs do
      let info ← getConstInfo f
      unless info.levelParams.isEmpty do continue
      let ty := info.type
      if ← forallTelescope ty fun xs _ => xs.anyM fun x => do
          return (← whnfR (← inferType x)).isSort || (← isClass? (← inferType x)).isSome then
        continue
      unless ← needsNormalization ty do continue
      let (_, g') ← g.note (Name.mkSimple s!"_smt_{f}") (mkConst f) ty
      g := g'
      rest := rest.pop
  return (g, rest)

def evalSmtCore (only : Bool) (args : Array Term) : TacticM Unit := do
  let opts ← getOptions
  let solver ← match Solver.ofString? (smt.solver.get opts) with
    | some s => pure s
    | none => throwError "smt: unknown solver `{smt.solver.get opts}`"
  let bud ← Budget.new (smt.budget.get opts) (smt.timeout.get opts)
  let plog ← IO.mkRef (#[] : Array (String × Float))
  let tStart ← IO.monoNanosNow
  let gUser ← getMainGoal
  let rest := (← getGoals).filter (· != gUser)
  -- the goal as the user stated it, which a counterexample must refute (`CexOrigin`): its binders
  -- introduced here, once, so that they are locals of every preprocessed goal (whose
  -- preprocessing starts with `intros` anyway)
  let (ctx, target) ← gUser.withContext do
    let ctx := (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId
    return (ctx, ← instantiateMVars (← gUser.getType))
  let (introduced, g0) ← gUser.intros
  setGoals (g0 :: rest)
  let origin ← g0.withContext do
    return { lctx := ← getLCtx, insts := ← getLocalInstances, ctx, target, intros := introduced,
             body := ← instantiateMVars (← g0.getType) : CexOrigin }
  let bud := { bud with origin := some origin }
  try
    let trust := smt.trust.get opts
    let recMode := smt.reconstruction.get opts
    let autoMode := recMode == "auto" && solver == .cvc5 && !trust
    -- (the number of goals of the split pipeline: if it splits, the whole goal's solver call is
    -- limited, `smt.wholeSolverWindow`, and the split problems follow if that fails)
    let nSplit ← if (autoMode || smt.pipeline.get opts == "whole") && !trust && smt.clausify.get opts then
      profiled plog "split goal (count)" (splitCount g0) else pure 1
    let windowed := nSplit > 1 && smt.wholeFallback.get opts
    -- the proof certificate route (`smt.reconstruction "proof"`): the whole goal, unsplit and not
    -- normalised (the certificate defines the solver's skolems)
    let proofRoute (opts : Options) (bud : Budget) : TacticM Unit := withOptions (fun _ => opts) do
      let hs ← profiled plog "preprocess" <| return (← preprocess g0).toArray
      for g in hs do
        setGoals (g :: rest)
        g.withContext (solveGoal only args opts solver bud plog g)
      setGoals rest
    -- the instance route (`smt.reconstruction "instances"`): with `smt.pipeline "whole"`, first
    -- the whole goal (hypotheses clausified, `preprocess`) as one problem, its answer replayed
    -- with the solver's skolems mapped back (`direct`); the split and normalised problems below
    -- only if that fails
    -- the instance route's attempt on the whole goal (hypotheses clausified, `preprocess`) as
    -- one problem, its answer replayed with the solver's skolems mapped back (`direct`): `none`
    -- if it does not apply (no quantifier below the prenex binders of a hypothesis or in the
    -- goal, so that neither the splits nor the normalisation change the problem), `some none`
    -- if it closed the goal
    let wholeAttempt (opts : Options) (bud : Budget) : TacticM (Option (Option AttemptFailure)) :=
      withOptions (fun _ => opts) do
        try
          let some g ← profiled plog "preprocess" <| preprocess g0 | pure (some none)
          if !(← hasNestedQuantifiers g) then pure none else
          setGoals (g :: rest)
          -- (its replay steps get `smt.wholeReplayWindow` together, at most half of the budget:
          -- a failing stage can run for its whole time limit, and the fallback needs the time)
          let budW ← (← bud.share 1 2).withReplayWindow (smt.wholeReplayWindow.get opts)
          some <$> g.withContext (evalSmtMain only args solver g plog budW (direct := true)
            (wholeSplits := windowed))
        catch ex => pure (some (some { err := ex.toMessageData }))
    -- the split and normalised problems (as before `smt.pipeline "whole"`: without the skolem
    -- mapping, whose extra hypotheses can make `grind`'s E-matching on them much slower)
    let splitRoute (opts : Options) (bud : Budget) : TacticM Unit := do
      let opts' := smt.mapSkolems.set opts false
      withOptions (fun _ => opts') (splitPipeline only args bud plog opts' g0 rest)
    -- the instance route (`smt.reconstruction "instances"`): with `smt.pipeline "whole"`, first
    -- the whole goal, the split and normalised problems only if that fails
    let instanceRoute (opts : Options) (bud : Budget) : TacticM Unit := withOptions (fun _ => opts) do
      if smt.pipeline.get opts == "whole" && !trust then
        let saved ← saveState
        if let some f? ← wholeAttempt opts bud then
          let some f := f? | setGoals rest; return
          -- (`sat`: the split problems are not easier)
          unless f.status != "sat" && smt.wholeFallback.get opts && (← bud.check) do
            throwError (← failureMessage bud f)
          trace[smgmt] "the whole goal failed: the split and normalised problems"
        saved.restore
        splitRoute opts bud
      else splitPipeline only args bud plog opts g0 rest
    -- `smt.reconstruction auto`: the proof certificate route first, on the whole goal (its
    -- solver call limited as the instance route's whole goal, `smt.wholeSolverWindow`, whose
    -- answer it then reuses), then the instance route (the whole goal with skolem mapping, then
    -- the split problems) unless the solver said `sat`
    if autoMode then
      let s ← saveState
      -- (`share`: the replay steps end at a third of what is left; the solver's limits stay;
      -- a fallback tactic gets at most 500 ms)
      let part ← bud.share 1 3
      let popts := smt.autoProof.set (smt.proofStepTimeout.set (smt.reconstruction.set opts "proof")
        (min 500 (smt.proofStepTimeout.get opts))) true
      let popts := smt.autoWindowed.set popts windowed
      let ok ← tryCatchRuntimeEx
        (do proofRoute popts part; pure true)
        fun ex => do
          if ex.isInterrupt then
            if let some tk := (← readThe Core.Context).cancelTk? then
              if ← tk.isSet then throw ex
          if (← bud.deferredRef.get) || (← bud.wholeFirstRef.get) then return false
          trace[smgmt] "proof certificate route failed: {ex.toMessageData}"
          -- (whatever the failure — the replay, the solver's `unknown` or time limit, even `sat`
          -- —, the instance route next, as long as the budget lasts: its answers to the same
          -- problems are cached, and it has problems of its own, split and normalised. A
          -- protocol VC: the whole goal `unknown` after the
          -- 10-s limit, `auto` ended there, `instances` proves it, `Tests/ProofReconRoute.lean`)
          unless ← bud.check do throw ex
          pure false
      let iopts := smt.autoInstances.set (smt.reconstruction.set opts "instances") true
      if !ok && (← bud.deferredRef.get) then
        -- a small problem: the instances first (as without the certificate: with the whole
        -- budget), then the certificate, on the same (cached) answer, if time is left
        s.restore
        setGoals (g0 :: rest)
        let s1 ← saveState
        let err? ← tryCatchRuntimeEx (do instanceRoute iopts bud; pure none)
          fun ex => do
            if ex.isInterrupt then
              if let some tk := (← readThe Core.Context).cancelTk? then
                if ← tk.isSet then throw ex
            unless ← bud.provedRef.get do throw ex
            pure (some ex)
        if let some ex := err? then
          -- (the budget spent: the instance route's failure says so)
          unless ← bud.check do throw ex
          trace[smgmt] "instance route failed: {ex.toMessageData}; the proof certificate"
          s1.restore
          setGoals (g0 :: rest)
          try proofRoute (smt.autoProofForce.set popts true) bud
          catch ex' =>
            if ex'.isInterrupt || ex'.isRuntime then throw ex'
            trace[smgmt] "proof certificate route failed: {ex'.toMessageData}"
            throw ex
      else if !ok && (← bud.wholeFirstRef.get) then
        -- a large problem, `unsat`: the instance route's whole goal first (capped), then the
        -- certificate, then the instance route in full, all on the same (cached) answer
        s.restore
        setGoals (g0 :: rest)
        let s1 ← saveState
        -- (a firm cap: a replay that the ground check confirms is not freed from it,
        -- `Budget.unspeculative`; scaling's `scale_unroll_256`: its `grind` ran 5.6 s under the
        -- 400-ms cap, and the call ran out of budget)
        let capB ← bud.capped (smt.autoWholeFirst.get opts) (firm := true)
        let f? ← wholeAttempt iopts capB
        if let some none := f? then setGoals rest; return
        -- (no quantifier below the prenex binders: the whole-goal attempt does not apply, the
        -- split route's problems are the instance route's first, capped alike; a protocol's VCs)
        if f?.isNone then
          s1.restore
          setGoals (g0 :: rest)
          let okS ← tryCatchRuntimeEx (do splitRoute iopts capB; pure true) fun ex => do
            if ex.isInterrupt then
              if let some tk := (← readThe Core.Context).cancelTk? then
                if ← tk.isSet then throw ex
            pure false
          if okS then return
        trace[smgmt] "the whole goal (instances) failed within {smt.autoWholeFirst.get opts}ms: the proof certificate"
        s1.restore
        setGoals (g0 :: rest)
        let ok2 ← tryCatchRuntimeEx (do proofRoute (smt.autoProofForce.set popts true) (← bud.share 1 3); pure true)
          fun ex => do
            if ex.isInterrupt then
              if let some tk := (← readThe Core.Context).cancelTk? then
                if ← tk.isSet then throw ex
            trace[smgmt] "proof certificate route failed: {ex.toMessageData}"
            pure false
        unless ok2 do
          s1.restore
          setGoals (g0 :: rest)
          instanceRoute iopts bud
      else unless ok do
        s.restore
        setGoals (g0 :: rest)
        trace[smgmt] "auto: the instance route"
        instanceRoute iopts bud
    else if recMode == "proof" && solver == .cvc5 && !trust then proofRoute opts bud
    else instanceRoute opts bud
  catch ex =>
    -- the call fails with a final `unknown`: a candidate counterexample, if its check confirms
    -- it (`smt.counterexampleUnknownTimeout`; nothing of this runs unless the call fails so)
    if ex.isInterrupt || ex.isRuntime then throw ex
    let some (err, cand) ← bud.unknownRef.get | throw ex
    unless (← ex.toMessageData.toString) == err do throw ex
    let m? ← profiled plog "counterexample (unknown)" <| tryCatchRuntimeEx cand fun ex' => do
      if ex'.isInterrupt then throw ex'
      trace[smgmt.counterexample] "`unknown`: {ex'.toMessageData}"
      pure none
    match m? with
    | some m => throwError m
    | none => throw ex
  finally
    let tEnd ← IO.monoNanosNow
    let items := (← plog.get).toList.map fun (l, t) => m!"{l}: {t.toUInt64}ms"
    trace[smgmt.profile] "total {((tEnd - tStart).toFloat / 1e6).toUInt64}ms{indentD (MessageData.joinSep items Format.line)}"
    -- (benchmarking: the same profile as a JSON line, also where traces are not shown, e.g. in
    -- Veil's asynchronous dischargers)
    if let some path ← IO.getEnv "SMT_PROFILE_LOG" then
      let decl := (← Term.getDeclName?).map toString |>.getD ""
      let line := Json.compress <| Json.mkObj [("decl", toJson decl),
        ("total", toJson ((tEnd - tStart).toFloat / 1e6)),
        ("items", toJson ((← plog.get).map fun (l, t) => (l, t)))]
      -- (as `smt.dump`: a warning, never the proof)
      try
        let h ← IO.FS.Handle.mk path .append
        h.putStrLn line
      catch ex => logWarningOnce m!"smt: cannot write the profile to `SMT_PROFILE_LOG` ({path}): {ex.toMessageData}"
where
  /-- The number of goals `splitPipeline` solves for `g0` (with `smt.clausify`; the state is
  restored). -/
  splitCount (g0 : MVarId) : TacticM Nat := do
    let s ← saveState
    try
      let mut n := 0
      for g in ← splitGoal g0 do
        n := n + (← splitHyps g preprocess).size
      return n
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      return 1
    finally s.restore
  /-- The goal `g0` split at a propositional `if` (or `∧`) containing quantifiers (`splitGoal`) and
  at hypotheses `a ∨ b` with mixed quantifiers (`splitHyps`), each resulting goal solved
  separately (with the call's budget). (The split is for the replay: with `smt.trust`, the goal
  is solved as a whole.) -/
  splitPipeline (only : Bool) (args : Array Term) (bud : Budget) (plog : ProfileLog) (opts : Options)
      (g0 : MVarId) (rest : List MVarId) : TacticM Unit := do
    let solver ← match Solver.ofString? (smt.solver.get opts) with
      | some s => pure s
      | none => throwError "smt: unknown solver `{smt.solver.get opts}`"
    let split := smt.clausify.get opts && !smt.trust.get opts
    let gs ← profiled plog "split goal" <| if split then splitGoal g0 else pure #[g0]
    for g in gs do
      let hs ← profiled plog "preprocess" <|
        if split then splitHyps g preprocess else return (← preprocess g).toArray
      if hs.size > 1 then trace[smgmt] "split into {hs.size} goals at disjunctive hypotheses"
      for g in hs do
        setGoals (g :: rest)
        g.withContext (solveGoal only args opts solver bud plog g)
    setGoals rest
  /-- The tactic on one preprocessed goal `g` (the main goal). -/
  solveGoal (only : Bool) (args : Array Term) (opts : Options) (solver : Solver) (bud : Budget) (plog : ProfileLog) (g : MVarId) :
      TacticM Unit := do
    let normOn := smt.normalize.get opts && smt.reconstruction.get opts != "proof"
    -- one attempt on goal `g'`; an exception (e.g. from translating normalised hypotheses) is a
    -- failure of the attempt
    let attempt (g' : MVarId) (dflt : AttemptFailure) (bud : Budget := bud) (args := args)
        (defer := false) (reaskDeferred := true) : TacticM (Option AttemptFailure) := do
      replaceMainGoal [g']
      try g'.withContext (evalSmtMain only args solver g' plog bud defer reaskDeferred)
      catch ex => pure (some { dflt with err := ex.toMessageData })
    -- the normalised goal (with the user-given lemmas with nested quantifiers as hypotheses,
    -- `nestedLemmaHyps`) and arguments: `none` if normalisation closed the goal, `some none` if it
    -- changed nothing (then the state is restored: `g` is unassigned)
    let normalized : TacticM (Option (Option (MVarId × Array Term))) := do
      let saved ← saveState
      let (g, args) ← nestedLemmaHyps g args
      -- (`normalizeHyps` stops at its own deadline between steps; a single `simp` on a large
      -- hypothesis can take longer: interrupted at the deadline plus a second, it changes nothing)
      let rem ← bud.remainingMs
      let r ← profiled plog "normalize" <| withDeadline ((← IO.monoMsNow) + min rem
        (normalizeBudgetMs + 1000)) (normalizeGoal g rem)
      match r with
      | some none => return none
      | some (some (g', true)) => return some (some (g', args))
      | some (some (_, false)) => saved.restore; return some none
      | none => saved.restore; trace[smgmt.normalize] "interrupted"; return some none
    -- Two attempts at most, on the original and on the normalised problem (nested quantifiers,
    -- `Smgmt/Normalize.lean`). The second is made only if the solver proved the goal in the
    -- first and the replay failed: the two problems are equisatisfiable, so after `sat`,
    -- `unknown` or a solver timeout the other one is unlikely to do better. When there are
    -- nested quantifiers, the first attempt's reconstruction ends before the budget does, so
    -- that the second one still gets a chance.
    let nested ← if !normOn then pure false else do
      if ← hasNestedQuantifiers g then pure true else
      let saved ← saveState
      let (_, args') ← nestedLemmaHyps g args
      saved.restore
      pure (args'.size != args.size)
    -- With `smt.normalizeFirst` (off by default), the normalised problem (skolemised in Lean) is
    -- tried first if there is an existential under a universal quantifier, which becomes a
    -- solver skolem function whose instances cannot be replayed. That helps on Veil VCs, but on
    -- SMT-LIB problems the normal form often makes the solver's or `grind`'s job harder, and the
    -- original problem works: by default the original one comes first.
    if nested && smt.normalizeFirst.get opts && (← hasSkolemFunctions g) then
      trace[smgmt] "existential under a universal quantifier: the normalised problem first"
      let saved ← saveState
      match ← normalized with
      | none => replaceMainGoal []; return
      | some none => pure ()
      | some (some (g', args')) =>
        -- (half of the budget: the normal form can make the solver's or `grind`'s job harder)
        let some f ← attempt g' {} (← bud.share 1 2) args' | return
        unless f.proved && (← bud.check) do throwError (← failureMessage bud f)
        saved.restore
        replaceMainGoal [g]
        if (← attempt g f).isNone then return
        throwError (← failureMessage bud f)
      -- (normalisation changed nothing)
      let some f ← attempt g {} | return
      throwError (← failureMessage bud f)
    let saved ← saveState
    -- (after a goal of this call — the goals of `splitGoal`/`splitHyps` are alike — whose
    -- original answer's replay succeeded after a failed speculative attempt, the replay is not
    -- deferred any more)
    let defer := nested && !(← bud.originalWins.get)
    let some f ← attempt g {} (← if nested then bud.share 3 4 else pure bud) (defer := defer)
      (reaskDeferred := false) | return
    unless f.proved && nested && (← bud.check) do throwError (← failureMessage bud f)
    let some ng ← normalized | replaceMainGoal []; return
    -- the deferred replay of the original answer
    let replayOriginal : TacticM Unit := do
      unless f.deferred && (← bud.check) do throwError (← failureMessage bud f)
      saved.restore
      if (← attempt g f).isNone then
        bud.originalWins.set true
        return
      throwError (← failureMessage bud f)
    let some (g', args') := ng | replayOriginal
    -- (if the original's replay was deferred, the attempt on the normalised problem is
    -- speculative: its replay steps get `deferredWindowMs` together, and if its answer needs
    -- solver skolems as well, the original answer is replayed after all)
    -- (and the whole speculative attempt gets `specMs`: the two problems are equisatisfiable, and
    -- a solver timeout on the normalised one must not leave nothing for the original answer's
    -- replay, Veil's `node_round2_settled`)
    let bud' ← if f.deferred then do
        (← bud.capped (← specMs bud f.solvedMs)).withReplayWindow (smt.specReplayWindow.get opts)
      else pure bud
    let savedNorm ← saveState
    if (← attempt g' f bud' args' (defer := f.deferred)).isNone then return
    -- (a speculative attempt cut short by its limits — a solver call, a replay step — and then a
    -- failed replay of the original answer: the attempt on the normalised problem once more, with
    -- the rest of the budget; the solver's answers are cached. Veil's `net_next_round_settled`:
    -- its replay needs 1.3 s of E-matching, the original answer's instances need solver skolems.)
    unless f.deferred && (← bud'.wasCut) do replayOriginal; return
    try replayOriginal
    catch ex =>
      unless ← bud.check do throw ex
      let afterOriginal ← saveState
      savedNorm.restore
      trace[smgmt] "the speculative attempt on the normalised problem was cut short: again, with the rest of the budget"
      if (← attempt g' f bud args').isNone then return
      afterOriginal.restore
      throw ex

/-- The number of `smgmt` calls so far in this process (`withPrivateNGen`). -/
initialize callCounter : IO.Ref Nat ← IO.mkRef 0

/-- Run `x` with a name generator of its own, `_smgmt.<n>` for the `n`-th call in the process:
the metavariables and local variables the call makes cannot have the ids of existing ones. After
the call, the caller goes on with a generator of the call's as well, `_smgmt.<n>.caller`.

Lean's ids are unique only as long as nobody resets the name generator. A harness that resets
the name generator does (`setNGen` to a fixed prefix in every attempt), and the
reset outlives the declaration: under sequential elaboration (`Elab.async false`), the next
declaration's header is elaborated with the ids the generator is at after the attempt, and its
attempt's ids restart at 1. Once the call had made `k` ids, they were those of the header's
metavariables (a fresh metavariable already assigned, a declaration overwritten): `unknown free
variable`, ill-sorted scripts, stack overflows, depending on what the earlier declarations did
(`Tests/NameGen.lean`).

What the caller makes after the call can meet the header's ids too, unless its generator is one
that no reset reaches. Advanced by the number of ids the call made (as at first), the next
declaration's header got different ids depending on the route the call took (a distributed-protocol
VC: an fvar of another context in place of an `Int`, printed as a type parameter of the
protocol, an ill-sorted script, only when the earlier VCs had taken `auto`'s proof
route). Advanced by a fixed `2 ^ 24` (as then), two attempts that made the same number of ids up
to the call — VCs of one module, after the same reset — left the generator at the same place: the
second declaration's header had been elaborated with the ids after the first call, and the
second attempt's ids after its call were those again, its new locals overwrote the header's
(a protocol VC after another of the same module: the solver's `unknown`, then "type expected
x" (a local's name) from Lean's error recovery, a local of the header overwritten by one made after
the call; `Tests/NameGen.lean`). A prefix of the call's own (`n` is unique in the
process) is out of reach of any such reset, and does not depend on the route. -/
def withPrivateNGen {α : Type} (x : TacticM α) : TacticM α := do
  let n ← callCounter.modifyGet fun n => (n + 1, n + 1)
  let pfx := Name.mkNum `_smgmt n
  setNGen { namePrefix := pfx, idx := 1 }
  try x finally
    setNGen { namePrefix := pfx.str "caller", idx := 1 }

/-- The elaborator of `smgmt` and `smt` (`Smgmt/SmtSyntax.lean`): both have the syntax
`kw (&" only")? (" [" term,* "]")?`. -/
@[tactic smgmtTac] def evalSmt : Tactic := fun stx => do
  let only := !stx[1].isNone
  let args : Array Term := if stx[2].isNone then #[] else
    (stx[2][1].getSepArgs).map (⟨·⟩)
  withPrivateNGen (evalSmtCore only args)

end Smgmt
