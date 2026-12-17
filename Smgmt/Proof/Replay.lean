module
public meta import Lean
public meta import Smgmt.Budget
public meta import Smgmt.Proof.Read
public import Smgmt.Proof.Lemmas
public import Smgmt.Proof.Arith
public import Smgmt.Proof.Lin
public meta import Smgmt.Proof.Lin

public meta section
/-!
# Replaying a cvc5 proof step by step

Given a CPC proof (`Smgmt/Proof/Cpc.lean`) of `False` from our script's assertions, build a Lean
proof of `False` from the corresponding Lean facts, checked by the kernel:

* each `assume` is matched to one of our assertions by its reading (`Read.lean`) and proved from
  the Lean fact by a *bridge* (`bridge`: definitional unfolding, else a tactic);
* each `step` becomes a local definition `hᵢ : ∀ xs, R(Fᵢ) := fun xs => pᵢ`, generalised over
  the bound variables `xs` its proof or conclusion mentions (congruence below binders), with
  `pᵢ` built by the rule's reconstruction (`ruleProof`) from the earlier `hⱼ`, or — for rules
  without one, or when it fails — by a small tactic on `R(premises) → R(Fᵢ)` (`fallback`);
* `skolemize` eliminates `¬∀ x, F` into a fresh local `k` with `¬F[k]` (`Exists.elim`), so the
  solver's skolems are ordinary local variables of the proof;
* `assume-push` / `step-pop` (`scope`) become lambdas.

The local definitions, eliminations and lambdas are kept in the reconstruction's local context
(`ReadState.lctx`) and assembled at the end (`close`), so the proof is a chain of `let`s
(sharing every step) whose size is linear in the size of cvc5's proof.
-/
register_option smt.proofHoist : Bool := {
  defValue := true
  descr := "proof reconstruction: the subterms that mention the goal's locals (the readings) as \
    `let`s in front of the proof (`Replay.hoistLocals`)"
}

namespace Smgmt.Proof
open Lean Meta Elab

/-- An input assertion of our script. -/
structure Input where
  /-- its node in the DAG -/
  node : Nat
  /-- a proof of the Lean fact it was translated from (`none`: an axiom of the encoding) -/
  proof? : Option Expr
  name : String
  deriving Inhabited

/-- A replayed step: a local definition `h : ∀ gvars, R(concl)`. -/
structure StepRes where
  h : Expr
  gvars : Array Expr
  concl : Nat
  deriving Inhabited

structure RepState where
  results : Std.HashMap String StepRes := {}
  /-- `hk` ↦ (`∃ x, p x` proof, `k`): the `Exists.elim` frames of skolemisation -/
  elims : Std.HashMap FVarId (Expr × Expr) := {}
  /-- `k` and `hk` of an `Exists.elim` frame ↦ (`hk`, the locals of its `∃` proof) -/
  elimOf : Std.HashMap FVarId (FVarId × Array FVarId) := {}
  /-- local ↦ the open scopes' assumptions (`assume-push`) it depends on, transitively
  (`scopeDeps`) -/
  sdeps : Std.HashMap FVarId (Array FVarId) := {}
  /-- scope assumption ↦ the locals that depend on it, in the order of the context -/
  members : Std.HashMap FVarId (Array FVarId) := {}
  /-- the assumptions of `assume-push` -/
  scopeHs : FVarIdSet := {}
  /-- local ↦ the bound variables free in its type (only if there are some): scope assumptions,
  skolem facts and the steps that depend on them; a step whose proof mentions such a local is not
  generalised over these variables (`recordStep`) -/
  pinOf : Std.HashMap FVarId (Array FVarId) := {}
  /-- the keys of `pinOf` -/
  pinIds : FVarIdSet := {}
  /-- local ↦ the locals its type and value mention (readings skipped), as `scopeDeps` found them;
  a scope's step (a lambda over the closed steps inside it) gets them from those
  (`presetDeps`), instead of a pass over its value -/
  fdeps : Std.HashMap FVarId (Array FVarId) := {}
  /-- the locals of a scope's step, before `scopeDeps` sees it -/
  presetDeps : Std.HashMap FVarId (Array FVarId) := {}
  /-- the slots of the context before this one have their `sdeps` -/
  scanIdx : Nat := 0
  /-- statistics: locals looked at by the dependency scans of `step-pop` (`Tests`: linear) -/
  scopeScanned : Nat := 0
  /-- open `assume-push` scopes: (local assumption, its node, number of local declarations of
  the context before it) -/
  scopes : Array (Expr × Nat × Nat) := #[]
  /-- skolem formula node `∀ xs, F` ↦ the id of the `skolemize` step introducing its skolems -/
  skolemSteps : Std.HashMap Nat String := {}
  /-- input node ↦ proof (local definition) of its reading -/
  bridged : Std.HashMap Nat Expr := {}
  /-- steps done -/
  done : Std.HashSet String := {}
  /-- `step-pop` ↦ its `assume-push` -/
  pushOf : Std.HashMap String String := {}
  /-- statistics: rule ↦ (count, fallbacks) -/
  stats : Std.HashMap String (Nat × Nat) := {}
  /-- deadline (`IO.monoMsNow`) of the whole replay -/
  deadline : Nat := 0
  /-- per-step fallback tactic limit (ms) -/
  stepMs : Nat := 2000
  /-- use fallback tactics for steps without (or with a failed) reconstruction -/
  fallbackOn : Bool := true
  /-- every step an auxiliary theorem (instead of a chain of `let`s) -/
  auxSteps : Bool := false
  /-- at most this many commands to replay (0: no limit) -/
  maxSteps : Nat := 0
  /-- time (ns) by phase: bridges, fallback tactics (in all, `fallback`, and per rule,
  `fallback:<rule>`), rule reconstructions (`rule:<rule>`), checks -/
  times : Std.HashMap String Nat := {}

abbrev PM := StateRefT RepState RM

def getDag : PM Dag := return (← getThe ReadState).dag

/-- Run `x`, adding its time to phase `k`. -/
def timed {α : Type} (k : String) (x : PM α) : PM α := do
  let t0 ← IO.monoNanosNow
  try x finally
    let t1 ← IO.monoNanosNow
    modify fun s => { s with times := s.times.alter k fun | some n => some (n + (t1 - t0)) | none => some (t1 - t0) }

def node (i : Nat) : PM Node := return (← getDag).get i

def internNode (n : Node) : PM Nat :=
  modifyGetThe ReadState fun s =>
    let dag := s.dag
    let s := { s with dag := {} }
    let (d, i) := dag.intern n
    (i, { s with dag := d })

def notNode (i : Nat) : PM Nat := internNode (.app "not" #[i])

/-- The children of an `or` node (else none). -/
def orArgs? (i : Nat) : PM (Option (Array Nat)) := do
  match ← node i with
  | .app "or" as => return some as
  | _ => return none

def atomName? (i : Nat) : PM (Option String) := do
  match ← node i with
  | .atom a => return some a
  | _ => return none

/-- Elements of an `@list` node (or the node itself). -/
def listArgs (i : Nat) : PM (Array Nat) := do
  match ← node i with
  | .app "@list" as => return as
  | .atom "@list.nil" => return #[]
  | _ => return #[i]

/-- `e` as a reading in the current context: an `Expr` with `trace`. -/
def ppE (e : Expr) : PM MessageData := inCtx (do return m!"{e}")

/-- The proof of a replayed step in the current context. -/
def useStep (id : String) : PM (Expr × Nat) := do
  let some r := (← get).results[id]? | throwError "smt proof: unknown step {id}"
  return (mkAppN r.h r.gvars, r.concl)

/-! ## Helpers for propositional structure (right-nested `∧`/`∨` of the readings) -/

/-- `h : a₁ ∧ … ∧ aₙ` (right-nested, `n` conjuncts) ↦ proof of `aᵢ`. -/
def andProj (h e : Expr) (n i : Nat) : MetaM Expr := do
  let mut h := h
  let mut e := e
  for _ in [0:i] do
    let some (a, b) := e.and? | throwError "smt proof: not a conjunction {e}"
    h := mkApp3 (mkConst ``And.right) a b h
    e := b
  if i + 1 < n then
    let some (a, b) := e.and? | throwError "smt proof: not a conjunction {e}"
    h := mkApp3 (mkConst ``And.left) a b h
  return h

/-- proofs `hs` of `a₁ … aₙ` ↦ proof of `a₁ ∧ … ∧ aₙ` (`e` that conjunction). -/
partial def andIntro (hs : Array Expr) (e : Expr) : MetaM Expr := do
  if hs.size == 0 then return mkConst ``True.intro
  if hs.size == 1 then return hs[0]!
  let some (a, b) := e.and? | throwError "smt proof: not a conjunction {e}"
  return mkApp4 (mkConst ``And.intro) a b hs[0]! (← andIntro hs[1:].toArray b)

/-- `h : aᵢ` ↦ proof of `a₁ ∨ … ∨ aₙ` (`e`, right-nested, `n` disjuncts). -/
def orInj (h e : Expr) (n i : Nat) : MetaM Expr := do
  -- the path: `i` times right, then left (unless last)
  let mut path : Array (Expr × Expr) := #[]
  let mut e := e
  for _ in [0:i] do
    let some (a, b) := e.app2? ``Or | throwError "smt proof: not a disjunction {e}"
    path := path.push (a, b)
    e := b
  let mut h := h
  if i + 1 < n then
    let some (a, b) := e.app2? ``Or | throwError "smt proof: not a disjunction {e}"
    h := mkApp3 (mkConst ``Or.inl) a b h
  for (a, b) in path.reverse do
    h := mkApp3 (mkConst ``Or.inr) a b h
  return h

/-- Case analysis on `h : d₁ ∨ … ∨ dₙ` (right-nested, `e`) with motive `m`: `k i hᵢ` proves `m`
from `hᵢ : dᵢ` (a local). -/
partial def orCases (h e m : Expr) (n : Nat) (k : Nat → Expr → MetaM Expr) (i : Nat := 0) :
    MetaM Expr := do
  if n ≤ 1 then return ← k i h
  let some (a, b) := e.app2? ``Or | throwError "smt proof: not a disjunction {e}"
  let l ← withLocalDeclD `h a fun x => do mkLambdaFVars #[x] (← k i x)
  let r ← withLocalDeclD `h b fun x => do mkLambdaFVars #[x] (← orCases x b m (n - 1) k (i + 1))
  return mkApp6 (mkConst ``Or.elim) a b m h l r

/-- `(∀ X, F₁ ∨ … ∨ Fₙ) → G₁ ∨ … ∨ Gₙ` (`quant-miniscope-or`; `l`, `r` the two sides, `bE` the
body, `ys` the variables of each `Gᵢ`, a partition of `xs`): by contradiction, `¬Gᵢ` for every
`i`; `¬∀ Xᵢ, Fᵢ` refuted by `fun Xᵢ => byContradiction fun (_ : ¬Fᵢ) => …`, innermost `hL X`
refuted by the `¬Fᵢ`. -/
partial def miniscopeOrMp (l r bE : Expr) (xs fs gs : Array Expr) (ys : Array (Array Expr)) :
    MetaM Expr := do
  let n := fs.size
  withLocalDeclD `hL l fun hL => withLocalDeclD `hn (mkNot r) fun hn => do
    let nG (i : Nat) : MetaM Expr := withLocalDeclD `h gs[i]! fun h => do
      mkLambdaFVars #[h] (mkApp hn (← orInj h r n i))
    let rec go (i : Nat) (nfs : Array Expr) : MetaM Expr := do
      if i ≥ n then
        return ← orCases (mkAppN hL xs) bE (mkConst ``False) n fun j h => pure (mkApp nfs[j]! h)
      if ys[i]!.isEmpty then return ← go (i + 1) (nfs.push (← nG i))
      let inner ← withLocalDeclD `hf (mkNot fs[i]!) fun hf => do
        mkLambdaFVars #[hf] (← go (i + 1) (nfs.push hf))
      let pf := mkApp2 (mkConst ``Classical.byContradiction) fs[i]! inner
      return mkApp (← nG i) (← mkLambdaFVars ys[i]! pf)
    let fls ← go 0 #[]
    mkLambdaFVars #[hL] (mkApp2 (mkConst ``Classical.byContradiction) r (← mkLambdaFVars #[hn] fls))

/-! ## Clauses: resolution, factoring, reordering

A chain of resolutions `C₁ ◇ C₂ ◇ … ◇ Cₙ` concluding `C` is replayed backwards by unit
propagation: assuming `¬C`, every literal of `C` is false; the last premise `Cₙ` then has all its
literals false but the pivot's, which is derived; that makes the pivot literal of the resolvent
false; and so on down to `C₁`, all of whose literals are then false. Each premise is used once,
by an `Or.elim` chain over its literals, so the proof is linear in the size of the clauses. -/

structure ClauseCtx where
  /-- literal node ↦ proof of `¬R(lit)` -/
  falses : Std.HashMap Nat Expr := {}

/-- The literals of a premise clause `p` for a derivation of `target`: `p` itself if it is the
target (or `p` is not an `or`), else its disjuncts. -/
def clauseLits (p : Nat) (target? : Option Nat) : PM (Array Nat) := do
  if target? == some p then return #[p]
  return (← orArgs? p).getD #[p]

/-- Erase locals of the reconstruction's context. (`LocalContext.erase` drops trailing empty
slots, so later locals may take the slots of erased ones: `scopeDeps` starts at the lowest.) -/
def eraseLocals (fs : Array FVarId) : PM Unit := do
  let lctx := fs.foldl (fun l f => l.erase f) (← getThe ReadState).lctx
  modifyThe ReadState fun s => { s with lctx }
  modify fun s => { s with scanIdx := min s.scanIdx lctx.decls.size }

/-- `fun (x : ty) => k x`, built in the reconstruction's context. -/
def withLocal (n : Name) (ty : Expr) (k : Expr → PM Expr) : PM Expr := do
  let x ← addLocal n ty
  let b ← k x
  let lam ← inCtx (mkLambdaFVars #[x] b)
  eraseLocals #[x.fvarId!]
  return lam

/-- From `h : R(p)` (a clause with literals `lits`, reading `e`) and the false literals, a proof
of `R(target)` (of `False` if `target? = none`; `tgtE` its reading). Built with de Bruijn
indices directly (`h` may be `.bvar 0`, the variable of the enclosing `Or.elim` branch; the
other parts are closed): linear in the clause. -/
partial def propagateElim (cc : ClauseCtx) (h e : Expr) (lits : Array Nat) (target? : Option Nat)
    (tgtE : Expr) : PM Expr := do
  let leaf (h : Expr) (lit : Nat) (litE : Expr) : PM Expr := do
    if target? == some lit then return h
    let some f := cc.falses[lit]? |
      throwError "smt proof: resolution: literal {← ppE litE} is neither false nor the pivot"
    return mkApp4 (mkConst ``absurd [Level.zero]) litE tgtE h f
  if lits.size == 1 then return ← leaf h lits[0]! e
  let some (a, b) := e.app2? ``Or | throwError "smt proof: not a disjunction {← ppE e}"
  let l := Expr.lam `h a (← leaf (.bvar 0) lits[0]! a) .default
  let r := Expr.lam `h b (← propagateElim cc (.bvar 0) b (lits.extract 1 lits.size) target? tgtE) .default
  return mkApp6 (mkConst ``Or.elim) a b tgtE h l r

/-- `¬R(d)` for a right-nested disjunction `e` all of whose literals `lits` are false. -/
partial def notOrOf (cc : ClauseCtx) (e : Expr) (lits : Array Nat) : Option Expr := do
  if lits.size == 1 then return ← cc.falses[lits[0]!]?
  let (a, b) ← e.app2? ``Or
  let fa ← cc.falses[lits[0]!]?
  let fb ← notOrOf cc b (lits.extract 1 lits.size)
  return mkApp4 (mkConst ``not_or_intro') a b fa fb

/-- As `propagateElim`, without binders: `Or.resolve_left` along the clause, `Or.resolve_right`
at the derived literal. (Binders put the readings, which mention the goal's locals, at ever
deeper de Bruijn levels: the kernel instantiates them once per level when the proof is closed
over those locals, quadratic on long clauses.) -/
partial def propagate (cc : ClauseCtx) (h e : Expr) (lits : Array Nat) (target? : Option Nat)
    (tgtE : Expr) : PM Expr := do
  let rec go (h e : Expr) (i : Nat) : Option Expr := do
    if i + 1 == lits.size then
      let lit := lits[i]!
      if target? == some lit then return h
      let f ← cc.falses[lit]?
      return mkApp4 (mkConst ``absurd [Level.zero]) e tgtE h f
    let (a, b) ← e.app2? ``Or
    if target? == some lits[i]! then
      let nb ← notOrOf cc b (lits.extract (i + 1) lits.size)
      return mkApp4 (mkConst ``Or.resolve_right) a b h nb
    let f ← cc.falses[lits[i]!]?
    go (mkApp4 (mkConst ``Or.resolve_left) a b h f) b (i + 1)
  match go h e 0 with
  | some pr => return pr
  | none => propagateElim cc h e lits target? tgtE

/-- The literals of a disjunction (`op = "or"`) / conjunction (`"and"`) node, nested ones of the
same operator flattened, the unit (`false` / `true`) dropped. -/
partial def flatLits (op : String) (i : Nat) : PM (Array Nat) := do
  let unit := if op == "or" then "false" else "true"
  match ← node i with
  | .app o as => if o == op then as.foldlM (fun acc a => do return acc ++ (← flatLits op a)) #[] else return #[i]
  | .atom a => if a == unit then return #[] else return #[i]
  | _ => return #[i]

/-- The proof of literal `lit` (`h`) injected into the disjunction `d` (node; `e` its reading), if
`lit` is among its flattened literals. -/
partial def injectInto (h : Expr) (lit d : Nat) (e : Expr) : PM (Option Expr) := do
  if lit == d then return some h
  match ← node d with
  | .app "or" as =>
    for hi : i in [0:as.size] do
      if (← flatLits "or" as[i]).contains lit then
        -- the `i`-th disjunct's reading inside `e`
        let mut sub := e
        for _ in [0:i] do sub := sub.appArg!
        let subE := if i + 1 < as.size then sub.appFn!.appArg! else sub
        let some hi' ← injectInto h lit as[i] subE | return none
        return some (← inCtx (orInj hi' e as.size i))
    return none
  | _ => return none

/-- `R(d₁) → R(d₂)` for disjunctions whose flattened literals are included (`h : R(d₁)`). -/
partial def orImp (h : Expr) (d₁ d₂ : Nat) (e₁ e₂ : Expr) : PM (Option Expr) := do
  if d₁ == d₂ then return some h
  match ← node d₁ with
  | .app "or" as =>
    if as.isEmpty then return some (mkApp2 (mkConst ``False.elim [Level.zero]) e₂ h)
    -- `Or.elim` over the right-nested disjunction
    let rec go (h e : Expr) (k : Nat) : PM (Option Expr) := do
      if k + 1 == as.size then return ← orImp h as[k]! d₂ e e₂
      let some (a, b) := e.app2? ``Or | return none
      let l ← withLocal `h a fun x => do return (← orImp x as[k]! d₂ a e₂).getD (mkConst ``True)
      let r ← withLocal `h b fun x => do return (← go x b (k + 1)).getD (mkConst ``True)
      if l.find? (·.isConstOf ``True) |>.isSome then return none
      if r.find? (·.isConstOf ``True) |>.isSome then return none
      return some (mkApp6 (mkConst ``Or.elim) a b e₂ h l r)
    go h e₁ 0
  | .atom "false" => return some (mkApp2 (mkConst ``False.elim [Level.zero]) e₂ h)
  | _ => injectInto h d₁ d₂ e₂

/-- `fun (x : ty) => k x`, if `k` succeeds. -/
def withLocal' (n : Name) (ty : Expr) (k : Expr → PM (Option Expr)) : PM (Option Expr) := do
  let x ← addLocal n ty
  let b ← k x
  let r ← b.mapM fun b => inCtx (mkLambdaFVars #[x] b)
  eraseLocals #[x.fvarId!]
  return r

/-- The proof of the conjunct `lit` from `h : R(d)` (`e`), if it is among `d`'s flattened conjuncts. -/
partial def andFind (h : Expr) (d : Nat) (e : Expr) (lit : Nat) : PM (Option Expr) := do
  if d == lit then return some h
  match ← node d with
  | .app "and" as =>
    for hi : i in [0:as.size] do
      if (← flatLits "and" as[i]).contains lit then
        let hi' ← inCtx (andProj h e as.size i)
        let mut sub := e
        for _ in [0:i] do sub := sub.appArg!
        let subE := if i + 1 < as.size then sub.appFn!.appArg! else sub
        return ← andFind hi' as[i] subE lit
    return none
  | _ => return none

/-- `R(d₁) → R(d₂)` for conjunctions whose flattened conjuncts include those of `d₂`. -/
partial def andImp (h : Expr) (d₁ d₂ : Nat) (e₁ e₂ : Expr) : PM (Option Expr) := do
  if d₁ == d₂ then return some h
  match ← node d₂ with
  | .app "and" as =>
    if as.isEmpty then return some (mkConst ``True.intro)
    let mut ps := #[]
    let mut sub := e₂
    for hi : i in [0:as.size] do
      let subE := if i + 1 < as.size then sub.appFn!.appArg! else sub
      let some pi ← andImp h d₁ as[i] e₁ subE | return none
      ps := ps.push pi
      if i + 1 < as.size then sub := sub.appArg!
    return some (← inCtx (andIntro ps e₂))
  | .atom "true" => return some (mkConst ``True.intro)
  | _ => andFind h d₁ e₁ d₂
where
  dummy : Unit := ()

/-- `aci_norm` for `∨`/`∧`: both directions by inclusion of the flattened literals. -/
def aciNorm (cE : Expr) (c : Nat) : PM (Option Expr) := do
  let .app "=" #[l, r] ← node c | return none
  let some (_, le, re) := cE.eq? | return none
  -- (the operator of the side that is an application of it, the left one first)
  let op ← match ← node l, ← node r with
    | .app "or" _, _ => pure "or"
    | .app "and" _, _ => pure "and"
    | _, .app "or" _ => pure "or"
    | _, .app "and" _ => pure "and"
    | _, _ => return none
  if op == "or" then
    let some f ← withLocal' `h le fun x => orImp x l r le re | return none
    let some g ← withLocal' `h re fun x => orImp x r l re le | return none
    return some (mkApp3 (mkConst ``propext) le re (mkApp4 (mkConst ``Iff.intro) le re f g))
  let some f ← withLocal' `h le fun x => andImp x l r le re | return none
  let some g ← withLocal' `h re fun x => andImp x r l re le | return none
  return some (mkApp3 (mkConst ``propext) le re (mkApp4 (mkConst ``Iff.intro) le re f g))

/-- Chain resolution: premises `(node, proof)`, polarities, pivots; conclusion `c` (reading
`cE`). With no pivots: factoring / reordering / weakening. -/
def chainResolution (c : Nat) (cE : Expr) (prems : Array (Nat × Expr)) (pols : Array Bool)
    (pivots : Array Nat) : PM Expr := do
  if prems.isEmpty then throwError "smt proof: resolution without premises"
  if pols.size + 1 != prems.size || pivots.size + 1 != prems.size then
    throwError "smt proof: resolution: {prems.size} premises, {pivots.size} pivots"
  let isFalse := (← atomName? c) == some "false"
  let body (hC? : Option Expr) : PM Expr := do
    let falseN ← internNode (.atom "false")
    let idF := mkLambda `h .default (mkConst ``False) (mkBVar 0)
    let mut cc : ClauseCtx := { falses := ({} : Std.HashMap Nat Expr).insert falseN idF }
    -- `¬C`, and the falsity of each of its literals
    if let some hC := hC? then
      cc := { falses := cc.falses.insert c hC }
      if let some cs ← orArgs? c then
        -- (along the right-nested disjunction: `¬(c₁ ∨ R)` gives `¬c₁` and `¬R`, shared, so
        -- the proofs are linear in the clause, not quadratic)
        let mut rest := hC
        let mut e := cE
        for h : i in [0:cs.size] do
          let pf ← if i + 1 == cs.size then pure rest else do
            let some (a, b) := e.app2? ``Or | throwError "smt proof: not a disjunction"
            let l := mkApp3 (mkConst ``not_or_left') a b rest
            rest := mkApp3 (mkConst ``not_or_right') a b rest
            e := b
            pure l
          unless cc.falses.contains cs[i] do cc := { falses := cc.falses.insert cs[i] pf }
    for k in [0:prems.size - 1] do
      let i := prems.size - 1 - k
      let (p, hp) := prems[i]!
      let piv := pivots[i - 1]!
      let pol := pols[i - 1]!
      let notPiv ← notNode piv
      -- the literal of `p` that is derived: `¬L` if `L` occurs positively in the resolvent
      let x := if pol then notPiv else piv
      let (xE, _) ← readNode x
      let (pE, _) ← readNode p
      let hx ← propagate cc hp pE (← clauseLits p (some x)) (some x) xE
      if pol then
        -- `hx : ¬R(L)`: `L` is false
        cc := { falses := cc.falses.insert piv hx }
      else
        -- `hx : R(L)`: `¬L` is false
        -- (`¬¬R(L)` without a binder: see `propagate`)
        cc := { falses := cc.falses.insert notPiv (mkApp2 (mkConst ``not_not_intro) xE hx) }
    let (p, hp) := prems[0]!
    let (pE, _) ← readNode p
    propagate cc hp pE (← clauseLits p none) none (mkConst ``False)
  if isFalse then return ← body none
  let lam ← withLocal `hC (mkNot cE) fun hC => body (some hC)
  return mkApp2 (mkConst ``Classical.byContradiction) cE lam

/-! ## Tactics: fallback for steps, bridges for assumptions -/

initialize registerTraceClass `smgmt.proof

/-- Close `goal` (in the reconstruction's context) by the tactic `tac` within `ms` ms. -/
def tacProof (goal : Expr) (tac : String) (ms : Nat) (closed := false) : PM (Option Expr) := do
  let deadline := min (← get).deadline ((← IO.monoMsNow) + ms)
  if (← IO.monoMsNow) ≥ deadline then return none
  -- (in a context without the reconstruction's proofs: a step proved with the assumption of an
  -- enclosing scope could not be used outside of it, and the steps would only slow tactics down;
  -- for a `closed` goal also without its variables, which a tactic could use as witnesses)
  let rs ← getThe ReadState
  let lctx0 := (← read).lctx0
  let lctx := if closed then lctx0 else rs.hyps.foldl (fun l h => l.erase h) rs.lctx
  let insts := (← read).localInsts
  liftM (m := MetaM) <| withLCtx lctx insts do
    let env ← getEnv
    let .ok stx := Parser.runParserCategory env `tactic tac
      | throwError "smt proof: cannot parse tactic {tac}"
    let s ← saveState
    let msgs := (← getThe Core.State).messages
    let mvar ← mkFreshExprMVar goal
    let r ← tryCatchRuntimeEx (
        withDeadline deadline <| withIsolatedHeartbeats <|
          withTheReader Core.Context (fun c => { c with maxHeartbeats := 0, maxRecDepth := max c.maxRecDepth 20000 }) <|
          Term.TermElabM.run' (do
            let gs ← withEnableInfoTree false <| Term.withoutErrToSorry <|
              Lean.Elab.Tactic.run mvar.mvarId! (Lean.Elab.Tactic.withoutRecover (Lean.Elab.Tactic.evalTactic stx))
            pure gs.isEmpty))
      fun ex => do
        if ex.isInterrupt then
          if let some tk := (← readThe Core.Context).cancelTk? then
            if ← tk.isSet then throw ex
        pure none
    -- (the tactic's messages, e.g. linter warnings, are not the user's)
    modifyThe Core.State fun st => { st with messages := msgs }
    if r == some true then
      let pf ← instantiateMVars mvar
      -- (error recovery of a tactic can leave `sorry` behind, its error message discarded above)
      if !pf.hasMVar && !pf.hasSorry then return some pf
    s.restore
    return none

/-- The fallback tactics for a step (on `premises → conclusion`). -/
def fallbackTacs : List String := [
  "(intros; first | rfl | (simp only [Smgmt.Proof.forall_or_left', Smgmt.Proof.forall_or_right', \
    Smgmt.Proof.forall_and', Smgmt.Proof.forall_imp_left', Smgmt.Proof.forall_ite', Classical.not_forall, \
    Classical.not_not, not_exists, Smgmt.Proof.bool_double_not_elim, Smgmt.Proof.eq_True, \
    Smgmt.Proof.eq_False]; done) | omega | (apply propext; constructor <;> intro h <;> omega) | grind | (apply propext; constructor <;> intro h <;> grind) | simp_all)"]

/-- `e` rewritten by `simp only [lemmas]`: the result and a proof of `e = result` (`none`:
unchanged or no proof). -/
initialize simpThmsCache : IO.Ref (Std.HashMap (List Name) SimpTheorems) ← IO.mkRef {}

def simpOnly (lemmas : List Name) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  -- (the lemmas' discrimination tree once: `addConst` per call was most of a small `simp`)
  let thms ← match (← simpThmsCache.get)[lemmas]? with
    | some t => pure t
    | none => do
      let mut thms : SimpTheorems := {}
      for l in lemmas do thms ← thms.addConst l
      simpThmsCache.modify (·.insert lemmas thms)
      pure thms
  let cfg : Simp.Config := { zeta := false, proj := false, decide := false }
  let cfg := { cfg with autoUnfold := false, ground := false, dsimp := false }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Lean.Meta.simp e ctx
  if r.expr == e then return none
  let some pf := r.proof? | return some (r.expr, ← mkEqRefl e)
  return some (r.expr, pf)

/-- The rewrites of the first fallback tactic, by `Meta.simp` directly (a step of the
miniscoping rules, `quant-miniscope-or` & co., without premises: 2 ms instead of 15–30 ms). -/
def fallbackSimpLemmas : List Name :=
  [``Smgmt.Proof.forall_or_left', ``Smgmt.Proof.forall_or_right', ``Smgmt.Proof.forall_and',
   ``Smgmt.Proof.forall_imp_left', ``Smgmt.Proof.forall_ite', ``Classical.not_forall,
   ``Classical.not_not, ``not_exists, ``Smgmt.Proof.bool_double_not_elim, ``Smgmt.Proof.eq_True,
   ``Smgmt.Proof.eq_False, ``eq_self]

/-- Prove `cE` from the premises (readings `ps`, proofs `hs`) by a fallback tactic. -/
def fallback (cE : Expr) (ps hs : Array Expr) : PM (Option Expr) := do
  unless (← get).fallbackOn do return none
  if ps.isEmpty then
    -- (in the context without the reconstruction's proofs, as the tactics: thousands of
    -- `let`s slow `simp` down)
    let rs ← getThe ReadState
    let lctx := rs.hyps.foldl (fun l h => l.erase h) rs.lctx
    let insts := (← read).localInsts
    let q0 ← IO.monoNanosNow
    let r ← try timed "fallback-simp" (liftM (m := MetaM) <| withLCtx lctx insts (simpOnly fallbackSimpLemmas cE)) catch ex => do
      trace[smgmt.proof] "fallback simp: {ex.toMessageData}"; pure none
    if (← IO.getEnv "SMT_PROOF_KTEST").isSome then
      dbgLog s!"fsimp {((← IO.monoNanosNow) - q0) / 1000}us size {cE.approxDepth} ok={r.any (·.1.isTrue)}"
    if let some (r, pf) := r then
      if r.isTrue then return some (mkApp2 (mkConst ``of_eq_true) cE pf)
      trace[smgmt.proof] "fallback simp: {← ppE r}"
  let goal := ps.foldr (fun p acc => mkForall `h .default p acc) cE
  for tac in fallbackTacs do
    if let some pf ← tacProof goal tac (← get).stepMs then
      return some (mkAppN pf hs)
  return none

/-- The bridge tactic: `P → R(A)` for a Lean fact `P` and the reading `R(A)` of its translation. -/
def bridgeTac : String :=
  "(intro h; first | exact h | (simp only [Smgmt.Proof.eq_True, Smgmt.Proof.eq_False, decide_eq_true_eq, Bool.decide_eq_true, and_imp, ne_eq] at h ⊢; exact h) | grind | simp_all | omega)"

/-! ### Bridges: a Lean fact `p` and the reading `r` of its translation

`bridgeProp p r` proves `p = r` by the structure the translation gives to Lean terms
(`Smgmt/Translate.lean`), case by case: congruence where the two agree; `b = true` for a `Bool`
`b` is translated as `(= b' true)`, read as `R(b') = True` (`bBool`: `(b = true) = R(b')`); a `Nat`
`n` is an `Int` (`bNat`: `(↑n : Int) = R(n')`: casts of `+ * - / %`, `Nat` comparisons, binders
`∀ n : Nat` ↦ `∀ x : Int, x ≥ 0 → …`); `↔` ↦ `=`; premises `a → b → c` ↦ `a ∧ b → c`;
`Decidable` instances of `if`s. The context holds the guards `x ≥ 0` of `Int` variables that stand
for `Nat` binders (`bridgeFact`). -/

/-- The bridges' context: the guards of `Int` variables that stand for `Nat` binders
(`bridgeFact`), the `@[smt_inline]` equations the translation used (`TransState.usedInlines`,
unfolded by `bInline`), and how many more unfoldings by them are allowed (against an equation
whose right-hand side unfolds again). -/
structure BCtx where
  guards : Std.HashMap FVarId Expr := {}
  inlines : Array Name := #[]
  fuel : Nat := 64

abbrev BM := ReaderT BCtx MetaM

def isConstNamed (e : Expr) (n : Name) : Bool := e.isConstOf n

/-- `e = true` with `e : Bool` -/
def boolTrue? (e : Expr) : Option Expr :=
  match e.eq? with
  | some (ty, b, t) => if ty.isConstOf ``Bool && t.isConstOf ``Bool.true then some b else none
  | none => none

mutual
/-- `p = r`, both propositions. -/
partial def bProp (p r : Expr) : BM (Option Expr) := do
  if ← withReducible (isDefEq p r) then return some (← mkEqRefl p)
  -- a handler's bridge lemma (`@[smt_bridge]`)
  for lem in (← getTheoryState).bridges do
    if let some h ← bLemma lem p r then return some h
  -- the reading `X = True` / `X = False` (a translated `(= φ true)`)
  if let some (_, x, t) := r.eq? then
    if t.isConstOf ``True then
      if let some h ← bProp p x then return some (← mkEqTrans h (mkApp (mkConst ``eq_True_symm) x))
    if t.isConstOf ``False then
      if let some p' := p.not? then
        if let some h ← bProp p' x then
          return some (← mkEqTrans (← mkCongrArg (mkConst ``Not) h) (mkApp (mkConst ``not_eq_False_symm) x))
  -- `b = true` / `b = false` for a `Bool` `b`
  if let some (ty, b, v) := p.eq? then
    if ty.isConstOf ``Bool then
      if v.isConstOf ``Bool.true then return ← bBool b r
      if v.isConstOf ``Bool.false then
        let some h ← bProp (mkNot (← mkEq b (mkConst ``Bool.true))) r | return none
        return some (← mkEqTrans (mkApp (mkConst ``bool_eq_false_lift) b) h)
  -- equations and comparisons at `Bool` and `Nat`
  if let (some (ty, x, y), some (rty, xr, yr)) := (p.eq?, r.eq?) then
    if ty.isConstOf ``Bool && rty.isProp then
      let some h₁ ← bBool x xr | return none
      let some h₂ ← bBool y yr | return none
      let F ← withLocalDeclD `a propE fun a => withLocalDeclD `b propE fun b => do
        mkLambdaFVars #[a, b] (← mkEq a b)
      let lhs := mkApp2 (mkConst ``bool_eq_prop) x y
      return some (← mkEqTrans lhs (← mkCongr (← mkCongrArg F h₁) h₂))
    if ty.isConstOf ``Nat && rty == intE then
      let some h₁ ← bNat x xr | return none
      let some h₂ ← bNat y yr | return none
      return some (← mkAppM ``nat_eq_lift #[h₁, h₂])
  for (n, lem) in [(``LT.lt, ``nat_lt_lift), (``LE.le, ``nat_le_lift)] do
    if p.isAppOfArity n 4 && r.isAppOfArity n 4 && (p.getArg! 0).isConstOf ``Nat && r.getArg! 0 == intE then
      let some h₁ ← bNat (p.getArg! 2) (r.getArg! 2) | return none
      let some h₂ ← bNat (p.getArg! 3) (r.getArg! 3) | return none
      return some (← mkAppM lem #[h₁, h₂])
  for (n, n', lem) in [(``GT.gt, ``LT.lt, ``nat_lt_lift), (``GE.ge, ``LE.le, ``nat_le_lift)] do
    if (p.isAppOfArity n 4 || p.isAppOfArity n' 4) && (p.getArg! 0).isConstOf ``Nat then
      let p' ← whnfR p
      let r' ← whnfR r
      if p'.isAppOfArity n' 4 && r'.isAppOfArity n' 4 && r'.getArg! 0 == intE then
        let some h₁ ← bNat (p'.getArg! 2) (r'.getArg! 2) | return none
        let some h₂ ← bNat (p'.getArg! 3) (r'.getArg! 3) | return none
        return some (← mkAppM lem #[h₁, h₂])
  -- `a ≥ b` / `a > b` (any type) read as `b ≤ a` / `b < a`: by definitional unfolding
  -- (a protocol VC: `(if b = true then … else …).f ≥ 0`, bridged
  -- by the tactic, 4 s)
  if (p.isAppOfArity ``GE.ge 4 && r.isAppOfArity ``LE.le 4) ||
      (p.isAppOfArity ``GT.gt 4 && r.isAppOfArity ``LT.lt 4) then
    let #[α, inst, a, b] := p.getAppArgs | return none
    let op := if p.isAppOf ``GE.ge then ``LE.le else ``LT.lt
    return ← bProp (mkApp4 (mkConst op p.getAppFn.constLevels!) α inst b a) r
  if p.isAppOfArity ``Ne 3 then
    let some (α, a, b) := p.ne? | return none
    let _ := α
    -- (`r` too: the condition of a reading's `dite`, `Int.toNat 5 ≠ 10`, t1_L455)
    let r ← match r.ne? with
      | some (_, a', b') => mkNot <$> mkEq a' b'
      | none => pure r
    return ← bProp (mkNot (← mkEq a b)) r
  if let (some (a, b), some (_, a', b')) := (p.iff?, r.eq?) then
    let some h₁ ← bProp a a' | return none
    let some h₂ ← bProp b b' | return none
    let F ← withLocalDeclD `a propE fun a => withLocalDeclD `b propE fun b => do
      mkLambdaFVars #[a, b] (← mkEq a b)
    return some (← mkEqTrans (mkApp2 (mkConst ``iff_eq_eq') a b) (← mkCongr (← mkCongrArg F h₁) h₂))
  -- a `Prop`-valued definition that the translation unfolded to expose a `∀` (`unfoldPiHead`, as
  -- for the facts: `IsPerm xs ys` translated as `∀ a, cnt a xs = cnt a ys`): definitional
  if r.isForall && !p.isForall && p.getAppFn.isConst then
    let p' ← unfoldPiHead p
    if p'.isForall then
      let some h ← bProp p' r | return none
      return some (← mkExpectedTypeHint h (← mkEq p r))
  match p, r with
  | .forallE n t b bi, .forallE _ t' b' _ =>
    if !b.hasLooseBVars && !b'.hasLooseBVars then
      -- `a → b → … → c` vs `a ∧ (b ∧ …) → c`: `(a → X) = (A → (B → c'))`, then uncurried
      if let some (A, B) := t'.and? then
        if b.isForall then
          if let some h₁ ← bProp t A then
            if let some h₂ ← bProp b (mkForall `h .default B b') then
              let h ← mkAppM ``implies_congr #[h₁, h₂]
              return some (← mkEqTrans h (mkApp3 (mkConst ``curry_eq) A B b'))
      let some h₁ ← bProp t t' | return none
      let some h₂ ← bProp b b' | return none
      return some (← mkAppM ``implies_congr #[h₁, h₂])
    -- `∀ h : P, Q h` over a proof, translated as `A → B`
    if b.hasLooseBVars && !b'.hasLooseBVars then
      if ← isProp t then
        let some h₁ ← bProp t t' | return none
        return ← withLocalDecl n bi t fun hp => do
          let some h₂ ← bProp (b.instantiate1 hp) b' | return none
          return some (mkApp6 (mkConst ``forall_prop_imp_eq) t t' b' (.lam n t b bi) h₁
            (← mkLambdaFVars #[hp] h₂))
    let tw ← whnfR t
    if tw.isConstOf ``Bool && t'.isProp then
      -- a `Bool` binder reads as a `Prop` binder (`b ↦ decide a`)
      return ← withLocalDecl n bi t' fun a => do
        let some h ← bProp (b.instantiate1 (mkDecideCls a)) (b'.instantiate1 a) | return none
        return some (mkApp3 (mkConst ``forall_bool_prop) (.lam n t b bi) (.lam n t' b' bi) (← mkLambdaFVars #[a] h))
    if tw.isConstOf ``Nat && t' == intE then
      -- `∀ n : Nat, B n` vs `∀ x : Int, x ≥ 0 → B' x`
      let .forallE _ g b'' _ := b' | return none
      if b''.hasLooseBVar 0 then return none
      let _ := g
      return ← withLocalDecl n bi t fun x => do
        let xi := mkApp3 (mkConst ``Nat.cast [0]) intE (mkConst ``instNatCastInt) x
        let some h ← bProp (b.instantiate1 x) ((b''.lowerLooseBVars 1 1).instantiate1 xi) | return none
        let B := Expr.lam n t b bi
        let B' := Expr.lam n t' (b''.lowerLooseBVars 1 1) bi
        return some (mkApp3 (mkConst ``forall_nat_lift) B B' (← mkLambdaFVars #[x] h))
    unless ← withReducible (isDefEq t t') do return none
    withLocalDecl n bi t fun x => do
      let some h ← bProp (b.instantiate1 x) (b'.instantiate1 x) | return none
      return some (← mkAppM ``forall_congr_eq #[← mkLambdaFVars #[x] h])
  | _, _ =>
    -- `∃`
    -- `∃ h : P, Q h` over a proof (`∃ h : i < l.length, l[i] = a`), translated as `A ∧ B`
    if p.isAppOfArity ``Exists 2 && r.isAppOfArity ``And 2 then
      let .lam n t b bi := p.getArg! 1 | return none
      if ← isProp t then
        let some h₁ ← bProp t (r.getArg! 0) | return none
        return ← withLocalDecl n bi t fun hp => do
          let some h₂ ← bProp (b.instantiate1 hp) (r.getArg! 1) | return none
          return some (mkApp6 (mkConst ``exists_prop_and_eq) t (r.getArg! 0) (r.getArg! 1)
            (.lam n t b bi) h₁ (← mkLambdaFVars #[hp] h₂))
    if p.isAppOfArity ``Exists 2 && r.isAppOfArity ``Exists 2 then
      let .lam n t b bi := p.getArg! 1 | return none
      let .lam _ t' b' _ := r.getArg! 1 | return none
      let tw ← whnfR t
      if tw.isConstOf ``Bool && t'.isProp then
        return ← withLocalDecl n bi t' fun a => do
          let some h ← bProp (b.instantiate1 (mkDecideCls a)) (b'.instantiate1 a) | return none
          return some (mkApp3 (mkConst ``exists_bool_prop) (.lam n t b bi) (.lam n t' b' bi) (← mkLambdaFVars #[a] h))
      if tw.isConstOf ``Nat && t' == intE then
        let some (_, b'') := b'.and? | return none
        return ← withLocalDecl n bi t fun x => do
          let xi := mkApp3 (mkConst ``Nat.cast [0]) intE (mkConst ``instNatCastInt) x
          let some h ← bProp (b.instantiate1 x) (b''.instantiate1 xi) | return none
          return some (mkApp3 (mkConst ``exists_nat_lift) (.lam n t b bi) (.lam n t' b'' bi) (← mkLambdaFVars #[x] h))
      unless ← withReducible (isDefEq t t') do return none
      return ← withLocalDecl n bi t fun x => do
        let some h ← bProp (b.instantiate1 x) (b'.instantiate1 x) | return none
        return some (← mkAppM ``exists_congr_eq #[← mkLambdaFVars #[x] h])
    if p.isAppOfArity ``dite 5 && r.isAppOfArity ``ite 5 then
      return ← bDiteIte p r
    -- (a `Prop`-valued application with a proof argument, read as a `dite`: `bTerm`)
    if r.isAppOfArity ``dite 5 && !p.isAppOf ``dite then
      if let some h ← bTerm p r then return some h
    if let some h ← bInline p r then return some h
    if let some h ← bCongr p r then return some h
    bUnfold p r

/-- `(b = true) = r` for a `Bool` term `b` and a proposition `r`. -/
partial def bBool (b r : Expr) : BM (Option Expr) := do
  -- (an uninterpreted `Bool`-valued application: `r` is `b' = true`)
  if let some b' := boolTrue? r then
    let some h ← bTerm b b' | return none
    return some (← mkAppM ``bool_app_lift #[h])
  match b.getAppFnArgs with
  | (``Bool.true, #[]) => if r.isConstOf ``True then return some (mkConst ``bool_true_lift) else return none
  | (``Bool.false, #[]) => if r.isConstOf ``False then return some (mkConst ``bool_false_lift) else return none
  | (``not, #[x]) =>
    let some r' := r.not? | return none
    let some h ← bBool x r' | return none
    return some (← mkAppM ``bnot_lift #[h])
  | (``and, #[x, y]) =>
    let some (rx, ry) := r.and? | return none
    let some h₁ ← bBool x rx | return none
    let some h₂ ← bBool y ry | return none
    return some (← mkAppM ``band_lift #[h₁, h₂])
  | (``or, #[x, y]) =>
    let some (rx, ry) := r.app2? ``Or | return none
    let some h₁ ← bBool x rx | return none
    let some h₂ ← bBool y ry | return none
    return some (← mkAppM ``bor_lift #[h₁, h₂])
  | (``Decidable.decide, #[q, inst]) =>
    let some h ← bProp q r | return none
    -- (the term's own instance: a synthesised one, e.g. `instDecidableEqInt` for
    -- `Classical.propDecidable (x = y)`, or `instDecidableOr` under `open Classical`, is not
    -- definitionally the same, and the kernel rejects the proof — Veil's FloodSet
    -- `advanceRound_same_seen_if_synced`, `Tests/ProofReconBridge.lean`)
    return some (mkApp4 (mkConst ``decide_lift) q r inst h)
  | (``ite, #[_, c, inst, x, y]) =>
    unless r.isAppOfArity ``ite 5 do return none
    let #[_, c', inst', x', y'] := r.getAppArgs | return none
    let some hc ← bProp c c' | return none
    let some ha ← bBool x x' | return none
    let some hb ← bBool y y' | return none
    return some (mkAppN (mkConst ``bool_ite_lift) #[c, c', inst, inst', x, y, x', y', hc, ha, hb])
  | (``BEq.beq, #[_, _, x, y]) =>
    let some (_, rx, ry) := r.eq? | return none
    let some h₁ ← bTerm x rx | return none
    let some h₂ ← bTerm y ry | return none
    -- (the term's `BEq` instance, as for `decide`)
    let #[α, inst, _, _] := b.getAppArgs | return none
    try return some (← mkAppOptM ``beq_lift #[α, inst, none, none, none, none, none, h₁, h₂])
    catch _ => return none
  | _ => return none

/-- `(↑n : Int) = r` for a `Nat` term `n`. -/
partial def bNat (n r : Expr) : BM (Option Expr) := do
  let cast (e : Expr) := mkApp3 (mkConst ``Nat.cast [0]) intE (mkConst ``instNatCastInt) e
  if ← withReducible (isDefEq (cast n) r) then return some (← mkEqRefl r)
  -- numerals (the kernel evaluates the cast)
  if let (some k, some k') := (n.nat?, r.int?) then
    if (k : Int) == k' then return some (← mkExpectedTypeHint (← mkEqRefl r) (← mkEq (cast n) r))
  -- `↑(f …)`: an uninterpreted `Nat`-valued term
  if r.isAppOfArity ``Nat.cast 3 then
    let some h ← bTerm n (r.getArg! 2) | return none
    return some (← mkAppM ``nat_cast_lift #[h])
  -- `↑(Int.toNat x)` with the guard `x ≥ 0`
  if n.isAppOfArity ``Int.toNat 1 then
    if let .fvar x := n.getArg! 0 then
      if let some g := (← read).guards[x]? then
        if ← withReducible (isDefEq (n.getArg! 0) r) then return some (mkApp2 (mkConst ``toNat_guard) (n.getArg! 0) g)
  let two (lem : Name) (a b : Expr) (k : Expr → Expr → Bool) : BM (Option Expr) := do
    let some (ra, rb) := (do
        let args := r.getAppArgs
        if args.size < 2 then none else
        let ra := args[args.size - 2]!
        let rb := args[args.size - 1]!
        if k ra rb then some (ra, rb) else none) | return none
    let some h₁ ← bNat a ra | return none
    let some h₂ ← bNat b rb | return none
    try return some (← mkAppM lem #[h₁, h₂]) catch _ => return none
  match n.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    if r.isAppOfArity ``HAdd.hAdd 6 then two ``nat_add_lift a b fun _ _ => true else return none
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if r.isAppOfArity ``HMul.hMul 6 then two ``nat_mul_lift a b fun _ _ => true else return none
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    if r.isAppOfArity ``HDiv.hDiv 6 then two ``nat_div_lift a b fun _ _ => true
    else if r.isAppOfArity ``ite 5 then
      let e := r.getArg! 4
      let some h₁ ← bNat a (e.getArg! 4) | return none
      let some h₂ ← bNat b (e.getArg! 5) | return none
      try return some (← mkAppM ``nat_div_lift' #[h₁, h₂]) catch _ => return none
    else return none
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    if r.isAppOfArity ``HMod.hMod 6 then two ``nat_mod_lift a b fun _ _ => true
    else if r.isAppOfArity ``ite 5 then
      let e := r.getArg! 4
      let some h₁ ← bNat a (e.getArg! 4) | return none
      let some h₂ ← bNat b (e.getArg! 5) | return none
      try return some (← mkAppM ``nat_mod_lift' #[h₁, h₂]) catch _ => return none
    else return none
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    unless r.isAppOfArity ``ite 5 do return none
    let e := r.getArg! 3
    unless e.isAppOfArity ``HSub.hSub 6 do return none
    let some h₁ ← bNat a (e.getArg! 4) | return none
    let some h₂ ← bNat b (e.getArg! 5) | return none
    try return some (← mkAppM ``nat_sub_lift #[h₁, h₂]) catch _ => return none
  | (``ite, #[_, c, i, a, b]) =>
    unless r.isAppOfArity ``ite 5 do return none
    let some hc ← bProp c (r.getArg! 1) | return none
    let some ha ← bNat a (r.getArg! 3) | return none
    let some hb ← bNat b (r.getArg! 4) | return none
    return some (mkApp3 (mkAppN (mkConst ``nat_ite_lift) #[c, r.getArg! 1, i, r.getArg! 2, a, b, r.getArg! 3, r.getArg! 4]) hc ha hb)
  | (``Nat.succ, #[a]) =>
    unless r.isAppOfArity ``HAdd.hAdd 6 do return none
    let some h ← bNat a (r.getArg! 4) | return none
    try return some (← mkAppM ``nat_succ_lift #[h]) catch _ => return none
  | _ => return none

/-- `e = r` at the same (non-`Prop`) type. -/
partial def bTerm (e r : Expr) : BM (Option Expr) := do
  if ← withReducible (isDefEq e r) then return some (← mkEqRefl e)
  -- a `Nat` argument `Int.toNat X` / a `Bool` argument `decide Q`
  if r.isAppOfArity ``Int.toNat 1 then
    let some h ← bNat e (r.getArg! 0) | return none
    return some (← mkAppM ``toNat_lift #[h])
  if r.isAppOfArity ``Decidable.decide 2 then
    let some h ← bBool e (r.getArg! 0) | return none
    return some (mkApp4 (mkConst ``decide_term_lift) e (r.getArg! 0) (r.getArg! 1) h)
  -- `n % m`, `n / m` (`Int`, `Rat`): translated with a case for a zero divisor
  if r.isAppOfArity ``ite 5 then
    for (op, lem, pos) in [(``HMod.hMod, ``int_mod_lift, 4), (``HDiv.hDiv, ``int_div_lift, 4),
        (``HDiv.hDiv, ``rat_div_lift, 4)] do
      if e.isAppOfArity op 6 then
        let el := r.getArg! pos
        if el.isAppOfArity op 6 then
          if let some h₁ ← bTerm (e.getArg! 4) (el.getArg! 4) then
            if let some h₂ ← bTerm (e.getArg! 5) (el.getArg! 5) then
              if let some pf ← (try some <$> mkAppM lem #[h₁, h₂] catch _ => pure none) then
                return some pf
  -- a `dite` whose branches use the condition only in proof arguments, read as an `ite`
  if e.isAppOfArity ``dite 5 && r.isAppOfArity ``ite 5 then
    return ← bDiteIte e r
  -- the reading of an application with a proof argument: `if h : c then t h else d`, with `c`
  -- from the type of `e`'s proof argument
  if r.isAppOfArity ``dite 5 && !e.isAppOf ``dite then
    let #[ty, c, inst, t, el] := r.getAppArgs | return none
    -- (the proof arguments with their types as the function expects them: `hn : 1 ≤ n` as
    -- `0 < n` in `⟨n, hn⟩ : {n // 0 < n}`, gt_subtype_forall_defeq)
    let mut fty ← inferType e.getAppFn
    let mut pas : Array (Expr × Expr) := #[]
    for a in e.getAppArgs do
      fty ← whnf fty
      let .forallE _ d b _ := fty | break
      if ← isProof a then pas := pas.push (a, d.headBeta)
      fty := b.instantiate1 a
    for (a, aTy) in pas do
      let some (aTy, h₁) ← (do
          if let some h ← bProp aTy c then return some (aTy, h)
          let aTy' ← inferType a
          if let some h ← bProp aTy' c then return some (aTy', h)
          return none) | continue
      let hc := mkApp4 (mkConst ``Eq.mp [Level.zero]) aTy c h₁ a
      let some h₂ ← bTerm e (t.beta #[hc]) | continue
      let u ← getLevel ty
      let dp := mkAppN (mkConst ``dite_eq_left [u]) #[c, inst, hc, ty, t, el]
      return some (← mkEqTrans h₂ (← mkEqSymm dp))
    return none
  if let some h ← bInline e r then return some h
  if let some h ← bCongr e r then return some h
  bUnfold e r

/-- `dite c t e = ite c' T E` (`dite_ite_lift`): the branches bridged under their hypotheses. -/
partial def bDiteIte (e r : Expr) : BM (Option Expr) := do
  let #[α, c, hc, t, el] := e.getAppArgs | return none
  let #[_, c', hc', T, E] := r.getAppArgs | return none
  let some h₁ ← bProp c c' | return none
  let some h₂ ← withLocalDeclD `h c fun h => do
    let some q ← bAny (t.beta #[h]) T | return none
    return some (← mkLambdaFVars #[h] q) | return none
  let some h₃ ← withLocalDeclD `h (mkNot c) fun h => do
    let some q ← bAny (el.beta #[h]) E | return none
    return some (← mkLambdaFVars #[h] q) | return none
  let u ← getLevel α
  return some (mkAppN (mkConst ``dite_ite_lift [u]) #[α, c, c', hc, hc', t, el, T, E, h₁, h₂, h₃])

/-- `e = r` for an application `e` that the translation unfolded by an `@[smt_inline]` equation
(`theoryApp?`: `iabs x` translated as its `if`): the equation `e = rhs` (or `e ↔ rhs`), then
`rhs` bridged to `r`. Only the equations the translation used (`BCtx.inlines`). -/
partial def bInline (e r : Expr) : BM (Option Expr) := do
  let ctx ← read
  if ctx.fuel == 0 || ctx.inlines.isEmpty then return none
  let some c := e.getAppFn.constName? | return none
  if r.getAppFn.isConstOf c then return none
  for eqn in ctx.inlines do
    let lem ← mkConstWithFreshMVarLevels eqn
    let (xs, _, body) ← forallMetaTelescopeReducing (← inferType lem)
    let some (lhs, rhs, isIff) := (body.eq?.map fun (_, l, r) => (l, r, false)) <|>
        (body.iff?.map fun (l, r) => (l, r, true)) | continue
    unless lhs.getAppFn.isConstOf c do continue
    unless ← isDefEq lhs e do continue
    let pf ← instantiateMVars (mkAppN lem xs)
    let rhs ← instantiateMVars rhs
    if pf.hasMVar || rhs.hasMVar then continue
    let h₁ ← if isIff then mkPropExt pf else pure pf
    let some h₂ ← withReader ({ · with fuel := ctx.fuel - 1 }) (bAny rhs.headBeta r) | continue
    return some (← mkEqTrans h₁ h₂)
  return none

/-- Congruence: the same head, the arguments bridged (instances of `ite` may differ). -/
partial def bCongr (p r : Expr) : BM (Option Expr) := do
  let f := p.getAppFn
  let g := r.getAppFn
  let as := p.getAppArgs
  let bs := r.getAppArgs
  unless as.size == bs.size && as.size > 0 && ((f.isConst && g.isConst && f.constName! == g.constName!) || (f.isFVar && f == g)) do
    return none
  unless ← withReducible (isDefEq f g) do return none
  -- proof arguments, whose types depend on the other arguments (`⟨n, h⟩`, `xs[i]'h`,
  -- `l.getLast h`): the congruence theorem of `f` with the proofs cast (`mkCongrSimp?`; the
  -- right-hand side's proofs differ from `r`'s only up to proof irrelevance)
  if f.isConst && (← as.anyM fun a => isProof a) then
    if let some thm ← (try mkCongrSimp? f catch _ => pure none) then
      if thm.argKinds.size == as.size then
        let mut args := #[]
        for i in [0:as.size] do
          match thm.argKinds[i]! with
          | .fixed =>
            unless ← withReducible (isDefEq as[i]! bs[i]!) do return none
            args := args.push as[i]!
          | .fixedNoParam => pure ()
          | .eq =>
            if ← withReducible (isDefEq as[i]! bs[i]!) then
              args := args.push as[i]! |>.push as[i]! |>.push (← mkEqRefl as[i]!)
            else
              let some h ← bAny as[i]! bs[i]! | return none
              args := args.push as[i]! |>.push bs[i]! |>.push h
          | .cast => args := args.push as[i]!
          | _ => return none
        return some (mkAppN thm.proof args)
  if f.isConstOf ``ite && as.size == 5 then
    let some hc ← bProp as[1]! bs[1]! | return none
    let some ha ← bAny as[3]! bs[3]! | return none
    let some hb ← bAny as[4]! bs[4]! | return none
    return some (mkApp (mkApp (mkApp (mkAppN (mkConst ``ite_lift (f.constLevels!)) #[as[0]!, as[1]!, bs[1]!, as[2]!, bs[2]!,
      as[3]!, bs[3]!, as[4]!, bs[4]!]) hc) ha) hb)
  let mut acc ← mkEqRefl f
  for i in [0:as.size] do
    if ← withReducible (isDefEq as[i]! bs[i]!) then
      acc ← mkCongrFun acc as[i]!
    else
      let some h ← bAny as[i]! bs[i]! | return none
      acc ← mkCongr acc h
  return some acc

/-- `p = r` by the bridge lemma `lem : ∀ xs, lhs = rhs` (`↔`): `lhs` unified with `p`, then
`rhs = r`. -/
partial def bLemma (lem : Name) (p r : Expr) : BM (Option Expr) := do
  let s : Meta.SavedState ← (saveState : MetaM _)
  try
    let c ← mkConstWithFreshMVarLevels lem
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType c)
    let (lhs, rhs, isIff) ← match ty.eq?, ty.iff? with
      | some (_, l, r), _ => pure (l, r, false)
      | none, some (l, r) => pure (l, r, true)
      | none, none => s.restore; return none
    unless ← isDefEq lhs p do s.restore; return none
    for m in ms do
      if !(← m.mvarId!.isAssigned) then
        let mty ← instantiateMVars (← inferType m)
        if (← isClass? mty).isSome then
          let some i ← synthInstance? mty | s.restore; return none
          unless ← isDefEq m i do s.restore; return none
    let h₁ ← instantiateMVars (mkAppN c ms)
    if h₁.hasMVar then s.restore; return none
    let rhs ← instantiateMVars rhs
    let h₁ ← if isIff then mkPropExt h₁ else pure h₁
    let some h₂ ← bProp rhs r | s.restore; return none
    return some (← mkEqTrans h₁ h₂)
  catch _ => s.restore; return none

/-- `e = r` through one δ-step of the non-recursive definition at the head of `e` or `r`: a
predicate of the fact that the translation unfolded (`MSet.Sub s t` ↦ `∀ y, mem y s → mem y t`),
a reading defined by the user (`@[smt_reading]`). The last resort of `bProp`/`bTerm`. -/
partial def bUnfold (e r : Expr) : BM (Option Expr) := do
  -- (the reading's side first: its definitions are the user's, e.g. `@[smt_reading]`)
  for lhs in [false, true] do
    let x := if lhs then e else r
    let .const c _ := x.getAppFn | continue
    let some (.defnInfo info) := (← getEnv).find? c | continue
    -- (only a reading defined by the user, and on the fact's side a predicate: not instances or
    -- class methods, and not every definition at every failed node)
    if lhs then
      if (← getEnv).isProjectionFn c || isInstanceCore (← getEnv) c then continue
      unless ← isProp x do continue
    else
      unless (← getTheoryState).readings.any fun _ rs => rs.any fun r => r.isDef && r.const == c do
        continue
    -- (non-recursive: no structural or well-founded recursion, no self-reference)
    if info.value.find? (fun y => match y with
        | .const n _ => n == c || n == ``WellFounded.fix || (n matches .str _ "brecOn")
        | _ => false) |>.isSome then continue
    let some x' ← (try unfoldDefinition? x catch _ => pure none) | continue
    -- (β, and `match`es on constructors: a reading `match o with | some v => … | none => …`)
    let x' ← whnfCore x'
    let some h ← (if lhs then bAny x' r else bAny e x') | continue
    return some (← mkExpectedTypeHint h (← mkEq e r))
  return none

/-- `e = r` (same type): `bProp` for propositions, `bTerm` otherwise; lambdas by `funext`. -/
partial def bAny (e r : Expr) : BM (Option Expr) := do
  if let (.lam n t b bi, .lam _ t' b' _) := (e, r) then
    unless ← withReducible (isDefEq t t') do return none
    return ← withLocalDecl n bi t fun x => do
      let some h ← bAny (b.instantiate1 x) (b'.instantiate1 x) | return none
      return some (← mkFunExt (← mkLambdaFVars #[x] h))
  if ← isProp e then bProp e r else bTerm e r
end

/-- A proof of `r` (the reading of a translated fact, `∀ xs, guards ∧ premises → body`) from
`pf : p` (the fact `∀ vs, premises → body`, with `Nat` binders): the binders instantiated by
`Int.toNat x`, the guards `x ≥ 0` used by the cast lemmas. -/
partial def bridgeFact (pf p r : Expr) (inlines : Array Name := #[]) : MetaM (Option Expr) := do
  forallTelescope p fun vs pbody => do
    let some (vals, props) ← splitTelescope vs pbody | return none
    unless props.size == vs.size - vals.size do return none
    -- (`bProp` covers a telescope with all value binders before the premises and no `Nat`
    -- binder; a premise before a value binder, `a → ∀ x, b x → c x`, is translated as
    -- `∀ x, a ∧ b x → c x` as well: a protocol's `¬b = true → ∀ e, h e = true → ∀ l, … → ∀ i, …`,
    -- `Tests/ProofReconBridge.lean`)
    let interleaved := Id.run do
      let mut seenProp := false
      for v in vs do
        if vals.contains v then
          if seenProp then return true
        else seenProp := true
      return false
    unless interleaved || (← vals.anyM (fun v => do return (← whnfR (← inferType v)).isConstOf ``Nat)) do
      return none
    -- `r`'s value binders
    let rec intros (r : Expr) (k : Nat) (xs : Array Expr) (kont : Array Expr → Expr → MetaM (Option Expr)) :
        MetaM (Option Expr) := do
      if k == 0 then return ← kont xs r
      let .forallE n t b bi := r | return none
      withLocalDecl n bi t fun x => do
        let some q ← intros (b.instantiate1 x) (k - 1) (xs.push x) kont | return none
        return some (← mkLambdaFVars #[x] q)
    intros r vals.size #[] fun xs rbody => do
      -- the Lean values of the binders
      let mut args : Array Expr := #[]
      let mut natIdx : Array Nat := #[]
      for h : i in [0:vals.size] do
        let ty ← whnfR (← inferType vals[i])
        if ty.isConstOf ``Nat then
          args := args.push (mkApp (mkConst ``Int.toNat) xs[i]!); natIdx := natIdx.push i
        else if ty.isConstOf ``Bool then args := args.push (mkDecideCls xs[i]!)
        else args := args.push xs[i]!
      let nGuards := natIdx.size
      let nPrem := props.size
      -- the conjunction `guards ∧ premises` (a single conjunct: no `∧`)
      let total := nGuards + nPrem
      if total == 0 then return none
      let .forallE _ conj body' _ := rbody | return none
      if body'.hasLooseBVars then return none
      withLocalDeclD `hc conj fun hc => do
        let comps ← (List.range total).toArray.mapM fun i => andProj hc conj total i
        let mut guards : Std.HashMap FVarId Expr := {}
        for j in [0:nGuards] do
          guards := guards.insert xs[natIdx[j]!]!.fvarId! comps[j]!
        -- (the premises too, by their proofs: a later premise or the body may mention one, as a
        -- proof argument: `List.getElem_cons`'s `(w : i < (a :: l).length) → (a :: l)[i]'w = …`)
        let mut repF := vals
        let mut repV := args
        -- the premises, from the conjuncts (backwards along their bridges), in the order of the
        -- telescope
        let mut pfApp := pf
        let mut vi := 0
        let mut j := 0
        for v in vs do
          if vals.contains v then
            pfApp := mkApp pfApp args[vi]!
            vi := vi + 1
          else
            let pj := (← inferType v).replaceFVars repF repV
            let cj ← inferType comps[nGuards + j]!
            let some h ← (bProp pj cj).run { guards, inlines } | return none
            let pv := mkApp4 (mkConst ``Eq.mpr [Level.zero]) pj cj h comps[nGuards + j]!
            pfApp := mkApp pfApp pv
            repF := repF.push v
            repV := repV.push pv
            j := j + 1
        let pb := pbody.replaceFVars repF repV
        let some h ← (bProp pb body').run { guards, inlines } | return none
        return some (← mkLambdaFVars #[hc] (mkApp4 (mkConst ``Eq.mp [Level.zero]) pb body' h pfApp))

/-- A proof of `r` from `pf : p`. -/
def bridge (pf p r : Expr) : PM (Option Expr) := do
  let inlines := (← read).st.usedInlines
  if let some h ← inCtx (try (bProp p r).run { inlines } catch _ => pure none) then
    return some (mkApp4 (mkConst ``Eq.mp [Level.zero]) p r h pf)
  if let some q ← inCtx (try bridgeFact pf p r inlines catch _ => pure none) then
    if ← inCtx (try isDefEq (← inferType q) r catch _ => pure false) then return some q
  trace[smgmt.proof] "bridge by tactic: {← ppE p} TO {← ppE r}"
  -- (`smt.proofFallback false`: no tactics at all, for tests)
  unless (← get).fallbackOn do return none
  -- (at most twice a step's tactic time: 1 s in `auto`, whose instance route follows a failure)
  if let some f ← tacProof (mkForall `h .default p r) bridgeTac (min 4000 (2 * (← get).stepMs)) (closed := true) then
    return some (mkApp f pf)
  return none

/-- A proof of an axiom of the encoding (unnamed: datatype axioms, `Nat` guards, β-axioms). -/
def proveAux (r : Expr) : PM (Option Expr) :=
  tacProof r "(intros; first | rfl | omega | (simp; done) | grind | decide)" 4000 (closed := true)

/-! ## Rules -/

def rd (i : Nat) : PM Expr := return (← readNode i).1

/-- `a = b` ↦ `(α, a, b)` -/
def eqParts? (e : Expr) : Option (Expr × Expr × Expr) := e.eq?

/-- The numeral of a node (an argument). -/
def natArg (i : Nat) : PM Nat := do
  match ← atomName? i with
  | some a => match a.toNat? with
    | some n => return n
    | none => throwError "smt proof: expected a numeral, got {a}"
  | none => throwError "smt proof: expected a numeral"

/-- `Φ x₁ … xₙ = Φ y₁ … yₙ` from proofs `hᵢ : xᵢ = yᵢ` (`congrArg` / `congr`). -/
def congrChain (phi : Expr) (hs : Array Expr) : MetaM Expr := do
  if hs.isEmpty then return ← mkEqRefl phi
  let mut acc ← mkCongrArg phi hs[0]!
  for h in hs[1:] do acc ← mkCongr acc h
  return acc

/-- `∀ xs, A = B` style congruence below binders: `(Q xs. A) = (Q xs. B)` from `h : A = B`
(with the `xs` free in `h`). -/
def binderCongr (q : String) (xs : Array Expr) (h : Expr) : MetaM Expr := do
  let mut h := h
  for x in xs.reverse do
    let lam ← mkLambdaFVars #[x] h
    h ← match q with
      | "forall" => mkAppM ``forall_congr_eq #[lam]
      | "exists" => mkAppM ``exists_congr_eq #[lam]
      | _ => mkFunExt lam
  return h

/-- Lemmas (equations) for cvc5's rewrite rules, by rule name. -/
def rewriteLemmas : Std.HashMap String (Array Name) := .ofList [
  ("bool-double-not-elim", #[``bool_double_not_elim]),
  ("bool-eq-true", #[``bool_eq_true]), ("bool-eq-false", #[``bool_eq_false]),
  ("bool-eq-nrefl", #[``bool_eq_nrefl]),
  ("bool-impl-false1", #[``bool_impl_false1]), ("bool-impl-false2", #[``bool_impl_false2]),
  ("bool-impl-true1", #[``bool_impl_true1]), ("bool-impl-true2", #[``bool_impl_true2]),
  ("bool-impl-elim", #[``bool_impl_elim]), ("bool-dual-impl-eq", #[``bool_dual_impl_eq]),
  ("bool-implies-de-morgan", #[``bool_implies_de_morgan]),
  ("bool-and-de-morgan", #[``bool_and_de_morgan]), ("bool-or-de-morgan", #[``bool_or_de_morgan]),
  ("bool-or-and-distrib", #[``bool_or_and_distrib]),
  ("bool-implies-or-distrib", #[``bool_implies_or_distrib]),
  ("bool-xor-refl", #[``bool_xor_refl]), ("bool-xor-nrefl", #[``bool_xor_nrefl]),
  ("bool-xor-false", #[``bool_xor_false]), ("bool-xor-true", #[``bool_xor_true]),
  ("bool-xor-comm", #[``bool_xor_comm]), ("bool-xor-elim", #[``bool_xor_elim]),
  ("bool-not-xor-elim", #[``bool_not_xor_elim]),
  ("bool-not-eq-elim1", #[``bool_not_eq_elim1]), ("bool-not-eq-elim2", #[``bool_not_eq_elim2]),
  ("ite-then-true", #[``ite_then_true]), ("ite-else-false", #[``ite_else_false]),
  ("ite-then-false", #[``ite_then_false]), ("ite-else-true", #[``ite_else_true]),
  ("ite-then-lookahead-self", #[``ite_then_lookahead_self]),
  ("ite-else-lookahead-self", #[``ite_else_lookahead_self]),
  ("ite-then-lookahead-not-self", #[``ite_then_lookahead_not_self]),
  ("ite-else-lookahead-not-self", #[``ite_else_lookahead_not_self]),
  ("ite-expand", #[``ite_expand]), ("bool-not-ite-elim", #[``bool_not_ite_elim]),
  ("ite-true-cond", #[``ite_true_cond]), ("ite-false-cond", #[``ite_false_cond]),
  ("ite-not-cond", #[``ite_not_cond]), ("ite-eq-branch", #[``ite_eq_branch]),
  ("ite-then-lookahead", #[``ite_then_lookahead]), ("ite-else-lookahead", #[``ite_else_lookahead]),
  ("ite-then-neg-lookahead", #[``ite_then_neg_lookahead]),
  ("ite-else-neg-lookahead", #[``ite_else_neg_lookahead]),
  ("eq-refl", #[``eq_refl_true]), ("eq-symm", #[``eq_symm_eq]), ("eq-ite-lift", #[``eq_ite_lift]),
  ("exists-elim", #[``exists_elim1]), ("quant-var-elim-eq", #[``forall_ne_or, ``forall_ne_false]),
  ("cnf_implies_pos", #[``cnf_implies_pos]), ("cnf_implies_neg1", #[``cnf_implies_neg1]), ("cnf_implies_neg2", #[``cnf_implies_neg2]), ("cnf_equiv_pos1", #[``cnf_equiv_pos1]), ("cnf_equiv_pos2", #[``cnf_equiv_pos2]), ("cnf_equiv_neg1", #[``cnf_equiv_neg1]), ("cnf_equiv_neg2", #[``cnf_equiv_neg2]), ("cnf_xor_pos1", #[``cnf_xor_pos1]), ("cnf_xor_pos2", #[``cnf_xor_pos2]), ("cnf_xor_neg1", #[``cnf_xor_neg1]), ("cnf_xor_neg2", #[``cnf_xor_neg2]), ("cnf_ite_pos1", #[``cnf_ite_pos1]), ("cnf_ite_pos2", #[``cnf_ite_pos2]), ("cnf_ite_pos3", #[``cnf_ite_pos3]), ("cnf_ite_neg1", #[``cnf_ite_neg1]), ("cnf_ite_neg2", #[``cnf_ite_neg2]), ("cnf_ite_neg3", #[``cnf_ite_neg3]), ("ite_eq", #[``ite_eq_rule]),
  ("arith-elim-gt", #[``Arith.elim_gt]), ("arith-elim-lt", #[``Arith.elim_lt]),
  ("arith-elim-int-gt", #[``Arith.int_elim_gt]), ("arith-elim-int-lt", #[``Arith.int_elim_lt]),
  ("arith-leq-norm", #[``Arith.int_leq_norm]), ("arith-geq-tighten", #[``Arith.int_geq_tighten]),
  ("arith-geq-norm1-int", #[``Arith.geq_norm1]), ("arith-geq-norm1-real", #[``Arith.geq_norm1]),
  ("arith-eq-elim-int", #[``Arith.eq_elim]), ("arith-eq-elim-real", #[``Arith.eq_elim])]

/-- `lem` (an equation, possibly universally quantified) instantiated to have type `cE`. -/
def applyEqLemma (lem : Name) (cE : Expr) : MetaM (Option Expr) := do
  let s ← saveState
  try
    let c ← mkConstWithFreshMVarLevels lem
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType c)
    if ← isDefEq ty cE then
      let pf ← instantiateMVars (mkAppN c ms)
      if !pf.hasMVar then return some pf
    s.restore
    return none
  catch _ => s.restore; return none

/-- The arithmetic type (`Int`/`Rat`) of a formula: of its first comparison, sum, product or
equation between numbers. -/
def arithTypeOf? (e : Expr) : Option Expr :=
  let isNum (t : Expr) := t.isConstOf ``Int || t.isConstOf ``Rat
  (e.find? fun x =>
    (x.isAppOfArity ``LE.le 4 || x.isAppOfArity ``LT.lt 4 || x.isAppOfArity ``GE.ge 4 ||
      x.isAppOfArity ``GT.gt 4 || x.isAppOfArity ``Eq 3 || x.isAppOfArity ``HAdd.hAdd 6 ||
      x.isAppOfArity ``HMul.hMul 6 || x.isAppOfArity ``HSub.hSub 6) && isNum (x.getArg! 0)).map
    (·.getArg! 0)

/-- The value of a closed rational constant: numerals, `-`, `/`, `*`, `+`, `-`, casts of
integer numerals. -/
partial def ratValue? (e : Expr) : Option Rat :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => (n.rawNatLit?).map fun k => (k : Rat)
  | (``Neg.neg, #[_, _, a]) => (ratValue? a).map (- ·)
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) => do
    let x ← ratValue? a; let y ← ratValue? b; if y == 0 then none else some (x / y)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => do return (← ratValue? a) * (← ratValue? b)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do return (← ratValue? a) + (← ratValue? b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => do return (← ratValue? a) - (← ratValue? b)
  -- (not through `Int`'s division, which rounds)
  | (``Int.cast, #[_, _, a]) => if (a.find? (·.isAppOf ``HDiv.hDiv)).isSome then none else ratValue? a
  | _ => none

/-- A proof of `goal` by `decide` (checked: the kernel would evaluate it to `true`). -/
def decideProof? (goal : Expr) : MetaM (Option Expr) := do
  if goal.hasMVar || goal.hasFVar then return none
  try
    let dec ← mkDecide goal
    unless ← withDefault (isDefEq (← whnfD dec) (mkConst ``true)) do
      -- (`Rat`'s order does not evaluate in `whnf` (well-founded `gcd`): a comparison of `Rat`
      -- constants is evaluated here, by their values, and its `decide` by the kernel)
      let cmp? : Option Bool := match goal.getAppFnArgs with
        | (``LT.lt, #[t, _, a, b]) | (``GT.gt, #[t, _, b, a]) =>
          if t.isConstOf ``Rat then do return decide ((← ratValue? a) < (← ratValue? b)) else none
        | (``LE.le, #[t, _, a, b]) | (``GE.ge, #[t, _, b, a]) =>
          if t.isConstOf ``Rat then do return decide ((← ratValue? a) ≤ (← ratValue? b)) else none
        | _ => none
      unless cmp? == some true do return none
      let inst ← synthInstance (mkApp (mkConst ``Decidable) goal)
      return some (mkApp3 (mkConst ``of_decide_eq_true) goal inst
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
    return some (← mkDecideProof goal)
  catch _ => return none

/-- The `Int` / `Rat` instance of an ordered-ring lemma of `Smgmt/Proof/Arith.lean` (stated with
the type's own instances), if there is one. -/
def specArith (env : Environment) (n : Name) (ty? : Option Expr) : Name :=
  match n, ty? with
  | .str p s, some ty =>
    let suf := if ty.isConstOf ``Int then "_int" else if ty.isConstOf ``Rat then "_rat" else ""
    let n' := Name.str p (s ++ suf)
    if suf != "" && env.contains n' then n' else n
  | _, _ => n

/-- `lem` instantiated so that its type is `cE`: a universally quantified type argument by the
arithmetic type of `cE` (`arithTy?`), instances by synthesis, the rest by unification with `cE`;
then its propositional hypotheses by the premises `prems` (by type), or by `decide`. -/
def applyLemma (lem : Name) (cE : Expr) (prems : Array Expr := #[]) (arithTy? : Option Expr := none) :
    MetaM (Option Expr) := do
  let s ← saveState
  try
    let lem' := specArith (← getEnv) lem arithTy?
    let arithTy? := if lem' == lem then arithTy? else none
    let lem := lem'
    let c ← mkConstWithFreshMVarLevels lem
    -- (as many binders as the lemma has more than `cE`: `cE` may be an implication itself)
    let arity (t : Expr) : Nat := Id.run do
      let mut t := t
      let mut n := 0
      while t.isForall do n := n + 1; t := t.bindingBody!
      return n
    let lty ← inferType c
    let (ms, bis, ty) ← forallMetaBoundedTelescope lty (arity lty - arity cE)
    -- (instances of the type argument's classes now: unification cannot find them through their
    -- projections; others, e.g. `Decidable c`, by unification)
    let mut tyArg? : Option MVarId := none
    for h : i in [0:ms.size] do
      let m := ms[i]
      let mty ← instantiateMVars (← inferType m)
      if mty.isSort && !mty.isProp then
        if let some t := arithTy? then
          unless ← isDefEq m t do s.restore; return none
          tyArg? := some m.mvarId!
      else if bis[i]!.isInstImplicit && (← inferType m).hasAnyMVar (some · == tyArg?) then
        let some inst ← synthInstance? mty | trace[smgmt.proof] "{lem}: no instance {mty}"; s.restore; return none
        unless ← isDefEq m inst do s.restore; return none
    unless ← isDefEq ty cE do trace[smgmt.proof] "{lem}: {ty} ≠ {cE}"; s.restore; return none
    let mut used : Array Bool := prems.map fun _ => false
    -- the premises first (they assign the remaining variables), then `decide`
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      unless ← isProp mty do continue
      for h : j in [0:prems.size] do
        if used[j]! then continue
        if ← isDefEq (← inferType prems[j]) mty then
          m.mvarId!.assign prems[j]
          used := used.set! j true
          break
    for m in ms do
      if ← m.mvarId!.isAssigned then continue
      let mty ← instantiateMVars (← inferType m)
      unless ← isProp mty do continue
      let some pf ← decideProof? mty | trace[smgmt.proof] "{lem}: cannot prove {mty}"; s.restore; return none
      m.mvarId!.assign pf
    for h : i in [0:ms.size] do
      let m := ms[i]
      if bis[i]!.isInstImplicit && !(← m.mvarId!.isAssigned) then
        let some inst ← synthInstance? (← instantiateMVars (← inferType m)) | s.restore; return none
        unless ← isDefEq m inst do s.restore; return none
    let pf ← instantiateMVars (mkAppN c ms)
    if pf.hasMVar then s.restore; return none
    -- (unified with `cE` already: the type hint saves the step's check from unfolding the
    -- instances again)
    return some (← mkExpectedTypeHint pf cE)
  catch _ => s.restore; return none

/-! ### Polynomial normalisation by reflection (`grind`'s `CommRing.Expr`) -/

/-- Quote a term of a commutative ring into `Lean.Grind.CommRing.Expr`, atoms numbered in `atoms`. -/
partial def quoteRing (e : Expr) (atoms : IO.Ref (Array Expr)) : MetaM Lean.Grind.CommRing.Expr := do
  let atom : MetaM Lean.Grind.CommRing.Expr := do
    let as ← atoms.get
    for h : i in [0:as.size] do
      if as[i] == e then return .var i
    atoms.set (as.push e)
    return .var as.size
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return .add (← quoteRing a atoms) (← quoteRing b atoms)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return .sub (← quoteRing a atoms) (← quoteRing b atoms)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return .mul (← quoteRing a atoms) (← quoteRing b atoms)
  | (``Neg.neg, #[_, _, a]) =>
    if let some n := a.nat? then return .num (-(n : Int))
    return .neg (← quoteRing a atoms)
  | (``OfNat.ofNat, #[_, n, _]) =>
    match n.rawNatLit? with
    | some k => return .num k
    | none => atom
  | _ => atom

def ringExprToExpr : Lean.Grind.CommRing.Expr → Expr
  | .num k => mkApp (mkConst ``Lean.Grind.CommRing.Expr.num) (toExpr k)
  | .natCast k => mkApp (mkConst ``Lean.Grind.CommRing.Expr.natCast) (toExpr k)
  | .intCast k => mkApp (mkConst ``Lean.Grind.CommRing.Expr.intCast) (toExpr k)
  | .var i => mkApp (mkConst ``Lean.Grind.CommRing.Expr.var) (toExpr i)
  | .neg a => mkApp (mkConst ``Lean.Grind.CommRing.Expr.neg) (ringExprToExpr a)
  | .add a b => mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.add) (ringExprToExpr a) (ringExprToExpr b)
  | .sub a b => mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.sub) (ringExprToExpr a) (ringExprToExpr b)
  | .mul a b => mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.mul) (ringExprToExpr a) (ringExprToExpr b)
  | .pow a k => mkApp2 (mkConst ``Lean.Grind.CommRing.Expr.pow) (ringExprToExpr a) (toExpr k)

/-- Quote a linear `Rat` term into `Lin.E` (as data, for the check, and as an `Expr`, whose
constants are the original subterms); non-linear subterms are atoms. -/
partial def quoteLin (e : Expr) (atoms : IO.Ref (Array Expr)) : MetaM (Lin.E × Expr) := do
  let atom : MetaM (Lin.E × Expr) := do
    let as ← atoms.get
    let i := (as.findIdx? (· == e)).getD as.size
    if i == as.size then atoms.set (as.push e)
    return (.var i, mkApp (mkConst ``Lin.E.var) (toExpr i))
  if let some q := ratValue? e then return (.num q, mkApp (mkConst ``Lin.E.num) e)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let (x, xe) ← quoteLin a atoms; let (y, ye) ← quoteLin b atoms
    return (.add x y, mkApp2 (mkConst ``Lin.E.add) xe ye)
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let (x, xe) ← quoteLin a atoms; let (y, ye) ← quoteLin b atoms
    return (.sub x y, mkApp2 (mkConst ``Lin.E.sub) xe ye)
  | (``Neg.neg, #[_, _, a]) =>
    let (x, xe) ← quoteLin a atoms
    return (.neg x, mkApp (mkConst ``Lin.E.neg) xe)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some q := ratValue? a then
      let (y, ye) ← quoteLin b atoms
      return (.smul q y, mkApp2 (mkConst ``Lin.E.smul) a ye)
    atom
  | _ => atom

/-- The casts `Int → Rat` pushed into sums, products, negations, numerals. -/
def ratCastLemmas : List Name :=
  [``Rat.intCast_add, ``Rat.intCast_sub, ``Rat.intCast_mul, ``Rat.intCast_neg, ``Rat.intCast_ofNat]

/-- `a = b` in `Rat`, linear with rational constants (`Lin.eq_of_toL`), checked here first. -/
def linEqProof? (a b : Expr) : MetaM (Option Expr) := do
  let atoms ← IO.mkRef #[]
  let (x, xe) ← quoteLin a atoms
  let (y, ye) ← quoteLin b atoms
  unless (Lin.E.sub x y).toL.isZero do
    trace[smgmt.proof] "lin: not zero: {a} = {b} (atoms {← atoms.get})"
    return none
  let ctx ← mkListLit ratE (← atoms.get).toList
  let pf := mkApp4 (mkConst ``Lin.eq_of_toL) ctx xe ye (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  return some (← mkExpectedTypeHint pf (← mkEq a b))

/-- `a = b` (in `Int` or `Rat`) by polynomial normalisation, if the two sides are equal as
polynomials over their atoms (checked here, by evaluating the normaliser). -/
def polyEqProof? (a b ty : Expr) : MetaM (Option Expr) := do
  let atoms ← IO.mkRef #[]
  let ea ← quoteRing a atoms
  let eb ← quoteRing b atoms
  unless (ea.sub eb).toPoly == .num 0 do return none
  let as ← atoms.get
  let u ← getLevel ty
  let some inst ← synthInstance? (mkApp (mkConst ``Lean.Grind.CommRing [u.dec.getD Level.zero]) ty) | return none
  let ctx ← if h : 0 < as.size then Lean.RArray.toExpr ty id (Lean.RArray.ofArray as h)
    -- (an unused context: one dummy atom)
    else Lean.RArray.toExpr ty id (Lean.RArray.leaf a)
  let pf := mkApp6 (mkConst ``Arith.poly_eq [u.dec.getD Level.zero]) ty inst ctx (ringExprToExpr ea)
    (ringExprToExpr eb) (← mkEqRefl (mkConst ``Lean.Grind.CommRing.Poly.num |>.app (toExpr (0 : Int))))
  -- (the kernel checks that the denotations are `a` and `b`, and evaluates the normaliser)
  return some (← mkExpectedTypeHint pf (← mkEq a b))

/-- `arith_poly_norm_rel` with `Rat` factors and a relation at `Int` on either side (`cE`:
`(x₁ ◇ x₂) = (y₁ ◇ y₂)`, the premise `h : cx * ↑(x₁ - x₂) = cy * (y₁ - y₂)`, CPC's `to_real`
around an `Int` difference): `(x₁ ◇ x₂) = (↑x₁ ◇ ↑x₂)` (`Arith.cast_rel_*`), the premise
rewritten into `cx * (↑x₁ - ↑x₂) = …` (`Arith.mul_cast_sub`), then the lemmas `cands` at `Rat`. -/
def polyNormRelCast? (cE prem h : Expr) (cands : Array Name) : MetaM (Option Expr) := do
  let some (_, l, r) := cE.eq? | return none
  let some (_, pa, pb) := prem.eq? | return none
  -- (relation, side of the premise) ↦ (relation at `Rat`, its proof, side, its proof)
  let side (rel s : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
    let (kind, a, b) ← match rel.getAppFnArgs with
      | (``LE.le, #[t, _, a, b]) => pure (if t == intE then some "le" else none, a, b)
      | (``LT.lt, #[t, _, a, b]) => pure (if t == intE then some "lt" else none, a, b)
      | (``GE.ge, #[t, _, a, b]) => pure (if t == intE then some "ge" else none, a, b)
      | (``GT.gt, #[t, _, a, b]) => pure (if t == intE then some "gt" else none, a, b)
      | (``Eq, #[t, a, b]) => pure (if t == intE then some "eq" else none, a, b)
      | _ => return none
    let some kind := kind | return some (rel, ← mkEqRefl rel, s, ← mkEqRefl s)
    unless s.isAppOfArity ``HMul.hMul 6 do return none
    let c := s.getArg! 4
    let eqS := mkApp3 (mkConst ``Arith.mul_cast_sub) a b c
    let .some (_, s₀, s') := (← inferType eqS).eq? | return none
    unless ← isDefEq s₀ s do return none
    let eqR := mkApp2 (mkConst (Name.str `Smgmt.Proof.Arith s!"cast_rel_{kind}")) a b
    let some (_, _, rel') := (← inferType eqR).eq? | return none
    return some (rel', eqR, s', eqS)
  let some (l', el, pa', ea) ← side l pa | return none
  let some (r', er, pb', eb) ← side r pb | return none
  if l' == l && r' == r then return none
  -- `cx * (↑x₁ - ↑x₂) = cy * (…)`
  let h' ← mkEqTrans (← mkEqTrans (← mkEqSymm ea) h) eb
  let h' ← mkExpectedTypeHint h' (← mkEq pa' pb')
  let cE' ← mkEq l' r'
  for lem in cands do
    if let some pf ← applyLemma lem cE' #[h'] (some ratE) then
      -- `(x₁ ◇ x₂) = (↑x₁ ◇ ↑x₂) = (↑y₁ ◇ ↑y₂) = (y₁ ◇ y₂)`
      return some (← mkExpectedTypeHint (← mkEqTrans (← mkEqTrans el pf) (← mkEqSymm er)) cE)
  trace[smgmt.proof] "poly_norm_rel (cast): no lemma for {cE'} from {← inferType h'}"
  return none

/-- `arith_mult_abs_comparison`: `F₁ … Fₙ ⊢ |t₁ ⋯ tₙ| ◇ |s₁ ⋯ sₙ|` (`|x|` read
`if x < 0 then -x else x`), each `Fᵢ` either `|tᵢ| > |sᵢ|`, `|tᵢ| = |sᵢ|` or
`|tᵢ| = |sᵢ| ∧ ¬tᵢ = 0`; the products left-nested, as the reading of `*`. One factor at a time
(`Arith.abs_cmp_*`): `|P| ◇ |Q|` and `Fᵢ` give `|P tᵢ| ◇' |Q sᵢ|`. `prems`: (reading, proof). -/
def absComparison? (cE ty : Expr) (prems : Array (Expr × Expr)) : MetaM (Option Expr) := do
  let suf := if ty == intE then "_int" else if ty == ratE then "_rat" else ""
  if suf.isEmpty || prems.isEmpty then return none
  let lem (n : String) : Name := Name.str `Smgmt.Proof.Arith s!"abs_cmp_{n}{suf}"
  -- `@ite ty (x < 0) i (-x) x` ↦ (x, i)
  let absOf? (e : Expr) : Option (Expr × Expr) := match e.getAppFnArgs with
    | (``ite, #[_, c, i, _, x]) => if c.isAppOfArity ``LT.lt 4 && c.getArg! 2 == x then some (x, i) else none
    | _ => none
  -- a premise ↦ (kind: 0 `>`, 1 `=`, 2 `= ∧ ¬t = 0`, 3 `= ∧ ¬s = 0`; t, it, s, is)
  let parse (e : Expr) : Option (Nat × Expr × Expr × Expr × Expr) := do
    let (k, a, b) ← match e.getAppFnArgs with
      | (``GT.gt, #[_, _, a, b]) => some (0, a, b)
      | (``Eq, #[_, a, b]) => some (1, a, b)
      | (``And, #[l, r]) => do
        let (_, a, b) ← l.eq?
        let (_, z, _) ← (← r.not?).eq?
        some (if z == (← absOf? a).1 then 2 else 3, a, b)
      | _ => none
    let (t, it) ← absOf? a
    let (s, is) ← absOf? b
    return (k, t, it, s, is)
  let some (_, l, r) := (if cE.isAppOfArity ``GT.gt 4 then some (cE.getArg! 0, cE.getArg! 2, cE.getArg! 3)
    else cE.eq?) | return none
  let some (_, iT) := absOf? l | return none
  let some (_, iS) := absOf? r | return none
  let some (k₀, P₀, iP₀, Q₀, iQ₀) := parse prems[0]!.1 | return none
  -- (the accumulated comparison: `>` or `=`)
  let gt := k₀ == 0
  let mut acc ← if k₀ ≥ 2 then mkAppM ``And.left #[prems[0]!.2] else pure prems[0]!.2
  let mut P := P₀; let mut iP := iP₀; let mut Q := Q₀; let mut iQ := iQ₀
  let zero ← mkNumeral ty 0
  for i in [1:prems.size] do
    let some (k, t, it, s, is) := parse prems[i]!.1 | return none
    let last := i + 1 == prems.size
    let Pt ← mkAppM ``HMul.hMul #[P, t]
    let Qs ← mkAppM ``HMul.hMul #[Q, s]
    let cls (x : Expr) : MetaM Expr := do
      return mkApp (mkConst ``Classical.propDecidable) (← mkAppM ``LT.lt #[x, zero])
    let iPt ← if last then pure iT else cls Pt
    let iQs ← if last then pure iS else cls Qs
    let (n, h₂) ← match gt, k with
      | true, 0 => pure ("gt_gt", prems[i]!.2)
      | true, 2 => pure ("gt_eq", prems[i]!.2)
      | true, 3 => pure ("gt_eq'", prems[i]!.2)
      | false, 1 => pure ("eq_eq", prems[i]!.2)
      | false, _ + 2 => pure ("eq_eq", ← mkAppM ``And.left #[prems[i]!.2])
      | _, _ => return none
    acc := mkAppN (mkConst (lem n)) #[P, Q, t, s, iP, iQ, it, is, iPt, iQs, acc, h₂]
    P := Pt; iP := iPt; Q := Qs; iQ := iQs
  -- (the lemmas' arguments are not checked by `mkAppN`: here, before the kernel)
  try check acc catch _ => trace[smgmt.proof] "abs comparison: ill-typed"; return none
  unless ← isDefEq (← inferType acc) cE do
    trace[smgmt.proof] "abs comparison: {← inferType acc} ≠ {cE}"
    return none
  return some (← mkExpectedTypeHint acc cE)

/-- `h : ¬(F₁ ∧ … ∧ Fₙ)` (`a` the conjunction, right-nested) ↦ `¬F₁ ∨ … ∨ ¬Fₙ` -/
partial def notAndOr (h a : Expr) (n : Nat) : MetaM Expr := do
  if n ≤ 1 then return h
  let some (x, y) := a.and? | throwError "smt proof: not_and"
  let h' := mkApp3 (mkConst ``not_and_or') x y h
  if n == 2 then return h'
  -- `¬x ∨ ¬y` ↦ `¬x ∨ (¬y₁ ∨ …)`
  let rest ← withLocalDeclD `h (mkNot y) fun z => do mkLambdaFVars #[z] (← notAndOr z y (n - 1))
  let .forallE _ _ restC _ ← inferType rest | throwError "smt proof: not_and"
  return mkApp5 (mkConst ``Or.imp_right) (mkNot y) restC (mkNot x) rest h'

/-! ### Theory steps (sets, arrays)

The readings of set and array operators are the user's Lean operations (`Read.lean`, "Theory
operators"), whose properties only the theory's own lemmas know: a theory step (a RARE rewrite
`sets-union-member`, `array-read-over-write`, …, or a theory lemma `arrays_read_over_write`) is
proved definitionally, or by `Meta.simp` with the default simp set, the theory's `replay` rules
and inline equations, its premises, AC of `∧`/`∨` and extensionality: an equation of sets / arrays
`A = B` becomes `∀ x, mem x A = mem x B` / `∀ i, A[i] = B[i]` when the type unfolds to a function
type and membership / read to application (`theoryExt?`, by `funext`, checked). A type without
extensionality (`Std.HashMap`) gets no such rewrite, and steps that need it fail (correctly: they
may be false for it). -/

/-- A rule of cvc5's theories of sets and arrays (rewrites and lemmas). -/
def theoryRule? (rule : String) : Bool :=
  rule.startsWith "sets-" || rule.startsWith "sets_" || rule.startsWith "array-" ||
    rule.startsWith "arrays_" || rule.startsWith "arrays-"

/-- For a set / array type `T`: its membership / read as `f : T → α → β` (`fun A x => mem x A`,
`fun A i => select A i`) and extensionality `∀ A B, (∀ x, f A x = f B x) → A = B`, by `funext`
when `T` unfolds to `α → β` and `f A x` to `A x` (type-checked). -/
def theoryExt? (T : Expr) : MetaM (Option (Expr × Expr)) := do
  let Tw ← whnfD T
  let .forallE _ α β _ := Tw | return none
  if β.hasLooseBVars then return none
  for (op, sets) in [("set.member", true), ("select", false)] do
    let r? ← withLocalDeclD `A T fun A => withLocalDeclD `x α fun x => do
      let some e ← directReading op (if sets then #[x, A] else #[A, x]) | return none
      return some (← mkLambdaFVars #[A, x] e)
    let some f := r? | continue
    let ext? ← withLocalDeclD `A T fun A => withLocalDeclD `B T fun B => do
      let hTy ← withLocalDeclD `x α fun x => do
        mkForallFVars #[x] (← mkEq (f.beta #[A, x]) (f.beta #[B, x]))
      withLocalDeclD `h hTy fun h => do
        let u ← getLevel α
        let v ← getLevel β
        let fe := mkAppN (mkConst ``funext [u, v]) #[α, .lam `x α β .default, A, B, h]
        try
          Meta.check fe
          unless ← isDefEq (← inferType fe) (← mkEq A B) do return none
          return some (← mkLambdaFVars #[A, B, h] fe)
        catch _ => return none
    if let some ext := ext? then return some (f, ext)
  return none

/-- `sets_ext` / `arrays_ext`: `¬A = B ⊢ ¬ mem k A = mem k B` (`select A k`), `k` the skolem
`ε x, ¬ mem x A = mem x B` (`deq_diff_ne`). -/
def extStep (cE : Expr) (prems : Array (Nat × Expr)) : PM (Option Expr) := do
  let #[(pN, h)] := prems | return none
  let some pe := (← rd pN).not? | return none
  let some (T, A, B) := pe.eq? | return none
  inCtx do
    let some (f, ext) ← theoryExt? T | return none
    let .forallE _ α _ _ ← whnfD T | return none
    let some el ← arbitraryTerm α | return none
    let u ← getLevel α
    let inst := mkApp2 (mkConst ``Nonempty.intro [u]) α el
    let fa ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (f.beta #[A, x])
    let fb ← withLocalDeclD `x α fun x => do mkLambdaFVars #[x] (f.beta #[B, x])
    let extAB := mkApp2 ext A B
    let pf ← mkAppOptM ``deq_diff_ne #[α, none, inst, pe, fa, fb, extAB, h]
    return some (← mkExpectedTypeHint pf cE)

/-- The types of the equations in `e` that are not propositions or numbers (candidates for
`theoryExt?`). -/
partial def collectEqTypes (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := match e.eq? with
    | some (T, _, _) =>
      if T.isProp || T.isConstOf ``Int || T.isConstOf ``Rat || T.isConstOf ``Bool ||
          T.isConstOf ``Nat || T.hasLooseBVars || acc.contains T then acc
      else acc.push T
    | none => acc
  match e with
  | .app f a => collectEqTypes a (collectEqTypes f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectEqTypes b (collectEqTypes t acc)
  | .letE _ t v b _ => collectEqTypes b (collectEqTypes v (collectEqTypes t acc))
  | .mdata _ b => collectEqTypes b acc
  | _ => acc

/-- Basic logic for the first `simp` of a theory step. -/
def theoryLogicLemmas : List Name :=
  [``eq_self, ``ite_true, ``ite_false, ``ite_self, ``or_false, ``false_or, ``or_true, ``true_or,
   ``and_true, ``true_and, ``and_false, ``false_and, ``not_true_eq_false, ``not_false_eq_true,
   ``eq_iff_iff, ``iff_self, ``or_iff_right_iff_imp, ``or_iff_left_iff_imp,
   ``and_iff_left_iff_imp, ``and_iff_right_iff_imp, ``beq_self_eq_true, ``beq_iff_eq,
   ``implies_true, ``forall_const, ``Option.some.injEq, ``ne_eq, ``and_self, ``or_self,
   ``true_implies, ``false_implies, ``imp_self, ``iff_true, ``true_iff]

/-- A theory step (`theoryRule?`): definitionally, or by `Meta.simp` (see above). -/
def theoryStep (cE : Expr) (prems : Array (Nat × Expr)) : PM (Option Expr) := do
  if let some (_, a, b) := cE.eq? then
    if ← inCtx (try withDefault (isDefEq a b) catch _ => pure false) then
      return some (← inCtx (do mkExpectedTypeHint (← mkEqRefl a) cE))
  let st := (← read).st
  let premEs ← prems.mapM fun (n, _) => rd n
  inCtx do
    try
      -- the theory's lemmas, the premises and extensionality (`extra`), first with basic logic
      -- only, then with the default simp set (whose own lemmas about the operations can get in
      -- the way: `Std.HashMap`'s `getElem?_insert_self` and `getElem?_eq_some_iff` before
      -- `getElem?_insert`)
      let mut extra : SimpTheorems := {}
      -- (the readings defined by the user unfold to the operations its lemmas are about)
      for (_, rs) in (← getTheoryState).readings.toList do
        for r in rs do
          if r.isDef then extra ← try extra.addDeclToUnfold r.const catch _ => pure extra
      for l in (st.replayRules ++ st.usedInlines).toList ++ (← getSmtReplayLemmas).toList ++
          [``or_comm, ``or_left_comm, ``and_comm, ``and_left_comm] do
        extra ← try extra.addConst l catch _ => pure extra
      -- the premises (`¬a = b` both ways)
      for (pE, (_, h)) in premEs.zip prems do
        extra ← extra.add (.other `smt_premise) #[] h
        if let some e := pE.not? then
          if let some (α, a, b) := e.eq? then
            let u ← getLevel α
            let hs := mkApp4 (mkConst ``ne_symm [u]) α a b h
            extra ← extra.add (.other `smt_premise_symm) #[] hs
      -- extensionality of the theory types of the equations
      for T in collectEqTypes cE do
        let some (f, ext) ← theoryExt? T | continue
        let .forallE _ α β _ ← whnfD T | continue
        let lem ← withLocalDeclD `A T fun A => withLocalDeclD `B T fun B => do
          let rhs ← withLocalDeclD `x α fun x => do
            mkForallFVars #[x] (← mkEq (f.beta #[A, x]) (f.beta #[B, x]))
          let ty ← mkForallFVars #[A, B] (← mkEq (← mkEq A B) rhs)
          let pf ← mkLambdaFVars #[A, B]
            (mkAppN (mkConst ``ext_eq_of [← getLevel T, ← getLevel α, ← getLevel β]) #[T, α, β, f, ext, A, B])
          mkExpectedTypeHint pf ty
        extra ← extra.add (.other `smt_ext) #[] lem
      let mut basic := extra
      for l in theoryLogicLemmas do basic ← try basic.addConst l catch _ => pure basic
      let simprocs ← Simp.getSimprocs
      for thms in [#[basic], #[← getSimpTheorems, extra]] do
        let ctx ← Simp.mkContext { contextual := true } (simpTheorems := thms)
          (congrTheorems := ← getSimpCongrTheorems)
        let (r, _) ← Lean.Meta.simp cE ctx (simprocs := #[simprocs])
        if !r.expr.isTrue then
          trace[smgmt.proof] "theory step: simp leaves {r.expr}"
          continue
        let pf := r.proof?.getD (mkApp2 (mkConst ``Eq.refl [1]) (mkSort 0) (mkConst ``True))
        return some (mkApp2 (mkConst ``of_eq_true) cE pf)
      return none
    catch ex =>
      trace[smgmt.proof] "theory step: {ex.toMessageData}"
      return none

/-- The reconstruction of a step by its rule (`none`: no reconstruction for this rule). `c`:
conclusion node, `cE` its reading; `prems`: premise conclusion nodes with their proofs. -/
partial def ruleProof (rule : String) (c : Nat) (cE : Expr) (prems : Array (Nat × Expr))
    (args : Array Nat) : PM (Option Expr) := do
  let p (i : Nat) : Expr := prems[i]!.2
  let pn (i : Nat) : Nat := prems[i]!.1
  let pe (i : Nat) : PM Expr := rd (pn i)
  match rule with
  | "refl" =>
    let some (_, a, _) := cE.eq? | return none
    return some (← inCtx (mkEqRefl a))
  | "symm" =>
    if prems.size != 1 then return none
    let e ← pe 0
    if e.isEq then return some (← inCtx (mkEqSymm (p 0)))
    if let some e' := e.not? then
      if let some (α, a, b) := e'.eq? then
        return some (mkApp4 (mkConst ``ne_symm [← inCtx (getLevel α)]) α a b (p 0))
    return none
  | "trans" =>
    if prems.isEmpty then return none
    inCtx do
      let mut acc := p 0
      for i in [1:prems.size] do acc ← Lean.Meta.mkEqTrans acc (p i)
      return some acc
  | "cong" | "nary_cong" =>
    let some (_, l, _) := cE.eq? | return none
    let some (_, lN, _) ← (do match ← node c with
        | .app "=" #[a, b] => return some ((), a, b)
        | _ => return none) | return none
    match ← node lN with
    | .bind q vs _ =>
      if prems.size != 1 then return none
      let xs ← vs.mapM rd
      return some (← inCtx (binderCongr q xs (p 0)))
    | _ =>
      let some (phi, as) ← phiOfApp? lN | return none
      if as.size != prems.size then return none
      let _ := l
      return some (← inCtx (congrChain phi (prems.map (·.2))))
  | "eq_resolve" =>
    if prems.size != 2 then return none
    return some (mkApp4 (mkConst ``eq_resolve) (← pe 0) cE (p 0) (p 1))
  | "modus_ponens" =>
    if prems.size != 2 then return none
    return some (mkApp (p 1) (p 0))
  | "true_intro" => return some (mkApp2 (mkConst ``eq_true_intro) (← pe 0) (p 0))
  | "true_elim" => return some (mkApp2 (mkConst ``eq_true_elim) cE (p 0))
  | "false_intro" =>
    let some a := (← pe 0).not? | return none
    return some (mkApp2 (mkConst ``eq_false_intro) a (p 0))
  | "false_elim" =>
    let some a := cE.not? | return none
    return some (mkApp2 (mkConst ``eq_false_elim) a (p 0))
  | "contra" =>
    if prems.size != 2 then return none
    return some (mkApp (p 1) (p 0))
  | "not_not_elim" => return some (mkApp2 (mkConst ``not_not_elim) cE (p 0))
  | "and_elim" =>
    let i ← natArg args[0]!
    let n := match ← node (pn 0) with | .app "and" as => as.size | _ => 1
    return some (← inCtx (andProj (p 0) (← pe 0) n i))
  | "and_intro" => return some (← inCtx (andIntro (prems.map (·.2)) cE))
  | "not_or_elim" =>
    -- `¬(F₁ ∨ … ∨ Fₙ) ⊢ ¬Fᵢ`
    let i ← natArg args[0]!
    let some orE := (← pe 0).not? | return none
    let some inner := cE.not? | return none
    let n := match ← node (← (do match ← node (pn 0) with | .app "not" #[o] => pure o | _ => pure 0)) with
      | .app "or" as => as.size | _ => 1
    let h0 := p 0
    return some (← withLocal `h inner fun x => do return mkApp h0 (← inCtx (orInj x orE n i)))
  | "implies_elim" | "not_implies_elim1" | "not_implies_elim2" | "equiv_elim1" | "equiv_elim2"
  | "not_equiv_elim1" | "not_equiv_elim2" | "xor_elim1" | "xor_elim2" | "not_xor_elim1"
  | "not_xor_elim2" | "not_not_elim'" =>
    let lem := match rule with
      | "implies_elim" => ``imp_elim | "not_implies_elim1" => ``not_imp_elim1
      | "not_implies_elim2" => ``not_imp_elim2 | "equiv_elim1" => ``equiv_elim1
      | "equiv_elim2" => ``equiv_elim2 | "not_equiv_elim1" | "xor_elim1" => ``not_equiv_elim1
      | "not_equiv_elim2" | "xor_elim2" => ``not_equiv_elim2 | "not_xor_elim1" => ``not_xor_elim1
      | _ => ``not_xor_elim2
    return some (← inCtx (mkAppM lem #[p 0]))
  | "ite_elim1" | "ite_elim2" | "not_ite_elim1" | "not_ite_elim2" =>
    let e ← pe 0
    let neg := rule.startsWith "not"
    let ite := if neg then (e.not?).getD e else e
    let #[_, c, inst, a, b] := ite.getAppArgs | return none
    let lem := match rule with
      | "ite_elim1" => ``ite_elim1 | "ite_elim2" => ``ite_elim2
      | "not_ite_elim1" => ``not_ite_elim1 | _ => ``not_ite_elim2
    return some (mkApp5 (mkConst lem) c a b inst (p 0))
  | "not_and" =>
    -- `¬(F₁ ∧ … ∧ Fₙ) ⊢ ¬F₁ ∨ … ∨ ¬Fₙ`
    let some andE := (← pe 0).not? | return none
    let n := match ← node (← (do match ← node (pn 0) with | .app "not" #[o] => pure o | _ => pure 0)) with
      | .app "and" as => as.size | _ => 1
    return some (← inCtx (notAndOr (p 0) andE n))
  | "split" =>
    let some (a, _) := cE.app2? ``Or | return none
    return some (mkApp (mkConst ``or_not_self) a)
  | "cnf_and_pos" =>
    -- `¬(F₁ ∧ … ∧ Fₙ) ∨ Fᵢ`
    let some (na, b) := cE.app2? ``Or | return none
    let some a := na.not? | return none
    let i ← natArg args[1]!
    let n := match ← node args[0]! with | .app "and" as => as.size | _ => 1
    let proj ← withLocal `h a fun x => inCtx (andProj x a n i)
    return some (mkApp3 (mkConst ``cnf_and_pos) a b proj)
  | "cnf_or_neg" =>
    -- `(F₁ ∨ … ∨ Fₙ) ∨ ¬Fᵢ`
    let some (a, nb) := cE.app2? ``Or | return none
    let some b := nb.not? | return none
    let i ← natArg args[1]!
    let n := match ← node args[0]! with | .app "or" as => as.size | _ => 1
    let inj ← withLocal `h b fun x => inCtx (orInj x a n i)
    return some (mkApp3 (mkConst ``cnf_or_neg) a b inj)
  | "cnf_or_pos" =>
    -- `¬(F₁ ∨ … ∨ Fₙ) ∨ F₁ ∨ … ∨ Fₙ`: `¬O ∨ O`
    let some (na, _) := cE.app2? ``Or | return none
    let some a := na.not? | return none
    let pf := mkApp (mkConst ``not_or_self) a
    if ← inCtx (withReducible (isDefEq (← inCtx (inferType pf)) cE)) then return some pf
    return none
  | "cnf_and_neg" =>
    -- `(F₁ ∧ … ∧ Fₙ) ∨ ¬F₁ ∨ … ∨ ¬Fₙ`
    let some (a, rest) := cE.app2? ``Or | return none
    let n := match ← node args[0]! with | .app "and" as => as.size | _ => 1
    -- `¬A → ¬F₁ ∨ …`: via `not_and`
    let sub ← withLocal `h (mkNot a) fun x => inCtx (notAndOr x a n)
    let _ := rest
    return some (mkApp3 (mkConst ``or_of_not_imp) a rest sub)
  | "resolution" =>
    if prems.size != 2 || args.size < 2 then return none
    let pol := (← atomName? args[0]!) == some "true"
    return some (← chainResolution c cE prems #[pol] #[args[1]!])
  | "chain_resolution" =>
    if args.size < 2 then return none
    let pols ← (← listArgs args[0]!).mapM fun i => do return (← atomName? i) == some "true"
    let pivs ← listArgs args[1]!
    return some (← chainResolution c cE prems pols pivs)
  | "chain_m_resolution" =>
    if args.size < 3 then return none
    let pols ← (← listArgs args[1]!).mapM fun i => do return (← atomName? i) == some "true"
    let pivs ← listArgs args[2]!
    return some (← chainResolution c cE prems pols pivs)
  | "factoring" | "reordering" =>
    if prems.size != 1 then return none
    return some (← chainResolution c cE prems #[] #[])
  | "instantiate" =>
    if prems.size != 1 || args.isEmpty then return none
    let ts ← (← listArgs args[0]!).mapM rd
    return some (mkAppN (p 0) ts)
  | _ =>
    if let some lems := rewriteLemmas[rule]? then
      for l in lems do
        -- (the type argument by the arithmetic type only for the ordered-ring lemmas)
        let ty? := if (`Smgmt.Proof.Arith).isPrefixOf l then arithTypeOf? cE else none
        if let some pf ← inCtx (applyLemma l cE #[] ty?) then return some pf
      return none
    match rule with
  | "evaluate" =>
    -- ground evaluation: by `decide` (the kernel evaluates)
    let some (_, a, b) := cE.eq? | return none
    let r ← inCtx do
      let goal := if b.isConstOf ``True then a else if b.isConstOf ``False then mkNot a else cE
      -- (numbers: by normalisation, `Rat`'s `decide` does not evaluate in `whnf`)
      if let some (ty, x, y) := cE.eq? then
        if ty.isConstOf ``Int || ty.isConstOf ``Rat then
          if let some pf ← polyEqProof? x y ty then return some pf
      if let some pf ← decideProof? goal then
        if b.isConstOf ``True then return some (mkApp2 (mkConst ``eq_true) a pf)
        if b.isConstOf ``False then return some (mkApp2 (mkConst ``eq_false) a pf)
        return some pf
      return none
    if r.isSome then return r
    -- (`if`s with `Classical` instances, `Rat` division: a small tactic)
    tacProof cE "first | rfl | decide | decide +kernel | (simp; done) | grind" 1000
  | "arith_reduction" =>
    -- (the lemma of `mod`, of `div` (its first conjunct `n / m = n / m`), with the sign guard
    -- evaluated for a numeral divisor, and the total versions' case split; lean-zip, where the
    -- `div` form fell back to tactics, which do not prove it for a variable divisor)
    for l in [``int_div_mod_red, ``int_div_red, ``int_mod_red_pos, ``int_div_red_pos,
        ``int_mod_red_neg, ``int_div_red_neg, ``int_mod_total_red, ``int_div_total_red] do
      if let some pf ← inCtx (applyLemma l cE) then return some pf
    let ps ← prems.mapM fun (n, _) => rd n
    let goal := ps.foldr (fun p acc => mkForall `h .default p acc) cE
    let some f ← tacProof goal "(intros; first | omega | grind | (simp_all; done))" 1000 | return none
    return some (mkAppN f (prems.map (·.2)))
  | "arith-int-geq-tighten" =>
    -- `(↑t ≥ c) = (t ≥ cc)`, `cc = ⌈c⌉`: the bounds `cc - 1 < c ≤ cc` evaluated by the kernel
    let some (_, l, r) := cE.eq? | return none
    unless l.isAppOfArity ``GE.ge 4 && r.isAppOfArity ``GE.ge 4 do return none
    let lt := l.getArg! 2
    unless lt.isAppOfArity ``Int.cast 3 do return none
    let t := lt.getArg! 2
    let c := l.getArg! 3
    let cc := r.getArg! 3
    inCtx do
      let kdec (p : Expr) : MetaM (Option Expr) := do
        let some inst ← synthInstance? (mkApp (mkConst ``Decidable) p) | return none
        return some (mkApp3 (mkConst ``of_decide_eq_true) p inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
      let cast (e : Expr) : MetaM Expr := mkAppOptM ``Int.cast #[ratE, none, e]
      let h1ty ← mkAppM ``LT.lt #[← cast (← mkAppM ``HSub.hSub #[cc, ← mkNumeral intE 1]), c]
      let h2ty ← mkAppM ``LE.le #[c, ← cast cc]
      let some h1 ← kdec h1ty | return none
      let some h2 ← kdec h2ty | return none
      return some (← mkExpectedTypeHint (mkApp5 (mkConst ``int_geq_tighten) t c cc h1 h2) cE)
  | "arith_trichotomy" | "arith-int-eq-conflict" | "arith-abs-eq"
  | "arith-abs-int-gt" | "arith-abs-real-gt" | "arith-mod-over-mod" | "arith-divisible-elim"
  | "arith-int-div-total-neg" | "arith-int-mod-total-neg" | "arith-geq-ite-lift"
  | "arith-leq-ite-lift" | "arith-min-lt1" | "arith-min-lt2" | "arith-max-geq1" | "arith-max-geq2" =>
    -- (small arithmetic facts: `omega` / `grind`, part of the rule)
    let ps ← prems.mapM fun (n, _) => rd n
    let goal := ps.foldr (fun p acc => mkForall `h .default p acc) cE
    let some f ← tacProof goal "(intros; first | omega | grind | (simp_all; done))" 1000 | return none
    return some (mkAppN f (prems.map (·.2)))
  | "arith_poly_norm" =>
    let some (ty, a, b) := cE.eq? | return none
    unless ty.isConstOf ``Int || ty.isConstOf ``Rat do return none
    if let some pf ← timed "poly-refl" (inCtx (polyEqProof? a b ty)) then return some pf
    if ty.isConstOf ``Rat then
      if let some pf ← timed "poly-lin" (inCtx (linEqProof? a b)) then return some pf
      -- (casts of `Int` sums: pushed in first)
      if let some pf ← timed "poly-lin-cast" (inCtx do
          let some (cE', h) ← simpOnly ratCastLemmas cE | trace[smgmt.proof] "cast push: no change"; return none
          trace[smgmt.proof] "cast push: {cE'}"
          let some (_, a', b') := cE'.eq? | return none
          let some pf ← linEqProof? a' b' | return none
          return some (mkApp4 (mkConst ``Eq.mpr [Level.zero]) cE cE' h pf)) then return some pf
    -- (`Rat` with fractions: `grind`'s field normalisation)
    if ty.isConstOf ``Rat then return ← timed "poly-grind" (tacProof cE "grind" 1000)
    return none
  | "arith_poly_norm_rel" =>
    if prems.size != 1 then return none
    let ty? := arithTypeOf? (← pe 0)
    -- the lemma by the relation and the signs of the factors
    let rel? : Option String := (cE.eq?).bind fun (_, l, _) =>
      if l.isAppOfArity ``LE.le 4 then some "le" else if l.isAppOfArity ``LT.lt 4 then some "lt"
      else if l.isAppOfArity ``GE.ge 4 then some "ge" else if l.isAppOfArity ``GT.gt 4 then some "gt"
      else if l.isAppOfArity ``Eq 3 then some "eq" else none
    let sign (c : Expr) : PM (Option Bool) := inCtx do
      let some ty := ty? | return none
      let zero ← mkNumeral ty 0
      if (← decideProof? (← mkAppM ``LT.lt #[zero, c])).isSome then return some true
      if (← decideProof? (← mkAppM ``LT.lt #[c, zero])).isSome then return some false
      return none
    let cands : Array Name ← (do
      let some (_, lhs, rhs) := (← pe 0).eq? | pure #[]
      if !(lhs.isAppOfArity ``HMul.hMul 6 && rhs.isAppOfArity ``HMul.hMul 6) then return #[]
      let some rel := rel? | pure #[]
      let sx ← sign (lhs.getArg! 4)
      let sy ← sign (rhs.getArg! 4)
      match sx, sy with
      | some true, some true => pure #[Name.str `Smgmt.Proof.Arith s!"rel_{rel}_pos"]
      | some false, some false => pure #[Name.str `Smgmt.Proof.Arith s!"rel_{rel}_neg"]
      | some true, some false => pure #[``Arith.rel_eq_mixed]
      | some false, some true => pure #[``Arith.rel_eq_mixed']
      | _, _ => pure #[])
    let cands := if cands.isEmpty then #[``Arith.rel_le_pos, ``Arith.rel_lt_pos, ``Arith.rel_ge_pos,
        ``Arith.rel_gt_pos, ``Arith.rel_eq_pos, ``Arith.rel_le_neg, ``Arith.rel_lt_neg, ``Arith.rel_ge_neg,
        ``Arith.rel_gt_neg, ``Arith.rel_eq_neg, ``Arith.rel_eq_mixed, ``Arith.rel_eq_mixed'] else cands
    for l in cands do
      if let some pf ← inCtx (applyLemma l cE #[p 0] ty?) then return some pf
    -- (an `Int` relation with `Rat` factors: cvc5 wraps its `x₁ - x₂` in `to_real`; the relation
    -- is moved to `Rat` by the cast, `cx * ↑(x₁ - x₂)` becomes `cx * (↑x₁ - ↑x₂)`)
    if ty? == some ratE then
      if let some pf ← inCtx (polyNormRelCast? cE (← pe 0) (p 0) cands) then return some pf
    -- (casts `Int → Rat`: pushed in, in the premise and the conclusion, then the lemmas again)
    if let some pf ← (do
        let p0 ← pe 0
        let (p0', hp) ← match ← inCtx (simpOnly ratCastLemmas p0) with
          | some r => pure r | none => pure (p0, ← inCtx (mkEqRefl p0))
        let (cE', hc) ← match ← inCtx (simpOnly ratCastLemmas cE) with
          | some r => pure r | none => pure (cE, ← inCtx (mkEqRefl cE))
        if p0' == p0 && cE' == cE then return none
        let h0 := mkApp4 (mkConst ``Eq.mp [Level.zero]) p0 p0' hp (p 0)
        let ty? := arithTypeOf? p0'
        for l in cands do
          if let some pf ← inCtx (applyLemma l cE' #[h0] ty?) then
            return some (mkApp4 (mkConst ``Eq.mpr [Level.zero]) cE cE' hc pf)
        return none : PM (Option Expr)) then return some pf
    let some f ← tacProof (mkForall `h .default (← pe 0) cE)
      "(intro h; first | (simp only [ge_iff_le, gt_iff_lt, Rat.intCast_le_intCast, Rat.intCast_lt_intCast, Rat.intCast_inj]; done) | (simp only [ge_iff_le, gt_iff_lt, Rat.intCast_le_intCast, Rat.intCast_lt_intCast, Rat.intCast_inj, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_ofNat]; done) | (apply propext; constructor <;> intro <;> grind) | grind)" 1000 | return none
    return some (mkApp f (p 0))
  | "arith_sum_ub" =>
    if prems.isEmpty then return none
    let ty? := arithTypeOf? cE
    let kind (e : Expr) : Option Nat :=
      if e.isAppOfArity ``LT.lt 4 then some 0 else if e.isAppOfArity ``LE.le 4 then some 1
      else if e.isAppOfArity ``Eq 3 then some 2 else none
    let tbl : Array (Array Name) := #[#[``Arith.add_lt_lt, ``Arith.add_lt_le, ``Arith.add_lt_eq],
      #[``Arith.add_le_lt, ``Arith.add_le_le, ``Arith.add_le_eq], #[``Arith.add_eq_lt, ``Arith.add_eq_le, ``Arith.add_eq_eq]]
    let e0 ← pe 0
    inCtx do
      let mut acc := p 0
      let mut accTy := e0
      for i in [1:prems.size] do
        let nTy ← inferType (p i)
        let some k₁ := kind accTy | return none
        let some k₂ := kind (← whnfR nTy) | return none
        let lem := specArith (← getEnv) tbl[k₁]![k₂]! ty?
        acc ← mkAppM lem #[acc, p i]
        accTy ← inferType acc
      if kind accTy == some 2 && cE.isAppOfArity ``LE.le 4 then
        acc ← mkAppM (specArith (← getEnv) ``Arith.le_of_eq' ty?) #[acc]
      return some acc
  | "arith_mult_pos" | "arith_mult_neg" =>
    let ty? := arithTypeOf? cE
    let pfx := if rule == "arith_mult_pos" then "mult_pos_" else "mult_neg_"
    -- (by the relation of the premise `m ◇ 0 ∧ l ◇ r → …`)
    let rel? : Option String := match cE with
      | .forallE _ (.app (.app (.const ``And _) _) l) _ _ =>
        if l.isAppOfArity ``LE.le 4 then some "le" else if l.isAppOfArity ``LT.lt 4 then some "lt"
        else if l.isAppOfArity ``GE.ge 4 then some "ge" else if l.isAppOfArity ``GT.gt 4 then some "gt"
        else if l.isAppOfArity ``Eq 3 then some "eq" else none
      | _ => none
    let lems := match rel? with
      | some r => [Name.str `Smgmt.Proof.Arith (pfx ++ r)]
      | none => ["lt", "le", "eq", "ge", "gt"].map fun r => Name.str `Smgmt.Proof.Arith (pfx ++ r)
    for l in lems do
      if let some pf ← inCtx (applyLemma l cE #[] ty?) then return some pf
    return none
  | "arith_mult_abs_comparison" =>
    let some ty := arithTypeOf? cE | return none
    let ps ← prems.mapM fun (n, h) => do return (← rd n, h)
    inCtx (absComparison? cE ty ps)
  | "int_tight_ub" | "int_tight_lb" =>
    let l := if rule == "int_tight_ub" then ``Arith.int_tight_ub else ``Arith.int_tight_lb
    inCtx (applyLemma l cE (prems.map (·.2)))
  | "aci_norm" => aciNorm cE c
  | "quant-unused-vars" | "quant_var_reordering" =>
    -- `(∀ xs, F) = (∀ ys, F)` for the variables `ys` of `xs` that `F` uses: the others are
    -- instantiated by an element of their type (cvc5 assumes nonempty sorts)
    let some (_, l, r) := cE.eq? | return none
    let .app "=" #[ln, rn] ← node c | return none
    let .bind "forall" xsN _ ← node ln | return none
    let ysN ← match ← node rn with
      | .bind "forall" vs _ => pure vs
      | _ => pure #[]
    let xs ← xsN.mapM rd
    let ys ← ysN.mapM rd
    let lctx0 := (← read).lctx0
    let insts := (← read).localInsts
    let target := (← read).target
    inCtx do
      let mut args := #[]
      for x in xs do
        if ys.contains x then args := args.push x
        else
          let some w ← withLCtx lctx0 insts (elementOf target (← inferType x)) | return none
          args := args.push w
      let mp ← withLocalDeclD `hL l fun hL => do
        mkLambdaFVars #[hL] (← mkLambdaFVars ys (mkAppN hL args))
      let mpr ← withLocalDeclD `hR r fun hR => do
        mkLambdaFVars #[hR] (← mkLambdaFVars xs (mkAppN hR ys))
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
  | "quant-miniscope-or" | "quant-miniscope-and" =>
    -- `(∀ X, F₁ ∨ … ∨ Fₙ) = (G₁ ∨ … ∨ Gₙ)` with `Gᵢ = ∀ Xᵢ, Fᵢ` (`Fᵢ` if `Xᵢ` is empty), the
    -- `Xᵢ` a partition of `X`; `(∀ X, F₁ ∧ … ∧ Fₙ) = ((∀ X, F₁) ∧ … ∧ (∀ X, Fₙ))`. (Formerly by
    -- the fallback `simp`, 4–60 ms a step; a protocol's VCs, `Tests/ProofReconBridge.lean`.)
    let isOr := rule == "quant-miniscope-or"
    let op := if isOr then "or" else "and"
    let some (_, l, r) := cE.eq? | return none
    let .app "=" #[ln, rn] ← node c | return none
    let .bind "forall" xsN bN ← node ln | return none
    let .app o₁ fsN ← node bN | return none
    let .app o₂ gsN ← node rn | return none
    unless o₁ == op && o₂ == op && fsN.size == gsN.size && fsN.size ≥ 2 do return none
    let mut ysN : Array (Array Nat) := #[]
    for i in [0:fsN.size] do
      if gsN[i]! == fsN[i]! then ysN := ysN.push #[]
      else
        let .bind "forall" vs b ← node gsN[i]! | return none
        unless b == fsN[i]! do return none
        ysN := ysN.push vs
    let all := ysN.foldl (· ++ ·) #[]
    if isOr then
      -- (a partition of `X`)
      unless all.size == xsN.size && xsN.all all.contains && all.all xsN.contains do return none
    else
      unless ysN.all fun ys => ys.size == xsN.size && xsN.all ys.contains do return none
    let n := fsN.size
    let xs ← xsN.mapM rd
    let bE ← rd bN
    let fs ← fsN.mapM rd
    let gs ← gsN.mapM rd
    let ys ← ysN.mapM (·.mapM rd)
    inCtx do
      if isOr then
        -- `G → ∀ X, F`: by cases on `G`
        let mpr ← withLocalDeclD `hR r fun hR => do
          let body ← orCases hR r bE n fun i hG =>
            orInj (if ys[i]!.isEmpty then hG else mkAppN hG ys[i]!) bE n i
          mkLambdaFVars #[hR] (← mkLambdaFVars xs body)
        let mp ← miniscopeOrMp l r bE xs fs gs ys
        return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
      else
        let mp ← withLocalDeclD `hL l fun hL => do
          let hb := mkAppN hL xs
          let parts ← (List.range n).toArray.mapM fun i => do
            mkLambdaFVars ys[i]! (← andProj hb bE n i)
          mkLambdaFVars #[hL] (← andIntro parts r)
        let mpr ← withLocalDeclD `hR r fun hR => do
          let parts ← (List.range n).toArray.mapM fun i => do
            return mkAppN (← andProj hR r n i) ys[i]!
          mkLambdaFVars #[hR] (← mkLambdaFVars xs (← andIntro parts bE))
        return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
  | "quant-miniscope-ite" =>
    -- `(∀ X, if C then F₁ else F₂) = (if C then ∀ X, F₁ else ∀ X, F₂)` (`C` without `X`), by cases
    -- on `C` (formerly the fallback `simp`, ~80 ms a step: Veil's NOPaxos `handle_slot_lookup_*`)
    let some (_, l, r) := cE.eq? | return none
    let .app "=" #[ln, rn] ← node c | return none
    let .bind "forall" xsN bN ← node ln | return none
    let .app "ite" #[cN, f1N, f2N] ← node bN | return none
    let .app "ite" #[cN', g1N, g2N] ← node rn | return none
    unless cN == cN' do return none
    let .bind "forall" ys1 b1 ← node g1N | return none
    let .bind "forall" ys2 b2 ← node g2N | return none
    unless ys1 == xsN && ys2 == xsN && b1 == f1N && b2 == f2N do return none
    let xs ← xsN.mapM rd
    let cR ← rd cN
    let f1 ← rd f1N
    let f2 ← rd f2N
    let g1 ← rd g1N
    let g2 ← rd g2N
    let bE ← rd bN
    unless bE.isAppOfArity ``ite 5 && r.isAppOfArity ``ite 5 do return none
    let instL := bE.getArg! 2
    let instR := r.getArg! 2
    inCtx do
      -- `if_pos hc : (if C then t else e) = t` at `Prop`
      let ifE (pos : Bool) (inst t e hc : Expr) : Expr :=
        mkAppN (mkConst (if pos then ``ite_eq_left else ``ite_eq_right) [1]) #[cR, inst, hc, propE, t, e]
      let cases (motive : Expr) (k : Bool → Expr → MetaM Expr) : MetaM Expr := do
        let pos ← withLocalDeclD `hc cR fun hc => do mkLambdaFVars #[hc] (← k true hc)
        let neg ← withLocalDeclD `hc (mkNot cR) fun hc => do mkLambdaFVars #[hc] (← k false hc)
        return mkApp6 (mkConst ``Or.elim) cR (mkNot cR) motive (mkApp (mkConst ``Classical.em) cR) pos neg
      let mp ← withLocalDeclD `hL l fun hL => do
        let pf ← cases r fun pos hc => do
          let (f, g) := if pos then (f1, g1) else (f2, g2)
          let inner := mkApp4 (mkConst ``Eq.mp [0]) bE f (ifE pos instL f1 f2 hc) (mkAppN hL xs)
          let hg ← mkLambdaFVars xs inner
          return mkApp4 (mkConst ``Eq.mpr [0]) r g (ifE pos instR g1 g2 hc) hg
        mkLambdaFVars #[hL] pf
      let mpr ← withLocalDeclD `hR r fun hR => do
        let pf ← cases bE fun pos hc => do
          let (f, g) := if pos then (f1, g1) else (f2, g2)
          let hg := mkApp4 (mkConst ``Eq.mp [0]) r g (ifE pos instR g1 g2 hc) hR
          return mkApp4 (mkConst ``Eq.mpr [0]) bE f (ifE pos instL f1 f2 hc) (mkAppN hg xs)
        mkLambdaFVars #[hR] (← mkLambdaFVars xs pf)
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
  | "absorb" =>
    -- `t = z` with the zero `z` (`false` for `∧`, `true` for `∨`) among `t`'s flattened arguments
    let some (_, l, r) := cE.eq? | return none
    let .app "=" #[ln, zn] ← node c | return none
    match ← node ln, ← node zn with
    | .app "and" _, .atom "false" =>
      let some mp ← withLocal' `h l fun x => andFind x ln l zn | return none
      let mpr := mkApp (mkConst ``False.elim [Level.zero]) l
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp
        (Expr.lam `h r (mkApp (mkApp (mkConst ``False.elim [Level.zero]) l) (.bvar 0)) .default)))
        |>.map fun pf => let _ := mpr; pf
    | .app "or" _, .atom "true" =>
      let some mpr ← withLocal' `h r fun x => injectInto x zn ln l | return none
      let mp := Expr.lam `h l (mkConst ``True.intro) .default
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
    | _, _ => return none
  | "arith_mult_sign" =>
    -- `f₁ ∧ … ∧ fₖ → m ◇ 0`: the sign of the monomial `m` factor by factor (pairs `x * x` of
    -- the variables known `≠ 0`)
    let .forallE _ hyp concl _ := cE | return none
    let ty? := arithTypeOf? concl
    let some ty := ty? | return none
    let rec conjs (e : Expr) (acc : Array Expr) : Array Expr := match e.and? with
      | some (a, b) => conjs b (acc.push a)
      | none => acc.push e
    let fs := conjs hyp #[]
    let mE := concl.getArg! 2
    let rec factors (e : Expr) (acc : Array Expr) : Array Expr :=
      if e.isAppOfArity ``HMul.hMul 6 then factors (e.getArg! 4) (acc.push (e.getArg! 5)) else acc.push e
    let ms := (factors mE #[]).reverse
    let r ← withLocal' `hc hyp fun hc => inCtx do
      -- the hypothesis about factor `x`: (kind, proof) with kind 0: `0 < x`, 1: `x < 0`, 2: `x ≠ 0`
      let hypOf (x : Expr) : MetaM (Option (Nat × Expr)) := do
        for h : i in [0:fs.size] do
          let f := fs[i]
          let pf ← andProj hc hyp fs.size i
          if f.isAppOfArity ``GT.gt 4 && f.getArg! 2 == x then return some (0, pf)
          if f.isAppOfArity ``LT.lt 4 && f.getArg! 2 == x then return some (1, pf)
          if let some f' := f.not? then
            if let some (_, a, _) := f'.eq? then if a == x then return some (2, pf)
        return none
      let env ← getEnv
      let lem (n : Name) (args : Array Expr) : MetaM Expr := mkAppM (specArith env n ty) args
      let mut st : Option (Bool × Expr) := none   -- (positive?, proof)
      let mut i := 0
      while i < ms.size do
        let x := ms[i]!
        let some (k, hx) ← hypOf x | return none
        if k == 2 then
          unless i + 1 < ms.size && ms[i+1]! == x do return none
          st ← match st with
            | none => pure (some (true, ← lem ``Arith.sq_pos' #[hx]))
            | some (true, hP) => pure (some (true, ← lem ``Arith.sgn_pair_p #[hP, hx]))
            | some (false, hP) => pure (some (false, ← lem ``Arith.sgn_pair_n #[hP, hx]))
          i := i + 2
        else
          st ← match st, k with
            | none, 0 => pure (some (true, hx))
            | none, _ => pure (some (false, hx))
            | some (true, hP), 0 => pure (some (true, ← lem ``Arith.sgn_pp #[hP, hx]))
            | some (true, hP), _ => pure (some (false, ← lem ``Arith.sgn_pn #[hP, hx]))
            | some (false, hP), 0 => pure (some (false, ← lem ``Arith.sgn_np #[hP, hx]))
            | some (false, hP), _ => pure (some (true, ← lem ``Arith.sgn_nn #[hP, hx]))
          i := i + 1
      let some (_, pf) := st | return none
      let _ := ty
      return some (← mkExpectedTypeHint pf concl)
    return r
  | "bool-or-taut" | "bool-or-taut2" | "bool-and-conf" | "bool-and-conf2" =>
    -- `(… ∨ w ∨ … ∨ ¬w ∨ …) = True`, `(… ∧ w ∧ … ∧ ¬w ∧ …) = False`
    let some (_, l, r) := cE.eq? | return none
    let .app "=" #[ln, _] ← node c | return none
    let isOr := rule.startsWith "bool-or"
    let lits ← flatLits (if isOr then "or" else "and") ln
    let mut pair : Option (Nat × Nat) := none
    for a in lits do
      if let .app "not" #[w] ← node a then
        if lits.contains w then pair := some (w, a); break
    let some (w, nw) := pair | return none
    let wE ← rd w
    if isOr then
      -- `fun _ => Or.elim (em w) (inject w) (inject ¬w)`
      let some iw ← withLocal' `h wE fun x => injectInto x w ln l | return none
      let some inw ← withLocal' `h (mkNot wE) fun x => injectInto x nw ln l | return none
      let em := mkApp (mkConst ``Classical.em) wE
      let pl := mkApp6 (mkConst ``Or.elim) wE (mkNot wE) l em iw inw
      let mp := Expr.lam `h l (mkConst ``True.intro) .default
      let mpr := Expr.lam `h r pl .default
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
    else
      let some mp ← withLocal' `h l fun x => do
          let some hw ← andFind x ln l w | return none
          let some hnw ← andFind x ln l nw | return none
          return some (mkApp hnw hw) | return none
      let mpr := Expr.lam `h r (mkApp (mkApp (mkConst ``False.elim [Level.zero]) l) (.bvar 0)) .default
      return some (mkApp3 (mkConst ``propext) l r (mkApp4 (mkConst ``Iff.intro) l r mp mpr))
  | "process_scope" =>
    -- `F₁ → … → Fₙ → C` ⊢ `F₁ ∧ … ∧ Fₙ → C` (`¬(F₁ ∧ … ∧ Fₙ)` if `C` is `false`)
    if prems.size != 1 || args.isEmpty then return none
    let cN := args[0]!
    let mut ants := #[]
    let mut cur := pn 0
    while cur != cN do
      let .app "=>" #[a, b] ← node cur | return none
      ants := ants.push a
      cur := b
    if ants.size ≤ 1 then return some (p 0)
    let antsE ← ants.mapM rd
    let conj := foldRight Lean.mkAnd (mkConst ``True) antsE
    let h0 := p 0
    return some (← withLocal `ha conj fun x => inCtx do
      let mut args := #[]
      for i in [0:ants.size] do args := args.push (← andProj x conj ants.size i)
      return mkAppN h0 args)
  | "alpha_equiv" | "quant-merge-prenex" =>
    let some (_, a, _) := cE.eq? | return none
    return some (← inCtx (mkEqRefl a))
  | "sets_ext" | "arrays_ext" => extStep cE prems
  | _ => if theoryRule? rule then theoryStep cE prems else return none

/-! ## The replay -/

/-- The command index of step `id`. -/
def cmdIdx (pf : CpcProof) (id : String) : PM Nat := do
  let some i := pf.byId[id]? | throwError "smt proof: unknown step {id}"
  return i

def cmdConcl (pf : CpcProof) (id : String) : PM (Option Nat) := do
  match pf.cmds[← cmdIdx pf id]! with
  | .assume _ f | .assumePush _ f => return some f
  | .step _ c .. | .stepPop _ c .. => return c

/-- The skolem formulas `Q` (of `@quantifiers_skolemize Q i`) in node `i` without a local yet. -/
partial def missingSkolems (i : Nat) (seen : Std.HashSet Nat := {}) : PM (Array Nat × Std.HashSet Nat) := do
  if seen.contains i then return (#[], seen)
  let seen := seen.insert i
  match ← node i with
  | .app "@quantifiers_skolemize" as =>
    if (← getThe ReadState).skolems.contains i then return (#[], seen)
    return (#[as[0]!], seen)
  | .app _ as => go as seen
  | .bind _ vs b => go (vs.push b) seen
  | _ => return (#[], seen)
where
  go (kids : Array Nat) (seen : Std.HashSet Nat) : PM (Array Nat × Std.HashSet Nat) := do
    let mut out := #[]
    let mut seen := seen
    for a in kids do
      let (o, s') ← missingSkolems a seen
      out := out ++ o
      seen := s'
    return (out, seen)

/-- `e` (under `depth` of the lets numbered by `pos`, outermost `0`) with the lets' locals
replaced by de Bruijn indices: one pass over the DAG (cached by pointer and binder offset), a
hash map lookup per local (`Expr.abstract` searches its array for every occurrence: quadratic on
proofs of thousands of steps). -/
unsafe def abstractLetsImpl (skip : Std.HashSet USize) (pos : Std.HashMap FVarId Nat) (depth : Nat)
    (e : Expr) : StateM (Std.HashSet USize) Expr := do
  let (r, (_, noLets)) ← (go e 0).run ({}, ← get)
  set noLets
  return r
where
  /-- state: the cache of this call, and the subterms without a local of `pos` (shared by all
  calls: they are unchanged whatever the depth) -/
  go (e : Expr) (off : Nat) : StateM (Std.HashMap (USize × Nat) Expr × Std.HashSet USize) Expr := do
    if !e.hasFVar then return e
    let a := ptrAddrUnsafe e
    if skip.contains a || (← get).2.contains a then return e
    let key := (a, off)
    if let some r := (← get).1[key]? then return r
    let r ← match e with
      | .fvar id =>
        match pos[id]? with
        | some k => pure (if k < depth then .bvar (off + depth - 1 - k) else e)
        | none => pure e
      | .app f x => pure (e.updateApp! (← go f off) (← go x off))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t off) (← go b (off + 1)))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t off) (← go b (off + 1)))
      | .letE _ t v b _ => pure (e.updateLetE! (← go t off) (← go v off) (← go b (off + 1)))
      | .mdata _ b => pure (e.updateMData! (← go b off))
      | .proj _ _ b => pure (e.updateProj! (← go b off))
      | _ => pure e
    if ptrEq r e then modify fun (c, n) => (c, n.insert a)
    else modify fun (c, n) => (c.insert key r, n)
    return r

@[implemented_by abstractLetsImpl]
opaque abstractLets (skip : Std.HashSet USize) (pos : Std.HashMap FVarId Nat) (depth : Nat) (e : Expr) :
  StateM (Std.HashSet USize) Expr

/-- `e` with the locals of `m` replaced by their (closed) terms: one pass over the DAG, readings
skipped (see `abstractLets`). -/
unsafe def replaceLetsImpl (skip : Std.HashSet USize) (m : Std.HashMap FVarId Expr) (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
    if !e.hasFVar then return e
    let a := ptrAddrUnsafe e
    if skip.contains a then return e
    if let some r := (← get)[a]? then return r
    let r ← match e with
      | .fvar id => pure ((m[id]?).getD e)
      | .app f x => pure (e.updateApp! (← go f) (← go x))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => pure (e.updateLetE! (← go t) (← go v) (← go b))
      | .mdata _ b => pure (e.updateMData! (← go b))
      | .proj _ _ b => pure (e.updateProj! (← go b))
      | _ => pure e
    modify (·.insert a r)
    return r

@[implemented_by replaceLetsImpl]
opaque replaceLets (skip : Std.HashSet USize) (m : Std.HashMap FVarId Expr) (e : Expr) : Expr

/-- As `replaceLets`, an application of a replaced local beta-reduced (a step generalised over
bound variables, `fun xs => pr`, used at `h ys`: `pr[ys]`), so that the result has no binders
but those of the steps themselves. -/
unsafe def replaceLetsBetaImpl (skip : Std.HashSet USize) (m : Std.HashMap FVarId Expr) (e : Expr) : Expr :=
  (go e).run' {}
where
  go (e : Expr) : StateM (Std.HashMap USize Expr) Expr := do
    if !e.hasFVar then return e
    let a := ptrAddrUnsafe e
    if skip.contains a then return e
    if let some r := (← get)[a]? then return r
    let r ← match e with
      | .fvar id => pure ((m[id]?).getD e)
      | .app .. =>
        let f := e.getAppFn
        if let .fvar id := f then
          if let some v := m[id]? then
            let args ← e.getAppArgs.mapM go
            pure (v.beta args)
          else pure (e.updateApp! (← go e.appFn!) (← go e.appArg!))
        else pure (e.updateApp! (← go e.appFn!) (← go e.appArg!))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => pure (e.updateLetE! (← go t) (← go v) (← go b))
      | .mdata _ b => pure (e.updateMData! (← go b))
      | .proj _ _ b => pure (e.updateProj! (← go b))
      | _ => pure e
    modify (·.insert a r)
    return r

@[implemented_by replaceLetsBetaImpl]
opaque replaceLetsBeta (skip : Std.HashSet USize) (m : Std.HashMap FVarId Expr) (e : Expr) : Expr

/-- (debugging) the number of distinct subterms (DAG nodes) of `e` -/
unsafe def dagSizeImpl (e : Expr) : Nat :=
  (go e).run {} |>.2.size
where
  go (e : Expr) : StateM (Std.HashSet USize) Unit := do
    let a := ptrAddrUnsafe e
    if (← get).contains a then return
    modify (·.insert a)
    match e with
    | .app f x => go f; go x
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

@[implemented_by dagSizeImpl] opaque dagSize (e : Expr) : Nat

/-- (debugging) binders of the DAG `e` by name (with free locals in the body, i.e. that the
closure abstracts under them), and the maximal binder nesting -/
unsafe def binderStatsImpl (e : Expr) : String :=
  let (d, (_, cnt)) := (go e).run ({}, {})
  let top := cnt.toArray.qsort (·.2 > ·.2) |>.extract 0 12
  s!"maxdepth {d} {top.toList}"
where
  go (e : Expr) : StateM (Std.HashMap USize Nat × Std.HashMap String Nat) Nat := do
    let a := ptrAddrUnsafe e
    if let some d := (← get).1[a]? then return d
    let d ← match e with
      | .app f x => return max (← go f) (← go x)
      | .lam n t b _ | .forallE n t b _ =>
        if b.hasFVar then modify fun (c, m) => (c, m.alter n.toString fun | some k => some (k+1) | none => some 1)
        let db ← go b
        pure (max (← go t) (if b.hasFVar then db + 1 else db))
      | .letE _ t v b _ => pure (max (← go t) (max (← go v) ((← go b) + 1)))
      | .mdata _ b | .proj _ _ b => go b
      | _ => pure 0
    modify fun (c, m) => (c.insert a d, m)
    return d

@[implemented_by binderStatsImpl] opaque binderStats (e : Expr) : String

/-- The locals in `e` (readings skipped, see `abstractLets`). -/
unsafe def stepFVarsImpl (skip : Std.HashSet USize) (e : Expr) : Std.HashSet FVarId :=
  (go e).run ({}, {}) |>.2.2
where
  go (e : Expr) : StateM (Std.HashSet USize × Std.HashSet FVarId) Unit := do
    if !e.hasFVar then return
    let a := ptrAddrUnsafe e
    if skip.contains a then return
    if (← get).1.contains a then return
    modify fun (v, f) => (v.insert a, f)
    match e with
    | .fvar id => modify fun (v, f) => (v, f.insert id)
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

@[implemented_by stepFVarsImpl]
opaque stepFVars (skip : Std.HashSet USize) (e : Expr) : Std.HashSet FVarId

/-- Close the local declarations `decls` (of the reconstruction's context, in order) over
`body : bodyTy`: `let`s for step results, `Exists.elim` for skolems. -/
def close (decls : Array LocalDecl) (body bodyTy : Expr) : PM Expr := do
  let mut body := body
  let elims := (← get).elims
  -- (only the steps and the `Exists.elim` pairs: the bound variables' locals do not occur, and
  -- would split the runs of `let`s, each of which costs a pass over the body)
  let elimKs : FVarIdSet := elims.fold (fun s _ (_, k) => s.insert k.fvarId!) {}
  let decls := decls.filter fun d => d.isLet true || elims.contains d.fvarId || elimKs.contains d.fvarId
  let mut i := decls.size
  while i > 0 do
    let d := decls[i-1]!
    if let some (ex, k) := elims[d.fvarId]? then
      -- `d` is `hk`; `k` comes before it
      let exTy ← inCtx (whnfR (← inferType ex))
      let .app (.app (.const ``Exists [u]) α) pr := exTy | throwError "smt proof: elim of {exTy}"
      let lam ← inCtx (mkLambdaFVars #[k, d.toExpr] body)
      body := mkApp5 (mkConst ``Exists.elim [u]) α pr bodyTy ex lam
      i := i - 1
      -- skip `k`
      if i > 0 && decls[i-1]!.fvarId == k.fvarId! then i := i - 1
    else if d.isLet true && (← get).auxSteps then
      -- (the steps' definitions substituted: a DAG of applications of their theorems)
      let mut j := i - 1
      while j > 0 && decls[j-1]!.isLet true && !elims.contains decls[j-1]!.fvarId do j := j - 1
      let run := decls.extract j i
      let skip := (← getThe ReadState).readPtrs
      let mut m : Std.HashMap FVarId Expr := {}
      for d in run do
        m := m.insert d.fvarId (replaceLetsBeta skip m (d.value true))
      body := replaceLetsBeta skip m body
      i := j
    else if d.isLet true then
      let mut j := i - 1
      while j > 0 && decls[j-1]!.isLet true && !elims.contains decls[j-1]!.fvarId do j := j - 1
      let run := decls.extract j i
      let mut pos : Std.HashMap FVarId Nat := {}
      for h : k in [0:run.size] do pos := pos.insert run[k].fvarId k
      -- (the `k`-th value sees the lets `0 … k-1`; the body sees all)
      let skip := (← getThe ReadState).readPtrs
      dbgLog s!"close run {run.size} skip {skip.size}"
      let mut noLets : Std.HashSet USize := {}
      let (b0, n0) := (abstractLets skip pos run.size body).run noLets
      let mut b := b0
      noLets := n0
      for k in [0:run.size] do
        let d := run[run.size - 1 - k]!
        let n := run.size - 1 - k
        if k % 500 == 0 then dbgLog s!"close {k} noLets {noLets.size}"
        let (t, n1) := (abstractLets skip pos n d.type).run noLets
        let (v, n2) := (abstractLets skip pos n (d.value true)).run n1
        noLets := n2
        b := .letE d.userName t v b true
      body := b
      dbgLog s!"close run done"
      i := j
    else
      i := i - 1
  return body

/-- `e` is a proof by its head: a theorem, a constructor of a proposition, a local proof. -/
def isProofHead (e : Expr) : MetaM Bool := do
  match e.getAppFn with
  | .const c _ =>
    match (← getEnv).find? c with
    | some (.thmInfo _) => return true
    | some (.ctorInfo v) =>
      let some (.inductInfo iv) := (← getEnv).find? v.induct | return false
      return (← forallTelescopeReducing iv.type fun _ b => pure b.isProp)
    | _ => return false
  | .fvar id =>
    let some d := (← getLCtx).find? id | return false
    isProp d.type
  | _ => return false

/-- The subterms of `prf` (in the goal's context) that mention the goal's locals and no bound
variable, hash-consed into `let`s in front of the proof (`let r₁ := f x; let r₂ := g r₁ x; …`).
The readings mention the goal's locals, which the declaration's binders (or the auxiliary
theorem's, `closedConst`) turn into de Bruijn indices: under the proof's thousands of `let`s, a
reading occurring at different depths cannot be shared, and abstracting and checking the proof
copies it once per depth (Veil's ReliableBroadcast `recv2_vote_vote_input`: 86 000 nodes, 257 000
when closed; the kernel 0.18 s on the open proof, 1.4 s on the closed one). In front, each is a
small node at one depth; the proof refers to them by index. -/
unsafe def hoistLocalsImpl (prf : Expr) : MetaM Expr := do
  let memo ← IO.mkRef ({} : Std.HashMap USize Expr)
  let cons ← IO.mkRef ({} : Std.HashMap Expr FVarId)
  let lets ← IO.mkRef (#[] : Array (FVarId × Expr × Expr))
  let rec go (e : Expr) : MetaM Expr := do
    if !e.hasFVar then return e
    let a := ptrAddrUnsafe e
    if let some r := (← memo.get)[a]? then return r
    let r ← match e with
      | .app f x => pure (e.updateApp! (← go f) (← go x))
      | .lam _ t b _ => pure (e.updateLambdaE! (← go t) (← go b))
      | .forallE _ t b _ => pure (e.updateForallE! (← go t) (← go b))
      | .letE _ t v b _ => pure (e.updateLetE! (← go t) (← go v) (← go b))
      | .mdata _ b => pure (e.updateMData! (← go b))
      | .proj _ _ b => pure (e.updateProj! (← go b))
      | _ => pure e
    let r ← if e.hasLooseBVars || r.isFVar || (← isProofHead e) then pure r else do
      if let some id := (← cons.get)[r]? then pure (.fvar id) else
      let ty ← inferType e
      -- (proofs stay: only the propositions and terms, whose types are small)
      if ← isProp ty then memo.modify (·.insert a r); return r
      let ty ← go ty
      let id ← mkFreshFVarId
      lets.modify (·.push (id, ty, r))
      cons.modify (·.insert r id)
      pure (.fvar id)
    memo.modify (·.insert a r)
    return r
  let body ← go prf
  let ls ← lets.get
  if ls.isEmpty then return prf
  let mut pos : Std.HashMap FVarId Nat := {}
  for h : k in [0:ls.size] do pos := pos.insert ls[k].1 k
  let (b0, n0) := (abstractLets {} pos ls.size body).run {}
  let mut res := b0
  let mut noLets := n0
  for k in [0:ls.size] do
    let i := ls.size - 1 - k
    let (_, t, v) := ls[i]!
    let (t', n1) := (abstractLets {} pos i t).run noLets
    let (v', n2) := (abstractLets {} pos i v).run n1
    noLets := n2
    res := .letE (Name.mkSimple s!"r{i}") t' v' res true
  return res

@[implemented_by hoistLocalsImpl]
opaque hoistLocals (prf : Expr) : MetaM Expr

/-- `v : ty` (in the current local context) as an auxiliary theorem closed over the locals it
needs (with their dependencies; local definitions stay `let`s), applied to them. As
`mkAuxTheorem`, without its `Closure` (3.2 s on a proof the kernel checks in 0.6 s, Veil's
FloodSet `round2_settled`). -/
def closedConst (ty v : Expr) (kind : Name) : MetaM Expr := do
  let t0 ← IO.monoNanosNow
  let v ← instantiateMVars v
  let ty ← instantiateMVars ty
  if v.hasMVar || ty.hasMVar then throwError "smt proof: metavariables in the proof"
  let lctx ← getLCtx
  let fs := (collectFVars (collectFVars {} v) ty).fvarIds
  let mut seen : FVarIdSet := fs.foldl (·.insert ·) {}
  let mut work := fs
  while h : work.size > 0 do
    let f := work[work.size - 1]
    work := work.pop
    let some d := lctx.find? f | throwError "smt proof: unknown local in the proof"
    -- (the types of the locals as `mkForallFVars` sees them: with their assigned metavariables
    -- instantiated. Veil's VCs have locals whose types mention other locals only through such
    -- metavariables, a protocol VC: a state field was left free, "(kernel)
    -- declaration has free variables", `Tests/ProofReconClosure.lean`)
    let st := collectFVars {} (← instantiateMVars d.type)
    let st ← match d.value? with | some v => pure (collectFVars st (← instantiateMVars v)) | none => pure st
    for g in st.fvarIds do
      unless seen.contains g do
        seen := seen.insert g
        work := work.push g
  let decls := seen.toArray.filterMap lctx.find? |>.qsort (·.index < ·.index)
  let xs := decls.map (·.toExpr)
  -- (`mkForallFVars` takes the locals' types and values as they are in the context, which can
  -- have assigned metavariables not instantiated yet: universe levels of `have h : ∀ x, f (id x)
  -- = 0`, `id.{?u}`, a kernel error "declaration has metavariables"; lean-zip,
  -- `Tests/ProofReconMVars.lean`. Instantiated after the binding, and nothing unassigned may
  -- reach the kernel.)
  let cty ← instantiateMVars (← mkForallFVars xs ty)
  let cv ← instantiateMVars (← mkLambdaFVars xs v)
  if cty.hasMVar || cv.hasMVar then
    let bad := decls.filter fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))
    throwError "smt proof: unassigned metavariables in the closed proof (locals {bad.map (·.userName)})"
  if cty.hasFVar || cv.hasFVar then
    let rest := (collectFVars (collectFVars {} cv) cty).fvarIds
    throwError "smt proof: free variables after closing the proof: {rest.map (·.name)}"
  let lps := (collectLevelParams (collectLevelParams {} cty) cv).params.toList
  let name ← mkAuxDeclName (kind := kind)
  if (← IO.getEnv "SMT_PROOF_KTEST").isSome then
    let k1 ← IO.monoNanosNow
    let r := Lean.Kernel.check (← getEnv) {} cv
    let k2 ← IO.monoNanosNow
    dbgLog s!"ktest closed Kernel.check {(k2 - k1) / 1000000}ms ok={r.toBool} {binderStats v}"
  let t1 ← IO.monoNanosNow
  withOptions (Elab.async.set · false) <|
    addDecl (.thmDecl { name, levelParams := lps, type := cty, value := cv })
  let t2 ← IO.monoNanosNow
  if (← IO.getEnv "SMT_PROOF_KTEST").isSome then
    dbgLog s!"cc prep {(t1 - t0) / 1000}us add {(t2 - t1) / 1000}us n={decls.size} dag={dagSize cv} v0={dagSize v}"
  return mkAppN (mkConst name (lps.map mkLevelParam)) (decls.filter (!·.isLet) |>.map (·.toExpr))

/-- A step's (or a bridged assumption's) result `v : ty`: a local definition of the
reconstruction's context (`close` makes it a `let`, or with `smt.proofAuxSteps` substitutes it). -/
def addStep (n : Name) (ty v : Expr) : PM Expr := do
  if (← IO.getEnv "SMT_PROOF_KTEST").isSome then dbgLog s!"step {n}"
  addLet n ty v

/-- The locals of `ids` or `pins` in `e`, memoised by address: across calls for the readings
(`keep`, alive as long as the replay; another address may be reused after it is freed: the
readings mention no local of `pins`, proofs only), within the call for the rest. -/
unsafe def varFVarsImpl (ids pins : FVarIdSet) (keep : Std.HashSet USize) (e : Expr) :
    StateM (Std.HashMap USize (Array FVarId)) (Array FVarId) := do
  let (r, (m, _)) := (go e).run (← get, {})
  set m
  return r
where
  go (e : Expr) : StateM (Std.HashMap USize (Array FVarId) × Std.HashMap USize (Array FVarId)) (Array FVarId) := do
    if !e.hasFVar then return #[]
    let a := ptrAddrUnsafe e
    if let some r := (← get).1[a]? then return r
    if let some r := (← get).2[a]? then return r
    let union (x y : Array FVarId) : Array FVarId :=
      if x.isEmpty then y else y.foldl (fun acc f => if acc.contains f then acc else acc.push f) x
    let r ← match e with
      | .fvar id => pure (if ids.contains id || pins.contains id then #[id] else #[])
      | .app f x => pure (union (← go f) (← go x))
      | .lam _ t b _ | .forallE _ t b _ => pure (union (← go t) (← go b))
      | .letE _ t v b _ => pure (union (← go t) (union (← go v) (← go b)))
      | .mdata _ b | .proj _ _ b => go b
      | _ => pure #[]
    if keep.contains a then modify fun (p, l) => (p.insert a r, l)
    else modify fun (p, l) => (p, l.insert a r)
    return r

@[implemented_by varFVarsImpl]
opaque varFVars (ids pins : FVarIdSet) (keep : Std.HashSet USize) (e : Expr) :
  StateM (Std.HashMap USize (Array FVarId)) (Array FVarId)

/-- `h`'s type mentions the bound variables `vs` free (`recordStep`). -/
def pinLocal (h : Expr) (vs : Array FVarId) : PM Unit := do
  if vs.isEmpty then return
  let .fvar id := h | return
  modify fun s => { s with pinOf := s.pinOf.insert id vs, pinIds := s.pinIds.insert id }

/-- The bound variables free in `e` (a reading or a type made of readings). -/
def boundVarsOf (e : Expr) : PM (Array FVarId) := do
  let rs ← getThe ReadState
  if rs.varIds.isEmpty then return #[]
  let (a, m) := (varFVars rs.varIds {} rs.readPtrs e).run rs.varMemo
  modifyThe ReadState fun s => { s with varMemo := m }
  return a

/-- Generalise the proof `pr : cE` of a step over the bound variables it mentions and record it
as a local definition.

A bound variable is one local for all its occurrences, so a step can be generalised over it only
if no other local of its proof has a type that mentions it: the assumption of a scope whose
formula has the variable free (cvc5 instantiates `∀ y, y = f x` under the binder of `x`, in a
scope generalised over `x` as a whole), a skolem fact `hsk` of such a formula, or a step that
depends on one of these. Such a variable is *pinned*: the step is not generalised over it (the
enclosing scope or `Exists.elim` binds it), and the step's own type, if it mentions the
variable, pins it in turn (`pinOf`). Generalising over it anyway gave `fun x => hA t[x]` the type
`∀ x, t[x] = f x` while `hA t[x] : t[x] = f x₀` (the kernel: "let-declaration type mismatch"). -/
def recordStep (id : String) (c : Nat) (cE pr : Expr) : PM StepRes := do
  -- (the bound variables it mentions: memoised by address over all steps)
  let rs ← getThe ReadState
  let pins := (← get).pinIds
  let (fs, tyVars) ← if rs.varIds.isEmpty then pure (#[], #[]) else do
    let (a, m) := (varFVars rs.varIds pins rs.readPtrs cE).run rs.varMemo
    let (b, m) := (varFVars rs.varIds pins rs.readPtrs pr).run m
    modifyThe ReadState fun s => { s with varMemo := m }
    let all := b.foldl (fun acc f => if acc.contains f then acc else acc.push f) a
    let pinOf := (← get).pinOf
    let pinned := all.foldl (fun acc f => (pinOf.getD f #[]).foldl
      (fun acc v => if acc.contains v then acc else acc.push v) acc) #[]
    let isVar (f : FVarId) := rs.varIds.contains f
    -- (generalised over the others; its type has the pinned ones of its conclusion free)
    pure (all.filter fun f => isVar f && !pinned.contains f,
          a.filter fun f => isVar f && pinned.contains f)
  let lctx := rs.lctx
  let fs := fs.qsort fun a b => ((lctx.find? a).map (·.index)).getD 0 < ((lctx.find? b).map (·.index)).getD 0
  let gvars := fs.map mkFVar
  let ty ← inCtx (mkForallFVars gvars cE)
  let v ← inCtx (mkLambdaFVars gvars pr)
  if (← IO.getEnv "SMT_PROOF_SIZES").isSome then
    dbgLog s!"size {id} dag {dagSize v} depth {v.approxDepth} tydag {dagSize ty}"
  let h ← timed "addStep" (addStep (Name.mkSimple s!"s{id.drop 2}") ty v)
  pinLocal h tyVars
  let r : StepRes := { h, gvars, concl := c }
  modify fun s => { s with results := s.results.insert id r }
  return r

/-- The open scopes' assumptions that the locals of the reconstruction's context depend on
(`sdeps`, `members`), for the locals added since the last call: a local depends on a scope's
assumption if it is the assumption, or its type or value mentions (readings skipped) a local that
depends on it, or it is `k` or `hk` of an `Exists.elim` whose `∃` proof mentions one. Each local
is looked at once: linear in the size of the context. -/
def scopeDeps : PM Unit := do
  let lctx := (← getThe ReadState).lctx
  let start := (← get).scanIdx
  let mut n := 0
  for i in [start:lctx.decls.size] do
    let some d := lctx.decls[i]! | continue
    if (← get).sdeps.contains d.fvarId then continue
    n := n + 1
    let skip := (← getThe ReadState).readPtrs
    let st ← get
    let fs : Std.HashSet FVarId ← match st.presetDeps[d.fvarId]? with
      | some ds => pure (ds.foldl (fun (a : Std.HashSet FVarId) f => a.insert f) {})
      | none => pure <| (d.value? true).elim (stepFVars skip d.type) fun v =>
        (stepFVars skip v).fold (fun (a : Std.HashSet FVarId) f => a.insert f) (stepFVars skip d.type)
    modify fun s => { s with fdeps := s.fdeps.insert d.fvarId fs.toArray, presetDeps := s.presetDeps.erase d.fvarId }
    let fs : Std.HashSet FVarId := match st.elimOf[d.fvarId]? with
      | some (hk, exFs) => (exFs.foldl (fun (a : Std.HashSet FVarId) f => a.insert f) fs).insert hk
      | none => fs
    let mut sd : Array FVarId := if st.scopeHs.contains d.fvarId then #[d.fvarId] else #[]
    for f in fs do
      if let some sf := st.sdeps[f]? then
        for a in sf do
          unless sd.contains a do sd := sd.push a
    let sd' := sd
    modify fun s => { s with
      sdeps := s.sdeps.insert d.fvarId sd',
      members := sd'.foldl (fun m a => if a == d.fvarId then m else m.alter a fun | some xs => some (xs.push d.fvarId) | none => some #[d.fvarId]) s.members }
  modify fun s => { s with scanIdx := lctx.decls.size, scopeScanned := s.scopeScanned + n }

mutual
/-- Process the command with id `id` (and, first, the steps it depends on). -/
partial def ensure (pf : CpcProof) (inputs : Std.HashMap Expr (Array Input)) (id : String) : PM Unit := do
  if (← get).done.contains id then return
  modify fun s => { s with done := s.done.insert id }
  process pf inputs pf.cmds[← cmdIdx pf id]!

partial def process (pf : CpcProof) (inputs : Std.HashMap Expr (Array Input)) (cmd : Cmd) : PM Unit := do
  if (← IO.monoMsNow) ≥ (← get).deadline then throwError "smt proof: time limit of the replay reached"
  if (← IO.getEnv "SMT_PROOF_DEBUG").isSome then
    Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] {cmd.id} {match cmd with | .step _ _ r .. => r | _ => ""}"
  match cmd with
  | .assume id f =>
    let fE ← readProp f
    let some cands := inputs[fE]? |
      throwError "smt proof: assumption {id} matches no assertion: {← ppE fE}"
    let inp := cands[0]!
    let h ← if let some h := (← get).bridged[inp.node]? then pure h else do
      let pfE ← match inp.proof? with
        | some prf =>
          let pTy ← inCtx (inferType prf)
          match ← timed "bridge" (bridge prf pTy fE) with
          | some b => pure b
          | none => throwError "smt proof: cannot bridge {inp.name}: {← ppE pTy} to {← ppE fE}"
        | none =>
          match ← timed "aux" (proveAux fE) with
          | some b => pure b
          | none => throwError "smt proof: cannot prove the encoding axiom {← ppE fE}"
      let h ← timed "addStep" (addStep (Name.mkSimple s!"a_{inp.name}") fE pfE)
      modify fun s => { s with bridged := s.bridged.insert inp.node h }
      pure h
    modify fun s => { s with results := s.results.insert id { h, gvars := #[], concl := f } }
  | .assumePush id f =>
    let fE ← readProp f
    let n := (← getThe ReadState).lctx.numIndices
    -- (no scope open: the locals so far depend on none, `scopeDeps` need not look at them)
    if (← get).scopes.isEmpty then
      let sz := (← getThe ReadState).lctx.decls.size
      modify fun s => { s with scanIdx := max s.scanIdx sz }
    let h ← addLocal `hA fE
    pinLocal h (← boundVarsOf fE)
    modify fun s => { s with scopes := s.scopes.push (h, f, n), scopeHs := s.scopeHs.insert h.fvarId!,
                             results := s.results.insert id { h, gvars := #[], concl := f } }
  | .stepPop id _ _ premises _ =>
    -- (reached out of order, from a step that a later one needs: open the scope now)
    if let some pu := (← get).pushOf[id]? then
      unless (← get).done.contains pu do ensure pf inputs pu
    -- (its own assumption, wherever it is on the stack: steps may be replayed out of order)
    let some (hA, f, _) ← (do
        if let some pu := (← get).pushOf[id]? then
          if let some r := (← get).results[pu]? then
            return (← get).scopes.find? (·.1 == r.h)
        return (← get).scopes.back?) | throwError "smt proof: step-pop {id} without scope"
    modify fun s => { s with scopes := s.scopes.filter (·.1 != hA) }
    for p in premises do ensure pf inputs p
    let some pid := premises[0]? | throwError "smt proof: scope without premise"
    let (pr, cN) ← useStep pid
    let cE ← rd cN
    let lctx := (← getThe ReadState).lctx
    let some hDecl := lctx.find? hA.fvarId! | throwError "smt proof: scope assumption lost"
    let (inside, body, lam) ← timed "scope" do
      -- the declarations that depend on the assumption go into the lambda, the others stay
      -- (`scopeDeps`: each local's dependencies on the open scopes computed once; the scan of
      -- every local after the assumption per scope was quadratic in nested scopes: 5.8 s of a
      -- 9.1-s replay of 1 814 steps, scaling's `scale_unroll_64`)
      scopeDeps
      let lctx := (← getThe ReadState).lctx
      let mem := (← get).members.getD hA.fvarId! #[]
      let inside := mem.filterMap lctx.find?
      modify fun s => { s with scopeScanned := s.scopeScanned + mem.size,
                               members := s.members.erase hA.fvarId! }
      let body ← timed "scope-close" (close inside pr cE)
      let lam ← timed "scope-lam" (inCtx (mkLambdaFVars #[hA] body))
      pure (inside, body, lam)
    let _ := body
    eraseLocals ((inside.push hDecl).map (·.fvarId))
    let fE ← rd f
    -- (CPC's `scope`: `(=> F C)`, also for `C = false`; `process_scope` makes it a clause)
    let concl ← internNode (.app "=>" #[f, cN])
    let ty := mkForall `h .default fE cE
    -- (its locals: those of the steps closed inside it, of its body and type, but not the
    -- steps themselves and the assumption; `scopeDeps`)
    let skip := (← getThe ReadState).readPtrs
    let mut ds : Std.HashSet FVarId := stepFVars skip pr
    ds := (stepFVars skip ty).fold (·.insert ·) ds
    for d in inside do
      for f in (← get).fdeps.getD d.fvarId #[] do ds := ds.insert f
    for d in inside do ds := ds.erase d.fvarId
    ds := ds.erase hA.fvarId!
    let r ← timed "scope-record" (recordStep id concl ty lam)
    if let .fvar hid := r.h then
      modify fun s => { s with presetDeps := s.presetDeps.insert hid ds.toArray }
  | .step id concl? rule premises args =>
    for p in premises do ensure pf inputs p
    let some c := concl? | throwError "smt proof: step {id} ({rule}) without conclusion"
    -- skolems mentioned here: their `skolemize` steps first
    let mut qs := (← timed "skolems" (missingSkolems c)).1
    for a in args do qs := qs ++ (← timed "skolems" (missingSkolems a)).1
    for q in qs do
      if let some sid := (← get).skolemSteps[q]? then
        if sid != id then ensure pf inputs sid
    let prems ← premises.mapM fun p => do
      let (h, n) ← useStep p
      return (n, h)
    if rule == "skolemize" then
      skolemize id c prems
      return
    if rule == "scope" then throwError "smt proof: scope outside step-pop"
    let cE ← timed "read" (readProp c)
    let ok (pr : Expr) : PM Bool := do
      try
        let ty ← inCtx (inferType pr)
        inCtx (isDefEq ty cE)
      catch _ => return false
    -- an equation whose sides are the same up to reducible unfolding (`(t ≤ s) = (s ≥ t)`,
    -- alpha-equivalence, merging of prenex quantifiers)
    let rflPf? ← if true then (do
        let some (_, a, b) := cE.eq? | pure none
        if ← inCtx (withReducible (isDefEq a b)) then pure (some (← inCtx (mkEqRefl a))) else pure none)
      else pure none
    -- a premise that is the conclusion (after the reading: `(= F false)` reads as `¬F`)
    let rflPf? ← if rflPf?.isSome then pure rflPf? else do
      let mut r := none
      for (n, h) in prems do
        if n == c then r := some h; break
      pure r
    let r ← if rflPf?.isSome then pure rflPf? else try timed s!"rule:{rule}" (ruleProof rule c cE prems args)
      catch ex =>
        trace[smgmt.proof] "{id} {rule}: {ex.toMessageData}"
        pure none
    let mut pr? : Option Expr := none
    if let some pr := r then
      if ← timed "check" (ok pr) then pr? := some pr
      else trace[smgmt.proof] "{id} {rule}: the reconstruction does not have the conclusion's type"
    let pr ← match pr? with
      | some pr => pure pr
      | none => do
        modify fun s => { s with stats := s.stats.alter rule fun | some (n, f) => some (n, f + 1) | none => some (0, 1) }
        let ps ← prems.mapM fun (n, _) => rd n
        trace[smgmt.proof] "fallback {id} {rule}: {← ppE (ps.foldr (fun p acc => mkForall `h .default p acc) cE)}"
        -- (the time per rule too, `fallback:<rule>`, for benchmarks)
        match ← timed "fallback" (timed s!"fallback:{rule}" (fallback cE ps (prems.map (·.2)))) with
        | some pr => pure pr
        | none => throwError "smt proof: step {id} ({rule}) failed: {← ppE cE}"
    modify fun s => { s with stats := s.stats.alter rule fun | some (n, f) => some (n + 1, f) | none => some (1, 0) }
    let _ ← timed "record" (recordStep id c cE pr)

/-- `skolemize`: `¬∀ xs, F ⊢ ¬F[ks]`, the skolems `ks` fresh locals (`Exists.elim` frames). -/
partial def skolemize (id : String) (c : Nat) (prems : Array (Nat × Expr)) : PM Unit := do
  let #[(pn, ph)] := prems | throwError "smt proof: skolemize premises"
  let .app "not" #[q] ← node pn | throwError "smt proof: skolemize of a non-negation"
  let .bind "forall" vs _ ← node q | throwError "smt proof: skolemize of a non-forall"
  -- the skolems as `Classical.epsilon` terms, if the types have elements: `epsilon_spec`
  let eps ← (do
    let jn ← internNode (.atom "0")
    let skN ← internNode (.app "@quantifiers_skolemize" #[q, jn])
    if let some k := (← getThe ReadState).skolems[skN]? then return k.isAppOf ``Classical.epsilon
    -- (reading the skolem defines it by `epsilon`, if it can)
    let r ← try some <$> readNode skN catch _ => pure none
    return r.any (·.1.isAppOf ``Classical.epsilon))
  if eps then
    let mut h := ph
    for _ in [0:vs.size] do
      let ex ← inCtx (mkAppM ``not_forall_exists #[h])
      h ← inCtx (mkAppM ``Classical.epsilon_spec #[ex])
    let cE ← readProp c
    let ty ← inCtx (inferType h)
    if ← inCtx (isDefEq ty cE) then
      modify fun s => { s with stats := s.stats.alter "skolemize" fun | some (n, f) => some (n + 1, f) | none => some (1, 0) }
      let _ ← recordStep id c cE h
      return
  let mut h := ph
  for j in [0:vs.size] do
    let ex ← inCtx (mkAppM ``not_forall_exists #[h])
    let exTy ← inCtx (instantiateMVars (← inferType ex))
    let .app (.app (.const ``Exists _) α) pr := exTy | throwError "smt proof: skolemize {exTy}"
    let k ← addLocal (Name.mkSimple s!"sk{j}") α
    let hk ← addLocal (Name.mkSimple s!"hsk{j}") (pr.beta #[k]).headBeta
    -- (`hk`'s type, the skolem formula, may mention bound variables free: `recordStep`)
    let exTyFs := (collectFVars {} exTy).fvarIds.filter (← getThe ReadState).varIds.contains
    pinLocal hk exTyFs
    let exFs := (collectFVars {} ex).fvarIds
    modify fun s => { s with elims := s.elims.insert hk.fvarId! (ex, k),
                             elimOf := (s.elimOf.insert k.fvarId! (hk.fvarId!, exFs)).insert hk.fvarId! (hk.fvarId!, exFs) }
    let jn ← internNode (.atom (toString j))
    let skN ← internNode (.app "@quantifiers_skolemize" #[q, jn])
    modifyThe ReadState fun s => { s with skolems := s.skolems.insert skN k }
    h := hk
  let cE ← readProp c
  let ty ← inCtx (inferType h)
  unless ← inCtx (isDefEq ty cE) do
    throwError "smt proof: skolemize: {← ppE ty} is not {← ppE cE}"
  modify fun s => { s with stats := s.stats.alter "skolemize" fun | some (n, f) => some (n + 1, f) | none => some (1, 0) }
  let _ ← recordStep id c cE h
end

/-- Replay the proof `pf` of `False` from the `inputs` (reading ↦ inputs with that reading).
Returns a proof of `False` in the reconstruction's context. -/
def replayAll (pf : CpcProof) (inputs : Std.HashMap Expr (Array Input)) : PM Expr := do
  -- the `skolemize` steps by their skolem formula
  for cmd in pf.cmds do
    if let .step id _ "skolemize" #[p] _ := cmd then
      if let some pn ← cmdConcl pf p then
        if let .app "not" #[q] ← node pn then
          modify fun s => { s with skolemSteps := s.skolemSteps.insert q id }
  let some last := pf.cmds.back? | throwError "smt proof: empty proof"
  -- only the commands the last step depends on (cvc5 prints every input assertion), and the
  -- `assume-push` of every `step-pop` among them
  let (reach, pushOf) := reachableCmds pf.cmds
  modify fun s => { s with pushOf }
  let maxSteps := (← get).maxSteps
  if maxSteps > 0 && reach.size > maxSteps then
    throwError "smt proof: the certificate has {reach.size} steps (`smt.proofMaxSteps` {maxSteps})"
  for cmd in pf.cmds do
    unless reach.contains cmd.id do continue
    unless (← get).done.contains cmd.id do
      modify fun s => { s with done := s.done.insert cmd.id }
      process pf inputs cmd
  let some r := (← get).results[last.id]? | throwError "smt proof: no final step"
  unless (← atomName? r.concl) == some "false" do throwError "smt proof: the proof does not end in false"
  -- (generalised over bound variables its proof mentions: any elements will do)
  let lctx0 := (← read).lctx0
  let insts := (← read).localInsts
  let mut args := #[]
  for x in r.gvars do
    let ty ← inCtx (inferType x)
    let some w ← withLCtx lctx0 insts (elementOf (← read).target ty) |
      throwError "smt proof: the final step needs an element of {← ppE ty}"
    args := args.push w
  return mkAppN r.h args

/-! ## Entry point -/

/-- The name of an assertion `(assert (! F :named n))`. -/
def assertName (s : SExpr) : Option String :=
  match s with
  | .list [.atom "assert", .list (.atom "!" :: _ :: rest)] =>
    let rec find : List SExpr → Option String
      | .atom ":named" :: .atom n :: _ => some n
      | _ :: tl => find tl
      | [] => none
    find rest
  | _ => none

/-- Statistics of a replay, for traces and benchmarks. -/
structure ReplayStats where
  steps : Nat := 0
  fallbacks : Nat := 0
  byRule : Array (String × Nat × Nat) := #[]
  /-- ms by phase -/
  times : Array (String × Nat) := #[]
  /-- locals looked at by the dependency scans of `step-pop` (`RepState.scopeScanned`) -/
  scopeScanned : Nat := 0

/--
Reconstruct a proof of the goal `g` (its target, in its context) from cvc5's output `out` (a
CPC proof of `unsat`). `asserts`: our script's assertions; `facts`: assertion name ↦ proof of
the Lean fact it was translated from (`st.goalName`: the negated target); `st`: the translation. The
result is kernel-checked (an auxiliary theorem, `mkProofConst`): `none` and the reason if the
replay fails.
-/
def reconstructFromProof (g : MVarId) (st : TransState) (asserts : Array SExpr)
    (facts : Std.HashMap String Expr) (out : String) (deadline : Nat) (stepMs : Nat := 2000)
    (fallbackOn : Bool := true) (auxSteps : Bool := false) (maxSteps : Nat := 0) :
    MetaM (Except MessageData (Expr × ReplayStats)) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  -- our assertions first, so that the proof's `assume`s find their nodes
  let mut dag : Dag := {}
  let mut ins : Array (Nat × Option String) := #[]
  for a in asserts do
    match assertNode dag a with
    | .ok (d, i) => dag := d; ins := ins.push (i, assertName a)
    | .error e => return .error m!"smt proof: cannot convert assertion: {e}"
  for a in st.auxAsserts do
    match assertNode dag a with
    | .ok (d, i) => dag := d; ins := ins.push (i, none)
    | .error e => return .error m!"smt proof: cannot convert axiom: {e}"
  let dbg := (← IO.getEnv "SMT_PROOF_DEBUG").isSome
  if dbg then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] parse {out.length}"
  let pf ← match CpcProof.parse out dag with
    | .ok pf => pure pf
    | .error e => return .error m!"smt proof: cannot parse the proof: {e}"
  -- (debugging: the proof, `SMT_PROOF_DUMP=<file>`)
  if let some f ← IO.getEnv "SMT_PROOF_DUMP" then
    try IO.FS.writeFile f out catch _ => pure ()
  if dbg then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] parsed {pf.cmds.size} cmds {pf.dag.nodes.size} nodes"
  let lctx0 ← getLCtx
  let ctx : ReadCtx := { st, sortTypes := sortTypesOf st, localInsts := ← getLocalInstances, lctx0, target }
  let rs : ReadState := { dag := pf.dag, lctx := lctx0 }
  let run : PM (Expr × Option Expr × Nat) := do
    -- the negated target
    let hgoal? ← if target.isFalse then pure none else some <$> addLocal `hgoal (mkNot target)
    let base := (← getThe ReadState).lctx.numIndices
    -- the readings of our assertions
    let mut inputs : Std.HashMap Expr (Array Input) := {}
    for (i, n?) in ins do
      let proof? : Option Expr ← match n? with
        | some n => if n == st.goalName then pure hgoal? else pure facts[n]?
        | none => pure none
      if n?.isSome && proof?.isNone then continue
      try
        let e ← readProp i
        inputs := inputs.insert e ((inputs.getD e #[]).push { node := i, proof?, name := n?.getD "axiom" })
      catch ex => trace[smgmt.proof] "assertion {n?} not read: {ex.toMessageData}"
    if dbg then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] inputs read"
    let h ← replayAll pf inputs
    if dbg then Smgmt.Proof.dbgLog s!"[{← IO.monoMsNow}] replayed"
    return (h, hgoal?, base)
  let main : MetaM (Except MessageData (Expr × ReplayStats)) := do
    let (((h, hgoal?, base), rep), rdS) ← ((run.run { deadline, stepMs, fallbackOn, auxSteps, maxSteps }).run ctx).run rs
    let decls := rdS.lctx.decls.toArray.filterMap (fun x => x) |>.filter (·.index ≥ base)
    -- (debugging: the kernel's time per step, by rule, `SMT_PROOF_KPROF=<file>`)
    if let some kf ← IO.getEnv "SMT_PROOF_KPROF" then
      let mut byRule : Std.HashMap String Nat := {}
      let ruleOf : Std.HashMap Name String := pf.cmds.foldl (init := {}) fun m c => match c with
        | .step i _ r .. => m.insert (Name.mkSimple s!"s{i.drop 2}") r
        | _ => m
      for d in decls do
        unless d.isLet true do continue
        let some v := d.value? true | continue
        let us := (stepFVars rdS.readPtrs v).toArray.filter fun f => (rdS.lctx.find? f).isSome
        let t0 ← IO.monoNanosNow
        try
          withLCtx rdS.lctx (← getLocalInstances) do
            let fvs := us.map mkFVar
            let fvs := fvs.qsort fun a b => ((rdS.lctx.find? a.fvarId!).map (·.index)).getD 0 <
              ((rdS.lctx.find? b.fvarId!).map (·.index)).getD 0
            let ty ← mkForallFVars fvs d.type
            let val ← mkLambdaFVars fvs v
            let decl := Declaration.thmDecl { name := `_smt_kprof, levelParams := [], type := ty, value := val }
            withoutModifyingEnv <| withOptions (Elab.async.set · false) (addDecl decl)
        catch _ => pure ()
        let t1 ← IO.monoNanosNow
        let r := ruleOf.getD d.userName d.userName.toString
        byRule := byRule.alter r fun | some n => some (n + (t1 - t0)) | none => some (t1 - t0)
      let lines := byRule.toArray.qsort (·.2 > ·.2) |>.map fun (r, t) => s!"{r} {t / 1000000}ms"
      IO.FS.writeFile kf ("\n".intercalate lines.toList)
    let body ← withOptions (Elab.async.set · false) <|
      ((((close decls h (mkConst ``False)).run' rep).run ctx).run' rdS)
    dbgLog "closed"
    let prf ← match hgoal? with
      | none => pure body
      | some hg =>
        let lam ← withLCtx rdS.lctx (← getLocalInstances) (mkLambdaFVars #[hg] body)
        pure (mkApp2 (mkConst ``Classical.byContradiction) target lam)
    if prf.hasSorry then return .error m!"smt proof: the proof contains `sorry`"
    -- (nothing of the reconstruction's context may be left)
    let fvs := (collectFVars {} prf).fvarIds
    dbgLog "fvars"
    for f in fvs do
      unless lctx0.contains f do
        let users := rdS.lctx.decls.toArray.filterMap (fun d? => d?.bind fun d =>
          if (d.value? true).any (fun v => (stepFVars {} v).contains f) || (stepFVars {} d.type).contains f then
            some d.userName else none)
        return .error m!"smt proof: the proof mentions a local of the reconstruction: {rdS.names[f]?} (in {users.toList.take 3})"
    let stats : ReplayStats := {
      steps := rep.stats.fold (fun n _ (a, _) => n + a) 0
      fallbacks := rep.stats.fold (fun n _ (_, b) => n + b) 0
      byRule := rep.stats.toArray.map fun (r, a, b) => (r, a, b)
      times := rep.times.toArray.map fun (k, t) => (k, t / 1000000)
      scopeScanned := rep.scopeScanned }
    -- (debugging: the kernel's own time on the proof, without `mkAuxTheorem`'s closure)
    if (← IO.getEnv "SMT_PROOF_KTEST").isSome then
      let k0 ← IO.monoNanosNow
      let prfI ← instantiateMVars prf
      let k1 ← IO.monoNanosNow
      let r := Lean.Kernel.check (← getEnv) (← getLCtx) prfI
      let k2 ← IO.monoNanosNow
      dbgLog s!"ktest instantiateMVars {(k1 - k0) / 1000000}ms Kernel.check {(k2 - k1) / 1000000}ms ok={r.toBool}"
    let h0 ← IO.monoNanosNow
    let prf ← if smt.proofHoist.get (← getOptions) then hoistLocals prf else pure prf
    let h1 ← IO.monoNanosNow
    dbgLog s!"hoisted {(h1 - h0) / 1000000}ms"
    -- kernel check (an auxiliary theorem): a failure here is a failure of the replay
    let t0 ← IO.monoNanosNow
    dbgLog s!"kernel check, depth {prf.approxDepth}"
    -- (synchronously: with `Elab.async`, `addDecl` checks in a task, and an error would not be
    -- this call's failure but the declaration's)
    let some pf ← withDeadline (max deadline ((← IO.monoMsNow) + 1000))
        (withOptions (Elab.async.set · false) (closedConst target prf `_smt_proof))
      | return .error m!"smt proof: time limit of the kernel check reached"
    let t1 ← IO.monoNanosNow
    dbgLog "kernel"
    return .ok (pf, { stats with times := stats.times.push ("kernel", (t1 - t0) / 1000000) })
  -- (also runtime exceptions: maximum recursion depth on deep terms is a failure of the replay)
  -- (everything interruptible at the deadline, with a grace period for the kernel check)
  let main' : MetaM (Except MessageData (Expr × ReplayStats)) := do
    match ← withDeadline (deadline + 2000) main with
    | some r => pure r
    | none => pure (.error m!"smt proof: time limit of the replay reached")
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxRecDepth := max c.maxRecDepth 20000 }) <|
      withOptions (maxRecDepth.set · 20000) main')
    fun ex => do
      if ex.isInterrupt || ex.isRuntime then
        if let some tk := (← readThe Core.Context).cancelTk? then
          if ← tk.isSet then throw ex
      return .error ex.toMessageData

end Smgmt.Proof
