module
public meta import Lean
public meta import Smgmt.Translate
public meta import Smgmt.Normalize

public meta section
/-!
# Cheap structural preprocessing (first attempt)

The translator turns each fact into *one* prenex quantifier with a `:qid`, and only the
instances of such quantifiers can be mapped back to Lean. Verification conditions (Veil) state
their invariants as conjunctions of quantified clauses, `(∀ x, P x) ∧ (∀ y z, Q y z) ∧ …`, and
their goals contain propositional `if`s with quantified branches (the weakest precondition of an
`if ∃ x, … then … else …`). Before the first attempt, the tactic therefore

* **clausifies hypotheses** (`clausify`) by linear-size rewrites that need neither negation
  normal form nor skolemisation: a conjunction is split into its conjuncts, also under leading
  binders (`∀ x, P x → A x ∧ ∀ y, B x y` gives `∀ x, P x → A x` and `∀ x y, P x → B x y`); an
  existential premise is pulled out (`(∃ x, p x) → c` gives `∀ x, p x → c`); `¬∃ x, p x` becomes
  `∀ x, ¬p x` and `¬(a ∨ b)` the conjunction `¬a ∧ ¬b`; a propositional `if c then a else b`
  becomes `c → a` and `¬c → b`. Finally, bound variables that do not occur in a clause are
  instantiated with an arbitrary element of their (nonempty) type: cvc5 drops unused bound
  variables and then reports instances with fewer elements than the fact has binders;
* **splits the goal** at a propositional `if` (or `∧`) that contains a quantifier
  (`splitGoal`): `if c then a else b` becomes the goals `c → a` and `¬c → b`, at most
  `maxGoalLeaves` goals in all. Each goal is then solved separately; negating such a goal for the
  solver would give it quantifiers inside a disjunction, which it skolemises internally.

Every step is a proof in Lean (the new hypotheses are proved from the old ones; the goal from the
new goals), so nothing is trusted.
-/
namespace Smgmt
open Lean Meta

register_option smt.clausify : Bool := {
  defValue := true
  descr := "before the first attempt: split hypotheses into prenex clauses and the goal at \
    propositional `if`s with quantifiers (`Smgmt/Preprocess.lean`)"
}

namespace Pre

theorem ite_pos {c : Prop} [h : Decidable c] {a b : Prop} (hi : @ite Prop c h a b) (hc : c) : a := by
  cases h with
  | isTrue _ => exact hi
  | isFalse hn => exact absurd hc hn

theorem ite_neg {c : Prop} [h : Decidable c] {a b : Prop} (hi : @ite Prop c h a b) (hc : ¬c) : b := by
  cases h with
  | isTrue hp => exact absurd hp hc
  | isFalse _ => exact hi

theorem dite_pos {c : Prop} [h : Decidable c] {a : c → Prop} {b : ¬c → Prop}
    (hi : @dite Prop c h a b) (hc : c) : a hc := by
  cases h with
  | isTrue _ => exact hi
  | isFalse hn => exact absurd hc hn

theorem dite_neg {c : Prop} [h : Decidable c] {a : c → Prop} {b : ¬c → Prop}
    (hi : @dite Prop c h a b) (hc : ¬c) : b hc := by
  cases h with
  | isTrue hp => exact absurd hp hc
  | isFalse _ => exact hi

theorem ite_intro {c : Prop} [h : Decidable c] {a b : Prop} (ha : c → a) (hb : ¬c → b) :
    @ite Prop c h a b := by
  cases h with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

theorem dite_intro {c : Prop} [h : Decidable c] {a : c → Prop} {b : ¬c → Prop}
    (ha : ∀ hc, a hc) (hb : ∀ hc, b hc) : @dite Prop c h a b := by
  cases h with
  | isTrue hc => exact ha hc
  | isFalse hc => exact hb hc

theorem not_imp_left {a b : Prop} (h : ¬(a → b)) : a :=
  Classical.byContradiction fun ha => h fun x => absurd x ha

theorem not_imp_right {a b : Prop} (h : ¬(a → b)) : ¬b := fun hb => h fun _ => hb

theorem of_not_not {a : Prop} (h : ¬¬a) : a := Classical.byContradiction h

theorem exists_not_of_not_forall {α : Sort u} {p : α → Prop} (h : ¬∀ x, p x) : ∃ x, ¬p x :=
  Classical.not_forall.mp h

/-- Case split on a disjunctive hypothesis (`splitHyps`). -/
theorem or_cases {a b c : Prop} (h : a ∨ b) (ha : a → c) (hb : b → c) : c := h.elim ha hb

/-- Case split on a negated conjunction (`splitHyps`): `¬a`, or `a` and `¬b`. -/
theorem not_and_cases {a b c : Prop} (h : ¬(a ∧ b)) (hna : ¬a → c) (hab : a → ¬b → c) : c :=
  (Classical.em a).elim (fun ha => hab ha fun hb => h ⟨ha, hb⟩) hna

end Pre

/-- At most this many clauses per hypothesis (otherwise it is kept as it is). -/
def maxClauses : Nat := 1024

/-- `∃ x : α, p x` over a value type `α` (not a type or a proposition). -/
private def valueExists? (e : Expr) : MetaM (Option (Level × Expr × Expr)) := do
  match e.cleanupAnnotations with
  | .app (.app (.const ``Exists [u]) α) p =>
    if (← isTypeUniverse α) || (← isProp' α) then return none
    return some (u, α, p)
  | _ => return none

/-- A term of the value type `α` that does not mention the locals `avoid`: a local variable of
the context, or `Classical.ofNonempty`. -/
private def inhabitant? (α : Expr) (avoid : Array Expr) : MetaM (Option Expr) := do
  if avoid.any (fun x => α.containsFVar x.fvarId!) then return none
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if avoid.any (·.fvarId! == d.fvarId) then continue
    if d.type == α then return some d.toExpr
  try
    let u ← getLevel α
    let some inst ← synthInstance? (mkApp (mkConst ``Nonempty [u]) α) | return none
    return some (mkApp2 (mkConst ``Classical.ofNonempty [u]) α inst)
  catch _ => return none

/-- The clause `prf : ty` under the binders `xs`, with value binders that occur neither in `ty`
nor in the type of another binder instantiated by an inhabitant. -/
private def closeClause (xs : Array Expr) (prf ty : Expr) : MetaM (Expr × Expr) := do
  let mut keep := #[]
  let mut drop := #[]
  let mut inh := #[]
  for h : i in [0:xs.size] do
    let x := xs[i]
    let xty ← inferType x
    let used := ty.containsFVar x.fvarId! ||
      (← xs.anyM fun y => do return y != x && (← inferType y).containsFVar x.fvarId!)
    if used || (← isProp xty) then keep := keep.push x; continue
    match ← inhabitant? xty xs with
    | some t => drop := drop.push x; inh := inh.push t
    | none => keep := keep.push x
  let prf ← mkLambdaFVars keep prf
  let ty ← mkForallFVars keep ty
  return (prf.replaceFVars drop inh, ty.replaceFVars drop inh)

/-- The clauses of `prf : ty` (see the module docstring) under the binders `xs`. -/
partial def clausifyAux (xs : Array Expr) (prf ty : Expr) (out : IO.Ref (Array (Expr × Expr))) :
    MetaM Unit := do
  if (← out.get).size > maxClauses then return
  let ty := ty.cleanupAnnotations
  let leaf : MetaM Unit := do out.modify (·.push (← closeClause xs prf ty))
  -- `a ∧ b`
  if let some (a, b) := ty.and? then
    clausifyAux xs (mkApp3 (mkConst ``And.left) a b prf) a out
    clausifyAux xs (mkApp3 (mkConst ``And.right) a b prf) b out
    return
  -- `¬(a ∨ b)`, `¬∃ x, p x`, `¬(a → b)`, `¬¬a`, and `¬∀ x, p x` (not under binders)
  if let some p := ty.not? then
    let p := p.cleanupAnnotations
    if let .forallE n d b bi := p then
      if !b.hasLooseBVars then
        if ← isProp d then
          clausifyAux xs (mkApp3 (mkConst ``Pre.not_imp_left) d b prf) d out
          clausifyAux xs (mkApp3 (mkConst ``Pre.not_imp_right) d b prf) (mkNot b) out
          return
      else if xs.isEmpty && !(← isProp d) && !(← whnfR d).isSort then
        -- (an existential, destructured by `preprocess`: its witness becomes a constant)
        let u ← getLevel d
        let q := Expr.lam n d (mkNot b) bi
        let pf := mkApp3 (mkConst ``Pre.exists_not_of_not_forall [u]) d (.lam n d b bi) prf
        return ← out.modify (·.push (pf, mkApp2 (mkConst ``Exists [u]) d q))
    if let some a := p.not? then
      return ← clausifyAux xs (mkApp2 (mkConst ``Pre.of_not_not) a prf) a out
    if let some (a, b) := p.app2? ``Or then
      let pa ← withLocalDeclD `h a fun h => mkLambdaFVars #[h] (mkApp prf (mkApp3 (mkConst ``Or.inl) a b h))
      let pb ← withLocalDeclD `h b fun h => mkLambdaFVars #[h] (mkApp prf (mkApp3 (mkConst ``Or.inr) a b h))
      clausifyAux xs pa (mkNot a) out
      clausifyAux xs pb (mkNot b) out
      return
    if let some (u, α, q) ← valueExists? p then
      let n := match q with | .lam n .. => n | _ => `x
      withLocalDeclD n α fun x => do
        let body := (mkApp q x).headBeta
        withLocalDeclD `h body fun hx => do
          let pf := mkApp prf (mkApp4 (mkConst ``Exists.intro [u]) α q x hx)
          clausifyAux (xs.push x) (← mkLambdaFVars #[hx] pf) (mkNot body) out
      return
    return ← leaf
  -- a propositional `if`
  match ty.getAppFnArgs with
  | (``ite, #[α, c, inst, a, b]) =>
    if α.isProp then
      clausifyAux xs (mkAppN (mkConst ``Pre.ite_pos) #[c, inst, a, b, prf]) (← mkArrow c a) out
      clausifyAux xs (mkAppN (mkConst ``Pre.ite_neg) #[c, inst, a, b, prf]) (← mkArrow (mkNot c) b) out
      return
  | (``dite, #[α, c, inst, a, b]) =>
    if α.isProp then
      let ta ← withLocalDeclD `h c fun h => do mkForallFVars #[h] (mkApp a h).headBeta
      let tb ← withLocalDeclD `h (mkNot c) fun h => do mkForallFVars #[h] (mkApp b h).headBeta
      clausifyAux xs (mkAppN (mkConst ``Pre.dite_pos) #[c, inst, a, b, prf]) ta out
      clausifyAux xs (mkAppN (mkConst ``Pre.dite_neg) #[c, inst, a, b, prf]) tb out
      return
  | _ => pure ()
  -- binders
  if let .forallE n d b _ := ty then
    if ← isProp d then
      if b.hasLooseBVars then return ← leaf
      -- `(∃ x, p x) → b` ↦ `∀ x, p x → b`
      if let some (u, α, q) ← valueExists? d then
        let n := match q with | .lam n .. => n | _ => `x
        withLocalDeclD n α fun x => do
          let px := (mkApp q x).headBeta
          withLocalDeclD `h px fun hx => do
            let pf := mkApp prf (mkApp4 (mkConst ``Exists.intro [u]) α q x hx)
            clausifyAux (xs ++ #[x, hx]) pf b out
        return
      withLocalDeclD n d fun h => clausifyAux (xs.push h) (mkApp prf h) b out
      return
    -- a value binder (not a type: those are not translated as prenex facts)
    if ← isTypeUniverse d then return ← leaf
    if (← whnfR (← inferType d)).isSort && !(← isProp d) then
      withLocalDeclD n d fun x => clausifyAux (xs.push x) (mkApp prf x) (b.instantiate1 x) out
      return
  leaf

/-- The clauses of hypothesis `prf : ty`, or `none` if they are just `ty`. -/
def clausify (prf ty : Expr) : MetaM (Option (Array (Expr × Expr))) := do
  let out ← IO.mkRef #[]
  clausifyAux #[] prf ty out
  let cs ← out.get
  if cs.size > maxClauses then return none
  if let #[(_, t)] := cs then
    if t == ty then return none
  return some cs

/-- Clausify the hypotheses of `g` (`clausify`); each clausified hypothesis is replaced by its
clauses. -/
def clausifyHyps (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if ty.hasMVar || !(← isProp ty) then continue
    let some cs ← g.withContext (clausify d.toExpr ty) | continue
    let hs := cs.map fun (p, t) => ({ userName := d.userName, type := t, value := p } : Hypothesis)
    let (_, g') ← g.assertHypotheses hs
    g := (← g'.tryClear d.fvarId)
  return g

/-- Does `e` contain a quantifier over values (or an `∃`)? -/
private def quantified (e : Expr) : Bool := hasNestedQuant e

/-- At most this many goals from `splitGoal`. -/
def maxGoalLeaves : Nat := 16

/-- `intros`, then split a goal that is a propositional `if` or `∧` containing a quantifier
(see the module docstring), recursively, into at most `maxGoalLeaves` goals. -/
partial def splitGoal (g : MVarId) : MetaM (Array MVarId) := do
  let leaves ← IO.mkRef (1 : Nat)
  let rec go (g : MVarId) : MetaM (Array MVarId) := do
    let (_, g) ← g.intros
    let ty ← g.withContext do instantiateMVars (← g.getType)
    let ty := ty.cleanupAnnotations
    if ty.hasMVar || !quantified ty || (← leaves.get) ≥ maxGoalLeaves then return #[g]
    -- the two new goals' types and the proof of the goal from them (built directly: `apply`
    -- would re-synthesise the `Decidable` instance, which fails for a classical one)
    let split? : Option (MetaM (Expr × Expr × (Expr → Expr → Expr))) := match ty.getAppFnArgs with
      | (``ite, #[α, c, inst, a, b]) => if !α.isProp then none else some do
        return (← mkArrow c a, ← mkArrow (mkNot c) b,
          fun p q => mkAppN (mkConst ``Pre.ite_intro) #[c, inst, a, b, p, q])
      | (``dite, #[α, c, inst, a, b]) => if !α.isProp then none else some do
        let ta ← withLocalDeclD `h c fun h => do mkForallFVars #[h] (mkApp a h).headBeta
        let tb ← withLocalDeclD `h (mkNot c) fun h => do mkForallFVars #[h] (mkApp b h).headBeta
        return (ta, tb, fun p q => mkAppN (mkConst ``Pre.dite_intro) #[c, inst, a, b, p, q])
      | (``And, #[a, b]) => some do
        return (a, b, fun p q => mkApp4 (mkConst ``And.intro) a b p q)
      | _ => none
    let some mk := split? | return #[g]
    let (t1, t2, prf) ← g.withContext mk
    let g1 ← g.withContext do mkFreshExprSyntheticOpaqueMVar t1 (← g.getTag)
    let g2 ← g.withContext do mkFreshExprSyntheticOpaqueMVar t2 (← g.getTag)
    g.assign (prf g1 g2)
    leaves.modify (· + 1)
    return (← go g1.mvarId!) ++ (← go g2.mvarId!)
  go g

/-- The quantifiers over values of the proposition `e` (a hypothesis if `pos`) in negation normal
form: whether it has an existential (an `∃`, or a `∀` in a negative position) and whether it has a
universal one. Connectives up to `↔` (both polarities) are looked through. -/
partial def quantsNNF (e : Expr) (pos : Bool := true) : MetaM (Bool × Bool) := do
  let or2 (x y : Bool × Bool) : Bool × Bool := (x.1 || y.1, x.2 || y.2)
  match e.cleanupAnnotations with
  | .forallE n d b bi =>
    if !b.hasLooseBVars then
      if ← isProp d then return or2 (← quantsNNF d !pos) (← quantsNNF b pos)
      return (false, false)
    if (← whnfR d).isSort || (← isProp d) then return (false, false)
    let r ← withLocalDecl n bi d fun x => quantsNNF (b.instantiate1 x) pos
    return or2 r (!pos, pos)
  | e =>
    if e.isAppOfArity ``Exists 2 then
      let r ← match e.appArg! with
        | .lam n d b bi => withLocalDecl n bi d fun x => quantsNNF (b.instantiate1 x) pos
        | _ => pure (false, false)
      return or2 r (pos, !pos)
    if let some a := e.not? then return ← quantsNNF a !pos
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      return or2 (← quantsNNF e.appFn!.appArg! pos) (← quantsNNF e.appArg! pos)
    if e.isAppOfArity ``Iff 2 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      return or2 (or2 (← quantsNNF a pos) (← quantsNNF a !pos))
        (or2 (← quantsNNF b pos) (← quantsNNF b !pos))
    return (false, false)

/-- At most this many goals from `splitHyps` (for each goal of `splitGoal`). -/
def maxHypLeaves : Nat := 32

/-- A hypothesis `a ∨ b` or `¬(a ∧ b)` (not under binders) with both existential and universal
quantifiers in negation normal form (`quantsNNF`; existentials alone could be pulled out to the
top level, and become constants, without a split), and the split (`Pre.or_cases`, `Pre.not_and_cases`) as the two new goals'
types (over the target `t`) and a function building the proof of the goal from them. -/
private def findSplitHyp (g : MVarId) :
    MetaM (Option (FVarId × (Expr × Nat) × (Expr × Nat) × (Expr → Expr → Expr))) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar || !(← isProp t) then return none
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    if ty.hasMVar || !quantified ty then continue
    let ty := ty.cleanupAnnotations
    if let some (a, b) := ty.app2? ``Or then
      unless (← quantsNNF ty) == (true, true) do continue
      return some (d.fvarId, (← mkArrow a t, 1), (← mkArrow b t, 1),
        fun p q => mkAppN (mkConst ``Pre.or_cases) #[a, b, t, d.toExpr, p, q])
    if let some p := ty.not? then
      if let some (a, b) := p.cleanupAnnotations.and? then
        unless (← quantsNNF ty) == (true, true) do continue
        return some (d.fvarId, (← mkArrow (mkNot a) t, 1), (← mkArrow a (← mkArrow (mkNot b) t), 2),
          fun p q => mkAppN (mkConst ``Pre.not_and_cases) #[a, b, t, d.toExpr, p, q])
  return none

/-- Split the goal at hypotheses `a ∨ b` and `¬(a ∧ b)` with mixed quantifiers (`findSplitHyp`), the
dual of `splitGoal`'s split at a conjunction in the goal: SMT-LIB verification conditions are a
negated goal `¬(A₁ → … → ¬((¬∀ k, P k) ∨ ¬(…)))`, whose quantifiers sit inside a disjunction,
where the solver skolemises them internally and their instances cannot be replayed (and their
negation normal form, `Smgmt/Normalize.lean`, can be exponentially large). In each case, the
disjunct is clausified (`clausifyHyps`, via `pre`) and its existentials become constants.
`pre` (`preprocess`) is run on every goal first; at most `maxHypLeaves` goals. -/
partial def splitHyps (g : MVarId) (pre : MVarId → MetaM (Option MVarId)) : MetaM (Array MVarId) := do
  let leaves ← IO.mkRef (1 : Nat)
  let rec go (g : MVarId) : MetaM (Array MVarId) := do
    let some g ← pre g | return #[]
    if (← leaves.get) ≥ maxHypLeaves then return #[g]
    let some (h, (t1, n1), (t2, n2), prf) ← findSplitHyp g | return #[g]
    let (g1, g2) ← g.withContext do
      let g1 ← mkFreshExprSyntheticOpaqueMVar t1 (← g.getTag)
      let g2 ← mkFreshExprSyntheticOpaqueMVar t2 (← g.getTag)
      g.assign (prf g1 g2)
      return (g1.mvarId!, g2.mvarId!)
    leaves.modify (· + 1)
    let g1 ← (·.2) <$> g1.introNP n1
    let g2 ← (·.2) <$> g2.introNP n2
    let g1 ← g1.tryClear h
    let g2 ← g2.tryClear h
    return (← go g1) ++ (← go g2)
  go g

end Smgmt
