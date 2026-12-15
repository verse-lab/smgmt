module
public meta import Lean
public meta import Smgmt.Translate
public meta import Smgmt.Budget

public meta section
/-!
# Normalising quantified hypotheses (negation normal form, splitting, skolemisation)

The translator turns each fact into *one* prenex quantifier with a `:qid`, so that the solver's
instantiations map onto the fact's leading binders. Quantifiers *nested* inside a fact (an
invariant `(∀ x, P x) ∧ (∀ y, Q y)`, `(∃ n, P n) → C`, `∀ b, A b → ∃ q, B b q`, the negated goal
`∀ r, ¬(r < k ∧ ∀ n, P n r)`) have no `:qid`: the solver's instances of them cannot be replayed,
and existentials become solver skolems (`@quantifiers_skolemize_…`) which have no Lean
counterpart. Such hypotheses are therefore rewritten *in Lean*, by equivalences, before
translation:

1. negation normal form and miniscoping (`simp only` with `not_and`, `Classical.not_forall`,
   `exists_imp`, `forall_and`, `iff_iff_implies_and_implies`, a negated `↔`/`=` of propositions
   as clauses, `(a → b) → c` as `a ∧ ¬b ∨ c`, …),
2. splitting `∀ xs, A ∧ B` into `∀ xs, A` and `∀ xs, B`,
3. destructuring a top-level `∃`,
4. skolemisation: an existential `∃ y, p xs y` (with `Nonempty` range) is replaced by
   `p xs (f xs)` for a fresh local function `f`, obtained from `Classical.epsilon` and then
   made opaque (`cases` on `∃ f, ∀ xs, (∃ y, p xs y) ↔ p xs (f xs)`); for an existential that
   is not only positive (under an uninterpreted `F : Prop → Prop`), with the specification
   `∀ xs y, p xs y → p xs (f xs)` as a hypothesis (`skolemizeOne?`),
5. distributing `(a ∧ b) ∨ c` when `a ∧ b` contains a quantifier (only then: distributing every
   disjunction blows up the problem and slows down finite model finding).

The tactic does this in a second attempt, after the replay of the solver's answer to the original
problem failed (`evalSmtCore`); with `smt.normalizeFirst`, first if a hypothesis has an existential
under a universal quantifier (`hasExistsUnderForall`).

Every step is an equivalence proved in Lean, so the solver sees an equisatisfiable problem whose
quantifiers are all top-level and whose instances (now in terms of the skolem functions) map
back to Lean terms.
-/
namespace Smgmt
open Lean Meta

initialize registerTraceClass `smgmt.normalize

register_option smt.normalize : Bool := {
  defValue := true
  descr := "if the solver proves the goal but the replay fails: normalise hypotheses with \
    nested quantifiers (negation normal form, splitting of conjunctions, skolemisation of \
    existentials with local functions) and try again, so that every quantifier the solver \
    instantiates is a top-level one with a Lean counterpart"
}

namespace Norm

theorem or_forall_left {α : Sort u} {q : Prop} {p : α → Prop} :
    (q ∨ ∀ x, p x) ↔ ∀ x, q ∨ p x :=
  ⟨fun h x => h.elim .inl (fun h => .inr (h x)),
   fun h => (Classical.em q).elim .inl fun hq => .inr fun x => (h x).resolve_left hq⟩

theorem or_forall_right {α : Sort u} {q : Prop} {p : α → Prop} :
    ((∀ x, p x) ∨ q) ↔ ∀ x, p x ∨ q :=
  ⟨fun h x => h.elim (fun h => .inl (h x)) .inr,
   fun h => (Classical.em q).elim .inr fun hq => .inl fun x => (h x).resolve_right hq⟩

theorem and_or_right {a b c : Prop} : (a ∧ b) ∨ c ↔ (a ∨ c) ∧ (b ∨ c) :=
  ⟨fun h => h.elim (fun ⟨ha, hb⟩ => ⟨.inl ha, .inl hb⟩) (fun hc => ⟨.inr hc, .inr hc⟩),
   fun ⟨h1, h2⟩ => h1.elim (fun ha => h2.elim (fun hb => .inl ⟨ha, hb⟩) .inr) .inr⟩

/-- A `∀` in a premise is an existential (needs a nonempty domain). -/
theorem forall_imp_iff_exists_imp {α : Sort u} [Nonempty α] {p : α → Prop} {b : Prop} :
    ((∀ x, p x) → b) ↔ ∃ x, p x → b :=
  ⟨fun h => (Classical.em (∀ x, p x)).elim (fun hp => ⟨Classical.ofNonempty, fun _ => h hp⟩)
     fun hn => (Classical.not_forall.mp hn).elim fun x hx => ⟨x, fun hp => absurd hp hx⟩,
   fun ⟨x, hx⟩ hp => hx (hp x)⟩

theorem exists_iff_epsilon {α : Sort u} [Nonempty α] (p : α → Prop) :
    (∃ y, p y) ↔ p (Classical.epsilon p) :=
  ⟨Classical.epsilon_spec, fun h => ⟨_, h⟩⟩

/-- A negated equivalence in clausal form. (Through `iff_iff_implies_and_implies` and `not_and`
it would become `(a → b) → ¬(b → a)`, i.e. `(a ∧ ¬b) ∨ (b ∧ ¬a)`, whose distribution has two
tautological clauses.) -/
theorem not_iff_cnf {a b : Prop} : ¬(a ↔ b) ↔ (a ∨ b) ∧ (¬a ∨ ¬b) :=
  ⟨fun h => (Classical.em a).elim
     (fun ha => ⟨.inl ha, .inr fun hb => h ⟨fun _ => hb, fun _ => ha⟩⟩)
     (fun ha => (Classical.em b).elim
       (fun hb => ⟨.inr hb, .inl ha⟩)
       (fun hb => absurd ⟨fun ha' => absurd ha' ha, fun hb' => absurd hb' hb⟩ h)),
   fun ⟨h1, h2⟩ hab => h1.elim (fun ha => h2.elim (· ha) (· (hab.mp ha)))
     (fun hb => h2.elim (· (hab.mpr hb)) (· hb))⟩

theorem not_eq_prop_cnf {a b : Prop} : ¬(a = b) ↔ (a ∨ b) ∧ (¬a ∨ ¬b) :=
  (Iff.intro (fun h (hab : a ↔ b) => h (propext hab))
    (fun h (hab : a = b) => h (hab ▸ Iff.rfl))).trans not_iff_cnf

/-- An implication in a premise. Its consequent `b` occurs negatively: an `∃` in it is a `∀` of
the whole (`(a → ∃ x, p x) → c` is `∀ x, a ∧ ¬p x ∨ c`), which the implication form hides from
the other rules. -/
theorem imp_imp_left {a b c : Prop} : ((a → b) → c) ↔ (a ∧ ¬b) ∨ c :=
  ⟨fun h => (Classical.em c).elim .inr fun hc =>
     .inl ((Classical.em a).elim (fun ha => ⟨ha, fun hb => hc (h fun _ => hb)⟩)
       fun ha => absurd (h fun ha' => absurd ha' ha) hc),
   fun h hab => h.elim (fun ⟨ha, hnb⟩ => absurd (hab ha) hnb) id⟩

/-- A `∀` in the consequent of an implication (over a value type: for a proposition `α` this
would just swap premises). -/
theorem imp_forall {α : Type u} {a : Prop} {p : α → Prop} : (a → ∀ x, p x) ↔ ∀ x, a → p x :=
  ⟨fun h x ha => h ha x, fun h ha x => h x ha⟩

/-- The rewrite rules of step 1 (all equivalences). -/
def simpLemmas : List Name := [``not_and, ``not_or, ``Classical.not_not, ``Classical.not_forall,
  ``not_exists, ``Classical.not_imp, ``exists_imp, ``and_imp, ``or_imp, ``forall_and, ``imp_and,
  ``iff_iff_implies_and_implies, ``or_forall_left, ``or_forall_right, ``ne_eq, ``exists_prop,
  ``eq_iff_iff, ``forall_imp_iff_exists_imp, ``imp_imp_left, ``imp_forall]

/-- Rules applied before the subterms are simplified (`↓`): a negated `↔`/`=` of propositions
must be seen before `iff_iff_implies_and_implies` rewrites the equivalence. -/
def simpPreLemmas : List Name := [``not_iff_cnf, ``not_eq_prop_cnf]

end Norm

/-- Size of `e` as a DAG (shared subterms counted once). -/
def exprSize (e : Expr) : Nat := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut stack := #[e]
  let mut n := 0
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    n := n + 1
    match x with
    | .app f a => stack := stack.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return n

/-- A quantifier over values (`∃`, or a dependent `∀`) anywhere in `e`. -/
def hasNestedQuant (e : Expr) : Bool :=
  (e.find? fun x => x.isAppOfArity ``Exists 2 || (x.isForall && x.bindingBody!.hasLooseBVars)).isSome

/-- Does the proposition `e` — a hypothesis if `pos`, the goal (i.e. negated) otherwise — have
an existential in the scope of a universal quantifier (after negation normal form)? The solver
replaces it by a skolem *function*, whose instances (`@quantifiers_skolemize_…` terms) cannot be
replayed: then the original problem's replay is unlikely to succeed, and the normalised problem
(skolemised in Lean) is tried first. Only connectives up to `↔` are looked through; an `↔` counts
in both polarities. -/
partial def hasExistsUnderForall (e : Expr) (pos : Bool := true) (underForall : Bool := false) :
    Bool :=
  match e.consumeMData with
  | .forallE _ d b _ =>
    if !b.hasLooseBVar 0 then  -- implication
      hasExistsUnderForall d (!pos) underForall || hasExistsUnderForall b pos underForall
    else if d.isSort then hasExistsUnderForall b pos underForall  -- (over a type)
    else if pos then hasExistsUnderForall b true true
    else underForall || hasExistsUnderForall b false underForall  -- `¬∀` is an `∃`
  | e =>
    if e.isAppOfArity ``Exists 2 then
      match e.appArg! with
      | .lam _ _ b _ => if pos && underForall then true
          else hasExistsUnderForall b pos (underForall || !pos)
      | _ => false
    else if e.isAppOfArity ``Not 1 then hasExistsUnderForall e.appArg! (!pos) underForall
    else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      hasExistsUnderForall e.appFn!.appArg! pos underForall ||
        hasExistsUnderForall e.appArg! pos underForall
    else if e.isAppOfArity ``Iff 2 then
      let a := e.appFn!.appArg!
      let b := e.appArg!
      hasExistsUnderForall a pos underForall || hasExistsUnderForall a (!pos) underForall ||
        hasExistsUnderForall b pos underForall || hasExistsUnderForall b (!pos) underForall
    else false

/-- Does the hypothesis type `ty` have a quantifier that is not part of its leading
`∀`-telescope (so that its solver instances could not be replayed)? `false` for facts whose
telescope binds types or has dependent premises (those are not translated as prenex facts). -/
def needsNormalization (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  if ty.hasMVar then return false
  forallTelescope ty fun xs body => do
    let some (_, props) ← splitTelescope xs body | return false
    if hasNestedQuant body then return true
    props.anyM fun p => return hasNestedQuant (← inferType p)

/-- A proof of `Nonempty α`: an instance, or from a local variable of type `α`. -/
def nonemptyInst? (α : Expr) : MetaM (Option Expr) := do
  let u ← getLevel α
  if let some i ← (try synthInstance? (mkApp (mkConst ``Nonempty [u]) α) catch _ => pure none) then
    return some i
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type α then
      return some (mkApp2 (mkConst ``Nonempty.intro [u]) α d.toExpr)
  return none

/-- The value types bound by a quantifier in `e` (closed ones only). -/
private def quantDomains (e : Expr) : Array Expr := Id.run do
  let mut acc : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut stack := #[e]
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if seen.contains x then continue
    seen := seen.insert x
    let dom? := match x with
      | .forallE _ d b _ => if b.hasLooseBVars then some d else none
      | _ => if x.isAppOfArity ``Exists 2 then some x.appFn!.appArg! else none
    if let some d := dom? then
      if !d.hasLooseBVars && !acc.contains d then acc := acc.push d
    match x with
    | .app f a => stack := stack.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .mdata _ b => stack := stack.push b
    | _ => pure ()
  return acc

/-- Local instances `Nonempty α` for the quantified types `α` of the hypotheses `hs` that have
no `Nonempty` instance but a local of type `α` (see `normalizeHyps`). -/
def addNonemptyInsts (g : MVarId) (hs : Array FVarId) : MetaM (MVarId × Array FVarId) := do
  let mut g := g
  let mut added := #[]
  let mut done : Array Expr := #[]
  for h in hs do
    for α in quantDomains (← instantiateMVars (← g.withContext h.getType)) do
      if done.contains α then continue
      done := done.push α
      let r? ← g.withContext do
        if (← whnfR α).isSort || (← isProp' α) then return none
        let u ← getLevel α
        let ty := mkApp (mkConst ``Nonempty [u]) α
        if (← (try synthInstance? ty catch _ => pure none)).isSome then return none
        let some p ← nonemptyInst? α | return none
        return some (ty, p)
      let some (ty, p) := r? | continue
      let (i, g') ← g.note `_smt_nonempty p ty
      g := g'
      added := added.push i
  return (g, added)

/-- The first `∃ y : α, p y` subterm of `e` (not under a binder of `e`) with a nonempty value
type `α`, together with an instance `Nonempty α`. -/
private def findExists (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let cands := Id.run do
    let mut acc : Array Expr := #[]
    let mut stack := #[e]
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if x.hasLooseBVars then continue
      if x.isAppOfArity ``Exists 2 then acc := acc.push x
      match x with
      | .app f a => stack := stack.push a |>.push f
      | .mdata _ b => stack := stack.push b
      | .forallE _ t b _ => stack := stack.push b |>.push t
      | _ => pure ()
    return acc
  for x in cands do
    let α := x.appFn!.appArg!
    if (← whnfR α).isSort || (← isProp' α) then continue
    let some inst ← nonemptyInst? α | continue
    return some (x, inst)
  return none

/-- Split `h : ∀ xs, A ∧ B` into proofs of `∀ xs, A` and `∀ xs, B` (or `none`). -/
private def splitAnd? (h ty : Expr) : MetaM (Option ((Expr × Expr) × (Expr × Expr))) := do
  forallTelescope ty fun xs body => do
    let body ← whnfR body
    let some (a, b) := body.and? | return none
    let hb := mkAppN h xs
    let l ← mkLambdaFVars xs (mkApp3 (mkConst ``And.left) a b hb)
    let r ← mkLambdaFVars xs (mkApp3 (mkConst ``And.right) a b hb)
    return some ((l, ← mkForallFVars xs a), (r, ← mkForallFVars xs b))

/-- Are all occurrences of the loose bound variable `i` in the proposition `t` positive (`pos`)
through `∧`, `∨`, `¬`, `→`, and the bodies of `∀` and `∃`? `false` for an occurrence in any other
context: under `↔`, `=`, an uninterpreted function (`F : Prop → Prop`), `decide`, an `if`. -/
partial def bvarOnlyPositive (t : Expr) (i : Nat) (pos : Bool := true) : Bool :=
  if !t.hasLooseBVar i then true else
  match t with
  | .bvar _ => pos
  | .mdata _ b => bvarOnlyPositive b i pos
  | .forallE _ d b _ =>
    if b.hasLooseBVar 0 then !d.hasLooseBVar i && bvarOnlyPositive b (i + 1) pos
    else bvarOnlyPositive d i (!pos) && bvarOnlyPositive b (i + 1) pos
  | .app .. =>
    if t.isAppOfArity ``Not 1 then bvarOnlyPositive t.appArg! i (!pos)
    else if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 then
      bvarOnlyPositive t.appFn!.appArg! i pos && bvarOnlyPositive t.appArg! i pos
    else if t.isAppOfArity ``Exists 2 then
      match t.appArg! with
      | .lam _ d b _ =>
        !t.appFn!.appArg!.hasLooseBVar i && !d.hasLooseBVar i && bvarOnlyPositive b (i + 1) pos
      | _ => false
    else false
  | _ => false

/-- Skolemise one existential of hypothesis `h`: add a local function `f` and replace `h` by its
version with `∃ y, p xs y` replaced by `p xs (f xs)`. Returns the new goal and hypothesis, and
the skolem's specification `∀ xs y, p xs y → p xs (f xs)` if it was added.

If every occurrence of the existential is positive (`bvarOnlyPositive`: the usual case, after the
negation normal form), this is ordinary skolemisation, and the problem stays equisatisfiable
without more. Otherwise (`F (∃ n, Q n)` for an uninterpreted `F : Prop → Prop`, or under an `=`
of propositions) the skolem's specification is kept as a hypothesis (it follows from the
`ε`-definition): without it the link between the skolem and the existential is lost — the same
existential in another hypothesis or the negated goal gets another skolem, and `F (Q sk₁)`,
`¬F (Q sk₀)` is satisfiable. With it, `p xs (f xs)` is equivalent to `∃ y, p xs y` in every
model, so the normalised problem is equisatisfiable with the original one. -/
private def skolemizeOne? (g : MVarId) (h : FVarId) (idx : Nat) :
    MetaM (Option (MVarId × FVarId × Option FVarId)) := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  -- 1. find the existential `E` and build `∃ f, ∀ args, E ↔ p (f args)` with its proof; `E` is
  -- returned abstracted over the telescope `xs` of `h`, the arguments as positions in `xs`
  let r? ← forallTelescope ty fun xs body => do
    let some (_, props) ← splitTelescope xs body | return none
    let some (e, inst) ← findExists body | return none
    if props.any (fun p => e.containsFVar p.fvarId!) then return none
    let argIdx := (List.range xs.size).toArray.filter fun i => e.containsFVar xs[i]!.fvarId!
    let args := argIdx.map (xs[·]!)
    let α := e.appFn!.appArg!
    let p := e.appArg!
    if args.any (fun x => α.containsFVar x.fvarId!) then return none
    let u ← getLevel α
    let fTy ← mkForallFVars args α
    let eps ← mkLambdaFVars args (mkApp3 (mkConst ``Classical.epsilon [u]) α inst p)
    let prfEps ← mkLambdaFVars args (mkApp3 (mkConst ``Norm.exists_iff_epsilon [u]) α inst p)
    let motive ← withLocalDeclD (Name.mkSimple s!"sk{idx}") fTy fun f => do
      mkLambdaFVars #[f] (← mkForallFVars args (mkIff e (mkApp p (mkAppN f args)).headBeta))
    let v ← getLevel fTy
    let exTy := mkApp2 (mkConst ``Exists [v]) fTy motive
    let exPrf := mkApp4 (mkConst ``Exists.intro [v]) fTy motive eps prfEps
    return some (exTy, exPrf, ← mkLambdaFVars xs e, argIdx)
  let some (exTy, exPrf, eAbs, argIdx) := r? | return none
  -- 2. obtain an opaque `f` and `hf`
  let (hex, g) ← g.note (Name.mkSimple s!"_smt_skex_{idx}") exPrf exTy
  let sgs ← try g.cases hex #[{ varNames := [Name.mkSimple s!"sk{idx}", Name.mkSimple s!"_smt_skdef_{idx}"] }]
    catch _ => return none
  let #[sg] := sgs | return none
  let g := sg.mvarId
  let #[_, hf] := sg.fields | return none
  -- 3. rewrite `h` with `hf`: `h' := fun xs => Eq.mp (congrArg motive (propext (hf args))) (h xs)`
  g.withContext do
    let ty ← instantiateMVars (← h.getType)
    let r? ← forallTelescope ty fun xs body => do
      let e := eAbs.beta xs
      let args := argIdx.map (xs[·]!)
      let hfa := mkAppN hf args
      let some (_, rhs) := (← instantiateMVars (← inferType hfa)).iff? | return none
      let bodyAbs ← kabstract body e
      unless bodyAbs.hasLooseBVars do return none
      let motive := Expr.lam `X (mkSort .zero) bodyAbs .default
      let eq := mkApp3 (mkConst ``propext) e rhs hfa
      let pf := mkApp4 (mkConst ``Eq.mp [.zero]) body (motive.beta #[rhs])
        (mkApp6 (mkConst ``congrArg [.succ .zero, .succ .zero]) (mkSort .zero) (mkSort .zero) e rhs motive eq)
        (mkAppN (mkFVar h) xs)
      let ty' ← mkForallFVars xs (motive.beta #[rhs])
      return some (← mkLambdaFVars xs pf, ty', !bvarOnlyPositive bodyAbs 0)
    let some (pf, ty', needSpec) := r? | return none
    let (h', g) ← g.note (← h.getUserName) pf ty'
    let g ← g.tryClear h
    -- the specification `∀ args y, p args y → p args (f args)`, from `hf : ∀ args, (∃ y, p args y)
    -- ↔ p args (f args)` (see above)
    let (spec?, g) ← if !needSpec then pure (none, g) else g.withContext do
      let hfTy ← instantiateMVars (← inferType hf)
      let r? ← forallTelescope hfTy fun as iff => do
        let some (lhs, rhs) := iff.iff? | return none
        let .app (.app (.const ``Exists [u]) α) p := lhs | return none
        withLocalDeclD `y α fun y => do
          let py := (mkApp p y).headBeta
          withLocalDeclD `hy py fun hy => do
            let ex := mkApp4 (mkConst ``Exists.intro [u]) α p y hy
            let pf := mkApp4 (mkConst ``Iff.mp) lhs rhs (mkAppN hf as) ex
            return some (← mkLambdaFVars (as ++ #[y, hy]) pf, ← mkForallFVars (as ++ #[y, hy]) rhs)
      let some (pf, ty) := r? | return (none, g)
      let (spec, g) ← g.note (Name.mkSimple s!"_smt_skspec_{idx}") pf ty
      return (some spec, g)
    let g ← g.tryClear hf.fvarId!
    return some (g, h', spec?)

/-- A disjunction `(a ∧ b) ∨ c` / `c ∨ (a ∧ b)` in `e` (not under a binder of `e`) whose
conjunction contains a quantifier, with its distributed form and a proof of the equivalence.
(Distributing every `∨` over `∧` blows up the problem and slows down finite model finding, so
only these are distributed.) -/
private def findDistrib (e : Expr) : Option (Expr × Expr × Expr) := Id.run do
  let mut stack := #[e]
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if x.hasLooseBVars then continue
    if let some (l, r) := x.app2? ``Or then
      if let some (a, b) := l.and? then
        if hasNestedQuant l then
          return some (x, Lean.mkAnd (Lean.mkOr a r) (Lean.mkOr b r), mkApp3 (mkConst ``Norm.and_or_right) a b r)
      if let some (b, c) := r.and? then
        if hasNestedQuant r then
          return some (x, Lean.mkAnd (Lean.mkOr l b) (Lean.mkOr l c), mkApp3 (mkConst ``or_and_left) l b c)
    match x with
    | .app f a => stack := stack.push a |>.push f
    | .mdata _ b => stack := stack.push b
    | .forallE _ t b _ => stack := stack.push b |>.push t
    | _ => pure ()
  return none

/-- Distribute one disjunction of hypothesis `h` (see `findDistrib`). -/
private def distributeOne? (g : MVarId) (h : FVarId) : MetaM (Option (MVarId × FVarId)) :=
  g.withContext do
    let ty ← instantiateMVars (← h.getType)
    let r? ← forallTelescope ty fun xs body => do
      let some (e, rhs, prf) := findDistrib body | return none
      let bodyAbs ← kabstract body e
      unless bodyAbs.hasLooseBVars do return none
      let motive := Expr.lam `X (mkSort .zero) bodyAbs .default
      let eq := mkApp3 (mkConst ``propext) e rhs prf
      let pf := mkApp4 (mkConst ``Eq.mp [.zero]) body (motive.beta #[rhs])
        (mkApp6 (mkConst ``congrArg [.succ .zero, .succ .zero]) (mkSort .zero) (mkSort .zero) e rhs motive eq)
        (mkAppN (mkFVar h) xs)
      return some (← mkLambdaFVars xs pf, ← mkForallFVars xs (motive.beta #[rhs]))
    let some (pf, ty') := r? | return none
    let (h', g) ← g.note (← h.getUserName) pf ty'
    return some (← g.tryClear h, h')

/-- Simplification context of step 1. -/
private def normSimpContext : MetaM Simp.Context := do
  let mut thms : SimpTheorems := {}
  for n in Norm.simpLemmas do
    -- `¬(a → b)` must become `a ∧ ¬b`, not (by `Classical.not_forall`) `∃ _ : a, ¬b`
    -- (`imp_forall` last: `(∀ n, p n) → ∀ y, q y` must become `∃ n, …` before `∀ y` is pulled
    -- out, or the skolem function of `n` would depend on `y` too)
    thms ← thms.addConst n (prio := if n == ``Classical.not_imp || n == ``exists_prop then 2000
      else if n == ``Norm.imp_forall then 500 else 1000)
  for n in Norm.simpPreLemmas do
    thms ← thms.addConst n (post := false)
  let config : Simp.Config := {}
  let config := { config with zeta := false, proj := false, iota := false, decide := false }
  let config := { config with arith := false, autoUnfold := false, dsimp := false }
  let config := { config with failIfUnchanged := false, maxSteps := 20000 }
  Simp.mkContext (config := config)
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

/-- Overall wall-clock budget (ms) of `normalizeHyps`. -/
def normalizeBudgetMs : Nat := 2000
/-- Wall-clock budget (ms) for normalising one hypothesis. The normal form of a hypothesis that
blows up (an `↔` between formulas with quantifiers: clauses of clauses) is not reached within
`normalizeBudgetMs` either, and such a hypothesis is kept as it is: 0.5 s instead of 2 s wasted
(Veil's FloodSet VCs; successful normalisations of a hypothesis take < 0.2 s there). -/
def normalizeHypMs : Nat := 500
/-- Heartbeat budget (in thousands) for normalising one hypothesis. -/
def normalizeHeartbeats : Nat := 20000

/--
Normalise hypothesis `h0` of `g` (and the hypotheses it is split into, see the module docstring).
Returns `none` if this closed the goal (a hypothesis simplified to `False`), otherwise the new goal
and whether the result is *complete*: no resulting hypothesis has a nested quantifier left (e.g.
a `∀` in a premise over a type without a `Nonempty` instance).
-/
partial def normalizeHyp (ctx : Simp.Context) (g : MVarId) (h0 : FVarId) (skolems : IO.Ref Nat)
    (deadline : Nat) (maxSteps : Nat := 256) : MetaM (Option (MVarId × Bool)) := do
  let mut g := g
  -- (hypothesis, already in simp normal form: the parts of a split one are)
  let mut todo := #[(h0, false)]
  let mut steps := 0
  let mut complete := true
  while !todo.isEmpty do
    if steps ≥ maxSteps || (← IO.monoMsNow) ≥ deadline then
      trace[smgmt.normalize] "step limit reached"
      return some (g, false)
    steps := steps + 1
    let (h, simped) := todo.back!
    todo := todo.pop
    let ty ← g.withContext do instantiateMVars (← h.getType)
    unless ← g.withContext (needsNormalization ty) do continue
    -- 1. negation normal form, miniscoping (not again for the parts of a conjunction in normal
    -- form: simplifying the rest of a conjunction of `n` parts at each split costs `n²`)
    let h ← if simped then pure h else
      let (r, _) ← g.withContext do
        try simpGoal g ctx (simplifyTarget := false) (fvarIdsToSimp := #[h])
        catch ex => do
          trace[smgmt.normalize] "simp failed: {ex.toMessageData}"
          pure (some (#[h], g), {})
      let some (fvs, g') := r | return none
      if let some h' := fvs[0]? then
        let ty' ← g'.withContext do instantiateMVars (← h'.getType)
        if exprSize ty' > 4 * exprSize ty + 2000 then
          trace[smgmt.normalize] "normal form too large"
          return some (g, false)
      g := g'
      -- (`simpGoal` returns only the hypotheses it replaced; a simplified-away one is `True`)
      match fvs[0]? with
      | some h' => pure h'
      | none => do
        if (← g.withContext do return (← getLCtx).contains h) then pure h else continue
    let ty ← g.withContext do instantiateMVars (← h.getType)
    trace[smgmt.normalize] "{mkFVar h} : {ty}"
    -- 2. split conjunctions
    let sp ← g.withContext do splitAnd? (mkFVar h) ty
    if let some ((pl, tl), (pr, tr)) := sp then
      let n ← g.withContext h.getUserName
      let (hl, g1) ← g.note n pl tl
      let (hr, g2) ← g1.note n pr tr
      g ← g2.tryClear h
      todo := todo.push (hr, true) |>.push (hl, true)
      continue
    unless ← g.withContext (needsNormalization ty) do continue
    -- 3. a top-level existential: destructure it (the witness becomes a local constant)
    if ty.isAppOfArity ``Exists 2 then
      let α := ty.appFn!.appArg!
      let isVal ← g.withContext do return !(← whnfR α).isSort && !(← isProp' α)
      if isVal then
        if let some #[sg] ← (try some <$> g.cases h catch _ => pure none) then
          if let some hw := sg.fields.back? then
            g := sg.mvarId
            todo := todo.push (hw.fvarId!, false)
            continue
    -- 4. skolemise an existential
    let k ← skolems.get
    if k < 64 then
      if let some (g', h', spec?) ← skolemizeOne? g h k then
        skolems.set (k + 1)
        g := g'
        todo := todo.push (h', false)
        -- (the specification, if `p` has quantifiers of its own)
        if let some spec := spec? then todo := todo.push (spec, false)
        continue
    -- 5. distribute a disjunction over a conjunction with a quantifier
    if let some (g', h') ← distributeOne? g h then
      g := g'
      todo := todo.push (h', false)
      continue
    trace[smgmt.normalize] "cannot normalise {mkFVar h}"
    complete := false
  return some (g, complete)

/--
Normalise the hypotheses of `g` with nested quantifiers (`normalizeHyp`). A hypothesis whose
normal form would still contain nested quantifiers is left as it is (the solver and `grind`'s
E-matching handle the original better than a half-normalised version). With `only`, just that
hypothesis; then the result says whether it was normalised. Returns `none` if this closed the goal.
-/
def normalizeHyps (g : MVarId) (only : Option FVarId := none) (budgetMs : Nat := normalizeBudgetMs) :
    MetaM (Option (MVarId × Bool)) := do
  let cands : Array FVarId ← g.withContext do
    let mut acc := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      if only.any (· != d.fvarId) then continue
      if !(← isProp d.type) then continue
      if ← needsNormalization d.type then acc := acc.push d.fvarId
    return acc
  if cands.isEmpty then return some (g, false)
  let ctx ← normSimpContext
  let skolems ← IO.mkRef 0
  -- the quantified types that are nonempty only because of a local (Veil's
  -- `acceptor_inhabited : acceptor`) get a local instance `Nonempty α` for the normalisation:
  -- `simp` synthesises the instance argument of `forall_imp_iff_exists_imp` (a `∀` in a premise)
  -- and finds local instances, but not locals of type `α` (removed again at the end)
  let (g, insts) ← g.withContext (addNonemptyInsts g cands)
  let mut g := g
  let mut any := false
  -- normalisation is a heuristic: it is bounded in time (overall) and heartbeats (per
  -- hypothesis, not charged to the declaration: `withIsolatedHeartbeats`), and any failure (also
  -- "maximum recursion depth") keeps the hypothesis as it is
  let deadline := (← IO.monoMsNow) + min budgetMs normalizeBudgetMs
  for h in cands do
    if (← IO.monoMsNow) ≥ deadline then
      trace[smgmt.normalize] "time budget exhausted"
      break
    let saved ← saveState
    let k0 ← skolems.get
    let r ← tryCatchRuntimeEx
      (withIsolatedHeartbeats <| withTheReader Core.Context
        (fun c => { c with maxHeartbeats := normalizeHeartbeats * 1000 }) <|
        (some <$> normalizeHyp ctx g h skolems (min deadline ((← IO.monoMsNow) + normalizeHypMs))))
      fun ex => do
        trace[smgmt.normalize] "failed: {ex.toMessageData}"
        pure none
    match r with
    | some none => return none
    | some (some (g', true)) => g := g'; any := true
    | _ =>
      trace[smgmt.normalize] "could not normalise completely: keeping {mkFVar h}"
      saved.restore
      skolems.set k0
  for i in insts.reverse do g ← g.tryClear i
  return some (g, any)

end Smgmt
