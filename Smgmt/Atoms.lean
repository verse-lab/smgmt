module
public meta import Lean

public meta section
/-!
# Quantified subformulas as propositional atoms (a replay stage)

An instance of a fact can still contain quantifiers: `h P T N C : A → B → (∃ p, …) ∧ (∀ x, …) ∨ …`
(a distributed-protocol VC, where the instance *is* the goal), or `(∀ a, φ a) → p v` next to
a hypothesis `∀ a, φ a`. The solver's SAT layer treats such closed quantified subformulas as
propositional atoms, and the refutation may need nothing more than that. `grind`, however, does
not: it normalises the negated goal (`¬∃ p, …` ↦ `∀ p, ¬…`, `¬∀ x, …` skolemised) and turns
quantified hypotheses into E-matching theorems, so the hypothesis's copy of a subformula and the
goal's no longer meet, and its ground stage (`(ematch := 0)`) fails where `exact h …` works.

`smgmt_abstract_quantifiers` replaces every closed quantified subformula (`∀ x : α, …` over a
value type, `∃ x, …`) that occurs at a propositional position (below `¬`, `∧`, `∨`, `↔`,
implications) of the goal or of a hypothesis by a fresh propositional variable, alpha-equivalent
ones by the same one (a generalisation: the new goal implies the old one by instantiation). It
fails if no such subformula occurs strictly inside a hypothesis or the goal (then the ground
stage already sees the same problem).
-/
namespace Smgmt
open Lean Meta Elab Tactic

/-- A closed proposition quantified over a value (not over a proposition or a type). -/
private def isValueQuant (e : Expr) : MetaM Bool := do
  if e.hasLooseBVars then return false
  match e with
  | .forallE _ d b _ =>
    if !b.hasLooseBVars then return false
    return !(← isProp d) && !(← whnfR d).isSort
  | _ =>
    if e.isAppOfArity ``Exists 2 then
      let α := e.appFn!.appArg!
      return !(← isProp α) && !(← whnfR α).isSort
    return false

/-- The quantified atoms of the proposition `e` at propositional positions (`top`: `e` itself
counts). -/
private partial def collectAtoms (e : Expr) (top : Bool) (acc : Array Expr) (inner : Bool) :
    MetaM (Array Expr × Bool) := do
  let e := e.consumeMData
  if ← isValueQuant e then
    return (if acc.contains e then acc else acc.push e, inner || !top)
  match e with
  | .forallE _ d b _ =>
    if b.hasLooseBVars || !(← isProp d) then return (acc, inner)
    let (acc, inner) ← collectAtoms d false acc inner
    collectAtoms b false acc inner
  | _ =>
    if e.isAppOfArity ``Not 1 then collectAtoms e.appArg! false acc inner
    else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      let (acc, inner) ← collectAtoms e.appFn!.appArg! false acc inner
      collectAtoms e.appArg! false acc inner
    else return (acc, inner)

/-- `e` with the atoms `atoms[i]` at propositional positions replaced by `qs[i]`. -/
private partial def replaceAtoms (atoms qs : Array Expr) (e : Expr) : Expr :=
  let e' := e.consumeMData
  match atoms.findIdx? (· == e') with
  | some i => qs[i]!
  | none =>
    match e' with
    | .forallE n d b bi =>
      if b.hasLooseBVars then e else .forallE n (replaceAtoms atoms qs d) (replaceAtoms atoms qs b) bi
    | _ =>
      if e'.isAppOfArity ``Not 1 then mkNot (replaceAtoms atoms qs e'.appArg!)
      else if e'.isAppOfArity ``And 2 || e'.isAppOfArity ``Or 2 || e'.isAppOfArity ``Iff 2 then
        mkApp2 e'.appFn!.appFn! (replaceAtoms atoms qs e'.appFn!.appArg!) (replaceAtoms atoms qs e'.appArg!)
      else e

/-- `∀ x : α, ¬ Q x` (a closed proposition over a value type) ↦ `α` and `fun x => Q x`. -/
private def forallNot? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .forallE n d b bi := e.consumeMData | return none
  let b := b.consumeMData
  unless b.isAppOfArity ``Not 1 && !e.hasLooseBVars do return none
  unless ← isValueQuant e do return none
  return some (d, .lam n d b.appArg! bi)

/-- The hypotheses `h : ∀ x, ¬ Q x` of `g` (over a value type) as `h : ¬ ∃ x, Q x`
(`not_exists`): the same atom `∃ x, Q x` as in an instance `∃ x, Q x` of a fact. The negated
goal `¬ ∃ m, …` is a hypothesis `∀ m, ¬ …` after preprocessing; the solver's SAT layer (and our
SMT-side abstraction, `abstractSmtQuants`) identifies the two, `grind` with them as separate
atoms does not (a distributed-protocol VC: the goal is an
instance `h S` of `h : ∀ S, ∃ m, …`; `Tests/QuantifiedInstance.lean`). -/
private def forallNotAsNotExists (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let some (α, p) ← forallNot? (← instantiateMVars d.type) | continue
    let some g' ← g.withContext (try some <$> (do
        let ty := mkNot (← mkAppM ``Exists #[p])
        let pf ← mkAppM ``Iff.mpr #[← mkAppOptM ``not_exists #[α, p], d.toExpr]
        let (_, g') ← (← g.assert d.userName ty pf).intro1P
        pure ((← try some <$> g'.clear d.fvarId catch _ => pure none).getD g'))
      catch _ => pure none) | continue
    g := g'
  return g

/-- See the module docstring. Returns the new goal. -/
def abstractQuantifiedAtoms (g : MVarId) : MetaM MVarId := do
  let g ← forallNotAsNotExists g
  g.withContext do
    -- the Prop hypotheses (and the goal) that contain atoms
    let mut atoms : Array Expr := #[]
    let mut inner := false
    let mut hs : Array FVarId := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      let (as, inn) ← collectAtoms ty true #[] false
      if as.isEmpty then continue
      hs := hs.push d.fvarId
      inner := inner || inn
      for a in as do unless atoms.contains a do atoms := atoms.push a
    let (atoms', inner') ← collectAtoms (← instantiateMVars (← g.getType)) true atoms inner
    atoms := atoms'; inner := inner'
    unless inner do throwError "smgmt_abstract_quantifiers: no quantified subformula"
    let (rev, g) ← g.revert hs (preserveOrder := true)
    g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      let n := rev.size
      -- (the reverted hypotheses are the leading implications of `tgt`)
      let rec abstractPrefix (k : Nat) (qs : Array Expr) (e : Expr) : Expr :=
        match k, e with
        | k + 1, .forallE nm d b bi => .forallE nm (replaceAtoms atoms qs d) (abstractPrefix k qs b) bi
        | _, e => replaceAtoms atoms qs e
      let names := (List.range atoms.size).toArray.map fun i => Name.mkSimple s!"_smt_q{i}"
      let newTy ← withLocalDeclsDND (names.map (·, mkSort .zero)) fun qs =>
        mkForallFVars qs (abstractPrefix n qs tgt)
      let m ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
      let pf := mkAppN m atoms
      unless ← isDefEq (← inferType pf) tgt do throwError "smgmt_abstract_quantifiers: ill-typed"
      g.assign pf
      let (_, g') ← m.mvarId!.introNP (atoms.size + n)
      return g'

/-- The goal with the outermost closed subterms `t` with `p t` (in the goal and its propositional
hypotheses) generalised to fresh local variables, the same term to the same variable (a
generalisation: the new goal implies the old one by instantiation). For the witnesses
`Classical.epsilon …` of the solver's skolems: `grind` treats them as opaque terms anyway, and
without them the problem is ground for the solver-guided case splits (`groundSplit`). -/
def generalizeTerms (g : MVarId) (p : Expr → Bool) (name : String := "_smt_w") : MetaM MVarId := g.withContext do
  let collect (e : Expr) (acc : Array Expr) : Array Expr := Id.run do
    let mut acc := acc
    let mut stack := #[e]
    let mut visited : Std.HashSet Expr := {}
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if visited.contains x then continue
      visited := visited.insert x
      if !x.hasLooseBVars && p x then
        unless acc.contains x do acc := acc.push x
        continue
      match x with
      | .app f a => stack := stack.push a |>.push f
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push b |>.push t
      | .letE _ t v b _ => stack := stack.push b |>.push v |>.push t
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    return acc
  let mut hs : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    unless (collect ty #[]).isEmpty do hs := hs.push d.fvarId
  let (rev, g) ← g.revert hs (preserveOrder := true)
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let terms := collect tgt #[]
    if terms.isEmpty then
      let (_, g') ← g.introNP rev.size
      return g'
    let tys ← terms.mapM inferType
    let m : Std.HashMap Expr Nat := terms.foldl (fun m t => m.insert t m.size) {}
    let names := (List.range terms.size).toArray.map fun i => Name.mkSimple s!"{name}{i}"
    let newTy ← withLocalDeclsD (names.zip (tys.map fun t _ => pure t)) fun ws => do
      mkForallFVars ws (tgt.replace fun x => if x.hasLooseBVars then none else m[x]?.map (ws[·]!))
    let mv ← mkFreshExprSyntheticOpaqueMVar newTy (← g.getTag)
    let pf := mkAppN mv terms
    unless ← isDefEq (← inferType pf) tgt do throwError "generalizeTerms: ill-typed"
    g.assign pf
    let (_, g') ← mv.mvarId!.introNP (terms.size + rev.size)
    return g'

syntax (name := smgmtAbstractQuants) "smgmt_abstract_quantifiers" : tactic

@[tactic smgmtAbstractQuants] def evalAbstractQuants : Tactic := fun _ =>
  liftMetaTactic fun g => return [← abstractQuantifiedAtoms g]

end Smgmt
