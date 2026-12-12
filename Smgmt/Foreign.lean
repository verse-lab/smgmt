module
public meta import Lean
public import Smgmt.ForeignDefs

public meta section
/-!
# Constants of other libraries, interpreted by name

Some libraries that are used together with `smt` state facts with their own definitions, which
the translator would otherwise treat as uninterpreted symbols (and the solver then cannot use the
facts). The library must not depend on them, so such constants are recognised **by name**, without
an import: the table `foreignDefs` gives, for an application of one of them, an *unfolding* — a
term built from constants the translator interprets — that must be **definitionally equal** to it.

The translator (`Smgmt.foreignApp?`) checks the unfolding with `isDefEq` (a constant of the same
name but another definition gives a different unfolding, which is then not used), translates the
application as an atom, and adds the proved fact `∀ bvs, app ↔ unfolding` (`Iff.rfl`, or `Eq` with
`rfl` for a non-proposition; `bvs` = the quantifier-bound variables of the application) to the
problem. The solver gets the unfolding through that fact, and the replay gets it like any other
fact: the kernel checks the definitional unfolding. Nothing about the foreign library is trusted.

Known constants:

* `distinctN` (lean-smt, `Smt/Reconstruct/Prop/Core.lean`, in the root namespace; also
  `Smt.distinctN`): `distinctN [x₁, …, xₙ]` (a list literal) is `andN (distinctPairs xs)`, the
  conjunction of the pairwise disequalities `xᵢ ≠ xⱼ` (i < j) in row-major order (`True` for fewer
  than two elements). Veil states the distinctness of an enumeration's elements with it
  (`enum stateT = {LISTEN, CLOSED, …}`: the class field `distinct : distinctN [LISTEN, CLOSED, …]`).
  The pairwise form is sent rather than SMT-LIB's `(distinct …)`: with finite model finding cvc5
  proved more of Veil's VCs with it (bench/veil, 36/37 vs. 29/37 trusted).
  A ground `distinctN xs` with more than `distinctNPairMax` elements (Veil's `enum` of 240
  elements: 28 680 pairs, whose unfolding exceeded the recursion depth) gets *index* facts
  instead, linear in the length (`distinctNIndexFacts?`): `distinctN xs → listIdx xs xᵢ = i` for
  a function `listIdx` (the position in `xs`), from which two elements differ by their indices.
  They are proved by a lemma about our copy `Smgmt.LeanSmt.distinctN` (`Smgmt/ForeignDefs.lean`),
  after checking that lean-smt's definition is definitionally equal to the copy; each proof is
  small (no unfolding of the list), and the replay uses only those in the unsat core.

To add one: a `ForeignDef` with the constant names and the unfolding (`Tests/Foreign.lean`). With
the library imported, a user can do the same with `@[smt_inline]` on an equation, or a handler.
-/
namespace Smgmt
open Lean Meta

/-- A constant of another library, recognised by name: `unfold? e` gives, for an application `e`
of it, a term definitionally equal to `e` (checked by the caller), or `none`. -/
structure ForeignDef where
  names : Array Name
  unfold? : Expr → MetaM (Option Expr)

/-- The pairwise disequalities of `xs`, in the order of lean-smt's `distinctPairs` (row-major),
as `andN` folds them: `True` (no pair), `p`, `p₁ ∧ p₂ ∧ …`. -/
def pairwiseNe (xs : List Expr) : MetaM Expr := do
  let xs := xs.toArray
  let mut ps : Array Expr := #[]
  for i in [0:xs.size] do
    for j in [i+1:xs.size] do
      ps := ps.push (← mkAppM ``Ne #[xs[i]!, xs[j]!])
  let some last := ps.back? | return mkConst ``True
  return ps.pop.foldr (fun p acc => mkAnd p acc) last

/-- lean-smt's `distinctN {α} xs` for a list literal `xs` (see the module comment). -/
def distinctNDef : ForeignDef where
  names := #[`distinctN, `Smt.distinctN]
  unfold? e := do
    unless e.getAppNumArgs == 2 do return none
    let some (_, xs) := e.appArg!.listLit? | return none
    some <$> pairwiseNe xs

/-- At most this many elements get the pairwise unfolding of `distinctN`; longer list literals
get the index facts (`distinctNIndexFacts?`). -/
def distinctNPairMax : Nat := 16

/-- For lean-smt's `distinctN xs` (`e`, a list literal `xs = [x₀, …, xₙ₋₁]`, `n >
distinctNPairMax`): the proved facts `distinctN xs → @listIdx α xs xᵢ = i` (`i < n`), or `none`
(not such an application, or lean-smt's `@distinctN α` is not definitionally equal to our copy
`Smgmt.LeanSmt.distinctN`: a constant of the same name with another definition). -/
def distinctNIndexFacts? (e : Expr) : MetaM (Option (Array Expr)) := do
  let .const c us := e.getAppFn | return none
  unless distinctNDef.names.contains c && e.getAppNumArgs == 2 do return none
  let α := e.getArg! 0
  let xsE := e.getArg! 1
  let some (_, xs) := xsE.listLit? | return none
  if xs.length ≤ distinctNPairMax then return none
  let D := mkApp (mkConst c us) α
  -- (without smart unfolding: the structurally recursive `andN`s are compared by their
  -- definitions, `List.brecOn x andN._f`; with it, neither side unfolds)
  let same ← withOptions (·.setBool `smartUnfolding false) do
    withNewMCtxDepth (isDefEq D (mkApp (mkConst ``Smgmt.LeanSmt.distinctN us) α))
  unless same do return none
  let len := mkApp2 (mkConst ``List.length us) α xsE
  -- `hD : D = Smgmt.LeanSmt.distinctN` as an auxiliary theorem, which the kernel checks (by
  -- `rfl`) when it is added: `Meta.check` (`instantiateFact`) would compare the two with smart
  -- unfolding and fail
  let S := mkApp (mkConst ``Smgmt.LeanSmt.distinctN us) α
  let hDTy ← mkEq D S
  let hDPf := mkApp2 (mkConst ``Eq.refl [← getLevel (← inferType D)]) (← inferType D) D
  let some hD ← (try some <$> mkAuxTheorem hDTy hDPf catch _ => pure none) | return none
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let mut facts := #[]
  for i in [0:xs.length] do
    let x := xs[i]!
    let iE := mkNatLit i
    -- `i < xs.length` from `Nat.ble (i + 1) xs.length = true` (evaluated by the kernel)
    let hi ← mkExpectedTypeHint
      (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (i + 1)) len refl)
      (← mkAppM ``LT.lt #[iE, len])
    let stmt := mkForall `_h .default e
      (← mkEq (mkApp3 (mkConst ``Smgmt.LeanSmt.listIdx us) α xsE x) iE)
    let prf := mkLambda `_h .default e
      (mkAppN (mkConst ``Smgmt.LeanSmt.listIdx_of_distinctN us) #[α, D, hD, xsE, mkBVar 0, iE, hi])
    facts := facts.push (← mkExpectedTypeHint prf stmt)
  return some facts

/-- The built-in table of foreign constants. -/
def foreignDefs : Array ForeignDef := #[distinctNDef]

/-- The foreign definition for the head constant `c`, if `c` is one (and declared). -/
def foreignDef? (c : Name) : Option ForeignDef :=
  foreignDefs.find? (·.names.contains c)

end Smgmt
