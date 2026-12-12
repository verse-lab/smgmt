import Smgmt
import Tests.Foreign
/-! Range axioms of `Nat`-valued symbols in the ground problem of an answer's instances
(`groundRangeAxioms`, `Smgmt/Instances.lean`).

A protocol's VCs (1.5 s at 62ad2ac, 20-s budget since 66086cc) have an enumeration of 19 elements, more than `distinctNPairMax`: its `distinctN` gets the index
facts `distinctN xs → listIdx xs xᵢ = i`, with `Nat`-valued `listIdx` and so the range axiom
`∀ x, listIdx x ≥ 0`. That quantifier was also in the ground problem of the instances, on which
cvc5 (Veil's options, no `--finite-model-find`) answered `unknown` instead of `sat`: the answer was not passed on to the normalised
problem and was replayed by E-matching instead (10+ s on the VCs). The ground problem now gets the
axiom's instances at the applications of `listIdx` in it (equisatisfiable): `sat`, as with 16
elements (pairwise disequalities). -/

set_option linter.unusedVariables false

namespace SmgmtTests.GroundRange

open Smgmt

-- 1. the function: a range axiom of a symbol in no quantified assertion becomes ground instances
-- at its applications; it stays if a quantified assertion mentions the symbol, or if the symbol
-- is not uninterpreted (a datatype selector)
private def sx (s : String) : SExpr := match SExpr.parseAll s with
  | .ok #[e] => e
  | _ => .atom "?"

#guard groundRangeAxioms (.ofList ["f", "a", "b"])
    #[sx "(forall ((x0 S)) (>= (f x0) 0))", sx "(= a a)"]
    #[sx "(assert (! (and (= (f a) 1) (not (= (f b) (f a)))) :named H0))"] ==
  #[sx "(>= (f a) 0)", sx "(>= (f b) 0)", sx "(= a a)"]

#guard groundRangeAxioms (.ofList ["f", "a"])
    #[sx "(forall ((x0 S)) (>= (f x0) 0))"]
    #[sx "(assert (! (= (f a) 1) :named H0))", sx "(assert (forall ((y S)) (> (f y) 0)))"] ==
  #[sx "(forall ((x0 S)) (>= (f x0) 0))"]

#guard groundRangeAxioms (.ofList ["a"])
    #[sx "(forall ((x0 S)) (>= (f x0) 0))"] #[sx "(assert (! (= (f a) 1) :named H0))"] ==
  #[sx "(forall ((x0 S)) (>= (f x0) 0))"]

-- (no applications: no instances)
#guard groundRangeAxioms (.ofList ["f"]) #[sx "(forall ((x0 S)) (>= (f x0) 0))"] #[] == #[]

-- 2. the repro (Veil-free; Veil's solver options; split pipeline, without skolem mapping and
-- proof instances, so that the answer goes through the ground check, as the VCs' split problems
-- do): an enumeration of 17 elements. The ground check answered `unknown` (twice), and the goal
-- was replayed by E-matching; now `sat`, and the normalised problem proves it by ground `grind`.
class E17 (T : Type) where
  c0 : T
  c1 : T
  c2 : T
  c3 : T
  c4 : T
  c5 : T
  c6 : T
  c7 : T
  c8 : T
  c9 : T
  c10 : T
  c11 : T
  c12 : T
  c13 : T
  c14 : T
  c15 : T
  c16 : T
  distinct : distinctN [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]

/--
[smgmt] ground check of the instances: sat, core: []
-/
#guard_msgs (substring := true) in
set_option smt.solverArgs "--nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option trace.smgmt true in
set_option smt.pipeline "split" in
set_option smt.mapSkolems false in
set_option smt.proofInstances false in
example (T U : Type) [inst : E17 T] (pc : U → T) (R : U → U → Prop) (P : U → Prop) (a b : U)
    (h : ∀ x, (∀ y, R x y) ∨ P x) (hp : ¬ P a) (hpc : pc a = E17.c0) : R a b ∧ pc a ≠ E17.c1 := by
  have := inst.distinct
  smgmt

end SmgmtTests.GroundRange
