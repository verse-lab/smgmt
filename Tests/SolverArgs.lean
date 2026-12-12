import Smgmt
/-! `smt.solverArgs`: extra solver options (here cvc5's finite model finding) still give unsat
cores and instantiations, so the proof is reconstructed. -/

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
example {U : Type} (p : U → Prop) (a : U) (h : ∀ x, p x) : p a := by smt

set_option smt.solverArgs "--finite-model-find" in
example {U : Type} (r : U → U → Prop) (h₁ : ∀ x y, r x y → r y x) (a b : U) (h : r a b) :
    r b a := by smt

set_option smt.solverArgs "--finite-model-find" in
example (x y : Int) (h : x < y) : x + 1 ≤ y := by smt
