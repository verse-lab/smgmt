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

/-! Options that make the solver print to standard output before its answer (`--print-success`,
`--verbosity`) are not supported: the error says so and shows what was printed (it was
"solver returned `success`"). -/

/--
error: smt: the solver printed `success` before its answer: options of `smt.solverArgs` that print to standard output (such as `--print-success` or `--verbosity`) are not supported
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.solverArgs "--print-success" in
example (x y : Int) (h : x < y) : x + 1 ≤ y := by smt

/--
error: smt: the solver printed `success` before its answer: options of `smt.solverArgs` that print to standard output (such as `--print-success` or `--verbosity`) are not supported
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.solverArgs "--print-success --finite-model-find" in
example {U : Type} (p : U → Prop) (a : U) (h : ∀ x, p x) : p a := by smt

/--
error: smt: the solver printed `============================[ Search Statistics ]===========…` before its answer: options of `smt.solverArgs` that print to standard output (such as `--print-success` or `--verbosity`) are not supported
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.solverArgs "--verbosity=1" in
example {U : Type} (p : U → Prop) (a : U) (h : ∀ x, p x) : p a := by smt
