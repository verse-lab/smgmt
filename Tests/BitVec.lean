import Smgmt
/-! `BitVec w` (numeral width) as SMT-LIB bitvectors (`bvApp?`, `Smgmt/Translate.lean`).

`BitVec 1` was an abstract sort and its literals opaque constants without distinctness, so the
true `(0 : BitVec 1) ≠ 1` got `sat` (Veil main's VeilTest/BitVectorCTI.lean and
Regression/BitVecDestruct.lean; bench/veil-main/repros/bitvec_literals.lean). Now the sort is
`(_ BitVec w)`, literals are `(_ bvN w)`, and arithmetic, bitwise operations and comparisons are
native; `grind` replays literals, ring operations and orders, and solver instances at bitvector
constants (`#b01`) map back to Lean literals. -/

set_option linter.unusedVariables false
set_option smt.checkSorts true

namespace SmgmtTests.BitVec

-- 1. literals (the repro)
theorem lit : (0 : BitVec 1) ≠ 1 := by smt

theorem lit8 : (5#8 : BitVec 8) ≠ 6#8 := by smt

-- literals are taken modulo `2 ^ w`
theorem litMod : (256 : BitVec 8) = 0 := by smt

theorem foo_beq (foo : BitVec 1 → BitVec 1 → Bool)
    (h : ∀ R C, foo R C = (R == 0 && C == 1)) : ¬ (foo 0 0 = true) := by
  smt

theorem foo_ite (foo : BitVec 1 → BitVec 1 → Bool)
    (h : ∀ R C, foo R C = if R = 0 ∧ C = 1 then true else false) : ¬ (foo 0 0 = true) := by
  smt

-- 2. Veil's `BitVecDestruct` shapes: an update of a relation guarded by `r ≠ c`, a state field
theorem upd (foo foo' : BitVec 1 → BitVec 1 → Bool) (r c : BitVec 1) (hrc : r ≠ c)
    (inv : ∀ X, foo X X = false)
    (hupd : ∀ X Y, foo' X Y = if X = r ∧ Y = c then true else foo X Y) :
    ∀ X, foo' X X = false := by
  smt

theorem word (word word' v : BitVec 8) (hv : v ≠ 0#8) (h : word' = v) : word' ≠ 0#8 := by smt

-- 3. arithmetic and order (modular; unsigned `<`)
theorem add (x : BitVec 8) (h : x = 5) : x + 1 = 6 := by smt

theorem wrap (x : BitVec 8) (h : x = 255) : x + 1 = 0 := by smt

theorem lin (x y : BitVec 8) (h : x + y = 5) (h2 : y = 2) : x = 3 := by smt

theorem lt (x y : BitVec 8) (h : x < y) : ¬ y ≤ x := by smt

theorem quant (f : BitVec 4 → BitVec 4) (h : ∀ x, f x = x * 3) : f 6 = 2 := by smt

-- 4. still false goals are not proved (`sat`)
set_option smt.timeout 2 in
theorem notProved (x : BitVec 8) : True := by
  fail_if_success have : (1 : BitVec 1) = 0 := by smt
  fail_if_success have : x + 1 ≠ 0 := by smt
  trivial

end SmgmtTests.BitVec

/-! The SMT-LIB logic must include a theory whose SORT occurs, not only its operations: with only
an equality over `(_ BitVec 2)` (or a literal), smgmt declared `QF_UFNIA`, and cvc5 refused the
script ("… doesn't include THEORY_BV, but got a theory atom for that theory"). -/
example (x y z : BitVec 2) (h : x = y) (k : y = z) : x = z := by smt
example (x : BitVec 2) (h : x = 1) : x = 1 := by smt
example (x y : BitVec 8) (f : BitVec 8 → Int) (h : x = y) : f x = f y := by smt
