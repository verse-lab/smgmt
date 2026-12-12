import Smgmt
/-! `BitVec` literals are not distinguished (smgmt says `sat`).

Veil main, VeilTest/BitVectorCTI.lean (`relation foo : BitVec 1 → BitVec 1 → Bool`,
`after_init { foo R C := false; foo 0 1 := true }`): lean-smt proves `initializer_inv_0`
(`¬ foo 0 0`) and `initializer_inv_2` (`¬ (foo 0 0 ∧ foo 0 1)`); smgmt (WP and TR form):
"solver returned `sat`". Class: translation. Expected: every example proved. -/

example : (0 : BitVec 1) ≠ 1 := by smt

example (foo : BitVec 1 → BitVec 1 → Bool)
    (h : ∀ R C, foo R C = (R == 0 && C == 1)) : ¬ (foo 0 0 = true) := by
  smt

example (foo : BitVec 1 → BitVec 1 → Bool)
    (h : ∀ R C, foo R C = if R = 0 ∧ C = 1 then true else false) : ¬ (foo 0 0 = true) := by
  smt
