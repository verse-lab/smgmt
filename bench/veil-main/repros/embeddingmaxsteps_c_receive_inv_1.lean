import Smgmt

/-! Reconstruction fails on a small Bool/Nat goal (a `Prop` equation `(b = true) = (x ≠ y)` and
`if b = true then … else …`).

Veil main, VeilTest/Regression/EmbeddingMaxSteps.lean (`#check_invariants`, VC
`c_receive_inv_1`; also `c_receive_inv_6`, `c_receive_inv_7`; the test expects all VCs proved): lean-smt proves it;
smgmt: cvc5 `unsat` (core of 6 facts) in < 1 s, then the replay fails at every stage (WP and TR
form). Class: reconstruction (replay). Expected: proved.
Fixed (proved in < 0.1 s): from `p ≠ x` and `x ≠ c` the solver concludes `p = c` (`Bool` has two
values), `grind` does not split a `Bool` by itself; the replay now has a stage with the case
splits `t = true ∨ t = false` of the sides of such equations (`boolCaseHelpers`,
`Tests/VeilMainRecon.lean`).
(goal of Veil discharger `c_receive_inv_1_1_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem c_receive_inv_1_1_WP
  (value : Type) [value_dec_eq : DecidableEq value] (th_p_msgs : Nat → value) (th_p_tail : Nat) (st_p_bit : Bool) (st_p_next : Nat)
  (st_c_msgs : Nat → value) (st_c_tail : Nat) (st_c_bit : Bool) (st_p2c_value : Nat → value)
  (st_p2c_bit : Nat → Bool) (st_p2c_head st_p2c_tail : Nat) (st_c2p_bit : Nat → Bool)
  (st_c2p_head st_c2p_tail st_first_new : Nat) :
True →
    ((st_p_bit = st_c_bit → st_first_new ≤ st_c2p_tail) ∧
        (st_p_bit ≠ st_c_bit → st_first_new ≤ st_p2c_tail) ∧
          (∀ (N : Nat),
              st_p_bit = st_c_bit ∧ st_p2c_head ≤ N ∧ N < st_p2c_tail ∧ N ≥ OfNat.ofNat 0 →
                st_p2c_bit N = st_p_bit) ∧
            (∀ (N : Nat),
                st_p_bit = st_c_bit ∧
                    st_c2p_head ≤ N ∧ N < st_c2p_tail ∧ N < st_first_new ∧ N ≥ OfNat.ofNat 0 →
                  st_c2p_bit N ≠ st_p_bit) ∧
              (∀ (N : Nat),
                  st_p_bit = st_c_bit ∧
                      st_c2p_head ≤ N ∧ N < st_c2p_tail ∧ st_first_new ≤ N ∧ N ≥ OfNat.ofNat 0 →
                    st_c2p_bit N = st_p_bit) ∧
                (∀ (N : Nat),
                    st_p_bit ≠ st_c_bit ∧ st_c2p_head ≤ N ∧ N < st_c2p_tail ∧ N ≥ OfNat.ofNat 0 →
                      st_c2p_bit N ≠ st_p_bit) ∧
                  (∀ (N : Nat),
                      st_p_bit ≠ st_c_bit ∧
                          st_p2c_head ≤ N ∧ N < st_p2c_tail ∧ N < st_first_new ∧ N ≥ OfNat.ofNat 0 →
                        st_p2c_bit N ≠ st_p_bit) ∧
                    ∀ (N : Nat),
                      st_p_bit ≠ st_c_bit ∧
                          st_p2c_head ≤ N ∧ N < st_p2c_tail ∧ st_first_new ≤ N ∧ N ≥ OfNat.ofNat 0 →
                        st_p2c_bit N = st_p_bit) →
      ∀ [instNonempty : Nonempty value] (value_inhabited : value),
        st_p2c_head < st_p2c_tail →
          ∀ (b : Bool),
            (b = Bool.true) = (st_p2c_bit st_p2c_head ≠ st_c_bit) →
              (st_p_bit ≠ if b = Bool.true then st_p2c_bit st_p2c_head else st_c_bit) →
                (if b = Bool.true then st_c2p_tail else st_first_new) ≤ st_p2c_tail
 := by
  intros
  smt
