import Smgmt
/-! Veil Examples/Tutorial/FloodSet.lean, VC crash_crash_round_gap (WP), as handed to the solver step. lean-smt proves it. Ours: default cvc5 options -> unknown (timeout); with --finite-model-find: unsat, reconstruction fails (the needed instances contain solver skolems).
(goal of Veil discharger `crash_crash_round_gap_0_WP`) -/

set_option smt.timeout 20 in
theorem crash_crash_round_gap_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (n : node) (th_f st_round : Nat) (st_initialValue : node → value)
  (st_W st_decision : node → value → Bool) (st_crashed : node → Bool)
  (st_crashedInRound : node → Nat) (st_numCrashed : Nat) :
True →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty : Nonempty value] (node_inhabited : node)
      (value_inhabited : value) (val_ord_le : value → value → Prop),
      (∀ (x : value), val_ord_le x x) →
        (∀ (x y z : value), val_ord_le x y → val_ord_le y z → val_ord_le x z) →
          (∀ (x y : value), val_ord_le x y → val_ord_le y x → x = y) →
            (∀ (x y : value), val_ord_le x y ∨ val_ord_le y x) →
              (∀ (n₁ n₂ : node) (v₁ v₂ : value),
                    st_decision n₁ v₁ = Bool.true ∧ st_decision n₂ v₂ = Bool.true → v₁ = v₂) ∧
                  (∀ (n : node) (v : value),
                      st_decision n v = Bool.true → ∃ (m : node), st_initialValue m = v) ∧
                    (∀ (n : node) (v : value),
                        st_W n v = Bool.true → ∃ (m : node), st_initialValue m = v) ∧
                      (∀ (n : node) (v : value),
                          st_decision n v = Bool.true →
                            ∀ (v' : value), st_W n v' = Bool.true → val_ord_le v v') ∧
                        st_numCrashed ≤ th_f ∧
                          (st_numCrashed = OfNat.ofNat 0 ↔
                              ∀ (n : node), ¬st_crashed n = Bool.true) ∧
                            (∀ (n : node) (v : value),
                                st_decision n v = Bool.true ∧ st_crashed n = Bool.true →
                                  st_crashedInRound n ≥ th_f + OfNat.ofNat 1) ∧
                              (∀ (n : node) (v : value),
                                  st_decision n v = Bool.true → st_round ≥ th_f + OfNat.ofNat 1) ∧
                                (∀ (n : node), st_crashedInRound n ≤ st_round) ∧
                                  (∀ (n : node), st_W n (st_initialValue n) = Bool.true) ∧
                                    (∀ (n : node) (v : value),
                                        st_decision n v = Bool.true → st_W n v = Bool.true) ∧
                                      (∀ (n : node),
                                          ¬st_crashed n = Bool.true →
                                            st_crashedInRound n = OfNat.ofNat 0) ∧
                                        (st_numCrashed < st_round →
                                            ∃ (r : Nat),
                                              r < st_round ∧
                                                ∀ (n : node),
                                                  ¬st_crashed n = Bool.true ∨
                                                    st_crashedInRound n ≠ r) ∧
                                          (st_numCrashed = st_round →
                                              (∃ (r : Nat),
                                                  r < st_round ∧
                                                    ∀ (n : node),
                                                      ¬st_crashed n = Bool.true ∨
                                                        st_crashedInRound n ≠ r) ∨
                                                ∀ (n : node),
                                                  ¬st_crashed n = Bool.true ∨
                                                    st_crashedInRound n ≠ st_round) ∧
                                            ((∃ (r : Nat),
                                                r < st_round ∧
                                                  ∀ (n : node),
                                                    ¬st_crashed n = Bool.true ∨
                                                      st_crashedInRound n ≠ r) →
                                              ∀ (n₁ n₂ : node) (v : value),
                                                (¬st_crashed n₁ = Bool.true ∨
                                                      st_crashed n₁ = Bool.true ∧
                                                        st_crashedInRound n₁ = st_round) ∧
                                                    (¬st_crashed n₂ = Bool.true ∨
                                                      st_crashed n₂ = Bool.true ∧
                                                        st_crashedInRound n₂ = st_round) →
                                                  st_W n₁ v = st_W n₂ v) →
                st_numCrashed < th_f →
                  ¬st_crashed n = Bool.true →
                    st_numCrashed + OfNat.ofNat 1 < st_round →
                      ∃ (r : Nat),
                        r < st_round ∧
                          ∀ (n_1 : node),
                            ¬(¬n = n_1 → st_crashed n_1 = Bool.true) ∨
                              (if n = n_1 then st_round else st_crashedInRound n_1) ≠ r
 := by
  intros
  smt
