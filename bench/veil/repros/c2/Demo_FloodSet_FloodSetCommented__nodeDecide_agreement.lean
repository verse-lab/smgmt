import Smgmt
/-! Veil Demo_FloodSet_FloodSetCommented, VC nodeDecide_agreement: checkpoint-2 regression (bench/veil/c2_regress_vcs.txt).
(goal of Veil discharger `nodeDecide_agreement_0_WP`)
The original answer (40 ms) needs solver skolems; the speculative attempt on the normalised problem
needs ~1.8 s of solver time (2 s under load), and the original answer's replay fails. With the
speculative attempt capped at 2 s (`specMs`, a0c41cd) this failed in Veil; at least 4 s: 3 s. -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem nodeDecide_agreement_0_WP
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
                st_round = th_f + OfNat.ofNat 1 →
                  ¬st_crashed n = Bool.true →
                    (¬∃ (v : value), st_decision n v = Bool.true) →
                      ∀ (v : value),
                        st_W n v = Bool.true →
                          (∀ (v' : value), st_W n v' = Bool.true → val_ord_le v v') →
                            ∀ (n₁ n₂ : node) (v₁ v₂ : value),
                              (¬(n = n₁ ∧ v = v₁) → st_decision n₁ v₁ = Bool.true) ∧
                                  (¬(n = n₂ ∧ v = v₂) → st_decision n₂ v₂ = Bool.true) →
                                v₁ = v₂
 := by
  intros
  smt
