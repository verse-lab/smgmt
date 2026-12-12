import Smgmt
/-! Veil Examples/Tutorial/Ring.lean, VC send_no_bypass (WP), as handed to the solver step. lean-smt proves it. Ours (with or without Veil's cvc5 options): unsat, reconstruction fails.
(goal of Veil discharger `send_no_bypass_0_WP`) -/

set_option smt.timeout 20 in
theorem send_no_bypass_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (n next : node) (st_leader : node → Bool) (st_pending : node → node → Bool) :
True →
    ∀ [instNonempty : Nonempty node] (node_inhabited : node) (tot_le : node → node → Prop),
      (∀ (x : node), tot_le x x) →
        (∀ (x y z : node), tot_le x y → tot_le y z → tot_le x z) →
          (∀ (x y : node), tot_le x y → tot_le y x → x = y) →
            (∀ (x y : node), tot_le x y ∨ tot_le y x) →
              ∀ (btwn_btw : node → node → node → Prop),
                (∀ (x y z : node), btwn_btw x y z → btwn_btw y z x) →
                  (∀ (w x y z : node), btwn_btw w x y → btwn_btw w y z → btwn_btw w x z) →
                    (∀ (w x y : node), btwn_btw w x y → ¬btwn_btw w y x) →
                      (∀ (w x y : node), btwn_btw w x y ∨ btwn_btw w y x ∨ w = x ∨ w = y ∨ x = y) →
                        ((∀ (L1 L2 : node),
                              st_leader L1 = Bool.true ∧ st_leader L2 = Bool.true → L1 = L2) ∧
                            (∀ (L N : node), st_leader L = Bool.true → tot_le N L) ∧
                              (∀ (L N : node), st_pending L L = Bool.true → tot_le N L) ∧
                                ∀ (S D N : node),
                                  st_pending S D = Bool.true ∧ btwn_btw S N D → tot_le N S) →
                          ¬n = next →
                            (∀ (Z : node), ¬Z = n → ¬Z = next → btwn_btw n next Z) →
                              ∀ (S D N : node),
                                (¬(n = S ∧ next = D) → st_pending S D = Bool.true) ∧
                                    btwn_btw S N D →
                                  tot_le N S
 := by
  intros
  smt
