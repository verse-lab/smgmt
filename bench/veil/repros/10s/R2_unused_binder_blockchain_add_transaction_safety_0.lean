import Smgmt
/-! R2 (unused bound variables): Veil Ivy_Blockchain add_transaction_safety_0 (WP). cvc5 drops binders unused in a clause of the invariant (after normalisation splits it) and reports instances of the rewritten quantifier with fewer variables; reconstruct skips them (tuple size mismatch): 0 instances replayed. Minimal: minimal.lean (A). lean-smt proves it.
(goal of Veil discharger `add_transaction_safety_0_0_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem add_transaction_safety_0_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (block : Type)
  [block_dec_eq : DecidableEq block] (transaction : Type)
  [transaction_dec_eq : DecidableEq transaction] (time : Type) [time_dec_eq : DecidableEq time]
  (tr : transaction)
  (b : block) (th_leader : node → time → Bool) (th_transaction_time : transaction → time → Bool)
  (st_honest : node → Bool) (st_broadcastable : node → block → time → Bool)
  (st_broadcasted : node → Bool) (st_block_found st_block_confirmed : node → block → time → Bool)
  (st_transaction_in_block : transaction → block → Bool)
  (st_transaction_confirmed : transaction → node → Bool) :
((∀ (N1 : node) (T : time) (N2 : node),
        th_leader N1 T = Bool.true ∧ th_leader N2 T = Bool.true → N1 = N2) ∧
      (∀ (N : node) (T1 T2 : time),
          th_leader N T1 = Bool.true ∧ th_leader N T2 = Bool.true → T1 = T2) ∧
        ∀ (TR : transaction) (T1 T2 : time),
          th_transaction_time TR T1 = Bool.true ∧ th_transaction_time TR T2 = Bool.true → T1 = T2) →
    ∀ (N1 N2 : node) (B : block) (T : time) (TR : transaction) (N : node) (T2 T1 : time)
      [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty block]
      [instNonempty_3 : Nonempty transaction] [instNonempty : Nonempty time] (node_inhabited : node)
      (block_inhabited : block) (transaction_inhabited : transaction) (time_inhabited : time)
      (tot_le : time → time → Prop),
      (∀ (x : time), tot_le x x) →
        (∀ (x y z : time), tot_le x y → tot_le y z → tot_le x z) →
          (∀ (x y : time), tot_le x y → tot_le y x → x = y) →
            (∀ (x y : time), tot_le x y ∨ tot_le y x) →
              ((∀ (N1 N2 : node) (B : block) (T : time) (TR : transaction) (N : node)
                    (T2 T1 : time),
                    (st_honest N1 = Bool.true ∧ st_honest N2 = Bool.true →
                        st_block_confirmed N1 B T = Bool.true ∧
                            st_block_confirmed N2 B T = Bool.true ∨
                          ¬st_block_confirmed N1 B T = Bool.true ∧
                            ¬st_block_confirmed N2 B T = Bool.true) ∧
                      (st_honest N1 = Bool.true ∧ st_honest N2 = Bool.true →
                          st_transaction_confirmed TR N1 = Bool.true ∧
                              st_transaction_confirmed TR N2 = Bool.true ∨
                            ¬st_transaction_confirmed TR N1 = Bool.true ∧
                              ¬st_transaction_confirmed TR N2 = Bool.true) ∧
                        (st_honest N = Bool.true ∧
                            th_leader N T2 = Bool.true ∧
                              th_transaction_time TR T1 = Bool.true ∧
                                tot_le T1 T2 ∧
                                  st_broadcasted N = Bool.true ∧ st_honest N1 = Bool.true →
                          st_transaction_confirmed TR N1 = Bool.true)) ∧
                  (∀ (N1 : node) (B1 : block) (TI1 : time),
                      st_block_found N1 B1 TI1 = Bool.true ∨
                        ¬st_honest N1 = Bool.true ∨ ¬st_broadcastable N1 B1 TI1 = Bool.true) ∧
                    (∀ (N1 : node) (TI1 : time) (B1 : block),
                        th_leader N1 TI1 = Bool.true ∨
                          ¬st_honest N1 = Bool.true ∨ ¬st_broadcastable N1 B1 TI1 = Bool.true) ∧
                      (∀ (N1 : node) (TI1 : time) (B1 : block),
                          th_leader N1 TI1 = Bool.true ∨ ¬st_block_found N1 B1 TI1 = Bool.true) ∧
                        (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                            tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                              ¬st_honest N1 = Bool.true ∨
                                ¬st_broadcastable N1 B1 TI2 = Bool.true ∨
                                  ¬st_block_found N1 B1 TI1 = Bool.true) ∧
                          (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                              tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                ¬st_honest N1 = Bool.true ∨
                                  ¬st_broadcastable N1 B1 TI1 = Bool.true ∨
                                    ¬st_block_found N1 B1 TI2 = Bool.true) ∧
                            (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                  ¬st_honest N1 = Bool.true ∨
                                    ¬st_broadcastable N1 B1 TI1 = Bool.true ∨
                                      ¬st_broadcastable N1 B1 TI2 = Bool.true) ∧
                              (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                  tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                    ¬th_leader N1 TI2 = Bool.true ∨
                                      ¬st_honest N1 = Bool.true ∨
                                        ¬st_broadcastable N1 B1 TI1 = Bool.true) ∧
                                (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                    tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                      ¬th_leader N1 TI1 = Bool.true ∨
                                        ¬st_block_found N1 B1 TI2 = Bool.true) ∧
                                  (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                      tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                        ¬th_leader N1 TI2 = Bool.true ∨
                                          ¬st_block_found N1 B1 TI1 = Bool.true) ∧
                                    (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                        tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                          ¬st_block_found N1 B1 TI1 = Bool.true ∨
                                            ¬st_block_found N1 B1 TI2 = Bool.true) ∧
                                      (∀ (TI1 TI2 : time) (N1 : node) (B1 : block),
                                          tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                            ¬th_leader N1 TI1 = Bool.true ∨
                                              ¬st_honest N1 = Bool.true ∨
                                                ¬st_broadcastable N1 B1 TI2 = Bool.true) ∧
                                        (∀ (TI1 TI2 : time) (N1 : node),
                                            tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                              ¬th_leader N1 TI1 = Bool.true ∨
                                                ¬th_leader N1 TI2 = Bool.true) ∧
                                          ∀ (TI1 TI2 : time) (TR1 : transaction),
                                            tot_le TI1 TI2 ∧ TI1 ≠ TI2 →
                                              ¬th_transaction_time TR1 TI1 = Bool.true ∨
                                                ¬th_transaction_time TR1 TI2 = Bool.true) →
                (st_honest N1 = Bool.true ∧ st_honest N2 = Bool.true →
                    st_block_confirmed N1 B T = Bool.true ∧ st_block_confirmed N2 B T = Bool.true ∨
                      ¬st_block_confirmed N1 B T = Bool.true ∧
                        ¬st_block_confirmed N2 B T = Bool.true) ∧
                  (st_honest N1 = Bool.true ∧ st_honest N2 = Bool.true →
                      st_transaction_confirmed TR N1 = Bool.true ∧
                          st_transaction_confirmed TR N2 = Bool.true ∨
                        ¬st_transaction_confirmed TR N1 = Bool.true ∧
                          ¬st_transaction_confirmed TR N2 = Bool.true) ∧
                    (st_honest N = Bool.true ∧
                        th_leader N T2 = Bool.true ∧
                          th_transaction_time TR T1 = Bool.true ∧
                            tot_le T1 T2 ∧ st_broadcasted N = Bool.true ∧ st_honest N1 = Bool.true →
                      st_transaction_confirmed TR N1 = Bool.true)
 := by
  intros
  smt
