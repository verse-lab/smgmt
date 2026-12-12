import Smgmt
/-! Veil Examples/StellarConsensus/SCP.lean, VC change_ballot_inv_2 (WP), as handed to the solver step. lean-smt proves it. Ours with Veil's cvc5 options: unsat, reconstruction fails.
(goal of Veil discharger `change_ballot_inv_2_0_WP`) -/

set_option smt.timeout 20 in
theorem change_ballot_inv_2_0_WP
  (value : Type) [value_dec_eq : DecidableEq value] (node : Type)
  [node_dec_eq : DecidableEq node] (nset : Type) [nset_dec_eq : DecidableEq nset] (ballot : Type)
  [ballot_dec_eq : DecidableEq ballot] (n : node) (b : ballot)
  (st_voted_prepared st_accepted_prepared st_confirmed_prepared st_voted_committed
    st_accepted_committed st_confirmed_committed : node → ballot → value → Bool)
  (st_nomination_output : node → value → Bool) (st_started st_left_ballot : node → ballot → Bool)
  (st_received_vote_prepare st_received_accept_prepare st_received_vote_commit
    st_received_accept_commit : node → node → ballot → value → Bool) :
True →
    ∀ [instNonempty_1 : Nonempty value] [instNonempty_2 : Nonempty node]
      [instNonempty_3 : Nonempty nset] [instNonempty : Nonempty ballot] (value_inhabited : value)
      (node_inhabited : node) (nset_inhabited : nset) (ballot_inhabited : ballot)
      (tot_le : ballot → ballot → Prop),
      (∀ (x : ballot), tot_le x x) →
        (∀ (x y z : ballot), tot_le x y → tot_le y z → tot_le x z) →
          (∀ (x y : ballot), tot_le x y → tot_le y x → x = y) →
            (∀ (x y : ballot), tot_le x y ∨ tot_le y x) →
              ∀ (tot_lt : ballot → ballot → Prop),
                (∀ (x y : ballot), tot_lt x y ↔ tot_le x y ∧ x ≠ y) →
                  ∀ (tot_next : ballot → ballot → Prop),
                    (∀ (x y : ballot),
                        tot_next x y ↔ tot_lt x y ∧ ∀ (z : ballot), tot_lt x z → tot_le y z) →
                      ∀ (tot_zero : ballot),
                        (∀ (x : ballot), tot_le tot_zero x) →
                          ∀ (bg_well_behaved bg_intertwined bg_intact : node → Prop)
                            (bg_member : node → nset → Prop) (bg_is_quorum : nset → Prop)
                            (bg_blocks_slices : nset → node → Prop),
                            (∀ (n : node), bg_intact n → bg_intertwined n) →
                              (∀ (n : node), bg_intertwined n → bg_well_behaved n) →
                                (∀ (q1 q2 : nset),
                                    ((∃ (n1 : node),
                                          bg_intertwined n1 ∧ bg_is_quorum q1 ∧ bg_member n1 q1) ∧
                                        ∃ (n2 : node),
                                          bg_intertwined n2 ∧ bg_is_quorum q2 ∧ bg_member n2 q2) →
                                      ∃ (n3 : node),
                                        bg_well_behaved n3 ∧ bg_member n3 q1 ∧ bg_member n3 q2) →
                                  ((∀ (n1 n2 : node) (b1 b2 : ballot) (v1 v2 : value),
                                        bg_intertwined n1 ∧
                                            bg_intertwined n2 ∧
                                              st_confirmed_committed n1 b1 v1 = Bool.true ∧
                                                st_confirmed_committed n2 b2 v2 = Bool.true →
                                          v1 = v2) ∧
                                      (∀ (N : node) (B : ballot) (V : value),
                                          bg_well_behaved N ∧
                                              st_accepted_committed N B V = Bool.true →
                                            st_confirmed_prepared N B V = Bool.true) ∧
                                        (∀ (N : node) (B1 B2 : ballot) (V1 V2 : value),
                                            bg_well_behaved N ∧
                                                st_accepted_prepared N B2 V2 = Bool.true ∧
                                                  tot_lt B1 B2 ∧ V1 ≠ V2 →
                                              ¬st_accepted_committed N B1 V1 = Bool.true) ∧
                                          (∀ (B : ballot) (V : value),
                                              (∃ (N : node),
                                                  bg_intertwined N ∧
                                                    st_confirmed_committed N B V = Bool.true) →
                                                ∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    (∃ (N : node),
                                                        bg_intertwined N ∧ bg_member N Q) ∧
                                                      ∀ (N : node),
                                                        bg_well_behaved N ∧ bg_member N Q →
                                                          st_accepted_committed N B V = Bool.true) ∧
                                            (∀ (B : ballot) (V : value),
                                                (∃ (N : node),
                                                    bg_intertwined N ∧
                                                      st_confirmed_prepared N B V = Bool.true) →
                                                  ∃ (Q : nset),
                                                    bg_is_quorum Q ∧
                                                      (∃ (N : node),
                                                          bg_intertwined N ∧ bg_member N Q) ∧
                                                        ∀ (N : node),
                                                          bg_well_behaved N ∧ bg_member N Q →
                                                            st_accepted_prepared N B V =
                                                              Bool.true) ∧
                                              (∀ (N N2 : node) (B : ballot) (V : value),
                                                  bg_well_behaved N ∧
                                                      st_received_accept_commit N N2 B V =
                                                          Bool.true ∧
                                                        bg_well_behaved N2 →
                                                    st_accepted_committed N2 B V = Bool.true) ∧
                                                (∀ (N N2 : node) (B : ballot) (V : value),
                                                    bg_well_behaved N ∧
                                                        st_received_accept_prepare N N2 B V =
                                                            Bool.true ∧
                                                          bg_well_behaved N2 →
                                                      st_accepted_prepared N2 B V = Bool.true) ∧
                                                  ∀ (N : node) (B : ballot) (V1 V2 : value),
                                                    bg_well_behaved N ∧
                                                        st_accepted_prepared N B V1 = Bool.true ∧
                                                          st_accepted_prepared N B V2 = Bool.true →
                                                      V1 = V2) →
                                    ¬st_left_ballot n b = Bool.true →
                                      ¬st_started n b = Bool.true →
                                        ∀ (bmax : ballot) (vmax : value),
                                          ((∀ (B : ballot) (V : value),
                                                  tot_lt B b →
                                                    ¬st_confirmed_prepared n B V = Bool.true) ∧
                                                st_nomination_output n vmax = Bool.true ∨
                                              tot_lt bmax b ∧
                                                st_confirmed_prepared n bmax vmax = Bool.true ∧
                                                  ∀ (B : ballot) (V : value),
                                                    tot_lt B b →
                                                      st_confirmed_prepared n B V = Bool.true →
                                                        tot_le B bmax) →
                                            ∀ (B : ballot) (V : value),
                                              (∃ (N : node),
                                                  bg_intertwined N ∧
                                                    st_confirmed_committed N B V = Bool.true) →
                                                ∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    (∃ (N : node),
                                                        bg_intertwined N ∧ bg_member N Q) ∧
                                                      ∀ (N : node),
                                                        bg_well_behaved N ∧ bg_member N Q →
                                                          st_accepted_committed N B V = Bool.true
 := by
  intros
  smt
