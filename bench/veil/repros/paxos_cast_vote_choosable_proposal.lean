import Smgmt
/-! Veil Examples/Ivy (PaxosEPR / VerticalPaxosFirstOrder), VC cast_vote_choosable_proposal (WP). lean-smt proves it; ours: unsat, reconstruction fails.
(goal of Veil discharger `cast_vote_choosable_proposal_0_WP`) -/

set_option smt.timeout 20 in
theorem cast_vote_choosable_proposal_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (quorum : Type) [quorum_dec_eq : DecidableEq quorum]
  (round : Type) [round_dec_eq : DecidableEq round] (n : node) (v : value)
  (r : round) (th_member : node → quorum → Bool) (st_none : round) (st_one_a : round → Bool)
  (st_one_b_max_vote : node → round → round → value → Bool)
  (st_one_b st_left_rnd : node → round → Bool) (st_proposal : round → value → Bool)
  (st_vote st_decision : node → round → value → Bool) :
(∀ (Q1 Q2 : quorum), ∃ (N : node), th_member N Q1 = Bool.true ∧ th_member N Q2 = Bool.true) →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty value]
      [instNonempty_3 : Nonempty quorum] [instNonempty : Nonempty round] (node_inhabited : node)
      (value_inhabited : value) (quorum_inhabited : quorum) (round_inhabited : round)
      (tot_le : round → round → Prop),
      (∀ (x : round), tot_le x x) →
        (∀ (x y z : round), tot_le x y → tot_le y z → tot_le x z) →
          (∀ (x y : round), tot_le x y → tot_le y x → x = y) →
            (∀ (x y : round), tot_le x y ∨ tot_le y x) →
              ((∀ (N1 : node) (R1 : round) (V1 : value) (N2 : node) (R2 : round) (V2 : value),
                    st_decision N1 R1 V1 = Bool.true ∧ st_decision N2 R2 V2 = Bool.true → V1 = V2) ∧
                  (∀ (R : round) (V1 V2 : value),
                      st_proposal R V1 = Bool.true ∧ st_proposal R V2 = Bool.true → V1 = V2) ∧
                    (∀ (N : node) (R : round) (V : value),
                        st_vote N R V = Bool.true → st_proposal R V = Bool.true) ∧
                      (∀ (R : round) (V : value),
                          (∃ (n : node), st_decision n R V = Bool.true) →
                            ∃ (q : quorum),
                              ∀ (N : node), th_member N q = Bool.true → st_vote N R V = Bool.true) ∧
                        (∀ (N : node) (V : value), ¬st_vote N st_none V = Bool.true) ∧
                          (∀ (R1 R2 : round) (V1 V2 : value) (Q : quorum),
                              ¬tot_le R2 R1 ∧ st_proposal R2 V2 = Bool.true ∧ V1 ≠ V2 →
                                ∃ (n : node),
                                  th_member n Q = Bool.true ∧
                                    st_left_rnd n R1 = Bool.true ∧ ¬st_vote n R1 V1 = Bool.true) ∧
                            ∀ (N : node) (R2 R1 : round),
                              st_one_b N R2 = Bool.true ∧ ¬tot_le R2 R1 →
                                st_left_rnd N R1 = Bool.true) →
                ¬r = st_none →
                  ¬st_left_rnd n r = Bool.true →
                    st_proposal r v = Bool.true →
                      ∀ (R1 R2 : round) (V1 V2 : value) (Q : quorum),
                        ¬tot_le R2 R1 ∧ st_proposal R2 V2 = Bool.true ∧ V1 ≠ V2 →
                          ∃ (n_1 : node),
                            th_member n_1 Q = Bool.true ∧
                              st_left_rnd n_1 R1 = Bool.true ∧
                                ¬(¬(n = n_1 ∧ r = R1 ∧ v = V1) → st_vote n_1 R1 V1 = Bool.true)
 := by
  intros
  smt
