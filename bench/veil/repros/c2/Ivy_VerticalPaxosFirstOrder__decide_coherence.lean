import Smgmt
/-! Veil Ivy_VerticalPaxosFirstOrder, VC decide_coherence: checkpoint-2 regression (bench/veil/c2_regress_vcs.txt).
(goal of Veil discharger `decide_coherence_0_WP`)
Master 2f01b30: `smt.trust` too times out: the default lemma library's `perm_of_count_countDiff`
shared `Nonempty` with the problem and pulled ~30 list facts in (d88df38); fixed by
`inhabitationClasses` (Smgmt/Mono.lean): 2 s. -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem decide_coherence_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (quorum : Type) [quorum_dec_eq : DecidableEq quorum]
  (round : Type) [round_dec_eq : DecidableEq round] (config : Type)
  [config_dec_eq : DecidableEq config] (n : node) (r : round) (c : config) (v : value) (q : quorum) (th_member : node → quorum → Bool)
  (th_quorumin : quorum → config → Bool) (st_none : value) (st_one_a : round → round → Bool)
  (st_join_ack_msg : node → round → round → value → Bool) (st_proposal : round → value → Bool)
  (st_vote st_decision : node → round → value → Bool)
  (st_configure_round_msg : round → config → Bool) (st_complete_msg : round → Bool)
  (st_complete_of : config → round) (st_quorum_of_round : round → quorum)
  (st_master_complete : round) :
(∀ (c : config) (q1 q2 : quorum),
      th_quorumin q1 c = Bool.true ∧ th_quorumin q2 c = Bool.true →
        ∃ (n : node), th_member n q1 = Bool.true ∧ th_member n q2 = Bool.true) →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty value]
      [instNonempty_3 : Nonempty quorum] [instNonempty_4 : Nonempty round]
      [instNonempty : Nonempty config] (node_inhabited : node) (value_inhabited : value)
      (quorum_inhabited : quorum) (round_inhabited : round) (config_inhabited : config)
      (tot_le : round → round → Prop),
      (∀ (x : round), tot_le x x) →
        (∀ (x y z : round), tot_le x y → tot_le y z → tot_le x z) →
          (∀ (x y : round), tot_le x y → tot_le y x → x = y) →
            (∀ (x y : round), tot_le x y ∨ tot_le y x) →
              ((∀ (N1 : node) (R1 : round) (V1 : value) (N2 : node) (R2 : round) (V2 : value),
                    st_decision N1 R1 V1 = Bool.true ∧ st_decision N2 R2 V2 = Bool.true → V1 = V2) ∧
                  (∀ (R : round) (V1 V2 : value),
                      st_proposal R V1 = Bool.true ∧ st_proposal R V2 = Bool.true → V1 = V2) ∧
                    (∀ (R : round) (C1 C2 : config),
                        st_configure_round_msg R C1 = Bool.true ∧
                            st_configure_round_msg R C2 = Bool.true →
                          C1 = C2) ∧
                      (∀ (R RP : round), st_one_a R RP = Bool.true → ¬tot_le R RP) ∧
                        (∀ (R RP : round),
                            st_one_a R RP = Bool.true →
                              ∃ (c : config), st_configure_round_msg R c = Bool.true) ∧
                          (∀ (N : node) (R : round) (V : value),
                              st_vote N R V = Bool.true → st_proposal R V = Bool.true) ∧
                            (∀ (R2 : round) (V : value) (R1 : round),
                                st_proposal R2 V = Bool.true ∧ tot_le R1 R2 →
                                  ∃ (c : config), st_configure_round_msg R1 c = Bool.true) ∧
                              (∀ (R2 R3 : round) (C : config) (R1 : round),
                                  (R2 = st_master_complete ∨
                                        st_configure_round_msg R3 C = Bool.true ∧
                                          st_complete_of C = R2) ∧
                                      ¬tot_le R2 R1 →
                                    st_complete_msg R2 = Bool.true) ∧
                                (∀ (R2 R1 : round),
                                    st_complete_msg R2 = Bool.true ∧ tot_le R1 R2 →
                                      ∃ (c : config), st_configure_round_msg R1 c = Bool.true) ∧
                                  (∀ (R : round) (V : value),
                                      (∃ (n : node), st_decision n R V = Bool.true) →
                                        ∃ (c : config),
                                          ∃ (q : quorum),
                                            st_configure_round_msg R c = Bool.true ∧
                                              th_quorumin q c = Bool.true ∧
                                                ∀ (n : node),
                                                  th_member n q = Bool.true →
                                                    st_vote n R V = Bool.true) ∧
                                    (∀ (R2 R1 : round) (V2 V1 : value) (C : config) (Q : quorum),
                                        ¬tot_le R2 R1 ∧
                                            st_proposal R2 V2 = Bool.true ∧
                                              V1 ≠ V2 ∧
                                                st_configure_round_msg R1 C = Bool.true ∧
                                                  th_quorumin Q C = Bool.true →
                                          ∃ (n : node),
                                            ∃ (r3 : round),
                                              ∃ (rp : round),
                                                ∃ (v : value),
                                                  th_member n Q = Bool.true ∧
                                                    ¬tot_le r3 R1 ∧
                                                      st_join_ack_msg n r3 rp v = Bool.true ∧
                                                        ¬st_vote n R1 V1 = Bool.true) ∧
                                      (∀ (R : round) (C : config),
                                          st_configure_round_msg R C = Bool.true →
                                            tot_le (st_complete_of C) R ∧
                                              tot_le (st_complete_of C) st_master_complete) ∧
                                        (∀ (RR R : round) (C : config) (Q : quorum) (V : value),
                                            (st_complete_msg RR = Bool.true ∧
                                                ¬tot_le RR R ∧
                                                  st_configure_round_msg R C = Bool.true ∧
                                                    th_quorumin Q C = Bool.true ∧
                                                      ¬∃ (n : node),
                                                          ∃ (r3 : round),
                                                            ∃ (rp : round),
                                                              ∃ (vp : value),
                                                                th_member n Q = Bool.true ∧
                                                                  ¬tot_le r3 R ∧
                                                                    st_join_ack_msg n r3 rp vp =
                                                                        Bool.true ∧
                                                                      ¬st_vote n R V = Bool.true) →
                                              ∃ (nn : node), st_decision nn RR V = Bool.true) ∧
                                          (∀ (R : round), ¬st_proposal R st_none = Bool.true) ∧
                                            (∀ (N : node) (R : round),
                                                ¬st_vote N R st_none = Bool.true) ∧
                                              (∀ (N : node) (R : round),
                                                  ¬st_decision N R st_none = Bool.true) ∧
                                                (∀ (N : node) (R RP : round) (V : value),
                                                    st_join_ack_msg N R RP V = Bool.true →
                                                      st_one_a R RP = Bool.true) ∧
                                                  (∀ (N : node) (R RP : round) (V : value),
                                                      st_join_ack_msg N R RP st_none = Bool.true →
                                                        ¬st_vote N RP V = Bool.true) ∧
                                                    ∀ (N : node) (R RP : round) (V : value),
                                                      st_join_ack_msg N R RP V = Bool.true ∧
                                                          V ≠ st_none →
                                                        st_vote N RP V = Bool.true) →
                ¬v = st_none →
                  st_configure_round_msg r c = Bool.true →
                    th_quorumin q c = Bool.true →
                      (∀ (N : node), th_member N q = Bool.true → st_vote N r v = Bool.true) →
                        ∀ (N1 : node) (R1 : round) (V1 : value) (N2 : node) (R2 : round)
                          (V2 : value),
                          (¬(n = N1 ∧ r = R1 ∧ v = V1) → st_decision N1 R1 V1 = Bool.true) ∧
                              (¬(n = N2 ∧ r = R2 ∧ v = V2) → st_decision N2 R2 V2 = Bool.true) →
                            V1 = V2
 := by
  intros
  smt
