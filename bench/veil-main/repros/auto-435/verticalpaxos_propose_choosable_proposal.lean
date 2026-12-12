import Smgmt

/-! Veil main, Examples/Ivy/VerticalPaxosFirstOrder.lean, VC `propose_choosable_proposal` (one of the
three VCs whose `prove_veil_invariant_goal` proofs Veil PR #227, branch `smgmt-pr`, drops): the goal of the
discharger `propose_choosable_proposal_1_WP`, with Veil's state-representation binders removed
(unused by the goal) and the `th.`/`st.`/`tot.` locals renamed.

What happened in the auto-435 run (smgmt `proof-reconstruction-v4.35`, 10 s solver limit, three
example files in parallel on 8 cores): `time budget exhausted after 20.0s; the solver said unsat
(unsat core of 23 facts)`. ours-435 (v4.35.0, instance replay) proved it in 12.3 s, lean-smt
reconstructing in 16.7 s (by TR), and lean-smt trusted failed.
Class: time budget (solver time), not a replay failure. The goal is split. `auto`'s certificate
route first asks cvc5 about the whole goal within the 1 s whole-goal window (`unknown`); then the
split problems run as on v4.35.0. On the last of them cvc5 needs 8.5-9 s (both versions), and the
race on the normalised problem (z3 won in 2.1 s in the ours-435 run) ran out of its 4.5 s share in
the auto run. In isolation, in the Veil workspace on the same branch, the VC is proved in 9.1 s.
This file, `lake lean` in an smgmt checkout, cores 0-7: proved by `proof-reconstruction-v4.35`
b41b66a and by v4.35.0 24d4af7 in 9.2-9.5 s each when run alone (two runs each). With six copies
running at once (three per version), all six fail (`solver returned unknown` after 11.5-12.7 s).
Not a bug ("close to the budget"): the solver's time on the split problems is close to the 10 s
limit, and that holds for both versions.
-/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem propose_choosable_proposal_1_WP :
∀ (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (quorum : Type) [quorum_dec_eq : DecidableEq quorum]
  (round : Type) [round_dec_eq : DecidableEq round] (config : Type)
  [config_dec_eq : DecidableEq config]
  (r : round) (c : config) (cr : round) (th_member : node → quorum → Bool)
  (th_quorumin : quorum → config → Bool) (st_none : value) (st_one_a : round → round → Bool)
  (st_join_ack_msg : node → round → round → value → Bool) (st_proposal : round → value → Bool)
  (st_vote st_decision : node → round → value → Bool)
  (st_configure_round_msg : round → config → Bool) (st_complete_msg : round → Bool)
  (st_complete_of : config → round) (st_quorum_of_round : round → quorum)
  (st_master_complete : round),
  (∀ (c : config) (q1 q2 : quorum),
      th_quorumin q1 c = Bool.true ∧ th_quorumin q2 c = Bool.true →
        ∃ (n : node), th_member n q1 = Bool.true ∧ th_member n q2 = Bool.true) →
    ∀ (t : round → quorum) [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty value]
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
                st_configure_round_msg r c = Bool.true →
                  st_complete_of c = cr →
                    (∀ (V : value), ¬st_proposal r V = Bool.true) →
                      (∀ (R : round),
                          tot_le cr R →
                            ¬tot_le r R → ∃ (c : config), st_configure_round_msg R c = Bool.true) →
                        (∀ (R : round) (C : config),
                            tot_le cr R →
                              ¬tot_le r R →
                                st_configure_round_msg R C = Bool.true →
                                  th_quorumin (t R) C = Bool.true) →
                          (∀ (R : round) (N : node),
                              tot_le cr R →
                                ¬tot_le r R →
                                  th_member N (t R) = Bool.true →
                                    ∃ (v : value), st_join_ack_msg N r R v = Bool.true) →
                            ∀ (v : value) (maxr : round),
                              ((v = st_none ∧
                                    ∀ (N : node) (MAXR : round) (V : value),
                                      ¬(tot_le cr MAXR ∧
                                            ¬tot_le r MAXR ∧ th_member N (t MAXR) = Bool.true) ∧
                                        st_join_ack_msg N r MAXR V = Bool.true ∧ ¬V = st_none) ∨
                                  ¬v = st_none ∧
                                    (∃ (N : node),
                                        tot_le cr maxr ∧
                                          ¬tot_le r maxr ∧
                                            th_member N (t maxr) = Bool.true ∧
                                              st_join_ack_msg N r maxr v = Bool.true ∧
                                                ¬v = st_none) ∧
                                      ∀ (N : node) (MAXR : round) (V : value),
                                        tot_le cr MAXR →
                                          ¬tot_le r MAXR →
                                            th_member N (t MAXR) = Bool.true →
                                              st_join_ack_msg N r MAXR V = Bool.true →
                                                ¬V = st_none → tot_le MAXR maxr) →
                                if v = st_none then
                                  ∀ (proposedValue : value),
                                    ¬proposedValue = st_none →
                                      ∀ (R2 R1 : round) (V2 V1 : value) (C : config) (Q : quorum),
                                        ¬tot_le R2 R1 ∧
                                            (¬(r = R2 ∧ proposedValue = V2) →
                                                st_proposal R2 V2 = Bool.true) ∧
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
                                                        ¬st_vote n R1 V1 = Bool.true
                                else
                                  ∀ (R2 R1 : round) (V2 V1 : value) (C : config) (Q : quorum),
                                    ¬tot_le R2 R1 ∧
                                        (¬(r = R2 ∧ v = V2) → st_proposal R2 V2 = Bool.true) ∧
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
                                                    ¬st_vote n R1 V1 = Bool.true
 := by
  smgmt
