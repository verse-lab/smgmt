import Smgmt
/-! Veil Ivy_PaxosFirstOrder/decide_coherence (master 984be93): ours failed in the interleaved full run (budget 20 s exhausted in reconstruction, solver unsat with a 10-fact core, WP and TR attempts, load ~15-20), lean-smt recon proved it in 9.4 s. In isolation ours proves it in 8.7 s (lean-smt recon 3.4 s); checkpoint2-fix 5.6 s. Class: slow reconstruction (load-sensitive).
(goal of Veil discharger `decide_coherence_0_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 10 in
theorem decide_coherence_0_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (quorum : Type) [quorum_dec_eq : DecidableEq quorum]
  (round : Type) [round_dec_eq : DecidableEq round] (n : node) (r : round)
  (v : value) (q : quorum) (th_member : node → quorum → Bool) (st_none : round)
  (st_one_a : round → Bool) (st_one_b_max_vote : node → round → round → value → Bool)
  (st_proposal : round → value → Bool) (st_vote st_decision : node → round → value → Bool) :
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
                          (∃ (N : node), st_decision N R V = Bool.true) →
                            ∃ (Q : quorum),
                              ∀ (N : node), th_member N Q = Bool.true → st_vote N R V = Bool.true) ∧
                        (∀ (N : node) (R2 : round) (V1 : value) (R1 : round) (V2 : value),
                            st_one_b_max_vote N R2 st_none V1 = Bool.true ∧ ¬tot_le R2 R1 →
                              ¬st_vote N R1 V2 = Bool.true) ∧
                          (∀ (N : node) (R RMAX : round) (V : value),
                              st_one_b_max_vote N R RMAX V = Bool.true ∧ RMAX ≠ st_none →
                                ¬tot_le R RMAX ∧ st_vote N RMAX V = Bool.true) ∧
                            (∀ (N : node) (R RMAX : round) (V : value) (ROTHER : round)
                                (VOTHER : value),
                                st_one_b_max_vote N R RMAX V = Bool.true ∧
                                    RMAX ≠ st_none ∧ ¬tot_le R ROTHER ∧ ¬tot_le ROTHER RMAX →
                                  ¬st_vote N ROTHER VOTHER = Bool.true) ∧
                              (∀ (N : node) (V : value), ¬st_vote N st_none V = Bool.true) ∧
                                ∀ (R1 R2 : round) (V1 V2 : value) (Q : quorum),
                                  ¬tot_le R2 R1 ∧ st_proposal R2 V2 = Bool.true ∧ V1 ≠ V2 →
                                    ∃ (N : node),
                                      ∃ (R3 : round),
                                        ∃ (RMAX : round),
                                          ∃ (V : value),
                                            th_member N Q = Bool.true ∧
                                              ¬tot_le R3 R1 ∧
                                                st_one_b_max_vote N R3 RMAX V = Bool.true ∧
                                                  ¬st_vote N R1 V1 = Bool.true) →
                ¬r = st_none →
                  (∀ (N : node), th_member N q = Bool.true → st_vote N r v = Bool.true) →
                    ∀ (N1 : node) (R1 : round) (V1 : value) (N2 : node) (R2 : round) (V2 : value),
                      (¬(n = N1 ∧ r = R1 ∧ v = V1) → st_decision N1 R1 V1 = Bool.true) ∧
                          (¬(n = N2 ∧ r = R2 ∧ v = V2) → st_decision N2 R2 V2 = Bool.true) →
                        V1 = V2
 := by
  intros
  smt
