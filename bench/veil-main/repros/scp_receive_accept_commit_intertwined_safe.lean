import Smgmt

def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)
/-! Reconstruction fails (the solver proves the goal).

Veil main, Examples/StellarConsensus/SCP.lean, VC `receive_accept_commit_intertwined_safe`, which
the example proves by hand (`prove_veil_invariant_goal`, 65 lines). Without the manual proof
(bench/veil-main/run.py --drop-manual, 60 s): lean-smt proves it in ~33 s (trusted, and also
reconstructing, `veil.smt.trust false`); smgmt: WP form: cvc5 `unsat` (core of 20 facts), the
`grind` replay fails at every stage (this file, ~9 s standalone); TR alternative: `sat`, the
projection-of-constructor translation issue of proj_of_ctor.lean (`SCP.Background.*` of a
`Background.mk` literal). Class: reconstruction (replay). Expected: proved.
Fixed (proved in ~3 s): the original answer (z3's, 0.2 s) needs solver skolems (the quorums of
`∃ Q` under `∀ B V`); the normalised problem was not solved in its 4 s: cvc5 with
`--enum-inst-interleave` (Veil's options, also without `--finite-model-find`) needs > 60 s on it,
z3 too, cvc5 without both 0.5 s. With `--enum-inst-interleave` in `smt.solverArgs`, the race now
also runs cvc5 with neither after 500 ms (`defaultStaggerMs`); its answer is replayed in ~1 s.
(goal of Veil discharger `receive_accept_commit_intertwined_safe_1_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 60 in
theorem receive_accept_commit_intertwined_safe_1_WP
  (value : Type) [value_dec_eq : DecidableEq value] (node : Type)
  [node_dec_eq : DecidableEq node] (nset : Type) [nset_dec_eq : DecidableEq nset] (ballot : Type)
  [ballot_dec_eq : DecidableEq ballot] (na nb : node) (b : ballot)
  (v : value)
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
                                    st_accepted_committed nb b v = Bool.true →
                                      ∀ (b_1 : Bool),
                                        (b_1 = Bool.true) =
                                            (((∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    bg_member na Q ∧
                                                      ∀ (N : node),
                                                        bg_member N Q →
                                                          st_received_vote_commit na N b v =
                                                              Bool.true ∨
                                                            (¬nb = N →
                                                              st_received_accept_commit na N b v =
                                                                Bool.true)) ∨
                                                ∃ (S : nset),
                                                  bg_blocks_slices S na ∧
                                                    ∀ (N : node),
                                                      bg_member N S →
                                                        ¬nb = N →
                                                          st_received_accept_commit na N b v =
                                                            Bool.true) ∧
                                              (∀ (B : ballot) (V : value),
                                                  ¬(st_accepted_prepared na B V = Bool.true ∧
                                                      tot_lt b B ∧ ¬V = v)) ∧
                                                (∀ (V : value),
                                                    ¬st_accepted_committed na b V = Bool.true) ∧
                                                  st_confirmed_prepared na b v = Bool.true) →
                                          ∀ (b_2 : Bool),
                                            ((b_2 = Bool.true) =
                                                ∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    bg_member na Q ∧
                                                      ∀ (N : node),
                                                        bg_member N Q →
                                                          ¬nb = N →
                                                            st_received_accept_commit na N b v =
                                                              Bool.true) →
                                              ∀ (n1 n2 : node) (b1 b2 : ballot) (v1 v2 : value),
                                                (bg_intertwined n1 ∧
                                                    bg_intertwined n2 ∧
                                                      (if b_2 = Bool.true then
                                                          ¬(na = n1 ∧ b = b1 ∧ v = v1) →
                                                            st_confirmed_committed n1 b1 v1 =
                                                              Bool.true
                                                        else
                                                          st_confirmed_committed n1 b1 v1 =
                                                            Bool.true) ∧
                                                        if b_2 = Bool.true then
                                                          ¬(na = n2 ∧ b = b2 ∧ v = v2) →
                                                            st_confirmed_committed n2 b2 v2 =
                                                              Bool.true
                                                        else
                                                          st_confirmed_committed n2 b2 v2 =
                                                            Bool.true) →
                                                  v1 = v2
 := by
  intros
  smt
