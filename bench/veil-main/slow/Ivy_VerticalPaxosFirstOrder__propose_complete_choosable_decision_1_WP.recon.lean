import Smt
/-! goal of Veil discharger `propose_complete_choosable_decision_1_WP` (Examples_Ivy_VerticalPaxosFirstOrder), from the goals of the 10 s run -/

open Lean Elab Tactic in
elab "timed " t:tacticSeq : tactic => do
  let t0 ← IO.monoNanosNow
  try
    evalTactic t
    IO.println s!"TIMED_TACTIC ok {((← IO.monoNanosNow) - t0) / 1000000}"
  catch e =>
    IO.println s!"TIMED_TACTIC fail {((← IO.monoNanosNow) - t0) / 1000000}"
    throw e

-- Introduce binders until the local context has `n` (non-auxiliary) declarations: the dumped
-- goal was closed over Veil's local context of that size, the rest of it is the goal proper.
open Lean Elab Tactic Meta in
elab "veil_intro " n:num : tactic => do
  let g ← getMainGoal
  let have_ := (← g.getDecl).lctx.foldl (fun k d => if d.isImplementationDetail then k else k + 1) 0
  let (_, g) ← g.introNP (n.getNat - have_)
  replaceMainGoal [g]

-- lean-smt as Veil's `mkVeilSmtTactic` calls it: every `Prop` hypothesis (not `Nonempty` /
-- `Inhabited`) by name, Veil's cvc5 options. The hypotheses are renamed `vh<i>` (the binder
-- names of the dumped goal may repeat).
set_option hygiene false in
open Lean Elab Tactic Meta in
elab "veil_like_smt " tr:ident : tactic => do
  let g ← getMainGoal
  let decls := (← g.getDecl).lctx.decls.toList.filterMap id
  let mut g := g
  let mut ids : Array Ident := #[]
  let mut i := 0
  for d in decls do
    if d.isImplementationDetail then continue
    let keep ← g.withContext do
      let ty ← whnf d.type
      if ty.isAppOf ``Nonempty || ty.isAppOf ``Inhabited then return false
      isProp ty
    if keep then
      let n := Name.mkSimple s!"vh{i}"
      g ← g.rename d.fvarId n
      ids := ids.push (mkIdent n)
      i := i + 1
  replaceMainGoal [g]
  let eb := mkIdent (if tr.getId == `true then `false else `true)
  -- (one line: the configuration items must be to the right of `smt`)
  evalTactic (← `(tactic| open Classical in smt (trust := $tr) (embedBool := $eb) (model := true) (timeout := some 10) (extraSolverOptions := [("finite-model-find", "true"), ("nl-ext-tplanes", "true"), ("enum-inst-interleave", "true")]) [$[$ids:ident],*]))

set_option linter.unusedVariables false
open Classical

#eval show IO Unit from do IO.println s!"TIMED_T0 {← IO.monoNanosNow}"

theorem propose_complete_choosable_decision_1_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (quorum : Type) [quorum_dec_eq : DecidableEq quorum]
  (round : Type) [round_dec_eq : DecidableEq round] (config : Type)
  [config_dec_eq : DecidableEq config] (r : round) (c : config) (cr : round) (th_member : node → quorum → Bool)
  (th_quorumin : quorum → config → Bool) (st_none : value) (st_one_a : round → round → Bool)
  (st_join_ack_msg : node → round → round → value → Bool) (st_proposal : round → value → Bool)
  (st_vote st_decision : node → round → value → Bool)
  (st_configure_round_msg : round → config → Bool) (st_complete_msg : round → Bool)
  (st_complete_of : config → round) (st_quorum_of_round : round → quorum)
  (st_master_complete : round) :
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
                                      ∀ (RR R : round) (C : config) (Q : quorum) (V : value),
                                        ((¬r = RR → st_complete_msg RR = Bool.true) ∧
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
                                          ∃ (nn : node), st_decision nn RR V = Bool.true
                                else
                                  ∀ (RR R : round) (C : config) (Q : quorum) (V : value),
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
                                                            st_join_ack_msg n r3 rp vp = Bool.true ∧
                                                              ¬st_vote n R V = Bool.true) →
                                      ∃ (nn : node), st_decision nn RR V = Bool.true
 := by
  timed
    veil_intro 53
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
