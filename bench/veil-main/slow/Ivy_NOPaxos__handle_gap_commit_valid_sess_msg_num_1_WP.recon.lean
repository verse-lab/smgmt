import Smt
/-! goal of Veil discharger `handle_gap_commit_valid_sess_msg_num_1_WP` (Examples_Ivy_NOPaxos), from the goals of the 10 s run -/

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

theorem handle_gap_commit_valid_sess_msg_num_1_WP
  (replica : Type) [replica_dec_eq : DecidableEq replica] (replica_state : Type)
  [replica_state_dec_eq : DecidableEq replica_state] (seq_t : Type)
  [seq_t_dec_eq : DecidableEq seq_t] (value : Type) [value_dec_eq : DecidableEq value]
  (quorum : Type) [quorum_dec_eq : DecidableEq quorum] (r : replica)
  (m_slot_num th_one : seq_t) (th_no_op : value) (th_leader : replica)
  (th_member : replica → quorum → Bool) (st_s_seq_msg_num : seq_t)
  (st_r_log_len : replica → seq_t → Bool) (st_r_log : replica → seq_t → value → Bool)
  (st_r_sess_msg_num : replica → seq_t → Bool) (st_r_gap_commit_reps : replica → replica → Bool)
  (st_r_current_gap_slot : replica → seq_t → Bool)
  (st_r_replica_status : replica → replica_state → Bool) (st_m_client_request : value → Bool)
  (st_m_marked_client_request st_m_request_reply : replica → value → seq_t → Bool)
  (st_m_slot_lookup : replica → replica → seq_t → Bool) (st_m_gap_commit : replica → seq_t → Bool)
  (st_m_gap_commit_rep : replica → replica → seq_t → Bool)
  (st_gh_r_received_sequenced_client_request st_gh_r_received_drop_notification :
    replica → seq_t → Bool)
  (st_gh_committed : seq_t → value → Bool) [instNonempty_1 : Nonempty replica]
  [instNonempty_2 : Nonempty replica_state] [instNonempty_3 : Nonempty seq_t]
  [instNonempty_4 : Nonempty value] [instNonempty : Nonempty quorum] (replica_inhabited : replica)
  (replica_state_inhabited replica_state_Enum_st_normal replica_state_Enum_st_gap_commit :
    replica_state) :
distinctN [replica_state_Enum_st_normal, replica_state_Enum_st_gap_commit] →
    (∀ (__veil_x : replica_state),
        __veil_x = replica_state_Enum_st_normal ∨ __veil_x = replica_state_Enum_st_gap_commit) →
      ∀ (seq_t_inhabited : seq_t) (value_inhabited : value) (quorum_inhabited : quorum)
        (seq_le : seq_t → seq_t → Prop),
        (∀ (x : seq_t), seq_le x x) →
          (∀ (x y z : seq_t), seq_le x y → seq_le y z → seq_le x z) →
            (∀ (x y : seq_t), seq_le x y → seq_le y x → x = y) →
              (∀ (x y : seq_t), seq_le x y ∨ seq_le y x) →
                ∀ (seq_zero : seq_t),
                  (∀ (x : seq_t), seq_le seq_zero x) →
                    (((seq_le seq_zero th_one ∧ seq_zero ≠ th_one) ∧
                          ∀ (z : seq_t), seq_le seq_zero z ∧ seq_zero ≠ z → seq_le th_one z) ∧
                        ∀ (q1 q2 : quorum),
                          ∃ (r : replica),
                            th_member r q1 = Bool.true ∧ th_member r q2 = Bool.true) →
                      ((∀ (R : replica) (I1 I2 : seq_t),
                            st_r_log_len R I1 = Bool.true ∧ st_r_log_len R I2 = Bool.true →
                              I1 = I2) ∧
                          (∀ (R : replica) (I : seq_t) (V1 V2 : value),
                              st_r_log R I V1 = Bool.true ∧ st_r_log R I V2 = Bool.true → V1 = V2) ∧
                            (∀ (R : replica) (I1 I2 : seq_t),
                                st_r_sess_msg_num R I1 = Bool.true ∧
                                    st_r_sess_msg_num R I2 = Bool.true →
                                  I1 = I2) ∧
                              (∀ (R : replica) (I1 I2 : seq_t),
                                  st_r_current_gap_slot R I1 = Bool.true ∧
                                      st_r_current_gap_slot R I2 = Bool.true →
                                    I1 = I2) ∧
                                (∀ (R : replica) (S1 S2 : replica_state),
                                    st_r_replica_status R S1 = Bool.true ∧
                                        st_r_replica_status R S2 = Bool.true →
                                      S1 = S2) ∧
                                  (st_r_replica_status th_leader replica_state_Enum_st_normal =
                                        Bool.true ∨
                                      st_r_replica_status th_leader
                                          replica_state_Enum_st_gap_commit =
                                        Bool.true) ∧
                                    (∀ (R : replica),
                                        st_r_replica_status R replica_state_Enum_st_gap_commit =
                                            Bool.true →
                                          R = th_leader) ∧
                                      (∀ (R P : replica) (S : seq_t),
                                          st_m_gap_commit_rep R P S = Bool.true → R = th_leader) ∧
                                        ¬st_m_client_request th_no_op = Bool.true ∧
                                          (∀ (R : replica) (I : seq_t) (V : value) (L : seq_t),
                                              st_r_log R I V = Bool.true ∧
                                                  st_r_log_len R L = Bool.true →
                                                seq_le I L) ∧
                                            (∀ (R : replica) (I J : seq_t),
                                                st_r_log_len R I = Bool.true ∧
                                                    st_r_sess_msg_num R J = Bool.true →
                                                  (seq_le I J ∧ I ≠ J) ∧
                                                    ∀ (z : seq_t),
                                                      seq_le I z ∧ I ≠ z → seq_le J z) ∧
                                              (∀ (R : replica) (I J : seq_t) (V : value),
                                                  st_r_sess_msg_num R I = Bool.true ∧ seq_le I J →
                                                    ¬st_r_log R J V = Bool.true) ∧
                                                (∀ (S : seq_t) (V1 V2 : value),
                                                    st_gh_committed S V1 = Bool.true ∧
                                                        st_gh_committed S V2 = Bool.true →
                                                      V1 = V2) ∧
                                                  (∀ (S : seq_t) (V : value),
                                                      st_gh_committed S V = Bool.true →
                                                        st_m_request_reply th_leader V S =
                                                          Bool.true) ∧
                                                    (∀ (V1 : value) (S : seq_t) (V2 : value),
                                                        st_m_request_reply th_leader V1 S =
                                                              Bool.true ∧
                                                            st_m_request_reply th_leader V2 S =
                                                              Bool.true →
                                                          V1 = V2) ∧
                                                      (∀ (V : value) (I : seq_t),
                                                          st_m_request_reply th_leader V I =
                                                              Bool.true →
                                                            st_r_log th_leader I V = Bool.true) ∧
                                                        (∀ (I J : seq_t) (R : replica),
                                                            st_r_log_len th_leader I = Bool.true ∧
                                                                seq_le J I ∧
                                                                  st_m_gap_commit R J = Bool.true →
                                                              st_r_log th_leader J th_no_op =
                                                                Bool.true) ∧
                                                          (∀ (R : replica) (S I : seq_t),
                                                              st_m_gap_commit R S = Bool.true ∧
                                                                  st_r_sess_msg_num th_leader I =
                                                                    Bool.true →
                                                                seq_le S I) ∧
                                                            (∀ (R : replica) (S I : seq_t),
                                                                st_m_gap_commit R S = Bool.true ∧
                                                                    st_r_log_len th_leader I =
                                                                        Bool.true ∧
                                                                      st_r_replica_status th_leader
                                                                          replica_state_Enum_st_normal =
                                                                        Bool.true →
                                                                  seq_le S I) ∧
                                                              (∀ (I : seq_t) (P : replica),
                                                                  st_r_replica_status th_leader
                                                                          replica_state_Enum_st_gap_commit =
                                                                        Bool.true ∧
                                                                      st_r_current_gap_slot
                                                                            th_leader I =
                                                                          Bool.true ∧
                                                                        st_r_gap_commit_reps
                                                                            th_leader P =
                                                                          Bool.true →
                                                                    st_m_gap_commit_rep th_leader P
                                                                        I =
                                                                      Bool.true) ∧
                                                                (∀ (R P : replica) (S I : seq_t),
                                                                    st_m_gap_commit_rep R P S =
                                                                          Bool.true ∧
                                                                        st_r_log_len P I =
                                                                          Bool.true →
                                                                      seq_le S I) ∧
                                                                  ∀ (R : replica) (S I : seq_t),
                                                                    st_r_replica_status th_leader
                                                                            replica_state_Enum_st_gap_commit =
                                                                          Bool.true ∧
                                                                        st_m_gap_commit R S =
                                                                            Bool.true ∧
                                                                          st_r_current_gap_slot
                                                                              th_leader I =
                                                                            Bool.true →
                                                                      seq_le S I) →
                        st_m_gap_commit r m_slot_num = Bool.true →
                          ∀ (len : seq_t),
                            st_r_log_len r len = Bool.true →
                              (seq_le m_slot_num len ∨
                                  (seq_le len m_slot_num ∧ len ≠ m_slot_num) ∧
                                    ∀ (z : seq_t), seq_le len z ∧ len ≠ z → seq_le m_slot_num z) →
                                ∀ (smn : seq_t),
                                  st_r_sess_msg_num r smn = Bool.true →
                                    ∀ (len_1 : seq_t),
                                      st_r_log_len r len_1 = Bool.true →
                                        ∀ (k : seq_t),
                                          seq_le len_1 k →
                                            ¬len_1 = k →
                                              (∀ (z : seq_t),
                                                  seq_le len_1 z → ¬len_1 = z → seq_le k z) →
                                                if seq_le m_slot_num k then
                                                  if m_slot_num = k then
                                                    if seq_le len m_slot_num ∧ len ≠ m_slot_num then
                                                      ∀ (smn : seq_t),
                                                        st_r_sess_msg_num r smn = Bool.true →
                                                          ∀ (k : seq_t),
                                                            seq_le smn k →
                                                              ¬smn = k →
                                                                (∀ (z : seq_t),
                                                                    seq_le smn z →
                                                                      ¬smn = z → seq_le k z) →
                                                                  ∀ (st : replica_state),
                                                                    st_r_replica_status r st =
                                                                        Bool.true →
                                                                      ∀ (R : replica) (I J : seq_t),
                                                                        ((if r = R then
                                                                              I = m_slot_num
                                                                            else
                                                                              st_r_log_len R I =
                                                                                Bool.true) ∧
                                                                            if r = R then J = k
                                                                            else
                                                                              st_r_sess_msg_num R
                                                                                  J =
                                                                                Bool.true) →
                                                                          (seq_le I J ∧ I ≠ J) ∧
                                                                            ∀ (z : seq_t),
                                                                              seq_le I z ∧ I ≠ z →
                                                                                seq_le J z
                                                    else
                                                      ∀ (st : replica_state),
                                                        st_r_replica_status r st = Bool.true →
                                                          ∀ (R : replica) (I J : seq_t),
                                                            (if r = R then I = m_slot_num
                                                                else st_r_log_len R I = Bool.true) ∧
                                                                st_r_sess_msg_num R J = Bool.true →
                                                              (seq_le I J ∧ I ≠ J) ∧
                                                                ∀ (z : seq_t),
                                                                  seq_le I z ∧ I ≠ z → seq_le J z
                                                  else
                                                    if seq_le len m_slot_num ∧ len ≠ m_slot_num then
                                                      ∀ (smn : seq_t),
                                                        st_r_sess_msg_num r smn = Bool.true →
                                                          ∀ (k : seq_t),
                                                            seq_le smn k →
                                                              ¬smn = k →
                                                                (∀ (z : seq_t),
                                                                    seq_le smn z →
                                                                      ¬smn = z → seq_le k z) →
                                                                  ∀ (st : replica_state),
                                                                    st_r_replica_status r st =
                                                                        Bool.true →
                                                                      ∀ (R : replica) (I J : seq_t),
                                                                        (st_r_log_len R I =
                                                                              Bool.true ∧
                                                                            if r = R then J = k
                                                                            else
                                                                              st_r_sess_msg_num R
                                                                                  J =
                                                                                Bool.true) →
                                                                          (seq_le I J ∧ I ≠ J) ∧
                                                                            ∀ (z : seq_t),
                                                                              seq_le I z ∧ I ≠ z →
                                                                                seq_le J z
                                                    else
                                                      ∀ (st : replica_state),
                                                        st_r_replica_status r st = Bool.true →
                                                          ∀ (R : replica) (I J : seq_t),
                                                            st_r_log_len R I = Bool.true ∧
                                                                st_r_sess_msg_num R J = Bool.true →
                                                              (seq_le I J ∧ I ≠ J) ∧
                                                                ∀ (z : seq_t),
                                                                  seq_le I z ∧ I ≠ z → seq_le J z
                                                else
                                                  if seq_le len m_slot_num ∧ len ≠ m_slot_num then
                                                    ∀ (smn : seq_t),
                                                      st_r_sess_msg_num r smn = Bool.true →
                                                        ∀ (k : seq_t),
                                                          seq_le smn k →
                                                            ¬smn = k →
                                                              (∀ (z : seq_t),
                                                                  seq_le smn z →
                                                                    ¬smn = z → seq_le k z) →
                                                                ∀ (st : replica_state),
                                                                  st_r_replica_status r st =
                                                                      Bool.true →
                                                                    ∀ (R : replica) (I J : seq_t),
                                                                      (st_r_log_len R I =
                                                                            Bool.true ∧
                                                                          if r = R then J = k
                                                                          else
                                                                            st_r_sess_msg_num R J =
                                                                              Bool.true) →
                                                                        (seq_le I J ∧ I ≠ J) ∧
                                                                          ∀ (z : seq_t),
                                                                            seq_le I z ∧ I ≠ z →
                                                                              seq_le J z
                                                  else
                                                    ∀ (st : replica_state),
                                                      st_r_replica_status r st = Bool.true →
                                                        ∀ (R : replica) (I J : seq_t),
                                                          st_r_log_len R I = Bool.true ∧
                                                              st_r_sess_msg_num R J = Bool.true →
                                                            (seq_le I J ∧ I ≠ J) ∧
                                                              ∀ (z : seq_t),
                                                                seq_le I z ∧ I ≠ z → seq_le J z
 := by
  timed
    veil_intro 67
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
