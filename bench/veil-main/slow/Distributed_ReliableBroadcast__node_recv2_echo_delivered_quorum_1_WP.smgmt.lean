import Smgmt.Core
/-! goal of Veil discharger `node_recv2_echo_delivered_quorum_1_WP` (Examples_Distributed_ReliableBroadcast), from the goals of the 10 s run -/

def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)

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

set_option linter.unusedVariables false
open Classical
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"
set_option smt.timeout 10
set_option smt.reconstructTimeout 10000

#eval show IO Unit from do IO.println s!"TIMED_T0 {← IO.monoNanosNow}"

theorem node_recv2_echo_delivered_quorum_1_WP
  (node : Type) [node_dec_eq : DecidableEq node] (nodeset : Type)
  [nodeset_dec_eq : DecidableEq nodeset] (value : Type) [value_dec_eq : DecidableEq value]
  (pc_label : Type) [pc_label_dec_eq : DecidableEq pc_label]
  (self s : node) (v : value) (th_originator : node) (th_input : value) (st_pc : node → pc_label)
  (st_echoed st_voted st_delivered : node → value → Bool)
  (st_echoFrom st_voteFrom : node → value → node → Bool)
  (st_initial_net st_echo_net st_vote_net : node → node → value → Bool) :
True →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty nodeset]
      [instNonempty_3 : Nonempty value] [instNonempty : Nonempty pc_label] (node_inhabited : node)
      (nodeset_inhabited : nodeset) (value_inhabited : value) (nset_is_byz : node → Bool)
      (nset_member : node → nodeset → Bool)
      (nset_is_empty nset_greater_than_third nset_supermajority : nodeset → Prop),
      (∀ (s1 s2 : nodeset),
          nset_supermajority s1 →
            nset_supermajority s2 →
              ∃ (a : node),
                nset_member a s1 = Bool.true ∧
                  nset_member a s2 = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
        (∀ (s : nodeset),
            nset_greater_than_third s →
              ∃ (a : node), nset_member a s = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
          (∀ (s : nodeset), nset_supermajority s → nset_greater_than_third s) →
            (∀ (s : nodeset), nset_greater_than_third s → ¬nset_is_empty s) →
              ((∀ (A B : node) (V1 V2 : value),
                    ¬nset_is_byz A = Bool.true ∧
                        ¬nset_is_byz B = Bool.true ∧
                          st_delivered A V1 = Bool.true ∧ st_delivered B V2 = Bool.true →
                      V1 = V2) ∧
                  (∀ (N : node) (V : value),
                      ¬nset_is_byz th_originator = Bool.true ∧
                          ¬nset_is_byz N = Bool.true ∧ st_delivered N V = Bool.true →
                        V = th_input) ∧
                    (∀ (D : node) (V : value),
                        ¬nset_is_byz th_originator = Bool.true →
                          st_initial_net th_originator D V = Bool.true → V = th_input) ∧
                      (∀ (S D : node) (V : value),
                          ¬nset_is_byz S = Bool.true →
                            st_echo_net S D V = Bool.true ∨ st_echoFrom D V S = Bool.true →
                              st_echoed S V = Bool.true) ∧
                        (∀ (S D : node) (V : value),
                            ¬nset_is_byz S = Bool.true →
                              st_vote_net S D V = Bool.true ∨ st_voteFrom D V S = Bool.true →
                                st_voted S V = Bool.true) ∧
                          (∀ (N : node) (V1 V2 : value),
                              ¬nset_is_byz N = Bool.true →
                                st_echoed N V1 = Bool.true ∧ st_echoed N V2 = Bool.true → V1 = V2) ∧
                            (∀ (N : node) (V1 V2 : value),
                                ¬nset_is_byz N = Bool.true →
                                  st_voted N V1 = Bool.true ∧ st_voted N V2 = Bool.true → V1 = V2) ∧
                              (∀ (N : node) (V : value),
                                  ¬nset_is_byz th_originator = Bool.true ∧
                                      ¬nset_is_byz N = Bool.true ∧ st_echoed N V = Bool.true →
                                    V = th_input) ∧
                                (∀ (N : node) (V : value),
                                    ¬nset_is_byz th_originator = Bool.true ∧
                                        ¬nset_is_byz N = Bool.true ∧ st_voted N V = Bool.true →
                                      V = th_input) ∧
                                  ∀ (N : node) (V : value),
                                    ¬nset_is_byz N = Bool.true →
                                      st_delivered N V = Bool.true →
                                        ∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (s : node),
                                              nset_member s q = Bool.true →
                                                st_voteFrom N V s = Bool.true) →
                ∀
                  (pc_label_inhabited pc_label_Enum_pc_start pc_label_Enum_pc_done
                    pc_label_Enum_pc_recv2 : pc_label),
                  distinctN
                      [pc_label_Enum_pc_start, pc_label_Enum_pc_done, pc_label_Enum_pc_recv2] →
                    (∀ (__veil_x : pc_label),
                        __veil_x = pc_label_Enum_pc_start ∨
                          __veil_x = pc_label_Enum_pc_done ∨ __veil_x = pc_label_Enum_pc_recv2) →
                      st_pc self = pc_label_Enum_pc_recv2 →
                        st_echo_net s self v = Bool.true →
                          if
                              (¬∃ (w : value), st_voted self w = Bool.true) ∧
                                ∃ (v_1 : value),
                                  (∃ (q : nodeset),
                                      nset_supermajority q ∧
                                        ∀ (s_1 : node),
                                          nset_member s_1 q = Bool.true →
                                            ¬(v = v_1 ∧ s = s_1) →
                                              st_echoFrom self v_1 s_1 = Bool.true) ∨
                                    ∃ (q : nodeset),
                                      nset_greater_than_third q ∧
                                        ∀ (s : node),
                                          nset_member s q = Bool.true →
                                            st_voteFrom self v_1 s = Bool.true then
                            ∀ (v_1 : value),
                              ((∃ (q : nodeset),
                                    nset_supermajority q ∧
                                      ∀ (s_1 : node),
                                        nset_member s_1 q = Bool.true →
                                          ¬(v = v_1 ∧ s = s_1) →
                                            st_echoFrom self v_1 s_1 = Bool.true) ∨
                                  ∃ (q : nodeset),
                                    nset_greater_than_third q ∧
                                      ∀ (s : node),
                                        nset_member s q = Bool.true →
                                          st_voteFrom self v_1 s = Bool.true) →
                                if
                                    ∃ (v : value),
                                      ∃ (q : nodeset),
                                        nset_supermajority q ∧
                                          ∀ (s : node),
                                            nset_member s q = Bool.true →
                                              st_voteFrom self v s = Bool.true then
                                  ∀ (v : value),
                                    (∃ (q : nodeset),
                                        nset_supermajority q ∧
                                          ∀ (s : node),
                                            nset_member s q = Bool.true →
                                              st_voteFrom self v s = Bool.true) →
                                      ∀ (N : node) (V : value),
                                        ¬nset_is_byz N = Bool.true →
                                          (¬(self = N ∧ v = V) → st_delivered N V = Bool.true) →
                                            ∃ (q : nodeset),
                                              nset_supermajority q ∧
                                                ∀ (s : node),
                                                  nset_member s q = Bool.true →
                                                    st_voteFrom N V s = Bool.true
                                else
                                  ∀ (N : node) (V : value),
                                    ¬nset_is_byz N = Bool.true →
                                      st_delivered N V = Bool.true →
                                        ∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (s : node),
                                              nset_member s q = Bool.true →
                                                st_voteFrom N V s = Bool.true
                          else
                            if
                                ∃ (v : value),
                                  ∃ (q : nodeset),
                                    nset_supermajority q ∧
                                      ∀ (s : node),
                                        nset_member s q = Bool.true →
                                          st_voteFrom self v s = Bool.true then
                              ∀ (v : value),
                                (∃ (q : nodeset),
                                    nset_supermajority q ∧
                                      ∀ (s : node),
                                        nset_member s q = Bool.true →
                                          st_voteFrom self v s = Bool.true) →
                                  ∀ (N : node) (V : value),
                                    ¬nset_is_byz N = Bool.true →
                                      (¬(self = N ∧ v = V) → st_delivered N V = Bool.true) →
                                        ∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (s : node),
                                              nset_member s q = Bool.true →
                                                st_voteFrom N V s = Bool.true
                            else
                              ∀ (N : node) (V : value),
                                ¬nset_is_byz N = Bool.true →
                                  st_delivered N V = Bool.true →
                                    ∃ (q : nodeset),
                                      nset_supermajority q ∧
                                        ∀ (s : node),
                                          nset_member s q = Bool.true →
                                            st_voteFrom N V s = Bool.true
 := by
  timed
    veil_intro 48
    smgmt

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
