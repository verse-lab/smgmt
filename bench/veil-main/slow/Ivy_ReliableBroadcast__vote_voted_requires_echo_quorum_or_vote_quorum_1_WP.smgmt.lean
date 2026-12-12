import Smgmt.Core
/-! goal of Veil discharger `vote_voted_requires_echo_quorum_or_vote_quorum_1_WP` (Examples_Ivy_ReliableBroadcast), from the goals of the 10 s run -/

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

theorem vote_voted_requires_echo_quorum_or_vote_quorum_1_WP
  (nodeset : Type) [nodeset_dec_eq : DecidableEq nodeset] (address : Type)
  [address_dec_eq : DecidableEq address] (round : Type) [round_dec_eq : DecidableEq round]
  (value : Type) [value_dec_eq : DecidableEq value] (n originator : address) (r : round) (v : value)
  (st_initial_msg : address → address → round → value → Bool)
  (st_echo_msg st_vote_msg : address → address → address → round → value → Bool)
  (st_sent : address → round → Bool)
  (st_echoed st_voted st_delivered : address → address → round → value → Bool) :
True →
    ∀ [instNonempty_1 : Nonempty nodeset] [instNonempty_2 : Nonempty address]
      [instNonempty_3 : Nonempty round] [instNonempty : Nonempty value]
      (nodeset_inhabited : nodeset) (address_inhabited : address) (round_inhabited : round)
      (value_inhabited : value) (nset_is_byz : address → Bool)
      (nset_member : address → nodeset → Bool)
      (nset_is_empty nset_greater_than_third nset_supermajority : nodeset → Prop),
      (∀ (s1 s2 : nodeset),
          nset_supermajority s1 →
            nset_supermajority s2 →
              ∃ (a : address),
                nset_member a s1 = Bool.true ∧
                  nset_member a s2 = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
        (∀ (s : nodeset),
            nset_greater_than_third s →
              ∃ (a : address), nset_member a s = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
          (∀ (s : nodeset), nset_supermajority s → nset_greater_than_third s) →
            (∀ (s : nodeset), nset_greater_than_third s → ¬nset_is_empty s) →
              ((∀ (src dst : address) (r : round) (v : value),
                    ¬nset_is_byz src = Bool.true ∧
                        ¬nset_is_byz dst = Bool.true ∧ st_voted dst src r v = Bool.true →
                      st_sent src r = Bool.true ∧
                        ∀ (dst : address), st_initial_msg src dst r v = Bool.true) ∧
                  (∀ (src dst : address) (r : round) (v : value),
                      ¬nset_is_byz src = Bool.true ∧
                          ¬nset_is_byz dst = Bool.true ∧ st_delivered dst src r v = Bool.true →
                        st_sent src r = Bool.true ∧
                          ∀ (dst : address), st_initial_msg src dst r v = Bool.true) ∧
                    (∀ (src dst₁ dst₂ : address) (r : round) (v₁ v₂ : value),
                        ¬nset_is_byz dst₁ = Bool.true ∧
                            ¬nset_is_byz dst₂ = Bool.true ∧
                              st_delivered dst₁ src r v₁ = Bool.true ∧
                                st_delivered dst₂ src r v₂ = Bool.true →
                          v₁ = v₂) ∧
                      (∀ (src : address) (r : round),
                          ¬nset_is_byz src = Bool.true →
                            (st_sent src r = Bool.true ↔
                              ∃ (v : value),
                                ∀ (dst : address), st_initial_msg src dst r v = Bool.true)) ∧
                        (∀ (n dst originator : address) (r : round) (v : value),
                            ¬nset_is_byz n = Bool.true →
                              (st_echoed n originator r v = Bool.true ↔
                                st_echo_msg n dst originator r v = Bool.true)) ∧
                          (∀ (n originator : address) (r : round) (v : value),
                              ¬nset_is_byz n = Bool.true →
                                st_echoed n originator r v = Bool.true →
                                  st_initial_msg originator n r v = Bool.true) ∧
                            (∀ (n dst originator : address) (r : round) (v : value),
                                ¬nset_is_byz n = Bool.true →
                                  (st_voted n originator r v = Bool.true ↔
                                    st_vote_msg n dst originator r v = Bool.true)) ∧
                              (∀ (n originator : address) (r : round) (v : value),
                                  ¬nset_is_byz n = Bool.true →
                                    st_voted n originator r v = Bool.true →
                                      (∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_echo_msg src n originator r v = Bool.true) ∨
                                        ∃ (q : nodeset),
                                          nset_greater_than_third q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_vote_msg src n originator r v = Bool.true) ∧
                                (∀ (n originator : address) (r : round) (v : value),
                                    ¬nset_is_byz n = Bool.true →
                                      st_delivered n originator r v = Bool.true →
                                        ∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_vote_msg src n originator r v = Bool.true) ∧
                                  (∀ (src dst : address) (r : round) (v : value),
                                      ¬nset_is_byz src = Bool.true →
                                        ((∀ (dst : address),
                                            st_initial_msg src dst r v = Bool.true) ↔
                                          st_initial_msg src dst r v = Bool.true)) ∧
                                    (∀ (src dst₁ dst₂ : address) (r : round) (v₁ v₂ : value),
                                        ¬nset_is_byz src = Bool.true →
                                          st_initial_msg src dst₁ r v₁ = Bool.true ∧
                                              st_initial_msg src dst₂ r v₂ = Bool.true →
                                            v₁ = v₂) ∧
                                      (∀ (src originator dst₁ dst₂ : address) (r : round)
                                          (v₁ v₂ : value),
                                          ¬nset_is_byz src = Bool.true →
                                            st_echo_msg src dst₁ originator r v₁ = Bool.true ∧
                                                st_echo_msg src dst₂ originator r v₂ = Bool.true →
                                              v₁ = v₂) ∧
                                        ∀ (src originator dst₁ dst₂ : address) (r : round)
                                          (v₁ v₂ : value),
                                          ¬nset_is_byz src = Bool.true →
                                            st_vote_msg src dst₁ originator r v₁ = Bool.true ∧
                                                st_vote_msg src dst₂ originator r v₂ = Bool.true →
                                              v₁ = v₂) →
                ((∃ (q : nodeset),
                      nset_supermajority q ∧
                        ∀ (src : address),
                          nset_member src q = Bool.true →
                            st_echo_msg src n originator r v = Bool.true) ∨
                    ∃ (q : nodeset),
                      nset_greater_than_third q ∧
                        ∀ (src : address),
                          nset_member src q = Bool.true →
                            st_vote_msg src n originator r v = Bool.true) →
                  (∀ (V : value), ¬st_voted n originator r V = Bool.true) →
                    ∀ (n_1 originator_1 : address) (r_1 : round) (v_1 : value),
                      ¬nset_is_byz n_1 = Bool.true →
                        (¬(n = n_1 ∧ originator = originator_1 ∧ r = r_1 ∧ v = v_1) →
                            st_voted n_1 originator_1 r_1 v_1 = Bool.true) →
                          (∃ (q : nodeset),
                              nset_supermajority q ∧
                                ∀ (src : address),
                                  nset_member src q = Bool.true →
                                    st_echo_msg src n_1 originator_1 r_1 v_1 = Bool.true) ∨
                            ∃ (q : nodeset),
                              nset_greater_than_third q ∧
                                ∀ (src : address),
                                  nset_member src q = Bool.true →
                                    ¬(n = src ∧ originator = originator_1 ∧ r = r_1 ∧ v = v_1) →
                                      st_vote_msg src n_1 originator_1 r_1 v_1 = Bool.true
 := by
  timed
    veil_intro 46
    smgmt

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
