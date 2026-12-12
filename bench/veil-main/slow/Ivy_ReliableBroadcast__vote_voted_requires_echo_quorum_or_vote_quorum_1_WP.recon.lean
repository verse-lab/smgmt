import Smt
/-! goal of Veil discharger `vote_voted_requires_echo_quorum_or_vote_quorum_1_WP` (Examples_Ivy_ReliableBroadcast), from the goals of the 10 s run -/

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
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
