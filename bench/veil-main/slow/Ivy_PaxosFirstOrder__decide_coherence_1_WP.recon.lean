import Smt
/-! goal of Veil discharger `decide_coherence_1_WP` (Examples_Ivy_PaxosFirstOrder), from the goals of the 10 s run -/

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

theorem decide_coherence_1_WP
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
  timed
    veil_intro 43
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
