import Smt
/-! goal of Veil discharger `nodeDecide_participants_have_equal_W_after_crash_free_1_WP` (Examples_Demo_FloodSet_FloodSetCommented), from the goals of the 10 s run -/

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

theorem nodeDecide_participants_have_equal_W_after_crash_free_1_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (n : node) (th_f st_round : Nat) (st_initialValue : node → value)
  (st_W st_decision : node → value → Bool) (st_crashed : node → Bool)
  (st_crashedInRound : node → Nat) (st_numCrashed : Nat) :
True →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty : Nonempty value] (node_inhabited : node)
      (value_inhabited : value) (val_ord_le : value → value → Prop),
      (∀ (x : value), val_ord_le x x) →
        (∀ (x y z : value), val_ord_le x y → val_ord_le y z → val_ord_le x z) →
          (∀ (x y : value), val_ord_le x y → val_ord_le y x → x = y) →
            (∀ (x y : value), val_ord_le x y ∨ val_ord_le y x) →
              (∀ (n₁ n₂ : node) (v₁ v₂ : value),
                    st_decision n₁ v₁ = Bool.true ∧ st_decision n₂ v₂ = Bool.true → v₁ = v₂) ∧
                  (∀ (n : node) (v : value),
                      st_decision n v = Bool.true → ∃ (m : node), st_initialValue m = v) ∧
                    (∀ (n : node) (v : value),
                        st_W n v = Bool.true → ∃ (m : node), st_initialValue m = v) ∧
                      (∀ (n : node) (v : value),
                          st_decision n v = Bool.true →
                            ∀ (v' : value), st_W n v' = Bool.true → val_ord_le v v') ∧
                        st_numCrashed ≤ th_f ∧
                          (st_numCrashed = (0) ↔
                              ∀ (n : node), ¬st_crashed n = Bool.true) ∧
                            (∀ (n : node) (v : value),
                                st_decision n v = Bool.true ∧ st_crashed n = Bool.true →
                                  st_crashedInRound n ≥ th_f + (1)) ∧
                              (∀ (n : node) (v : value),
                                  st_decision n v = Bool.true → st_round ≥ th_f + (1)) ∧
                                (∀ (n : node), st_crashedInRound n ≤ st_round) ∧
                                  (∀ (n : node), st_W n (st_initialValue n) = Bool.true) ∧
                                    (∀ (n : node) (v : value),
                                        st_decision n v = Bool.true → st_W n v = Bool.true) ∧
                                      (∀ (n : node),
                                          ¬st_crashed n = Bool.true →
                                            st_crashedInRound n = (0)) ∧
                                        (st_numCrashed < st_round →
                                            ∃ (r : Nat),
                                              r < st_round ∧
                                                ∀ (n : node),
                                                  ¬st_crashed n = Bool.true ∨
                                                    st_crashedInRound n ≠ r) ∧
                                          (st_numCrashed = st_round →
                                              (∃ (r : Nat),
                                                  r < st_round ∧
                                                    ∀ (n : node),
                                                      ¬st_crashed n = Bool.true ∨
                                                        st_crashedInRound n ≠ r) ∨
                                                ∀ (n : node),
                                                  ¬st_crashed n = Bool.true ∨
                                                    st_crashedInRound n ≠ st_round) ∧
                                            ((∃ (r : Nat),
                                                r < st_round ∧
                                                  ∀ (n : node),
                                                    ¬st_crashed n = Bool.true ∨
                                                      st_crashedInRound n ≠ r) →
                                              ∀ (n₁ n₂ : node) (v : value),
                                                (¬st_crashed n₁ = Bool.true ∨
                                                      st_crashed n₁ = Bool.true ∧
                                                        st_crashedInRound n₁ = st_round) ∧
                                                    (¬st_crashed n₂ = Bool.true ∨
                                                      st_crashed n₂ = Bool.true ∧
                                                        st_crashedInRound n₂ = st_round) →
                                                  st_W n₁ v = st_W n₂ v) →
                st_round = th_f + (1) →
                  ¬st_crashed n = Bool.true →
                    (¬∃ (v : value), st_decision n v = Bool.true) →
                      ∀ (v : value),
                        st_W n v = Bool.true →
                          (∀ (v' : value), st_W n v' = Bool.true → val_ord_le v v') →
                            (∃ (r : Nat),
                                r < st_round ∧
                                  ∀ (n : node),
                                    ¬st_crashed n = Bool.true ∨ st_crashedInRound n ≠ r) →
                              ∀ (n₁ n₂ : node) (v_1 : value),
                                (¬st_crashed n₁ = Bool.true ∨
                                      st_crashed n₁ = Bool.true ∧ st_crashedInRound n₁ = st_round) ∧
                                    (¬st_crashed n₂ = Bool.true ∨
                                      st_crashed n₂ = Bool.true ∧ st_crashedInRound n₂ = st_round) →
                                  st_W n₁ v_1 = st_W n₂ v_1
 := by
  timed
    veil_intro 35
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
