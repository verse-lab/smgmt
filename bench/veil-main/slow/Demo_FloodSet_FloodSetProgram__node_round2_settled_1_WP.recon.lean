import Smt
/-! goal of Veil discharger `node_round2_settled_1_WP` (Examples_Demo_FloodSet_FloodSetProgram), from the goals of the 10 s run -/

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

theorem node_round2_settled_1_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (pc_label : Type) [pc_label_dec_eq : DecidableEq pc_label]
  (self : node) (th_f : Nat)
  (st_pc : node → pc_label) (st_input : node → value) (st_W : node → value → Bool)
  (st_r : node → Nat) (st_decided : node → Bool) (st_decision : node → value)
  (st_est_out st_est_in : node → node → value → Bool) (st_net_ready : node → Bool)
  (st_net_crashes : Nat) (st_net_crashing : node → Bool)
  (st_net_msgs st_net_bcasts st_net_rounds : Nat) :
True →
    ∀ [instNonempty_1 : Nonempty node] [instNonempty_2 : Nonempty value]
      [instNonempty : Nonempty pc_label] (node_inhabited : node) (value_inhabited : value)
      (val_ord_le : value → value → Prop),
      (∀ (x : value), val_ord_le x x) →
        (∀ (x y z : value), val_ord_le x y → val_ord_le y z → val_ord_le x z) →
          (∀ (x y : value), val_ord_le x y → val_ord_le y x → x = y) →
            (∀ (x y : value), val_ord_le x y ∨ val_ord_le y x) →
              ∀
                (pc_label_inhabited pc_label_Enum_pc_start pc_label_Enum_pc_done
                  pc_label_Enum_pc_crashed pc_label_Enum_pc_round2 : pc_label),
                distinctN
                    [pc_label_Enum_pc_start, pc_label_Enum_pc_done, pc_label_Enum_pc_crashed,
                      pc_label_Enum_pc_round2] →
                  (∀ (__veil_x : pc_label),
                      __veil_x = pc_label_Enum_pc_start ∨
                        __veil_x = pc_label_Enum_pc_done ∨
                          __veil_x = pc_label_Enum_pc_crashed ∨
                            __veil_x = pc_label_Enum_pc_round2) →
                    ((∀ (A B : node),
                          st_decided A = Bool.true ∧ st_decided B = Bool.true →
                            st_decision A = st_decision B) ∧
                        (∀ (A : node),
                            st_decided A = Bool.true → ∃ (n : node), st_decision A = st_input n) ∧
                          st_net_crashes ≤ th_f ∧
                            st_net_rounds ≤ th_f + (1) ∧
                              (∀ (N : node),
                                  st_net_crashing N = Bool.true → st_net_crashes ≥ (1)) ∧
                                (∀ (N : node),
                                    st_net_crashing N = Bool.true →
                                      st_pc N = pc_label_Enum_pc_crashed) ∧
                                  (∀ (N : node),
                                      st_net_rounds = (0) →
                                        st_pc N = pc_label_Enum_pc_start ∧
                                            st_net_ready N = Bool.true ∧ st_r N = (0) ∨
                                          st_pc N = pc_label_Enum_pc_round2 ∧
                                              ¬st_net_ready N = Bool.true ∧ st_r N = (0) ∨
                                            st_pc N = pc_label_Enum_pc_crashed ∧
                                              ¬st_net_ready N = Bool.true ∧
                                                st_r N = (0)) ∧
                                    (∀ (N : node),
                                        st_net_rounds ≥ (1) →
                                          st_pc N = pc_label_Enum_pc_round2 ∧
                                              st_net_ready N = Bool.true ∧
                                                st_r N + (1) = st_net_rounds ∨
                                            st_pc N = pc_label_Enum_pc_round2 ∧
                                                ¬st_net_ready N = Bool.true ∧
                                                  st_r N = st_net_rounds ∧
                                                    st_r N < th_f + (1) ∨
                                              st_pc N = pc_label_Enum_pc_done ∧
                                                  ¬st_net_ready N = Bool.true ∧
                                                    st_r N = th_f + (1) ∧
                                                      st_net_rounds = th_f + (1) ∨
                                                st_pc N = pc_label_Enum_pc_crashed ∧
                                                  ¬st_net_ready N = Bool.true ∧
                                                    st_r N ≤ st_net_rounds) ∧
                                      (∀ (N : node),
                                          st_decided N = Bool.true ↔
                                            st_pc N = pc_label_Enum_pc_done) ∧
                                        (∀ (N : node),
                                            st_decided N = Bool.true →
                                              st_W N (st_decision N) = Bool.true ∧
                                                ∀ (w : value),
                                                  st_W N w = Bool.true →
                                                    val_ord_le (st_decision N) w) ∧
                                          (∀ (S D : node) (V : value),
                                              st_net_ready S = Bool.true →
                                                st_est_out S D V = Bool.false) ∧
                                            (∀ (S D : node) (V : value),
                                                st_est_out S D V = Bool.true →
                                                  st_W S V = Bool.true ∧
                                                    st_r S = st_net_rounds ∧
                                                      (st_pc S = pc_label_Enum_pc_round2 ∨
                                                        st_net_crashing S = Bool.true)) ∧
                                              (∀ (S : node) (V : value) (D : node),
                                                  st_pc S = pc_label_Enum_pc_round2 ∧
                                                      ¬st_net_ready S = Bool.true →
                                                    st_W S V = Bool.true →
                                                      st_est_out S D V = Bool.true) ∧
                                                (∀ (N : node) (V : value),
                                                    st_W N V = Bool.true →
                                                      ∃ (n : node), V = st_input n) ∧
                                                  (∀ (S D : node) (V : value),
                                                      st_est_in S D V = Bool.true →
                                                        ∃ (n : node), V = st_input n) ∧
                                                    ∀ (A B : node) (V : value),
                                                      st_net_crashes < st_net_rounds ∨
                                                          (∃ (n : node),
                                                              st_net_crashing n = Bool.true) ∧
                                                            st_net_crashes ≤ st_net_rounds →
                                                        st_pc A ≠ pc_label_Enum_pc_crashed ∨
                                                            st_net_crashing A = Bool.true ∧
                                                              st_r A = st_net_rounds →
                                                          st_pc B ≠ pc_label_Enum_pc_crashed ∨
                                                              st_net_crashing B = Bool.true ∧
                                                                st_r B = st_net_rounds →
                                                            (st_net_ready A = Bool.true ∧
                                                                  (st_W A V = Bool.true ∨
                                                                    ∃ (s : node),
                                                                      st_est_in s A V = Bool.true) ∨
                                                                ¬st_net_ready A = Bool.true ∧
                                                                  st_W A V = Bool.true ↔
                                                              st_net_ready B = Bool.true ∧
                                                                  (st_W B V = Bool.true ∨
                                                                    ∃ (s : node),
                                                                      st_est_in s B V = Bool.true) ∨
                                                                ¬st_net_ready B = Bool.true ∧
                                                                  st_W B V = Bool.true)) →
                      st_pc self = pc_label_Enum_pc_round2 →
                        st_net_ready self = Bool.true →
                          if st_r self + (1) < th_f + (1) then
                            ∀ (A B : node) (V : value),
                              st_net_crashes < st_net_rounds ∨
                                  (∃ (n : node), st_net_crashing n = Bool.true) ∧
                                    st_net_crashes ≤ st_net_rounds →
                                (if self = A then pc_label_Enum_pc_round2 else st_pc A) ≠
                                      pc_label_Enum_pc_crashed ∨
                                    st_net_crashing A = Bool.true ∧
                                      (if self = A then st_r self + (1) else st_r A) =
                                        st_net_rounds →
                                  (if self = B then pc_label_Enum_pc_round2 else st_pc B) ≠
                                        pc_label_Enum_pc_crashed ∨
                                      st_net_crashing B = Bool.true ∧
                                        (if self = B then st_r self + (1) else st_r B) =
                                          st_net_rounds →
                                    (((if self = A then Bool.false = Bool.true
                                          else st_net_ready A = Bool.true) ∧
                                          ((if self = A then
                                              st_W self V = Bool.true ∨
                                                ∃ (net_src : node),
                                                  st_est_in net_src self V = Bool.true
                                            else st_W A V = Bool.true) ∨
                                            ∃ (s : node), st_est_in s A V = Bool.true) ∨
                                        (¬if self = A then Bool.false = Bool.true
                                            else st_net_ready A = Bool.true) ∧
                                          if self = A then
                                            st_W self V = Bool.true ∨
                                              ∃ (net_src : node),
                                                st_est_in net_src self V = Bool.true
                                          else st_W A V = Bool.true) ↔
                                      (if self = B then Bool.false = Bool.true
                                          else st_net_ready B = Bool.true) ∧
                                          ((if self = B then
                                              st_W self V = Bool.true ∨
                                                ∃ (net_src : node),
                                                  st_est_in net_src self V = Bool.true
                                            else st_W B V = Bool.true) ∨
                                            ∃ (s : node), st_est_in s B V = Bool.true) ∨
                                        (¬if self = B then Bool.false = Bool.true
                                            else st_net_ready B = Bool.true) ∧
                                          if self = B then
                                            st_W self V = Bool.true ∨
                                              ∃ (net_src : node),
                                                st_est_in net_src self V = Bool.true
                                          else st_W B V = Bool.true)
                          else
                            ∀ (v : value),
                              (st_W self v = Bool.true ∨
                                  ∃ (net_src : node), st_est_in net_src self v = Bool.true) →
                                (∀ (w : value),
                                    (st_W self w = Bool.true ∨
                                        ∃ (net_src : node), st_est_in net_src self w = Bool.true) →
                                      val_ord_le v w) →
                                  ∀ (A B : node) (V : value),
                                    st_net_crashes < st_net_rounds ∨
                                        (∃ (n : node), st_net_crashing n = Bool.true) ∧
                                          st_net_crashes ≤ st_net_rounds →
                                      (if self = A then pc_label_Enum_pc_done else st_pc A) ≠
                                            pc_label_Enum_pc_crashed ∨
                                          st_net_crashing A = Bool.true ∧
                                            (if self = A then st_r self + (1)
                                              else st_r A) =
                                              st_net_rounds →
                                        (if self = B then pc_label_Enum_pc_done else st_pc B) ≠
                                              pc_label_Enum_pc_crashed ∨
                                            st_net_crashing B = Bool.true ∧
                                              (if self = B then st_r self + (1)
                                                else st_r B) =
                                                st_net_rounds →
                                          (((if self = A then Bool.false = Bool.true
                                                else st_net_ready A = Bool.true) ∧
                                                ((if self = A then
                                                    st_W self V = Bool.true ∨
                                                      ∃ (net_src : node),
                                                        st_est_in net_src self V = Bool.true
                                                  else st_W A V = Bool.true) ∨
                                                  ∃ (s : node), st_est_in s A V = Bool.true) ∨
                                              (¬if self = A then Bool.false = Bool.true
                                                  else st_net_ready A = Bool.true) ∧
                                                if self = A then
                                                  st_W self V = Bool.true ∨
                                                    ∃ (net_src : node),
                                                      st_est_in net_src self V = Bool.true
                                                else st_W A V = Bool.true) ↔
                                            (if self = B then Bool.false = Bool.true
                                                else st_net_ready B = Bool.true) ∧
                                                ((if self = B then
                                                    st_W self V = Bool.true ∨
                                                      ∃ (net_src : node),
                                                        st_est_in net_src self V = Bool.true
                                                  else st_W B V = Bool.true) ∨
                                                  ∃ (s : node), st_est_in s B V = Bool.true) ∨
                                              (¬if self = B then Bool.false = Bool.true
                                                  else st_net_ready B = Bool.true) ∧
                                                if self = B then
                                                  st_W self V = Bool.true ∨
                                                    ∃ (net_src : node),
                                                      st_est_in net_src self V = Bool.true
                                                else st_W B V = Bool.true)
 := by
  timed
    veil_intro 43
    veil_like_smt false

#eval show IO Unit from do IO.println s!"TIMED_T1 {← IO.monoNanosNow}"
