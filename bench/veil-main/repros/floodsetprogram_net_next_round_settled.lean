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
/-! Reconstruction fails on a goal with a `distinctN` (enum distinctness) fact.

Veil main, Examples/Demo/FloodSet/FloodSetProgram.lean, VC `net_next_round_settled` (WP; its
TR alternative fails the same way): lean-smt (trusted) proves it in ~1 s. smgmt: cvc5 says
`unsat` (core of 17 facts incl. T40), but the `grind` replay fails at every stage ("the solver
proved the goal …, but reconstruction failed"), here in ~18 s; in Veil (60 s, 2 threads) after
27 s. The same goal with the `distinctN [...]` hypothesis expanded into pairwise `≠` (what
bench/veil/mkrepro.py does by default) is proved in ~3 s. Class: reconstruction (replay).
Expected: proved.
Fixed (proved in ~17 s): not the `distinctN` fact — with it expanded the replay failed the same
way, on master and on v4.35.0. The original answer's instances need solver skolems; the
normalised problem's answer needs 1.3 s of E-matching (`grind only`), but the speculative attempt
on it gets 1 s for its replay steps, and afterwards the original answer's replay failed with
~100 s of the budget left. Now a speculative attempt that its limits cut short is made once more
with the rest of the budget after the original answer's replay failed (`Budget.wasCut`,
`Tests/VeilMainRecon.lean`).
(goal of Veil discharger `net_next_round_settled_1_WP`) -/

set_option linter.unusedVariables false
open Classical

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 60 in
theorem net_next_round_settled_1_WP
  (node : Type) [node_dec_eq : DecidableEq node] (value : Type)
  [value_dec_eq : DecidableEq value] (pc_label : Type) [pc_label_dec_eq : DecidableEq pc_label]
  (th_f : Nat)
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
                            st_net_rounds ≤ th_f + OfNat.ofNat 1 ∧
                              (∀ (N : node),
                                  st_net_crashing N = Bool.true → st_net_crashes ≥ OfNat.ofNat 1) ∧
                                (∀ (N : node),
                                    st_net_crashing N = Bool.true →
                                      st_pc N = pc_label_Enum_pc_crashed) ∧
                                  (∀ (N : node),
                                      st_net_rounds = OfNat.ofNat 0 →
                                        st_pc N = pc_label_Enum_pc_start ∧
                                            st_net_ready N = Bool.true ∧ st_r N = OfNat.ofNat 0 ∨
                                          st_pc N = pc_label_Enum_pc_round2 ∧
                                              ¬st_net_ready N = Bool.true ∧ st_r N = OfNat.ofNat 0 ∨
                                            st_pc N = pc_label_Enum_pc_crashed ∧
                                              ¬st_net_ready N = Bool.true ∧
                                                st_r N = OfNat.ofNat 0) ∧
                                    (∀ (N : node),
                                        st_net_rounds ≥ OfNat.ofNat 1 →
                                          st_pc N = pc_label_Enum_pc_round2 ∧
                                              st_net_ready N = Bool.true ∧
                                                st_r N + OfNat.ofNat 1 = st_net_rounds ∨
                                            st_pc N = pc_label_Enum_pc_round2 ∧
                                                ¬st_net_ready N = Bool.true ∧
                                                  st_r N = st_net_rounds ∧
                                                    st_r N < th_f + OfNat.ofNat 1 ∨
                                              st_pc N = pc_label_Enum_pc_done ∧
                                                  ¬st_net_ready N = Bool.true ∧
                                                    st_r N = th_f + OfNat.ofNat 1 ∧
                                                      st_net_rounds = th_f + OfNat.ofNat 1 ∨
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
                      (∀ (n : node), st_net_ready n = Bool.false) →
                        (∃ (n : node),
                            ¬st_pc n = pc_label_Enum_pc_done ∧
                              ¬st_pc n = pc_label_Enum_pc_crashed) →
                          ∀ (A B : node) (V : value),
                            st_net_crashes < st_net_rounds + OfNat.ofNat 1 ∨
                                (∃ (n : node), Bool.false = Bool.true) ∧
                                  st_net_crashes ≤ st_net_rounds + OfNat.ofNat 1 →
                              st_pc A ≠ pc_label_Enum_pc_crashed ∨
                                  Bool.false = Bool.true ∧ st_r A = st_net_rounds + OfNat.ofNat 1 →
                                st_pc B ≠ pc_label_Enum_pc_crashed ∨
                                    Bool.false = Bool.true ∧
                                      st_r B = st_net_rounds + OfNat.ofNat 1 →
                                  ((¬st_pc A = pc_label_Enum_pc_done ∧
                                          ¬st_pc A = pc_label_Enum_pc_crashed) ∧
                                        (st_W A V = Bool.true ∨
                                          ∃ (s : node), st_est_out s A V = Bool.true) ∨
                                      ¬(¬st_pc A = pc_label_Enum_pc_done ∧
                                            ¬st_pc A = pc_label_Enum_pc_crashed) ∧
                                        st_W A V = Bool.true ↔
                                    (¬st_pc B = pc_label_Enum_pc_done ∧
                                          ¬st_pc B = pc_label_Enum_pc_crashed) ∧
                                        (st_W B V = Bool.true ∨
                                          ∃ (s : node), st_est_out s B V = Bool.true) ∨
                                      ¬(¬st_pc B = pc_label_Enum_pc_done ∧
                                            ¬st_pc B = pc_label_Enum_pc_crashed) ∧
                                        st_W B V = Bool.true)
 := by
  intros
  smt
