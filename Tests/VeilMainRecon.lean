import Smgmt
/-! Reconstruction failures on Veil main's VCs (the solver says `unsat`, the replay failed;
`bench/veil-main/repros`), minimised. -/
namespace SmgmtTests.VeilMainRecon

/-! ## `Bool` has two values

The solver decides an equation between two non-literal `Bool`s with `Bool`'s two values;
`grind` does not split a `Bool` by itself, the replay adds the case splits `t = true ∨ t = false`
(`boolCaseHelpers`). Before, every stage failed. -/

-- three `Bool`s cannot be pairwise different
example (p c x : Bool) (h1 : p ≠ x) (h2 : x ≠ c) (h3 : p ≠ c) : False := by
  smt

-- EmbeddingMaxSteps `c_receive_inv_1`, minimised: a `Prop` equation `(b = true) = (x ≠ c)` and
-- `p ≠ if b = true then x else c` give `p = c` when `b = true`
example (p c x b : Bool) (hd tl t1 t2 : Nat)
    (h2 : p ≠ c → t2 ≤ tl) (h3 : p = c ∧ hd < tl → x = p) (hlt : hd < tl)
    (hb : (b = true) = (x ≠ c)) (hne : p ≠ if b = true then x else c) :
    (if b = true then t1 else t2) ≤ tl := by
  smt

/-! ## The speculative attempt on the normalised problem, cut short

Its limits (`specCapMs`, `smt.specReplayWindow`) are recorded when they cut a phase short
(`Budget.wasCut`); if the original answer's replay then fails as well, the attempt on the
normalised problem is made once more with the rest of the budget. -/

open Smgmt in
#eval show IO Unit from do
  let b ← Budget.new 20 10
  -- (not capped: nothing to record)
  let _ ← b.replayLimit 100000
  unless !(← b.wasCut) do throw (IO.userError "uncapped budget cut")
  -- a cap of 1 s: a solver call that wants 10 s is cut short
  let c ← b.capped 1000
  let _ ← c.limit 500
  unless !(← c.wasCut) do throw (IO.userError "cut without cutting")
  let _ ← c.limit 10000
  unless ← c.wasCut do throw (IO.userError "cap not recorded")
  -- a replay window of 0 ms skips every replay step
  let w ← (← b.capped 4000).withReplayWindow 0
  unless (← w.replayLimit 1000).isNone && (← w.wasCut) do throw (IO.userError "window not recorded")
  -- without the cap and the window (`unspeculative`), nothing is recorded
  let u := w.unspeculative
  let _ ← u.replayLimit 100000
  unless !(← u.wasCut) do throw (IO.userError "unspeculative cut")

-- FloodSet `net_next_round_settled`, minimised: the original answer's instances need solver
-- skolems (its replay fails); the normalised problem's answer needs `grind`'s E-matching (its
-- ground check is `sat`: an instance at a skolem of the `↔`, which stays). In Veil's VC that
-- replay needs 1.3 s, more than the speculative attempt's 1 s; here the window of 0 ms skips it.
-- Before, the call then failed with ~100 s of its budget left.
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.specReplayWindow 0 in
set_option smt.timeout 60 in
example (node value pc : Type) [Nonempty node] [Nonempty value] [Nonempty pc]
    (th_f crashes rounds : Nat) (pc_ : node → pc) (W : node → value → Bool) (r : node → Nat)
    (est_out est_in : node → node → value → Bool) (ready crashing : node → Bool)
    (start done crashed round2 : pc) (A B : node) (V : value)
    (h12 : ∀ N, rounds = 0 →
      pc_ N = start ∧ ready N = true ∧ r N = 0 ∨
      pc_ N = round2 ∧ ¬ready N = true ∧ r N = 0 ∨
      pc_ N = crashed ∧ ¬ready N = true ∧ r N = 0)
    (h13 : ∀ N, rounds ≥ 1 →
      pc_ N = round2 ∧ ready N = true ∧ r N + 1 = rounds ∨
      pc_ N = round2 ∧ ¬ready N = true ∧ r N = rounds ∧ r N < th_f + 1 ∨
      pc_ N = done ∧ ¬ready N = true ∧ r N = th_f + 1 ∧ rounds = th_f + 1 ∨
      pc_ N = crashed ∧ ¬ready N = true ∧ r N ≤ rounds)
    (h17 : ∀ S D V, est_out S D V = true →
      W S V = true ∧ r S = rounds ∧ (pc_ S = round2 ∨ crashing S = true))
    (h18 : ∀ S V D, pc_ S = round2 ∧ ¬ready S = true → W S V = true → est_out S D V = true)
    (h21 : ∀ A B V, crashes < rounds ∨ (∃ n, crashing n = true) ∧ crashes ≤ rounds →
      pc_ A ≠ crashed ∨ crashing A = true ∧ r A = rounds →
      pc_ B ≠ crashed ∨ crashing B = true ∧ r B = rounds →
      (ready A = true ∧ (W A V = true ∨ ∃ s, est_in s A V = true) ∨
          ¬ready A = true ∧ W A V = true ↔
        ready B = true ∧ (W B V = true ∨ ∃ s, est_in s B V = true) ∨
          ¬ready B = true ∧ W B V = true))
    (h22 : ∀ n, ready n = false)
    (h23 : ∃ n, ¬pc_ n = done ∧ ¬pc_ n = crashed)
    (h24 : crashes < rounds + 1 ∨ (∃ (_ : node), false = true) ∧ crashes ≤ rounds + 1)
    (h25 : pc_ A ≠ crashed ∨ false = true ∧ r A = rounds + 1)
    (h26 : pc_ B ≠ crashed ∨ false = true ∧ r B = rounds + 1) :
    ((¬pc_ A = done ∧ ¬pc_ A = crashed) ∧ (W A V = true ∨ ∃ s, est_out s A V = true) ∨
        ¬(¬pc_ A = done ∧ ¬pc_ A = crashed) ∧ W A V = true ↔
      (¬pc_ B = done ∧ ¬pc_ B = crashed) ∧ (W B V = true ∨ ∃ s, est_out s B V = true) ∨
        ¬(¬pc_ B = done ∧ ¬pc_ B = crashed) ∧ W B V = true) := by
  smt

/-! ## cvc5 with its default quantifier strategy in the race

SCP `receive_accept_commit_intertwined_safe`, minimised (names as in the VC: cvc5's search, and
whether the old race solves the normalised problem, depends on them). The original answer (z3's)
needs solver skolems (the quorums `∃ Q` under `∀ B V`). On the normalised problem cvc5 with Veil's
`--enum-inst-interleave` (with and without `--finite-model-find`) and z3 time out, cvc5 without
both answers in < 1 s: with that option in `smt.solverArgs` it is raced too
(`defaultStaggerMs`). Before, the call failed after the 4 s of the speculative attempt. -/

set_option linter.unusedVariables false in
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
set_option smt.timeout 60 in
example
  (value : Type) [value_dec_eq : DecidableEq value] (node : Type)
  [node_dec_eq : DecidableEq node] (nset : Type) [nset_dec_eq : DecidableEq nset] (ballot : Type)
  [ballot_dec_eq : DecidableEq ballot] (na nb : node) (b : ballot)
  (v : value)
  (st_accepted_prepared st_confirmed_prepared
    st_accepted_committed st_confirmed_committed : node → ballot → value → Bool)
    (st_received_accept_commit : node → node → ballot → value → Bool) 
  [instNonempty_1 : Nonempty value] [instNonempty_2 : Nonempty node]
      [instNonempty_3 : Nonempty nset] [instNonempty : Nonempty ballot] (value_inhabited : value)
      (node_inhabited : node) (nset_inhabited : nset) (ballot_inhabited : ballot)
      (tot_le : ballot → ballot → Prop)
  (tot_lt : ballot → ballot → Prop)
  (tot_zero : ballot)
  (bg_well_behaved bg_intertwined bg_intact : node → Prop)
                            (bg_member : node → nset → Prop) (bg_is_quorum : nset → Prop)
                            (b_2 : Bool)
  (n1 n2 : node) (b1 b2 : ballot) (v1 v2 : value)
  (h3 : ∀ (x y : ballot), tot_le x y ∨ tot_le y x)
  (h4 : ∀ (x y : ballot), tot_lt x y ↔ tot_le x y ∧ x ≠ y)
  (h6 : ∀ (x : ballot), tot_le tot_zero x)
  (h7 : ∀ (n : node), bg_intact n → bg_intertwined n)
  (h8 : ∀ (n : node), bg_intertwined n → bg_well_behaved n)
  (h9 : ∀ (q1 q2 : nset),
                                    ((∃ (n1 : node),
                                          bg_intertwined n1 ∧ bg_is_quorum q1 ∧ bg_member n1 q1) ∧
                                        ∃ (n2 : node),
                                          bg_intertwined n2 ∧ bg_is_quorum q2 ∧ bg_member n2 q2) →
                                      ∃ (n3 : node),
                                        bg_well_behaved n3 ∧ bg_member n3 q1 ∧ bg_member n3 q2)
  (h11 : ∀ (N : node) (B : ballot) (V : value),
                                          bg_well_behaved N ∧
                                              st_accepted_committed N B V = Bool.true →
                                            st_confirmed_prepared N B V = Bool.true)
  (h12 : ∀ (N : node) (B1 B2 : ballot) (V1 V2 : value),
                                            bg_well_behaved N ∧
                                                st_accepted_prepared N B2 V2 = Bool.true ∧
                                                  tot_lt B1 B2 ∧ V1 ≠ V2 →
                                              ¬st_accepted_committed N B1 V1 = Bool.true)
  (h13 : ∀ (B : ballot) (V : value),
                                              (∃ (N : node),
                                                  bg_intertwined N ∧
                                                    st_confirmed_committed N B V = Bool.true) →
                                                ∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    (∃ (N : node),
                                                        bg_intertwined N ∧ bg_member N Q) ∧
                                                      ∀ (N : node),
                                                        bg_well_behaved N ∧ bg_member N Q →
                                                          st_accepted_committed N B V = Bool.true)
  (h14 : ∀ (B : ballot) (V : value),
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
                                                              Bool.true)
  (h15 : ∀ (N N2 : node) (B : ballot) (V : value),
                                                  bg_well_behaved N ∧
                                                      st_received_accept_commit N N2 B V =
                                                          Bool.true ∧
                                                        bg_well_behaved N2 →
                                                    st_accepted_committed N2 B V = Bool.true)
  (h17 : ∀ (N : node) (B : ballot) (V1 V2 : value),
                                                    bg_well_behaved N ∧
                                                        st_accepted_prepared N B V1 = Bool.true ∧
                                                          st_accepted_prepared N B V2 = Bool.true →
                                                      V1 = V2)
  (h18 : st_accepted_committed nb b v = Bool.true)
  (h20 : (b_2 = Bool.true) =
                                                ∃ (Q : nset),
                                                  bg_is_quorum Q ∧
                                                    bg_member na Q ∧
                                                      ∀ (N : node),
                                                        bg_member N Q →
                                                          ¬nb = N →
                                                            st_received_accept_commit na N b v =
                                                              Bool.true)
  (h21 : bg_intertwined n1 ∧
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
                                                            Bool.true) :
  v1 = v2 := by
  smt

end SmgmtTests.VeilMainRecon
