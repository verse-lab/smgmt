import Smgmt
/-! The whole-goal attempt (`smt.pipeline "whole"`) on a goal that the split pipeline splits
(`splitGoal`, `splitHyps`): its solver call has the limit `smt.wholeSolverWindow`, and an answer
that needs neither the skolem mapping nor nested instances is not replayed there, but left to
the split problems. Before, Veil's PaxosFirstOrder `propose_choosable_proposal` spent 5–7 s in
cvc5 on the whole goal (the split problems: 0.4 + 0.4–3 s), and VerticalPaxos
`propose_complete_choosable_decision` the whole replay window (2 s, E-matching) on an answer of
that kind, before the split problems were solved in 0.1 s (`bench/veil/repros/master-984be93`).
Here the messages are checked, not the time. -/

-- (the instance route: `smt.reconstruction "auto"` would replay cvc5's proof certificate)
set_option smt.reconstruction "instances"
-- (v4.35 branch: these tests are about skipping the ground check of the proof's instances, which
-- `smt.groundCheckProofInstances` (default true there) does not do)
set_option smt.groundCheckProofInstances false

-- a hypothesis `a ∨ b` with mixed quantifiers (`splitHyps`: two goals), not needed for the
-- proof: the whole goal's solver call gets `smt.wholeSolverWindow`; the instances of cvc5's
-- proof suffice, so the answer is replayed there (ground)
/--
[smgmt] the whole goal: solver time limit 1000ms (the split pipeline splits it)
[smgmt] solver: unsat, core: [H0_h0, H2_hp, H3_hq], 1 instances in its proof
[smgmt] ground check skipped: the 1 instances of the solver's proof are replayable
[smgmt] reconstructed with
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (S T : Int → Prop) (P Q : Int → Prop) (h0 : ∀ x, P x → Q x)
    (_hs : (∃ k, S k) ∨ ∀ k, T k) (hp : P 1) (hq : ¬Q 1) : False := by
  smt

-- (the option)
/-- [smgmt] the whole goal: solver time limit 300ms (the split pipeline splits it) -/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
set_option smt.wholeSolverWindow 300 in
example (S T : Int → Prop) (P Q : Int → Prop) (h0 : ∀ x, P x → Q x)
    (_hs : (∃ k, S k) ∨ ∀ k, T k) (hp : P 1) (hq : ¬Q 1) : False := by
  smt

-- the same goal, with an answer of 18 instances of prenex facts (more than the quick replay
-- takes) and, without `smt.proofInstances`, none that suffice by themselves: its replay is left
-- to the split problems
/--
[smgmt] the whole goal's answer needs no skolem mapping: left to the split problems
[smgmt] the whole goal failed: the split and normalised problems
-/
#guard_msgs (substring := true) in
set_option smt.proofInstances false in
set_option trace.smgmt true in
example (S T : Int → Prop) (P Q R : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : ∀ x, Q x → R x)
    (_hs : (∃ k, S k) ∨ ∀ k, T k)
    (hp : P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10)
    (hr : ¬R 1 ∨ ¬R 2 ∨ ¬R 3 ∨ ¬R 4 ∨ ¬R 5 ∨ ¬R 6 ∨ ¬R 7 ∨ ¬R 8 ∨ ¬R 9) : False := by
  smt
