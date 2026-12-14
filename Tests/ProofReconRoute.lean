import Smgmt
/-! `smt.reconstruction "auto"`: the routing between the certificate route and the instance route
(`Smgmt/Tactic.lean`, `evalSmtCore`), on problems that take the certificate route first (large
ones; here `smt.autoInstancesFirst 0`). -/

set_option smt.autoInstancesFirst 0
set_option smt.portfolio false

/-! After the certificate route's `unknown` (or time-out, or `sat`), the instance route, with the
cached answers (an `unknown` too, `Budget.unknowns`: the same query is not run again). On smgmt
3f2b180 `auto` ended with the certificate route's `unknown` unless the goal was split (a protocol
VC: the whole goal `unknown` after the 10-s limit, `instances` proves it). (`f` increasing and bounded: unsatisfiable over `Int`, but cvc5 answers
`unknown`.) -/
/--
trace: [smgmt] solver: unknown, core: [], 0 instances in its proof
[smgmt] proof certificate route failed: smt: solver returned `unknown`
[smgmt] auto: the instance route
[smgmt] solver: unknown, core: [], 0 instances in its proof
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (f : Int → Int) (h1 : ∀ z, f (z + 1) > f z) (h2 : ∀ z, f z < 10) : False := by
  fail_if_success smt
  sorry

/-! A replay failure that would repeat (a symbol or operator without a reading, a hypothesis
without a bridge, `proofFailureRepeats`): the later phases skip the certificate, `auto` goes on to
the instance route at once (it had solved the larger problem of the next phase and replayed its
certificate again: protocol VCs, "cannot bridge", 4.4 s + 1.7 s; others, "unsupported
operator"). BitVec terms have no reading; the list lemmas make a second phase. -/
/--
[smgmt] proof replay failed: smt proof: unsupported operator `bvadd` at [BitVec 8, BitVec 8]
[smgmt] the proof certificate route is not retried: smt proof: unsupported operator `bvadd` at [BitVec 8, BitVec 8]
[smgmt] proof certificate route failed: smt: auto: the proof certificate route failed: smt proof: unsupported operator `bvadd` at [BitVec 8, BitVec 8]
[smgmt] auto: the instance route
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (x : BitVec 8) (l : List Int) (hl : l.length = 2) (h : x + 1 = 0) : x = 255 ∧ l ≠ [] := by
  smt

/-! The instance route reuses the certificate route's time-out (`Budget.unknowns`, the same query
within at most the same limit); that is not the end of the budget (on smgmt bfab5ae: "time budget
exhausted after 2.0s" with 1 s left, and the instance route's other problems, e.g. normalised
ones, were not tried: a protocol's `unknown` VCs, "exhausted after 11.6s (`smt.budget` 20s)"). With
the portfolio z3 runs into the 2-s limit on this problem. -/
set_option smt.portfolio true in
set_option smt.timeout 2 in
set_option smt.budget 3 in
/--
error: smt: solver returned `unknown`
-/
#guard_msgs (substring := true) in
example (f : Int → Int) (h1 : ∀ z, f (z + 1) > f z) (h2 : ∀ z, f z < 10) : False := by
  smt


/-! A certificate above `smt.proofMaxSteps` is rejected before it is read (`certificateSteps`, a
scan of its lines), and `auto` goes on to the instance route at once, without its capped
whole-goal attempt first. Scaling's `scale_unroll_256`: its certificate (9 581 steps) was rejected
only after that attempt and a parse, the call ran out of its 20-s budget (`instances` alone proves
it in 12–14 s; now 14 s). Before this fix, this goal took the capped attempt (402 > 50 steps). -/
namespace ProofReconRouteSteps
def usum : List Int → Int
  | [] => 0
  | x :: xs => x + usum xs

/--
steps (`smt.proofMaxSteps` 100)
[smgmt] auto: the instance route
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
set_option smt.proofMaxSteps 100 in
set_option smt.autoWholeFirstSteps 50 in
example (x1 x2 x3 x4 x5 x6 x7 x8 : Int) :
    usum [x1, x2, x3, x4, x5, x6, x7, x8] = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 := by
  smt [usum]
end ProofReconRouteSteps

/-! `auto`'s capped first attempt of the instance route (`smt.autoWholeFirst`, 400 ms) is a firm
cap: a replay that the ground check confirms (`reconstructAll`, `Budget.unspeculative`) stays
within it. Before this fix, `unspeculative` lifted it: `scale_unroll_256`'s `grind` ran 5.6 s in a
400-ms attempt. -/
open Smgmt in
#eval show IO Unit from do
  let b ← Budget.new 20 10
  let c ← b.capped 400 (firm := true)
  let u := c.unspeculative
  unless u.deadline ≤ c.deadline do throw (IO.userError "firm cap lifted")
  unless (← u.remainingMs) ≤ 400 do throw (IO.userError "firm cap lifted")
  -- (`reconstructAll`: half of what is left, within the cap)
  unless (← u.capped ((← u.remainingMs) / 2)).deadline ≤ c.deadline do throw (IO.userError "firm cap lifted")
  -- (a cap that is not firm is lifted, as before)
  let c' ← b.capped 400
  unless c'.unspeculative.deadline == b.deadline do throw (IO.userError "cap kept")

/-! A certificate above `smt.autoProofMaxSteps` (counted before it is read): `auto` replays the
instances first, with the whole budget, and the certificate only if that fails. (Large
certificates replay and check slower than `grind` on the instances: scaling, 3 000–8 000 steps,
1–15 s vs 0.2–4 s; `smt.proofMaxSteps` rose from 3 000 to 8 000 with the linear scope scan.) -/
namespace ProofReconRouteAutoMax
def usum : List Int → Int
  | [] => 0
  | x :: xs => x + usum xs

/--
steps (`smt.autoProofMaxSteps` 100): the instance route first
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
set_option smt.autoProofMaxSteps 100 in
example (x1 x2 x3 x4 x5 x6 x7 x8 : Int) :
    usum [x1, x2, x3, x4, x5, x6, x7, x8] = x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 := by
  smt [usum]

-- (the instances' `grind` cannot do this nonlinear step: the certificate after them)
/--
[smgmt] instance route failed: smt: the solver proved the goal (unsat core: [H0_h,
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
set_option smt.autoProofMaxSteps 100 in
example (x y : Nat) (h : x * y = 6) (hx : 1 < x) (hy : 1 < y) (hxy : x ≤ y) : x + y = 5 := by smt
end ProofReconRouteAutoMax
