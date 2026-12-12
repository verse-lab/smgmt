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

