import Smgmt
/-! Side effects that are not part of the proof (debugging and benchmarking aids) cost a warning
when they fail, never the proof: an `smt.dump` file that cannot be written made the tactic throw
(seen in a benchmark run), as did, potentially, an `SMT_PROFILE_LOG` that cannot be appended to
and a solver input file that cannot be removed afterwards. -/
namespace SmgmtTests.SideEffects

/-- warning: smt: cannot write the script to `smt.dump` (/nonexistent-smgmt-dir/q.smt2) -/
#guard_msgs (substring := true) in
set_option smt.dump "/nonexistent-smgmt-dir/q.smt2" in
example (a b : Int) (h : a < b) (f : Int → Int) (hf : ∀ x y, x < y → f x < f y) : f a < f b := by
  smt

end SmgmtTests.SideEffects
