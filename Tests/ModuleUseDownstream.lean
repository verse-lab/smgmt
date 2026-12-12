module
import Smgmt
import Tests.ModuleUse
meta import Smgmt.Core
/-! A `module` importing `Smgmt` (the keyword `smt`) and another module that uses the library
(`Tests/ModuleUse.lean`): its global `@[smt]` lemmas and its `smt_theory` are in effect here; a
programmatic handler is a `meta def` (`meta import Smgmt.Core`), as everything the tactic runs at
elaboration time. -/

namespace SmgmtTests.ModuleUseDownstream
open SmgmtTests.ModuleUse Smgmt

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smt
example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt

-- the `@[smt]` lemmas of the imported module
example (l : Light) : l.next.next.next = l := by smt

-- its theory
example (m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x := by smt

-- its public theorem
example (x y z : Int) (h1 : x < y) (h2 : y < z) : x + 2 ≤ z := by smt [trans_lt]

-- a handler declared in a module
def pairDistinct (a b c : Int) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
theorem pairDistinct_iff (a b c : Int) : pairDistinct a b c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := Iff.rfl
attribute [smt_replay] pairDistinct_iff

@[smt_handler pairDistinct] meta def pairDistinctHandler : SmtHandler := fun ctx e => do
  let #[a, b, c] := e.getAppArgs | return none
  return some (.list [.atom "distinct", ← ctx.trans a, ← ctx.trans b, ← ctx.trans c])

example (x y z : Int) (h : pairDistinct x y z) (h1 : x = 1) : z ≠ 1 := by smt

end SmgmtTests.ModuleUseDownstream
