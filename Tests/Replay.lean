import Tests.ReplayDefs
/-! A term handler (`pairwiseNe` ↦ SMT `distinct`) and its `@[smt_replay]` rules: the solver
uses the distinctness natively, and `grind` replays the proof after the rules unfold it. -/
open SmgmtTests

example (U : Type) (a b c x : U) (h : pairwiseNe [a, b, c]) (hx : x = a ∨ x = b)
    (hxc : x = c) : False := by
  smt

example (U : Type) (a b c : U) (p : U → Prop) (h : pairwiseNe [a, b, c])
    (hp : ∀ x, p x → x = a) (hb : p b) : False := by
  smt
