import Smgmt
/-! Arithmetic rules of cvc5's certificates whose reconstruction was missing (the per-step
fallback tactics failed too). Proof mode without fallbacks: each step by its own reconstruction. -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

/-! ## `arith_poly_norm_rel` between an `Int` relation and its `Rat` form

cvc5 concludes `(2 * x ≥ 1) = (↑x ≥ 1/2)` from `-1/2 * to_real (2 * x - 1) = -1 * (to_real x - 1/2)`
(the `Int` difference wrapped in `to_real`); the scaling factors are `Rat` constants, whose signs
`decide` did not evaluate (xeval `gt_ground_pat_issue_L42`, ext `ext_h_abs_3`, `ext_hof_4`). -/

example (x : Int) (h : 2 * x ≥ 1) : x ≥ 1 := by smt
example (a : Int) (h : a ≥ -a + 1) : a > 0 := by smt
example (a : Int) (h : (if a ≤ -a then -a else a) < 1) : a = 0 := by smt
example (x : Int) : (if x ≤ -x then -x else x) = (if x < 0 then -x else x) := by smt
-- (with `y / 2`)
example (xs : List Int) (y : Int) (h : y ∈ xs.map (fun x => 2 * x)) : y % 2 = 0 := by
  smt [List.mem_map]

/-! ## `arith_mult_abs_comparison`

`|n| > |i| ⊢ |n * n| > |i * i|` (`|x|` read `if x < 0 then -x else x`), the premises
`|tᵢ| > |sᵢ|` or `|tᵢ| = |sᵢ| ∧ tᵢ ≠ 0` (ext `ext_nonlin_2`, xeval `gt_11515_L43`). -/

-- (both forms: `|n| > |i| ⊢ |n n| > |i i|`, `|n| > |1|, |n| = |n| ∧ n ≠ 0 ⊢ |n n| > |1 n|`)
example (i n : Int) (h0 : 0 ≤ i) (h : i < n) : i * i < n * n + 1 := by smt
example (i n : Int) (h : (if n < 0 then -n else n) > (if i < 0 then -i else i)) :
    (if n * n < 0 then -(n * n) else n * n) > (if i * i < 0 then -(i * i) else i * i) := by smt
example (a b c : Int) (h : a > b) (hb : b ≥ 0) (hc : c > 0) : a * c > b * c := by smt
example (a b : Rat) (h : a > b) (hb : b ≥ 0) : a * a > b * b := by smt
