module

@[expose] public section
/-!
# Arithmetic lemmas for the replay of cvc5 proofs

Stated once for every linearly ordered commutative ring in `grind`'s algebraic hierarchy
(`Lean.Grind.CommRing`, `Lean.Grind.OrderedRing`), which has instances for `Int` and `Rat`, and
instantiated by unification at the step's conclusion (`Smgmt/Proof/Replay.lean`). Polynomial
normalisation (`arith_poly_norm`) uses `grind`'s reflected ring normaliser
(`Lean.Grind.CommRing.Expr.toPoly_k`), evaluated by the kernel (`poly_eq`).
-/
namespace Smgmt.Proof.Arith
open Lean.Grind Std

universe u
set_option linter.unusedSectionVars false
variable {R : Type u} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-! ### Polynomial identities by reflection -/

theorem poly_eq {α : Type u} [CommRing α] (ctx : CommRing.Context α) (a b : CommRing.Expr)
    (h : (a.sub b).toPoly_k = .num 0) : a.denote ctx = b.denote ctx := by
  have h' := CommRing.Expr.denote_toPoly ctx (a.sub b)
  rw [← CommRing.Expr.toPoly_k_eq_toPoly, h] at h'
  have e : (CommRing.Expr.sub a b).denote ctx = a.denote ctx - b.denote ctx := rfl
  rw [e] at h'
  have z : (CommRing.Poly.num 0).denote ctx = (0 : α) := by
    simp [CommRing.Poly.denote, Ring.intCast_zero]
  rw [z] at h'
  grind

/-! ### Signs -/

theorem pos_mul_nonpos_iff {c x : R} (hc : 0 < c) : (c * x ≤ 0) = (x ≤ 0) := by
  apply propext; constructor
  · intro h
    apply Classical.byContradiction; intro hx
    have : 0 < x := by grind
    have := OrderedRing.mul_pos hc this
    grind
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h (Std.le_of_lt hc)
    grind

theorem pos_mul_neg_iff {c x : R} (hc : 0 < c) : (c * x < 0) = (x < 0) := by
  apply propext; constructor
  · intro h
    apply Classical.byContradiction; intro hx
    have : 0 ≤ x := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this (Std.le_of_lt hc)
    grind
  · intro h
    exact OrderedRing.mul_neg_of_pos_of_neg hc h

theorem pos_mul_eq_zero_iff {c x : R} (hc : 0 < c) : (c * x = 0) = (x = 0) := by
  apply propext; constructor
  · intro h
    have h1 := (pos_mul_nonpos_iff hc (x := x)).mp (by grind)
    have h2 : ¬ x < 0 := fun hx => by have := (pos_mul_neg_iff hc).mpr hx; grind
    grind
  · intro h; subst h; simp [Semiring.mul_zero]

theorem neg_mul_flip {c x : R} : c * x = (-c) * (-x) := by grind

/-- normal form of a relation: `x₁ ◇ x₂` as a sign condition on `x₁ - x₂` -/
theorem le_iff_sub (a b : R) : (a ≤ b) = (a - b ≤ 0) := by apply propext; constructor <;> intro <;> grind
theorem lt_iff_sub (a b : R) : (a < b) = (a - b < 0) := by apply propext; constructor <;> intro <;> grind
theorem ge_iff_sub (a b : R) : (a ≥ b) = (-(a - b) ≤ 0) := by apply propext; constructor <;> intro <;> grind
theorem gt_iff_sub (a b : R) : (a > b) = (-(a - b) < 0) := by apply propext; constructor <;> intro <;> grind
theorem eq_iff_sub (a b : R) : (a = b) = (a - b = 0) := by apply propext; constructor <;> intro <;> grind

/-! ### `arith_poly_norm_rel`: `cx (x₁ - x₂) = cy (y₁ - y₂) ⊢ (x₁ ◇ x₂) = (y₁ ◇ y₂)` -/

section PolyNormRel
variable {cx cy x₁ x₂ y₁ y₂ : R}

private theorem sc_le (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ - x₂ ≤ 0) = (y₁ - y₂ ≤ 0) := by
  rw [← pos_mul_nonpos_iff hx (x := x₁ - x₂), h, pos_mul_nonpos_iff hy]
private theorem sc_lt (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ - x₂ < 0) = (y₁ - y₂ < 0) := by
  rw [← pos_mul_neg_iff hx (x := x₁ - x₂), h, pos_mul_neg_iff hy]
private theorem sc_eq (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ - x₂ = 0) = (y₁ - y₂ = 0) := by
  rw [← pos_mul_eq_zero_iff hx (x := x₁ - x₂), h, pos_mul_eq_zero_iff hy]
private theorem flip_h (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (-cx) * (-(x₁ - x₂)) = (-cy) * (-(y₁ - y₂)) := by
  rw [← neg_mul_flip, ← neg_mul_flip, h]
private theorem sc_neg_le (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (-(x₁ - x₂) ≤ 0) = (-(y₁ - y₂) ≤ 0) := by
  have h' : cx * (-(x₁ - x₂)) = cy * (-(y₁ - y₂)) := by rw [Ring.mul_neg, Ring.mul_neg, h]
  rw [← pos_mul_nonpos_iff hx (x := -(x₁ - x₂)), h', pos_mul_nonpos_iff hy]
private theorem sc_neg_lt (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (-(x₁ - x₂) < 0) = (-(y₁ - y₂) < 0) := by
  have h' : cx * (-(x₁ - x₂)) = cy * (-(y₁ - y₂)) := by rw [Ring.mul_neg, Ring.mul_neg, h]
  rw [← pos_mul_neg_iff hx (x := -(x₁ - x₂)), h', pos_mul_neg_iff hy]

theorem rel_le_pos (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := by rw [le_iff_sub x₁, le_iff_sub y₁]; exact sc_le hx hy h
theorem rel_lt_pos (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := by rw [lt_iff_sub x₁, lt_iff_sub y₁]; exact sc_lt hx hy h
theorem rel_ge_pos (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := by rw [ge_iff_sub x₁, ge_iff_sub y₁]; exact sc_neg_le hx hy h
theorem rel_gt_pos (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := by rw [gt_iff_sub x₁, gt_iff_sub y₁]; exact sc_neg_lt hx hy h
theorem rel_eq_pos (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := by rw [eq_iff_sub x₁, eq_iff_sub y₁]; exact sc_eq hx hy h

private theorem negpos {c : R} (h : c < 0) : 0 < -c := by grind
private theorem neg_both (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (-cx) * (x₁ - x₂) = (-cy) * (y₁ - y₂) := by rw [Ring.neg_mul, Ring.neg_mul, h]

theorem rel_le_neg (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := rel_le_pos (negpos hx) (negpos hy) (neg_both h)
theorem rel_lt_neg (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := rel_lt_pos (negpos hx) (negpos hy) (neg_both h)
theorem rel_ge_neg (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := rel_ge_pos (negpos hx) (negpos hy) (neg_both h)
theorem rel_gt_neg (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := rel_gt_pos (negpos hx) (negpos hy) (neg_both h)
theorem rel_eq_neg (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_pos (negpos hx) (negpos hy) (neg_both h)
/-- `=` with factors of different signs -/
theorem rel_eq_mixed (hx : 0 < cx) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := by
  have h' : cx * (x₁ - x₂) = (-cy) * (y₂ - y₁) := by
    rw [h, Ring.neg_mul, ← Ring.mul_neg]; congr 1; grind
  rw [rel_eq_pos hx (negpos hy) h']
  apply propext; constructor <;> intro <;> grind
theorem rel_eq_mixed' (hx : cx < 0) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := by
  have h' := rel_eq_mixed hy hx h.symm
  rw [h']
end PolyNormRel

/-! ### `arith_sum_ub`: sums of bounds -/
section SumUb
variable {a b c d : R}
theorem add_lt_lt (h₁ : a < b) (h₂ : c < d) : a + c < b + d := by grind
theorem add_lt_le (h₁ : a < b) (h₂ : c ≤ d) : a + c < b + d := by grind
theorem add_lt_eq (h₁ : a < b) (h₂ : c = d) : a + c < b + d := by grind
theorem add_le_lt (h₁ : a ≤ b) (h₂ : c < d) : a + c < b + d := by grind
theorem add_le_le (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by grind
theorem add_le_eq (h₁ : a ≤ b) (h₂ : c = d) : a + c ≤ b + d := by grind
theorem add_eq_lt (h₁ : a = b) (h₂ : c < d) : a + c < b + d := by grind
theorem add_eq_le (h₁ : a = b) (h₂ : c ≤ d) : a + c ≤ b + d := by grind
theorem add_eq_eq (h₁ : a = b) (h₂ : c = d) : a + c = b + d := by grind
theorem le_of_eq' (h : a = b) : a ≤ b := by grind
end SumUb

/-! ### `arith_mult_pos` / `arith_mult_neg` -/
section Mult
variable {m l r : R}
theorem mult_pos_lt : m > 0 ∧ l < r → m * l < m * r := fun ⟨h, h'⟩ => by
  have := OrderedRing.mul_lt_mul_of_pos_left h' h; exact this
theorem mult_pos_le : m > 0 ∧ l ≤ r → m * l ≤ m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_le_mul_of_nonneg_left h' (Std.le_of_lt h)
theorem mult_pos_eq : m > 0 ∧ l = r → m * l = m * r := fun ⟨_, h'⟩ => by rw [h']
theorem mult_pos_ge : m > 0 ∧ l ≥ r → m * l ≥ m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_le_mul_of_nonneg_left h' (Std.le_of_lt h)
theorem mult_pos_gt : m > 0 ∧ l > r → m * l > m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_lt_mul_of_pos_left h' h
theorem mult_neg_lt : m < 0 ∧ l < r → m * l > m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_lt_mul_of_neg_left h' h
theorem mult_neg_le : m < 0 ∧ l ≤ r → m * l ≥ m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_le_mul_of_nonpos_left h' (Std.le_of_lt h)
theorem mult_neg_eq : m < 0 ∧ l = r → m * l = m * r := fun ⟨_, h'⟩ => by rw [h']
theorem mult_neg_ge : m < 0 ∧ l ≥ r → m * l ≤ m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_le_mul_of_nonpos_left h' (Std.le_of_lt h)
theorem mult_neg_gt : m < 0 ∧ l > r → m * l < m * r := fun ⟨h, h'⟩ =>
  OrderedRing.mul_lt_mul_of_neg_left h' h
end Mult

/-! ### Rewrite rules of relations -/
section Elim
variable (t s : R)
theorem elim_gt : (t > s) = ¬(s ≥ t) := by apply propext; constructor <;> intro <;> grind
theorem elim_lt : (t < s) = ¬(t ≥ s) := by apply propext; constructor <;> intro <;> grind
theorem geq_norm1 : (t ≥ s) = (t - s ≥ 0) := by apply propext; constructor <;> intro <;> grind
theorem eq_elim : (t = s) = (t ≥ s ∧ t ≤ s) := by apply propext; constructor <;> intro <;> grind
theorem not_le_gt : (¬t ≤ s) = (t > s) := by apply propext; constructor <;> intro <;> grind
theorem not_lt_ge : (¬t < s) = (t ≥ s) := by apply propext; constructor <;> intro <;> grind
end Elim

/-! ### Integer-only rules -/
section IntRules
variable (t s c : Int)
theorem int_elim_gt : (t > s) = (t ≥ s + 1) := by apply propext; omega
theorem int_elim_lt : (t < s) = (s ≥ t + 1) := by apply propext; omega
theorem int_leq_norm : (t ≤ s) = ¬(t ≥ s + 1) := by apply propext; omega
theorem int_geq_tighten : (¬(t ≥ s)) = (s ≥ t + 1) := by apply propext; omega
theorem int_tight_ub {i c c' : Int} (h : i < c) (hc : c - 1 = c') : i ≤ c' := by omega
theorem int_tight_lb {i c c' : Int} (h : i > c) (hc : c + 1 = c') : i ≥ c' := by omega
end IntRules

/-! ### `arith_mult_sign`: signs of monomials -/
section Sign
variable {P x : R}
theorem sgn_pp (hP : 0 < P) (hx : 0 < x) : 0 < P * x := OrderedRing.mul_pos hP hx
theorem sgn_pn (hP : 0 < P) (hx : x < 0) : P * x < 0 := OrderedRing.mul_neg_of_pos_of_neg hP hx
theorem sgn_np (hP : P < 0) (hx : 0 < x) : P * x < 0 := OrderedRing.mul_neg_of_neg_of_pos hP hx
theorem sgn_nn (hP : P < 0) (hx : x < 0) : 0 < P * x := OrderedRing.mul_pos_of_neg_of_neg hP hx
theorem sq_pos' (hx : ¬x = 0) : 0 < x * x := by
  have : x < 0 ∨ 0 < x := by grind
  rcases this with h | h
  · exact OrderedRing.mul_pos_of_neg_of_neg h h
  · exact OrderedRing.mul_pos h h
theorem sgn_pair_p (hP : 0 < P) (hx : ¬x = 0) : 0 < P * x * x := by
  rw [Semiring.mul_assoc]; exact OrderedRing.mul_pos hP (sq_pos' hx)
theorem sgn_pair_n (hP : P < 0) (hx : ¬x = 0) : P * x * x < 0 := by
  rw [Semiring.mul_assoc]; exact OrderedRing.mul_neg_of_neg_of_pos hP (sq_pos' hx)
end Sign


/-! ### The lemmas at `Int` and `Rat` (their own instances: no unification through `grind`'s
instance projections when a step is replayed) -/

section PolyNormRel_int
variable {cx cy x₁ x₂ y₁ y₂ : Int}
theorem rel_le_pos_int (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := rel_le_pos hx hy h
theorem rel_lt_pos_int (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := rel_lt_pos hx hy h
theorem rel_ge_pos_int (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := rel_ge_pos hx hy h
theorem rel_gt_pos_int (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := rel_gt_pos hx hy h
theorem rel_eq_pos_int (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_pos hx hy h
theorem rel_le_neg_int (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := rel_le_neg hx hy h
theorem rel_lt_neg_int (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := rel_lt_neg hx hy h
theorem rel_ge_neg_int (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := rel_ge_neg hx hy h
theorem rel_gt_neg_int (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := rel_gt_neg hx hy h
theorem rel_eq_neg_int (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_neg hx hy h
theorem rel_eq_mixed_int (hx : 0 < cx) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_mixed hx hy h
theorem rel_eq_mixed'_int (hx : cx < 0) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_mixed' hx hy h
end PolyNormRel_int

section SumUb_int
variable {a b c d : Int}
theorem add_lt_lt_int (h₁ : a < b) (h₂ : c < d) : a + c < b + d := add_lt_lt h₁ h₂
theorem add_lt_le_int (h₁ : a < b) (h₂ : c ≤ d) : a + c < b + d := add_lt_le h₁ h₂
theorem add_lt_eq_int (h₁ : a < b) (h₂ : c = d) : a + c < b + d := add_lt_eq h₁ h₂
theorem add_le_lt_int (h₁ : a ≤ b) (h₂ : c < d) : a + c < b + d := add_le_lt h₁ h₂
theorem add_le_le_int (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := add_le_le h₁ h₂
theorem add_le_eq_int (h₁ : a ≤ b) (h₂ : c = d) : a + c ≤ b + d := add_le_eq h₁ h₂
theorem add_eq_lt_int (h₁ : a = b) (h₂ : c < d) : a + c < b + d := add_eq_lt h₁ h₂
theorem add_eq_le_int (h₁ : a = b) (h₂ : c ≤ d) : a + c ≤ b + d := add_eq_le h₁ h₂
theorem add_eq_eq_int (h₁ : a = b) (h₂ : c = d) : a + c = b + d := add_eq_eq h₁ h₂
theorem le_of_eq'_int (h : a = b) : a ≤ b := le_of_eq' h
end SumUb_int

section Mult_int
variable {m l r : Int}
theorem mult_pos_lt_int : m > 0 ∧ l < r → m * l < m * r := mult_pos_lt
theorem mult_pos_le_int : m > 0 ∧ l ≤ r → m * l ≤ m * r := mult_pos_le
theorem mult_pos_eq_int : m > 0 ∧ l = r → m * l = m * r := mult_pos_eq
theorem mult_pos_ge_int : m > 0 ∧ l ≥ r → m * l ≥ m * r := mult_pos_ge
theorem mult_pos_gt_int : m > 0 ∧ l > r → m * l > m * r := mult_pos_gt
theorem mult_neg_lt_int : m < 0 ∧ l < r → m * l > m * r := mult_neg_lt
theorem mult_neg_le_int : m < 0 ∧ l ≤ r → m * l ≥ m * r := mult_neg_le
theorem mult_neg_eq_int : m < 0 ∧ l = r → m * l = m * r := mult_neg_eq
theorem mult_neg_ge_int : m < 0 ∧ l ≥ r → m * l ≤ m * r := mult_neg_ge
theorem mult_neg_gt_int : m < 0 ∧ l > r → m * l < m * r := mult_neg_gt
end Mult_int

section Elim_int
variable (t s : Int)
theorem elim_gt_int : (t > s) = ¬(s ≥ t) := elim_gt t s
theorem elim_lt_int : (t < s) = ¬(t ≥ s) := elim_lt t s
theorem geq_norm1_int : (t ≥ s) = (t - s ≥ 0) := geq_norm1 t s
theorem eq_elim_int : (t = s) = (t ≥ s ∧ t ≤ s) := eq_elim t s
end Elim_int

section Sign_int
variable {P x : Int}
theorem sgn_pp_int (hP : 0 < P) (hx : 0 < x) : 0 < P * x := sgn_pp hP hx
theorem sgn_pn_int (hP : 0 < P) (hx : x < 0) : P * x < 0 := sgn_pn hP hx
theorem sgn_np_int (hP : P < 0) (hx : 0 < x) : P * x < 0 := sgn_np hP hx
theorem sgn_nn_int (hP : P < 0) (hx : x < 0) : 0 < P * x := sgn_nn hP hx
theorem sq_pos'_int (hx : ¬x = 0) : 0 < x * x := sq_pos' hx
theorem sgn_pair_p_int (hP : 0 < P) (hx : ¬x = 0) : 0 < P * x * x := sgn_pair_p hP hx
theorem sgn_pair_n_int (hP : P < 0) (hx : ¬x = 0) : P * x * x < 0 := sgn_pair_n hP hx
end Sign_int

section PolyNormRel_rat
variable {cx cy x₁ x₂ y₁ y₂ : Rat}
theorem rel_le_pos_rat (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := rel_le_pos hx hy h
theorem rel_lt_pos_rat (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := rel_lt_pos hx hy h
theorem rel_ge_pos_rat (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := rel_ge_pos hx hy h
theorem rel_gt_pos_rat (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := rel_gt_pos hx hy h
theorem rel_eq_pos_rat (hx : 0 < cx) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_pos hx hy h
theorem rel_le_neg_rat (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≤ x₂) = (y₁ ≤ y₂) := rel_le_neg hx hy h
theorem rel_lt_neg_rat (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ < x₂) = (y₁ < y₂) := rel_lt_neg hx hy h
theorem rel_ge_neg_rat (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ ≥ x₂) = (y₁ ≥ y₂) := rel_ge_neg hx hy h
theorem rel_gt_neg_rat (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ > x₂) = (y₁ > y₂) := rel_gt_neg hx hy h
theorem rel_eq_neg_rat (hx : cx < 0) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_neg hx hy h
theorem rel_eq_mixed_rat (hx : 0 < cx) (hy : cy < 0) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_mixed hx hy h
theorem rel_eq_mixed'_rat (hx : cx < 0) (hy : 0 < cy) (h : cx * (x₁ - x₂) = cy * (y₁ - y₂)) :
    (x₁ = x₂) = (y₁ = y₂) := rel_eq_mixed' hx hy h
end PolyNormRel_rat

section SumUb_rat
variable {a b c d : Rat}
theorem add_lt_lt_rat (h₁ : a < b) (h₂ : c < d) : a + c < b + d := add_lt_lt h₁ h₂
theorem add_lt_le_rat (h₁ : a < b) (h₂ : c ≤ d) : a + c < b + d := add_lt_le h₁ h₂
theorem add_lt_eq_rat (h₁ : a < b) (h₂ : c = d) : a + c < b + d := add_lt_eq h₁ h₂
theorem add_le_lt_rat (h₁ : a ≤ b) (h₂ : c < d) : a + c < b + d := add_le_lt h₁ h₂
theorem add_le_le_rat (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := add_le_le h₁ h₂
theorem add_le_eq_rat (h₁ : a ≤ b) (h₂ : c = d) : a + c ≤ b + d := add_le_eq h₁ h₂
theorem add_eq_lt_rat (h₁ : a = b) (h₂ : c < d) : a + c < b + d := add_eq_lt h₁ h₂
theorem add_eq_le_rat (h₁ : a = b) (h₂ : c ≤ d) : a + c ≤ b + d := add_eq_le h₁ h₂
theorem add_eq_eq_rat (h₁ : a = b) (h₂ : c = d) : a + c = b + d := add_eq_eq h₁ h₂
theorem le_of_eq'_rat (h : a = b) : a ≤ b := le_of_eq' h
end SumUb_rat

section Mult_rat
variable {m l r : Rat}
theorem mult_pos_lt_rat : m > 0 ∧ l < r → m * l < m * r := mult_pos_lt
theorem mult_pos_le_rat : m > 0 ∧ l ≤ r → m * l ≤ m * r := mult_pos_le
theorem mult_pos_eq_rat : m > 0 ∧ l = r → m * l = m * r := mult_pos_eq
theorem mult_pos_ge_rat : m > 0 ∧ l ≥ r → m * l ≥ m * r := mult_pos_ge
theorem mult_pos_gt_rat : m > 0 ∧ l > r → m * l > m * r := mult_pos_gt
theorem mult_neg_lt_rat : m < 0 ∧ l < r → m * l > m * r := mult_neg_lt
theorem mult_neg_le_rat : m < 0 ∧ l ≤ r → m * l ≥ m * r := mult_neg_le
theorem mult_neg_eq_rat : m < 0 ∧ l = r → m * l = m * r := mult_neg_eq
theorem mult_neg_ge_rat : m < 0 ∧ l ≥ r → m * l ≤ m * r := mult_neg_ge
theorem mult_neg_gt_rat : m < 0 ∧ l > r → m * l < m * r := mult_neg_gt
end Mult_rat

section Elim_rat
variable (t s : Rat)
theorem elim_gt_rat : (t > s) = ¬(s ≥ t) := elim_gt t s
theorem elim_lt_rat : (t < s) = ¬(t ≥ s) := elim_lt t s
theorem geq_norm1_rat : (t ≥ s) = (t - s ≥ 0) := geq_norm1 t s
theorem eq_elim_rat : (t = s) = (t ≥ s ∧ t ≤ s) := eq_elim t s
end Elim_rat

section Sign_rat
variable {P x : Rat}
theorem sgn_pp_rat (hP : 0 < P) (hx : 0 < x) : 0 < P * x := sgn_pp hP hx
theorem sgn_pn_rat (hP : 0 < P) (hx : x < 0) : P * x < 0 := sgn_pn hP hx
theorem sgn_np_rat (hP : P < 0) (hx : 0 < x) : P * x < 0 := sgn_np hP hx
theorem sgn_nn_rat (hP : P < 0) (hx : x < 0) : 0 < P * x := sgn_nn hP hx
theorem sq_pos'_rat (hx : ¬x = 0) : 0 < x * x := sq_pos' hx
theorem sgn_pair_p_rat (hP : 0 < P) (hx : ¬x = 0) : 0 < P * x * x := sgn_pair_p hP hx
theorem sgn_pair_n_rat (hP : P < 0) (hx : ¬x = 0) : P * x * x < 0 := sgn_pair_n hP hx
end Sign_rat

end Smgmt.Proof.Arith
