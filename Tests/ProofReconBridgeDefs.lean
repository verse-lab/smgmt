import Smgmt
/-! Proof route: bridges through the translation's unfoldings of user definitions, without the
bridge tactic (`smt.proofFallback false`). A fact `P` whose translation went through an unfolding
is read back as the unfolded form; the bridge `P = R(translation)` unfolds the same way. -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconBridgeDefs

/-! `@[smt_inline]` equations (`theoryApp?`): `iabs x` is translated as its `if`. Before: "cannot
bridge goal: ¬iabs (x + y) ≤ iabs x + iabs y to ¬(if x + y < 0 then …) ≤ …" (`ext_h_abs_1/2`). -/
def iabs (x : Int) : Int := if x < 0 then -x else x
theorem iabs_def (x : Int) : iabs x = if x < 0 then -x else x := rfl
attribute [local smt_inline] iabs_def

example (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by smt
example (x : Int) (h : iabs x = 0) : x = 0 := by smt

-- a definition inlined by its unfolding equation, nested inline equations
@[smt_inline] def clamp (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x
example (lo hi x : Int) (h : lo ≤ hi) : lo ≤ clamp lo hi x ∧ clamp lo hi (iabs x) ≤ hi := by smt

-- a `Prop`-valued inline equation (`↔`)
def Small (x : Int) : Prop := -3 < x ∧ x < 3
theorem small_iff (x : Int) : Small x ↔ -3 < x ∧ x < 3 := Iff.rfl
attribute [local smt_inline] small_iff
example (x : Int) (h : Small x) : ¬Small (x + 10) := by smt

/-! A `Prop`-valued definition unfolded to expose a `∀` (`unfoldPiHead`: hypotheses, given facts):
`h : IsPerm xs ys` is translated as `∀ a, cnt a xs = cnt a ys`. Before: "cannot bridge H1_h:
IsPerm xs ys to ∀ (a!0 : Int), ↑(cnt a!0 xs) = ↑(cnt a!0 ys)" (`ext_bag_2/3`). -/
def cnt (a : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + cnt a xs
def IsPerm (l₁ l₂ : List Int) : Prop := ∀ a, cnt a l₁ = cnt a l₂

example (xs ys : List Int) (a : Int) (h : IsPerm xs ys) : cnt a xs = cnt a ys := by smt
example (xs ys : List Int) (a : Int) (h : IsPerm xs ys) : cnt a (a :: xs) = cnt a ys + 1 := by
  smt [cnt]
-- a definition in terms of another one (unfolded twice)
def IsPerm' (l₁ l₂ : List Int) : Prop := IsPerm l₁ l₂
example (xs ys : List Int) (h : IsPerm' xs ys) (h' : cnt 0 xs = 1) : cnt 0 ys = 1 := by smt

/-! Equation lemmas and facts with a proof argument: `headPos xs h` (the reading erases `h`:
`if h : ∀ i, … then headPos xs h else Classical.ofNonempty`). The premise `h` of the fact is
used by its body (the premise's proof substituted into it since the proof-argument fix, `bridgeFact`). Before:
"cannot bridge L2_headPos.eq_1: ∀ (a : Nat) (tail : List Nat) (h_2 : …), headPos (a :: tail) h_2
= a to …" (xeval `gt_15700_L18`). -/
def headPos (xs : List Nat) (h : ∀ i, i < xs.length → 0 < xs[i]!) : Nat :=
  match xs with
  | a :: _ => a
  | [] => 1

example (xs : List Nat) (h : ∀ i, i < xs.length → 0 < xs[i]!) (hx : xs = [3]) :
    headPos xs h = 3 := by
  smt [headPos]

/-! Congruence through a proof argument whose type changes with the other arguments: the
reading of `(a.set i v hi)[j]` replaces `i : Nat` by `Int.toNat ↑i` and `a.set …` by an `if`, so
the proofs `hi`, `hj` are of other types (`mkCongrSimp?` casts them, since the proof-argument fix). Before: the
function `Array.set a` is dependent, `congr` failed (the bridge tactic, 0.33–0.58 s, in
`ext_index_5`). -/
example (a : Array Int) (i : Nat) (v : Int) (hi : i < a.size) (hv : 0 ≤ v)
    (hall : ∀ j (hj : j < a.size), 0 ≤ a[j]) :
    ∀ j (hj : j < a.size), 0 ≤ (a.set i v hi)[j]'(by simpa using hj) := by
  smt [Array.getElem_set, Array.size_set]
-- an equation lemma with dependent premises (bridged as a fact: `bridgeFact`)
example (a : Array Int) (i j : Nat) (v : Int) (hi : i < a.size) (hj : j < (a.set i v hi).size)
    (hne : i ≠ j) (hj' : j < a.size) (h0 : a[j] = 7) : (a.set i v hi)[j] = 7 := by
  smt [Array.getElem_set]

end ProofReconBridgeDefs
