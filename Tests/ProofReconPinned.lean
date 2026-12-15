import Smgmt
/-! Proof route: a scope whose assumption has a bound variable free. cvc5 refutes
`∀ x y, f x = y` by its rewriter: `∀ x, ∀ y, y = f x` (`quant-merge-prenex`) is `∀ x, false`,
because under the binder of `x` the assumption `∀ y, y = f x` of a scope is false at
`y := f x - 1` (`instantiate`, then arithmetic), and the scope is generalised over `x`. Every
step is a local generalised over the bound variables it mentions, and a bound variable is one
local for all its occurrences: the `instantiate` step `hA (f x - 1)` was generalised over `x`
although the assumption `hA : ∀ y, y = f x` mentions that `x`, giving it the type
`∀ x, f x - 1 = f x` while its value is `fun x' => hA (f x' - 1) : ∀ x', f x' - 1 = f x` (the
kernel: "let-declaration type mismatch 's33'", or "application type mismatch congrArg … hA" with
a `Nat` guard). Such variables are now *pinned* (`Replay.recordStep`, `pinOf`): a step whose
proof mentions a local whose type has them free is not generalised over them. All of these
failed in every mode (the instance route too: `Tests/InstancesElaborated.lean`). -/

set_option smt.portfolio false
set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconPinned

example (f : Int → Int) (h : ∀ x y, f x = y) : False := by smt
example (f : Int → Int) (h : ∀ y x, f x = y) : False := by smt
example (f : Int → Int) (h : ∀ x, ∀ y, y ≠ f x → y = f x) : False := by smt
example (g : Int → Int → Int) (h : ∀ x y z, g x y = z) : False := by smt
example (f : Int → Int) (h : ∀ x y z, f x = y + z) : False := by smt
example (f g : Int → Int) (h : ∀ x y, f (g x) = y) : False := by smt
example (f : Int → Int) (h : ∀ x y, f x < y) : False := by smt
example (f : Int → Int) (h : ¬∃ x y, f x ≠ y) : False := by smt
-- (`Nat`: the range guard of `f`, "application type mismatch congrArg … hA")
example (f : Int → Nat) (h : ∀ x y, f x = y) : False := by smt
example (f : Nat → Nat) (h : ∀ x y, f x = y) : False := by smt
-- (with other facts and goals)
example (f : Int → Int) (p : Int → Prop) (hp : p 0) (h : ∀ x, p x → ∀ y, f x = y) : False := by
  smt
example (f : Int → Int) (h : ∀ x y, f x = y) (k : Int) : f k = 3 := by smt
example (f : Int → Int) (p : Prop) (h : ∀ x y, p ∨ f x = y) : p := by smt
example (f : Int → Int) (b : Bool) (h : ∀ x y, (f x = y) = b) (hb : b = true) : False := by smt

-- the default route (`auto`)
set_option smt.reconstruction "auto" in
example (f : Int → Int) (h : ∀ x y, f x = y) : False := by smt

end ProofReconPinned
