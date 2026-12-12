import Smgmt
/-! Instances at cvc5's purification skolems (`SExpr.unSkolem`). cvc5 solves `f (ite c a b)`
(an `if` of a non-Boolean sort under an uninterpreted function; also a non-linear `div`/`mod`) as
`f k` with a skolem `k = ite c a b`, and reports its instances at `k`. Printed with
`--print-skolem-definitions` as `(@purify (ite c a b))`, they are mapped back to the `if`s of the
problem (`toLean`; cvc5 rewrites the conditions, e.g. `q = p ∧ p = q` to `p = q`).

`smt.ematchFallback false`: only the ground replay of the solver's instances, which before
needed every instance (they were dropped as solver-internal; `grind`'s E-matching often covered
for them, but not on a mutual-exclusion protocol's VCs, `Tests/PurifySeq.lean`). -/

set_option linter.unusedVariables false
set_option smt.ematchFallback false

namespace SmgmtTests.Purify

-- 1. an `if` of an abstract sort under uninterpreted functions
theorem t1 (S : Type) (len : S → Int) (app : S → Int → S) (tl : S → S) (a b : S) (c : Prop)
    [Decidable c] (h1 : ∀ s x, len (app s x) = len s + 1) (h2 : ∀ s, 0 ≤ len s) :
    0 < len (app (if c then tl a else b) 5) := by smt

-- 2. the condition is rewritten by cvc5 (`q = p ∧ p = q` ↦ `p = q`)
theorem t2 (S : Type) (len : S → Int) (app : S → Int → S) (tl : S → S) (net : Int → Int → S)
    (p q : Int) (h1 : ∀ s x, len (app s x) = len s + 1) (h2 : ∀ s, 0 ≤ len s) :
    0 < len (app (if q = p ∧ p = q then tl (net q p) else net p q) 0) := by smt

-- 3. nested `if`s, a structure, sequence-style axioms (a message-passing protocol VC)
structure Msg where
  tag : Int
  clock : Int

theorem t3 (S : Type) (len : S → Int) (at_ : S → Int → Msg) (app : S → Msg → S) (tl : S → S)
    (net : Int → Int → S) (p q P Q I : Int)
    (hlen : ∀ s, 0 ≤ len s)
    (happ : ∀ s x, len (app s x) = len s + 1)
    (hat : ∀ s x i, 1 ≤ i → i ≤ len s → at_ (app s x) i = at_ s i)
    (hlast : ∀ s x, at_ (app s x) (len s + 1) = x)
    (htl : ∀ s, 0 < len s → len (tl s) = len s - 1)
    (htla : ∀ s i, 1 ≤ i → i < len s → at_ (tl s) i = at_ s (i + 1))
    (inv : ∀ P Q I, 1 ≤ I → I ≤ len (net P Q) → (at_ (net P Q) I).tag = 0 → 0 < (at_ (net P Q) I).clock)
    (hqp : q ≠ p) (hne : 0 < len (net q p))
    (hI1 : 1 ≤ I)
    (hI2 : I ≤ len (if p = P ∧ q = Q then app (if q = p ∧ p = q then tl (net q p) else net p q) ⟨1, 0⟩
      else if q = P ∧ p = Q then tl (net q p) else net P Q))
    (hI : (at_ (if p = P ∧ q = Q then app (if q = p ∧ p = q then tl (net q p) else net p q) ⟨1, 0⟩
      else if q = P ∧ p = Q then tl (net q p) else net P Q) I).tag = 0) :
    0 < (at_ (if p = P ∧ q = Q then app (if q = p ∧ p = q then tl (net q p) else net p q) ⟨1, 0⟩
      else if q = P ∧ p = Q then tl (net q p) else net P Q) I).clock := by smt

-- 4. a non-linear `div`/`mod` under an uninterpreted function (purified, expanded by cvc5)
theorem t4 (f : Int → Int) (a b : Int) (h : ∀ x, 0 ≤ f x) (hb : b ≠ 0) :
    0 ≤ f (a / b) + f (a % b) := by smt

-- 5. an `if` of `Int` under an uninterpreted function
theorem t5 (g : Int → Int) (x y : Int) (h : ∀ z, g z > z) : g (if x < y then x else y) > min x y - 1 := by smt

-- the solver terms (as cvc5 1.3.2 prints them with `--print-skolem-definitions`)
open Smgmt in
def unSk (s : String) : String :=
  match SExpr.parseAll s with
  | .ok #[t] => t.unSkolem.toString
  | _ => "?"

#guard unSk "(th_seqLen (@purify (ite (= p q) (tl a) b)))" == "(th_seqLen (ite (= p q) (tl a) b))"
#guard unSk "(f (@purify (ite (= (g 1) 0) (@int_div_by_zero 3) (div_total 3 (g 1)))))" == "(f (div 3 (g 1)))"
#guard unSk "(f (@purify (ite (= b 0) (@mod_by_zero a) (mod_total a b))))" == "(f (mod a b))"
#guard Smgmt.isArbitraryElem (unSk "(@ground_term sort_to_term(U))")
#guard Smgmt.isSolverInternal (unSk "(@quantifiers_skolemize (forall ((x U)) (p x)) 0)")
#guard (unSk "(+ 1 @purify_3)") == "(+ 1 @purify_3)"

end SmgmtTests.Purify
