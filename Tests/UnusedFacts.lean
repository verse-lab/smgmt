import Smgmt
/-!
# Given facts that cannot be used, in the error of a failing call

A given fact (`smt [h]`, `smt only [h]`) that the translation drops is reported by the warning
"the given fact … is not used: …". The warning is logged while an attempt translates its problem,
and a failing attempt's state is dropped with its messages: before, a failing call said only
"solver returned `sat` (the goal may be false, or more lemmas are needed)" (or `unknown`, or the
counterexample), although the needed lemma had been given (lean-zip: `UInt32.toNat_ofNat`). Now
the error of a failing call names the given facts that no problem of the call used, and why
(`Budget.unusedFacts`, `withUnusedFactsNote`); a fact that a problem used is not named.

`g_eq` cannot be translated: the instance argument `[Bound n]` of `g n` depends on the bound `n`.
(`Int`, not `Nat`: cvc5 answers `unknown` on the quantified `Nat` guard of `g`.)
-/

set_option smt.portfolio false

namespace UnusedFactsTests

class Bound (n : Int) where
  bound : Int
instance (n : Int) : Bound n := ⟨n⟩
def g (n : Int) [Bound n] : Int := Bound.bound n
theorem g_eq (n : Int) : g n = n := rfl
theorem g_five : g 5 = 5 := rfl

-- `sat`
/--
error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed)
the given fact UnusedFactsTests.g_eq is not used: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
set_option smt.counterexample false in
example : g 5 = 5 := by smt only [g_eq]

-- `sat`, with the model that is not a counterexample
/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
the solver assumed
  g 5 = 0
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
the given fact UnusedFactsTests.g_eq is not used: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
example : g 5 = 5 := by smt [g_eq]

-- the certificate route alone
/--
error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed)
the given fact UnusedFactsTests.g_eq is not used: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
set_option smt.counterexample false in
set_option smt.reconstruction "proof" in
example : g 5 = 5 := by smt only [g_eq]

-- `unknown`
/--
error: smt: solver returned `unknown`
the given fact UnusedFactsTests.g_eq is not used: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
set_option smt.counterexample false in
set_option smt.timeout 1 in
example (f : Int → Int) (hf : ∀ x, f (x + 1) > f x + x * x) :
    f 1000 * f 1000 > 12345 * g 5 := by smt [g_eq]

-- success: the warning, as before
/--
warning: smt: the given fact UnusedFactsTests.g_eq is not used: smt: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
example (h : g 5 = 5) : g 5 = 5 := by smt only [g_eq]

-- only the facts that are not used are named
/--
error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed)
the given fact UnusedFactsTests.g_eq is not used: cannot translate
  UnusedFactsTests.g n
implicit/type argument depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
set_option smt.counterexample false in
example : g 5 = 6 := by smt only [g_eq, g_five]

end UnusedFactsTests
