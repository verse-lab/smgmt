import Smgmt
/-! Exhaustiveness of enumerations (`exhaustivenessFact`). `smt.datatypes "axioms"` sent
injectivity and distinctness of constructors, but not that a value of an enumeration is one of
its constructors, so the true `m ≠ .Req → m ≠ .Ack → m = .Rel` got `sat` (a message-passing protocol VC
over a message-type enumeration). Now an enumeration gets the proved fact
`∀ x, x = c₁ ∨ … ∨ x = cₙ`; with `smt.datatypes "smt"` the solver proved these goals, but the
replay failed (`grind` does not case-split on `m`): enumerations now get the same encoding there. -/

set_option linter.unusedVariables false

namespace SmgmtTests.Exhaustive

inductive MT | Req | Ack | Rel

theorem enum (m : MT) (h1 : m ≠ .Req) (h2 : m ≠ .Ack) : m = .Rel := by smt

-- through a structure field and a predicate (as in the VC)
structure Msg where
  kind : MT
  val : Int

theorem field (f : Int → Msg) (p : MT → Prop) (hR : p .Req) (hA : p .Ack) (hL : p .Rel) :
    ∀ i, p (f i).kind := by smt

-- a parameterised enumeration
inductive E (α : Type) | a | b | c

theorem param (α : Type) (m : E α) (h1 : m ≠ .a) (h2 : m ≠ .b) : m = .c := by smt

-- one constructor
inductive U | u

theorem unit (x y : U) : x = y := by smt

-- a larger one, under a function
inductive St | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10

theorem large (st : Nat → St) (n : Nat) (h : ∀ k, st k ≠ .s0 ∧ st k ≠ .s1 ∧ st k ≠ .s2 ∧
    st k ≠ .s3 ∧ st k ≠ .s4 ∧ st k ≠ .s5 ∧ st k ≠ .s6 ∧ st k ≠ .s7 ∧ st k ≠ .s8 ∧ st k ≠ .s9) :
    st (n + 1) = .s10 := by smt

-- with SMT-LIB datatypes
set_option smt.datatypes "smt" in
theorem enumDt (m : MT) (h1 : m ≠ .Req) (h2 : m ≠ .Ack) : m = .Rel := by smt

-- still no proof of a false goal
theorem falseGoal (m : MT) (h1 : m ≠ .Req) : True := by
  fail_if_success have : m = .Rel := by smt
  trivial

end SmgmtTests.Exhaustive
