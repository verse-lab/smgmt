import Smgmt
/-!
# SMT-LIB names (verse-lab/smgmt#2, #3)

Every symbol of the script comes from one namespace. A symbol that is not a bound variable comes
from the registry `TransState.usedNames` (`freshName`, `freshSymbol`): declared sorts and
functions, datatypes, constructors, selectors, `:named` labels and `:qid`s, the helper symbols
`lam`, `ap_…`, `Fun_…`, `cast_…`, `….ctorIdx`, the ground check's labels and constants, the
abstracted unsat core's atoms; its name never contains `!` (`sanitizeSymbol` replaces it). A bound
variable's name always contains `!`: `name!k` with the translation's counter `k`
(`boundVarName`), `x{i}!` in the axioms of the encoding (`axVar`). Before, bound variables, labels
and the encoding's axiom variables were built by hand:

* a local `x!0` was captured by the binder `x!0` of `∃ x` (#2):
  `(forall ((x!0 Int)) … (= x!0 (+ x!0 1)))`;
* a local `goal` clashed with the negated goal's label `goal` (#3; cvc5: "Symbol 'goal'
  previously declared as a variable"), a local `H0_h` with the label of the hypothesis `h`;
* a local function `x0 : Nat → Nat` was captured by the variable `x0` of its range axiom
  `(forall ((x0 Int)) (>= (x0 x0) 0))` (ill-sorted);
* the ground check's labels `I0, I1, …` and constants `smgmt_arb_0, …` and the abstracted unsat
  core's atoms `_smt_qa0, …` could be the symbols of locals of those names.

Each goal is proved with both reconstruction routes (`smt_routes`); false variants give clean,
kernel-checked counterexamples.
-/

set_option smt.portfolio false
set_option smt.counterexampleTimeout 20000
set_option smt.counterexampleUnknownTimeout 5000

namespace SmgmtTests.Names

open Lean Elab Tactic in
/-- `smt` with the proof route and, from the same state, with the instance route: both must
close the goal. -/
elab "smt_routes" : tactic => do
  let s ← saveState
  withOptions (·.set `smt.reconstruction "proof") (evalTactic (← `(tactic| smt)))
  s.restore
  withOptions (·.set `smt.reconstruction "instances") (evalTactic (← `(tactic| smt)))

/-! ## The issues -/

-- #2
example (x!0 : Nat) : ∃ x : Nat, x = x!0 + 1 := by smt_routes
example (x!0 : Nat) : ∃ x : Nat, x = x!0 + 1 := by smt
-- #3
example (goal : Bool) : goal = goal := by smt_routes
example (goal : Bool) : goal = goal := by smt

/-! ## Locals named like bound variables -/

-- (the fact's binder `x!0` captured the local `x!0`: `∀ x, f x = x`)
example (x!0 : Int) (f : Int → Int) (h : ∀ x, f x = x!0) : f 1 = x!0 := by smt_routes
example (x!0 x!1 : Int) (f : Int → Int → Int) (h : ∀ x y, f x y = x!0 + y) :
    f 1 x!1 = x!0 + x!1 := by smt_routes
example (x!0 x!1 x!2 : Int) (h : x!0 < x!1) (h' : x!1 < x!2) : ∃ x : Int, x!0 < x ∧ x < x!2 := by
  smt_routes
-- (and with z3, whose internal names have a `!`: `x!1!5`, `U!val!0`)
set_option smt.solver "z3" in
example (x!0 : Int) (f : Int → Int) (h : ∀ x, f x = x!0) : f 1 = x!0 := by smt
-- (the variables of the encoding's axioms: the range axiom of a `Nat`-valued function)
example (x0 : Nat → Nat) (h : x0 1 = 0) : x0 1 + 1 = 1 := by smt_routes
example (x0 : Int → Nat) (x1 : Int) (h : x0 x1 < 1) : x0 x1 = 0 := by smt_routes

/-! ## Locals named like labels -/

example (goal H0_h H1_h' T0 : Int) (h : goal < H0_h) (h' : H0_h < H1_h') (h'' : H1_h' < T0) :
    goal < T0 := by smt_routes
example (H0_h H1_h H0_h' : Bool) (h : H0_h = H1_h) (h' : H0_h' = H0_h) : H0_h' = H1_h := by
  smt_routes
example (goal : Int) (f : Int → Int) (h : ∀ x, f x > goal) : f 0 > goal := by smt_routes
example (H0_h : Int) (f : Int → Int) (h : ∀ x, f x > H0_h) : f 0 > H0_h := by smt_routes
example (I0 I1 smgmt_arb_0 : Int) (f : Int → Int) (h : ∀ x, f x > I0 + smgmt_arb_0) :
    f I1 > I0 + smgmt_arb_0 := by smt_routes

/-! ## Locals named like the helper symbols -/

def NMyInt := Int

example (lam : Int) (P : (Int → Int) → Prop) (h : ∀ g, P g) : P (fun x => x + lam) := by
  smt_routes
example (Fun_Int_Int ap_Fun_Int_Int : Int) (P : (Int → Int) → Prop) (h : ∀ g, P g)
    (f : Int → Int) (h' : f ap_Fun_Int_Int = Fun_Int_Int) : P f ∧ f ap_Fun_Int_Int = Fun_Int_Int := by
  smt_routes
example (x : NMyInt) (cast_NMyInt_Int cast_Int_NMyInt : Int → Int) (h : @Eq Int x 5) :
    cast_NMyInt_Int x = cast_NMyInt_Int 5 ∧ cast_Int_NMyInt x = cast_Int_NMyInt 5 := by smt_routes
example (s_x _smt_qa0 : Int) (h : ∀ y : Int, y + s_x = _smt_qa0) : 1 + s_x = _smt_qa0 := by
  smt_routes

/-! ## The generated symbols outside the translation -/

open Smgmt in
private def sx (s : String) : SExpr := match SExpr.parseAll s with
  | .ok #[e] => e
  | _ => .atom "?"

-- the ground check's labels and constants are new symbols of the script
open Smgmt in
#guard
  let decls := #[sx "(declare-fun I0 () Int)", sx "(declare-fun smgmt_arb_0 () U)",
    sx "(declare-fun f (U) Int)"]
  let asserts := #[sx "(assert (! (forall ((x!0 U)) (! (> (f x!0) I0) :qid H0_h)) :named H0_h))"]
  let fb := FactBinders.ofProblem decls asserts
  let (ds, out, names) := fb.groundProblem (.ofList ["I0", "smgmt_arb_0", "f", "H0_h"]) asserts
    #[("H0_h", #[#[.atom "@ground_term_1"]])]
  ds == #[sx "(declare-fun smgmt_arb_0_1 () U)"] && names.contains "I0_1" && !names.contains "I0" &&
    out == #[sx "(assert (! (> (f smgmt_arb_0_1) I0) :named I0_1))"]

-- the abstracted unsat core's atoms likewise
open Smgmt in
#guard
  let (s, (m, _)) := (abstractSmtQuants (sx "(and _smt_qa0 (forall ((x!0 Int)) (> x!0 _smt_qa0)))")).run
    ({}, .ofList ["_smt_qa0"])
  s == sx "(and _smt_qa0 _smt_qa0_1)" && m.size == 1

/-! ## Counterexamples -/

/--
error: smt: the goal is false: kernel-checked counterexample
  goal := false
-/
#guard_msgs in
example (goal : Bool) : goal = true := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  x!0 := 0
  x✝ := 1
-/
#guard_msgs in
example (x!0 : Nat) : ∀ x : Nat, x ≠ x!0 + 1 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  goal := 0
  H0_h := 0
-/
#guard_msgs in
example (goal H0_h : Int) (h : goal ≤ H0_h) : goal < H0_h := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  x0 := fun x => 0
-/
#guard_msgs in
example (x0 : Nat → Nat) : x0 1 = 1 := by smt

end SmgmtTests.Names
