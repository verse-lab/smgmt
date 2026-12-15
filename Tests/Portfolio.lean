import Smgmt
/-! The solver portfolio (`smt.portfolio`): z3 is raced with cvc5, and a z3 `unsat` is
reconstructed from the instances in z3's proof of the unsat core (`Smgmt/Z3Proof.lean`). -/

open Smgmt

/-- cvc5 gives up at once (`unknown`); z3's MBQI finds the instances `hf 0 … hf 3` and those of
`hinj` at the pairs, which z3's proof reports (`quant-inst`) and the replay uses. -/
example (f : Nat → Nat) (hf : ∀ x, f x < 3) (hinj : ∀ x y, f x = f y → x = y) : False := by smt

-- (the same with the race decided at once: z3 starts with cvc5)
set_option smt.portfolioDelay 0 in
example (f : Int → Int) (hf : ∀ x, 0 ≤ f x ∧ f x < 2) (hinj : ∀ x y, f x = f y → x = y) :
    False := by smt

/-- cvc5 times out on this linear `mod` problem (`QF_UFNIA`), z3 refutes it at once; the replay of
the ground problem is `grind`'s. -/
example (x : Int) : x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3 := by smt

-- without the portfolio, cvc5 alone does not prove it
/-- error: smt: solver returned `unknown` -/
#guard_msgs in
set_option smt.portfolio false in
example (f : Nat → Nat) (hf : ∀ x, f x < 3) (hinj : ∀ x y, f x = f y → x = y) : False := by smt

-- `smt.portfolioReplay "none"`: no instances, `grind` E-matches the core facts
set_option smt.portfolioReplay "none" in
example (x : Int) : x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3 := by smt

/-! ### Instances from a z3 proof -/

-- a `quant-inst` step under `let`s, of z3's version of our fact `H0` with the variable `y!1`
-- eliminated (its value comes from the equation `y!1 = (g x!0)` of our body)
#guard
  let fb := FactBinders.ofProblem #[.list [.atom "declare-fun", .atom "g", .list [.atom "Int"], .atom "Int"]]
    #[match SExpr.parseAll "(assert (! (forall ((x!0 Int) (y!1 Int)) (! (or (not (= y!1 (g x!0))) (> y!1 x!0)) :qid H0)) :named H0))" with
      | .ok #[a] => a | _ => .atom ""]
  let out := match SExpr.parseAll "unsat (H0) ((set-logic ALL) (proof (let ((?x5 (g 3))) (let (($x9 (forall ((x!0 Int)) (! (> (g x!0) x!0) :qid H0)))) (mp ((_ quant-inst ?x5) (or (not $x9) (> (g ?x5) ?x5))) false)))))" with
    | .ok s => s | _ => #[]
  z3ProofInstances fb out == #[("H0", #[#[.list [.atom "g", .atom "3"], .list [.atom "g", .list [.atom "g", .atom "3"]]]])]

-- z3's own symbols (skolems, model values: `!` and not declared) are marked solver-internal
#guard
  let fb := FactBinders.ofProblem #[]
    #[match SExpr.parseAll "(assert (! (forall ((x!0 U)) (! (p x!0) :qid H0)) :named H0))" with
      | .ok #[a] => a | _ => .atom ""]
  let out := match SExpr.parseAll "unsat ((proof ((_ quant-inst U!val!0) (or (not (forall ((x!0 U)) (! (p x!0) :qid H0))) (p U!val!0)))))" with
    | .ok s => s | _ => #[]
  z3ProofInstances fb out == #[("H0", #[#[.atom "@z3_U!val!0"]])]

/-! z3 as the solver (`smt.solver "z3"`): its answer has no instances either, but only the
portfolio's z3 answers were replayed from z3's proof of the unsat core; z3's own were replayed
with no instance at all (`grind` E-matching on the core), and every goal below failed ("the
solver proved the goal, but reconstruction failed"). -/
section
set_option smt.solver "z3"
example (c : Int) (h : ∀ y, c = y) : False := by smt
example (f : Int → Int) (h : ∀ x y, f x ≠ y) : False := by smt
example (f : Int → Int) (h : ∀ x y, f x = y) : False := by smt
example {α : Type} [Nonempty α] (f : Int → α) (a b : α) (hab : a ≠ b) (h : ∀ x (y : α), f x = y) :
    False := by smt
example (f : Int → Int) (q : Int → Prop) (hq : ∀ x, ¬ q x) (h : ∀ x y, f x = y → q x) : False := by
  smt
end
