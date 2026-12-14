import Smgmt
/-! Proof reconstruction from cvc5's proof certificates (`smt.reconstruction "proof"`,
`Smgmt/Proof/`). Every example here is replayed from cvc5's CPC proof alone (no instance
replay); with `smt.proofFallback false`, also without the fallback tactics, so that each rule
family listed is reconstructed by its own code. -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

/-! ## Propositional: resolution, CNF, connectives -/

example (p q r : Prop) (h1 : p ∨ q) (h2 : ¬p ∨ r) (h3 : ¬q ∨ r) : r := by smt
example (p q : Prop) (hp : p) (hq : p → q) : q := by smt
example (p q r : Prop) (h : (p ∧ q) ∨ r) (h' : ¬r) : q := by smt
example (p q : Prop) (h : p ↔ q) (hq : ¬q) : ¬p := by smt
example (p q r : Prop) (h : ¬(p ∧ q ∧ r)) (hp : p) (hq : q) : ¬r := by smt
example (c a b : Prop) [Decidable c] (h : if c then a else b) (hc : c) : a := by smt
example (c a b : Prop) [Decidable c] (h : if c then a else b) (hb : ¬b) : c := by smt
example (p q : Bool) (h : p = q) (h2 : p = true) : q = true := by smt
example (p q : Bool) (h : (p && q) = true) : p = true := by smt
example (p q : Bool) (h : (p || q) = true) (hp : p = false) : q = true := by smt

/-! ## Equality and uninterpreted functions -/

example (U : Type) (f : U → U) (a b : U) (h : a = b) : f a = f b := by smt
example (U : Type) (f : U → U → U) (a b c : U) (h1 : a = b) (h2 : b = c) : f a b = f c a := by smt
example (U : Type) (g : U → Bool) (a b : U) (h1 : a = b) (h2 : g a = true) : g b = true := by smt
example (U : Type) (a b c : U) (h1 : a ≠ b) (h2 : b = c) : a ≠ c := by smt

/-! ## Quantifiers: instantiation, skolemisation (the solver's skolems are `Exists.elim`
locals of the proof), prenex/miniscoping rewrites -/

example (U : Type) (P : U → Prop) (a : U) (h : ∀ x, P x) : P a := by smt
example (U : Type) (P Q : U → Prop) (a : U) (h : ∀ x, P x → Q x) (ha : P a) : Q a := by smt
example (U : Type) (P : U → Prop) (h : ∀ x, P x) : ∀ y, P y := by smt
example (U : Type) (R : U → U → Prop) (h : ∀ x y, R x y → R y x) (a b : U) (h' : R a b) :
    R b a := by smt
-- an existential under a universal: the solver's witness function; the solver's arbitrary
-- element `(@const 0 U)` is `a` (without an element of `U` the goal is not valid: `U` may be empty)
example (U : Type) (a : U) (R : U → U → Prop) (h : ∀ x, ∃ y, R x y) (h' : ∀ x y, ¬R x y) : False := by
  smt

/-- The shape of a Paxos-style consistency invariant (a distributed-protocol VC): the
instance the solver needs is at its own skolems of the existentials in the premise, which the
instance replay cannot map back (without normalisation, only by the proof). -/
theorem paxos_consistency (acceptor value quorum : Type)
    (member : acceptor → quorum → Bool) (msg2b : acceptor → Int → value → Bool)
    (h : ∀ V1 V2 : value,
      ((∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) ∧
        ∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V2 = true) →
      V1 = V2) :
    ∀ V1 V2 : value,
      ((∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) ∧
        ∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V2 = true) →
      V1 = V2 := by
  set_option smt.proofFallback true in smt

/-! ## Arithmetic: polynomial normalisation (reflection), sums of bounds, multiplication,
integer tightening -/

example (x y : Int) (h1 : x < y) (h2 : y < x) : False := by smt
example (x y _z : Int) (h1 : x + y ≤ 3) (_h2 : 2 * x - y ≥ 1) (h3 : y ≥ 2) : x ≤ 1 := by smt
example (x : Int) (h : 2 * x = 7) : False := by smt
example (x y : Int) (h : x = y + 1) : (if x > y then 1 else 2) = (1 : Int) := by smt
example (r s : Rat) (h : r < s) : r < s + 1 := by smt
example (x y : Int) (h1 : x ≥ 0) (h2 : y ≥ 0) (h3 : x + y = 0) : x = 0 := by smt

/-! ## `Nat` (as `Int` with guards), `Bool`-valued functions -/

example (a b : Nat) (h : a < b) : a + 1 ≤ b := by smt
example (f : Nat → Nat) (h : ∀ n, f n > n) : f 3 > 2 := by smt
example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smt
example (node : Type) (voted : node → Bool) (n m : node) (h : ∀ x, voted x = true → x = n)
    (hm : voted m = true) : m = n := by smt

/-! ## Enumerations (datatype axioms) -/

inductive Color | red | green | blue
example (c : Color) (h1 : c ≠ .red) (h2 : c ≠ .green) : c = .blue := by smt

/-! ## Bridges: a Lean fact vs. the reading of its translation -/

-- `Nat` binders (`∀ x : Int, x ≥ 0 → …`), casts of `Nat` arithmetic
example (f : Nat → Nat) (h : ∀ n m, n ≤ m → f n ≤ f m) (a : Nat) : f a ≤ f (a + 1) := by smt
-- `↔` (translated as `=`), curried premises (translated as a conjunction)
example (U : Type) (P Q R : U → Prop) (h : ∀ x, P x → Q x → R x) (h' : ∀ x, P x ↔ Q x) (a : U)
    (ha : P a) : R a := by smt
-- `Bool` operators
example (p q : Bool) (h : (p && !q) = true) : (p || q) = true := by smt

/-! ## Symbols with proof arguments: `a[i]'h` reads as `if h : i < a.size then a[i]'h else d` -/
set_option smt.proofFallback true in
example (xs : List Int) (i : Nat) (h : i < xs.length) (hpos : ∀ j (hj : j < xs.length), xs[j] > 0) :
    xs[i] > 0 := by smt

/-! ## Regressions -/

/-- A bridge tactic's error recovery left `sorry` in the proof (its error message discarded):
the proof of `lsmt_int_mod_lt` (xeval) used `sorryAx`. Tactics now run without recovery and a
proof with `sorry` is rejected; the bridge of `%` (translated with a zero-divisor case) and the
`mod`/`div` reduction axiom are reconstructed. -/
theorem int_mod_lt (n m : Int) (h : 0 < m) : n % m < m := by smt
/-- info: 'int_mod_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms int_mod_lt

/-! ## `auto` and the whole-goal pipeline: the proof route solves the whole goal with the
instance route's window (`smt.wholeSolverWindow`) when the split pipeline would split it, and
its certificate is replayed -/
set_option smt.reconstruction "auto" in
set_option smt.autoInstancesFirst 0 in
set_option smt.proofFallback true in
/--
trace: [smgmt] the whole goal: solver time limit 1000ms (the split pipeline splits it)
[smgmt] solver: unsat, core: [H0_h0, H2_hp, H3_hq], 1 instances in its proof
[smgmt] proof replayed: 14 steps, 0 by fallback tactics
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (S T : Int → Prop) (P Q : Int → Prop) (h0 : ∀ x, P x → Q x)
    (_hs : (∃ k, S k) ∨ ∀ k, T k) (hp : P 1) (hq : ¬Q 1) : False := by
  smt

/-! ## `auto` on a small problem: the instance route first, the certificate if its replay fails
(the instances' `grind` cannot do this nonlinear step: main suite `hard_nonlinear`) -/
set_option smt.reconstruction "auto" in
/--
goal]), but reconstruction failed. Try `set_option trace.smgmt.reconstruct true`.; the proof certificate
[smgmt] solver: unsat, core: [H0_h, H1_hx, H2_hy, H3_hxy, goal], 0 instances in its proof
[smgmt] proof replayed: 494 steps, 0 by fallback tactics
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (x y : Nat) (h : x * y = 6) (hx : 1 < x) (hy : 1 < y) (hxy : x ≤ y) : x + y = 5 := by smt

-- (a small problem the instances replay: no certificate replayed)
set_option smt.reconstruction "auto" in
/--
trace: [smgmt] solver: unsat, core: [H0_h1, H1_h2, H2_h3, goal], 0 instances in its proof
[smgmt] reconstructed with `(grind (ematch := 0) (branches := 100000) (liaSteps := 1000000) (instances := 20000) (gen := 32) only)`
-/
#guard_msgs in
set_option trace.smgmt true in
example (p q r : Prop) (h1 : p ∨ q) (h2 : ¬p ∨ r) (h3 : ¬q ∨ r) : r := by smt

/-! ## Replay statistics: the time of the fallback tactics per rule (`fallback:<rule>`, besides
`fallback` in all; for benchmarks). cvc5 proves the divisibility step
with a `trust` step (no reconstruction of its own: the fallback tactic). -/
set_option smt.proofFallback true in
/--
(fallback:trust, 
-/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (a b : Int) (_ : 2*a + 3*b = 0) (_ : 2 ∣ 3*b + 1) : False := by smt
