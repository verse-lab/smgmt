import Smgmt
/-! Hypotheses and goals with nested quantifiers (`smt.normalize`): Veil-style invariants
(conjunctions of quantified clauses, existentials under universals, `∃ r, … ∀ n, …` goals).
Before normalisation the solver's instances of the nested quantifiers had no `:qid` or contained
solver skolems, so the replay failed (bench/veil/repros). -/

-- an invariant: a conjunction of quantified clauses (FloodSet / Ring shape)
example (node : Type) (le : node → node → Prop) (leader : node → Bool) (n m : node)
    (hinv : (∀ a b, leader a = true → leader b = true → a = b) ∧ (∀ a b, leader a = true → le b a))
    (h : leader n = true) : le m n := by
  smt

-- an existential under a universal, used at a witness (SCP shape): skolemised
example (node nset : Type) [Nonempty nset] (quorum : nset → Prop) (member : node → nset → Prop)
    (good : node → Prop) (conf acc : node → Bool) (w : node)
    (hinv : (∃ n, good n ∧ conf n = true) →
      ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true)
    (h : good w ∧ conf w = true) :
    ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true := by
  smt

-- the same with finite model finding (Veil's cvc5 options)
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
example (node nset : Type) [Nonempty nset] (quorum : nset → Prop) (member : node → nset → Prop)
    (good : node → Prop) (conf acc : node → Bool) (w : node)
    (hinv : (∃ n, good n ∧ conf n = true) →
      ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true)
    (h : good w ∧ conf w = true) :
    ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true := by
  smt

-- a negated `∃ r, r < k ∧ ∀ n, …` goal: `∀ r, r < k → ∃ n, …`, skolemised
example (node : Type) [Nonempty node] (crashed : node → Bool) (round : node → Nat) (k : Nat)
    (hgap : ∃ r, r < k ∧ ∀ n, crashed n = true → round n ≠ r) :
    ∃ r, r < k + 1 ∧ ∀ n, ¬(crashed n = true ∧ round n = r) := by
  smt

-- a `∀` in a premise and a Prop-valued equation (`b = true) = …`, Veil's encoding of `if`s)
example (node : Type) [Nonempty node] (p q : node → Prop) (b : Bool)
    (hb : (b = true) = ∀ n, p n) (hq : ∀ n, q n → p n) (hall : ∀ n, q n) : b = true := by
  smt

-- an element of a sort without ground terms, chosen by the solver (`@ground_term`)
example (U : Type) (p : U → Prop) [Nonempty U] (h : ∀ x, p x) : ∃ m, p m := by
  smt

-- an existential goal over a sort that is introduced by `smt` itself (used to fail with
-- "unknown free variable")
example : ∀ (U : Type) (p : U → Prop) (a : U), p a → ∃ m, p m := by
  smt

example : ∀ (U : Type) (p : U → Prop) (a : U), p a → ∃ m, p m := by
  intro U p a h
  smt

-- the replay needs a case split on the premise of an instance `¬N = n → ¬N = nx → r n nx N`
-- (`grind +splitImp`): Ring's `send_no_bypass`
example (node : Type) (n nx S D N : node) (pending : node → node → Bool)
    (le : node → node → Prop) (btw : node → node → node → Prop)
    (refl : ∀ x, le x x) (asym : ∀ w x y, btw w x y → ¬btw w y x)
    (hnx : ∀ z, z ≠ n → z ≠ nx → btw n nx z)
    (hinv : ∀ s d m, pending s d = true ∧ btw s m d → le m s)
    (hpre : (¬(n = S ∧ nx = D) → pending S D = true) ∧ btw S N D) : le N S := by
  smt

-- a goal `P = Q` between propositions with existentials (Veil FloodSet `advanceRound`): the
-- negated goal is normalised to clauses (`Norm.not_eq_prop_cnf`, `Norm.imp_imp_left`) whose
-- existentials are skolem constants; no E-matching fallback, so the instances must be complete
set_option smt.ematchFallback false in
example (node value : Type) [Nonempty node] (W : node → value → Bool) (x : node → node → Bool)
    (c : node → Bool) (n1 n2 : node) (v : value)
    (_hx : ∀ s r, c s = false → x s r = true) (hcx : ∀ s r, c s = true → x s r = false)
    (hW : ∀ a b, c a = false → c b = false → W a v = W b v)
    (h1 : c n1 = false) (h2 : c n2 = false) :
    (W n1 v = true ∨ ∃ s, x s n1 = true ∧ W s v = true) =
      (W n2 v = true ∨ ∃ s, x s n2 = true ∧ W s v = true) := by
  smt

-- the same as `↔`, with the existential under a conjunction
set_option smt.ematchFallback false in
example (node value : Type) [Nonempty node] (W : node → value → Bool) (x : node → node → Bool)
    (c : node → Bool) (n1 n2 : node) (v : value)
    (_hx : ∀ s r, c s = false → x s r = true) (hcx : ∀ s r, c s = true → x s r = false)
    (hW : ∀ a b, c a = false → c b = false → W a v = W b v)
    (h1 : c n1 = false) (h2 : c n2 = false) :
    (W n1 v = true ∨ ¬c n1 = true ∧ ∃ s, x s n1 = true ∧ W s v = true) ↔
      (W n2 v = true ∨ ¬c n2 = true ∧ ∃ s, x s n2 = true ∧ W s v = true) := by
  smt

-- an invariant `(∃ r, r < k ∧ ∀ n, …) → ∀ n₁ n₂ v, …` (Veil FloodSet `crash`): normalised, its
-- clauses `∀ r n₁ n₂ v, r < k → ¬… (sk r) → … → W n₁ v = W n₂ v` are variable-disjoint, and
-- cvc5's free-variable miniscoping splits them into `(∀ r, …) ∨ (∀ n₁ n₂ v, …)`, whose instances
-- are mapped back to the clause (`FactBinders.forFacts`). (Miniscoping is forced, also when cvc5
-- is asked again without quantifier rewriting: without the mapping the replay fails.)
set_option smt.ematchFallback false in
set_option smt.solverArgs "--miniscope-quant=conj-and-fv" in
example (node value : Type) [Nonempty node] (W : node → value → Bool) (crashed : node → Bool)
    (cr : node → Nat) (k r0 : Nat) (a b : node) (v : value)
    (hinv : (∃ r, r < k ∧ ∀ n, ¬crashed n = true ∨ cr n ≠ r) →
      ∀ n₁ n₂ v, ¬crashed n₁ = true → ¬crashed n₂ = true → W n₁ v = W n₂ v)
    (hr : r0 < k) (hall : ∀ n, ¬crashed n = true ∨ cr n ≠ r0)
    (ha : ¬crashed a = true) (hb : ¬crashed b = true) : W a v = W b v := by
  smt

/-! ## An existential in an uninterpreted context

`F (∃ n, Q n)` with `F : Prop → Prop`: the existential is neither positive nor negative, and
skolemising it in `h` and in the negated goal gave two unrelated skolems (`F (Q sk₁)`,
`¬F (Q sk₀)`: satisfiable, "hypothesis `h` fails"). Such a skolem now keeps its specification
`∀ y, Q y → Q sk` as a hypothesis (`skolemizeOne?`), which links it to the existential; the
solver's instances of it are replayed like those of any hypothesis. (`_h2` puts an existential
under a universal, so that `smt.normalizeFirst` takes the normalised problem first.) -/

section
set_option smt.pipeline "split"
set_option smt.normalizeFirst true

example (F : Prop → Prop) (Q : Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, Q n)) : F (∃ n : Nat, Q n) := by smt

set_option smt.reconstruction "instances" in
example (F : Prop → Prop) (Q : Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, Q n)) : F (∃ n : Nat, Q n) := by smt

-- under a negation (the negation normal form makes it a `∀` under `F`: not skolemised)
example (F : Prop → Prop) (Q : Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (¬ ∃ n : Nat, Q n)) : F (¬ ∃ n : Nat, Q n) := by smt

-- two contexts
example (F G : Prop → Prop) (Q : Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, Q n)) (h' : G (∃ n : Nat, Q n)) :
    F (∃ n : Nat, Q n) ∧ G (∃ n : Nat, Q n) := by smt

-- an equation of propositions
example (F : Prop → Prop) (Q : Nat → Prop) (R : Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, Q n)) (he : (∃ n : Nat, Q n) = R) : F R := by smt

-- nested existentials
example (F : Prop → Prop) (P : Nat → Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, ∃ m : Nat, P n m)) : F (∃ n : Nat, ∃ m : Nat, P n m) := by smt

-- a skolem function (the existential depends on `x`), used at `a`
example (F : Prop → Prop) (P : Nat → Nat → Prop) (a : Nat)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : ∀ x : Nat, F (∃ n : Nat, P x n)) : F (∃ n : Nat, P a n) := by smt

set_option smt.reconstruction "instances" in
example (F : Prop → Prop) (P : Nat → Nat → Prop) (a : Nat)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : ∀ x : Nat, F (∃ n : Nat, P x n)) : F (∃ n : Nat, P a n) := by smt
end

-- the default options
example (F : Prop → Prop) (Q : Nat → Prop)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : F (∃ n : Nat, Q n)) : F (∃ n : Nat, Q n) := by smt

example (F : Prop → Prop) (P : Nat → Nat → Prop) (a : Nat)
    (_h2 : ∀ x : Bool, ∃ y : Bool, y = x)
    (h : ∀ x : Nat, F (∃ n : Nat, P x n)) : F (∃ n : Nat, P a n) := by smt

-- the specification is added only for an existential that is not positive: an ordinary
-- skolemisation (`∀ x, ∃ y, …`) gets none
open Lean Meta Elab Tactic in
/-- Normalise the hypotheses (`Smgmt.normalizeHyps`) and check whether a skolem specification
(`_smt_skspec_i`) was added; the goal is left as it is. -/
elab "expect_skolem_spec " b:ident : tactic => do
  let want := b.getId == `true
  let saved ← saveState
  let some (g, _) ← Smgmt.normalizeHyps (← getMainGoal) | throwError "normalisation closed the goal"
  let has ← g.withContext do
    return (← getLCtx).any fun d => "_smt_skspec_".isPrefixOf d.userName.toString
  saved.restore
  unless has == want do throwError "skolem specification: expected {want}, got {has}"

example (F : Prop → Prop) (Q : Nat → Prop) (_h : F (∃ n : Nat, Q n)) : True := by
  expect_skolem_spec true
  trivial

example (P : Nat → Nat → Prop) (_h : ∀ x : Nat, ∃ n : Nat, P x n) : True := by
  expect_skolem_spec false
  trivial

example (P : Nat → Nat → Prop) (c : Prop) (_h : ∀ x : Nat, c → (∃ n : Nat, P x n) ∨ c) : True := by
  expect_skolem_spec false
  trivial
