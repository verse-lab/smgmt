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
