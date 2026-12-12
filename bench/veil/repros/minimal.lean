import Smgmt
/-! Minimal repros of the `smt` failures seen on Veil's VCs (Lean v4.37.0-rc1, cvc5 1.3.2).
Run: `lake env lean bench/veil/repros/minimal.lean` from the project root.
Both are fixed now (arbitrary elements `@ground_term_…` are mapped back; `preprocess` works in the
context of the introduced locals); regression tests in Tests/Normalize.lean. -/

/-- (1) Reconstruction: an existential goal whose witness is an arbitrary element of an
uninterpreted sort. cvc5 says unsat, but the instance of the negated goal is a solver-internal
term (no ground term of sort `U` occurs), so it is dropped and the replay fails. This is the shape
of Veil's `∃ r, …` / `∃ Q, …` invariant clauses (FloodSet, SCP) and of quantifier alternations in
Ring. -/
example (U : Type) (p : U → Prop) [Nonempty U] (h : ∀ x, p x) : ∃ m, p m := by
  smt   -- (was) error: the solver proved the goal …, but reconstruction failed

/-- (2) "unknown free variable": an existential goal over a sort that is a local introduced in
the proof (by `smt`'s own `intros` or by `intro`). With `(U : Type)` as a parameter of the
theorem it works. (Veil's VCs have their sorts as theorem parameters, so this did not affect the
Veil runs, only standalone repros of their goals.) -/
example : ∀ (U : Type) (p : U → Prop) (a : U), p a → ∃ m, p m := by
  smt   -- (was) error: unknown free variable `_fvar.…`

example : ∀ (U : Type) (p : U → Prop) (a : U), p a → ∃ m, p m := by
  intro U p a h
  smt   -- (was) error: unknown free variable `_fvar.…`
