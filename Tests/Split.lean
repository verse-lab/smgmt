import Smgmt
/-! Verification conditions as negated goals (SMT-LIB's Boogie/Spec# and GRASShopper families).

* the negated VC `¬(A₁ → … → ¬((¬∀ k, P k) ∨ ¬((∀ k, P k) → …)))` is clausified (`¬(a → b)`,
  `¬¬a`, a top-level `¬∀` becomes a constant) and the goal is split at its disjunctions with mixed
  quantifiers (`splitHyps`, `Smgmt/Preprocess.lean`), instead of a negation normal form that can
  be exponentially large (`spec_sharp_textbook_DutchFlag_bpl_1_Partition`);
* (a ground replay with many disjunctions is closed by case splits guided by the solver's minimal
  unsat cores, `groundSplit` in `Smgmt/Tactic.lean`: benchmark
  `smtlib_grasshopper_uninst_insert_postcondition_of_insert_49_4`).
-/

set_option linter.unusedVariables false

-- assertions of a loop body: `assert ∀ k, l ≤ k < i → a k ≤ v` after `a i ≤ v`, `i' = i + 1`
-- (without the normalised second attempt: the split alone has to do it)
set_option smt.normalize false in
example (a : Int → Int) (l i i' v : Int)
    (h : ¬(l ≤ i → (∀ k, l ≤ k → k < i → a k ≤ v) → a i ≤ v → i' = i + 1 →
      ¬((¬∀ k, l ≤ k → k < i' → a k ≤ v) ∨
        ¬((∀ k, l ≤ k → k < i' → a k ≤ v) → ¬¬(l ≤ i'))))) : False := by
  smt

-- `¬(a → b)`, `¬¬a` and a top-level `¬∀` in a hypothesis are clausified
example (p : Int → Prop) (q : Prop) (h : ¬(q → ¬¬∀ x, p x)) (hp : ∀ x, p x) : False := by
  smt

-- a disjunction with an existential only is not split (it could be pulled out instead)
example (p : Int → Prop) (q : Prop) (h : (¬∀ x, p x) ∨ q) (hp : ∀ x, p x) (hq : ¬q) : False := by
  smt

-- the per-call cache of solver answers: the replay of an answer deferred for the normalised
-- problem does not ask the solver again (`Budget.cached`)
open Smgmt in
#eval show IO Unit from do
  let b ← Budget.new 20 10
  let n ← IO.mkRef 0
  let run : IO (SolverResult × String) := do n.modify (· + 1); return ({ status := "unsat" }, "")
  let _ ← b.cached "q" run
  let ((r, _), _) ← b.cached "q" run
  unless r.status == "unsat" && (← n.get) == 1 do throw (IO.userError "cache")
