import Smgmt
/-! A predicate interpreted natively by a term handler, with `@[smt_replay]` rules for the proof
reconstruction (used by `Tests/Replay.lean`; handlers must be compiled in an imported module). -/
namespace SmgmtTests

/-- Pairwise distinct elements. -/
def pairwiseNe {α : Type} : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ pairwiseNe xs

/-- `pairwiseNe [t₁, …, tₙ]` ↦ SMT `(distinct t₁ … tₙ)`. -/
@[smt_term_handler] def pairwiseNeHandler : Smgmt.TermHandler := fun trans e => do
  unless e.isAppOfArity ``pairwiseNe 2 do return none
  let some (_, xs) := e.appArg!.listLit? | return none
  if xs.length < 2 then return some (.atom "true")
  return some (.list (.atom "distinct" :: (← xs.mapM trans)))

@[smt_replay] theorem pairwiseNe_nil {α : Type} : pairwiseNe ([] : List α) ↔ True := by
  simp [pairwiseNe]

@[smt_replay] theorem pairwiseNe_cons {α : Type} (x : α) (xs : List α) :
    pairwiseNe (x :: xs) ↔ (∀ y ∈ xs, x ≠ y) ∧ pairwiseNe xs := by
  simp [pairwiseNe]

attribute [smt_replay] List.forall_mem_cons List.not_mem_nil false_implies implies_true and_true

end SmgmtTests
