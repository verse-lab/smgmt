module

@[expose] public section
/-!
# Decidability for the finite stand-ins of counterexamples

A counterexample (`Smgmt/Counterexample.lean`) checks a local type `α : Type u` as
`ULift.{u} (Fin n)`. Lean's core has no `Decidable` instances for quantifiers over `ULift`; these
are `scoped`, activated only in the (discarded) environment of the check, so that they never take
part in the user's instance resolution.
-/
namespace Smgmt.Cex

universe u

/-- `∀ x : ULift (Fin n), p x`, decided over `Fin n`. -/
scoped instance decForallULiftFin {n : Nat} {p : ULift.{u} (Fin n) → Prop} [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ y : Fin n, p (ULift.up y)) ⟨fun h x => h x.down, fun h _ => h _⟩

/-- `∃ x : ULift (Fin n), p x`, decided over `Fin n`. -/
scoped instance decExistsULiftFin {n : Nat} {p : ULift.{u} (Fin n) → Prop} [DecidablePred p] :
    Decidable (∃ x, p x) :=
  decidable_of_iff (∃ y : Fin n, p (ULift.up y))
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨x, h⟩ => ⟨x.down, h⟩⟩

end Smgmt.Cex
