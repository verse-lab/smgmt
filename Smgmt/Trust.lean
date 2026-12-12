module

@[expose] public section
/-!
# The trust axiom (debugging and benchmarking only)

With `set_option smt.trust true`, the `smt` tactic closes the goal with `Smgmt.smtTrusted` as soon
as the solver answers `unsat`, without proof reconstruction. This exists only for debugging (is a failure the solver's or the
reconstruction's?) and to measure what reconstruction costs (see `bench/run.py`, tool
`ours-trust`). Every use logs a warning.
-/
namespace Smgmt

/-- **DEBUGGING/BENCHMARKING ONLY. UNSOUND.** Proves every proposition. Used by `smt` under
`set_option smt.trust true` to close a goal that the solver says is valid, *without* proof
reconstruction. A proof using it is only as good as the SMT solver *and* the Lean-to-SMT
translation; if either is wrong, it proves `False`. Never use it in real developments;
`#print axioms` shows `Smgmt.smtTrusted` wherever it was used. -/
axiom smtTrusted : ∀ (p : Prop), p

end Smgmt
