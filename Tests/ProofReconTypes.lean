import Smgmt
/-! Proof route: symbols whose Lean type unfolds to `Int` only by reducible unfolding (Veil's
`IteratedArrow ℤ []`, the type of a state field without arguments). The translation's `transSort`
sees `Int`; the reading kept the unreduced type, so cvc5's `-` on such a term had no reading
("unsupported operator `-` at [IteratedArrow ℤ [], ℤ]", every goal of a group of protocol VCs
on smgmt 3f2b180: the certificate failed twice, then the instance route proved
it, 0.8–0.9 s per goal instead of 0.2 s). -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconTypes

/-- Veil's `IteratedArrow`, a function type by its list of domains. -/
@[reducible] def IArrow (c : Type) : List Type → Type
  | [] => c
  | d :: ds => d → IArrow c ds

example (x : IArrow Int []) (h : x - 1 ≥ 5) : x > 5 := by smt
example (U : Type) (f : IArrow Int [U]) (a : U) (h : f a - 1 ≥ 5) : f a > 5 := by smt
example (x y : IArrow Int []) (h : x - y = 0) : x = y := by smt
example (q : IArrow Rat []) (h : q - 1 ≥ 0) : q ≥ 1 := by smt

end ProofReconTypes
