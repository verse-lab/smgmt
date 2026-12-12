import Smgmt
/-! A projection function applied to a structure-constructor literal is not reduced.

Veil main, Examples/StellarConsensus/SCP.lean, VCs `byzantine_step_{intertwined_safe,inv_2,inv_3}_tr`
(TR style; lean-smt, trusted, proves them in < 1 s): the transition `byzantine_step` mentions the
class field `well_behaved N` of `instantiate bg : Background node nset`. Veil destructs the
instance into local fields `bg.well_behaved …`, and the transition's hypotheses then contain
`@SCP.Background.well_behaved node nset (SCP.Background.mk bg.well_behaved bg.intertwined …) N`,
which is `bg.well_behaved N` by projection reduction (`whnf`). smgmt translates both as
different atoms, so cvc5 answers `sat` at once ("the goal may be false, or more lemmas are
needed"). Class: translation. Expected: both examples proved. -/

class Bg (node : Type) (nset : outParam Type) where
  wb : node → Prop
  member : node → nset → Prop
  ax : ∀ n, wb n → ∃ s, member n s

-- the shape of the SCP hypotheses: the projection of a constructor literal of local fields
example (node nset : Type) (wb : node → Prop) (member : node → nset → Prop)
    (ax : ∀ n, wb n → ∃ s, member n s) (f g : node → Bool)
    (h : ∀ n, @Bg.wb node nset (Bg.mk wb member ax) n → f n = g n)
    (n : node) (hn : wb n) : f n = g n := by
  smt

-- the same with a plain structure
structure S (α : Type) where
  p : α → Prop
  q : α → Prop

example (α : Type) (p q : α → Prop) (a : α) (h : p a) : (S.mk p q).p a := by
  smt
