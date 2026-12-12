import Smgmt
/-! Projections of constructor applications (`reduceProjCtors`, `Smgmt/Translate.lean`).

Veil main's SCP (`Examples/StellarConsensus/SCP.lean`, VCs `byzantine_step_*_tr`): the
transition mentions the class field `well_behaved N` of an instance `Background.mk
bg.well_behaved bg.intertwined …` built from local fields, so its hypotheses contain
`@Background.well_behaved node nset (Background.mk bg.well_behaved …) N`, which is
`bg.well_behaved N` by projection reduction. Both were translated as different atoms, and cvc5
answered `sat` (bench/veil-main/repros/proj_of_ctor.lean). Now the goal, the hypotheses and the
facts have these projections reduced (definitionally) before the translation, so the solver and
`grind` see the same terms. -/

set_option linter.unusedVariables false
set_option smt.checkSorts true

namespace SmgmtTests.ProjCtor

class Bg (node : Type) (nset : outParam Type) where
  wb : node → Prop
  member : node → nset → Prop
  ax : ∀ n, wb n → ∃ s, member n s

-- 1. a class projection of a constructor of local fields (the SCP shape)
theorem cls (node nset : Type) (wb : node → Prop) (member : node → nset → Prop)
    (ax : ∀ n, wb n → ∃ s, member n s) (f g : node → Bool)
    (h : ∀ n, @Bg.wb node nset (Bg.mk wb member ax) n → f n = g n)
    (n : node) (hn : wb n) : f n = g n := by
  smt

structure S (α : Type) where
  p : α → Prop
  q : α → Prop

-- 2. a structure projection, over-applied
theorem str (α : Type) (p q : α → Prop) (a : α) (h : p a) : (S.mk p q).p a := by
  smt

-- 3. the anonymous-constructor / structure-instance syntax, a primitive projection (`.2`), a
-- nested one, and in a quantified hypothesis
structure Pt where
  x : Int
  y : Int

theorem inst (a b : Int) (h : a < b) : ({ x := a, y := b } : Pt).x < (Pt.mk a b).2 := by smt

theorem nested (a b : Int) (h : ∀ c : Int, (Prod.mk (Pt.mk c a) b).1.y = c) : a = b := by
  have := h 0
  have := h 1
  smt

theorem quant (f : Int → Int) (h : ∀ z : Int, (⟨f z, z⟩ : Pt).x > (Pt.mk z z).y) : f 3 > 3 := by
  smt

-- 4. a user-given fact with such a projection
theorem fact_arg (p q : Int → Prop) (hp : ∀ z, (S.mk p q).p z → q z) (a : Int) (ha : p a) :
    q a := by
  smt [hp]

-- 5. instances are not constructor applications: arithmetic is unaffected
theorem arith (a b : Int) (h : a < b) : a + 1 ≤ b := by smt

end SmgmtTests.ProjCtor
