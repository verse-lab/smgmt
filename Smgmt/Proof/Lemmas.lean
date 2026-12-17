module

@[expose] public section
/-!
# Lemmas for the replay of cvc5 proofs (`Smgmt/Proof/Replay.lean`)

The reconstruction of a CPC proof (`Smgmt/Proof/`) instantiates these with explicit arguments;
the kernel checks the result. Formulas are read with `Bool` as `Prop`, so the Boolean rules are
about propositions and `=` of propositions.
-/
namespace Smgmt.Proof

universe u v w

theorem not_or_self (a : Prop) : ¬a ∨ a := (Classical.em a).symm
theorem or_not_self (a : Prop) : a ∨ ¬a := Classical.em a

theorem imp_elim {a b : Prop} (h : a → b) : ¬a ∨ b :=
  (Classical.em a).elim (fun ha => Or.inr (h ha)) Or.inl
theorem not_imp_elim1 {a b : Prop} (h : ¬(a → b)) : a :=
  Classical.byContradiction fun ha => h fun x => absurd x ha
theorem not_imp_elim2 {a b : Prop} (h : ¬(a → b)) : ¬b := fun hb => h fun _ => hb
theorem equiv_elim1 {a b : Prop} (h : a = b) : ¬a ∨ b :=
  (Classical.em a).elim (fun ha => Or.inr (h ▸ ha)) Or.inl
theorem equiv_elim2 {a b : Prop} (h : a = b) : a ∨ ¬b :=
  (Classical.em a).elim Or.inl (fun ha => Or.inr (h ▸ ha))
theorem not_equiv_elim1 {a b : Prop} (h : ¬(a = b)) : a ∨ b :=
  Classical.byContradiction fun hn =>
    h (propext ⟨fun ha => absurd (Or.inl ha) hn, fun hb => absurd (Or.inr hb) hn⟩)
theorem not_equiv_elim2 {a b : Prop} (h : ¬(a = b)) : ¬a ∨ ¬b :=
  Classical.byContradiction fun hn => h (propext
    ⟨fun _ => Classical.byContradiction fun hb => hn (Or.inr hb),
     fun _ => Classical.byContradiction fun ha => hn (Or.inl ha)⟩)
-- (`xor a b` reads as `¬(a = b)`)
theorem not_xor_elim1 {a b : Prop} (h : ¬¬(a = b)) : a ∨ ¬b :=
  equiv_elim2 (Classical.byContradiction h)
theorem not_xor_elim2 {a b : Prop} (h : ¬¬(a = b)) : ¬a ∨ b :=
  equiv_elim1 (Classical.byContradiction h)

theorem ite_elim1 {c a b : Prop} [Decidable c] (h : if c then a else b) : ¬c ∨ a :=
  if hc : c then Or.inr (by simpa [hc] using h) else Or.inl hc
theorem ite_elim2 {c a b : Prop} [Decidable c] (h : if c then a else b) : c ∨ b :=
  if hc : c then Or.inl hc else Or.inr (by simpa [hc] using h)
theorem not_ite_elim1 {c a b : Prop} [Decidable c] (h : ¬if c then a else b) : ¬c ∨ ¬a :=
  if hc : c then Or.inr (by simpa [hc] using h) else Or.inl hc
theorem not_ite_elim2 {c a b : Prop} [Decidable c] (h : ¬if c then a else b) : c ∨ ¬b :=
  if hc : c then Or.inl hc else Or.inr (by simpa [hc] using h)

theorem not_or_intro' {a b : Prop} (ha : ¬a) (hb : ¬b) : ¬(a ∨ b) := fun h => h.elim ha hb
theorem not_or_left' {a b : Prop} (h : ¬(a ∨ b)) : ¬a := fun x => h (Or.inl x)
theorem not_or_right' {a b : Prop} (h : ¬(a ∨ b)) : ¬b := fun x => h (Or.inr x)
theorem not_and_or' {a b : Prop} (h : ¬(a ∧ b)) : ¬a ∨ ¬b :=
  (Classical.em a).elim (fun ha => Or.inr fun hb => h ⟨ha, hb⟩) Or.inl
theorem not_not_elim {a : Prop} (h : ¬¬a) : a := Classical.byContradiction h
theorem contra {a : Prop} (h₁ : a) (h₂ : ¬a) : False := h₂ h₁

theorem eq_true_intro {a : Prop} (h : a) : a = True := eq_true h
theorem eq_true_elim {a : Prop} (h : a = True) : a := of_eq_true h
theorem eq_false_intro {a : Prop} (h : ¬a) : a = False := eq_false h
theorem eq_false_elim {a : Prop} (h : a = False) : ¬a := fun ha => h ▸ ha

theorem eq_resolve {a b : Prop} (h₁ : a) (h₂ : a = b) : b := h₂ ▸ h₁
theorem modus_ponens {a b : Prop} (h₁ : a) (h₂ : a → b) : b := h₂ h₁
theorem ne_symm {α : Sort u} {a b : α} (h : ¬(a = b)) : ¬(b = a) := fun h' => h h'.symm

section CnfFixed
variable (a b c : Prop)
theorem cnf_implies_pos : ¬(a → b) ∨ ¬a ∨ b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_implies_neg1 : (a → b) ∨ a := by by_cases a <;> simp_all
theorem cnf_implies_neg2 : (a → b) ∨ ¬b := by by_cases b <;> simp_all
theorem cnf_equiv_pos1 : ¬(a = b) ∨ ¬a ∨ b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_equiv_pos2 : ¬(a = b) ∨ a ∨ ¬b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_equiv_neg1 : (a = b) ∨ a ∨ b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_equiv_neg2 : (a = b) ∨ ¬a ∨ ¬b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_xor_pos1 : ¬¬(a = b) ∨ a ∨ b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_xor_pos2 : ¬¬(a = b) ∨ ¬a ∨ ¬b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_xor_neg1 : ¬(a = b) ∨ ¬a ∨ b := by by_cases a <;> by_cases b <;> simp_all
theorem cnf_xor_neg2 : ¬(a = b) ∨ a ∨ ¬b := by by_cases a <;> by_cases b <;> simp_all
variable [Decidable c]
theorem cnf_ite_pos1 : ¬(if c then a else b) ∨ ¬c ∨ a := by by_cases c <;> by_cases a <;> simp_all
theorem cnf_ite_pos2 : ¬(if c then a else b) ∨ c ∨ b := by by_cases c <;> by_cases b <;> simp_all
theorem cnf_ite_pos3 : ¬(if c then a else b) ∨ a ∨ b := by by_cases c <;> by_cases a <;> by_cases b <;> simp_all
theorem cnf_ite_neg1 : (if c then a else b) ∨ ¬c ∨ ¬a := by by_cases c <;> by_cases a <;> simp_all
theorem cnf_ite_neg2 : (if c then a else b) ∨ c ∨ ¬b := by by_cases c <;> by_cases b <;> simp_all
theorem cnf_ite_neg3 : (if c then a else b) ∨ ¬a ∨ ¬b := by by_cases c <;> by_cases a <;> by_cases b <;> simp_all
end CnfFixed

/-- `cnf_and_pos`: `¬(F₁ ∧ … ∧ Fₙ) ∨ Fᵢ` from the projection. -/
theorem cnf_and_pos {a b : Prop} (proj : a → b) : ¬a ∨ b :=
  (Classical.em a).elim (fun ha => Or.inr (proj ha)) Or.inl
/-- `cnf_or_neg`: `(F₁ ∨ … ∨ Fₙ) ∨ ¬Fᵢ` from the injection. -/
theorem cnf_or_neg {a b : Prop} (inj : b → a) : a ∨ ¬b :=
  (Classical.em b).elim (fun hb => Or.inl (inj hb)) Or.inr
/-- a clause `a ∨ b` from `¬a → b` -/
theorem or_of_not_imp {a b : Prop} (h : ¬a → b) : a ∨ b :=
  (Classical.em a).elim Or.inl (fun ha => Or.inr (h ha))

theorem forall_congr_eq {α : Sort u} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∀ x, p x) = (∀ x, q x) := propext ⟨fun hp x => h x ▸ hp x, fun hq x => (h x).symm ▸ hq x⟩
theorem exists_congr_eq {α : Sort u} {p q : α → Prop} (h : ∀ x, p x = q x) :
    (∃ x, p x) = (∃ x, q x) :=
  propext ⟨fun ⟨x, hx⟩ => ⟨x, h x ▸ hx⟩, fun ⟨x, hx⟩ => ⟨x, (h x).symm ▸ hx⟩⟩
/-- A `dite` whose branches use the condition only in proof arguments, translated as an `ite`
(`(a :: l)[i] = if h : i = 0 then a else l[i - 1]'…`, `List.getElem_cons`). -/
theorem dite_ite_lift {α : Sort u} {c c' : Prop} [hc : Decidable c] [hc' : Decidable c'] {t : c → α}
    {e : ¬c → α} {T E : α} (h₁ : c = c') (h₂ : ∀ h : c, t h = T) (h₃ : ∀ h : ¬c, e h = E) :
    dite c t e = ite c' T E := by
  subst h₁
  by_cases h : c
  · simp only [h, ↓reduceDIte, ↓reduceIte, h₂ h]
  · simp only [h, ↓reduceDIte, ↓reduceIte, h₃ h]
/-- `∃ h : P, Q h` (a proof binder: `∃ h : i < l.length, l[i] = a`) translated as `A ∧ B`. -/
theorem exists_prop_and_eq {P A B : Prop} {Q : P → Prop} (h₁ : P = A) (h₂ : ∀ hp : P, Q hp = B) :
    (∃ hp, Q hp) = (A ∧ B) :=
  propext ⟨fun ⟨hp, hq⟩ => ⟨h₁ ▸ hp, h₂ hp ▸ hq⟩, fun ⟨ha, hb⟩ => ⟨h₁ ▸ ha, (h₂ (h₁ ▸ ha)).symm ▸ hb⟩⟩
/-- `∀ h : P, Q h` over a proof (`∀ h : i ≠ 10, p i h`), translated as `A → B`. -/
theorem forall_prop_imp_eq {P A B : Prop} {Q : P → Prop} (h₁ : P = A) (h₂ : ∀ hp : P, Q hp = B) :
    (∀ hp, Q hp) = (A → B) :=
  propext ⟨fun h ha => h₂ (h₁ ▸ ha) ▸ h (h₁ ▸ ha), fun h hp => (h₂ hp).symm ▸ h (h₁ ▸ hp)⟩
theorem lambda_congr_eq {α : Sort u} {β : α → Sort v} {f g : (x : α) → β x} (h : ∀ x, f x = g x) :
    (fun x => f x) = (fun x => g x) := funext h

/-- `cong` of `ite`: the `Decidable` instances may differ -/
theorem ite_congr' {α : Sort u} {c c' : Prop} [h : Decidable c] [h' : Decidable c'] {a a' b b' : α}
    (hc : c = c') (ha : a = a') (hb : b = b') : @ite α c h a b = @ite α c' h' a' b' := by
  subst hc ha hb
  cases h <;> cases h' <;> first | rfl | contradiction
theorem decide_congr' {p q : Prop} [h : Decidable p] [h' : Decidable q] (hpq : p = q) :
    @decide p h = @decide q h' := by
  subst hpq
  cases h <;> cases h' <;> first | rfl | contradiction

theorem not_forall_exists {α : Sort u} {p : α → Prop} (h : ¬∀ x, p x) : ∃ x, ¬p x :=
  Classical.not_forall.mp h

/-- `x = True` is `x` -/
theorem eq_True (p : Prop) : (p = True) = p := propext ⟨of_eq_true, eq_true⟩
theorem eq_False (p : Prop) : (p = False) = ¬p := propext ⟨fun h hp => h ▸ hp, eq_false⟩

/-! ## cvc5's rewrite rules (RARE, `dsl-rewrite` granularity), as equations

Applied by unification of their statement with the step's conclusion (`Replay.rewriteLemmas`);
`xor a b` reads as `¬(a = b)`. -/
section Rewrites
variable {α : Sort u}

theorem bool_double_not_elim (t : Prop) : (¬¬t) = t := propext Classical.not_not
theorem bool_eq_true (t : Prop) : (t = True) = t := eq_True t
theorem bool_eq_false (t : Prop) : (t = False) = ¬t := eq_False t
theorem bool_eq_nrefl (x : Prop) : (x = ¬x) = False :=
  propext ⟨fun h => by by_cases hx : x <;> simp_all, False.elim⟩
theorem bool_impl_false1 (t : Prop) : (t → False) = ¬t := rfl
theorem bool_impl_false2 (t : Prop) : (False → t) = True := propext ⟨fun _ => trivial, fun _ h => h.elim⟩
theorem bool_impl_true1 (t : Prop) : (t → True) = True := propext ⟨fun _ => trivial, fun _ _ => trivial⟩
theorem bool_impl_true2 (t : Prop) : (True → t) = t := propext ⟨fun h => h trivial, fun h _ => h⟩
theorem bool_impl_elim (t s : Prop) : (t → s) = (¬t ∨ s) :=
  propext ⟨imp_elim, fun h ht => h.elim (fun hn => absurd ht hn) id⟩
theorem bool_dual_impl_eq (t s : Prop) : ((t → s) ∧ (s → t)) = (t = s) :=
  propext ⟨fun ⟨a, b⟩ => propext ⟨a, b⟩, fun h => h ▸ ⟨id, id⟩⟩
theorem bool_implies_de_morgan (x y : Prop) : (¬(x → y)) = (x ∧ ¬y) :=
  propext ⟨fun h => ⟨not_imp_elim1 h, not_imp_elim2 h⟩, fun ⟨a, b⟩ h => b (h a)⟩
theorem bool_and_de_morgan (x r : Prop) : (¬(x ∧ r)) = (¬x ∨ ¬r) :=
  propext ⟨not_and_or', fun h ⟨a, b⟩ => h.elim (· a) (· b)⟩
theorem bool_or_de_morgan (x r : Prop) : (¬(x ∨ r)) = (¬x ∧ ¬r) :=
  propext ⟨fun h => ⟨fun a => h (Or.inl a), fun b => h (Or.inr b)⟩, fun ⟨a, b⟩ h => h.elim a b⟩
theorem bool_or_and_distrib (a b c : Prop) : ((a ∧ b) ∨ c) = ((a ∨ c) ∧ (b ∨ c)) := by
  apply propext; constructor
  · intro h; rcases h with ⟨ha, hb⟩ | hc
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr hc, Or.inr hc⟩
  · intro ⟨h1, h2⟩
    rcases h1 with ha | hc
    · rcases h2 with hb | hc
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr hc
    · exact Or.inr hc
theorem bool_implies_or_distrib (a b z : Prop) : ((a ∨ b) → z) = ((a → z) ∧ (b → z)) :=
  propext ⟨fun h => ⟨fun x => h (Or.inl x), fun x => h (Or.inr x)⟩, fun ⟨f, g⟩ h => h.elim f g⟩
theorem bool_xor_refl (x : Prop) : (¬(x = x)) = False := propext ⟨fun h => h rfl, False.elim⟩
theorem bool_xor_nrefl (x : Prop) : (¬(x = ¬x)) = True := by
  apply propext; constructor
  · intro; trivial
  · intro _ h; by_cases hx : x <;> simp_all
theorem bool_xor_false (x : Prop) : (¬(x = False)) = x := by
  rw [eq_False]; exact propext Classical.not_not
theorem bool_xor_true (x : Prop) : (¬(x = True)) = ¬x := by rw [eq_True]
theorem bool_xor_comm (x y : Prop) : (¬(x = y)) = ¬(y = x) := propext ⟨ne_symm, ne_symm⟩
theorem bool_xor_elim (x y : Prop) : (¬(x = y)) = ((¬x) = y) := by
  by_cases hx : x <;> by_cases hy : y <;> simp_all
theorem bool_not_xor_elim (x y : Prop) : (¬¬(x = y)) = (x = y) := propext Classical.not_not
theorem bool_not_eq_elim1 (x y : Prop) : (¬(x = y)) = ((¬x) = y) := bool_xor_elim x y
theorem bool_not_eq_elim2 (x y : Prop) : (¬(x = y)) = (x = ¬y) := by
  by_cases hx : x <;> by_cases hy : y <;> simp_all

theorem ite_then_true (c x : Prop) [Decidable c] : (if c then True else x) = (c ∨ x) := by
  by_cases h : c <;> simp [h]
theorem ite_else_false (c x : Prop) [Decidable c] : (if c then x else False) = (c ∧ x) := by
  by_cases h : c <;> simp [h]
theorem ite_then_false (c x : Prop) [Decidable c] : (if c then False else x) = (¬c ∧ x) := by
  by_cases h : c <;> simp [h]
theorem ite_else_true (c x : Prop) [Decidable c] : (if c then x else True) = (¬c ∨ x) := by
  by_cases h : c <;> simp [h]
theorem ite_then_lookahead_self (c x : Prop) [Decidable c] :
    (if c then c else x) = (if c then True else x) := by by_cases h : c <;> simp [h]
theorem ite_else_lookahead_self (c x : Prop) [Decidable c] :
    (if c then x else c) = (if c then x else False) := by by_cases h : c <;> simp [h]
theorem ite_then_lookahead_not_self (c x : Prop) [Decidable c] :
    (if c then ¬c else x) = (if c then False else x) := by by_cases h : c <;> simp [h]
theorem ite_else_lookahead_not_self (c x : Prop) [Decidable c] :
    (if c then x else ¬c) = (if c then x else True) := by by_cases h : c <;> simp [h]
theorem ite_expand (c x y : Prop) [Decidable c] :
    (if c then x else y) = ((¬c ∨ x) ∧ (c ∨ y)) := by by_cases h : c <;> simp [h]
theorem bool_not_ite_elim (c x y : Prop) [Decidable c] :
    (¬if c then x else y) = (if c then ¬x else ¬y) := by by_cases h : c <;> simp [h]
theorem ite_true_cond [h : Decidable True] (x y : α) : (if True then x else y) = x := by
  cases h with | isTrue _ => rfl | isFalse h => exact absurd trivial h
theorem ite_false_cond [h : Decidable False] (x y : α) : (if False then x else y) = y := by
  cases h with | isTrue h => exact h.elim | isFalse _ => rfl
theorem ite_not_cond (c : Prop) [h : Decidable c] [h' : Decidable (¬c)] (x y : α) :
    @ite α (¬c) h' x y = @ite α c h y x := by
  cases h <;> cases h' <;> simp_all
theorem ite_eq_branch (c : Prop) [Decidable c] (x : α) : (if c then x else x) = x := by
  by_cases h : c <;> simp [h]
theorem ite_then_lookahead (c : Prop) [Decidable c] (x y z : α) :
    (if c then (if c then x else y) else z) = (if c then x else z) := by by_cases h : c <;> simp [h]
theorem ite_else_lookahead (c : Prop) [Decidable c] (x y z : α) :
    (if c then x else (if c then y else z)) = (if c then x else z) := by by_cases h : c <;> simp [h]
theorem ite_then_neg_lookahead (c : Prop) [Decidable c] [Decidable (¬c)] (x y z : α) :
    (if c then (if ¬c then x else y) else z) = (if c then y else z) := by by_cases h : c <;> simp [h]
theorem ite_else_neg_lookahead (c : Prop) [Decidable c] [Decidable (¬c)] (x y z : α) :
    (if c then x else (if ¬c then y else z)) = (if c then x else y) := by by_cases h : c <;> simp [h]

theorem eq_refl_true (t : α) : (t = t) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩
theorem eq_symm_eq (t s : α) : (t = s) = (s = t) := propext ⟨Eq.symm, Eq.symm⟩
theorem eq_ite_lift (C : Prop) [Decidable C] (t s r : α) :
    ((if C then t else s) = r) = (if C then t = r else s = r) := by by_cases h : C <;> simp [h]

theorem ite_eq_rule (c : Prop) [Decidable c] (t₁ t₂ : α) :
    if c then (if c then t₁ else t₂) = t₁ else (if c then t₁ else t₂) = t₂ := by
  by_cases h : c <;> simp [h]

theorem forall_ne_or (t : α) (P : α → Prop) : (∀ x, ¬(x = t) ∨ P x) = P t :=
  propext ⟨fun h => (h t).resolve_left (fun h' => h' rfl), fun h x => (Classical.em (x = t)).elim
    (fun e => Or.inr (e ▸ h)) Or.inl⟩
theorem forall_ne_false (t : α) : (∀ x, ¬(x = t)) = False :=
  propext ⟨fun h => h t rfl, False.elim⟩

theorem exists_elim1 {p : α → Prop} : (∃ x, p x) = ¬∀ x, ¬p x :=
  propext ⟨fun ⟨x, h⟩ hn => hn x h, fun h => Classical.byContradiction fun hn => h fun x hx => hn ⟨x, hx⟩⟩

/-- miniscoping (`quant-miniscope-or`, by `simp`): a disjunct without the variable -/
theorem forall_or_left' {q : Prop} {p : α → Prop} : (∀ x, q ∨ p x) = (q ∨ ∀ x, p x) :=
  propext ⟨fun h => (Classical.em q).elim Or.inl fun hq => Or.inr fun x => (h x).resolve_left hq,
    fun h x => h.elim Or.inl fun h' => Or.inr (h' x)⟩
theorem forall_or_right' {q : Prop} {p : α → Prop} : (∀ x, p x ∨ q) = ((∀ x, p x) ∨ q) :=
  propext ⟨fun h => (Classical.em q).elim Or.inr fun hq => Or.inl fun x => (h x).resolve_right hq,
    fun h x => h.elim (fun h' => Or.inl (h' x)) Or.inr⟩
theorem forall_and' {p q : α → Prop} : (∀ x, p x ∧ q x) = ((∀ x, p x) ∧ ∀ x, q x) :=
  propext forall_and
theorem forall_imp_left' {q : Prop} {p : α → Prop} : (∀ x, q → p x) = (q → ∀ x, p x) :=
  propext ⟨fun h hq x => h x hq, fun h x hq => h hq x⟩
theorem forall_ite' {c : Prop} [Decidable c] {p q : α → Prop} :
    (∀ x, if c then p x else q x) = (if c then ∀ x, p x else ∀ x, q x) := by
  by_cases h : c <;> simp [h]

end Rewrites

/-! ## Bridges (a Lean fact ↦ the reading of its translation) -/
theorem eq_True_symm (p : Prop) : p = (p = True) := (eq_True p).symm
theorem not_eq_False_symm (p : Prop) : (¬p) = (p = False) := (eq_False p).symm
theorem curry_eq (a b c : Prop) : (a → b → c) = (a ∧ b → c) :=
  propext ⟨fun h ⟨x, y⟩ => h x y, fun h x y => h ⟨x, y⟩⟩
theorem forall_bool_prop {P : Bool → Prop} {Q : Prop → Prop} (h : ∀ a : Prop, P (@decide a (Classical.propDecidable a)) = Q a) :
    (∀ b, P b) = (∀ a, Q a) := by
  apply propext; constructor
  · intro hp a; rw [← h a]; exact hp _
  · intro hq b
    have := h (b = true)
    have e : @decide (b = true) (Classical.propDecidable _) = b := by cases b <;> simp
    rw [e] at this; rw [this]; exact hq _
theorem bool_eq_prop (x y : Bool) : (x = y) = ((x = true) = (y = true)) := by
  cases x <;> cases y <;> simp
theorem decide_eq_true_symm (b : Bool) (inst : Decidable (b = true)) : b = @decide (b = true) inst := by
  cases b <;> simp
theorem bool_true_lift : (true = true) = True := propext ⟨fun _ => trivial, fun _ => rfl⟩
theorem bool_false_lift : (false = true) = False := propext ⟨Bool.noConfusion, False.elim⟩
theorem bnot_lift {x : Bool} {X : Prop} (h : (x = true) = X) : ((!x) = true) = ¬X := by
  subst h; cases x <;> simp
theorem band_lift {x y : Bool} {X Y : Prop} (h₁ : (x = true) = X) (h₂ : (y = true) = Y) :
    ((x && y) = true) = (X ∧ Y) := by subst h₁ h₂; cases x <;> cases y <;> simp
theorem bor_lift {x y : Bool} {X Y : Prop} (h₁ : (x = true) = X) (h₂ : (y = true) = Y) :
    ((x || y) = true) = (X ∨ Y) := by subst h₁ h₂; cases x <;> cases y <;> simp
/-- a `Bool`-valued `if` under `= true` (`(if c then a else b) = true` read as
`if c' then A else B`) -/
theorem bool_ite_lift {c c' : Prop} [hc : Decidable c] [hc' : Decidable c'] {a b : Bool} {A B : Prop}
    (h : c = c') (ha : (a = true) = A) (hb : (b = true) = B) :
    ((if c then a else b) = true) = (if c' then A else B) := by
  subst h ha hb; by_cases h : c <;> simp [h]
theorem decide_lift {q Q : Prop} [inst : Decidable q] (h : q = Q) : (@decide q inst = true) = Q := by
  subst h; simp
theorem beq_lift {α : Type u} [BEq α] [LawfulBEq α] {x y X Y : α} (h₁ : x = X) (h₂ : y = Y) :
    ((x == y) = true) = (X = Y) := by subst h₁ h₂; simp
theorem bool_eq_false_lift (b : Bool) : (b = false) = ¬(b = true) := by cases b <;> simp
theorem bool_app_lift {x y : Bool} (h : x = y) : (x = true) = (y = true) := by rw [h]
theorem decide_term_lift {e : Bool} {Q : Prop} (inst : Decidable Q) (h : (e = true) = Q) :
    e = @decide Q inst := by subst h; cases e <;> simp

theorem nat_eq_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    (x = y) = (X = Y) := by subst h₁ h₂; apply propext; omega
theorem nat_lt_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    (x < y) = (X < Y) := by subst h₁ h₂; apply propext; omega
theorem nat_le_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    (x ≤ y) = (X ≤ Y) := by subst h₁ h₂; apply propext; omega
theorem nat_add_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x + y : Nat) : Int) = X + Y := by subst h₁ h₂; omega
theorem nat_mul_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x * y : Nat) : Int) = X * Y := by subst h₁ h₂; simp
theorem nat_succ_lift {x : Nat} {X : Int} (h₁ : (x : Int) = X) : ((x + 1 : Nat) : Int) = X + 1 := by
  subst h₁; omega
theorem nat_sub_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x - y : Nat) : Int) = @ite Int (X ≥ Y) (Classical.propDecidable _) (X - Y) 0 := by
  subst h₁ h₂; by_cases h : (y : Int) ≤ x <;> simp [h] <;> omega
theorem nat_div_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x / y : Nat) : Int) = X / Y := by subst h₁ h₂; simp
theorem nat_div_lift' {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x / y : Nat) : Int) = @ite Int (Y = 0) (Classical.propDecidable _) 0 (X / Y) := by
  subst h₁ h₂; by_cases h : (y : Int) = 0 <;> simp [h] <;> omega
theorem nat_mod_lift {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x % y : Nat) : Int) = X % Y := by subst h₁ h₂; simp
theorem nat_mod_lift' {x y : Nat} {X Y : Int} (h₁ : (x : Int) = X) (h₂ : (y : Int) = Y) :
    ((x % y : Nat) : Int) = @ite Int (Y = 0) (Classical.propDecidable _) X (X % Y) := by
  subst h₁ h₂; by_cases h : (y : Int) = 0 <;> simp [h] <;> omega
theorem nat_cast_lift {x y : Nat} (h : x = y) : (x : Int) = (y : Int) := by rw [h]
theorem nat_ite_lift {c C : Prop} [h : Decidable c] [h' : Decidable C] {a b : Nat} {A B : Int}
    (hc : c = C) (ha : (a : Int) = A) (hb : (b : Int) = B) :
    ((@ite Nat c h a b : Nat) : Int) = @ite Int C h' A B := by
  subst hc ha hb; cases h <;> cases h' <;> simp_all
theorem int_mod_lift {n m N M : Int} (h₁ : n = N) (h₂ : m = M) :
    n % m = @ite Int (M = 0) (Classical.propDecidable _) N (N % M) := by
  subst h₁ h₂; by_cases h : m = 0 <;> simp [h]
theorem int_div_lift {n m N M : Int} (h₁ : n = N) (h₂ : m = M) :
    n / m = @ite Int (M = 0) (Classical.propDecidable _) 0 (N / M) := by
  subst h₁ h₂; by_cases h : m = 0 <;> simp [h]
theorem rat_div_lift {x y X Y : Rat} (h₁ : x = X) (h₂ : y = Y) :
    x / y = @ite Rat (Y = 0) (Classical.propDecidable _) 0 (X / Y) := by
  subst h₁ h₂; by_cases h : y = 0 <;> simp [h, Rat.div_def]
/-- `arith_reduction` of `mod`/`div` (cvc5's `OperatorElim`) -/
theorem int_div_mod_red (n m : Int) : n % m = n - m * (n / m) ∧
    (m > 0 → m * (n / m) ≤ n ∧ n < m * (n / m + 1)) ∧ (m < 0 → m * (n / m) ≤ n ∧ n < m * (n / m + -1)) := by
  have e := Int.mul_ediv_add_emod n m
  refine ⟨by omega, fun hm => ?_, fun hm => ?_⟩
  · have h1 := Int.emod_nonneg n (by omega : m ≠ 0)
    have h2 := Int.emod_lt_of_pos n hm
    rw [Int.mul_add]; omega
  · have h1 := Int.emod_nonneg n (by omega : m ≠ 0)
    have h2 : n % m < -m := by have := Int.emod_lt n (by omega : m ≠ 0); omega
    rw [Int.mul_add]; omega

/-- `arith_reduction` of `div` (cvc5's `OperatorElim`: the lemma of `mod`, whose quotient is the
purified `div` term, read back as `n / m`; `Tests/ProofReconMVars.lean`) -/
theorem int_div_red (n m : Int) : n / m = n / m ∧
    (m > 0 → m * (n / m) ≤ n ∧ n < m * (n / m + 1)) ∧ (m < 0 → m * (n / m) ≤ n ∧ n < m * (n / m + -1)) :=
  ⟨rfl, (int_div_mod_red n m).2⟩
/-- `arith_reduction` of `mod`/`div` by a positive (negative) numeral: the guard evaluated -/
theorem int_mod_red_pos (n m : Int) (hm : m > 0) :
    n % m = n - m * (n / m) ∧ m * (n / m) ≤ n ∧ n < m * (n / m + 1) :=
  ⟨(int_div_mod_red n m).1, (int_div_mod_red n m).2.1 hm⟩
theorem int_div_red_pos (n m : Int) (hm : m > 0) :
    n / m = n / m ∧ m * (n / m) ≤ n ∧ n < m * (n / m + 1) :=
  ⟨rfl, (int_div_mod_red n m).2.1 hm⟩
theorem int_mod_red_neg (n m : Int) (hm : m < 0) :
    n % m = n - m * (n / m) ∧ m * (n / m) ≤ n ∧ n < m * (n / m + -1) :=
  ⟨(int_div_mod_red n m).1, (int_div_mod_red n m).2.2 hm⟩
theorem int_div_red_neg (n m : Int) (hm : m < 0) :
    n / m = n / m ∧ m * (n / m) ≤ n ∧ n < m * (n / m + -1) :=
  ⟨rfl, (int_div_mod_red n m).2.2 hm⟩
/-- `arith_reduction` of `mod_total`/`div_total` (by zero: `@mod_by_zero`, `@int_div_by_zero`) -/
theorem int_mod_total_red (n m : Int) :
    n % m = @ite Int (m = 0) (Classical.propDecidable _) (n % 0) (n % m) := by
  by_cases h : m = 0 <;> simp [h]
theorem int_div_total_red (n m : Int) :
    n / m = @ite Int (m = 0) (Classical.propDecidable _) (n / 0) (n / m) := by
  by_cases h : m = 0 <;> simp [h]

/-- `arith-int-geq-tighten` (the bounds on `cc` are evaluated by the kernel) -/
theorem int_geq_tighten (t : Int) (c : Rat) (cc : Int) (h1 : ((cc - 1 : Int) : Rat) < c) (h2 : c ≤ (cc : Rat)) :
    ((t : Rat) ≥ c) = (t ≥ cc) := by
  apply propext; constructor
  · intro h
    have : ((cc - 1 : Int) : Rat) < (t : Rat) := Std.lt_of_lt_of_le h1 h
    have := Rat.intCast_lt_intCast.mp this
    omega
  · intro h
    have : (cc : Rat) ≤ (t : Rat) := Rat.intCast_le_intCast.mpr h
    exact Std.le_trans h2 this

theorem toNat_lift {e : Nat} {X : Int} (h : (e : Int) = X) : e = Int.toNat X := by subst h; simp
theorem toNat_guard {x : Int} (h : x ≥ 0) : ((Int.toNat x : Nat) : Int) = x := Int.toNat_of_nonneg h
theorem forall_nat_lift {B : Nat → Prop} {B' : Int → Prop} (h : ∀ n : Nat, B n = B' (n : Int)) :
    (∀ n, B n) = (∀ x : Int, x ≥ 0 → B' x) := by
  apply propext; constructor
  · intro hb x hx
    have := h x.toNat
    rw [Int.toNat_of_nonneg hx] at this
    exact this ▸ hb _
  · intro hb n; rw [h]; exact hb _ (by omega)
theorem exists_nat_lift {B : Nat → Prop} {B' : Int → Prop} (h : ∀ n : Nat, B n = B' (n : Int)) :
    (∃ n, B n) = (∃ x : Int, x ≥ 0 ∧ B' x) := by
  apply propext; constructor
  · intro ⟨n, hn⟩; exact ⟨n, by omega, h n ▸ hn⟩
  · intro ⟨x, hx, hb⟩
    refine ⟨x.toNat, ?_⟩
    rw [h, Int.toNat_of_nonneg hx]; exact hb
theorem exists_bool_prop {P : Bool → Prop} {Q : Prop → Prop}
    (h : ∀ a : Prop, P (@decide a (Classical.propDecidable a)) = Q a) : (∃ b, P b) = (∃ a, Q a) := by
  apply propext; constructor
  · intro ⟨b, hb⟩
    refine ⟨b = true, ?_⟩
    rw [← h]
    have e : @decide (b = true) (Classical.propDecidable _) = b := by cases b <;> simp
    rw [e]; exact hb
  · intro ⟨a, ha⟩; exact ⟨_, (h a).symm ▸ ha⟩
theorem ite_lift {α : Sort u} {c C : Prop} [h : Decidable c] [h' : Decidable C] {a A b B : α}
    (hc : c = C) (ha : a = A) (hb : b = B) : @ite α c h a b = @ite α C h' A B := ite_congr' hc ha hb
theorem iff_eq_eq' (a b : Prop) : (a ↔ b) = (a = b) := propext ⟨propext, fun h => h ▸ Iff.rfl⟩

/-! Theories (sets, arrays): extensionality through the membership / read function `f`. -/

/-- Equality of sets / arrays as equality of their memberships / reads, given extensionality. -/
theorem ext_eq_of {T : Sort u} {α : Sort v} {β : Sort w} (f : T → α → β)
    (ext : ∀ A B : T, (∀ x, f A x = f B x) → A = B) (A B : T) :
    (A = B) = (∀ x, f A x = f B x) :=
  propext ⟨fun h _ => h ▸ rfl, ext A B⟩

/-- cvc5's `sets_ext` / `arrays_ext`: two different sets (arrays) differ at the skolem
`ε x, ¬ f x = g x` (`@sets_deq_diff`, `@array_deq_diff`). -/
theorem deq_diff_ne {α : Sort u} {β : Sort v} [Nonempty α] {P : Prop} (f g : α → β)
    (ext : (∀ x, f x = g x) → P) (h : ¬P) :
    ¬ f (Classical.epsilon fun x => ¬ f x = g x) = g (Classical.epsilon fun x => ¬ f x = g x) := by
  intro he
  apply h; apply ext; intro x
  apply Classical.byContradiction; intro hx
  exact (Classical.epsilon_spec (p := fun x => ¬ f x = g x) ⟨x, hx⟩) he

end Smgmt.Proof
