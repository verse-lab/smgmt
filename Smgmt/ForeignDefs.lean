module

@[expose] public section
/-!
# Copies of foreign definitions, with lemmas (for `Smgmt/Foreign.lean`)

`Smgmt.LeanSmt.distinctN` is a copy of lean-smt's `distinctN` (with `andN`, `distinctPairs`;
`Smt/Reconstruct/Prop/Core.lean`). The translator checks that lean-smt's constant is
*definitionally equal* to the copy (`@distinctN α =?= @Smgmt.LeanSmt.distinctN α`: a check of the
definitions, independent of any list), and then proves facts about an application `distinctN xs`
through the lemmas below, which are about the copy. Facts about a list literal of 240 elements
proved by unfolding it (its 28 680 pairwise disequalities) exceeded the recursion depth
(`Tests/ForeignLarge.lean`).
-/
namespace Smgmt.LeanSmt

universe u

def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)

theorem andN_iff : ∀ ps : List Prop, andN ps ↔ ∀ p ∈ ps, p
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | [p] => by
    show p ↔ _
    rw [List.forall_mem_cons]
    exact ⟨fun h => ⟨h, fun _ h' => (nomatch h')⟩, fun h => h.1⟩
  | p :: q :: ps => by
    show p ∧ andN (q :: ps) ↔ _
    rw [List.forall_mem_cons, andN_iff (q :: ps)]

theorem distinctPairs_foldr {α : Type u} (xs : List α) :
    xs.foldr (init := (([] : List α), ([] : List (List Prop)))) (fun x (ys, acc) =>
      (x :: ys, ys.map (fun y => x ≠ y) :: acc)) =
    (xs, (xs.foldr (init := (([] : List α), ([] : List (List Prop)))) (fun x (ys, acc) =>
      (x :: ys, ys.map (fun y => x ≠ y) :: acc))).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]

theorem distinctPairs_cons {α : Type u} (x : α) (xs : List α) :
    distinctPairs (x :: xs) = xs.map (fun y => x ≠ y) ++ distinctPairs xs := by
  unfold distinctPairs
  simp only [List.foldr_cons]
  rw [distinctPairs_foldr xs]
  simp

theorem distinctN_nodup {α : Type u} : ∀ xs : List α, distinctN xs → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    unfold distinctN at h
    rw [distinctPairs_cons, andN_iff] at h
    have h1 : ∀ y ∈ xs, x ≠ y := fun y hy => h _ (List.mem_append_left _ (List.mem_map_of_mem hy))
    have h2 : distinctN xs := by
      unfold distinctN; rw [andN_iff]; exact fun p hp => h p (List.mem_append_right _ hp)
    exact List.nodup_cons.2 ⟨fun hx => h1 x hx rfl, distinctN_nodup xs h2⟩

/-- The position of `x` in `xs` (its first one; `xs.length` if there is none). `xs` is an
implicit argument, so that the translator makes `listIdx (xs := xs)` one function symbol of the
elements (the key of the symbol, `Smgmt/Translate.lean`), not a function of a list. -/
noncomputable def listIdx {α : Type u} {xs : List α} (x : α) : Nat :=
  @List.idxOf α (@instBEqOfDecidableEq α (Classical.typeDecidableEq α)) x xs

/-- The facts the translator sends for a long `distinctN xs` (`D` is lean-smt's `@distinctN α`,
`hD` is checked by `rfl`): the elements have their positions as indices, so two of them are
different. -/
theorem listIdx_of_distinctN {α : Type u} (D : List α → Prop) (hD : D = distinctN) (xs : List α)
    (h : D xs) (i : Nat) (hi : i < xs.length) : @listIdx α xs xs[i] = i := by
  subst hD
  unfold listIdx
  exact @List.Nodup.idxOf_getElem α (@instBEqOfDecidableEq α (Classical.typeDecidableEq α)) _ xs
    (distinctN_nodup xs h) i hi

end Smgmt.LeanSmt
