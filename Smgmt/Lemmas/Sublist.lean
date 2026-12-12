module
public import Smgmt.Attr

@[expose] public section
/-!
# `@[smt]` lemmas for `List.Subset`, `List.Sublist`, prefixes / suffixes / infixes and `List.Perm`

The first-order part of core's `@[grind]` / `grind_pattern` lemmas of `Init/Data/List/{Sublist,
Count,Erase,Perm}`. Each mentions one of these predicates, so without one in the problem none is
relevant: they are `@[smt guarded]` (needed for the facts with a conclusion of common constants,
such as `Sublist.length_le`, which the relevance filter would otherwise keep in every problem
with a `length`, and which made the `scale_append_*` family slower). Left out: existentials
over lists (`sublist_cons_iff`, `cons_sublist_iff`, `sublist_map_iff`, …), `filterMap` / `pmap` /
`takeWhile` / `Nodup` variants, and both directions of the reverse rewrites.

`perm_iff_count` (`l₁ ~ l₂ ↔ ∀ a, count a l₁ = count a l₂`, `@[grind =]`) is given as its two
halves: `Perm.count`, and `perm_of_count_countDiff`, in which the `∀ a` of the premise (an
existential, which the solver would skolemise internally, so its instances could not be replayed)
is replaced by an explicit witness `countDiff`.
-/

namespace Smgmt.Lemmas.List

/-- A point where the counts in `l₁` and `l₂` differ, if there is one. -/
noncomputable def countDiff {α : Type _} [BEq α] (l₁ l₂ : List α) [Nonempty α] : α :=
  Classical.epsilon fun a => List.count a l₁ ≠ List.count a l₂

/-- The `←` half of `List.perm_iff_count`, skolemised: `countDiff` is a witness. (`[Nonempty α]`
comes after the lists, so that monomorphisation can discharge it with a local variable of type
`α`, see `dischargeInstArgs`; without such a variable the fact keeps the premise and is of no
use.) -/
theorem perm_of_count_countDiff {α : Type _} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} [Nonempty α]
    (h : List.count (countDiff l₁ l₂) l₁ = List.count (countDiff l₁ l₂) l₂) : l₁.Perm l₂ := by
  refine List.perm_iff_count.mpr fun a => Classical.byContradiction fun hne => ?_
  exact (Classical.epsilon_spec (p := fun a => List.count a l₁ ≠ List.count a l₂) ⟨a, hne⟩) h

end Smgmt.Lemmas.List

-- subset
attribute [smt guarded] List.subset_def List.nil_subset List.Subset.refl List.subset_nil
  List.map_subset List.filter_subset List.take_subset List.drop_subset List.eraseP_subset
  List.erase_subset

-- sublist
attribute [smt guarded] List.nil_sublist List.Sublist.refl List.sublist_nil List.cons_sublist_cons
  List.singleton_sublist List.Sublist.subset List.Sublist.length_le List.Sublist.eq_of_length_le
  List.Sublist.head_mem List.Sublist.getLast_mem List.tail_sublist List.Sublist.tail
  List.Sublist.of_cons_cons List.Sublist.map List.Sublist.filter List.sublist_append_left
  List.sublist_append_right List.sublist_append_of_sublist_left
  List.sublist_append_of_sublist_right List.append_sublist_append_left
  List.append_sublist_append_right List.Sublist.append List.Sublist.middle List.reverse_sublist
  List.Sublist.drop List.take_sublist List.drop_sublist List.drop_sublist_drop_left
  List.eraseP_sublist List.Sublist.eraseP List.Sublist.erase List.replicate_sublist_iff
  List.Sublist.countP_le List.Sublist.count_le List.Sublist.find?_isSome
  List.Sublist.find?_eq_none

-- prefix / suffix / infix
attribute [smt guarded] List.prefix_append List.suffix_append List.infix_append' List.IsPrefix.isInfix
  List.IsSuffix.isInfix List.nil_prefix List.nil_suffix List.nil_infix List.prefix_rfl
  List.suffix_rfl List.infix_rfl List.suffix_cons List.tail_suffix List.IsPrefix.trans
  List.IsSuffix.trans List.IsInfix.trans List.prefix_append_of_prefix List.suffix_append_of_suffix
  List.infix_append_of_infix_left List.infix_append_of_infix_right List.infix_nil List.prefix_nil
  List.suffix_nil List.IsInfix.length_le List.IsPrefix.length_le List.IsSuffix.length_le
  List.IsPrefix.mem List.IsSuffix.mem List.IsInfix.mem List.reverse_suffix List.reverse_prefix
  List.reverse_infix List.cons_prefix_cons List.take_prefix List.drop_suffix List.IsPrefix.map
  List.IsSuffix.map List.IsInfix.map List.IsPrefix.filter List.IsSuffix.filter
  List.IsInfix.filter List.IsPrefix.countP_le List.IsSuffix.countP_le List.IsInfix.countP_le
  List.IsPrefix.count_le List.IsSuffix.count_le List.IsInfix.count_le List.IsPrefix.eraseP
  List.IsPrefix.erase List.prefix_take_iff List.IsPrefix.find?_eq_some List.IsPrefix.find?_eq_none
  List.IsSuffix.find?_eq_none

-- permutations
attribute [smt guarded] List.Perm.refl List.Perm.symm List.nil_perm List.perm_nil List.perm_cons
  List.Perm.mem_iff List.Perm.length_eq List.Perm.count
  List.Perm.append List.Perm.map List.Perm.filter List.Perm.erase List.Perm.insert
-- (not guarded: `countDiff` never occurs in a problem; it is triggered by `Perm`)
attribute [smt] Smgmt.Lemmas.List.perm_of_count_countDiff
