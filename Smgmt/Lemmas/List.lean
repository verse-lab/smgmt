module
public import Smgmt.Attr

@[expose] public section
/-!
# Standard `@[smt]` lemmas for `List`

`List α` is an abstract sort for the solver and its operations are uninterpreted functions, so
these lemmas are all it knows about them. The selection follows what core tags `@[simp]` /
`@[grind]`, restricted to first-order statements with good E-matching triggers:

* no `Fin`, no proof-carrying `l[i]'h` (only `l[i]?`), no `match` in the statement;
* recursion on `Nat` is stated with `if`/`i - 1` or a `0 < i` premise rather than `i + 1`
  patterns (arithmetic cannot occur in triggers);
* no lemmas that generate unboundedly many new terms (e.g. `replicate_succ`, `take_add_one`,
  `exists_cons_of_length_pos`) or both directions of a rewrite.

Lemmas from core whose type/instance binders are not all leading (`{n : Nat} {α : Type}`) are
restated below, since monomorphisation only instantiates the leading type-level binders.
-/

namespace Smgmt.Lemmas.List

theorem map_replicate {α β : Type _} {f : α → β} {n : Nat} {a : α} :
    List.map f (List.replicate n a) = List.replicate n (f a) :=
  _root_.List.map_replicate

theorem getElem?_replicate {α : Type _} {n : Nat} {a : α} {i : Nat} :
    (List.replicate n a)[i]? = if i < n then some a else none :=
  _root_.List.getElem?_replicate

theorem zip_cons_cons {α β : Type _} {a : α} {as : List α} {b : β} {bs : List β} :
    (a :: as).zip (b :: bs) = (a, b) :: as.zip bs :=
  _root_.List.zip_cons_cons

theorem filter_replicate {α : Type _} {n : Nat} {a : α} {p : α → Bool} :
    (List.replicate n a).filter p = if p a then List.replicate n a else [] :=
  _root_.List.filter_replicate

/-- `List.find?_cons` with `if` instead of `match`. -/
theorem find?_cons {α : Type _} {p : α → Bool} {a : α} {l : List α} :
    List.find? p (a :: l) = if p a = true then some a else List.find? p l := by
  cases h : p a <;> simp [h]

end Smgmt.Lemmas.List

-- constructors
attribute [smt] List.cons_ne_nil List.cons_eq_cons

-- length
attribute [smt] List.length_nil List.length_cons List.length_append List.length_reverse
  List.length_map List.length_take List.length_drop List.length_replicate
  List.length_filter_le List.length_eq_zero_iff List.length_set List.length_zip
  List.length_tail

-- append
attribute [smt] List.nil_append List.append_nil List.append_assoc List.cons_append
  List.append_eq_nil_iff List.append_left_inj List.append_right_inj

-- reverse
attribute [smt] List.reverse_nil List.reverse_cons List.reverse_append List.reverse_reverse

-- map
attribute [smt] List.map_nil List.map_cons List.map_append List.map_reverse
  Smgmt.Lemmas.List.map_replicate

-- membership
attribute [smt] List.mem_cons List.not_mem_nil List.mem_append List.mem_reverse List.mem_map
  List.mem_filter List.mem_replicate List.mem_range

-- head? / getLast? / tail
attribute [smt] List.head?_nil List.head?_cons List.head?_append List.head?_eq_none_iff
  List.getLast?_nil List.getLast?_cons List.getLast?_append List.getLast?_concat
  List.getLast?_eq_none_iff List.tail_cons

-- l[i]? / getD
attribute [smt] List.getElem?_nil List.getElem?_cons List.getElem?_append List.getElem?_map
  Smgmt.Lemmas.List.getElem?_replicate List.getElem?_reverse List.getElem?_take
  List.getElem?_drop List.getElem?_set List.getElem?_eq_none_iff List.mem_of_getElem?
  List.getD_eq_getElem?_getD

-- take / drop
attribute [smt] List.take_nil List.take_zero List.take_cons List.drop_nil List.drop_zero
  List.drop_cons List.take_append_drop List.take_of_length_le List.drop_of_length_le
  List.take_append List.drop_append

-- range / concat
attribute [smt] List.length_range List.concat_eq_append

-- sum
attribute [smt] List.sum_nil List.sum_cons List.sum_append_nat List.sum_append_int

-- contains (needs `LawfulBEq`)
attribute [smt] List.contains_iff_mem

-- filter
attribute [smt] List.filter_nil List.filter_cons List.filter_append

-- any / all
attribute [smt] List.any_nil List.any_cons List.all_nil List.all_cons
  List.any_eq_true List.all_eq_true

-- isEmpty
attribute [smt] List.isEmpty_iff

-- folds
attribute [smt] List.foldl_nil List.foldl_cons List.foldr_nil List.foldr_cons

-- zip
attribute [smt] List.zip_nil_left List.zip_nil_right Smgmt.Lemmas.List.zip_cons_cons

-- count / find?
attribute [smt] List.count_nil List.count_cons List.find?_nil Smgmt.Lemmas.List.find?_cons
attribute [smt] List.countP_nil List.countP_cons

/-! ### Beyond the basics: the first-order part of core's `@[grind]` set

Selected from the `@[grind]` / `grind_pattern` lemmas of `Init/Data/List/{Basic,Lemmas,Count,Erase,
Find,TakeDrop}` and `Init/GetElem`, with the restrictions above. Left out: lemmas that only restate
others (`contains_cons` next to `contains_iff_mem`), rewrites to bigger terms
(`count_eq_length_filter`, `take_add`), commutations (`erase_comm`, `eraseP_comm`), statements with
`l[i]` under a binder or in a `dite` (`getElem_append`, `getElem_cons`, `count_set`), and
existentials over lists (`head?_eq_some_iff`). Sublist / prefix / perm facts: `Lemmas/Sublist.lean`.

All of them are `@[smt guarded]`: relevant only when their left-hand side (and premises) occur,
not merely because they share a constant (`List.length`, `++`) with the problem. Without that,
they doubled the lemma sets of the list-heavy scaling problems (`scale_append_64` lost). -/

-- basics
attribute [smt guarded] List.tail_nil List.replicate_zero List.isEmpty_nil List.isEmpty_cons
  List.reverse_replicate Smgmt.Lemmas.List.filter_replicate

-- l[i]? (`∃ h : i < l.length, l[i] = a` is `i < l.length ∧ l[i] = a` for the solver)
attribute [smt guarded] List.getElem?_eq_some_iff List.getElem?_eq_getElem

-- head? / getLast?
attribute [smt guarded] List.head?_reverse List.getLast?_reverse List.getLast?_map List.head?_replicate
  List.getLastD_eq_getLast? List.headD_eq_head?_getD

-- any / all / contains
attribute [smt guarded] List.any_append List.all_append List.any_reverse List.all_reverse
  List.contains_append List.contains_reverse

-- insert (needs `LawfulBEq`)
attribute [smt guarded] List.insert_nil List.mem_insert_iff List.length_insert List.insert_append
  List.insert_replicate_self

-- take / drop
attribute [smt guarded] List.take_length List.drop_length List.take_take List.take_replicate
  List.drop_replicate List.take_append_of_le_length List.drop_append_of_le_length
  List.take_append_length List.drop_append_length

-- find?
attribute [smt guarded] List.find?_eq_none List.find?_isSome List.head?_filter List.find?_replicate

-- count / countP
attribute [smt guarded] List.countP_append List.countP_reverse
  List.count_append List.count_reverse List.count_eq_zero
  List.count_replicate List.count_erase List.count_insert List.count_tail

-- erase / eraseP
attribute [smt guarded] List.erase_nil List.erase_cons List.eraseP_nil List.eraseP_cons
  List.length_eraseP List.length_erase List.eraseP_append List.erase_append
  List.eraseP_replicate List.erase_replicate List.mem_eraseP_of_neg List.mem_erase_of_ne

-- (facts whose conclusion has only common constants, `a ∈ l`, `x ≤ l.length`: `guarded` asks for
-- all their constants)
attribute [smt guarded] List.length_pos_of_mem List.getElem_mem List.mem_of_head?
  List.mem_of_getLast? List.find?_some List.mem_of_find?_eq_some List.countP_le_length
  List.count_le_length List.mem_of_mem_eraseP List.mem_of_mem_erase
