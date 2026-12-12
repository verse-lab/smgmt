module
public import Smgmt.Attr

@[expose] public section
/-!
# Standard `@[smt]` lemmas for `Option`

`Option α` is an abstract sort for the solver: these lemmas give it the constructor facts
(distinctness, injectivity), the link between `isSome`/`isNone` and `= none`, and the
computation rules of the common combinators.
-/

namespace Smgmt.Lemmas.Option

-- core states these with a type binder after a value binder; restated with leading types
theorem map_eq_none_iff {α β : Type _} {f : α → β} {x : Option α} :
    Option.map f x = none ↔ x = none :=
  _root_.Option.map_eq_none_iff

theorem map_eq_some_iff {α β : Type _} {f : α → β} {x : Option α} {b : β} :
    Option.map f x = some b ↔ ∃ a, x = some a ∧ f a = b :=
  _root_.Option.map_eq_some_iff

end Smgmt.Lemmas.Option

-- constructors
attribute [smt] Option.some_ne_none Option.some_inj

-- isSome / isNone
attribute [smt] Option.isSome_some Option.isSome_none
  Option.isSome_iff_ne_none Option.isNone_iff_eq_none Option.isSome_iff_exists

-- getD / get!
attribute [smt] Option.getD_some Option.getD_none Option.get!_some

-- map
attribute [smt] Option.map_some Option.map_none Option.isSome_map
  Smgmt.Lemmas.Option.map_eq_none_iff Smgmt.Lemmas.Option.map_eq_some_iff

-- bind
attribute [smt] Option.bind_some Option.bind_none

-- or (used by `List.head?_append` / `List.getLast?_append`)
attribute [smt] Option.some_or Option.none_or Option.or_none

/-! ### Beyond the basics: the first-order part of core's `@[grind]` set

From `Init/Data/Option/{Basic,Lemmas,List}`. Left out: `pbind` / `pmap` / `pelim` / `join` /
`merge` / `get` (proof-carrying or nested-`Option` variants), monadic combinators, `elim`, the
order instances, and both directions of `_=_` rewrites (`or_assoc`, `map_or`). `@[smt guarded]`,
as the additions in `Lemmas/List.lean`. -/

-- membership (`a ∈ o` for `Option`), isNone
attribute [smt guarded] Option.mem_def Option.isNone_none Option.isNone_some Option.isNone_map
  Option.not_isSome Option.not_isNone

-- any / all
attribute [smt guarded] Option.any_none Option.any_some Option.all_none Option.all_some

-- bind / filter / guard
attribute [smt guarded] Option.bind_fun_some Option.isSome_bind Option.isNone_bind Option.filter_none
  Option.filter_some Option.isSome_filter Option.isNone_filter Option.guard_apply
  Option.isSome_guard Option.isNone_guard Option.getD_guard Option.bind_guard

-- or
attribute [smt guarded] Option.or_some Option.or_self Option.isSome_or Option.isNone_or Option.getD_or

-- toList
attribute [smt guarded] Option.toList_some Option.toList_none Option.length_toList Option.mem_toList
  Option.head?_toList
