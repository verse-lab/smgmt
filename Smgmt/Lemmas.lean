module
public import Smgmt.Lemmas.List
public import Smgmt.Lemmas.Option
public import Smgmt.Lemmas.Sublist
public import Smgmt.Lemmas.Prod
public import Smgmt.Lemmas.Nat
/-!
# The standard `@[smt]` lemma library

Importing this module tags the standard lemmas for `List` (also sublists and permutations), `Option`, `Prod` and `^` with `@[smt]`.
Use `attribute [-smt] foo` to remove one locally.
-/
