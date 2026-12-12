module
public import Smgmt.Attr

@[expose] public section
/-!
# `@[smt]` lemmas for `Nat` / `Int` beyond the native fragment

`+ - * / %`, comparisons, `min`/`max`, `Int.toNat`, `Int.natAbs`, casts, `Bool` connectives,
`decide` and `==` on `Nat`/`Int`/`Bool` are interpreted natively by the translator, so no lemmas
are needed (or wanted) for them.  `^` is *not* native: it is an uninterpreted function, and the
facts below are what the solver knows about it.  (`Nat.pow_succ` is deliberately absent: the
`m + 1` pattern cannot be a trigger, and triggering on `n ^ m` loops.)
-/

attribute [smt] Nat.pow_zero Int.pow_zero Nat.two_pow_pos Nat.pow_pos Nat.lt_two_pow_self
  Nat.pow_le_pow_right

/-! `∣` with a numeral divisor is native (`(= (mod b k) 0)`); with any other divisor it is an
uninterpreted predicate, characterised by these lemmas (they hold for every divisor, `0` too). -/
attribute [smt] Int.dvd_iff_emod_eq_zero Nat.dvd_iff_mod_eq_zero
