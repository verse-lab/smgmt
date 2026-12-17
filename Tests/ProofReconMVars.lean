import Smgmt
/-!
# Certificate replay: metavariables of the goal's context, and `arith_reduction`

Found on lean-zip (`Zip/Spec/InflateCanonical.lean`): the solver proved the goal and the
certificate's replay failed with "(kernel) declaration has metavariables '_smt_proof_5'".

* The goal's local context can have types with assigned metavariables that are not instantiated
  yet: `have h : ∀ x, f (id x) = 0` leaves `id.{?u}` with `?u := 1` in the type of `h`. The
  closed proof (`closedConst`) took the locals' types as they are in the context
  (`mkForallFVars`), so the theorem sent to the kernel had metavariables. Now the closed proof is
  instantiated, and one with unassigned metavariables fails before the kernel, with the locals
  named.
* Next to it in the trace, `arith_reduction` steps did not match `int_div_mod_red` (the lemma of
  `mod`): cvc5 gives the lemma of `div` (first conjunct `n / m = n / m`), and for a numeral
  divisor the sign guard evaluated (`n % 2 = n - 2 * (n / 2) ∧ 2 * (n / 2) ≤ n ∧ …`); the
  fallback tactics prove the numeral cases, not the `div` lemma for a variable divisor (a failed
  replay). Now there are lemmas for each form (`int_div_red`, `int_mod_red_pos`, …).
-/

set_option smt.reconstruction "proof"
set_option smt.portfolio false

-- universe level metavariables in the type of `h` (`id.{?u}`)
example (f : Nat → Nat) (hf : ∀ x, f x = 0) : f 3 = 0 := by
  have h : ∀ x : Nat, f (id x) = 0 := fun x => hf x
  clear hf
  smt

-- `div` by a variable: `b / m = b / m ∧ (m > 0 → …) ∧ (m < 0 → …)`
example (b m : Int) (hm : m > 0) (h : b / m = 0) : b < m := by smt
example (b m : Int) (hm : m > 0) (h : b % m = 0) : m * (b / m) = b := by smt

-- numeral divisors (now by the lemmas; before, by the rule's own tactic, `omega`)
example (b : Int) (h : b % 2 = 0) : 2 * (b / 2) = b := by smt
example (b : Nat) (h : b % 2 = 0) : 2 * (b / 2) = b := by smt
example (b : Int) (h : b % (-3) = 0) : (-3) * (b / (-3)) = b := by smt
