import Smgmt
/-! Minimal repros of the 21 reconstruction failures of ours on veil-mini (Veil's cvc5 options:
`--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none`).
Run from the project root: `lake env lean bench/veil/repros/recon_classes.lean`.
All are proved now; (a) and (b) fail with `set_option smt.normalize false`, (c) failed before
the `grind +splitImp` reconstruction stage was added. The full VCs: bench/veil/mkrepro.py on the goals dumped by a veil-mini run.

(a) 1 VC (FloodSet nodeDecide_crash_round_gap): cvc5 reports *no* instantiations at all; the
    refutation goes through a nested `∃ r` of the invariant and the `∀ n` of the negated goal,
    skolemised internally.
(b) 17 VCs (all 12 SCP, 5 FloodSet): the invariant is a conjunction of quantified clauses
    with `∃` under `∀` / in premises; cvc5 reports instances of the *nested* quantifiers (no
    `:qid`, so unmappable) and instances containing `@quantifiers_skolemize_*` /
    `@ground_term_*` (dropped). Nothing usable is replayed for the core facts.
(c) 3 VCs (Ring): the instances map back, but `grind` cannot close the ground problem: it does
    not case-split on `p → q` with non-arithmetic `p` (`¬N = n → ¬N = next → btw n next N`).
(d) timeouts: none. -/

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"

-- (a)
example (node : Type) [Nonempty node] (crashed : node → Bool) (round : node → Nat) (k c : Nat)
    (hinv : c < k → ∃ r, r < k ∧ ∀ n, crashed n = true → round n ≠ r) (hc : c < k) :
    ∃ r, r < k ∧ ∀ n, ¬(crashed n = true ∧ round n = r) := by
  smt

-- (b) SCP change_ballot_inv_2, reduced
example (node nset : Type) [Nonempty nset] (quorum : nset → Prop) (member : node → nset → Prop)
    (good : node → Prop) (conf acc : node → Bool) (w : node)
    (hinv : (∀ a b, good a → good b → conf a = conf b) ∧
      ((∃ n, good n ∧ conf n = true) → ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true))
    (h : good w ∧ conf w = true) :
    ∃ q, quorum q ∧ ∀ n, member n q → good n → acc n = true := by
  smt

-- (c) Ring send_no_bypass, reduced
example (node : Type) (n nx S D N : node) (pending : node → node → Bool)
    (le : node → node → Prop) (btw : node → node → node → Prop)
    (refl : ∀ x, le x x) (asym : ∀ w x y, btw w x y → ¬btw w y x)
    (hnx : ∀ z, z ≠ n → z ≠ nx → btw n nx z)
    (hinv : ∀ s d m, pending s d = true ∧ btw s m d → le m s)
    (hpre : (¬(n = S ∧ nx = D) → pending S D = true) ∧ btw S N D) : le N S := by
  smt
