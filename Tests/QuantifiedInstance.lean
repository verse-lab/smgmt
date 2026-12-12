import Smgmt
/-! Facts whose needed instance has quantifiers inside (distributed-protocol VCs: a
Paxos-style consistency invariant, a timestamp invariant over a maximum). The solver
proves these at once from a core of a few facts, and the goal follows from a fact by `exact h …`,
but the instance it needs has an `∃`/`∀` inside: cvc5 prenexes the nested quantifiers (an `∃` in
a premise becomes a quantified variable `BOUND_VARIABLE_n` that maps back to none of our
binders) and introduces skolem constants for the ground instances of a `∀` in a premise
(`@quantifiers_skolemize`), neither of which can be replayed. Normalisation (`Smgmt/Normalize.lean`)
makes both explicit in Lean, but it could not rewrite a `∀` in a premise,
`(∀ a, P a) → C` ↦ `∃ a, P a → C` (`forall_imp_iff_exists_imp`, `[Nonempty α]`), when the type
is nonempty only because of a local of that type (Veil's `acceptor_inhabited : acceptor`):
`simp` synthesises the instance argument, and instance synthesis does not look at locals of
type `α`. Normalisation now adds `Nonempty α` as a local instance for such types. -/

-- an inner `∀` in a premise: the goal is `h V1 ⟨b, hb, Q, hall⟩`
example (acceptor value quorum : Type) (p : value → Prop)
    (member : acceptor → quorum → Bool) (msg2b : acceptor → Int → value → Bool)
    (_a0 : acceptor)
    (h : ∀ V1 : value,
      (∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) →
      p V1) :
    ∀ V1 : value,
      (∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) →
      p V1 := by
  smt

-- a Paxos-style consistency invariant: a conjunction of existentials with a universal inside, in a premise
example (acceptor value quorum : Type)
    (member : acceptor → quorum → Bool) (msg2b : acceptor → Int → value → Bool)
    (h : ∀ V1 V2 : value,
      ((∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) ∧
        ∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V2 = true) →
      V1 = V2)
    (_acceptor_inhabited : acceptor) :
    ∀ V1 V2 : value,
      ((∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V1 = true) ∧
        ∃ b ≥ (0 : Int), ∃ Q : quorum, ∀ a : acceptor, member a Q = true → msg2b a b V2 = true) →
      V1 = V2 := by
  smt

-- a timestamp invariant: inner `∃`/`∀` in the conclusion of the fact and in the goal (`N` is
-- the maximum of a set, or the set is empty and `N` the default); the instance is the goal
example (T1 T2 T3 : Type) (sent : T3 → T2 → Int → Bool)
    (active : T1 → T2 → Bool) (rel : T1 → T2 → T3 → Int → Bool)
    (dflt : Int)
    (h : ∀ (P : T3) (T : T2) (N : Int) (C : T1), sent P T N = true →
      active C T = true →
      ((∃ p, rel C T p N = true) ∧ ∀ x : Int, (∃ p, rel C T p x = true) → x ≤ N) ∨
        ((¬∃ x : Int, (∃ p, rel C T p x = true) ∧ ∀ y : Int, (∃ p, rel C T p y = true) → y ≤ x) ∧
          N = dflt))
    (P : T3) (T : T2) (N : Int) (C : T1)
    (h1 : sent P T N = true) (h2 : active C T = true) :
    ((∃ p, rel C T p N = true) ∧ ∀ x : Int, (∃ p, rel C T p x = true) → x ≤ N) ∨
      ((¬∃ x : Int, (∃ p, rel C T p x = true) ∧ ∀ y : Int, (∃ p, rel C T p y = true) → y ≤ x) ∧
        N = dflt) := by
  smt

/-! The replayed instance itself has quantified subformulas, and the refutation needs only the
propositional structure over them (the solver's SAT layer treats them as atoms): `grind`'s ground
stage did not see that (it normalises the negated goal's copy and the hypothesis's copy of a
subformula differently), the E-matching stage ran out of time on the protocol VCs, and the
normalised attempt then got no time. The replay stage `smgmt_abstract_quantifiers; grind
(ematch := 0) only` (`Smgmt/Atoms.lean`) abstracts them to propositional variables. -/

-- the timestamp shape, replayed on the original problem (normalisation off)
set_option smt.normalize false in
example (T1 T2 T3 : Type) (sent : T3 → T2 → Int → Bool)
    (active : T1 → T2 → Bool) (rel : T1 → T2 → T3 → Int → Bool)
    (dflt : Int)
    (h : ∀ (P : T3) (T : T2) (N : Int) (C : T1), sent P T N = true →
      active C T = true →
      ((∃ p, rel C T p N = true) ∧ ∀ x : Int, (∃ p, rel C T p x = true) → x ≤ N) ∨
        ((¬∃ x : Int, (∃ p, rel C T p x = true) ∧ ∀ y : Int, (∃ p, rel C T p y = true) → y ≤ x) ∧
          N = dflt))
    (P : T3) (T : T2) (N : Int) (C : T1)
    (h1 : sent P T N = true) (h2 : active C T = true) :
    ((∃ p, rel C T p N = true) ∧ ∀ x : Int, (∃ p, rel C T p x = true) → x ≤ N) ∨
      ((¬∃ x : Int, (∃ p, rel C T p x = true) ∧ ∀ y : Int, (∃ p, rel C T p y = true) → y ≤ x) ∧
        N = dflt) := by
  smt

/-! The goal is an instance `h S` of a fact `h : ∀ S, ∃ m, …` (a
distributed-protocol VC). The replay has the instance `∃ m, ∀ t, …` and the negated goal
as `∀ m, ¬ ∀ t, …`, two different atoms for `smgmt_abstract_quantifiers` ("no quantified
subformula": both at the top), and the solver's instance of the negated goal at its own skolem
for `m` is dropped. The abstraction now turns a hypothesis `∀ x, ¬ Q x` into `¬ ∃ x, Q x`
(`not_exists`), so the two meet as one atom, as on the SMT side (`abstractSmtQuants`). Before:
"the solver proved the goal …, but reconstruction failed" (with normalisation off; with it, the
E-matching stage, which ran out of time in the VC). -/
set_option smt.normalize false in
example (T3 T2 : Type) (act : T3 → T2 → Bool) (ts : T3 → T2 → Int)
    (h : ∀ S, ∃ m : Int, ∀ t, act S t = true → ts S t ≤ m) (S : T3) :
    ∃ m : Int, ∀ t, act S t = true → ts S t ≤ m := by
  smt
