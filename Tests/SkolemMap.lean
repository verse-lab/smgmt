import Smgmt
/-! cvc5's quantifier skolems (`@quantifiers_skolemize`) and the instances of quantifiers nested
in our formulas, mapped back to Lean (`Smgmt/Reconstruct.lean`: `skolemTerm`,
`nestedInstanceLemmas`, `subformulaSkolemLemmas`). Before, instances that mention a skolem were
dropped, and those of nested quantifiers were not attributed to any fact: such answers could only
be replayed after splitting the goal or normalising the hypotheses in Lean (Veil's
ReliableBroadcast `node_recv2_*`: 800–1150 dropped instances per goal without the splits).

Here the whole goal is the only attempt (`smt.wholeFallback false`) and the replay has no
E-matching (`smt.ematchFallback false`): the instances and the skolems' witnesses must refute
the problem by themselves. -/

-- (the instance route: `smt.reconstruction "auto"` would replay cvc5's proof certificate)
set_option smt.reconstruction "instances"

set_option smt.wholeFallback false
set_option smt.ematchFallback false

-- an `∃` under a `∀` in a hypothesis: a skolem of each instance, `ε y, P a y`
example (α : Type) [Nonempty α] (P : α → α → Prop) (Q : α → Prop) (a : α)
    (h : ∀ x, ∃ y, P x y) (h2 : ∀ x y, P x y → Q x) : Q a := by
  smt

-- the same without the mapping: the instance `P a sk → Q a` is dropped
set_option smt.mapSkolems false in
example (α : Type) [Nonempty α] (P : α → α → Prop) (Q : α → Prop) (a : α)
    (h : ∀ x, ∃ y, P x y) (h2 : ∀ x y, P x y → Q x) : Q a := by
  fail_if_success smt
  exact (h2 a _ (h a).choose_spec)

-- a closed `∃` in a disjunction of a hypothesis (not destructured by the preprocessing): cvc5
-- miniscopes `∀ x, P x → r` into `(¬∃ x, P x) ∨ r` and reports no instance; E-matching
-- instantiates it at the witness of `∃ x, P x` (`subformulaSkolemLemmas`)
set_option smt.ematchFallback true in
example (α : Type) [Nonempty α] (P : α → Prop) (c r : Prop)
    (h : (∃ x, P x) ∨ c) (hc : ¬c) (h2 : ∀ x, P x → r) : r := by
  smt

-- `¬∀` in the goal, below a propositional `if` (a skolem of the negated goal), and the instance
-- of a nested `∀` of the goal at it
example (α : Type) [Nonempty α] (P Q : α → Prop) (c : Prop) [Decidable c]
    (h : ∀ x, P x → Q x) (_hc : c) : if c then ((∀ x, P x) → ∀ x, Q x) else True := by
  smt

-- nested skolems: the witness of `z` depends on that of `y`
example (α : Type) [Nonempty α] (P Q : α → α → Prop) (R : Prop) (a : α)
    (h : ∀ x, ∃ y, P x y) (h' : ∀ x y, P x y → ∃ z, Q y z) (h3 : ∀ y z, Q y z → R) : R := by
  smt

-- a block of skolems of the negated goal, some of whose variables cvc5 renames
-- (`BOUND_VARIABLE_k`, prenexing `∀ v, (∃ q, …) → ∀ N V, …`), and a skolem of an instance of a
-- hypothesis at them (Veil's ReliableBroadcast `node_recv2_echo_delivered_quorum`, minimised)
example (node value nodeset : Type) [Nonempty node] [Nonempty value] [Nonempty nodeset]
    (self : node) (sm : nodeset → Prop) (mem : node → nodeset → Bool)
    (vf : node → value → node → Bool) (del : node → value → Bool) (byz : node → Bool)
    (c : Prop) [Decidable c] (_hc : c)
    (H : ∀ N V, ¬byz N = true → del N V = true → ∃ q, sm q ∧ ∀ s, mem s q = true → vf N V s = true) :
    if c then (∀ v, (∃ q, sm q ∧ ∀ s, mem s q = true → vf self v s = true) → ∀ N V,
      ¬byz N = true → (¬(self = N ∧ v = V) → del N V = true) →
        ∃ q, sm q ∧ ∀ s, mem s q = true → vf N V s = true)
    else True := by
  smt

-- a quantifier that the solver's rewriting removes instead of skolemising it: `∀ v, A v → G`
-- is `(¬∃ v, A v) ∨ G`, and `∃ v, A v` is the condition; the replay needs the witness of `v`
-- anyway (`subformulaSkolemLemmas`)
open Classical in
example (α β : Type) [Nonempty α] [Nonempty β] (A : α → Prop) (P : β → Prop)
    (h : ∀ n, P n) :
    if (∃ v, A v) then (∀ v, A v → ∀ n, P n) else True := by
  smt
