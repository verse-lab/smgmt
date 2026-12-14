import Smgmt
/-! Proof route: symbols with proof arguments (`xs[i]'h`, `List.getLast l h`, `Subtype.mk n h`).
The translation erases the proof argument; the reading of such an application, when no proof is
at hand (under a binder: `∀ l i, i < l.length → … l[i] …`), is `if h : P then f … h else d`
(`Proof.symPhiBody`). The default `d` needed an instance `Nonempty α`: for an arbitrary `α` the
reading failed ("no proof of x1.toNat < x0.length for GetElem.getElem, and no element of α",
grind's tests `append_issue`, `canon_bug`, `list`, `list3`, `list_erase`, `subtype_forall_defeq`
in xeval). Now any element in the goal's context will do (`elementOf`): a local of the type, or a
closed term of the goal of that type (the goal's own `l.getLast h`, `⟨n, hn⟩`). -/
set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconProofArgs

-- `xs[i]'h`, `α` without an instance; elements `a`, `b` in the context
example {α : Type} {l : List α} {a : α} {i : Nat} (h : i = l.length) (w) :
    (l ++ [a])[i]'w = a := by
  smt [List.length_cons, List.length_nil, List.length_append, List.nil_append, List.getElem_cons,
    List.eq_nil_of_length_eq_zero, List.getElem_append_right]
example {α : Type} (a b : α) (t : List α) (h : (a :: t)[0]? = some b) : (a :: t)[0] = b := by
  smt [List.getElem_cons_zero, List.getElem?_cons_zero]

-- an equation lemma whose body mentions its premise as a proof argument (`List.getElem_cons`:
-- `(w : i < (a :: l).length) → (a :: l)[i]'w = if h : i = 0 then a else l[i - 1]'…`): the bridge
-- substitutes the premise's proof (`bridgeFact`; the premise's local leaked into the proof), and
-- the `dite` whose condition occurs only in proofs is the reading's `ite` (`dite_ite_lift`)
example {α : Type} (a b : α) (l : List α) (h : l.length = 1) (h2 : l[0]'(by omega) = b) :
    (a :: l)[1]'(by simp [h]) = b := by
  smt [List.getElem_cons]

-- `∃ h : i < l.length, l[i] = a` (`List.getElem?_eq_some_iff`, a default lemma), translated as
-- `i < l.length ∧ …`: the bridge (`exists_prop_and_eq`), not the bridge tactic
example {α : Type} {l : List α} {i : Nat} {a : α} (h : some a = l[i]?) :
    ∃ h : i < l.length, l[i] = a := by
  smt

-- `List.getLast l h`: no element of `α` in the context but the goal's own `xs.getLast h`
example {α : Type} (xs : List α) (h : xs ≠ []) (p : α → Prop) (hp : ∀ x, x ∈ xs → p x) :
    p (xs.getLast h) := by
  smt [List.getLast_mem]

-- `Subtype.mk n h`: the goal's own `⟨n, hn⟩`; the bridge of `⟨n, hn⟩` (`hn : 1 ≤ n`, the
-- subtype's `0 < n`) to its reading by the congruence theorem with the proof cast (`bCongr`)
example (f : {n : Nat // 0 < n} → β) (q : β → Prop) (h : ∀ x : {n : Nat // 0 < n}, q (f x))
    (hn : 1 ≤ n) : q (f ⟨n, hn⟩) := by
  smt

end ProofReconProofArgs

/-! A `Prop`-valued symbol with a proof argument (`p i h`): the default of its reading's `dite` is
an element of `Prop`, which `elementOf` did not find (`arbitraryTerm` gives none for a sort), so
The proof-argument fix first lost grind's tests `t1_L455` and `11633_L5` in proof mode ("no element of Prop"); the
instance `Nonempty Prop` again. -/
namespace ProofReconProofArgsProp
opaque p : (i : Nat) → i ≠ 10 → Prop
example (h : ∀ i, (∀ h : i ≠ 10, p i h) ∨ (¬i > 0)) : p 5 (by decide) := by
  smt
end ProofReconProofArgsProp
