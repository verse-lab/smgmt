import Smgmt
/-!
# Toy examples for the `smt` tactic

The comment after each example says which reconstruction stage closes it (checked with
`set_option trace.smgmt true`):
* `ground` — `grind (ematch := 0) only` over the replayed solver instances;
* `grind only` — needs `grind`'s own E-matching on local hypotheses;
* `core lemmas` — `grind only [core lemmas]` (no usable instances, e.g. with z3).
-/

namespace SmgmtTests

/-! ## Linear arithmetic -/

-- ground, 0 instances
example (a b : Int) (h : a < b) : a + 1 ≤ b := by smt

-- Nat with truncated subtraction; ground
example (a b : Nat) (h : a ≤ b) : a - b = 0 := by smt

example (a b : Nat) (h : a + b = 10) (h2 : a - b = 4) : a = 7 := by smt

-- hypotheses chaining; ground
example (a b c d : Int) (h1 : a < b) (h2 : b ≤ c) (h3 : c < d) : a + 2 ≤ d := by smt

example (a : Int) (h : 2 * a = 7) : False := by smt

/-! ## Uninterpreted functions -/

-- ground (congruence)
example (f : Int → Int) (a b : Int) (h : a = b) : f a = f b := by smt

example (f : Int → Int) (a b : Int) (h : f a ≠ f b) : a ≠ b := by smt

-- quantified local hypothesis: 2 instances (x := 3, x := 4); ground
example (f : Int → Int) (h : ∀ x, f x > 0) : f 3 + f 4 > 0 := by smt

-- 3 instances, with a premise; ground
example (g : Int → Int) (h : ∀ x y, x ≤ y → g x ≤ g y) (a b : Int) (hab : a ≤ b) :
    g a ≤ g (b + 1) := by smt

-- Nat-valued function, instances at Nat literals; ground
example (f : Nat → Nat) (h : ∀ n, f n ≥ n + 1) : f 5 + f 0 ≥ 7 := by smt

-- existential hypothesis (destructured) and existential goal (negated into a ∀-hypothesis
-- whose instance is the witness); ground
example (f : Int → Int) (h : ∃ x, f x = 0) (h2 : ∀ x, f x ≠ 0 ∨ x > 5) :
    ∃ y, y > 5 ∧ f y = 0 := by smt

example : ∃ x : Int, x > 3 ∧ x < 5 := by smt

-- user-given term fact; ground
example (f : Int → Int) (h : ∀ x, f x = x + 1) : f (f 0) = 2 := by smt [h 0]

/-! ## Lists as an abstract sort, lemmas given explicitly -/

-- `List.length_append` monomorphised at `Int`; 1 instance; ground
example (xs ys : List Int) : (xs ++ ys).length = xs.length + ys.length := by
  smt [List.length_append]

-- the lemma is needed twice: 2 instances; ground
example (xs ys zs : List Int) :
    ((xs ++ ys) ++ zs).length = xs.length + (ys.length + zs.length) := by
  smt [List.length_append]

-- 2 instances (one per lemma); ground
example (xs ys : List Int) : (xs ++ ys).reverse.length = ys.length + xs.length := by
  smt [List.length_append, List.length_reverse]

-- `Nat` length cast to `Int`; ground
example (xs ys : List Int) : ((xs ++ ys).length : Int) = xs.length + ys.length := by
  smt [List.length_append]

-- 1 instance of an `↔` lemma; ground
example (x : Int) (xs ys : List Int) (h : x ∈ xs) : x ∈ xs ++ ys := by
  smt [List.mem_append]

-- lemma with a premise
example (xs : List Int) (h : xs ≠ []) : xs.length > 0 := by smt [List.length_pos_iff]

-- universe-polymorphic element type
universe u in
example (α : Type u) (xs ys : List α) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by
  smt [List.length_append]

example (xs : List Int) : xs.reverse.reverse = xs := by smt [List.reverse_reverse]

/-! ## Definitions, through their equation lemmas -/

def mySum : List Int → Int
  | [] => 0
  | x :: xs => x + mySum xs

-- 2 instances of `mySum.eq_2` + the ground `mySum.eq_1`; ground
example (a b : Int) : mySum [a, b] = a + b := by smt [mySum]

example (a b c : Int) : mySum [a, b, c] = mySum [c, b, a] := by smt [mySum]

def double (x : Int) := 2 * x

-- 2 instances; ground
example (a : Int) : double (double a) = 4 * a := by smt [double]

/-! ## `@[smt]` lemmas are used by default (after the relevance filter) -/

def myLen (xs : List Int) : Nat := xs.length

@[smt] theorem myLen_eq (xs : List Int) : myLen xs = xs.length := rfl

-- 2 instances of `myLen_eq`; ground
example (xs ys : List Int) : myLen (xs ++ ys) = myLen xs + ys.length := by
  smt [List.length_append]

/-! ## `smt only` -/

example (a b c : Int) (h1 : a < b) (h2 : b < c) : a + 2 ≤ c := by smt only []

example (xs ys : List Int) : (xs ++ ys).length = xs.length + ys.length := by
  smt only [List.length_append]

/-! ## z3 (no instantiation dump: falls back to `grind only [core lemmas]`) -/

set_option smt.solver "z3" in
example (xs ys : List Int) : (xs ++ ys).length = xs.length + ys.length := by
  smt [List.length_append]

-- grind only (E-matching on the local hypothesis)
set_option smt.solver "z3" in
example (f : Int → Int) (h : ∀ x, f x > 0) : f 3 + f 4 > 0 := by smt

/-! ## Failures -/

/-- error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed) -/
#guard_msgs in
example (a b : Int) : a < b := by smt

-- without the lemma the goal does not follow
example (xs ys : List Int) : (xs ++ ys).length = xs.length + ys.length := by
  fail_if_success smt only []
  smt [List.length_append]

/-! ## Trust mode (debugging only): no reconstruction, the goal is closed by an axiom, with a
warning on every use -/

/--
warning: smt.trust: the goal was closed by the axiom `Smgmt.smtTrusted`, WITHOUT a proof checked by the Lean kernel. Trust mode is for debugging only: with it, it is easy to prove `False` (a solver bug, a translation bug, or an encoding that differs from Lean's semantics is enough). Remove `set_option smt.trust true` to get a real proof.
-/
#guard_msgs in
set_option smt.trust true in
theorem trustDemo (xs ys : List Int) (_h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by
  smt [List.length_append]

/-- info: 'SmgmtTests.trustDemo' depends on axioms: [Smgmt.smtTrusted] -/
#guard_msgs in
#print axioms trustDemo

end SmgmtTests

/-! Default lemma library (no hints), and `min`/`max`, which the translator interprets natively
and reconstruction unfolds before `grind`. -/
example (xs : List Nat) (n : Nat) : (xs.take n).length ≤ n := by smt
example (a b : Int) (h : a ≤ b) : max a b = b := by smt
example (x : Int) (xs ys : List Int) (h : x ∈ xs) : x ∈ (ys ++ xs).reverse := by smt
example (o : Option Int) (h : o = some 3) : o.getD 0 = 3 := by smt

/-! The default library beyond the basics (core's `@[grind]` set: count, erase, insert, sublists,
permutations, `getElem?`, `Option`). -/
example (p : Int → Bool) (l : List Int) : l.reverse.countP p = l.countP p := by smt
example {α : Type} [BEq α] [LawfulBEq α] (a : α) (l : List α) (h : a ∈ l) :
    (l.erase a).length = l.length - 1 := by smt
example {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) (a : α) (l : List α) :
    (l.insert a).all f = (f a && l.all f) := by smt
example {α : Type} (l₁ l₂ l₃ : List α) : l₂ ⊆ l₁ ++ l₂ ++ l₃ := by smt
example {α : Type} (l : List α) (a : α) (h : a ∈ l.getLast?) : a ∈ l := by smt
-- `∃ h : i < l.length, …` is a conjunction for the solver
example {α : Type} (l : List α) (i : Nat) (a : α) :
    some a = l[i]? ↔ ∃ h : i < l.length, l[i] = a := by smt
-- `perm_of_count_countDiff` (`[Nonempty α]` from the local `x : α`)
example {α : Type} [BEq α] [LawfulBEq α] (x y : α) (l : List α) :
    ((l.insert y).insert x).Perm ((l.insert x).insert y) := by smt
example {α : Type} (o : Option α) : o.toList.length = 1 ↔ o.isSome := by smt
example {α : Type} (p q : α → Bool) (a : α) :
    (Option.guard p a).or (Option.guard q a) = Option.guard (fun x => p x || q x) a := by smt

/-! Sharing `Nonempty` with the problem does not make a lemma relevant (`inhabitationClasses`):
Veil's VCs have hypotheses `Nonempty node` and no lists, and `perm_of_count_countDiff`'s
`[Nonempty α]` (then, in round 2, the list lemmas its constants trigger) gave them ~30 list facts
at every sort, on which cvc5 timed out (`Ivy_PaxosFirstOrder` `decide_coherence`). No default
lemma is selected for this Veil-shaped problem. -/
open Lean Meta Smgmt in
#eval show MetaM Unit from do
  withLocalDeclD `node (mkSort 1) fun node => do
  withLocalDecl `dec .instImplicit (mkApp (mkConst ``DecidableEq [1]) node) fun _ => do
  withLocalDeclD `inst (mkApp (mkConst ``Nonempty [1]) node) fun inst => do
  withLocalDeclD `f (← mkArrow node (mkConst ``Bool)) fun f => do
  withLocalDeclD `n node fun n => do
    let goal ← mkEq (mkApp f n) (mkConst ``Bool.true)
    let base : Array Fact := #[
      { proof := inst, type := ← inferType inst, origin := .fvar inst.fvarId!, forced := true },
      { proof := default, type := goal, origin := .term goal }]
    let mut cands : Array Name := #[]
    for c in (← getSmtLemmas).toList do cands := cands ++ (← try factsOfConst c catch _ => pure #[])
    let guarded ← (← getSmtGuarded).toList.foldlM (init := ({} : NameSet)) fun acc c => do
      return (← try factsOfConst c catch _ => pure #[]).foldl (·.insert ·) (acc.insert c)
    for strict in [true, false] do
      let ls ← selectLemmas cands base (rounds := 2) (strict := strict) (guarded := guarded)
      unless ls.isEmpty do
        throwError "selected {ls.map (·.origin)}"

/-! The first, cheap attempt keeps only lemmas whose left-hand side symbols occur in the goal and
does one round of monomorphisation; here `tfoo_spec` is only found by the full second attempt. -/
section Phases
def tfoo (x : Int) : Int := x
def tbar (x : Int) : Int := x + 1
theorem tfoo_spec (x : Int) : tfoo x = x := rfl
theorem tbar_spec (x : Int) : tbar x = tfoo x + 1 := rfl
attribute [local smt] tfoo_spec tbar_spec
example : tbar 2 = 3 := by smt
set_option smt.fastTimeout 0 in
example : tbar 2 = 3 := by smt
-- round 2 of monomorphisation: `List (Int × Int)` only arises from the instance of `length_zip`
example (xs ys : List Int) (h : xs.length = ys.length) : (xs.zip ys).length = ys.length := by smt
end Phases

/-! ## The keyword `smgmt`: the same tactic (with `import Smgmt.Core`, the only keyword) -/

namespace SmgmtTests

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt

example (f : Int → Int) (h : ∀ x, f x > x) : f 3 > 3 := by smgmt only [h]

example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smgmt [List.length_append]

end SmgmtTests
