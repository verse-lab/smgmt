import Smgmt
import Std.Data.HashMap
/-! The extension API (README, "Extending"), and teaching `smt` about things outside its theory:
everything here is declared in this file (no compiled module needed). -/
namespace SmgmtTests.Ext
open Lean Smgmt

/-! ## Level 1: facts -/

inductive Light where
  | red | yellow | green

def Light.next : Light → Light
  | red => green
  | green => yellow
  | yellow => red

/-- Exhaustiveness. A fact about the constructors of a type is relevant whenever the type occurs
(no shared function symbol with the goal is needed). -/
theorem Light.cases (l : Light) : l = .red ∨ l = .yellow ∨ l = .green := by cases l <;> simp

attribute [local smt] Light.next Light.cases

example (l : Light) : l.next.next.next = l := by smt

/-- `@[smt always]`: exempt from the relevance filter. -/
def secret : Int := 42
theorem secret_pos : 0 < secret := by decide
attribute [local smt always] secret_pos

example (x : Int) (h : x = secret) : 0 < x := by smt

/-! ## Level 2: declarative interpretations -/

/-- `@[smt_inline]`: translated as its right-hand side (a native `ite`), replayed by rewriting. -/
def iabs (x : Int) : Int := if x < 0 then -x else x
theorem iabs_def (x : Int) : iabs x = if x < 0 then -x else x := rfl
attribute [local smt_inline] iabs_def

example (x y : Int) : iabs (x + y) ≤ iabs x + iabs y := by smt
example (x : Int) : iabs (iabs x) = iabs x := by smt

/-- A definition itself can be inlined (its unfolding equation). -/
@[smt_inline] def imax (a b : Int) : Int := if a ≤ b then b else a

example (a b : Int) : a ≤ imax a b ∧ b ≤ imax a b := by smt

/-- A memory as an SMT array: a theory with a replay tactic (extensionality). -/
def Mem := Int → Int
def Mem.rd (m : Mem) (a : Int) : Int := m a
def Mem.wr (m : Mem) (a v : Int) : Mem := fun j => if j = a then v else m j
theorem Mem.rd_wr (m : Mem) (a v b : Int) : (m.wr a v).rd b = if b = a then v else m.rd b := rfl
theorem Mem.ext (m m' : Mem) (h : ∀ j, m.rd j = m'.rd j) : m = m' := funext h

smt_theory memArrays
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  replay Mem.rd_wr
  replay_tactic (apply Mem.ext; intro j)

example (m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x := by smt
-- array extensionality: a theory step of the solver, replayed by the theory's tactic
example (m : Mem) (a v w : Int) : (m.wr a v).wr a w = m.wr a w := by smt
-- regression: an argument of another sort than the parameter's (`fun x => x : Int → Int`, a
-- function sort, for `m : Mem`, an SMT array) is not the template's (it gave `select` on a
-- non-array, a solver error), the application is uninterpreted
example (a : Int) (h : Mem.rd (fun x => x) a = 1) : Mem.rd (fun x => x) a > 0 := by smt
example (m m' : Mem) (h : m = Mem.wr (fun x => x) 0 3) (h' : m' = Mem.wr (fun x => x) 0 3) :
    m = m' := by smt
-- under-application: `Mem.rd m` as a function value (a lifted lambda whose β-axiom has the
-- template's `select`)
example (m : Mem) (F : (Int → Int) → Int) (h : F (Mem.rd m) = 3) : F (Mem.rd m) > 2 := by smt
example (m : Mem) (h : ∀ j, m.rd j = 0) : List.map (Mem.rd m) [1, 2] = [0, 0] := by smt

/-- regression: an `smt_op` template that does not fit the application is not used, the
application is uninterpreted. `"select"` on a function with three value parameters gave
`(select m 1 2)`, and on one whose application is a function (`Mem3.rd m 1 : Int → Int`,
over-applied as `Mem3.rd m 1 2`) gave `(select m 1)` under the applicator of `Int → Int`: both
solver errors ("SELECT … has 3 children", "argument type is not the type of the function's
argument type"). -/
def Mem2 := Int → Int
def Mem2.rd (m : Mem2) (a b : Int) : Int := m (a + b)
attribute [smt_sort "(Array Int Int)"] Mem2
attribute [smt_op "select"] Mem2.rd

example (m : Mem2) (h : Mem2.rd m 1 2 = 5) : Mem2.rd m 1 2 > 0 := by smt
example (m m' : Mem2) (h : m = m') : Mem2.rd m 1 2 = Mem2.rd m' 1 2 := by smt
-- a `def` of `Mem2` has its sort; `Mem2.rd m'` (`m' : Mem2'`) is the symbol of `Mem2.rd m` (the
-- key lambda had the argument's type `Mem2'`: two symbols, a model that is not a counterexample)
def Mem2' := Mem2
example (m : Mem2) (m' : Mem2') (h : m = m') : Mem2.rd m 1 2 = Mem2.rd m' 1 2 := by smt

abbrev IntFn := Int → Int
def Mem3 := Int → Int
def Mem3.rd (m : Mem3) (a : Int) : IntFn := fun b => m (a + b)
attribute [smt_sort "(Array Int Int)"] Mem3
attribute [smt_op "select"] Mem3.rd

example (m : Mem3) (h : Mem3.rd m 1 2 = 5) : Mem3.rd m 1 2 > 0 := by smt
example (m : Mem3) (F : IntFn → Prop) (h : F (Mem3.rd m 1)) : F (Mem3.rd m 1) := by smt

-- the same with a `def` (not `abbrev`) of the function type: it is a function sort too
-- (it failed with "applied term does not have a function sort")
def IntFnD := Int → Int
def Mem4 := Int → Int
def Mem4.rd (m : Mem4) (a : Int) : IntFnD := fun b => m (a + b)
attribute [smt_sort "(Array Int Int)"] Mem4
attribute [smt_op "select"] Mem4.rd

example (m : Mem4) (h : Mem4.rd m 1 2 = 5) : Mem4.rd m 1 2 > 0 := by smt
example (m : Mem4) (F : IntFnD → Prop) (h : F (Mem4.rd m 1)) : F (Mem4.rd m 1) := by smt
example (m : Mem4) (f : IntFnD) (h : Mem4.rd m 1 = f) (h2 : f 2 = 5) : Mem4.rd m 1 2 = 5 := by smt
-- unprovable: a clean answer (the solver's model, checked in Lean), not a solver error
/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  m := fun x => 0
the solver assumed
  m.rd 1 2 = 5
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs (whitespace := lax) in
example (m : Mem3) (h : Mem3.rd m 1 2 = 5) : Mem3.rd m 1 2 > 7 := by smt

/-- Sets as predicates, mapped to cvc5's set theory by attributes (`$0`: the element sort,
`$sort`: the sort of the term). -/
def MSet (α : Type) := α → Prop
def MSet.mem {α} (x : α) (s : MSet α) : Prop := s x
def MSet.ins {α} (x : α) (s : MSet α) : MSet α := fun y => y = x ∨ s y
def MSet.empty {α} : MSet α := fun _ => False
theorem MSet.mem_ins {α} (x y : α) (s : MSet α) : mem x (ins y s) ↔ x = y ∨ mem x s := Iff.rfl
theorem MSet.mem_empty {α} (x : α) : mem x (empty : MSet α) ↔ False := Iff.rfl

attribute [smt_sort "(Set $0)"] MSet
attribute [smt_op "set.member"] MSet.mem
attribute [smt_op "set.insert"] MSet.ins
attribute [smt_op "(as set.empty $sort)"] MSet.empty
attribute [smt_replay] MSet.mem_ins MSet.mem_empty

example (s : MSet Int) (a b : Int) : MSet.mem a (MSet.ins b (MSet.ins a s)) := by smt
example (a : Int) : ¬ MSet.mem a (MSet.empty : MSet Int) := by smt
-- only the sort `(Set Int)`, no set operation: the logic must still include sets
example (s t u : MSet Int) (h : s = t) (k : t = u) : s = u := by smt

/-! A template is checked against the arguments of its constant: an operator has as many `$i` as
value arguments, any number (templates beyond `$15` were rejected), a sort as many as explicit
arguments; a `$i` beyond them is rejected. -/

set_option linter.unusedVariables false in
def f17 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Int) : Int := a0 + a16
attribute [smt_op "(+ $0 $16)"] f17

example (x y : Int) : f17 x 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 y = y + x := by smt

set_option linter.unusedVariables false in
def f17b (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Int) : Int := a0 + a16

/--
error: smt: invalid SMT-LIB template for `SmgmtTests.Ext.f17b`: template `(+ $0 $17)`: no argument $17 (there are 17); `$i` is the `i`-th of its explicit arguments that are neither types nor proofs, from `$0`
-/
#guard_msgs in
attribute [smt_op "(+ $0 $17)"] f17b

-- (types and proofs are not value arguments: `x` and `y` are `$0` and `$1`)
set_option linter.unusedVariables false in
def g3 (α : Type) (x : Int) (h : x = x) (y : Int) : Int := x + y

/--
error: smt: invalid SMT-LIB template for `SmgmtTests.Ext.g3`: template `(+ $0 $2)`: no argument $2 (there are 2); `$i` is the `i`-th of its explicit arguments that are neither types nor proofs, from `$0`
-/
#guard_msgs in
attribute [smt_op "(+ $0 $2)"] g3

attribute [smt_op "(+ $0 $1)"] g3

example (a b : Int) : g3 Nat a rfl b = a + b := by smt

opaque S3 (a b c : Type) : Type

/--
error: smt: invalid SMT-LIB template for `SmgmtTests.Ext.S3`: template `(Array $0 $3)`: no argument $3 (there are 3); `$i` is the `i`-th of its explicit arguments, from `$0`
-/
#guard_msgs in
attribute [smt_sort "(Array $0 $3)"] S3

/-- A theory axiom: a proved lemma, sent whenever the theory is active (here: `Mem` occurs), and
replayed like any other fact. (`smt_theory` extends an existing theory.) -/
def Mem.clear (m : Mem) (a : Int) : Mem := m.wr a 0
theorem Mem.clear_eq (m : Mem) (a : Int) : m.clear a = m.wr a 0 := rfl

smt_theory memArrays
  axiom Mem.clear_eq

example (m : Mem) (a b : Int) (h : a ≠ b) : ((m.clear a).wr b 1).rd a = 0 := by smt

/-! ## Level 3: programmatic handlers (same file) -/

/-- Pairwise distinctness, translated to SMT `distinct` by a handler for `pairDistinct` only;
the handler also adds a proved fact (`addFact`), which the replay instantiates like a hypothesis. -/
def pairDistinct (a b c : Int) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
theorem pairDistinct_iff (a b c : Int) : pairDistinct a b c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := Iff.rfl
attribute [smt_replay] pairDistinct_iff

@[smt_handler pairDistinct] def pairDistinctHandler : SmtHandler := fun ctx e => do
  let #[a, b, c] := e.getAppArgs | return none
  return some (.list [.atom "distinct", ← ctx.trans a, ← ctx.trans b, ← ctx.trans c])

example (x y z : Int) (h : pairDistinct x y z) (h1 : x = 1) : z ≠ 1 := by smt

def dbl (x : Int) : Int := 2 * x
theorem dbl_eq (x : Int) : dbl x = x + x := by simp [dbl]; omega

/-- A handler that keeps `dbl` uninterpreted (`none`: the default translation) but adds its
defining equation, a proved quantified fact. -/
@[smt_handler dbl] def dblHandler : SmtHandler := fun _ _ => do
  addFact (mkConst ``dbl_eq)
  return none

example (x : Int) (h : dbl x = 6) : x = 3 := by smt

/-! ## Outside the theory: what the translation now handles itself -/

-- Prop-valued instance arguments (`[EquivBEq α] [LawfulHashable α]`) are discharged by instance
-- synthesis
example (m : Std.HashMap Nat Int) (a b : Nat) (x : Int) (h : m.contains b = true) :
    (m.insert a x).contains b = true := by
  smt [Std.HashMap.contains_insert]

example (m : Std.HashMap Nat Int) (a b : Nat) (x : Int) (h : a ≠ b) : (m.insert a x)[b]? = m[b]? := by
  smt [Std.HashMap.getElem?_insert, beq_iff_eq]

-- proof arguments are erased (`a.set i v hi`, `a[j]'hj`)
example (a : Array Int) (i j : Nat) (v : Int) (hi : i < a.size) (hne : i ≠ j) :
    (a.set i v hi)[j]? = a[j]? := by
  smt [Array.getElem?_set]

example (a : Array Int) (i : Nat) (v : Int) (hi : i < a.size) (hv : 0 ≤ v)
    (hall : ∀ j (hj : j < a.size), 0 ≤ a[j]) :
    ∀ j (hj : j < a.size), 0 ≤ (a.set i v hi)[j]'(by simpa using hj) := by
  smt [Array.getElem_set, Array.size_set]

-- type indices are instantiated like types (`Fin.isLt : ∀ {n} (i : Fin n), ↑i < n`)
example (n : Nat) (i j : Fin n) (h : n ≤ 5) : i.val + j.val ≤ 8 := by smt [Fin.isLt]

-- lambdas get β-axioms (lambda lifting)
example (xs : List Int) : ∀ y ∈ xs.filter (fun x => decide (x > 0)), y > 0 := by
  smt [List.mem_filter]

example (xs : List Int) (x : Int) :
    (xs ++ [x]).foldl (fun acc y => acc + y) 0 = xs.foldl (fun acc y => acc + y) 0 + x := by
  smt [List.foldl_append, List.foldl_cons, List.foldl_nil]

-- ground arithmetic on literals is evaluated, and `c ^ n` comes with a table at literal `n`
example (x : Nat) (h : x < 16) : x <<< 2 < 64 ∧ x >>> 1 ≤ x := by
  smt [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

example (x : Nat) (h : x = 12 &&& 10) : x = 8 := by smt

-- non-linear: products of linear bounds in the replay
example (x y : Int) (hx : 0 ≤ x) (hx2 : x ≤ 10) (_hy : 0 ≤ y) (hy2 : y ≤ 10) : x * y ≤ 100 := by
  smt [Int.mul_le_mul]

-- structures with `Nat` fields (the constructor axioms are guarded by `x ≥ 0`)
structure Account where
  owner : Nat
  balance : Int

def Account.deposit (a : Account) (amt : Int) : Account := { a with balance := a.balance + amt }

example (a : Account) (y : Int) : ({ a with owner := 7 }.deposit y).owner = 7 := by
  smt [Account.deposit]

/-! ## Untranslatable user facts give a warning -/

theorem dep_fact : ∀ (n : Nat) (v : Fin (n + 1)), v.val ≤ n := fun _ v => Nat.lt_succ_iff.mp v.isLt

/--
warning: smt: the given fact SmgmtTests.Ext.dep_fact is not used: smt: cannot translate
  Fin (n + 1)
type depends on a bound variable
-/
#guard_msgs (whitespace := lax) in
example (x : Int) (h : 0 < x) : 0 ≤ x := by smt [dep_fact]

end SmgmtTests.Ext
