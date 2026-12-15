import Smgmt
/-!
# Counterexamples (`smt.counterexample`)

When the solver's final answer is `sat`, `smt` asks it for a model, maps the values of the goal's
variables back to Lean, and checks them with the kernel (`decide`, `smt.counterexampleTimeout`):
a *kernel-checked counterexample*, or a model that is *not a counterexample in Lean* (a
hypothesis fails at the values: the solver did not know a fact), or *not checked*, with the
reason. The solver is pinned (`smt.portfolio false`, `smt.solver`) so that the models are
deterministic.

Some of the false goals are adapted from Plausible's tests (`PlausibleTest/Tactic.lean`,
Apache-2.0, https://github.com/leanprover-community/plausible): `a = b` for `Bool`s,
`a + (b - c) = (a + b) - c` for `Nat`s, `a + 1 > a` for bitvectors, and
`xs.length = ys.length → xs = ys` for lists.
-/

set_option smt.portfolio false
-- Generous limits: an outcome here must not depend on the machine's load (a check that `grind` or
-- `smgmt` decides within the default 5 s became "not checked: time limit" in a loaded build).
-- The tests of the limits themselves set their own small values.
set_option smt.counterexampleTimeout 20000
set_option smt.counterexampleUnknownTimeout 5000

universe u v

namespace CounterexampleTests

inductive Color | red | green | blue deriving DecidableEq
inductive Shade | light | dark
def double (n : Nat) : Nat := 2 * n
opaque secret : Int → Int
opaque Unknowable : Nat → Prop
def heavy (n : Nat) : Bool :=
  (List.range 2000).all fun i => (List.range 2000).all fun j => i * j + n + 1 != 0
def light (n : Nat) : Bool := (List.range 10).all fun i => i + n != 3
structure Pt where
  x : Int
  y : Int
deriving DecidableEq
inductive Tree | leaf | node (l : Tree) (v : Int) (r : Tree) deriving DecidableEq

/-! ## Kernel-checked counterexamples -/

/--
error: smt: the goal is false: kernel-checked counterexample
  a := 3
  b := 0
-/
#guard_msgs in
example (a b : Int) (h : a > 2) : a < b := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  a := 3
  b := 0
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a b : Int) (h : a > 2) : a < b := by smt

-- `Nat` (truncated subtraction; Plausible)
/--
error: smt: the goal is false: kernel-checked counterexample
  a := 1
  b := 0
  c := 2
-/
#guard_msgs in
example (a b c : Nat) : a + (b - c) = (a + b) - c := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  n := 0
  m := 0
-/
#guard_msgs in
set_option smt.solver "z3" in
example (n m : Nat) (h : n - m = 0) : n < m := by smt

-- `Bool` (Plausible)
/--
error: smt: the goal is false: kernel-checked counterexample
  a := true
  b := false
-/
#guard_msgs in
example (a b : Bool) : a = b := by smt

-- `BitVec` (Plausible, at a fixed width)
/--
error: smt: the goal is false: kernel-checked counterexample
  a := 255
-/
#guard_msgs in
example (a : BitVec 8) : a + 1 > a := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  q := 1
  r := 2
-/
#guard_msgs in
example (q r : Rat) (h : q < r) : q * 2 < r := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  p := False
  q := False
-/
#guard_msgs in
example (p q : Prop) (hp : p → q) : q := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  x := 0
-/
#guard_msgs in
example (x : Int) : (if x > 0 then x else -x) > 0 := by smt

-- local functions: their models, as `fun`s
/--
error: smt: the goal is false: kernel-checked counterexample
  x := 2
  f := fun x y => 3
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Int) (f : Int → Int → Int) (h : f x 1 = f 1 x) : x = 1 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  c := -1
  d := 0
  f := fun x => if x = 0 then -1 else 4
-/
#guard_msgs in
example (c d : Int) (f : Int → Int) (h : f c > 3) (h2 : f d < 0) : c = d + 1 := by smt

-- an enumeration: the elements of its sort are named by the constructors
/--
error: smt: the goal is false: kernel-checked counterexample
  c := Color.blue
  d := Color.red
  n := 0
  f := fun x => 4
-/
#guard_msgs in
set_option smt.solver "z3" in
example (c d : Color) (n : Nat) (f : Nat → Int) (h : c ≠ .red) (h2 : f n > 3) : c = d := by smt

-- an abstract type `α : Type`: `Fin n` for it, with the solver's `n` elements
/--
error: smt: the goal is false: kernel-checked counterexample
  α := Fin 3
  f := fun x => if x = 0 then 1 else 2
  a := 0
  b := 1
-/
#guard_msgs in
example (α : Type) (f : α → α) (a b : α) (h : f a = b) : f b = a := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  α := Fin 2
  f := fun x => if x = 1 then 0 else 1
  a := 0
  b := 1
-/
#guard_msgs in
set_option smt.solver "z3" in
example (α : Type) [DecidableEq α] (f : α → α) (a b : α) (h : ∀ x, f (f x) = x) (h2 : f a = b) :
    a = b := by smt

-- universe-polymorphic abstract types: `ULift.{u} (Fin n)` in `Type u` (the quantifier of `h` is
-- decided over `Fin n`: `Smgmt/CexDefs.lean`), `PUnit.{u}` for one element in `Sort u`
/--
error: smt: the goal is false: kernel-checked counterexample
  α := ULift (Fin 3)
  f := fun x => if x = ULift.up 0 then ULift.up 1 else ULift.up 2
  a := ULift.up 0
  b := ULift.up 1
-/
#guard_msgs in
example (α : Type u) (f : α → α) (a b : α) (h : f a = b) : f b = a := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  α := ULift (Fin 2)
  f := fun x => if x = ULift.up 1 then ULift.up 0 else ULift.up 1
  a := ULift.up 0
  b := ULift.up 1
-/
#guard_msgs in
set_option smt.solver "z3" in
example (α : Type u) [DecidableEq α] (f : α → α) (a b : α) (h : ∀ x, f (f x) = x) (h2 : f a = b) :
    a = b := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  α := ULift (Fin 2)
  β := ULift (Fin 1)
  f := fun x => ULift.up 0
  a := ULift.up 0
  b := ULift.up 1
-/
#guard_msgs in
example (α : Type u) (β : Type v) (f : α → β) (a b : α) (h : a ≠ b) : f a ≠ f b := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  α := PUnit
  a := PUnit.unit
  b := PUnit.unit
-/
#guard_msgs in
example (α : Sort u) (a b : α) (h : a = b) : False := by smt

-- the witness of an existential hypothesis (a local of the preprocessed goal)
/--
error: smt: the goal is false: kernel-checked counterexample
  a := 2
  w✝ := 1
-/
#guard_msgs in
example (a : Int) (h : ∃ k, a = 2 * k) : a % 4 = 0 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  x := -6
-/
#guard_msgs in
example (x : Int) (h : x ≥ 0 ∨ x < -5) : x ≥ -3 := by smt

-- a split goal (`splitGoal`): the counterexample of the first goal that fails, with its
-- introduced binder `x`
/--
error: smt: the goal is false: kernel-checked counterexample
  c := true
  f := fun x => 0
  x✝ := 0
-/
#guard_msgs in
set_option smt.pipeline "split" in
example (c : Bool) (f : Int → Int) (h : f 0 ≥ 0) :
    if c = true then (∀ x, f x > x) else (∀ x, f x ≥ 0) := by smt

-- SMT-LIB datatypes (`smt.datatypes "smt"`): the model's values are constructor terms
/--
error: smt: the goal is false: kernel-checked counterexample
  p := { x := 1, y := 0 }
-/
#guard_msgs in
set_option smt.datatypes "smt" in
example (p : Pt) (h : p.x > 0) : p.y > 0 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  t := (Tree.leaf.node 0 Tree.leaf).node 2 (Tree.leaf.node 0 Tree.leaf)
-/
#guard_msgs in
set_option smt.solver "z3" in
set_option smt.datatypes "smt" in
example (t : Tree) (h : t ≠ .leaf) : t = .node .leaf 0 .leaf := by smt

-- arrays (`smt_theory` with SMT `Array`): `store` chains over constant arrays, as functions
def Mem := Int → Int
def Mem.rd (m : Mem) (a : Int) : Int := m a
def Mem.wr (m : Mem) (a v : Int) : Mem := fun j => if j = a then v else m j
smt_theory cexMem
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"

/--
error: smt: the goal is false: kernel-checked counterexample
  m := fun x => if x = 0 then 7 else 0
  a := 0
  b := 1
-/
#guard_msgs in
example (m : Mem) (a b : Int) (h : m.rd a = 7) : m.rd b = 7 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  m := fun x => if x = 3 then 4 else 7
  a := 2
  b := 3
-/
#guard_msgs in
set_option smt.solver "z3" in
example (m : Mem) (a b : Int) (h : m.rd a = 7) : m.rd b = 7 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  m := fun x => if x = -2 then 7 else if x = 0 then 8 else 0
  a := -2
  b := 0
-/
#guard_msgs in
example (m : Mem) (a b : Int) (h : m.rd a = 7) (h2 : m.rd b = 8) (h3 : a < b) :
    m.rd (a + 1) = 8 := by smt

-- a local function of a function sort (`F true` is an element of the sort of `Int → Int`): the
-- model's applicator at the element
/--
error: smt: the goal is false: kernel-checked counterexample
  F := fun x y => if x = false ∧ y = 1 then 2 else 1
-/
#guard_msgs in
set_option smt.solver "z3" in
example (F : Bool → Int → Int) (h2 : F true 0 = 1) : F false 1 = 1 := by smt

-- `Bool` and `Prop` are both the SMT sort `Bool`: a model's `Bool` parameter in a `Prop` position
-- (the body of a predicate `Q : Bool → Prop`, `fun x => x`) is `x = true`, and a `Prop`
-- parameter in a `Bool` position is `decide x` (the values did not type-check: `Q := fun x => x`)
/--
error: smt: the goal is false: kernel-checked counterexample
  Q := fun x => x = true
-/
#guard_msgs in
example (Q : Bool → Prop) : Q true → Q false := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  Q := fun x => x = true
-/
#guard_msgs in
example (Q : Bool → Prop) (h : Q true) : Q false := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  Q := fun x => x = true
  b := true
-/
#guard_msgs in
example (Q : Bool → Prop) (b : Bool) (h : Q b) : Q (!b) := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  P := fun x => decide x
-/
#guard_msgs in
example (P : Prop → Bool) (h : P True) : P False := by smt

-- (several parameters, a `Bool` one among others, in `if` bodies: these worked already)
/--
error: smt: the goal is false: kernel-checked counterexample
  Q := fun x y => x = true ∧ ¬y = true
-/
#guard_msgs in
example (Q : Bool → Bool → Prop) (h : Q true false) : Q false true := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  Q := fun x y => if x = 1 then y = true else x = 2 ∧ ¬y = true
-/
#guard_msgs in
example (Q : Int → Bool → Prop) (h : Q 1 true) (h2 : Q 2 false) : Q 3 true := by smt

-- the array values of z3's models: `(_ as-array k)`, `lambda`, `store`
/--
info: fun x => if x = 3 then 7 else 0
---
info: fun x => x + 1
---
info: fun x => if x = 3 then 7 else 0
-/
#guard_msgs in
open Lean Meta Smgmt in
#eval show MetaM Unit from do
  let parse (s : String) : MetaM SExpr := do
    let some e := (SExpr.parseAll s).toOption.bind (·[0]?) | throwError "parse"
    return e
  let body ← parse "(ite (= x!0 3) 7 0)"
  let defs : Std.HashMap String (Array String × SExpr) := ({} : Std.HashMap _ _).insert "k!0" (#["x!0"], body)
  let c : Cex.VCtx := { st := {}, defs, reps := {}, elems := {} }
  for s in ["(_ as-array k!0)", "(lambda ((y Int)) (+ y 1))",
      "(store ((as const (Array Int Int)) 0) 3 7)"] do
    match ← (Cex.toVal c {} (← parse s) (← mkArrow (mkConst ``Int) (mkConst ``Int))).run with
    | .ok e => logInfo m!"{e}"
    | .error e => throwError e

/-! ## Checked by proofs

Where `decide` does not decide the statement (a quantifier over an infinite type, an equality of
functions, an `∃` goal, whose negation is a `∀` hypothesis), `grind` and then `smgmt` (with cvc5,
without counterexamples) try to prove it, or the negation of a part; the kernel checks the proof
(in a discarded environment). -/

/--
error: smt: the goal is false: kernel-checked counterexample
  x := -1
---
trace: [smgmt.counterexample] counterexample confirmed: `grind` proved the check statement
-/
#guard_msgs in
set_option trace.smgmt.counterexample true in
example (x : Int) (h : ∀ n : Nat, x ≠ n) : x < -1 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  x := 1
-/
#guard_msgs in
example (x : Int) (h : x > 0) : ∃ y : Int, y < x ∧ y > 0 := by smt

-- no `Decidable` instance (`Shade` derives no `DecidableEq`): `grind`
/--
error: smt: the goal is false: kernel-checked counterexample
  c := Shade.dark
  d := Shade.light
-/
#guard_msgs in
set_option smt.solver "z3" in
example (c d : Shade) (h : c ≠ .light) : c = d := by smt

-- equalities of functions
/--
error: smt: the goal is false: kernel-checked counterexample
  f := fun x => if x = 1 then 3 else 3
  g := fun x => if x = 1 then 3 else 3
-/
#guard_msgs in
set_option smt.solver "z3" in
example (f g : Int → Int) (h : f = g) : f 1 = 2 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  F := fun x y =>
  if x = true ∧ y = 0 then 1
  else
    if x = false ∧ y = 1 then 2
    else if x = false ∧ y = 0 then 1 else if x = true ∧ y = 1 then 2 else if y = 1 then 2 else 1
-/
#guard_msgs in
set_option smt.solver "z3" in
example (F : Bool → Int → Int) (h : F true = F false) (h2 : F true 0 = 1) : F false 1 = 1 := by
  smt

-- not counterexamples: `smgmt` proves that the goal holds, that `h` fails (with the `List`
-- lemmas: `[1, 2].length = 2`)
/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  x := 0
the solver assumed
  [1, 2].length = 0
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Int) (h : x ≥ 0) : ∃ y : Int, y > x ∧ y < x + [1, 2].length := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  x := 0
the solver assumed
  [1, 2].length = 0
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Int) (hx : x ≥ 0) (h : ∀ y : Int, y > x → y ≥ x + [1, 2].length) : False := by
  smt only []

/-! ## Models that are not counterexamples in Lean

The solver did not know `double` (`smt only []`): in its model, `double 0 = 5`. -/

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  a := 0
the solver assumed
  double a = 5
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (h : double a = 5) : False := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  a := 3
the solver assumed
  double a = 7
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (h : a = 3) : double a = 6 := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  n := 0
the solver assumed
  light n = true
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
example (n : Nat) (h : light n = true) : n > 5 := by smt only []

/-! ## Library types

`List`, `Option`, `Prod` are abstract sorts (`smt.datatypesLibrary` is off): the model is asked
for again with the problem encoded with SMT-LIB datatypes, whose values are constructor terms. With
`smt only []` the solver knows nothing about `List.length`, `++`, `List.reverse`, `Option.getD`:
its models are not counterexamples in Lean (Plausible's goals). -/

/--
error: smt: the goal is false: kernel-checked counterexample
  p := (1, 0)
-/
#guard_msgs in
example (p : Int × Int) (h : p.1 > 0) : p.2 > 0 := by smt only []

/--
error: smt: the goal is false: kernel-checked counterexample
  p := (1, 0)
-/
#guard_msgs in
set_option smt.solver "z3" in
example (p : Int × Int) (h : p.1 > 0) : p.2 > 0 := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `a✝` fails at
  xs := [0]
  ys := []
the solver assumed
  xs.length = 0
  ys.length = 0
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (xs ys : List Nat) : xs.length = ys.length → xs = ys := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  xs := []
  ys := [0]
the solver assumed
  xs ++ ys = [0, 0]
  ys ++ xs = [1]
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
example (xs ys : List Int) : xs ++ ys = ys ++ xs := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  o := none
the solver assumed
  o.getD 0 = 1
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (o : Option Nat) : o.getD 0 = 0 := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  xs := []
  ys := []
the solver assumed
  xs.length = 3
  (xs ++ ys).length = 3
  xs ++ ys = []
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 4 := by smt only []

/-! ## The goal as the user stated it

A counterexample refutes the user's goal closed over all its locals, `¬ ∀ x₁ … xₙ, goal`: the
kernel checks that claim. A local that the solver did not see (in no hypothesis and not in the
goal) needs a value too: one of its type, chosen so that the types of the later locals have values
too, and shown marked "(not from the solver)". If a local's type is empty at the solver's values,
there is no counterexample there (verse-lab/smgmt#1: `i : Fin n` at `n := 0`; the solver's sorts
are never empty); if it is empty only at the chosen values, the counterexample is not checked. -/

/--
error: smt: the solver's model is not a counterexample in Lean: `i : Fin 0` has no element
  n := 0
-/
#guard_msgs in
example (n : Nat) (i : Fin n) : n > 0 := by smt

/--
error: smt: the solver's model is not a counterexample in Lean: `i : Fin 0` has no element
  n := 0
-/
#guard_msgs in
set_option smt.counterexampleNative true in
example (n : Nat) (i : Fin n) : n > 0 := by smt

-- a binder of the target (introduced: `i✝`)
/--
error: smt: the solver's model is not a counterexample in Lean: `i✝ : Fin 0` has no element
  n := 0
-/
#guard_msgs in
example (n : Nat) : ∀ i : Fin n, n > 0 := by smt

/--
error: smt: the solver's model is not a counterexample in Lean: `x : Empty` has no element
-/
#guard_msgs in
example (x : Empty) : False := by smt

-- a dependent local used only through its type: a value of its type
/--
error: smt: the goal is false: kernel-checked counterexample
  n := 1
  i := 0  (not from the solver)
-/
#guard_msgs in
example (n : Nat) (h : n > 0) (i : Fin n) : n > 1 := by smt

-- an abstract type that must be inhabited (`a : α`): `Fin 1`, the model's one element
/--
error: smt: the goal is false: kernel-checked counterexample
  α := Fin 1
  a := 0
  f := fun x => 1
-/
#guard_msgs in
example (α : Type) (a : α) (f : α → Nat) : f a = 0 := by smt

-- the solver did not see `α` nor `a`: `Fin 1` and its element
/--
error: smt: the goal is false: kernel-checked counterexample
  α := Fin 1  (not from the solver)
  a := 0  (not from the solver)
  n := 0
-/
#guard_msgs in
example (α : Type) (a : α) (n : Nat) : n > 0 := by smt

-- the solver did not see `n`: its value is chosen so that `Fin n` has an element (`n := 0` made
-- it empty, and the false goal was reported as "not a counterexample")
/--
error: smt: the goal is false: kernel-checked counterexample
  n := 1  (not from the solver)
  i := 0  (not from the solver)
  x := 0
-/
#guard_msgs in
example (n : Nat) (i : Fin n) (x : Nat) : x = 1 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  m := 0  (not from the solver)
  n := 1  (not from the solver)
  i := 0  (not from the solver)
  x := 0
-/
#guard_msgs in
example (m n : Nat) (i : Fin (n - m)) (x : Nat) : x = 1 := by smt

-- no value tried for `n` gives `Fin (n - n)` an element, and the solver did not see `n`: not
-- checked (the goal holds), not "not a counterexample"
/--
error: smt: the solver found a counterexample, not checked: no value for `i`
  x := 0
-/
#guard_msgs in
example (n : Nat) (i : Fin (n - n)) (x : Nat) : x = 1 := by smt

-- the solver's value `n := 0` makes `Fin n` empty: its model is not a counterexample
/--
error: smt: the solver's model is not a counterexample in Lean: `i : Fin 0` has no element
  n := 0
  x := 0
-/
#guard_msgs in
example (n : Nat) (h : n < 1) (i : Fin n) (x : Nat) : x = 1 := by smt

-- an instance argument that the hypotheses or the goal use: synthesised (from the global
-- instances, not the argument itself) and shown
/--
error: smt: the goal is false: kernel-checked counterexample
  [Inhabited Nat] := instInhabitedNat
  x := 1
-/
#guard_msgs in
example [Inhabited Nat] (x : Nat) (h : x > default) : x = 5 := by smt

/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  [Inhabited Nat] := instInhabitedNat
  x := 0
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
example [Inhabited Nat] (x : Nat) : x = default := by smt

-- `α` is empty by `h`, but `a : α`: the goal holds (`h a`)
#guard_msgs in
example (α : Type) (h : α → False) (a : α) (n : Nat) : n > 0 := by smt

-- the same with a function into `Empty`, which the solver did not see: no value for it, and the
-- goal holds (`e a : Empty`)
/--
error: smt: the solver found a counterexample, not checked: the function `e` is uninterpreted (no value)
  n := 0
-/
#guard_msgs in
example (α : Type) (e : α → Empty) (a : α) (n : Nat) : n > 0 := by smt

/-! ## Not checked -/

-- values of abstract types (`String` is a structure over `ByteArray`, an abstract sort)
/--
error: smt: the solver found a counterexample, not checked: value of an abstract type `String`
  s := s₀
  (s₀: an element of `String`)
the solver assumed
  s.length = 3
-/
#guard_msgs in
set_option smt.solver "z3" in
example (s : String) (h : s.length > 2) : s = "abc" := by smt

-- a universe-polymorphic abstract type in `Sort u` (`Prop` has no two distinct elements)
/--
error: smt: the solver found a counterexample, not checked: `α` is an abstract type
  a := a₀
  b := a₁
  (a₀, a₁: distinct elements of `α`)
-/
#guard_msgs in
example (α : Sort u) (a b : α) (h : a ≠ b) : False := by smt

-- an uninterpreted function without a definition in Lean
/--
error: smt: the solver found a counterexample, not checked: hypothesis `h` cannot be evaluated: `secret` is opaque (no definition to evaluate)
  x := 2
the solver assumed
  secret x = 1
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Int) (h : secret x > 0) : secret x > 1 := by smt

-- no `Decidable` instance (and no proof either way)
/--
error: smt: the solver found a counterexample, not checked: hypothesis `h` is not decidable (no `Decidable` instance)
  n := 0
-/
#guard_msgs in
example (n : Nat) (h : Unknowable n) : n > 5 := by smt

-- `Rat` is SMT `Real`: an irrational value (the goal is true in Lean)
/--
error: smt: the solver found a counterexample, not checked: irrational value of `x`
  x := (root-obj (+ (^ x 2) (- 2)) 2)
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Rat) (h : x * x = 2) : False := by smt

-- quantifiers over infinite types: neither `decide`, nor `grind`, nor `smgmt` (without `double`'s
-- definition) decides `h` at `x = 4` (it fails: `double 2 = 4`)
/--
error: smt: the solver found a counterexample, not checked: hypothesis `h` has a quantifier over `Nat` (no `Decidable` instance)
  x := 4
-/
#guard_msgs in
set_option smt.solver "z3" in
example (x : Int) (h : ∀ n : Nat, double n ≠ x) : x ≠ 4 := by smt only []

-- the time limit (the kernel is interrupted)
/--
error: smt: the solver found a counterexample, not checked: time limit (300 ms, `smt.counterexampleTimeout`)
  n := 0
the solver assumed
  heavy n = true
-/
#guard_msgs in
set_option smt.counterexampleTimeout 300 in
example (n : Nat) (h : heavy n = true) : n > 5 := by smt only []

/-! ## `unknown`: candidate models

When the call fails with the solver's `unknown` (the constructor axioms of `IL`, `Sh` in the
`axioms` encoding are quantified), solvers are asked for a candidate model
(`smt.counterexampleUnknownTimeout`): here z3 on the problem with SMT-LIB datatypes. It is shown
only if the kernel confirms it; otherwise the message stays `unknown`. -/

inductive IL | nil | cons (h : Int) (t : IL) deriving DecidableEq
inductive Sh | circle (r : Int) | sq (a : Int) deriving DecidableEq

/--
error: smt: the goal is false: kernel-checked counterexample
  l := IL.cons 2 (IL.cons 1 IL.nil)
-/
#guard_msgs in
example (l : IL) (h : l ≠ .nil) : l = .cons 1 .nil := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  s := Sh.circle 2
-/
#guard_msgs in
example (s : Sh) (h : s ≠ .sq 0) : s = .circle 1 := by smt

-- no candidate is a counterexample: `unknown` stays
/--
error: smt: solver returned `unknown`
-/
#guard_msgs in
set_option smt.timeout 1 in
example (x : Int) (f : Int → Int) (h : ∀ y, f y > y) : f x > x + 1 := by smt

/--
error: smt: solver returned `unknown`
-/
#guard_msgs in
set_option smt.counterexampleUnknownTimeout 0 in
example (l : IL) (h : l ≠ .nil) : l = .cons 1 .nil := by smt

/-! ## Options -/

/--
error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed)
-/
#guard_msgs in
set_option smt.counterexample false in
example (a b : Int) (h : a > 2) : a < b := by smt

/--
error: smt: the goal is false: counterexample checked by native evaluation (trusts the compiler)
  a := 3
  b := 0
-/
#guard_msgs in
set_option smt.counterexampleNative true in
example (a b : Int) (h : a > 2) : a < b := by smt

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  n := 0
the solver assumed
  light n = true
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.counterexampleNative true in
example (n : Nat) (h : light n = true) : n > 5 := by smt only []

/-! The check stops at `smt.counterexampleTimeout`: the kernel's evaluation of `decide` is
interrupted (here it would take minutes). -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  let stx ← `(command|
    set_option smt.counterexampleTimeout 1000 in
    example (n : Nat) (h : heavy n = true) : n > 5 := by smt only [])
  let msgs ← modifyGet fun s => (s.messages, { s with messages := {} })
  elabCommand stx
  let dt := (← IO.monoMsNow) - t0
  modify fun s => { s with messages := msgs }
  -- Generous: unbounded, this check runs for minutes (gigabytes); a loaded machine must not make it flaky.
  unless dt < 20000 do throwError "the counterexample check with a 1-s limit took {dt}ms"

/-! Nothing is added to the environment: neither by the kernel's check, nor by the native one,
nor by the tactics' proofs (`grind`'s, `smgmt`'s auxiliary lemmas included): only the failed
theorems themselves (error recovery). -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let thms := ["cexKernel", "cexNative", "cexGrind", "cexSmgmt"]
  let count : CommandElabM Nat := do
    return (← getEnv).constants.map₂.foldl (init := 0) fun n c _ =>
      match c.eraseMacroScopes with
      | .str _ s => if thms.contains s then n else n + 1
      | _ => n + 1
  let n0 ← count
  for stx in [← `(command| theorem cexKernel (a b : Int) (h : a > 2) : a < b := by smt),
      ← `(command| set_option smt.counterexampleNative true in
            theorem cexNative (a b : Int) (h : a > 2) : a < b := by smt),
      ← `(command| theorem cexGrind (x : Int) (h : ∀ n : Nat, x ≠ n) : x < -1 := by smt),
      ← `(command| set_option smt.solver "z3" in
            theorem cexSmgmt (x : Int) (h : x ≥ 0) : ∃ y : Int, y > x ∧ y < x + [1, 2].length := by
              smt only [])] do
    let msgs ← modifyGet fun s => (s.messages, { s with messages := {} })
    withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) (elabCommand stx)
    modify fun s => { s with messages := msgs }
  unless (← count) == n0 do
    throwError "the counterexample check left {(← count) - n0} declarations behind"

/-! ## Hypotheses named like the negated goal

The negated goal is identified by its position among the checked parts, not by a name: a user's
hypothesis called `hneg` or `hng` (the names the preprocessing used for the negated goal) that
fails at the values is reported as that hypothesis, not as "the goal holds at". -/

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `hneg` fails at
  a := 0
the solver assumed
  double a = 5
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (hneg : double a = 5) : False := by smt only []

/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `hng` fails at
  a := 0
the solver assumed
  double a = 5
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (hng : double a = 5) : False := by smt only []

-- (an existential goal, which the preprocessing negates into a hypothesis)
/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `hneg` fails at
  a := 0
the solver assumed
  double a = 5
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (hneg : double a = 5) : ∃ b : Nat, b < 0 := by smt only []

-- the issue's reproduction (a `BEq` instance that is not lawful)
section
local instance : BEq Nat := ⟨fun _ _ => false⟩
/--
error: smt: the solver's model is not a counterexample in Lean: hypothesis `hneg` fails at
  x := 1
the solver assumed
  x == x = true
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
example (x : Nat) (hneg : (x == x) = true) : x = 0 := by smt
end

-- the negated goal itself: still "the goal holds at"
/--
error: smt: the solver's model is not a counterexample in Lean: the goal holds at
  a := 3
the solver assumed
  double a = 7
hint: the solver did not know a fact that holds in Lean (a lemma, a definition to unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`
-/
#guard_msgs in
set_option smt.solver "z3" in
example (a : Nat) (hneg : a = 3) : double a = 6 := by smt only []

-- `smt [hneg]` means the user's `hneg` (here not a proof), not the negated existential goal that
-- the preprocessing adds (its locals have inaccessible names)
/--
error: smt: expected a proof, got a term of type
  Nat
-/
#guard_msgs in
example (hneg : Nat) : ∃ y : Nat, y = hneg := by smt [hneg]

end CounterexampleTests
