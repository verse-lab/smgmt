import Smgmt
/-!
# Regression tests for the translation (`Smgmt/Translate.lean`, `Smgmt/Mono.lean`)

One section per encoding feature; every example must be proved (kernel-checked) by `smt`.
-/

namespace SmgmtTests.Translate

-- every script of this file is sort-checked before it is sent (`Smgmt/SortCheck.lean`)
set_option smt.checkSorts true

/-! ## Local functions are first-order

`(f : Int → Int → Int)` becomes `(declare-fun f (Int Int) Int)`, not a value of a function sort
with curried applicators (cvc5 is much slower on those, and their instances did not map back). -/

example (f : Int → Int → Int) (h : ∀ x y, f x y = f y x) (h2 : f 1 2 ≠ f 2 1) : False := by smt

-- Nat-valued local function: the first-order symbol gets the non-negativity axiom
example (f : Nat → Nat) (a : Nat) : f a + 1 > 0 := by smt

-- a local function used as a value (`List.map f`) and applied: bridging axiom
-- `∀ x, ap f_p0 x = f x`
example (f : Int → Int) (xs : List Int) (h : xs = [1]) : xs.map f = [f 1] := by
  smt [List.map_cons, List.map_nil]

-- partial applications (`upd h a v : Int → Int`) of a local function, as in the `frame` scaling
-- family; the instances at `h := upd …` map back through the key lambda `fun h a v => upd h a v`
example (upd : (Int → Int) → Int → Int → (Int → Int))
    (hupd1 : ∀ (h : Int → Int) (a v : Int), upd h a v a = v)
    (hupd2 : ∀ (h : Int → Int) (a v b : Int), a ≠ b → upd h a v b = h b)
    (h : Int → Int) (base p : Int) (hp : p < base) (v1 v2 v3 : Int) :
    (upd (upd (upd h (base + 1) v1) (base + 2) v2) (base + 3) v3) p = h p ∧
    (upd (upd (upd h (base + 1) v1) (base + 2) v2) (base + 3) v3) (base + 1) = v1 := by smt

-- a quantifier over functions instantiated with a local function that is only ever applied
-- (its value `g_p0` is declared because the function sort occurs)
example (g : Int → Int) (h : ∀ f : Int → Int, ∀ x, f x = 0 → f (x + 1) = 0) (h0 : g 0 = 0) :
    g 1 = 0 := by smt

/-! ## `let` -/

example (f : Int → Int) (h : f 10 = 10) : let y := 10; f y = 10 := by smt
example (f : Int → Int) (h : f 10 = 10) : (let y := 10; f y) = 10 := by smt
example (f : Int → Int) (h : let y := 3; f y = 0) : f 3 = 0 := by smt

-- `have` in the context (Lean 4.37: a local with a nondependent value, which the elaborator hides
-- but the kernel knows): its value is the problem's, as a `let`'s (`revealHaveValues`; it was
-- sent as an unconstrained constant, and `k = 7` "refuted" by `k := 0`)
example : True := by
  have k : Nat := 7
  have _h : k = 7 := by smt
  trivial
example (f : Int → Int) (h : f 10 = 10) : True := by
  have y : Int := 10
  have g : Int → Int := fun x => f x + y
  have _h : g y = 20 := by smt
  trivial
-- after hypotheses, a value mentioning them, nested; a type depending on one
example (x : Nat) (hx : x > 0) : True := by
  have k : Nat := x + 1
  have m : Nat := k * 2
  have _h : m > 2 := by smt
  trivial
example (xs : List Int) (h : xs = [1, 2]) : True := by
  have n : Nat := xs.length
  have _h : n = 2 := by smt [List.length_cons, List.length_nil]
  trivial

def usum : List Int → Int
  | [] => 0
  | x :: xs => x + usum xs

-- a list literal of more than 32 elements elaborates into nested `let`s
example (x : Int) :
    usum [x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x,
          x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x, x] = 40 * x := by
  smt [usum]

/-! ## User inductive types: constructor axioms (`smt.datatypes`) -/

inductive Color | red | blue | green

structure Pt where
  x : Int
  y : Nat

inductive Tree | leaf | node (l : Tree) (v : Int) (r : Tree)

inductive MyList (α : Type) | nil | cons (x : α) (xs : MyList α)

example : Color.red ≠ Color.blue := by smt
example (c : Color) (h : c = .green) : c ≠ .red := by smt
example (a b : Int) (h : Tree.node .leaf a .leaf = Tree.node .leaf b .leaf) : a = b := by smt
example (t : Tree) (a : Int) : Tree.node t a t ≠ .leaf := by smt
example (x y : Int) (h : MyList.cons x .nil = MyList.cons y .nil) : x = y := by smt
example (x : Int) : MyList.cons x .nil ≠ MyList.nil := by smt
-- structure projections are the selectors; `Nat` fields are non-negative
example (p : Pt) (a : Int) (h : p = ⟨a, 2⟩) : p.x = a := by smt
example (p : Pt) : p.y ≥ 0 := by smt
-- quantifier instances at constructor terms map back
example (f : Color → Int) (h : ∀ c, f c = 1) : f .red + f .blue = 2 := by smt

def isRed : Color → Bool
  | .red => true
  | _ => false

example : isRed .red = true ∧ isRed .blue = false := by smt [isRed]

-- `T.ctorIdx` is the constructor index of the encoding
inductive T2 | con1 : Nat → T2 | con2
opaque mk2 (n : Nat) : T2 := .con2
example (n : Nat) (h : mk2 n = .con1 5) : (mk2 n).ctorIdx = 0 := by smt

-- the same with SMT-LIB datatypes
set_option smt.datatypes "smt" in
example (a b : Int) (h : Tree.node .leaf a .leaf = Tree.node .leaf b .leaf) : a = b := by smt

-- regression: `Nat` fields of SMT-LIB datatypes. Their guard `∀ x, is-c x → sel x ≥ 0` is false
-- over the SMT datatype (it has `(c (- 1))`): every such problem was `unsat` ("the solver proved
-- the goal (unsat core: []), but reconstruction failed" on these false goals). The guards are
-- now on the problem's terms.
structure NatBox where
  n : Nat
inductive NatOr | a (k : Nat) | b

/--
error: smt: the goal is false: kernel-checked counterexample
  p := { n := 0 }
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.datatypes "smt" in
example (p : NatBox) : p.n = 5 := by smt

/--
error: smt: the goal is false: kernel-checked counterexample
  t := NatOr.a 0
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.datatypes "smt" in
example (t : NatOr) : t = .b := by smt

set_option smt.datatypes "smt" in
example (p : NatBox) : p.n + 1 > 0 := by smt
set_option smt.datatypes "smt" in
example (t : NatOr) (k : Nat) (_ : t = .a k) : k + 1 > 0 := by smt
set_option smt.datatypes "smt" in
example (f : Int → NatBox) : (f 3).n ≥ 0 := by smt

-- regression: nor for all arguments of a function, `∀ x0 x1, is-some (getD x0 x1) → val … ≥ 0`
-- (with the library's `Option (Option Nat)`): `x1` ranges over `(some (- 1))` too, and
-- `Option.getD_none` (`∀ a, none.getD a = a`) made the problem `unsat` (z3: "the solver proved
-- the goal (unsat core: [L7_Option.getD_none])" on this false goal)
/--
error: smt: solver returned `unknown`
-/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.solver "z3" in
set_option smt.timeout 1 in
set_option smt.datatypes "smt" in
set_option smt.datatypesLibrary true in
example (o : Option Nat) : o.getD 0 = 0 := by smt

/-! ## `∣` -/

example (a : Int) (h₁ : 2 ∣ a) (h₂ : 2 ∣ 2*a+1-a) : False := by smt
example (a : Nat) (h₁ : 2 ∣ a) (h₂ : 2 ∣ a + 1) : False := by smt
-- non-numeral divisor: uninterpreted, with `Int.dvd_iff_emod_eq_zero`
example (a b : Int) (h₁ : b % a = 0) : a ∣ b := by smt

/-! ## Point-free definitions are eta-expanded -/

def curryAdd : Int → Int → Int := HAdd.hAdd
def partAdd (x : Int) : Int → Int := HAdd.hAdd x

example : curryAdd 1 2 = 3 := by smt [curryAdd]
example (a b : Int) : partAdd a b = b + a := by smt [partAdd]

/-! ## Inductive predicates as hints: their constructors -/

inductive Ev : Nat → Prop
  | zero : Ev 0
  | ss (n : Nat) : Ev n → Ev (n + 2)

example : Ev 4 := by smt [Ev]
example (n : Nat) (h : Ev n) : Ev (n + 4) := by smt [Ev]

/-! ## `Function.Injective`-style facts are also unfolded -/

def dbl (x : Nat) := 2 * x
axiom dbl_inj : Function.Injective dbl

example (x y : Nat) (h : dbl x = dbl y) : x = y := by smt [dbl_inj]

/-! ## Heterogeneous arithmetic is not native -/

structure Foo where
  v : Int

instance : HAdd Nat Foo Foo := ⟨fun n f => ⟨n + f.v⟩⟩

example (n : Nat) (f : Foo) (h : n + f = f) : n + f = f := by smt
-- `(1 : Nat) + f = f` is consistent if `+` is uninterpreted; as integer `+` it would not be
example (f : Foo) (_h : (1 : Nat) + f = f) : True := by
  fail_if_success (exfalso; smt)
  trivial

/-! ## Names that clash with SMT-LIB built-ins -/

inductive Val | String (s : String) | Int (i : Int) | Real | Array

example (v : Val) (s : String) (h : v = .String s) : v ≠ .Int 3 := by smt
example (s t : String) (h : Val.String s = Val.String t) : s = t := by smt

/-! ## A fact that cannot be translated leaves nothing behind

Veil's `χ_rep_lawful : ∀ f : State.Label, LawfulFieldRepresentation … (χ f) …` is dropped (an
instance argument depends on the bound variable), but its binder sort `State.Label` had already
been declared, with datatype axioms; with finite model finding cvc5 then timed out on FloodSet's
`crash` VC that it proves in 2 s without them. -/

inductive Lbl | a | b

class LblRep (α : Type) : Prop where
  ok : True

open Lean Meta Elab Term in
#eval show TermElabM Unit from do
  let ty ← elabTerm (← `(∀ (F : Lbl → Type), (∀ l, LblRep (F l)) → True)) none
  forallTelescope ty fun xs _ => do
    let h := xs[1]!
    let fact : Smgmt.Fact := { proof := h, type := ← inferType h, origin := .fvar h.fvarId! }
    let ((named, _), st) ← (Smgmt.buildProblem (mkConst ``False) #[fact]).run {}
    unless named.isEmpty do throwError "the fact should not be translatable"
    unless st.decls.isEmpty && st.auxAsserts.isEmpty do
      throwError "declarations left behind: {st.decls.map toString}"

/-! ## Sort checking (`Smgmt/SortCheck.lean`)

The checker flags ill-sorted terms: here the two bugs behind cvc5's parse errors on grind's
`constProp` tests (an `ite` whose branches had the sorts of `State` and of its unfolding
`List (Var × Val)`; a lifted lambda that became a partial application). -/

open Smgmt in
#eval show IO Unit from do
  let p (s : String) : Array SExpr := match SExpr.parseAll s with | .ok cs => cs | .error _ => #[]
  let bad := p "(declare-sort S 0) (declare-sort L 0) (declare-fun x () S) (declare-fun y () L)
    (declare-fun f (S Int Int) Int) (declare-fun c () Bool)
    (assert (= (ite c x y) x)) (assert (= (f x) 0)) (assert (+ 1 2))"
  let errs := SortCheck.checkCommands bad
  unless errs.size == 3 do throw (IO.userError s!"expected 3 sort errors, got {errs}")
  let good := p "(declare-sort S 0) (declare-fun x () S) (declare-fun f (S) Int)
    (assert (forall ((y S)) (! (=> (= y x) (>= (f y) 0)) :named a :qid a)))
    (assert (= (ite (> (f x) 0) 1.0 2.5) (/ 1.0 2.0)))"
  let errs := SortCheck.checkCommands good
  unless errs.isEmpty do throw (IO.userError s!"unexpected sort errors {errs}")

/-! ## Types up to reducible unfolding are one sort (`normType`)

`abbrev State := List (Var × Val)`: `State` and `List (Var × Val)` used to be two sorts, so the
`ite` below (branches `List (Var × Val)` and `State`) was ill-sorted. -/

abbrev TVar := String
abbrev TState := List (TVar × Int)

def TState.erase : TState → TVar → TState
  | [], _ => []
  | (y, v) :: σ, x => if x = y then TState.erase σ x else (y, v) :: TState.erase σ x

example (σ : TState) (x : TVar) (v : Int) (h : ∀ τ : TState, TState.erase τ x = τ) :
    (if v = 0 then (x, v) :: TState.erase σ x else TState.erase σ x) =
      (if v = 0 then (x, v) :: σ else σ) := by smt

/-! ## Function types behind a `def` are function sorts (`defFunType?`)

`def TIntFn := Int → Int` (not reducible) was an abstract sort without an applicator, so `f 1`
for `f : TIntFn` (which Lean type-checks by unfolding the `def`) failed with "applied term does
not have a function sort". Now its sort is the one of `Int → Int`, also in type arguments
(`Option TIntFn`) and behind a `def` of the `def`. A `def` of another type stays an abstract sort
(`def TMyInt := Int`: Lean does not unfold it by itself either). -/

def TIntFn := Int → Int
def TIntFn2 := TIntFn
def TNatFn := Int → Nat
structure TMem where
  base : Int
def TMem.rd (m : TMem) (i : Int) : TIntFn := fun j => m.base + i + j

example (f : TIntFn) (h : f 1 = 2) : f 1 = 2 := by smt
example (f : TIntFn2) (h : f 1 = 2) : f 1 + 1 = 3 := by smt
example (m : TMem) (h : TMem.rd m 1 2 = 5) : TMem.rd m 1 2 > 0 := by smt
example (f : TIntFn) (h : ∀ x, f x > x) : f 3 > 3 := by smt
example (P : TIntFn → Prop) (h : ∀ f : Int → Int, P f) (g : TIntFn) : P g := by smt
example (P : (Int → Int) → Prop) (h : ∀ f : TIntFn, P f) (g : Int → Int) : P g := by smt
example (g : Int → TIntFn) (h : ∀ x y, g x y = x + y) : g 1 2 = 3 := by smt
example (f : TIntFn) (k : Int → Int) (h : f = k) : f 1 = k 1 := by smt
example (o : Option TIntFn) (o' : Option (Int → Int)) (h : o = o') : o' = o := by smt
example (f : TNatFn) : f 3 ≥ 0 := by smt

def TMyInt := Int
example (x y : TMyInt) (f : TMyInt → Int) (h : x = y) : f x = f y := by smt

/-! A function symbol's key lambda has the binder types of the constant's signature, not those
of the arguments: `tkg a` (`a : TState`) and `tkg b` (`b : List (TVar × Int)`), or `tkc f`
(`f : TIntFn`) and `tkc k` (`k : Int → Int`), were two symbols (`unknown`, or a model that is
not a counterexample in Lean). -/

opaque tkg : List (TVar × Int) → Int
opaque tkc : (Int → Int) → Int
example (a : TState) (b : List (TVar × Int)) (h : a = b) : tkg a = tkg b := by smt
example (f : TIntFn) (k : Int → Int) (h : f = k) : tkc f = tkc k := by smt

/-! Its type arguments (also those in instance arguments) are taken up to reducible unfolding
(`normKeyArg`): `@tkp TState a` and `@tkp (List (TVar × Int)) b`, or `a ++ b` at `TState` and
at `List (TVar × Int)`, were two symbols (`unknown`), and the occurrences at both types gave two
instances of a polymorphic lemma (`Mono.collectOccs`). A `def` (`TIntFn`) is not unfolded:
`grind` does not identify `@tkp TIntFn f` with `@tkp (Int → Int) f` in the replay. -/

opaque tkp {α : Type} : α → Int
def tkl {α : Type} (l : List α) : Int := l.length
theorem tkl_cons {α : Type} (a : α) (l : List α) : tkl (a :: l) = tkl l + 1 := by
  simp [tkl]
example (a : TState) (b : List (TVar × Int)) (h : a = b) :
    @tkp TState a = @tkp (List (TVar × Int)) b := by smt
example (a : TState) (h : @tkp TState a = 1) : @tkp (List (TVar × Int)) a = 1 := by smt
example (xs : List TState) (ys : List (List (TVar × Int))) (h : xs = ys) :
    @tkp (List TState) xs = @tkp (List (List (TVar × Int))) ys := by smt
example (a b : TState) (c : List (TVar × Int)) (h : a ++ b = c) :
    @HAppend.hAppend (List (TVar × Int)) (List (TVar × Int)) (List (TVar × Int)) _ a b = c := by
  smt
example (x : TState) (xs : List TState) (h : tkl xs = 2) :
    @tkl (List (TVar × Int)) (x :: xs) = 3 := by smt [tkl_cons]
-- one instance of `tkl_cons` for the occurrences at `TState` and at `List (TVar × Int)` (there
-- were two, the same SMT assertion twice)
def tkOccs : Int := @tkl TState [] + @tkl (List (TVar × Int)) []
open Lean Meta Smgmt in
#eval show MetaM Unit from do
  let occs ← occsOf (← getConstInfo ``tkOccs).value!
  let insts ← monomorphise (← mkConstWithFreshMVarLevels ``tkl_cons) occs
  unless insts.size == 1 do throwError "{insts.size} instances: {insts.map (·.2)}"

-- the solver's function value for `f : TIntFn` maps back and is checked by the kernel
/--
error: smt: the goal is false: kernel-checked counterexample
  f := fun x => if x = 1 then 2 else 0
-/
#guard_msgs in
set_option smt.solver "cvc5" in
set_option smt.portfolio false in
example (f : TIntFn) (h : f 1 = 2) : f 2 = 2 := by smt

/-! ## A term of a `def` type where Lean expects the unfolded type (`castTo`)

`def TMyInt := Int` stays an abstract sort, but Lean type-checks `x : TMyInt` at `Int` by
unfolding the `def`: in `@Eq Int x 5`, `x + 1` at `Int`, `f x` for `f : Int → Int`, an `if` at
`Int`, a projection `TPt.a p` for `p : TMyPt`. The script was ill-sorted (`(= x 5)` with `x` of
sort `TMyInt`; the solver rejected it). Such an argument is now converted to the parameter's
sort by an uninterpreted function (the identity in Lean, with its inverse). -/

opaque tcg : Int → Int
structure TPt where
  a : Int
  b : Int
def TMyPt := TPt
def TMyNat := Nat

example (x : TMyInt) (h : @Eq Int x 5) : @Eq Int x 5 := by smt
example (x : TMyInt) (h : @Eq Int x 5) : @HAdd.hAdd Int Int Int _ x 1 = 6 := by smt
example (x : TMyInt) (f : Int → Int) (h : f x = 5) : f x = 5 := by smt
example (x : TMyInt) (y : Int) (h : @Eq Int x y) : tcg x = tcg y := by smt
example (x z : TMyInt) (h : @Eq Int x z) : @Eq TMyInt x z := by smt
example (c : Bool) (x : TMyInt) (h : @Eq Int x 3) : @ite Int (c = true) _ x 3 = 3 := by smt
example (c : Prop) [Decidable c] (x : TMyInt) (h : @Eq Int x 3) :
    @dite Int c _ (fun _ => x) (fun _ => 3) = 3 := by smt
example (h : ∀ x : Int, tcg x = 0) (y : TMyInt) : tcg y = 0 := by smt
example (h : ∀ x : TMyInt, tcg x = 0) (y : Int) : tcg y = 0 := by smt
example (f : TMyInt → Int) (y : Int) (h : ∀ x, f x = 1) : f y = 1 := by smt
example (n : TMyNat) : @HAdd.hAdd Nat Nat Nat _ n 1 > 0 := by smt
example (p : TMyPt) (q : TPt) (h : @Eq TPt p q) : q.a = TPt.a p := by smt

-- unprovable: a clean answer (the value of `x : TMyInt` is an element of its abstract sort)
/--
error: smt: the solver found a counterexample, not checked: value of an abstract type `TMyInt`
  x := t₀
  (t₀: an element of `TMyInt`)
-/
#guard_msgs in
set_option smt.solver "cvc5" in
set_option smt.portfolio false in
example (x : TMyInt) (h : @Eq Int x 5) : @Eq Int x 6 := by smt

/-! ## Sorts that depend on a value argument (`sortDeps`)

A value argument that the type of a later value argument or of the result depends on is part of
the key: `tfd 3 a` and `tfd 4 b` (`tfd : (n : Nat) → Fin n → Int`), or `tfr 3` and `tfr 4`, were
one symbol, declared with the sorts of the first application (`Fin 3`): an ill-sorted script. -/

opaque tfd : (n : Nat) → Fin n → Int
opaque tfr : (n : Nat) → Fin (n + 1)
example (a : Fin 3) (b : Fin 4) (h : tfd 3 a = tfd 4 b) : tfd 4 b = tfd 3 a := by smt
example (h : (tfr 3).val = (tfr 4).val) : (tfr 4).val = (tfr 3).val := by smt

/-! ## Lifted lambdas vs. uninterpreted functions (`TransState.lamFuns`)

The lifted `fun v₁ v₂ => op.ev v₁ v₂` (capturing a quantified `op`) had the key
`fun op v₁ v₂ => TOp.ev op v₁ v₂`, the key of `TOp.ev` itself: it was translated as the partial
application `(TOp.ev op)`. (Now it is also eta-reduced to `TOp.ev op`.) -/

inductive TOp | plus | minus

def TOp.ev : TOp → Int → Int → Int
  | .plus, a, b => a + b
  | .minus, a, b => a - b

def applyTo (g : Int → Int → Int) (a b : Int) : Int := g a b

example (_h : ∀ (op : TOp) (a b : Int), applyTo (fun v₁ v₂ => op.ev v₁ v₂) a b = op.ev a b) :
    applyTo (fun v₁ v₂ => TOp.plus.ev v₁ v₂) 1 2 = 3 := by smt [applyTo, TOp.ev]

/-! ## Quantifiers over `Prop` (`Bool`) -/

example : ∃ p : Prop, p := by smt
example (q : Prop) (h : ∀ p : Prop, p ∨ q) : q := by smt

/-! ## Higher-order: eta, extensionality of lambdas, over-applied `ite`/`id` -/

-- `fun x => f x` is `f` (eta)
example (foo : (Int → Int) → Int) (P : Int → Prop) (h : ∀ f : Int → Int, P (foo (fun x => f x)))
    (f : Int → Int) : P (foo f) := by smt

-- extensionality: ground facts `funDiff_spec lam lam'` for pairs of closed lambdas
example (k : Nat → Nat → Nat) (f : (Nat → Nat) → Nat) (a b : Nat) (h : a = b) :
    f (fun x => k x a) = f (fun x => k x b) := by smt
example (f : (Int → Int) → Int) : f (fun x => x + 0) = f (fun x => x) := by smt

-- the application of an `ite` of functions is pushed into the branches; `id` is the identity
example : (if true then id else id) false = false := by smt
example (c : Bool) (f g : Int → Int) (hf : ∀ x, f x > 0) (hg : ∀ x, g x > 0) :
    (if c then f else g) 3 > 0 := by smt

/-! ## `match` on known discriminants is reduced -/

def tg (x : Nat) : Nat := match (1, x) with | (0, a) => a | _ => 7

example : tg 3 = 7 := by smt [tg]

/-! ## `Rat` as SMT `Real` -/

example (π : Rat) (h : 0 < π) : 0 < 2 * π := by smt
example (x y : Rat) (h : x < y) : x < (x + y) / 2 := by smt
example (f : Rat → Rat) (h : ∀ x, f x = 2 * x + 1) : f (1/2) = 2 := by smt
example (x : Rat) (h : x / 0 = 1) : False := by smt

/-! ## `match` equations (`addMatchEqns`) -/

example (x n : Nat) : 0 < match x with | 0 => 1 | _ => x + n := by smt

inductive TBool | i0 | i1 | i2

example (b : TBool) (h : b = .i0) : match b with | .i0 => True | _ => False := by smt

/-! ## Integer division variants, `Int.sign`, lawful `==` -/

example {x y : Int} : y = 0 → x.fdiv y = 0 := by smt
example {x y : Int} : x.sign = 0 → x * y = 0 := by smt
example : Int.fdiv (-7) 2 = -4 ∧ Int.tdiv (-7) 2 = -3 ∧ Int.fmod (-7) 2 = 1 ∧ Int.tmod (-7) 2 = -1 ∧
    Int.fdiv 7 (-2) = -4 ∧ Int.tdiv 7 (-2) = -3 ∧ Int.fmod 7 (-2) = -1 ∧ Int.tmod 7 (-2) = 1 ∧
    Int.fdiv (-7) (-2) = 3 ∧ Int.tdiv (-7) (-2) = 3 ∧ Int.fmod 7 0 = 7 ∧ Int.tmod (-7) 0 = -7 := by
  smt
example (a b : List Nat) : (a == b && b == a) = (a == b) := by smt
-- the standard instances of `Nat`, `Int`, `Bool`: `==` is `=`
example (x y : Nat) : (x == y) = true ↔ x = y := by smt
example (x y : Int) (h : x ≠ y) : (x != y) = true := by smt
example (a b : Bool) : (a == b) = true → a = b := by smt

/-! A `BEq` instance of `Nat` that is not lawful: `==` is not `=` (it was for `Nat`/`Int`/`Bool`
whatever the instance; the solver then "proved" goals that are false in Lean, and only the
reconstruction failed). Now `==` is uninterpreted there, and the false goal gets a
kernel-checked counterexample. -/
section
local instance unlawfulBEq : BEq Nat := ⟨fun _ _ => false⟩
/--
error: smt: the goal is false: kernel-checked counterexample
  x := 0
-/
#guard_msgs in
example (x : Nat) : (x == x) = true := by smt
/--
error: smt: the goal is false: kernel-checked counterexample
  x := 0
-/
#guard_msgs in
example (x : Nat) : (x != x) = false := by smt
end

-- linear `%` by a numeral: `QF_UFLIA` (cvc5's non-linear strategy times out)
example (x : Int) : x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3 := by smt

/-! ## Equalities of proofs (proof irrelevance)

An equality of two proofs of a proposition holds definitionally; it is translated as `true`
(`≠` as `false`, `HEq` of proofs of the same proposition as `true`), and the proofs are not
translated. They were values of an uninterpreted sort, and `h1 = h2` was `sat`. The
reconstruction (both routes) and the kernel accept it by proof irrelevance. -/
section
set_option linter.unusedVariables false

example (h1 h2 : True) : h1 = h2 := by smt
example (p : Prop) (h1 h2 : p) : h1 = h2 := by smt
example (h1 h2 : 0 = 0) : h1 = h2 := by smt
example (P : Prop) : ∀ h1 h2 : P, h1 = h2 := by smt
example (p : Prop) (h1 h2 : p) (h : ¬ (h1 = h2)) : False := by smt
example (p : Prop) (h1 h2 : p) (h : h1 ≠ h2) : False := by smt
example (p : Prop) (h1 h2 : p) : HEq h1 h2 := by smt
set_option smt.reconstruction "proof" in
example (x : Int) (h1 h2 : x > 0) (f : Int → Int) (hf : f x = 1) : h1 = h2 ∧ f x = 1 := by smt
set_option smt.reconstruction "instances" in
example (x : Int) (h1 h2 : x > 0) (f : Int → Int) (hf : f x = 1) : h1 = h2 ∧ f x = 1 := by smt
set_option smt.reconstruction "proof" in
example (P : Prop) : ∀ h1 h2 : P, h1 = h2 := by smt
set_option smt.reconstruction "instances" in
example (P : Prop) : ∀ h1 h2 : P, h1 = h2 := by smt

-- (equalities of data are unchanged: here `a = b` is false; the counterexample is not checked, as
-- the goal mentions the proofs `h1`, `h2`, which have no values)
example (a b : Int) (h : a = b) : b = a := by smt
/--
error: smt: the solver found a counterexample, not checked: a local without a value
  p := True
  a := -1
  b := 0
-/
#guard_msgs in
set_option smt.portfolio false in
example (p : Prop) (h1 h2 : p) (a b : Int) (h : a ≠ b) : h1 = h2 ∧ a = b := by smt
end

end SmgmtTests.Translate
