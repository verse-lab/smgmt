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

/-! (v4.35 branch) Lean v4.35's `grind` treats `OfNat.ofNat 0` written explicitly (whose `Nat`
argument is itself a numeral, as in Veil's goals) and `0` as distinct values and "proves" `False`
with a proof the kernel rejects: the reconstruction normalises such numerals (`normNumerals`). -/
example (a : Int) (h : a = OfNat.ofNat 0) : a = 0 := by smt
example (f : Int → Int) (h : ∀ x, f x ≠ OfNat.ofNat 0) : f 1 ≠ 0 := by smt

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

-- linear `%` by a numeral: `QF_UFLIA` (cvc5's non-linear strategy times out)
example (x : Int) : x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x % 3 := by smt

end SmgmtTests.Translate
