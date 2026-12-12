module
public import Smgmt.Core
/-! Using the library from a `module` (Lean's module system, as Veil does): `public import
Smgmt.Core` gives the tactic `smgmt`, the attributes `@[smt]`/`@[smt_inline]`/`@[smt_replay]`, the
command `smt_theory` and the options `smt.*`. `Tests/ModuleUseDownstream.lean` imports this module:
the attributes and theories declared here reach it. -/

@[expose] public section

namespace SmgmtTests.ModuleUse

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt

example (f : Int → Int) (h : ∀ x, f x = x + 1) (y : Int) : f (f y) = y + 2 := by
  smgmt [h]

-- the lemma library (`Smgmt.Lemmas`, global `@[smt]`)
set_option smt.timeout 5 in
example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smgmt

-- the options and trace classes
set_option trace.smgmt false in
set_option smt.normalize true in
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by smgmt

-- `@[smt]`, global (exported to importers) and local
inductive Light where
  | red | yellow | green

def Light.next : Light → Light
  | red => green
  | green => yellow
  | yellow => red

theorem Light.cases (l : Light) : l = .red ∨ l = .yellow ∨ l = .green := by cases l <;> simp
theorem Light.next_red : Light.red.next = .green := rfl
theorem Light.next_green : Light.green.next = .yellow := rfl
theorem Light.next_yellow : Light.yellow.next = .red := rfl

attribute [smt] Light.next_red Light.next_green Light.next_yellow Light.cases

example (l : Light) : l.next.next.next = l := by smgmt

def secret : Int := 42
theorem secret_pos : 0 < secret := by decide
attribute [local smt always] secret_pos

example (x : Int) (h : x = secret) : 0 < x := by smgmt

-- `@[smt_inline]`
@[smt_inline] def imax (a b : Int) : Int := if a ≤ b then b else a

example (a b : Int) : a ≤ imax a b ∧ b ≤ imax a b := by smgmt

-- `smt_theory`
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

example (m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x := by smgmt

-- in a public theorem
theorem trans_lt (a b c : Int) (h1 : a < b) (h2 : b < c) : a + 2 ≤ c := by smgmt

end SmgmtTests.ModuleUse
