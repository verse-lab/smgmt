import Smgmt
/-!
# Regression tests for proof reconstruction

Each section names the failure it guards against.
`smt.ematchFallback false` restricts reconstruction to `grind (ematch := 0) only` over the
replayed instances, i.e. it checks that the solver's instances were all mapped back to Lean.
-/

namespace SmgmtReconTests

/-! ## Instances printed with `let`, applicator terms, arithmetic normal forms -/

-- cvc5 shares subterms of instances with `(let ((_let_1 …)) …)`; the instance of `ax` is also
-- a curried applicator term `(ap_Fun_… g …)` of the local function `g`
set_option smt.ematchFallback false in
example (st : Int → Int → Int → Int) (sel : Int → Int → Int) (g : Int → Int → Int)
    (ax : ∀ m i v, sel (st m i v) i = v)
    (h : sel (st 0 5 (g (st (st 0 1 2) 3 4) (st (st 0 1 2) 3 4))) 5 ≠
      g (st (st 0 1 2) 3 4) (st (st 0 1 2) 3 4)) : False := by
  smt

-- function-valued local `upd` (applicator terms); cvc5 prints `(+ 1 base)` for our `base + 1`
set_option smt.ematchFallback false in
example (upd : (Int → Int) → Int → Int → (Int → Int))
    (hupd1 : ∀ (h : Int → Int) (a v : Int), upd h a v a = v)
    (hupd2 : ∀ (h : Int → Int) (a v b : Int), a ≠ b → upd h a v b = h b)
    (h : Int → Int) (base p : Int) (hp : p < base) (v1 v2 v3 v4 v5 v6 : Int) :
    upd (upd (upd (upd (upd (upd h (base + 1) v1) (base + 2) v2) (base + 3) v3) (base + 4) v4)
      (base + 5) v5) (base + 6) v6 p = h p ∧
    upd (upd (upd (upd (upd (upd h (base + 1) v1) (base + 2) v2) (base + 3) v3) (base + 4) v4)
      (base + 5) v5) (base + 6) v6 (base + 1) = v1 := by
  smt

-- the same with an abstract heap type
set_option smt.ematchFallback false in
example (Heap : Type) (rd : Heap → Int → Int) (wr : Heap → Int → Int → Heap)
    (h1 : ∀ (m : Heap) (a v : Int), rd (wr m a v) a = v)
    (h2 : ∀ (m : Heap) (a v b : Int), a ≠ b → rd (wr m a v) b = rd m b)
    (m : Heap) (base : Int) (v1 v2 v3 v4 : Int) :
    rd (wr (wr (wr (wr m (base + 1) v1) (base + 2) v2) (base + 3) v3) (base + 4) v4) (base + 1)
      = v1 := by
  smt

-- higher-order use: the instance `g := f 1` is an applicator term
set_option smt.ematchFallback false in
example (app : (Int → Int) → Int → Int) (hap : ∀ (g : Int → Int) (x : Int), app g x = g x)
    (f : Int → Int → Int) : app (f 1) 2 = f 1 2 := by
  smt

-- `Nat` instances computed by the solver
example (f : Nat → Nat) (h : ∀ n, f (n + 1) = f n + 2) : f 3 = f 0 + 6 := by smt

/-! ## Goals without instances; trivial goals -/

-- cvc5 refutes `∀ x, x ≥ 0 → ¬ 0 ≤ x` by variable elimination, reporting no instance; the
-- solver is asked again without that simplification
example : ∃ x : Nat, x ≥ 0 := by smt
example : ∃ x : Int, x + 1 = 3 := by smt
-- `True`: nothing to do (once failed with "no goals" after the `min`/`max` prelude)
example : True := by smt
example (a b : Int) (h : a ≤ b) : max a b = b ∧ True := by smt
-- no instances, quantifiers only inside the goal: `grind only` must still be tried
example {U : Type} {p : U → Prop} {q : Prop} : (∀ x, p x ∨ q) = ((∀ x, p x) ∨ q) := by smt

/-! ## Quantifier-free logic -/

#guard Smgmt.problemLogic {} #[.list [.atom "assert", .list [.atom "<", .atom "x", .atom "1"]]] ==
  "QF_UFNIA"
#guard Smgmt.problemLogic {} #[.list [.atom "assert",
  .list [.atom "<", .list [.atom "*", .atom "x", .atom "y"], .atom "1"]]] == "QF_ALL"
#guard Smgmt.problemLogic {} #[.list [.atom "assert",
  .list [.atom "forall", .list [.list [.atom "x", .atom "Int"]], .atom "true"]]] == "ALL"

-- an `if` chain (quantifier-free: `QF_UFNIA`; with the conclusion `m32 ≤ B ∧ x1 ≤ m32`, cvc5
-- needs `QF_UFNIA` too, but `grind` then fails to replay it in 10 s)
example (B : Int) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 : Int)
    (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 : Int)
    (hb1 : x1 ≤ B) (e1 : m1 = x1)
    (hb2 : x2 ≤ B) (e2 : m2 = if m1 < x2 then x2 else m1)
    (hb3 : x3 ≤ B) (e3 : m3 = if m2 < x3 then x3 else m2)
    (hb4 : x4 ≤ B) (e4 : m4 = if m3 < x4 then x4 else m3)
    (hb5 : x5 ≤ B) (e5 : m5 = if m4 < x5 then x5 else m4)
    (hb6 : x6 ≤ B) (e6 : m6 = if m5 < x6 then x6 else m5)
    (hb7 : x7 ≤ B) (e7 : m7 = if m6 < x7 then x7 else m6)
    (hb8 : x8 ≤ B) (e8 : m8 = if m7 < x8 then x8 else m7)
    (hb9 : x9 ≤ B) (e9 : m9 = if m8 < x9 then x9 else m8)
    (hb10 : x10 ≤ B) (e10 : m10 = if m9 < x10 then x10 else m9)
    (hb11 : x11 ≤ B) (e11 : m11 = if m10 < x11 then x11 else m10)
    (hb12 : x12 ≤ B) (e12 : m12 = if m11 < x12 then x12 else m11)
    (hb13 : x13 ≤ B) (e13 : m13 = if m12 < x13 then x13 else m12)
    (hb14 : x14 ≤ B) (e14 : m14 = if m13 < x14 then x14 else m13)
    (hb15 : x15 ≤ B) (e15 : m15 = if m14 < x15 then x15 else m14)
    (hb16 : x16 ≤ B) (e16 : m16 = if m15 < x16 then x16 else m15)
    (hb17 : x17 ≤ B) (e17 : m17 = if m16 < x17 then x17 else m16)
    (hb18 : x18 ≤ B) (e18 : m18 = if m17 < x18 then x18 else m17)
    (hb19 : x19 ≤ B) (e19 : m19 = if m18 < x19 then x19 else m18)
    (hb20 : x20 ≤ B) (e20 : m20 = if m19 < x20 then x20 else m19)
    (hb21 : x21 ≤ B) (e21 : m21 = if m20 < x21 then x21 else m20)
    (hb22 : x22 ≤ B) (e22 : m22 = if m21 < x22 then x22 else m21)
    (hb23 : x23 ≤ B) (e23 : m23 = if m22 < x23 then x23 else m22)
    (hb24 : x24 ≤ B) (e24 : m24 = if m23 < x24 then x24 else m23)
    (hb25 : x25 ≤ B) (e25 : m25 = if m24 < x25 then x25 else m24)
    (hb26 : x26 ≤ B) (e26 : m26 = if m25 < x26 then x26 else m25)
    (hb27 : x27 ≤ B) (e27 : m27 = if m26 < x27 then x27 else m26)
    (hb28 : x28 ≤ B) (e28 : m28 = if m27 < x28 then x28 else m27)
    (hb29 : x29 ≤ B) (e29 : m29 = if m28 < x29 then x29 else m28)
    (hb30 : x30 ≤ B) (e30 : m30 = if m29 < x30 then x30 else m29)
    (hb31 : x31 ≤ B) (e31 : m31 = if m30 < x31 then x31 else m30)
    (hb32 : x32 ≤ B) (e32 : m32 = if m31 < x32 then x32 else m31) :
    m32 ≤ B := by
  smt

/-! ## Large and deep problems: recursion depth, `grind`'s default limits -/

-- 435 disequalities in one hypothesis: `grind` exceeded the default `maxRecDepth`, and the error
-- escaped the tactic (reported at the declaration)
example (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 : Int)
    (hd : ((((((((c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3) ∧
      (c0 ≠ c4 ∧ c0 ≠ c5 ∧ c0 ≠ c6)) ∧
      ((c0 ≠ c7 ∧ c0 ≠ c8 ∧ c0 ≠ c9) ∧
      (c0 ≠ c10 ∧ c0 ≠ c11 ∧ c0 ≠ c12 ∧ c0 ≠ c13))) ∧
      (((c0 ≠ c14 ∧ c0 ≠ c15 ∧ c0 ≠ c16) ∧
      (c0 ≠ c17 ∧ c0 ≠ c18 ∧ c0 ≠ c19 ∧ c0 ≠ c20)) ∧
      ((c0 ≠ c21 ∧ c0 ≠ c22 ∧ c0 ≠ c23) ∧
      (c0 ≠ c24 ∧ c0 ≠ c25 ∧ c0 ≠ c26 ∧ c0 ≠ c27)))) ∧
      ((((c0 ≠ c28 ∧ c0 ≠ c29 ∧ c1 ≠ c2) ∧
      (c1 ≠ c3 ∧ c1 ≠ c4 ∧ c1 ≠ c5)) ∧
      ((c1 ≠ c6 ∧ c1 ≠ c7 ∧ c1 ≠ c8) ∧
      (c1 ≠ c9 ∧ c1 ≠ c10 ∧ c1 ≠ c11 ∧ c1 ≠ c12))) ∧
      (((c1 ≠ c13 ∧ c1 ≠ c14 ∧ c1 ≠ c15) ∧
      (c1 ≠ c16 ∧ c1 ≠ c17 ∧ c1 ≠ c18 ∧ c1 ≠ c19)) ∧
      ((c1 ≠ c20 ∧ c1 ≠ c21 ∧ c1 ≠ c22) ∧
      (c1 ≠ c23 ∧ c1 ≠ c24 ∧ c1 ≠ c25 ∧ c1 ≠ c26))))) ∧
      (((((c1 ≠ c27 ∧ c1 ≠ c28 ∧ c1 ≠ c29) ∧
      (c2 ≠ c3 ∧ c2 ≠ c4 ∧ c2 ≠ c5)) ∧
      ((c2 ≠ c6 ∧ c2 ≠ c7 ∧ c2 ≠ c8) ∧
      (c2 ≠ c9 ∧ c2 ≠ c10 ∧ c2 ≠ c11 ∧ c2 ≠ c12))) ∧
      (((c2 ≠ c13 ∧ c2 ≠ c14 ∧ c2 ≠ c15) ∧
      (c2 ≠ c16 ∧ c2 ≠ c17 ∧ c2 ≠ c18 ∧ c2 ≠ c19)) ∧
      ((c2 ≠ c20 ∧ c2 ≠ c21 ∧ c2 ≠ c22) ∧
      (c2 ≠ c23 ∧ c2 ≠ c24 ∧ c2 ≠ c25 ∧ c2 ≠ c26)))) ∧
      ((((c2 ≠ c27 ∧ c2 ≠ c28 ∧ c2 ≠ c29) ∧
      (c3 ≠ c4 ∧ c3 ≠ c5 ∧ c3 ≠ c6)) ∧
      ((c3 ≠ c7 ∧ c3 ≠ c8 ∧ c3 ≠ c9) ∧
      (c3 ≠ c10 ∧ c3 ≠ c11 ∧ c3 ≠ c12 ∧ c3 ≠ c13))) ∧
      (((c3 ≠ c14 ∧ c3 ≠ c15 ∧ c3 ≠ c16) ∧
      (c3 ≠ c17 ∧ c3 ≠ c18 ∧ c3 ≠ c19 ∧ c3 ≠ c20)) ∧
      ((c3 ≠ c21 ∧ c3 ≠ c22 ∧ c3 ≠ c23) ∧
      (c3 ≠ c24 ∧ c3 ≠ c25 ∧ c3 ≠ c26 ∧ c3 ≠ c27)))))) ∧
      ((((((c3 ≠ c28 ∧ c3 ≠ c29 ∧ c4 ≠ c5) ∧
      (c4 ≠ c6 ∧ c4 ≠ c7 ∧ c4 ≠ c8)) ∧
      ((c4 ≠ c9 ∧ c4 ≠ c10 ∧ c4 ≠ c11) ∧
      (c4 ≠ c12 ∧ c4 ≠ c13 ∧ c4 ≠ c14 ∧ c4 ≠ c15))) ∧
      (((c4 ≠ c16 ∧ c4 ≠ c17 ∧ c4 ≠ c18) ∧
      (c4 ≠ c19 ∧ c4 ≠ c20 ∧ c4 ≠ c21 ∧ c4 ≠ c22)) ∧
      ((c4 ≠ c23 ∧ c4 ≠ c24 ∧ c4 ≠ c25) ∧
      (c4 ≠ c26 ∧ c4 ≠ c27 ∧ c4 ≠ c28 ∧ c4 ≠ c29)))) ∧
      ((((c5 ≠ c6 ∧ c5 ≠ c7 ∧ c5 ≠ c8) ∧
      (c5 ≠ c9 ∧ c5 ≠ c10 ∧ c5 ≠ c11)) ∧
      ((c5 ≠ c12 ∧ c5 ≠ c13 ∧ c5 ≠ c14) ∧
      (c5 ≠ c15 ∧ c5 ≠ c16 ∧ c5 ≠ c17 ∧ c5 ≠ c18))) ∧
      (((c5 ≠ c19 ∧ c5 ≠ c20 ∧ c5 ≠ c21) ∧
      (c5 ≠ c22 ∧ c5 ≠ c23 ∧ c5 ≠ c24 ∧ c5 ≠ c25)) ∧
      ((c5 ≠ c26 ∧ c5 ≠ c27 ∧ c5 ≠ c28) ∧
      (c5 ≠ c29 ∧ c6 ≠ c7 ∧ c6 ≠ c8 ∧ c6 ≠ c9))))) ∧
      (((((c6 ≠ c10 ∧ c6 ≠ c11 ∧ c6 ≠ c12) ∧
      (c6 ≠ c13 ∧ c6 ≠ c14 ∧ c6 ≠ c15)) ∧
      ((c6 ≠ c16 ∧ c6 ≠ c17 ∧ c6 ≠ c18) ∧
      (c6 ≠ c19 ∧ c6 ≠ c20 ∧ c6 ≠ c21 ∧ c6 ≠ c22))) ∧
      (((c6 ≠ c23 ∧ c6 ≠ c24 ∧ c6 ≠ c25) ∧
      (c6 ≠ c26 ∧ c6 ≠ c27 ∧ c6 ≠ c28 ∧ c6 ≠ c29)) ∧
      ((c7 ≠ c8 ∧ c7 ≠ c9 ∧ c7 ≠ c10) ∧
      (c7 ≠ c11 ∧ c7 ≠ c12 ∧ c7 ≠ c13 ∧ c7 ≠ c14)))) ∧
      ((((c7 ≠ c15 ∧ c7 ≠ c16 ∧ c7 ≠ c17) ∧
      (c7 ≠ c18 ∧ c7 ≠ c19 ∧ c7 ≠ c20 ∧ c7 ≠ c21)) ∧
      ((c7 ≠ c22 ∧ c7 ≠ c23 ∧ c7 ≠ c24) ∧
      (c7 ≠ c25 ∧ c7 ≠ c26 ∧ c7 ≠ c27 ∧ c7 ≠ c28))) ∧
      (((c7 ≠ c29 ∧ c8 ≠ c9 ∧ c8 ≠ c10) ∧
      (c8 ≠ c11 ∧ c8 ≠ c12 ∧ c8 ≠ c13 ∧ c8 ≠ c14)) ∧
      ((c8 ≠ c15 ∧ c8 ≠ c16 ∧ c8 ≠ c17) ∧
      (c8 ≠ c18 ∧ c8 ≠ c19 ∧ c8 ≠ c20 ∧ c8 ≠ c21))))))) ∧
      (((((((c8 ≠ c22 ∧ c8 ≠ c23 ∧ c8 ≠ c24) ∧
      (c8 ≠ c25 ∧ c8 ≠ c26 ∧ c8 ≠ c27)) ∧
      ((c8 ≠ c28 ∧ c8 ≠ c29 ∧ c9 ≠ c10) ∧
      (c9 ≠ c11 ∧ c9 ≠ c12 ∧ c9 ≠ c13 ∧ c9 ≠ c14))) ∧
      (((c9 ≠ c15 ∧ c9 ≠ c16 ∧ c9 ≠ c17) ∧
      (c9 ≠ c18 ∧ c9 ≠ c19 ∧ c9 ≠ c20 ∧ c9 ≠ c21)) ∧
      ((c9 ≠ c22 ∧ c9 ≠ c23 ∧ c9 ≠ c24) ∧
      (c9 ≠ c25 ∧ c9 ≠ c26 ∧ c9 ≠ c27 ∧ c9 ≠ c28)))) ∧
      ((((c9 ≠ c29 ∧ c10 ≠ c11 ∧ c10 ≠ c12) ∧
      (c10 ≠ c13 ∧ c10 ≠ c14 ∧ c10 ≠ c15)) ∧
      ((c10 ≠ c16 ∧ c10 ≠ c17 ∧ c10 ≠ c18) ∧
      (c10 ≠ c19 ∧ c10 ≠ c20 ∧ c10 ≠ c21 ∧ c10 ≠ c22))) ∧
      (((c10 ≠ c23 ∧ c10 ≠ c24 ∧ c10 ≠ c25) ∧
      (c10 ≠ c26 ∧ c10 ≠ c27 ∧ c10 ≠ c28 ∧ c10 ≠ c29)) ∧
      ((c11 ≠ c12 ∧ c11 ≠ c13 ∧ c11 ≠ c14) ∧
      (c11 ≠ c15 ∧ c11 ≠ c16 ∧ c11 ≠ c17 ∧ c11 ≠ c18))))) ∧
      (((((c11 ≠ c19 ∧ c11 ≠ c20 ∧ c11 ≠ c21) ∧
      (c11 ≠ c22 ∧ c11 ≠ c23 ∧ c11 ≠ c24)) ∧
      ((c11 ≠ c25 ∧ c11 ≠ c26 ∧ c11 ≠ c27) ∧
      (c11 ≠ c28 ∧ c11 ≠ c29 ∧ c12 ≠ c13 ∧ c12 ≠ c14))) ∧
      (((c12 ≠ c15 ∧ c12 ≠ c16 ∧ c12 ≠ c17) ∧
      (c12 ≠ c18 ∧ c12 ≠ c19 ∧ c12 ≠ c20 ∧ c12 ≠ c21)) ∧
      ((c12 ≠ c22 ∧ c12 ≠ c23 ∧ c12 ≠ c24) ∧
      (c12 ≠ c25 ∧ c12 ≠ c26 ∧ c12 ≠ c27 ∧ c12 ≠ c28)))) ∧
      ((((c12 ≠ c29 ∧ c13 ≠ c14 ∧ c13 ≠ c15) ∧
      (c13 ≠ c16 ∧ c13 ≠ c17 ∧ c13 ≠ c18 ∧ c13 ≠ c19)) ∧
      ((c13 ≠ c20 ∧ c13 ≠ c21 ∧ c13 ≠ c22) ∧
      (c13 ≠ c23 ∧ c13 ≠ c24 ∧ c13 ≠ c25 ∧ c13 ≠ c26))) ∧
      (((c13 ≠ c27 ∧ c13 ≠ c28 ∧ c13 ≠ c29) ∧
      (c14 ≠ c15 ∧ c14 ≠ c16 ∧ c14 ≠ c17 ∧ c14 ≠ c18)) ∧
      ((c14 ≠ c19 ∧ c14 ≠ c20 ∧ c14 ≠ c21) ∧
      (c14 ≠ c22 ∧ c14 ≠ c23 ∧ c14 ≠ c24 ∧ c14 ≠ c25)))))) ∧
      ((((((c14 ≠ c26 ∧ c14 ≠ c27 ∧ c14 ≠ c28) ∧
      (c14 ≠ c29 ∧ c15 ≠ c16 ∧ c15 ≠ c17)) ∧
      ((c15 ≠ c18 ∧ c15 ≠ c19 ∧ c15 ≠ c20) ∧
      (c15 ≠ c21 ∧ c15 ≠ c22 ∧ c15 ≠ c23 ∧ c15 ≠ c24))) ∧
      (((c15 ≠ c25 ∧ c15 ≠ c26 ∧ c15 ≠ c27) ∧
      (c15 ≠ c28 ∧ c15 ≠ c29 ∧ c16 ≠ c17 ∧ c16 ≠ c18)) ∧
      ((c16 ≠ c19 ∧ c16 ≠ c20 ∧ c16 ≠ c21) ∧
      (c16 ≠ c22 ∧ c16 ≠ c23 ∧ c16 ≠ c24 ∧ c16 ≠ c25)))) ∧
      ((((c16 ≠ c26 ∧ c16 ≠ c27 ∧ c16 ≠ c28) ∧
      (c16 ≠ c29 ∧ c17 ≠ c18 ∧ c17 ≠ c19)) ∧
      ((c17 ≠ c20 ∧ c17 ≠ c21 ∧ c17 ≠ c22) ∧
      (c17 ≠ c23 ∧ c17 ≠ c24 ∧ c17 ≠ c25 ∧ c17 ≠ c26))) ∧
      (((c17 ≠ c27 ∧ c17 ≠ c28 ∧ c17 ≠ c29) ∧
      (c18 ≠ c19 ∧ c18 ≠ c20 ∧ c18 ≠ c21 ∧ c18 ≠ c22)) ∧
      ((c18 ≠ c23 ∧ c18 ≠ c24 ∧ c18 ≠ c25) ∧
      (c18 ≠ c26 ∧ c18 ≠ c27 ∧ c18 ≠ c28 ∧ c18 ≠ c29))))) ∧
      (((((c19 ≠ c20 ∧ c19 ≠ c21 ∧ c19 ≠ c22) ∧
      (c19 ≠ c23 ∧ c19 ≠ c24 ∧ c19 ≠ c25)) ∧
      ((c19 ≠ c26 ∧ c19 ≠ c27 ∧ c19 ≠ c28) ∧
      (c19 ≠ c29 ∧ c20 ≠ c21 ∧ c20 ≠ c22 ∧ c20 ≠ c23))) ∧
      (((c20 ≠ c24 ∧ c20 ≠ c25 ∧ c20 ≠ c26) ∧
      (c20 ≠ c27 ∧ c20 ≠ c28 ∧ c20 ≠ c29 ∧ c21 ≠ c22)) ∧
      ((c21 ≠ c23 ∧ c21 ≠ c24 ∧ c21 ≠ c25) ∧
      (c21 ≠ c26 ∧ c21 ≠ c27 ∧ c21 ≠ c28 ∧ c21 ≠ c29)))) ∧
      ((((c22 ≠ c23 ∧ c22 ≠ c24 ∧ c22 ≠ c25) ∧
      (c22 ≠ c26 ∧ c22 ≠ c27 ∧ c22 ≠ c28 ∧ c22 ≠ c29)) ∧
      ((c23 ≠ c24 ∧ c23 ≠ c25 ∧ c23 ≠ c26) ∧
      (c23 ≠ c27 ∧ c23 ≠ c28 ∧ c23 ≠ c29 ∧ c24 ≠ c25))) ∧
      (((c24 ≠ c26 ∧ c24 ≠ c27 ∧ c24 ≠ c28) ∧
      (c24 ≠ c29 ∧ c25 ≠ c26 ∧ c25 ≠ c27 ∧ c25 ≠ c28)) ∧
      ((c25 ≠ c29 ∧ c26 ≠ c27 ∧ c26 ≠ c28) ∧
      (c26 ≠ c29 ∧ c27 ≠ c28 ∧ c27 ≠ c29 ∧ c28 ≠ c29)))))))))
    (h : c0 = c1) : False := by
  smt

-- a 256-step `Nat` chain: `grind` needs more than its default `liaSteps := 10000`
example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : Nat)
    (x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : Nat)
    (x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 : Nat)
    (x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 : Nat)
    (x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 : Nat)
    (x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 : Nat)
    (x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 : Nat)
    (x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 x125 x126 x127 : Nat)
    (x128 x129 x130 x131 x132 x133 x134 x135 x136 x137 x138 x139 x140 x141 x142 x143 : Nat)
    (x144 x145 x146 x147 x148 x149 x150 x151 x152 x153 x154 x155 x156 x157 x158 x159 : Nat)
    (x160 x161 x162 x163 x164 x165 x166 x167 x168 x169 x170 x171 x172 x173 x174 x175 : Nat)
    (x176 x177 x178 x179 x180 x181 x182 x183 x184 x185 x186 x187 x188 x189 x190 x191 : Nat)
    (x192 x193 x194 x195 x196 x197 x198 x199 x200 x201 x202 x203 x204 x205 x206 x207 : Nat)
    (x208 x209 x210 x211 x212 x213 x214 x215 x216 x217 x218 x219 x220 x221 x222 x223 : Nat)
    (x224 x225 x226 x227 x228 x229 x230 x231 x232 x233 x234 x235 x236 x237 x238 x239 : Nat)
    (x240 x241 x242 x243 x244 x245 x246 x247 x248 x249 x250 x251 x252 x253 x254 x255 : Nat)
    (x256 : Nat)
    (h0 : x0 < x1)
    (h1 : x2 - x1 ≥ 1)
    (h2 : x2 + 1 ≤ x3)
    (h3 : x3 < x4)
    (h4 : x5 - x4 ≥ 1)
    (h5 : x5 + 1 ≤ x6)
    (h6 : x6 < x7)
    (h7 : x8 - x7 ≥ 1)
    (h8 : x8 + 1 ≤ x9)
    (h9 : x9 < x10)
    (h10 : x11 - x10 ≥ 1)
    (h11 : x11 + 1 ≤ x12)
    (h12 : x12 < x13)
    (h13 : x14 - x13 ≥ 1)
    (h14 : x14 + 1 ≤ x15)
    (h15 : x15 < x16)
    (h16 : x17 - x16 ≥ 1)
    (h17 : x17 + 1 ≤ x18)
    (h18 : x18 < x19)
    (h19 : x20 - x19 ≥ 1)
    (h20 : x20 + 1 ≤ x21)
    (h21 : x21 < x22)
    (h22 : x23 - x22 ≥ 1)
    (h23 : x23 + 1 ≤ x24)
    (h24 : x24 < x25)
    (h25 : x26 - x25 ≥ 1)
    (h26 : x26 + 1 ≤ x27)
    (h27 : x27 < x28)
    (h28 : x29 - x28 ≥ 1)
    (h29 : x29 + 1 ≤ x30)
    (h30 : x30 < x31)
    (h31 : x32 - x31 ≥ 1)
    (h32 : x32 + 1 ≤ x33)
    (h33 : x33 < x34)
    (h34 : x35 - x34 ≥ 1)
    (h35 : x35 + 1 ≤ x36)
    (h36 : x36 < x37)
    (h37 : x38 - x37 ≥ 1)
    (h38 : x38 + 1 ≤ x39)
    (h39 : x39 < x40)
    (h40 : x41 - x40 ≥ 1)
    (h41 : x41 + 1 ≤ x42)
    (h42 : x42 < x43)
    (h43 : x44 - x43 ≥ 1)
    (h44 : x44 + 1 ≤ x45)
    (h45 : x45 < x46)
    (h46 : x47 - x46 ≥ 1)
    (h47 : x47 + 1 ≤ x48)
    (h48 : x48 < x49)
    (h49 : x50 - x49 ≥ 1)
    (h50 : x50 + 1 ≤ x51)
    (h51 : x51 < x52)
    (h52 : x53 - x52 ≥ 1)
    (h53 : x53 + 1 ≤ x54)
    (h54 : x54 < x55)
    (h55 : x56 - x55 ≥ 1)
    (h56 : x56 + 1 ≤ x57)
    (h57 : x57 < x58)
    (h58 : x59 - x58 ≥ 1)
    (h59 : x59 + 1 ≤ x60)
    (h60 : x60 < x61)
    (h61 : x62 - x61 ≥ 1)
    (h62 : x62 + 1 ≤ x63)
    (h63 : x63 < x64)
    (h64 : x65 - x64 ≥ 1)
    (h65 : x65 + 1 ≤ x66)
    (h66 : x66 < x67)
    (h67 : x68 - x67 ≥ 1)
    (h68 : x68 + 1 ≤ x69)
    (h69 : x69 < x70)
    (h70 : x71 - x70 ≥ 1)
    (h71 : x71 + 1 ≤ x72)
    (h72 : x72 < x73)
    (h73 : x74 - x73 ≥ 1)
    (h74 : x74 + 1 ≤ x75)
    (h75 : x75 < x76)
    (h76 : x77 - x76 ≥ 1)
    (h77 : x77 + 1 ≤ x78)
    (h78 : x78 < x79)
    (h79 : x80 - x79 ≥ 1)
    (h80 : x80 + 1 ≤ x81)
    (h81 : x81 < x82)
    (h82 : x83 - x82 ≥ 1)
    (h83 : x83 + 1 ≤ x84)
    (h84 : x84 < x85)
    (h85 : x86 - x85 ≥ 1)
    (h86 : x86 + 1 ≤ x87)
    (h87 : x87 < x88)
    (h88 : x89 - x88 ≥ 1)
    (h89 : x89 + 1 ≤ x90)
    (h90 : x90 < x91)
    (h91 : x92 - x91 ≥ 1)
    (h92 : x92 + 1 ≤ x93)
    (h93 : x93 < x94)
    (h94 : x95 - x94 ≥ 1)
    (h95 : x95 + 1 ≤ x96)
    (h96 : x96 < x97)
    (h97 : x98 - x97 ≥ 1)
    (h98 : x98 + 1 ≤ x99)
    (h99 : x99 < x100)
    (h100 : x101 - x100 ≥ 1)
    (h101 : x101 + 1 ≤ x102)
    (h102 : x102 < x103)
    (h103 : x104 - x103 ≥ 1)
    (h104 : x104 + 1 ≤ x105)
    (h105 : x105 < x106)
    (h106 : x107 - x106 ≥ 1)
    (h107 : x107 + 1 ≤ x108)
    (h108 : x108 < x109)
    (h109 : x110 - x109 ≥ 1)
    (h110 : x110 + 1 ≤ x111)
    (h111 : x111 < x112)
    (h112 : x113 - x112 ≥ 1)
    (h113 : x113 + 1 ≤ x114)
    (h114 : x114 < x115)
    (h115 : x116 - x115 ≥ 1)
    (h116 : x116 + 1 ≤ x117)
    (h117 : x117 < x118)
    (h118 : x119 - x118 ≥ 1)
    (h119 : x119 + 1 ≤ x120)
    (h120 : x120 < x121)
    (h121 : x122 - x121 ≥ 1)
    (h122 : x122 + 1 ≤ x123)
    (h123 : x123 < x124)
    (h124 : x125 - x124 ≥ 1)
    (h125 : x125 + 1 ≤ x126)
    (h126 : x126 < x127)
    (h127 : x128 - x127 ≥ 1)
    (h128 : x128 + 1 ≤ x129)
    (h129 : x129 < x130)
    (h130 : x131 - x130 ≥ 1)
    (h131 : x131 + 1 ≤ x132)
    (h132 : x132 < x133)
    (h133 : x134 - x133 ≥ 1)
    (h134 : x134 + 1 ≤ x135)
    (h135 : x135 < x136)
    (h136 : x137 - x136 ≥ 1)
    (h137 : x137 + 1 ≤ x138)
    (h138 : x138 < x139)
    (h139 : x140 - x139 ≥ 1)
    (h140 : x140 + 1 ≤ x141)
    (h141 : x141 < x142)
    (h142 : x143 - x142 ≥ 1)
    (h143 : x143 + 1 ≤ x144)
    (h144 : x144 < x145)
    (h145 : x146 - x145 ≥ 1)
    (h146 : x146 + 1 ≤ x147)
    (h147 : x147 < x148)
    (h148 : x149 - x148 ≥ 1)
    (h149 : x149 + 1 ≤ x150)
    (h150 : x150 < x151)
    (h151 : x152 - x151 ≥ 1)
    (h152 : x152 + 1 ≤ x153)
    (h153 : x153 < x154)
    (h154 : x155 - x154 ≥ 1)
    (h155 : x155 + 1 ≤ x156)
    (h156 : x156 < x157)
    (h157 : x158 - x157 ≥ 1)
    (h158 : x158 + 1 ≤ x159)
    (h159 : x159 < x160)
    (h160 : x161 - x160 ≥ 1)
    (h161 : x161 + 1 ≤ x162)
    (h162 : x162 < x163)
    (h163 : x164 - x163 ≥ 1)
    (h164 : x164 + 1 ≤ x165)
    (h165 : x165 < x166)
    (h166 : x167 - x166 ≥ 1)
    (h167 : x167 + 1 ≤ x168)
    (h168 : x168 < x169)
    (h169 : x170 - x169 ≥ 1)
    (h170 : x170 + 1 ≤ x171)
    (h171 : x171 < x172)
    (h172 : x173 - x172 ≥ 1)
    (h173 : x173 + 1 ≤ x174)
    (h174 : x174 < x175)
    (h175 : x176 - x175 ≥ 1)
    (h176 : x176 + 1 ≤ x177)
    (h177 : x177 < x178)
    (h178 : x179 - x178 ≥ 1)
    (h179 : x179 + 1 ≤ x180)
    (h180 : x180 < x181)
    (h181 : x182 - x181 ≥ 1)
    (h182 : x182 + 1 ≤ x183)
    (h183 : x183 < x184)
    (h184 : x185 - x184 ≥ 1)
    (h185 : x185 + 1 ≤ x186)
    (h186 : x186 < x187)
    (h187 : x188 - x187 ≥ 1)
    (h188 : x188 + 1 ≤ x189)
    (h189 : x189 < x190)
    (h190 : x191 - x190 ≥ 1)
    (h191 : x191 + 1 ≤ x192)
    (h192 : x192 < x193)
    (h193 : x194 - x193 ≥ 1)
    (h194 : x194 + 1 ≤ x195)
    (h195 : x195 < x196)
    (h196 : x197 - x196 ≥ 1)
    (h197 : x197 + 1 ≤ x198)
    (h198 : x198 < x199)
    (h199 : x200 - x199 ≥ 1)
    (h200 : x200 + 1 ≤ x201)
    (h201 : x201 < x202)
    (h202 : x203 - x202 ≥ 1)
    (h203 : x203 + 1 ≤ x204)
    (h204 : x204 < x205)
    (h205 : x206 - x205 ≥ 1)
    (h206 : x206 + 1 ≤ x207)
    (h207 : x207 < x208)
    (h208 : x209 - x208 ≥ 1)
    (h209 : x209 + 1 ≤ x210)
    (h210 : x210 < x211)
    (h211 : x212 - x211 ≥ 1)
    (h212 : x212 + 1 ≤ x213)
    (h213 : x213 < x214)
    (h214 : x215 - x214 ≥ 1)
    (h215 : x215 + 1 ≤ x216)
    (h216 : x216 < x217)
    (h217 : x218 - x217 ≥ 1)
    (h218 : x218 + 1 ≤ x219)
    (h219 : x219 < x220)
    (h220 : x221 - x220 ≥ 1)
    (h221 : x221 + 1 ≤ x222)
    (h222 : x222 < x223)
    (h223 : x224 - x223 ≥ 1)
    (h224 : x224 + 1 ≤ x225)
    (h225 : x225 < x226)
    (h226 : x227 - x226 ≥ 1)
    (h227 : x227 + 1 ≤ x228)
    (h228 : x228 < x229)
    (h229 : x230 - x229 ≥ 1)
    (h230 : x230 + 1 ≤ x231)
    (h231 : x231 < x232)
    (h232 : x233 - x232 ≥ 1)
    (h233 : x233 + 1 ≤ x234)
    (h234 : x234 < x235)
    (h235 : x236 - x235 ≥ 1)
    (h236 : x236 + 1 ≤ x237)
    (h237 : x237 < x238)
    (h238 : x239 - x238 ≥ 1)
    (h239 : x239 + 1 ≤ x240)
    (h240 : x240 < x241)
    (h241 : x242 - x241 ≥ 1)
    (h242 : x242 + 1 ≤ x243)
    (h243 : x243 < x244)
    (h244 : x245 - x244 ≥ 1)
    (h245 : x245 + 1 ≤ x246)
    (h246 : x246 < x247)
    (h247 : x248 - x247 ≥ 1)
    (h248 : x248 + 1 ≤ x249)
    (h249 : x249 < x250)
    (h250 : x251 - x250 ≥ 1)
    (h251 : x251 + 1 ≤ x252)
    (h252 : x252 < x253)
    (h253 : x254 - x253 ≥ 1)
    (h254 : x254 + 1 ≤ x255)
    (h255 : x255 < x256) :
    x256 - x0 ≥ 256 ∧ x0 < x256 := by
  smt

/-! ## Non-linear arithmetic (sign rules, `%` by a variable) -/

example {x : Int} : x * x ≥ 0 := by smt
example {x y : Int} : x = y → x * y ≥ 0 := by smt
example (a b : Int) : b < 0 → a > 0 → b * (- 2) * a * b * b * (- 3) * a * a < 0 := by smt
example (head tail n : Nat) (hn : 0 < n) (_hh : head < n) (_ht : tail < n) :
    (head + 1) % n < n ∧ (tail + n - head) % n < n := by smt
example (a m : Int) (h : 0 < m) : 0 ≤ a % m ∧ a % m < m := by smt
-- a non-linear but quantifier-free problem that cvc5 solves with `QF_ALL`, not with `QF_UFNIA`
example (a b c d : Nat) : b > 1 → d = 1 → b ≤ d + 1 → a % b = 1 → a = 2 * c → False := by smt


/-! ## z3 with quantifier-free problems (z3 does not know `QF_ALL`) -/

set_option smt.solver "z3" in
example (a b c d : Nat) : b > 1 → d = 1 → b ≤ d + 1 → a % b = 1 → a = 2 * c → False := by smt
set_option smt.solver "z3" in
example (a b : Int) (h : a < b) (f : Int → Int) (hf : f a = 3) : f a + 1 ≤ b - a + 3 := by smt

end SmgmtReconTests
