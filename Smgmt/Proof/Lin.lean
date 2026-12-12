module

@[expose] public section
/-!
# Linear identities over `Rat` by reflection

cvc5's linear arithmetic certificates (`arith_poly_norm` of Farkas combinations) have rational
coefficients, which `grind`'s ring normaliser (`Lean.Grind.CommRing`, integer coefficients) does
not take. Here a linear expression with rational constants and scalar multiples is normalised into
a dense coefficient list; `eq_of_toL` proves `a = b` when the normal form of `a - b` is zero, a
check the kernel evaluates (`Rat` arithmetic on literals).
-/
namespace Smgmt.Proof.Lin

inductive E where
  | num (q : Rat)
  | var (i : Nat)
  | add (a b : E)
  | sub (a b : E)
  | neg (a : E)
  /-- multiplication by a constant (either side) -/
  | smul (q : Rat) (a : E)
  deriving Inhabited

def get (ctx : List Rat) (i : Nat) : Rat := ctx.getD i 0

def E.denote (ctx : List Rat) : E → Rat
  | .num q => q
  | .var i => get ctx i
  | .add a b => a.denote ctx + b.denote ctx
  | .sub a b => a.denote ctx - b.denote ctx
  | .neg a => -a.denote ctx
  | .smul q a => q * a.denote ctx

def addL : List Rat → List Rat → List Rat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addL xs ys

def smulL (q : Rat) (xs : List Rat) : List Rat := xs.map (q * ·)

def unitL : Nat → List Rat
  | 0 => [1]
  | n + 1 => 0 :: unitL n

/-- `Σ cᵢ xᵢ` -/
def dotL : List Rat → List Rat → Rat
  | [], _ => 0
  | c :: cs, ctx => c * ctx.headD 0 + dotL cs ctx.tail

structure L where
  c : Rat
  cs : List Rat

def L.denote (ctx : List Rat) (l : L) : Rat := l.c + dotL l.cs ctx

def E.toL : E → L
  | .num q => ⟨q, []⟩
  | .var i => ⟨0, unitL i⟩
  | .add a b => ⟨a.toL.c + b.toL.c, addL a.toL.cs b.toL.cs⟩
  | .sub a b => ⟨a.toL.c - b.toL.c, addL a.toL.cs (smulL (-1) b.toL.cs)⟩
  | .neg a => ⟨-a.toL.c, smulL (-1) a.toL.cs⟩
  | .smul q a => ⟨q * a.toL.c, smulL q a.toL.cs⟩

def L.isZero (l : L) : Bool := l.c == 0 && l.cs.all (· == 0)

theorem dotL_addL (xs ys ctx : List Rat) : dotL (addL xs ys) ctx = dotL xs ctx + dotL ys ctx := by
  induction xs generalizing ys ctx with
  | nil => simp [addL, dotL]; grind
  | cons x xs ih =>
    cases ys with
    | nil => simp [addL, dotL]; grind
    | cons y ys => simp only [addL, dotL, ih]; grind

theorem dotL_smulL (q : Rat) (xs ctx : List Rat) : dotL (smulL q xs) ctx = q * dotL xs ctx := by
  induction xs generalizing ctx with
  | nil => simp [smulL, dotL]
  | cons x xs ih => simp only [smulL, List.map, dotL] at *; rw [ih]; grind

theorem dotL_unitL (i : Nat) (ctx : List Rat) : dotL (unitL i) ctx = get ctx i := by
  induction i generalizing ctx with
  | zero => cases ctx <;> simp [unitL, dotL, get] <;> grind
  | succ n ih =>
    cases ctx with
    | nil => have := ih []; simp only [unitL, dotL, get] at *; grind
    | cons x xs => have := ih xs; simp only [unitL, dotL, get] at *; grind

theorem denote_toL (ctx : List Rat) (e : E) : e.denote ctx = e.toL.denote ctx := by
  induction e with
  | num q => simp [E.denote, E.toL, L.denote, dotL]; grind
  | var i => simp [E.denote, E.toL, L.denote, dotL_unitL]; grind
  | add a b iha ihb =>
    simp only [E.denote, E.toL, L.denote, dotL_addL] at *; rw [iha, ihb]; grind
  | sub a b iha ihb =>
    simp only [E.denote, E.toL, L.denote, dotL_addL, dotL_smulL] at *; rw [iha, ihb]; grind
  | neg a ih => simp only [E.denote, E.toL, L.denote, dotL_smulL] at *; rw [ih]; grind
  | smul q a ih => simp only [E.denote, E.toL, L.denote, dotL_smulL] at *; rw [ih]; grind

theorem dotL_zero (cs ctx : List Rat) (h : cs.all (· == 0) = true) : dotL cs ctx = 0 := by
  induction cs generalizing ctx with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [dotL, h.1, ih _ h.2]; grind

theorem eq_of_toL (ctx : List Rat) (a b : E) (h : (E.sub a b).toL.isZero = true) :
    a.denote ctx = b.denote ctx := by
  have e := denote_toL ctx (.sub a b)
  simp only [L.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp only [L.denote, h.1, dotL_zero _ _ h.2, E.denote] at e
  grind

end Smgmt.Proof.Lin
