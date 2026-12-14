import Smgmt
/-! The examples of README.md (kept compiling). -/

-- lists, arithmetic, hypotheses
example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smt

-- your own definitions and lemmas
def double (n : Nat) : Nat := 2 * n
theorem double_pos (n : Nat) (h : 0 < n) : 0 < double n := by unfold double; omega
example (a : Nat) (h : 0 < a) : 1 < double a + 1 := by smt [double]
example (a : Nat) (h : 0 < a) : 0 < double a := by smt only [double_pos]

-- an unknown type and functions on it become an abstract sort and uninterpreted functions
example (α : Type) (f : α → α) (a b : α) (h : a = b) (hf : ∀ x, f (f x) = x) :
    f (f a) = b := by smt

-- a counterexample, checked by the kernel
/--
error: smt: the goal is false: kernel-checked counterexample
  a := 3
  b := 0
-/
#guard_msgs in
example (a b : Int) (h : a > 2) : a < b := by smt

-- register a lemma for every later call
structure Account where
  balance : Int
def deposit (acc : Account) (x : Int) : Account := ⟨acc.balance + x⟩
@[smt] theorem deposit_balance (acc : Account) (x : Int) :
    (deposit acc x).balance = acc.balance + x := rfl
example (acc : Account) (x : Int) (hx : 0 < x) :
    acc.balance < (deposit acc x).balance := by smt
