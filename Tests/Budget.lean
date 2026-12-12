import Smgmt
/-! The overall time budget `smt.budget`, and heartbeat isolation of the internal stages. -/
namespace SmgmtTests.Budget

/-! The speculative attempt on the normalised problem (`specCapMs`): 4 × the time of the original
answer, at least 4 s (Veil's `nodeDecide_agreement`: the original answer in 40 ms, the normalised
problem's in ~1.8 s, 2 s under load; with at least 2 s it failed), at most half of what is left. -/
#guard Smgmt.specCapMs 19900 40 = 4000
#guard Smgmt.specCapMs 19900 3000 = 9950
#guard Smgmt.specCapMs 6000 40 = 3000

/-! ## Time budget

The solver's time limit is cut to the budget; the failure says so. -/
/-- error: smt: time budget exhausted after -/
#guard_msgs (substring := true) in
set_option smt.budget 1 in
example (n : Nat) : (n * n) % 2 = n % 2 := by smt

/-- (`smt.budget` 1s); the solver returned `unknown` -/
#guard_msgs (substring := true) in
set_option smt.budget 1 in
example (n : Nat) : (n * n) % 2 = n % 2 := by smt

/-! cvc5 proves this at once, but `grind`'s case splits on the 16 `if`s during the replay are
exponential: the reconstruction stages are cut to the budget (instead of 10 s each). -/
/-- the solver said `unsat` (unsat core of 33 facts) — reconstruction incomplete -/
#guard_msgs (substring := true) in
set_option smt.budget 2 in
example (B : Int) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Int)
    (m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 : Int)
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
    (hb16 : x16 ≤ B) (e16 : m16 = if m15 < x16 then x16 else m15) :
    m16 ≤ B ∧ x1 ≤ m16 ∧ x16 ≤ m16 := by
  smt

/-! A `sat` answer fails at once, without waiting for the budget. -/
/-- error: smt: solver returned `sat` (the goal may be false, or more lemmas are needed) -/
#guard_msgs in
set_option smt.budget 1000 in
example (a b : Int) : a < b := by smt

/-! The wall time of a failing call stays within the budget (plus a small overhead). -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  let stx ← `(command|
    set_option smt.budget 2 in
    example (n : Nat) : (n * n) % 2 = n % 2 := by smt)
  let msgs ← modifyGet fun s => (s.messages, { s with messages := {} })
  elabCommand stx
  let dt := (← IO.monoMsNow) - t0
  modify fun s => { s with messages := msgs }
  unless dt < 3500 do throwError "smt with `smt.budget 2` took {dt}ms"

/-! ## Order of the attempts

The normalised problem is attempted first if a hypothesis or the negated goal has an existential
under a universal quantifier (a solver skolem function, whose instances cannot be replayed). -/
open Lean Elab Term Smgmt in
#eval show TermElabM Unit from do
  let check (stx : TSyntax `term) (pos expected : Bool) : TermElabM Unit := do
    let e ← instantiateMVars (← elabTerm stx none)
    unless hasExistsUnderForall e pos == expected do
      throwError "hasExistsUnderForall {e} (pos := {pos}) ≠ {expected}"
  check (← `(∀ x : Nat, ∃ y : Nat, x = y)) true true
  check (← `(∀ b : Nat, b = 0 → ∃ q : Nat, q = b)) true true
  check (← `(∃ y : Nat, ∀ x : Nat, x = y)) true false
  check (← `(¬ ∀ x : Nat, x = 0)) true false
  check (← `((∃ n : Nat, n = 0) → True)) true false
  check (← `(∀ x : Nat, (∀ y : Nat, x = y) → x = 0)) true true
  check (← `((∀ x : Nat, x = 0) ↔ True)) true false
  check (← `(∀ z : Nat, (∀ x : Nat, x = z) ↔ True)) true true
  -- goals (negated)
  check (← `(∃ r : Nat, ∀ n : Nat, n ≤ r)) false true
  check (← `(∀ x : Nat, ∃ y : Nat, x = y)) false false

/-! ## Heartbeats

The replay stages are bounded by wall-clock time; the heartbeats they consume are not charged
to the declaration. Here each `grind` replay of the 8-fold `if`-chain needs more heartbeats than
the declaration's whole limit: before, the first stage failed with "heartbeats exhausted" (the
stage had a fresh count but the declaration's limit), and with a larger limit the three replays
together made the *declaration* fail with "(deterministic) timeout at `tactic execution`". -/
set_option maxHeartbeats 1500 in
theorem cases8 (B : Int) (x1 x2 x3 x4 x5 x6 x7 x8 : Int) (m1 m2 m3 m4 m5 m6 m7 m8 : Int)
    (hb1 : x1 ≤ B) (e1 : m1 = x1)
    (hb2 : x2 ≤ B) (e2 : m2 = if m1 < x2 then x2 else m1)
    (hb3 : x3 ≤ B) (e3 : m3 = if m2 < x3 then x3 else m2)
    (hb4 : x4 ≤ B) (e4 : m4 = if m3 < x4 then x4 else m3)
    (hb5 : x5 ≤ B) (e5 : m5 = if m4 < x5 then x5 else m4)
    (hb6 : x6 ≤ B) (e6 : m6 = if m5 < x6 then x6 else m5)
    (hb7 : x7 ≤ B) (e7 : m7 = if m6 < x7 then x7 else m6)
    (hb8 : x8 ≤ B) (e8 : m8 = if m7 < x8 then x8 else m7) :
    m8 ≤ B ∧ x1 ≤ m8 ∧ x8 ≤ m8 := by
  refine ⟨?_, ?_, ?_⟩
  · smt
  · smt
  · smt

set_option maxHeartbeats 2500 in
theorem cases8' (B : Int) (x1 x2 x3 x4 x5 x6 x7 x8 : Int) (m1 m2 m3 m4 m5 m6 m7 m8 : Int)
    (hb1 : x1 ≤ B) (e1 : m1 = x1)
    (hb2 : x2 ≤ B) (e2 : m2 = if m1 < x2 then x2 else m1)
    (hb3 : x3 ≤ B) (e3 : m3 = if m2 < x3 then x3 else m2)
    (hb4 : x4 ≤ B) (e4 : m4 = if m3 < x4 then x4 else m3)
    (hb5 : x5 ≤ B) (e5 : m5 = if m4 < x5 then x5 else m4)
    (hb6 : x6 ≤ B) (e6 : m6 = if m5 < x6 then x6 else m5)
    (hb7 : x7 ≤ B) (e7 : m7 = if m6 < x7 then x7 else m6)
    (hb8 : x8 ≤ B) (e8 : m8 = if m7 < x8 then x8 else m7) :
    m8 ≤ B ∧ x1 ≤ m8 ∧ x8 ≤ m8 := by
  refine ⟨?_, ?_, ?_⟩
  · smt
  · smt
  · smt

end SmgmtTests.Budget
