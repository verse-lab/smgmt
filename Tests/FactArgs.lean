import Smgmt
/-!
# Fact arguments that are not proofs

`smt [t]` takes proofs. A local identifier that is not a proof (`x : Nat`, a proposition
`p : Prop`, a predicate, a type) is rejected like any other non-proof term, with smgmt's message;
before, the identifier branch of `elabFactArgs` skipped the check, and the local reached the
solver as an assertion ("Expected term with sort Bool").
-/

/--
error: smt: expected a proof, got a term of type
  Nat
-/
#guard_msgs in
example (x : Nat) (h : x = 3) : x = 3 := by smt [x]

/--
error: smt: expected a proof, got a term of type
  Nat
-/
#guard_msgs in
example (x : Nat) (h : x = 3) : x = 3 := by smt only [x]

/--
error: smt: expected a proof, got a term of type
  Bool
-/
#guard_msgs in
example (b : Bool) (h : b = true) : b = true := by smt [b]

/--
error: smt: expected a proof, got a term of type
  Bool
-/
#guard_msgs in
example (b : Bool) (h : b = true) : b = true := by smt only [b]

-- (a proposition is not a proof of it)
/--
error: smt: expected a proof, got a term of type
  Prop
-/
#guard_msgs in
example (p : Prop) (h : p) : p := by smt [p]

/--
error: smt: expected a proof, got a term of type
  Prop
-/
#guard_msgs in
example (p : Prop) (h : p) : p := by smt only [p]

/--
error: smt: expected a proof, got a term of type
  Nat → Prop
-/
#guard_msgs in
example (P : Nat → Prop) (h : P 0) : P 0 := by smt [P]

/--
error: smt: expected a proof, got a term of type
  Type
-/
#guard_msgs in
example (α : Type) (a : α) (h : a = a) : a = a := by smt [α]

/--
error: smt: expected a proof, got a term of type
  Fin n
-/
#guard_msgs in
example (n : Nat) (i : Fin n) (h : i.val < n) : i.val < n := by smt [i]

/--
error: smt: expected a proof, got a term of type
  Fin n
-/
#guard_msgs in
example (n : Nat) (i : Fin n) (h : i.val < n) : i.val < n := by smt only [i]

-- the controls: a local proof is a fact
example (x : Nat) (h : x = 3) : x = 3 := by smt [h]
example (x : Nat) (h : x = 3) : x = 3 := by smt only [h]
-- (a non-identifier term that is not a proof: the same message as before)
/--
error: smt: expected a proof, got a term of type
  Nat
-/
#guard_msgs in
example (x : Nat) (h : x = 3) : x = 3 := by smt [x + 1]
