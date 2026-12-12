import Smgmt
/-! Constants of other libraries recognised by name (`Smgmt/Foreign.lean`): lean-smt's
`distinctN`, with which Veil states the distinctness of an enumeration's elements
(`distinct : distinctN [s₁, s₂, s₃]`). It was sent as an uninterpreted predicate
over a `List` sort, so the solver said `unknown` (257 VCs of a private protocol benchmark). Now the
solver gets the proved fact `distinctN [a, b, c] ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c` (definitional).

lean-smt's definitions are copied here (in the root namespace, as in lean-smt): the library
itself does not depend on lean-smt. -/

set_option linter.unusedVariables false

def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)

namespace SmgmtTests.Foreign

-- 1. a hypothesis (as in a Veil VC)
theorem hyp (T : Type) (L C S : T) (hd : distinctN [L, C, S]) (conn : Nat → T) (h : conn 0 = C) :
    conn 0 ≠ L := by smt

-- 2. Veil's form: a field of the enumeration's class
class StateEnum (T : Type) where
  LISTEN : T
  CLOSED : T
  SYN_SENT : T
  distinct : distinctN [LISTEN, CLOSED, SYN_SENT]

theorem cls (T : Type) [E : StateEnum T] (conn : Nat → T) (h : conn 0 = E.CLOSED) :
    conn 0 ≠ E.SYN_SENT := by
  have := E.distinct
  smt

-- 3. longer lists, a pair far apart; one and two elements
theorem long (T : Type) (a b c d e f : T) (hd : distinctN [a, b, c, d, e, f]) (x : T)
    (h1 : x = b) (h2 : x = f) : False := by smt

theorem two (a b : Int) (hd : distinctN [a, b]) : a - b ≠ 0 := by smt

theorem one (T : Type) (a b : T) (hd : distinctN [a]) (h : a ≠ b) : b ≠ a := by smt

-- 4. under a quantifier (not ground: the fact is `∀ x, distinctN [x, c, d] ↔ …`)
theorem quant (T : Type) (c d : T) (p : T → Prop) (h : ∀ x, distinctN [x, c, d] → p x) (a : T)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) : p a := by smt

-- 5. in the goal
theorem goal (T : Type) (a b c : T) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : distinctN [a, b, c] := by
  smt

end SmgmtTests.Foreign

/-- A constant of the same name with another definition: its unfolding is not definitional, so it
stays uninterpreted (the goal is false). -/
def Smt.distinctN {α : Type u} (_ : List α) : Prop := True

namespace SmgmtTests.Foreign

set_option smt.timeout 1 in
theorem otherDef (T : Type) (a b : T) (hd : Smt.distinctN [a, b]) : True := by
  fail_if_success have : a ≠ b := by smt
  trivial

end SmgmtTests.Foreign
