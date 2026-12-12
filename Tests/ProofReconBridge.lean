import Smgmt
/-! Proof route: hypotheses with premises before value binders (`a → ∀ x, b x → …`, translated
prenexed, `∀ x, a ∧ b x → …`), and cvc5's miniscoping rewrite `quant-miniscope-or`, each replayed
without tactics (`smt.proofFallback false`).

A protocol's VCs: on smgmt 3f2b180 the bridge of such a hypothesis failed ("cannot bridge H…",
after a 4-s tactic attempt, once per phase), and the `quant-miniscope-or` steps had no
reconstruction (`simp` fallback); `auto` then went on to the instance route, 7.8–8.6 s per goal
instead of master's 1.3–2.5 s. -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

-- the bridge: `¬b = true → ∀ e, h e = true → ∀ l, … → ∀ i, ¬…` (the VCs' hypothesis)
example (b : Bool) (h t : Int → Bool) (v s : Int → Int) (f : Int → Int → Int) (c n : Int)
    (H : ¬b = true → ∀ e : Int, h e = true → ∀ l : Int,
        0 ≤ l ∧ l ≤ c ∧ ¬t (f e l) = true ∧ v (f e l) = e →
        ∀ i : Int, ¬(1 ≤ i ∧ i ≤ n ∧ s i = e))
    (hb : b = false) (he : h 3 = true) (hl : 0 ≤ c) (ht : t (f 3 0) = false) (hv : v (f 3 0) = 3)
    (hn : 1 ≤ n) (hs : s 1 = 3) : False := by smt

-- a premise between two value binders, and a `Nat` binder after a premise
example (p : Prop) (q : Int → Int → Prop) (hp : p) (H : ∀ x : Int, p → ∀ y : Int, q x y)
    (hq : ¬q 1 2) : False := by smt
example (p : Prop) (q : Nat → Prop) (hp : p) (H : p → ∀ n : Nat, q n) (hq : ¬q 3) : False := by smt

-- `quant-miniscope-or`: `(∀ e, p ∨ q e) = (p ∨ ∀ e, q e)`
example (b : Bool) (h : Int → Bool) (H : ¬b = true → ∀ e : Int, h e = true) (hb : b = false)
    (he : h 3 = false) : False := by smt
example (b : Bool) (h : Int → Bool) (H : b = true → ∀ e : Int, h e = true) (hb : b = true)
    (he : h 3 = false) : False := by smt
example (p : Prop) (h : Int → Bool) (H : ¬p → ∀ e : Int, h e = true) (hb : ¬p)
    (he : h 3 = false) : False := by smt
-- variables split between disjuncts: `(∀ x y, P x ∨ Q y) = ((∀ x, P x) ∨ ∀ y, Q y)`
example (P Q : Int → Prop) (H : ∀ x y : Int, P x ∨ Q y) (hp : ¬P 1) (hq : ¬Q 2) : False := by smt
-- (`quant-miniscope-and` is reconstructed alike; the certificates of `∀ x, P x ∧ Q x` here do not
-- depend on its steps)

/-! `a ≥ b` / `a > b` at any type, read as `b ≤ a` / `b < a` (a protocol VC:
the goal `(if b = true then {…} else {…}).f ≥ 0 ∧ …`; on 5a68e2f bridged only by the
tactic, which ran into its 4-s limit on the full goal before the instance route proved it).
With `smt.proofFallback false` the bridges get no tactic either. -/
namespace ProofReconBridge
structure Mf where
  a : Int
  b : Int
example (c : Bool) (m : Mf) (x : Int) (hx : x ≥ 0) (hm : m.a ≥ 0) :
    (if c = true then { a := x, b := m.b : Mf } else m).a ≥ 0 := by smt
example (c : Bool) (x y : Int) (hx : x ≥ 0) (hy : y > 0) : (if c = true then x else y) ≥ 0 := by smt
example (x : Int) (h : ∀ y : Int, y > x → y ≥ 1) : x + 1 ≥ 1 := by smt
end ProofReconBridge

/-! `quant-miniscope-ite`: `(∀ x, if c then P x else Q x) = (if c then ∀ x, P x else ∀ x, Q x)`
(the fallback `simp` on 5a68e2f, ~80 ms a step: Veil's NOPaxos `handle_slot_lookup_*`; without
clausification, which splits such an `if`), and a `Bool`-valued `if` under `= true` (bridged by
the tactic on 5a68e2f). -/
set_option smt.clausify false in
example (c : Prop) [Decidable c] (P Q : Int → Prop) (H : ∀ x, if c then P x else Q x) (hc : c)
    (hp : ¬P 3) : False := by smt
example (c : Bool) (P Q : Int → Bool) (H : ∀ x, (if c = true then P x else Q x) = true)
    (hc : c = true) (hp : P 3 = false) : False := by smt
