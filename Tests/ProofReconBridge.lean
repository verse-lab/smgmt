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

/-! `Bool` `decide` with an instance other than the synthesised one: `decide_lift` got the
synthesised instance (`mkAppM`), so the bridge's type did not match the term, and the kernel
rejected the proof ("application type mismatch `Eq.trans (bool_eq_prop …) (congr … bor_lift …)`").
Veil's Synchronous_FloodSet `advanceRound_same_seen_if_synced` (WP and TR, proof route): its goal
has `@decide (∃ … ∨ ∃ …) (Classical.propDecidable _)`, and Veil calls `open Classical in smgmt`,
under which the synthesised instance is `instDecidableOr …`. Without
`open Classical`, a decidable proposition: `instDecidableEqInt` instead of the term's instance. -/
namespace ProofReconBridgeDecide
example (x y : Int) (h : x = y) : @decide (x = y) (Classical.propDecidable _) = true := by smt
example (p q : Int → Bool) (b c : Bool) (a : Int) (h : b = c) (hp : p a = q a) :
    (b && @decide ((∃ m, p m = true) ∨ p a = true) (Classical.propDecidable _)) =
    (c && @decide ((∃ m, p m = true) ∨ q a = true) (Classical.propDecidable _)) := by
  open Classical in smt

-- the goal of FloodSet's `advanceRound_same_seen_if_synced_1_WP` as Veil gives it to smgmt (its
-- state fields are locals there, `st.seen`; Veil's `CanonicalField [] Nat` is `Nat`)
@[reducible] def IteratedArrow (codomain : Type) : List Type → Type
  | [] => codomain
  | t :: ts => t → IteratedArrow codomain ts
abbrev CanonicalField (FieldDomain : List Type) (FieldCodomain : Type) : Type :=
  IteratedArrow FieldCodomain FieldDomain
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none" in
example : ∀ (node : Type) [DecidableEq node] (value : Type)
  [DecidableEq value]
  (th_t st_round st_crashCount : Nat) (st_initialValue : node → value)
  (st_seen : node → value → Bool) (st_alive : node → Bool) (st_decision : node → value → Bool)
  (st_crashedInThisRound : node → Bool),
  True →
    ∀ (x : node → node → Bool) [Nonempty node] [Nonempty value]
      (_ : node) (_ : value) (val_ord_le : value → value → Prop),
      (∀ (x : value), val_ord_le x x) →
        (∀ (x y z : value), val_ord_le x y → val_ord_le y z → val_ord_le x z) →
          (∀ (x y : value), val_ord_le x y → val_ord_le y x → @Eq value x y) →
            (∀ (x y : value), Or (val_ord_le x y) (val_ord_le y x)) →
              And
                  (∀ (n1 n2 : node) (v1 v2 : value),
                    And (@Eq Bool (st_decision n1 v1) Bool.true)
                        (@Eq Bool (st_decision n2 v2) Bool.true) →
                      @Eq value v1 v2)
                  (And
                    (∀ (n : node) (v : value),
                      @Eq Bool (st_decision n v) Bool.true →
                        @Exists node fun (m : node) => @Eq value (st_initialValue m) v)
                    (And
                      (∀ (n : node) (v : value),
                        @Eq Bool (st_decision n v) Bool.true → @Eq Bool (st_seen n v) Bool.true)
                      (And
                        (∀ (n : node),
                          @Eq Bool (st_crashedInThisRound n) Bool.true →
                            Not (@Eq Bool (st_alive n) Bool.true))
                        (And
                          (∀ (n : node) (v : value),
                            @Eq Bool (st_seen n v) Bool.true →
                              @Exists node fun (m : node) => @Eq value (st_initialValue m) v)
                          (And
                            (∀ (n : node) (v : value),
                              @Eq Bool (st_decision n v) Bool.true →
                                @Eq Bool (st_alive n) Bool.true)
                            (And (@LE.le Nat instLENat st_crashCount th_t)
                              (And
                                (∀ (n : node) (v : value),
                                  @Eq Bool (st_decision n v) Bool.true →
                                    @Eq Nat st_round
                                      (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) th_t
                                        (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))
                                (And
                                  (∀ (n : node) (v : value),
                                    @Eq Bool (st_decision n v) Bool.true →
                                      ∀ (w : value),
                                        @Eq Bool (st_seen n w) Bool.true → val_ord_le v w)
                                  (And
                                    (@LT.lt Nat instLTNat st_crashCount st_round →
                                      ∀ (n1 n2 : node) (v : value),
                                        And (@Eq Bool (st_alive n1) Bool.true)
                                            (@Eq Bool (st_alive n2) Bool.true) →
                                          @Eq Bool (st_seen n1 v) (st_seen n2 v))
                                    (And
                                      (∀ (n m : node) (v : value),
                                        And (@LT.lt Nat instLTNat st_crashCount st_round)
                                            (And (@Eq Bool (st_crashedInThisRound n) Bool.true)
                                              (@Eq Bool (st_alive m) Bool.true)) →
                                          @Eq Bool (st_seen n v) (st_seen m v))
                                      (∀ (n m : node) (v : value),
                                        And (@Eq Nat st_crashCount st_round)
                                            (And (@Eq Bool (st_crashedInThisRound n) Bool.true)
                                              (@Eq Bool (st_alive m) Bool.true)) →
                                          @Eq Bool (st_seen n v) (st_seen m v)))))))))))) →
                @LT.lt Nat instLTNat st_round
                    (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) th_t
                      (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) →
                  @LT.lt Nat instLTNat st_crashCount
                      (@HAdd.hAdd Nat (CanonicalField (@List.nil Type) Nat) Nat
                        (@instHAdd Nat instAddNat) st_round
                        (@OfNat.ofNat (CanonicalField (@List.nil Type) Nat) (nat_lit 1)
                          (instOfNatNat (nat_lit 1)))) →
                    ∀ (n1 n2 : node) (v : value),
                      And (@Eq Bool (st_alive n1) Bool.true) (@Eq Bool (st_alive n2) Bool.true) →
                        @Eq Bool
                          ((st_seen n1 v).or
                            ((st_alive n1).and
                              (@Decidable.decide
                                (Or
                                  (@Exists node fun (m : node) =>
                                    And (@Eq Bool (st_alive m) Bool.true)
                                      (@Eq Bool (st_seen m v) Bool.true))
                                  (@Exists node fun (d : node) =>
                                    And (@Eq Bool (st_crashedInThisRound d) Bool.true)
                                      (And (@Eq Bool (x d n1) Bool.true)
                                        (@Eq Bool (st_seen d v) Bool.true))))
                                (Classical.propDecidable
                                  (Or
                                    (@Exists node fun (m : node) =>
                                      And (@Eq Bool (st_alive m) Bool.true)
                                        (@Eq Bool (st_seen m v) Bool.true))
                                    (@Exists node fun (d : node) =>
                                      And (@Eq Bool (st_crashedInThisRound d) Bool.true)
                                        (And (@Eq Bool (x d n1) Bool.true)
                                          (@Eq Bool (st_seen d v) Bool.true))))))))
                          ((st_seen n2 v).or
                            ((st_alive n2).and
                              (@Decidable.decide
                                (Or
                                  (@Exists node fun (m : node) =>
                                    And (@Eq Bool (st_alive m) Bool.true)
                                      (@Eq Bool (st_seen m v) Bool.true))
                                  (@Exists node fun (d : node) =>
                                    And (@Eq Bool (st_crashedInThisRound d) Bool.true)
                                      (And (@Eq Bool (x d n2) Bool.true)
                                        (@Eq Bool (st_seen d v) Bool.true))))
                                (Classical.propDecidable
                                  (Or
                                    (@Exists node fun (m : node) =>
                                      And (@Eq Bool (st_alive m) Bool.true)
                                        (@Eq Bool (st_seen m v) Bool.true))
                                    (@Exists node fun (d : node) =>
                                      And (@Eq Bool (st_crashedInThisRound d) Bool.true)
                                        (And (@Eq Bool (x d n2) Bool.true)
                                          (@Eq Bool (st_seen d v) Bool.true))))))))
 := by
  intros; open Classical in smt
end ProofReconBridgeDecide
