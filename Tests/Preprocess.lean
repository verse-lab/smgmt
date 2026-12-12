import Smgmt
/-! Veil failure classes of the full 10 s run, Veil-free.

* R1: a propositional `if` with quantified branches in the goal (Veil's weakest precondition of
  `if ∃ …`): the goal is split (`splitGoal`, `Smgmt/Preprocess.lean`).
* R2: a bound variable that does not occur in a clause: cvc5 drops it and reports shorter
  instances. `clausify` instantiates it with an arbitrary element before translation.
* invariants as conjunctions of quantified clauses: split into prenex clauses (`clausify`), so the
  solver's instances map back and the first, ground replay succeeds.
* R3: `--finite-model-find` (in `smt.solverArgs`) times out where cvc5 without it answers at once:
  the solver is asked again without it.
-/

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"
set_option linter.unusedVariables false

-- R1 with a classical `Decidable` instance that is not available as an instance where the tactic
-- runs (Veil's goals: `open Classical` in the specification only)
example (node value : Type) [Nonempty node] [Nonempty value]
    (byz : node → Bool) (echoed : node → value → Bool) (voted : node → value → Bool) (self : node)
    (hinv : ∀ (N : node) (V1 V2 : value), byz N = false → echoed N V1 = true → echoed N V2 = true → V1 = V2) :
    @ite Prop (∃ w, voted self w = true) (Classical.propDecidable _) True
      (∀ (N : node) (V1 V2 : value), byz N = false ∧ echoed N V1 = true ∧ echoed N V2 = true → V1 = V2) := by
  smt

open Classical

-- R2: the unused `T2`
example (node time : Type) [Nonempty node] [Nonempty time]
    (honest : node → Bool) (conf : node → time → Bool) (a b : node) (t : time)
    (hinv : ∀ (N1 N2 : node) (T _T2 : time), honest N1 = true ∧ honest N2 = true → conf N1 T = conf N2 T) :
    honest a = true → honest b = true → conf a t = conf b t := by
  smt

-- R2, Veil shape: a conjunction of clauses over a shared binder list
example (node time : Type) [Nonempty node] [Nonempty time]
    (honest : node → Bool) (conf : node → time → Bool) (lead : node → time → Bool) (a b : node) (t : time)
    (hinv : ∀ (N1 N2 : node) (T _T2 : time), (honest N1 = true ∧ honest N2 = true → conf N1 T = conf N2 T) ∧
            (lead N1 T = true → honest N1 = true)) :
    honest a = true ∧ honest b = true → conf a t = conf b t := by
  smt

-- R1
example (node value : Type) [Nonempty node] [Nonempty value]
    (byz : node → Bool) (echoed : node → value → Bool) (voted : node → value → Bool) (self : node)
    (hinv : ∀ (N : node) (V1 V2 : value), byz N = false → echoed N V1 = true → echoed N V2 = true → V1 = V2) :
    if ∃ w, voted self w = true then True
    else ∀ (N : node) (V1 V2 : value), byz N = false ∧ echoed N V1 = true ∧ echoed N V2 = true → V1 = V2 := by
  smt

-- R1, nested `if`s whose branches are quantified (NOPaxos shape)
example (seq value : Type) [Nonempty seq] [Nonempty value] (le : seq → seq → Prop)
    (log : seq → value → Bool) (m len : seq)
    (hinv : ∀ (I : seq) (V1 V2 : value), log I V1 = true ∧ log I V2 = true → V1 = V2) :
    if le m len then
      if ∃ v, log m v = true then
        ∀ v, log m v = true → ∀ k, le len k →
          if m = k then ∀ I V1 V2, log I V1 = true ∧ log I V2 = true → V1 = V2
          else ∀ I V1 V2, log I V1 = true ∧ log I V2 = true → V1 = V2
      else ∀ I V1 V2, log I V1 = true ∧ log I V2 = true → V1 = V2
    else ∀ k, le len k → ∀ I V1 V2, log I V1 = true ∧ log I V2 = true → V1 = V2 := by
  smt

-- a hypothesis with a propositional `if`, `¬∃` and an existential premise
example (node : Type) [Nonempty node] (p q r : node → Prop) (c : Prop) (a : node)
    (h : if c then ∀ x, p x → q x else ¬∃ x, p x)
    (h2 : (∃ x, q x) → ∀ y, r y) (ha : p a) : r a := by
  smt

-- invariant clauses: prenex after splitting, so the first (ground) replay succeeds
example (node : Type) (le : node → node → Prop) (leader : node → Bool) (n m : node)
    (hinv : (∀ a b, leader a = true → leader b = true → a = b) ∧
      (∀ a, leader a = true → ∀ b, le b a ∧ (le a b → a = b)))
    (h : leader n = true) : le m n := by
  smt

-- the other goals are kept
example (x : Int) (h : 0 < x) : 0 ≤ x ∧ x ≠ 0 := by
  constructor
  smt
  smt

-- R3 (Veil Ivy_ReliableBroadcast echo_delivered_requires_vote_quorum): finite model finding times
-- out (10 s); without it, cvc5 answers in 0.02 s
example
  (nodeset : Type) [nodeset_dec_eq : DecidableEq nodeset] (address : Type)
  [address_dec_eq : DecidableEq address] (round : Type) [round_dec_eq : DecidableEq round]
  (value : Type) [value_dec_eq : DecidableEq value] (n originator : address) (r : round) (v : value)
  (st_initial_msg : address → address → round → value → Bool)
  (st_echo_msg st_vote_msg : address → address → address → round → value → Bool)
  (st_sent : address → round → Bool)
  (st_echoed st_voted st_delivered : address → address → round → value → Bool) :
True →
    ∀ [instNonempty_1 : Nonempty nodeset] [instNonempty_2 : Nonempty address]
      [instNonempty_3 : Nonempty round] [instNonempty : Nonempty value]
      (nodeset_inhabited : nodeset) (address_inhabited : address) (round_inhabited : round)
      (value_inhabited : value) (nset_is_byz : address → Bool)
      (nset_member : address → nodeset → Bool)
      (nset_is_empty nset_greater_than_third nset_supermajority : nodeset → Prop),
      (∀ (s1 s2 : nodeset),
          nset_supermajority s1 →
            nset_supermajority s2 →
              ∃ (a : address),
                nset_member a s1 = Bool.true ∧
                  nset_member a s2 = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
        (∀ (s : nodeset),
            nset_greater_than_third s →
              ∃ (a : address), nset_member a s = Bool.true ∧ ¬nset_is_byz a = Bool.true) →
          (∀ (s : nodeset), nset_supermajority s → nset_greater_than_third s) →
            (∀ (s : nodeset), nset_greater_than_third s → ¬nset_is_empty s) →
              ((∀ (src dst : address) (r : round) (v : value),
                    ¬nset_is_byz src = Bool.true ∧
                        ¬nset_is_byz dst = Bool.true ∧ st_voted dst src r v = Bool.true →
                      st_sent src r = Bool.true ∧
                        ∀ (dst : address), st_initial_msg src dst r v = Bool.true) ∧
                  (∀ (src dst : address) (r : round) (v : value),
                      ¬nset_is_byz src = Bool.true ∧
                          ¬nset_is_byz dst = Bool.true ∧ st_delivered dst src r v = Bool.true →
                        st_sent src r = Bool.true ∧
                          ∀ (dst : address), st_initial_msg src dst r v = Bool.true) ∧
                    (∀ (src dst₁ dst₂ : address) (r : round) (v₁ v₂ : value),
                        ¬nset_is_byz dst₁ = Bool.true ∧
                            ¬nset_is_byz dst₂ = Bool.true ∧
                              st_delivered dst₁ src r v₁ = Bool.true ∧
                                st_delivered dst₂ src r v₂ = Bool.true →
                          v₁ = v₂) ∧
                      (∀ (src : address) (r : round),
                          ¬nset_is_byz src = Bool.true →
                            (st_sent src r = Bool.true ↔
                              ∃ (v : value),
                                ∀ (dst : address), st_initial_msg src dst r v = Bool.true)) ∧
                        (∀ (n dst originator : address) (r : round) (v : value),
                            ¬nset_is_byz n = Bool.true →
                              (st_echoed n originator r v = Bool.true ↔
                                st_echo_msg n dst originator r v = Bool.true)) ∧
                          (∀ (n originator : address) (r : round) (v : value),
                              ¬nset_is_byz n = Bool.true →
                                st_echoed n originator r v = Bool.true →
                                  st_initial_msg originator n r v = Bool.true) ∧
                            (∀ (n dst originator : address) (r : round) (v : value),
                                ¬nset_is_byz n = Bool.true →
                                  (st_voted n originator r v = Bool.true ↔
                                    st_vote_msg n dst originator r v = Bool.true)) ∧
                              (∀ (n originator : address) (r : round) (v : value),
                                  ¬nset_is_byz n = Bool.true →
                                    st_voted n originator r v = Bool.true →
                                      (∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_echo_msg src n originator r v = Bool.true) ∨
                                        ∃ (q : nodeset),
                                          nset_greater_than_third q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_vote_msg src n originator r v = Bool.true) ∧
                                (∀ (n originator : address) (r : round) (v : value),
                                    ¬nset_is_byz n = Bool.true →
                                      st_delivered n originator r v = Bool.true →
                                        ∃ (q : nodeset),
                                          nset_supermajority q ∧
                                            ∀ (src : address),
                                              nset_member src q = Bool.true →
                                                st_vote_msg src n originator r v = Bool.true) ∧
                                  (∀ (src dst : address) (r : round) (v : value),
                                      ¬nset_is_byz src = Bool.true →
                                        ((∀ (dst : address),
                                            st_initial_msg src dst r v = Bool.true) ↔
                                          st_initial_msg src dst r v = Bool.true)) ∧
                                    (∀ (src dst₁ dst₂ : address) (r : round) (v₁ v₂ : value),
                                        ¬nset_is_byz src = Bool.true →
                                          st_initial_msg src dst₁ r v₁ = Bool.true ∧
                                              st_initial_msg src dst₂ r v₂ = Bool.true →
                                            v₁ = v₂) ∧
                                      (∀ (src originator dst₁ dst₂ : address) (r : round)
                                          (v₁ v₂ : value),
                                          ¬nset_is_byz src = Bool.true →
                                            st_echo_msg src dst₁ originator r v₁ = Bool.true ∧
                                                st_echo_msg src dst₂ originator r v₂ = Bool.true →
                                              v₁ = v₂) ∧
                                        ∀ (src originator dst₁ dst₂ : address) (r : round)
                                          (v₁ v₂ : value),
                                          ¬nset_is_byz src = Bool.true →
                                            st_vote_msg src dst₁ originator r v₁ = Bool.true ∧
                                                st_vote_msg src dst₂ originator r v₂ = Bool.true →
                                              v₁ = v₂) →
                st_initial_msg originator n r v = Bool.true →
                  (∀ (V : value), ¬st_echoed n originator r V = Bool.true) →
                    ∀ (n_1 originator_1 : address) (r_1 : round) (v_1 : value),
                      ¬nset_is_byz n_1 = Bool.true →
                        st_delivered n_1 originator_1 r_1 v_1 = Bool.true →
                          ∃ (q : nodeset),
                            nset_supermajority q ∧
                              ∀ (src : address),
                                nset_member src q = Bool.true →
                                  st_vote_msg src n_1 originator_1 r_1 v_1 = Bool.true
 := by
  intros
  smt

-- R4: finite model finding's cardinality terms in an instance (Veil AWS_AWSFixed: cvc5 reports
-- `(_ fmf.combined_card 4)` as an instance element) are solver-internal: never written back into
-- the ground check's query (which cvc5 rejects) nor replayed
open Smgmt in
#guard isSolverInternal "fmf.combined_card" && isSolverInternal "@quantifiers_skolemize_3" &&
  !isSolverInternal "@ground_term_4" && hasSolverSymbol (.list [.atom "_", .atom "fmf.card", .atom "U", .atom "2"])
