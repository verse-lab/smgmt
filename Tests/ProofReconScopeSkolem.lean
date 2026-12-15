import Smgmt.Core
/-! Proof reconstruction (`smt.reconstruction "proof"`) on the Veil goal `Ivy_ReliableBroadcast__vote_vote_integrity_1_WP` (bench/veil-main/slow): a skolem introduced inside a scope (its skolemize premise is the scope's assumption) and used outside of it: skolems are Classical.epsilon terms, global. -/
namespace SmgmtTests.ProofReconScopeSkolem

def andN : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: ps => p ∧ andN ps

def distinctPairs {α : Type u} (xs : List α) : List Prop :=
  List.flatten <| Prod.snd <| xs.foldr (init := ([], [])) fun x (ys, acc) =>
    (x :: ys, ys.map (fun y => x ≠ y) :: acc)

def distinctN {α : Type u} (xs : List α) : Prop :=
  andN (distinctPairs xs)


-- Introduce binders until the local context has `n` (non-auxiliary) declarations: the dumped
-- goal was closed over Veil's local context of that size, the rest of it is the goal proper.
open Lean Elab Tactic Meta in
elab "veil_intro2 " n:num : tactic => do
  let g ← getMainGoal
  let have_ := (← g.getDecl).lctx.foldl (fun k d => if d.isImplementationDetail then k else k + 1) 0
  let (_, g) ← g.introNP (n.getNat - have_)
  replaceMainGoal [g]

set_option linter.unusedVariables false
open Classical
set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"
-- cvc5 only, with a generous limit: the test is about cvc5's proof certificate, and under load z3
-- could win the race (no certificate), making the outcome depend on the machine's load
set_option smt.portfolio false
set_option smt.timeout 60
set_option smt.reconstruction "proof"
set_option smt.reconstructTimeout 10000


theorem vote_vote_integrity_1_WP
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
                ((∃ (q : nodeset),
                      nset_supermajority q ∧
                        ∀ (src : address),
                          nset_member src q = Bool.true →
                            st_echo_msg src n originator r v = Bool.true) ∨
                    ∃ (q : nodeset),
                      nset_greater_than_third q ∧
                        ∀ (src : address),
                          nset_member src q = Bool.true →
                            st_vote_msg src n originator r v = Bool.true) →
                  (∀ (V : value), ¬st_voted n originator r V = Bool.true) →
                    ∀ (src dst : address) (r_1 : round) (v_1 : value),
                      ¬nset_is_byz src = Bool.true ∧
                          ¬nset_is_byz dst = Bool.true ∧
                            (¬(n = dst ∧ originator = src ∧ r = r_1 ∧ v = v_1) →
                              st_voted dst src r_1 v_1 = Bool.true) →
                        st_sent src r_1 = Bool.true ∧
                          ∀ (dst : address), st_initial_msg src dst r_1 v_1 = Bool.true
 := by
  veil_intro2 45
  smgmt


end SmgmtTests.ProofReconScopeSkolem
