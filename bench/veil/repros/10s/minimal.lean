import Smgmt
/-! Minimal repros of the main classes of ours' failures in the full Veil run with a 10 s solver
limit (snapshot 66b3a8c). Run from the project root:
`lake env lean bench/veil/repros/10s/minimal.lean`. All of them fail at 66b3a8c (with or without
Veil's cvc5 options); lean-smt proves the Veil VCs they are reduced from.

(A) unused bound variable (class `recon-noinst`, 19 VCs: Ivy_Blockchain *_safety_0, Ivy_NOPaxos,
    Distributed_ReliableBroadcast *_once / *_sent). cvc5's rewriter drops a bound variable that
    does not occur in the body and reports the instances under the rewritten quantifier (fewer
    variables, no `:qid` of ours): `(instantiations (forall ((x!17 node) (x!18 node) (x!19 block)
    (x!20 time)) …) (N1 N2 B T))` for our 8-variable `H11_a`. `reconstruct` skips tuples whose
    size differs from the fact's binders (`if tup.size != tys.size then continue`, silently), so
    nothing is replayed; `grind only` cannot E-match it either (no pattern covers `T2`).
    Veil's invariants `∀ N1 N2 B T TR N T2 T1, c₁ ∧ c₂ ∧ c₃` become exactly this after
    normalisation splits the conjunction (each clause uses only some binders).
    Without `T2` it is proved.
(B) a Prop-`if` in the goal with a quantified branch (Veil's WP of `if ∃ …`; NOPaxos
    handle_slot_lookup_*, Distributed node_recv2_*): cvc5 refutes it with *no* instantiation
    at all (the quantified branch and the invariant are the same atom after its rewriting);
    normalisation stops at the `ite` ("cannot normalise … keeping hng"), grind does not close it.
-/

set_option smt.solverArgs "--finite-model-find --nl-ext-tplanes --enum-inst-interleave --cegqi-midpoint --simplification=none"
open Classical

-- (A) fails; the same without the unused `T2` is proved
example (node time : Type) [Nonempty node] [Nonempty time]
    (honest : node → Bool) (conf : node → time → Bool) (a b : node) (t : time)
    (hinv : ∀ (N1 N2 : node) (T T2 : time), honest N1 = true ∧ honest N2 = true → conf N1 T = conf N2 T) :
    honest a = true → honest b = true → conf a t = conf b t := by
  smt

-- (A, Veil shape) a conjunction of clauses over a shared binder list
example (node time : Type) [Nonempty node] [Nonempty time]
    (honest : node → Bool) (conf : node → time → Bool) (lead : node → time → Bool) (a b : node) (t : time)
    (hinv : (∀ (N1 N2 : node) (T T2 : time), honest N1 = true ∧ honest N2 = true → conf N1 T = conf N2 T) ∧
            (∀ (N : node) (T : time), lead N T = true → honest N = true)) :
    honest a = true ∧ honest b = true → conf a t = conf b t := by
  smt

-- (B)
example (node value : Type) [Nonempty node] [Nonempty value]
    (byz : node → Bool) (echoed : node → value → Bool) (voted : node → value → Bool) (self : node)
    (hinv : ∀ (N : node) (V1 V2 : value), byz N = false → echoed N V1 = true → echoed N V2 = true → V1 = V2) :
    if ∃ w, voted self w = true then True
    else ∀ (N : node) (V1 V2 : value), byz N = false ∧ echoed N V1 = true ∧ echoed N V2 = true → V1 = V2 := by
  smt
