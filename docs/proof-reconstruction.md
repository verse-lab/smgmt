# Proof reconstruction from cvc5 proof certificates

`set_option smt.reconstruction "proof" | "instances" | "auto"` (default `auto`).

* `instances` — the original pipeline (README, step 5): replay the solver's quantifier
  instances in Lean and close the ground problem with `grind`.
* `proof` — ask cvc5 for a proof certificate and replay it step by step
  (`Smgmt/Proof/`). Nothing of the certificate is trusted: every step becomes a Lean term, and
  the whole proof is checked by the kernel (an auxiliary theorem, checked synchronously, so a
  rejected proof is a failure of this route, not of the declaration).
* `auto` — on a small problem (a script of at most `smt.autoInstancesFirst`, 4000 characters:
  the main suite, not Veil's goals) `instances` first (as without certificates), then `proof` on the same, cached, answer if the solver said `unsat` but that replay failed:
  `grind` replays a small answer in ~50 ms, the certificate in 0.1–0.8 s. Otherwise `proof`
  first, then `instances` (with `smt.pipeline "whole"`, master's default: the whole goal with
  the solver's skolems mapped back, then the split and normalised problems) after any failure
  of the proof route — a failed replay, the solver's `unknown`, a time-out, `sat` — as long as
  the budget lasts (the instance route reuses the solver's answers to the same queries,
  `unknown`s included: `Budget.unknowns`). The proof route always solves the whole goal; when
  the split pipeline would split it, its solver call has the whole-goal window
  (`smt.wholeSolverWindow`, as the instance route's whole-goal attempt, whose answer it then
  reuses). A replay failure that does not depend on the certificate (a hypothesis without a
  bridge, a symbol, operator or sort without a reading, too many steps; in `auto` also no
  certificate for z3's answer) ends the proof route for the call: its later phases (more facts)
  would fail the same way (`Budget.proofDeadRef`). The proof route of `auto` solves with the instance route's solver
  options (the answer is cached for that route) and asks cvc5 for the certificate in a second
  call on the unsat core: elaborating a certificate (cvc5's reconstruction of its rewrite steps)
  can make cvc5 much slower on the full problem, even `unknown` (SMT-LIB's
  `FormalParaDeclVec_007`). Its replay steps end at a third of the remaining budget, a fallback
  tactic gets at most 500 ms (a bridge tactic 1 s), and certificates of more than
  `smt.proofMaxSteps` (3000) steps are not replayed. A certificate of more than
  `smt.autoWholeFirstSteps` (700) steps is replayed only after the instance route's first attempt
  on the same answer (the whole goal with the skolems mapped back, or the split route if that does
  not apply), capped at `smt.autoWholeFirst` (400 ms): such a certificate takes 0.3 s and more,
  `grind` on the instances often 0.1 s (VCs of a private protocol benchmark).

## Why

The instance replay cannot use instances built on cvc5's own skolem constants
(`@quantifiers_skolemize …`): they have no Lean counterpart. Much of the machinery around it —
normalisation into prenex clauses, goal splitting, re-asks without quantifier rewriting, ground
checks — exists to avoid such instances. A proof certificate *defines* every skolem by the step
that introduces it (`skolemize`), so the proof route needs none of it: it runs on the unsplit,
unnormalised goal.

## Format and granularity

cvc5's native **CPC** format (`--produce-proofs --dump-proofs --proof-format-mode=cpc
--proof-print-conclusion`), at its default granularity `dsl-rewrite`:

* CPC is complete (Alethe falls back to `hole` steps for many rules), and its rules are
  documented precisely (cvc5's `proof_rule.h`, the Eunoia signature `proofs/eo/cpc/`).
* `--proof-print-conclusion` gives every step's conclusion, so a step can always be replayed by
  a generic fallback even for a rule we do not know.
* `dsl-rewrite` breaks rewriting into single applications of RARE rewrite rules (each a small
  equation, a lemma in `Smgmt/Proof/Lemmas.lean`), instead of `macro`'s trusted
  "rewrites to the normal form" steps, which would need cvc5's rewriter re-implemented.

Survey (`SMT_DUMP_DIR`, all queries of the main/xeval/smtlib/scaling/ext suites, 579 scripts,
532 `unsat` with and without proofs): the most frequent rules are `scope` (theory lemmas),
`refl`, `arith_poly_norm`, `eq_resolve`, `trans`, `cong`, `symm`, `arith_poly_norm_rel`,
`evaluate`, `nary_cong`, `process_scope`, `and_intro`, `chain_m_resolution`, `modus_ponens`,
`arith_mult_neg`, `implies_elim`, `instantiate`, followed by Boolean and arithmetic rewrite rules.

## Architecture

* `Smgmt/Proof/Cpc.lean` — parser: the proof's terms are hash-consed into a DAG (`@tN`
  definitions shared), commands (`assume`, `step`, `assume-push`, `step-pop`). Our script's
  assertions are converted into the same DAG.
* `Smgmt/Proof/Read.lean` — the **reading** `R` of a term: a Lean term at a canonical type
  fixed by the SMT sort (`Bool` ↦ `Prop`, `Int` ↦ `Int` — also for `Nat` symbols, read as
  `↑n` —, `Real` ↦ `Rat`, uninterpreted sorts ↦ their Lean types). `R(op args) = Φ R(args)` for
  a lambda `Φ` that depends only on `op` and the argument *types*: the reading commutes with
  substitution (so `instantiate` is application) and `Φ` is the motive of congruence. Uninterpreted
  symbols use the translation's key lambdas, with `decide` / `Int.toNat` for `Bool`/`Nat`
  arguments. Bound variables are locals; skolems are the locals introduced by `skolemize`;
  `@purify t` is `R(t)`; arbitrary elements (`@const`) are a local of the type or
  `Classical.ofNonempty`.
* `Smgmt/Proof/Replay.lean` — the replay:
  * **Bridges** (`bProp`, `bridgeFact`): each `assume` is matched to one of our assertions by its
    reading and proved from the Lean fact by a proof of `fact = R(translation)`, built along the
    translation's encodings (`b = true` ↦ `R(b) = True`, `Bool` operators, `Nat` arithmetic,
    comparisons and binders with guards, `↔` ↦ `=`, premises `a → b → c` ↦ `a ∧ b → c`, `if`
    instances), congruence elsewhere; a tactic only if that fails. Axioms of the encoding
    (datatype axioms, `Nat` guards) are proved by small tactics.
  * **Steps** become local definitions `hᵢ : ∀ xs, R(Fᵢ)`, generalised over the bound variables
    their proof mentions (steps below binders, used by `cong` over `∀`).
  * **Rules**: resolution (`resolution`, `chain_resolution`, `chain_m_resolution`, `factoring`,
    `reordering`) by backward unit propagation: under `¬C`, each premise's pivot literal is
    derived by one `Or.elim` chain (linear, built with de Bruijn indices directly); CNF and
    Boolean elimination rules (`and_elim`, `not_or_elim`, `cnf_*`, `implies_elim`, `*_elim1/2`,
    `not_and`, `split`, `contra`, …) by lemmas; EUF (`refl`, `symm`, `trans`, `cong`,
    `nary_cong`, `eq_resolve`, `modus_ponens`, `true/false_intro/elim`) by `congrArg`/`congr`
    on `Φ`; quantifiers: `instantiate` is application, `skolemize` is `Exists.elim` (the skolem
    is a local of the rest of the proof), `alpha_equiv` and prenex merging are `rfl`; scopes
    become lambdas, `process_scope` uncurries them; RARE rewrites by unification with lemmas
    (`rewriteLemmas`); `aci_norm` by inclusion of flattened disjunctions.
  * **Arithmetic** (`Smgmt/Proof/Arith.lean`): lemmas stated once for any ordered commutative
    ring of `grind`'s hierarchy and specialised at `Int` and `Rat` (with their own instances, so
    that a step is matched without unification through instance projections):
    `arith_poly_norm_rel` (scaled relations, the lemma chosen by the signs of the factors),
    `arith_sum_ub` (sums of bounds), `arith_mult_pos/neg`, `arith_mult_sign` (signs of
    monomials, factor by factor), the relation rewrites, integer tightening, the `div`/`mod`
    reduction axiom; `arith_poly_norm` by reflection: integer coefficients into `grind`'s
    `CommRing.Expr` (normalised by the kernel, `toPoly_k`), rational coefficients (cvc5's Farkas
    combinations) into a small linear normaliser of our own (`Smgmt/Proof/Lin.lean`, dense
    coefficient lists, `Int` casts pushed in by `simp` first); both checked beforehand by running
    the normaliser in Lean; `evaluate` by `decide`. Rare arithmetic rules (`arith_trichotomy`,
    conditional rewrites) by `omega`/`grind` on the step.
  * **Fallback**: a step whose rule has no reconstruction, or whose reconstruction does not have
    the conclusion's type, is proved by a small tactic on `R(premises) → R(conclusion)`
    (`simp` with miniscoping lemmas, `omega`, `grind`, …; `smt.proofFallback false` disables
    it, for tests). Each such step is local: it never needs the solver's search.
  * **Assembly** (`close`): the steps, `Exists.elim`s and scopes kept in a local context are
    turned into one term — nested `let`s (`have`) sharing every step, abstracted in one pass
    (pointer-cached, the readings skipped: they mention no step), so the term is linear in the
    size of the certificate. Only the commands the final step depends on are replayed (cvc5
    prints every input assertion).
  * **Kernel cost: de Bruijn depth.** The readings mention the goal's locals; the declaration
    (or the auxiliary theorem) abstracts those into de Bruijn indices, and a subterm that occurs
    under different numbers of binders cannot be shared: it is copied once per depth, by the
    abstraction and by the kernel's instantiation. Under a chain of thousands of `let`s every
    reading was copied per step (Veil's `recv2_vote_vote_input`: 86 000 nodes open, 257 000
    closed; the kernel 0.18 s on the open proof, 1.4 s on the closed one). Hence: (1)
    resolution without binders (`Or.resolve_left/right`, `not_or_intro'`, `not_not_intro`
    instead of `Or.elim` branches and `fun h => h hx`); (2) `hoistLocals`: every subterm that is
    not a proof and mentions the goal's locals but no bound variable is hash-consed into a `let`
    in front of the proof (`let r₁ := f x; let r₂ := r₁ ∨ g x; …`), so the steps refer to the
    readings by index, and each reading node is one small term at one depth; (3) our own closure
    of the auxiliary theorem (`closedConst`; `mkAuxTheorem`'s `Closure` took 3.2 s on a proof
    the kernel checks in 0.6 s). FloodSet `round2_settled` (2 300 steps): kernel and closure
    4.9 s → 0.5 s.
  * **Replay costs** fixed along the way: the bound variables of each step (to generalise it)
    are collected with a memo over the readings (`recordStep`, 0.6 s → 0.07 s on 2 300 steps);
    the miniscoping steps without a reconstruction are proved by `Meta.simp` with the
    miniscoping lemmas before any tactic is elaborated (12 ms instead of 15–30 ms each).
  * Tried and dropped: every step an auxiliary theorem (closed over the locals it uses, or with
    the other steps' results as hypotheses): each theorem re-checks the types of its
    hypotheses (the readings of its premises, or the goal's hypotheses), 4–8 s on
    `round2_settled`; the steps inlined into one DAG (no `let`s): the generalised steps'
    binders and the scopes nest the readings at many depths again.

## Limits and fallbacks

* Rules without reconstruction go to the per-step fallback; BitVec (bit-blasting), strings,
  arrays, SMT-LIB datatypes are not covered (the route fails, `auto` falls back).
* Symbols with proof arguments need a proof from the context (`findProof`).
* An empty Lean type: cvc5 assumes nonempty sorts; a proof that needs an element of an empty type
  is not replayable (correctly: the goal may be false).
* Very large arithmetic certificates (thousands of theory lemmas: if-chains, SMT-LIB's
  `DutchFlag`) are slower to replay and check than the instance replay with `grind` (~2–5 ms per
  step under load, the kernel a third of it); `auto` skips those above `smt.proofMaxSteps`.
* Tactics (fallbacks, bridges) run without error recovery and a proof containing `sorry` is
  rejected (a recovered error once left `sorryAx` in a proof, `Tests/ProofRecon.lean`); they run
  in a context without the reconstruction's proofs (a step proved from the assumption of an
  enclosing scope could not be used outside it), closed goals without its variables.

## Results (2026-11-29, load 15–30 throughout: times are indicative only)

Solved (`bench/run.py`, `auto` / `proof` / master ce1969b, i.e. `instances`):

| suite | problems | auto | proof | master |
|---|---:|---:|---:|---:|
| main hints | 61 | 59 | 58 | 58 |
| main default | 61 | 59 | 58 | 58 |
| xeval | 272 | 257 | 249 | 257 |
| smtlib | 81 | 71 | 66 | 71 |
| ext hints | 74 | 73 | 68 | 73 |
| ext registered | 74 | 73 | 56 | 73 |
| scaling | 72 | 60 | 48 | 60 |

`auto` loses nothing against master on any suite (the same failures) and gains
`hard_nonlinear` (main: the solver proves it, the instance replay fails, the certificate
replays). Main/xeval/smtlib measured with the final code (a9e6d0e), ext/scaling with ae4cc57.
`proof` alone fails
on: z3-only answers (no certificate), arrays/sets/bags of the extensions (`select`, `store`,
`@list`: not read), large if-chains (above `smt.proofMaxSteps`), some bridges.

The 20 slow Veil goals (`bench/veil-main/slow/`, 10 s budget): all 20 in every mode; total
tactic time master 62.6 s, `instances` 70.9 s, `auto` 38.3 s, `proof` 29.6 s — the certificate
avoids the instance route's normalisation and re-asks (e.g. `ReliableBroadcast recv2_init`
4.8 s → 0.6 s, `VerticalPaxos propose_complete` 5.2 s → 0.6 s). Slower: `round2_settled`
(8 s in proof mode, 2 600 steps, the kernel check of the `let` chain 3.5–4.5 s; `auto` 15 s,
its replay hits the kernel limit of its share and the instances run after), `net_crash_settled`,
`NOPaxos` (1–2 s instead of 1 s). On the small problems of the main suite, `auto` costs about
0.1–0.2 s more than master per goal (certificate elaboration and the replay).

## Speed (c8b98fc, vs master 45b6245; load 3–9, `taskset -c 0-7`, interleaved)

The 20 slow Veil goals (medians of 3 runs):
master 30.3 s, `auto` 15.6 s in total (before this work, after the merge: 47.1 s vs 33.4 s at
load ~30). `auto` is faster on 9 goals, by up to 8× (PaxosFirstOrder `decide_coherence` 8.3 s →
1.0 s, VerticalPaxos `propose_complete_choosable_decision` 3.2 s → 0.4 s, Tutorial FloodSet
3.0 s → 0.3 s), and slower on 11, by 0.03–0.6 s: on those (ReliableBroadcast `recv2_*`,
FloodSet `round2_*`, `net_crash_settled`, `start_agreement`, NOPaxos `slot_lookup`, Ivy
`vote_vote_integrity`) master's whole-goal attempt replays the instances with `grind` in
0.25–0.6 s, and the certificate (400–2300 steps) takes 0.4–1 s to replay and check. Trying the
instance route's whole-goal attempt first, capped at 600 ms (`smt.autoWholeFirst`), was worse
(21.0 s in total, slower than master on 12 goals): its failures cost the cap (and extra solver
calls) on the goals where the certificate wins. Remaining costs of the certificate route on
these goals: the miniscoping steps cvc5 does not detail (`quant-miniscope-or/and/ite`,
`exists-elim`: `simp`, 4–60 ms each, up to 0.2 s per goal), the kernel (0.07–0.3 s), hoisting
(0.03–0.2 s).

The suites: main 59/61 (master 58, `auto`
also `hard_nonlinear`), xeval 257/272 (257), smtlib 74/81 (74; at this load both solve more than
before), nothing lost; the mean overhead of `auto` on goals both solve went from +0.11 s (main) / +0.09 s (xeval) to
+0.02–0.03 s / +0.015 s, since small problems take the instance route first.

## Fixes after the full evaluation (fix1)

The full evaluation of 3f2b180 (on Veil and on a private
benchmark of distributed-protocol VCs) and its re-check against master 784573c found:

* **Routing.** `auto` gave up after the certificate route's `unknown` unless the goal was split
  (a protocol VC whose whole goal was `unknown`): now the instance route follows any failure, with
  the cached answers (`unknown`s too, `Budget.unknowns`). A replay failure that would repeat ends
  the certificate route for the call (`Budget.proofDeadRef`; it had solved the next phase's larger
  problem and failed again: 4.4 + 1.7 s, or 0.8 s, per VC).
* **Not a translation bug: the harness's name generator.** A protocol VC's ill-sorted script
  came from its goal: `st.f C T P s` under `∀ C T P`, an fvar of another context in an `Int`
  argument, already in the goal smgmt received. The benchmark's harness resets the name generator
  in every attempt and the reset leaks into the next declaration's header; smgmt advanced the caller's
  generator by the number of ids it made, so the route of the earlier calls decided which goals
  the harness corrupted later. The advance is now a fixed 2^24 (`withPrivateNGen`): that goal and
  three harness failures of its shard come through intact. (`smt.checkSorts` over main and xeval
  in proof mode: no ill-sorted script.)
* **Bridges and rules** (each formerly a tactic, the 4-s bridge tactic failing on large facts):
  premises before value binders (`a → ∀ x, b x → …`); `≥`/`>` at any type;
  `Bool`-valued `if`s; `quant-miniscope-or/and/ite` natively; the readings' `Int`/`Rat` types
  canonical (Veil's `IteratedArrow ℤ []`: "unsupported operator `-`"); the closure of the
  auxiliary theorem over locals whose types mention others through assigned metavariables
  ("declaration has free variables").
* **Speed.** Large certificates after the instance route's capped first attempt (above); the
  two routes' scripts made identical (local names without macro scopes), so that the instance
  route reuses the certificate route's answer; a reused time-out does not exhaust the budget.

Results (cores 0-7, load 2–8 from other jobs):

* The private protocol benchmark (not included): no VC that master proves is lost.
* Veil (2 repetitions): NOPaxos 35.8 s vs master 37.1 s, Synchronous_FloodSet 3.8 vs
  3.6 s, AWS 3.0 vs 2.8 s, no VC slower than master by more than 0.2 s; the 20 slow Veil goals
  8.9 s vs 21.3 s.
* Suites: main 59/61 (master 58, `hard_nonlinear` gained), xeval 257/272
  (257), smtlib 74/81 (74), nothing lost; mean overhead on goals both solve +0.007–0.013 s
  (main, xeval), −0.09 s (smtlib). Proof mode with `smt.checkSorts`: no ill-sorted script in main,
  xeval or smtlib.

## Tests

`Tests/ProofRecon.lean` (per rule family, strict: `smt.proofFallback false`, which also disables
the bridge tactic; bridges; the `sorry` regression), `Tests/ProofReconDupSteps.lean` and
`Tests/ProofReconScopeSkolem.lean` (Veil goals whose certificates repeat step ids or use skolems
inside scopes, in proof mode); fix1: `Tests/ProofReconBridge.lean`, `Tests/ProofReconTypes.lean`,
`Tests/ProofReconClosure.lean`, `Tests/ProofReconRoute.lean`, `Tests/ScriptNames.lean`,
`Tests/NameGen.lean` (the fixed advance).
