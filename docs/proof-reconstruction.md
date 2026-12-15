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
  `smt.proofMaxSteps` (8000; counted before the certificate is read) steps are not replayed, and
  one of more than `smt.autoProofMaxSteps` (3000) only if the instance route, with the whole
  budget, fails on the same answer. A certificate of more than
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
    their proof mentions (steps below binders, used by `cong` over `∀`), except the *pinned* ones:
    a bound variable is one local for all its occurrences, so a step cannot be generalised over a
    variable that the type of another local of its proof mentions — the assumption of a scope
    with the variable free (cvc5 proves `∀ x, ¬∀ y, y = f x` by a scope assuming `∀ y, y = f x`
    under the binder of `x`), a skolem fact of such a formula, a step depending on them
    (`recordStep`, `pinOf`; the enclosing scope's step is generalised over it). Before, the
    `instantiate` step `fun x' => hA (f x' - 1)` got the type `∀ x', f x' - 1 = f x'` while
    `hA : ∀ y, y = f x` (the kernel: "let-declaration type mismatch"): every goal refuted by
    cvc5's variable elimination in a nested quantifier, `∀ x y, f x = y`, `∀ x y, f x < y`
    (`Tests/ProofReconPinned.lean`).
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
  SMT-LIB datatypes are not covered (the route fails, `auto` falls back). Sets and arrays only
  as the target of a theory's `op` templates or a handler's `@[smt_reading]`s (below), and
  only the steps that hold for the user's operations.
* Symbols with proof arguments need a proof from the context (`findProof`), or else, under a
  binder, an element of their type in the goal's context (`elementOf`) for the reading's `dite`.
* An empty Lean type: cvc5 assumes nonempty sorts; a proof that needs an element of an empty type
  is not replayable (correctly: the goal may be false).
* Very large arithmetic certificates (thousands of theory lemmas: if-chains, SMT-LIB's
  `DutchFlag`) are slower to replay and check than the instance replay with `grind` (~2–5 ms per
  step under load, the kernel a third of it, more on deep sums); `auto` replays the instances first
  above `smt.autoProofMaxSteps` and skips certificates above `smt.proofMaxSteps`.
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

## Fixes after the route comparison

* **A bridge with the wrong instance (kernel rejection).** `decide_lift` was applied by `mkAppM`,
  which synthesises the `Decidable` instance instead of taking the term's: under Veil's
  `open Classical in smgmt` the instance of `decide (∃ … ∨ ∃ …)` became `instDecidableOr …` while
  the goal has `Classical.propDecidable _`, and the bridge's type no longer matched the goal (the
  bridges are not type-checked before the kernel): FloodSet `advanceRound_same_seen_if_synced`.
  The bridge now uses the term's instance (`beq_lift` likewise its `BEq` instance).
* **`auto`'s capped first attempt overran its cap, and a too-large certificate was rejected
  late.** `scale_unroll_256`: the instance route's capped whole-goal attempt (400 ms) ran `grind`
  for 5.6 s — a replay confirmed by the ground check is "not speculative" and `unspeculative`
  lifted the cap —, then the certificate (9 581 steps) was read and rejected by
  `smt.proofMaxSteps`, then the instance route ran out of the 20-s budget. The cap of that attempt
  is now firm (`Budget.capped (firm := true)`, kept by `unspeculative`), and the steps a replay
  would process are counted by a scan of the certificate's lines (`certificateSteps`, the same
  `reachableCmds` as the replay) before it is read: above `smt.proofMaxSteps` the certificate is
  rejected at once, and `auto` goes to the instance route without the capped attempt (14 s).
* **The dependency scan of `step-pop` was quadratic.** Which locals go into a scope's lambda was
  decided by scanning every local after the scope's assumption, per scope (each with a fresh
  traversal of its type and value, and the list of `Exists.elim`s per local); cvc5 nests scopes,
  so the same locals were scanned by every enclosing scope: `scale_unroll_64` (1 828 steps) 35 s of
  scope scan in a 41-s replay, 86 771 locals scanned. Now `scopeDeps` looks at each local once,
  when the next scope closes: the open scopes it depends on (`sdeps`, from its own locals and the
  `∃` proof of an `Exists.elim` pair), and per scope the locals that depend on it (`members`); a
  scope's own step gets its locals from those of the steps inside it, without a pass over its
  value. 2 703 locals scanned, the scan 0.67 s (`LocalContext.erase` drops trailing empty slots,
  so new locals may reuse the slots of erased ones: `eraseLocals` lowers the start of the next
  scan). `Tests/ProofReconScale.lean` checks the count (at most 3 per step).
* **Symbols with proof arguments** (`xs[i]'h`, `l.getLast h`, `⟨n, h⟩`; xeval's grind tests
  `append_issue`, `canon_bug`, `list`, `list3`, `list_erase`, `subtype_forall_defeq`). The
  reading of such an application without a proof at hand (under a binder) is
  `if h : P then f … h else d`; the default `d` needed an instance `Nonempty α`, which an
  arbitrary `α` lacks ("no element of α"). Now any element in the goal's context will do
  (`elementOf`): a local, an instance, or a closed term of the goal of that type (the goal's own
  `l.getLast h` or `⟨n, hn⟩`; the proofs are irrelevant). The bridges of such terms: the proof
  argument's type as the function expects it (`hn : 1 ≤ n` is a proof of `0 < n`), congruence
  of an application with proof arguments by its `mkCongrSimp?` theorem (the proofs cast), `∃ h :
  P, Q h` translated as `P ∧ Q'` (`exists_prop_and_eq`), a `dite` whose condition occurs only in
  proofs, read as an `ite` (`dite_ite_lift`), and a lemma whose body mentions its premise as a
  proof argument (`List.getElem_cons`: the premise's local had leaked into the bridge, "the proof
  mentions a local of the reconstruction"). All six goals are replayed without fallback tactics
  (`Tests/ProofReconProofArgs.lean`).
* **Larger certificates.** With the linear scope scan the replay is linear in the certificate;
  what grows faster is the kernel's check (and hoisting, assembly) of arithmetic certificates
  over deep sums. Proof route with no step limit (`lake lean`, load 4–8 from other jobs; total /
  replay s, of which kernel s): `heap_32` 3 600 steps 1.3 / 1.0 / 0.2, `chain_64` 3 610 3.4 / 3.2 /
  1.7, `frame_32` 4 019 1.8 / 1.3 / 0.3, `DutchFlag` 4 330 1.9 / 1.3 / 0.2, `append_64` 4 369
  10.9 / 7.6 / 4.1, `cases_8` 4 823 1.2 / 1.1 / 0.2, `unroll_128` 4 859 16.7 / 15.1 / 9.2,
  `chain_128` 7 074 15.2 / 14.8 / 6.5, `heap_64` 7 152 3.9 / 2.7 / 0.5, `frame_64` 7 987
  6.7 / 4.9 / 0.8, `quant_256` 8 183 3.3 / 2.1 / 0.4, `unroll_256` 9 595 72.8 / 65.5 / 23.9,
  `chain_256` 13 850 75.5 / 74.2 / 29.6; the instance route 0.2–3.8 s on all of them but
  `unroll_256` (9.6 s) and `DutchFlag` (2.9 s). `smt.proofMaxSteps` is now 8 000 (the forced
  `proof` route solves these up to `quant_256`), and `auto` replays a certificate of more than
  `smt.autoProofMaxSteps` (3 000) steps only if the instance route fails on the same answer
  (`evalSmtCore`'s deferred path, as for small problems): a large certificate is rarely faster.

* **Bridges through `@[smt_inline]` equations.** `theoryApp?` translates `iabs x` as the
  right-hand side of its inline equation (an `if`), and records the equation
  (`TransState.usedInlines`), but the bridges only knew congruence: "cannot bridge goal:
  ¬iabs (x + y) ≤ … to ¬(if x + y < 0 then …) ≤ …" (`ext_h_abs_1/2/3`, registered mode). `bInline`
  (in `bTerm` and `bProp`, before congruence) rewrites an application whose head differs from the
  reading's by one of the used equations (`=` or `↔`, `propext`) and bridges the right-hand side;
  the bridges' context (`BCtx`) now carries the equations with the `Nat` guards. `ext_h_abs_1/2`
  proved in proof mode; `ext_h_abs_3` gets past the bridge and fails at an `arith_poly_norm_rel`
  step (`(x ≥ -1 * x + 1) = (↑x ≥ 1 / 2)`, a mixed `Int`/`Rat` relation: not a bridge).

* **Bridges through definitions unfolded to expose a `∀`.** Hypotheses and given facts whose
  type is a `Prop`-valued definition are also translated unfolded (`unfoldPiHead`, `Tactic.lean`:
  `h : IsPerm xs ys` as `∀ a, cnt a xs = cnt a ys`), with the same proof `h`, whose type is the
  folded one: "cannot bridge H1_h: IsPerm xs ys to ∀ (a!0 : Int), ↑(cnt a!0 xs) = ↑(cnt a!0 ys)"
  (`ext_bag_2/3`, hints and registered). `bProp` unfolds the fact the same way (`unfoldPiHead`)
  when the reading is a `∀` and the fact is an application, and bridges the unfolding (the
  equation's type is the folded one up to δ, checked by the kernel). `ext_bag_2/3` proved in proof
  mode, both modes.

* **Bridges with proof arguments in the bench goals.** xeval `gt_15700_L18` (`headPos xs h`'s
  equation lemma, the premise `h` used in the body) and the four bridges of `ext_index_5` that took
  the bridge tactic (`(a.set i v hi)[j]` read with `Int.toNat ↑i` and `if`s: `Array.set a` is
  dependent, `congr` failed on the changed proof arguments; the bridge time 330–350 ms, 0.58 s
  under load) are bridged natively (premise proofs substituted, `mkCongrSimp?`
  congruence): `ext_index_5`'s bridges 5 ms, no tactic. Regression tests for these goals in
  `Tests/ProofReconBridgeDefs.lean`.
* **`arith_poly_norm_rel` between an `Int` relation and its `Rat` form.** With `Real` scaling
  factors and `Int` sides, CPC wraps the difference in `to_real`: `-1/2 * ↑(2 * x - 1) = -1 * (↑x -
  1/2) ⊢ (2 * x ≥ 1) = (↑x ≥ 1/2)`. The scaled-relation lemmas did not unify with the `Int` side,
  pushing all casts in (`simp`) broke the shape, and the fallback tactics failed (also with a 30-s
  limit). Moreover `decideProof?` could not prove the sign of a `Rat` constant such as `-(1/2) < 0`
  (`Rat`'s order does not evaluate in `whnf`), so no `Rat` lemma with a fractional factor
  applied. Now (`polyNormRelCast?`) an `Int` side is moved to `Rat` by `Arith.cast_rel_*`, the
  premise's `cx * ↑(x₁ - x₂)` rewritten into `cx * (↑x₁ - ↑x₂)` (`Arith.mul_cast_sub`), and the
  `Rat` lemmas applied; a `Rat` comparison of constants is evaluated by `ratValue?` (no longer
  through a cast of `Int` division, which rounds) and proved by `decide` checked by the kernel. xeval
  `gt_ground_pat_issue_L42`, ext `ext_h_abs_3` (hints), `ext_hof_4` (hints and registered) now
  replay with no fallback.
* **`arith_mult_abs_comparison` had no reconstruction.** `|t₁| ◇₁ |s₁|, …, |tₙ| ◇ₙ |sₙ| ⊢
  |t₁ ⋯ tₙ| ◇ |s₁ ⋯ sₙ|` (`|x|` read `if x < 0 then -x else x`; each premise `|tᵢ| > |sᵢ|`, or
  `|tᵢ| = |sᵢ| ∧ tᵢ ≠ 0` for `>`, `|tᵢ| = |sᵢ|` for `=`) went to the fallback tactics, which failed
  on the products' `if`s (ext `ext_nonlin_2`, xeval `gt_11515_L43`; `ext_bits_2` passed by
  `grind`). Now `absComparison?` chains one factor at a time with the lemmas `Arith.abs_cmp_*`
  (`|P| > |Q|` and `|t| > |s|`, or `|t| = |s| ∧ t ≠ 0` (or `s ≠ 0`), give `|P t| > |Q s|`;
  `=` with `=`; stated once for an ordered ring with any `Decidable` instances, specialised at
  `Int` and `Rat`), the products left-nested as the reading of `*`. `ext_nonlin_2` (hints and
  registered), `gt_11515_L43` and `ext_bits_2` replay with no fallback.
* **The theories of sets and arrays had no reading.** `phiFor` (`Read.lean`) knew uninterpreted
  symbols, constructor indices and the built-in operators only, so a certificate with the SMT
  operators that an `smt_theory`'s `op` templates produce failed at once ("unsupported operator
  `@list` at [Int]", `set.inter`, `set.subset`, `set.member` at `[Int, MSet Int]`, `store`/`select`
  at `[Mem, Int, Int]`): ext-registered `ext_h_set_1–4`, `ext_h_store_1–3`. Now the templates are
  readings too (`Theory.lean`: `readingOfTemplate`, `TheoryState.readings`, from a bare symbol
  `"select"`, `"(op $i …)"`, `"(as set.empty $sort)"`): `(select m i)` reads as `Mem.rd m i`, the
  other parameters (types, instances) by unification with the argument types (`instReading`, so
  `Φ` still depends only on the operator and the argument types). cvc5's own set operators are
  derived from the user's (`theoryBody`): `set.singleton x` as `insert x ∅`, the n-ary
  `(set.insert (@list x₁ …) S)` as nested insertions; the extensionality skolems
  `@sets_deq_diff A B` / `@array_deq_diff A B` as `ε x, ¬ mem x A = mem x B`. The theory steps
  (`sets-union-member`, `sets-insert-elim`, `sets-subset-elim`, `array-read-over-write`,
  `arrays_read_over_write`, `array-store-overwrite`, …: `theoryRule?`) are proved definitionally
  or by `Meta.simp` (`theoryStep`; first with basic logic, then with the default simp set) with
  the theory's `replay` rules, `@[smt_replay]` lemmas, the step's premises (`¬a = b` both ways),
  AC of `∨`/`∧`, and extensionality: an equation `A = B` of a type that unfolds to `α → β`, whose
  membership / read unfolds to application, becomes `∀ x, mem x A = mem x B` (`ext_eq_of`, the
  extensionality by `funext`, type-checked: `theoryExt?`); `sets_ext`/`arrays_ext` by
  `deq_diff_ne` (`extStep`). A type without such extensionality gets no rewrite, and a step that
  needs it fails (correctly: it may be false for that type). The bridges got a last resort
  (`bUnfold`): one δ-step of a non-recursive predicate of the fact (not an instance or class
  method) that the translation unfolded: `MSet.Sub t u` ↦ `∀ y, mem y t → mem y u`
  (`ext_h_set_3`), and also the bag benchmark's `IsPerm xs ys` ↦ `∀ a, ↑(cnt a xs) = ↑(cnt a ys)`
  (`ext_bag_2/3`, "cannot bridge" before). Ext-registered in proof mode: 56 → 65 of 74 with this
  change, ext-hints 68 → 70, nothing lost.
* **Programmatic handlers: `@[smt_reading]` and `@[smt_bridge]`.** A handler's output
  (`bench/ExtHandlers.lean`: `Std.HashMap K V` ↦ `(Array K (Option V))`, `insert` ↦ `store m k
  (some v)`, `erase` ↦ `store m k none`, `m[k]?` ↦ `select`) cannot be inverted from the handler,
  so the certificate's `store` at `[Std.HashMap Int Int, Int, Option Int]` had no reading
  (`ext_h_hashmap_1–3`). A handler now declares the readings of the operators it produces,
  `@[smt_reading "store"] def readStore (m) (k) : Option V → HashMap K V | some v => m.insert k v
  | none => m.erase k` (bridged by unfolding: `bUnfold` unfolds a reading on the reading's side,
  and `theoryStep` unfolds them before its `simp`), and equations for encodings that are not
  definitional, `@[smt_bridge] (m.contains k = true) = ¬ readSelect m k = none` (`bLemma`, tried
  first in `bProp`). `ext_h_hashmap_1/2` replay; `ext_h_hashmap_3` does not: its certificate uses
  `array-store-overwrite`, `(m.insert a x).erase a = m.erase a`, which is false for `Std.HashMap`
  as a structure (no extensionality; the instance route proves the goal).

## Tests

`Tests/ProofRecon.lean` (per rule family, strict: `smt.proofFallback false`, which also disables
the bridge tactic; bridges; the `sorry` regression), `Tests/ProofReconDupSteps.lean` and
`Tests/ProofReconScopeSkolem.lean` (Veil goals whose certificates repeat step ids or use skolems
inside scopes, in proof mode); fix1: `Tests/ProofReconBridge.lean`, `Tests/ProofReconTypes.lean`,
`Tests/ProofReconClosure.lean`, `Tests/ProofReconRoute.lean`, `Tests/ScriptNames.lean`,
`Tests/NameGen.lean` (the fixed advance); after the route comparison: `Tests/ProofReconBridge.lean`
(`ProofReconBridgeDecide`), `Tests/ProofReconRoute.lean` (`ProofReconRouteSteps`, the firm cap;
`ProofReconRouteAutoMax`), `Tests/ProofReconScale.lean`, `Tests/ProofReconProofArgs.lean`,
`Tests/ProofReconBridgeDefs.lean` (bridges through the translation's unfoldings),
`Tests/ProofReconArith.lean` (arithmetic rules), `Tests/ProofReconTheories.lean` (sets, arrays, a `Std.HashMap` handler's readings),
`Tests/ProofReconPinned.lean` (steps under a scope whose assumption has a bound variable free).
