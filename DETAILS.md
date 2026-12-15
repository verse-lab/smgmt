# smgmt — design and reference

The full reference: options, the reconstruction pipeline, the extension API, benchmarks and their
history. For installing and using smgmt, start with [README.md](README.md).

Toolchain: **`leanprover/lean4:v4.35.0`** on this branch (`v4.35.0`, a port of master, which is on
`leanprover/lean4:v4.37.0-rc1`; see *v4.35 differences* below). Solvers: `cvc5` (default; 1.3.2) and `z3` (4.13.3), found
on `PATH` (looked up once per process: spawning by a bare name costs Lean ~1 ms per `PATH` entry)
or through `SMT_CVC5_PATH` / `SMT_Z3_PATH`.

```lean
import Smgmt

example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smt
example ... := by smt [foo, bar, myDef]   -- extra lemmas / definitions (equations) / terms
example ... := by smt only [foo]          -- hypotheses + exactly these lemmas
```

The tactic is also called `smgmt` (same syntax and options; `by smgmt [foo]`). With lean-smt in
the same project (e.g. through Veil), see *Using it next to lean-smt* below: `import Smgmt.Core`.

Options: `set_option smt.solver "z3"`, `smt.timeout` (s, default 10), `smt.fastTimeout` (ms, first
attempt; 0 disables it), `smt.monoRounds`, `smt.dump "file.smt2"`, `smt.maxInstances`,
`smt.reconstructTimeout` (ms per `grind` stage), `smt.grindLimits` (grind's search limits during
reconstruction), `smt.ematchFallback` (false: only the ground stage), `smt.normalize` (default
true: normalise hypotheses with nested quantifiers, see step 0), `smt.normalizeFirst` (default
false; true: with an `∃` under a `∀`, the normalised attempt comes first, see step 0),
`smt.specReplayWindow` (ms, default 1000: the replay steps of the speculative attempt on the
normalised problem, see step 0), `smt.budget` (s, overall time
budget of one call, default 0 = 2 × `smt.timeout`, see *Time budget*),
`smt.pipeline` (default `whole`: the whole goal first, its answer replayed with the solver's
skolems mapped back; `split`: the split and normalised problems only, as before; see step 0),
`smt.mapSkolems` (default true: map cvc5's quantifier skolems and nested instances back, step 5),
`smt.wholeReplayWindow` (ms, default 2000: the replay steps of the whole-goal attempt),
`smt.wholeSolverWindow` (ms, default 1000: the solver on the whole goal, if the split pipeline
splits it; 0: `smt.timeout`),
`smt.wholeFallback` (default true; false: no fallback after the whole goal, for measuring),
`smt.clausify` (default true: split hypotheses into clauses and the goal at propositional `if`s,
see step 0), `smt.matchEqns` (default true: `match` equations as facts, step 3),
`smt.checkSorts` (sort-check the script before sending it, step 3), `smt.solverArgs` (extra solver
command-line options, e.g. `"--finite-model-find"`; options that make the solver print to
standard output before its answer, such as `--print-success` or `--verbosity`, are not supported:
the error shows what it printed), traces `trace.smgmt`,
`trace.smgmt.script`, `trace.smgmt.reconstruct`, `trace.smgmt.normalize`, and `trace.smgmt.profile` (time per step: fact
collection and monomorphisation, translation, solver, mapping instances back, each `grind` stage;
with the environment variable `SMT_PROFILE_LOG=<file>`, also appended to that file as one JSON
line per call, e.g. from Veil's asynchronous dischargers, whose traces are not shown).
`smt.portfolio` (default true: race z3 with cvc5, see step 4), `smt.portfolioDelay` (ms, default
200), `smt.portfolioReplay` (default `auto`).
`smt.counterexample` (default true), `smt.counterexampleTimeout` (ms, default 5000),
`smt.counterexampleNative` (default false): the counterexample of a `sat` answer, see
*Counterexamples*.
`smt.solverMemory` (MB per solver process, default 4096, 0 = none; a race runs up to three, four with Veil's `--enum-inst-interleave`):
the solvers are started through `setpriv --pdeathsig KILL` (they die with the Lean process, e.g.
when a harness or the editor kills it) and `prlimit --as=<limit> --core=1` (address space limit,
no core dumps; z3 also gets `-memory:`), when installed (util-linux). Running out of memory counts
as `unknown`. A solver is killed and reaped before the call returns: at its time limit, as the
loser of a race, when the tactic throws, and when the elaboration is cancelled (the editor
re-elaborating; `Tests/Processes.lean`).
`smt.trust` (default false; **debugging only, unsound**, warns on every use): close the goal with
the axiom `Smgmt.smtTrusted` as soon as the solver says `unsat`, without reconstruction;
the goal is then not split (step 0: the split is for the replay).

## v4.35 differences

This branch exists so that projects pinned to Lean/Mathlib v4.35.0 (e.g. Veil main)
can `require smgmt` (`require smgmt from git "…/smgmt" @ "v4.35.0"`); development continues on
master (v4.37.0-rc1). The library code compiles on v4.35 unchanged apart from these points, all
caused by v4.35's `grind` (used for proof reconstruction):

* **`smt.grindLimits`**: v4.35's `grind` has no `branches` limit (the total number of case-split
  branches); its `splits` is still the maximal number of case splits *per branch* (default 9,
  deprecated and ignored on v4.37). The default is `(splits := 100000) (liaSteps := 1000000)
  (instances := 20000) (gen := 32)` instead of master's `(branches := 100000) …`: as on master,
  `smt.reconstructTimeout`/`smt.budget` bound the replay, not grind's search limits. (With the
  default `splits := 9`, `Tests/Budget.lean` and `Tests/Reconstruct.lean`'s if-chains fail.)
* **Numerals `OfNat.ofNat (OfNat.ofNat n)`** (what an explicit `OfNat.ofNat 0` elaborates to, e.g. in
  Veil's goals): v4.35's `grind` treats them and the standard `0` (which the replayed instances
  use) as distinct values, and "proves" `False` from `x = OfNat.ofNat 0`, `x = 0` with a proof the
  kernel rejects (`eq_false_of_decide`). The goal and hypotheses are normalised to standard
  numerals first (`normNumerals`, in `zetaGoal`; definitional). Tests: `Tests/Translate.lean`;
  `Tests/PurifySeq.lean` (a Veil goal) failed without it.
* **Heterogeneous arithmetic** (`@HAdd.hAdd Nat Foo Foo`, …; uninterpreted for the solver): v4.35's
  `grind` treats `n + f` as `Nat` addition and produces kernel-rejected proofs (`RArray.leaf
  (n + f)`), even for `h : n + f = f ⊢ n + f = f`. When the replayed problem has such closed
  subterms, the reconstruction stages first run on the goal with them generalised to fresh
  variables (then, if that fails, on the goal as it is). Test: `Tests/Translate.lean`.
* **`smt.groundCheckProofInstances`** (only on this branch, default true): when the instances of
  cvc5's proof (`smt.proofInstances`) are all replayable, master skips the ground check and
  replays them all; here they still go through the ground check (one ground solver call, ~30 ms),
  and only those in its unsat core are replayed. v4.35's `grind` is several times slower than
  v4.37's on the extra instances: on Veil's SCP `receive_accept_commit_intertwined_safe`
  (`Tests/ProofInstancesGround.lean`), `grind +splitImp` on the proof's 57 instances needs 10.9 s on
  v4.35 (3.8 s on v4.37) and is cut at `smt.reconstructTimeout`; the ground check's 56 replay in
  1.4 s. `Tests/ProofInstances.lean` and `Tests/WholeSplit.lean`, which test the skip, turn it off.
* **Kernel errors of `grind` proofs** surface at the user's declaration (`(kernel) application
  type mismatch`, at 1:1 if in an auxiliary lemma), not inside our tactic: `grind`'s proof goes
  into an auxiliary lemma that is kernel-checked asynchronously, so a step whose proof the kernel
  rejects counts as a success. The two cases known are avoided before the replay (above). The
  option `smt.kernelCheckReplay` (only on this branch, default false) runs each reconstruction
  step with `Elab.async false`, so that the lemma is checked during the step and a rejected proof
  counts as a failed step (the next stage is tried): use it if you meet another such error. It is
  off by default because a synchronous kernel check first waits for all pending asynchronous
  checks of the file: with the 29 VCs of a protocol module elaborated in parallel, one or two of them
  then ran out of the time budget (28/29 or 27/29 instead of 29/29).

All tests (`lake build Smgmt Tests ExtHandlers`) pass on v4.35; no test is marked as an expected
failure. Checked on v4.35 (benchmark tables below are master's, v4.37.0-rc1):

* main suite, `python3 bench/run.py --tools ours --mode hints`: 58/61, the same three failures as
  master (`hard_nonlinear`, `hard_needs_induction`, `hard_square_parity`);
* a Veil-based protocol module of a private benchmark (Lean/Mathlib v4.35.0) with `require
  smgmt` at this branch and `import Smgmt.Core`: all 29 hand proofs replaced by `smgmt`
  (``local macro_rules | `(tactic| veil_smt) => `(tactic| smgmt)``): **29/29**, axioms `propext`,
  `Classical.choice`, `Quot.sound` only, module ~40 s wall on 16 cores (two runs); as on master,
  the slowest VCs take ~17 s under the parallel load (first `grind` stage cut at
  `smt.reconstructTimeout`), the others ≤ 3 s.

Master's fixes up to 62ad2ac (lean-smt's `distinctN` by name and proved enumeration
exhaustiveness, `Smgmt/Foreign.lean`; a name generator per call; dump/profile failures as
warnings; the `Nonempty` local instance in normalisation and the quantifier-abstraction replay
stage, `Smgmt/Atoms.lean`) are merged and need no v4.35 workaround: their regression tests
(`Tests/{Foreign,Exhaustive,NameGen,SideEffects,QuantifiedInstance}.lean`) pass on v4.35 as
they are. After the merge, on v4.35: main suite 58/61 (same three failures);
the private module above 29/29 (same axioms, module 33 s);
the private benchmark's VCs of the fixed failure classes as on master (three `distinctN` VCs 3/3,
three Paxos-style consistency VCs 3/3), except an enumeration VC that is `unsat` with the replay
out of budget.

**Branch `proof-reconstruction-v4.35`** (`v4.35.0` + master 784573c + `proof-reconstruction`
02d4f9b: the cvc5 proof-certificate route, `smt.reconstruction "auto"` by default,
`docs/proof-reconstruction.md`). Adaptations: `Smgmt/Proof/Replay.lean` uses `Expr.find?`
instead of `Expr.hasAnyMVar` (not in v4.35's core); `Tests/ProofRecon.lean`'s expected trace
names the v4.35 grind limit `splits` instead of `branches` (see `smt.grindLimits` above);
`smt.groundCheckProofInstances` (above), for master's proof instances, which the instance route of
`auto` always gets (from the certificate route's cached answer). The certificate route needs no
`grind` workaround of its own: its proof is one auxiliary theorem checked synchronously by the
kernel (a rejected proof fails the route), and `normNumerals` runs before both routes. All tests
pass on v4.35 (none marked as an expected failure); main suite (`taskset -c 0-7 python3
bench/run.py --tools ours --mode hints --jobs 2`): **59/61**, as on `proof-reconstruction`
(`hard_nonlinear` gained, `hard_needs_induction` and `hard_square_parity` `unknown`). Veil
main (Lean v4.35.0, 1653 VCs, 10 s solver limit, interleaved with lean-smt and v4.35.0): 1652
proved in 322 s of VC time (lean-smt reconstructing: 1651 in 412 s; `v4.35.0`: 1650 in 564 s).

## Using it next to lean-smt

lean-smt (`Smt`, which Veil imports) also has a tactic `smt`. Both keywords in scope make every
`smt` call ambiguous, so a project with both imports **`Smgmt.Core`**: everything of the library,
the tactic only under the keyword `smgmt` (`smt` stays lean-smt's).

```lean
import Veil          -- or anything that imports lean-smt
import Smgmt.Core

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by smt [hp, hq]   -- lean-smt
```

`import Smgmt` = `Smgmt.Core` + the keyword `smt` (`Smgmt/SmtSyntax.lean`). The other names do
not clash: our trace classes are `smgmt.*` (lean-smt's are `smt.*`), our options `smt.*`
(lean-smt registers no options: its settings are tactic arguments), our attributes `@[smt]`,
`@[smt_replay]`, `@[smt_inline]`, `@[smt_handler]`, … (lean-smt's `@[smt_translate]`,
`@[smt_normalize]`, …), our declarations live in `Smgmt` (lean-smt's in `Smt`). Checked in the
Veil workspace by `bench/veil/Coexist.lean` (built by `bench/veil/setup.sh`, which uses our library
unchanged); `Tests/Core.lean` checks `Smgmt.Core`
alone.

## Using it from a `module`

The library is written in Lean's module system (every file starts with `module`), so that both
`module`s (Veil is written as modules; a `module` cannot import a non-`module`) and ordinary files
can import it:

```lean
module
public import Smgmt.Core   -- or `import Smgmt.Core`, `public meta import Smgmt.Core`, `import Smgmt`

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt
```

Everything the tactic runs at elaboration time (tactic, attributes, commands, environment
extensions, options, `initialize`, the handler API) is in `public meta section`s; the lemmas
the proofs refer to (the theorems in `Smgmt/Normalize.lean`, `Preprocess.lean`, `Reconstruct.lean`,
`Translate.lean`, the lemma library `Smgmt/Lemmas/`, the axiom `Smgmt.smtTrusted`) are ordinary
public declarations. In a `module`, a programmatic handler (`@[smt_handler]`, level 3 below) is a
`meta def` and needs `meta import Smgmt.Core` (or `public meta import`); declarations outside a
`public section` are private, which the replay handles (`@[smt_inline]`/`@[smt_replay]`/`@[smt]`
on private constants); `rfl` lemmas about definitions of an exported section need
`@[expose] public section` (Lean's rule, not ours). `Tests/ModuleUse.lean` and
`Tests/ModuleUseDownstream.lean` are the checks.

## Trust: only the kernel counts

A proof is only as good as what the Lean kernel checked. SMT solvers and Lean-to-SMT translations
both have soundness bugs — cvc5 and lean-smt's translation included — and an encoding can also
differ from Lean's semantics in corner cases (see `Rat` as `Real` below). So `smt` treats the solver
as an untrusted oracle and rebuilds every proof in Lean; nothing the solver says is believed, and a
translation or solver bug can only make `smt` fail.

The same holds for counterexamples (*Counterexamples* below): "kernel-checked counterexample"
means that the kernel type-checked a proof of the negation of the goal as the user stated it,
closed over all its locals, `¬ ∀ x₁ … xₙ, goal` (the values of the locals, proofs of the
hypotheses at them, and the refutation of the goal there: `decide`, or a tactic's proof);
"checked by native evaluation" (`smt.counterexampleNative`) is the same claim with the decided
parts asserted by an axiom of a native evaluation, which trusts the compiler; everything else is
the solver's model as it is, labelled "not checked" or "not a counterexample in Lean".

`smt.trust` exists for debugging (is a failure the solver's or the reconstruction's?) and for
measuring what reconstruction costs. It closes goals with the axiom `Smgmt.smtTrusted`, warns on
every use, and with it **it is easy to prove `False`**. Proofs that use it are not proofs:
`#print axioms` lists `Smgmt.smtTrusted` wherever it was used. Benchmark rows labelled "trust"
measure the solver and translation, not a verified result.

## Design

**Two reconstructions** (`smt.reconstruction`, default `auto`): `proof` replays cvc5's proof
certificate (CPC) step by step in Lean, `instances` replays the solver's quantifier instances and
closes the ground problem with `grind` (steps 0–5 below); `auto` tries the certificate first, on the
whole goal (its replay steps get at most a third of the budget; its solver call the whole-goal
window `smt.wholeSolverWindow` if the goal would be split), then the instance route below (the
whole goal with skolem mapping, then the split problems), reusing the solver's answer, unless
the solver said `sat`. The certificate route needs none of
the instance route's preprocessing (no clauses, goal splits, normalisation, re-asks, ground
checks): the solver's skolems are defined by the proof's `skolemize` steps (`Classical.epsilon`,
or `Exists.elim` locals). Design, rules and limits: `docs/proof-reconstruction.md`; options
`smt.proofFallback` (per-step fallback tactics, default true), `smt.proofStepTimeout` (ms per
fallback tactic, default 2000; 500 in `auto`), `smt.proofMaxSteps` (fail fast on larger
certificates, default 8000), `smt.autoProofMaxSteps` (`auto`: larger certificates only after the
instance route, default 3000), `smt.proofAuxSteps` (every step an auxiliary theorem, default false);
trace `trace.smgmt.proof`; `SMT_PROOF_DUMP=<file>` writes the certificate. Tests:
`Tests/ProofRecon.lean`.

The solver is an **untrusted oracle**. Nothing it says is believed. The instance pipeline:

0. **Whole goal first** (`smt.pipeline "whole"`, default). If a hypothesis or the goal has a
   quantifier below its prenex binders (otherwise nothing below changes the problem), the goal —
   preprocessed as below, hypotheses clausified, but neither split nor normalised — is solved as
   one problem, and an answer whose instances mention cvc5's skolems or instantiate quantifiers
   nested in our formulas is replayed with those mapped back (step 5, *Skolems*), without the
   ground check and the re-ask; if cvc5's prenexing or miniscoping renamed variables
   (`BOUND_VARIABLE_k`), cvc5 is first asked again without those rewrites (and with its default
   strategy: `--finite-model-find` can be slow without miniscoping; 20–70 ms on Veil's VCs), and
   such a replay has only the stages that close it (the abstracted core, the atom stage, the
   ground stage). The attempt's replay steps get `smt.wholeReplayWindow` (2 s) together and at
   most half of the budget. If the split pipeline below would split the goal (`splitGoal`,
   `splitHyps`), the solver gets `smt.wholeSolverWindow` (1 s) on the whole goal (cvc5 needed
   5–7 s for the whole goal of Veil's PaxosFirstOrder `propose_choosable_proposal`, 0.4 +
   0.4–3 s for its two split goals), and an answer that needs neither the skolem mapping nor
   nested instances is left to the split problems unless the instances of cvc5's proof suffice
   (VerticalPaxos `propose_complete_choosable_decision`: its ground check, re-ask and E-matching
   took the whole 2-s window, the split problems are solved in 0.1 s; `Tests/WholeSplit.lean`).
   (Otherwise the split pipeline's first problem is the whole goal, and reuses its answer.) If it
   fails (and the solver did not say `sat`), the split and normalised problems below follow, as
   before (`smt.pipeline "split"`), without the skolem mapping (its extra hypotheses made
   `grind`'s E-matching on a split problem of FloodSet's `node_round2_settled` take 8 s instead
   of 0.25 s). On the 20 slow Veil goals of `bench/veil-main/slow` the splits, the speculative
   normalised attempts and the re-asks cost 16 of 35 s of reconstruction (trust mode: 3.2 s),
   and without them 7 goals were lost; see *Benchmarks* for the result.
   **Preprocess.** `intros`; existential hypotheses are destructured (witnesses become constants);
   an existential goal `∃ x, B` is replaced by `False` plus the hypothesis `∀ x, ¬ B`, so the
   solver's instances of it are the witnesses. `let`s and let-bound locals are zeta-reduced, and
   projections of constructor applications are reduced (`(Bg.mk wb member ax).wb n` ↦ `wb n`, also
   class projections of an instance built by `{ wb := … }`: Veil's SCP `byzantine_step` VCs were
   `sat` with the two as different atoms; `Tests/ProjCtor.lean`), definitionally, in the goal, the
   hypotheses and all facts.
   **Clauses** (`Smgmt/Preprocess.lean`, `smt.clausify`, first attempt): hypotheses are split by
   linear-size proved rewrites into prenex clauses, whose solver instances map back — a Veil
   invariant `(∀ x, P x) ∧ ∀ y, A y → B y ∧ ∀ z, C y z` gives three facts; also `(∃ x, p x) → c` ↦
   `∀ x, p x → c`, `¬∃`, `¬(a ∨ b)`, `¬(a → b)` ↦ `a`, `¬b`, `¬¬a` ↦ `a`, a top-level `¬∀ x, p x` ↦
   `∃ x, ¬p x` (destructured: a constant), a propositional `if c then a else b` ↦ `c → a`, `¬c → b`
   (at most 1024 clauses per hypothesis).
   Bound variables that a clause does not use are instantiated with an arbitrary element (cvc5
   drops them and reports shorter instances). A goal that is a propositional `if` (or `∧`) with
   quantifiers (Veil's weakest preconditions of `if ∃ …`) is split into goals `c → a`, `¬c → b`
   (at most 16), each solved separately. Dually, a hypothesis `a ∨ b` or `¬(a ∧ b)` with *mixed*
   quantifiers in negation normal form (an existential and a universal: SMT-LIB's negated
   verification conditions `¬(A₁ → … → ¬((¬∀ k, P k) ∨ ¬((∀ k, P k) → …)))`, whose existentials
   cvc5 skolemises internally and whose negation normal form can be exponential) splits the goal
   into the cases `a`, `b` (resp. `¬a`; `a`, `¬b`), each clausified again (`splitHyps`, at most 32
   goals; `DutchFlag_bpl_1_Partition`: 17 goals, 0.7 s, before out of budget).
   **Nested quantifiers** (`Smgmt/Normalize.lean`, `smt.normalize`; also made first, speculatively
   — its replay steps get 1 s together and the whole attempt 4 × the time of the original answer
   (at least 4 s, at most half of what is left), the original answer is replayed if it fails; once
   that has happened, later goals of the same call are not deferred any more — when an answer's
   instances do not refute the problem: they need solver skolems, or also the re-asked answer's do
   not; if the speculative attempt was cut short by these limits — a solver call or replay step
   — and the original answer's replay fails too, the attempt on the normalised problem is made
   once more with the rest of the budget, the solver's answers cached: Veil's FloodSet
   `net_next_round_settled`, whose normalised answer needs 1.3 s of E-matching,
   `Tests/VeilMainRecon.lean`): a hypothesis (or the negated
   goal) with a quantifier below its leading `∀`s — a Veil invariant `(∀ x, …) ∧ (∀ y, …)`,
   `(∃ n, P n) → C`, `∀ b, A b → ∃ q, B b q` — would give the solver quantifiers without a
   `:qid` and existentials it skolemises internally, whose instances cannot be replayed. Such
   hypotheses are rewritten by proved equivalences: negation normal form and miniscoping
   (`simp only` with `not_and`, `Classical.not_forall`, `exists_imp`, `forall_and`, `↔`/`=` of
   Props split into implications, a negated `↔`/`=` of Props as the clauses `(a ∨ b) ∧ (¬a ∨ ¬b)`,
   an implication in a premise `(a → b) → c` as `a ∧ ¬b ∨ c`, `a → ∀ x, p x` as
   `∀ x, a → p x`, …), splitting of conjunctions, distribution of `∨` over a
   quantified `∧`, and skolemisation: `∃ y, p xs y` (nonempty range) becomes `p xs (skₖ xs)` for a
   fresh local function `skₖ` (from `Classical.epsilon`, made opaque by `cases`). An existential
   that is not only positive (`F (∃ n, Q n)` for `F : Prop → Prop`, under an `=` of Props) also
   keeps the skolem's specification `∀ xs y, p xs y → p xs (skₖ xs)` as a hypothesis
   (`_smt_skspec_k`): without it, the same existential in two hypotheses (or a hypothesis and
   the negated goal) got two unrelated skolems, `F (Q sk₁)` and `¬F (Q sk₀)` were satisfiable,
   and the normalised problem was not equisatisfiable (`Tests/Normalize.lean`). A type is
   nonempty by an instance or by a local of that type (Veil's `acceptor_inhabited : acceptor`);
   for the latter, a local instance `Nonempty α` is added while normalising, so that `simp` can
   also rewrite a `∀` in a premise, `(∀ a, P a) → C` ↦ `∃ a, P a → C`, which needs the instance.
   (Without it, distributed-protocol VCs (a Paxos-style consistency invariant, a timestamp
   invariant over a maximum) kept their nested quantifiers: cvc5 prenexes them, and its instances — at a fresh `BOUND_VARIABLE_n` for an `∃`
   in a premise, at skolems `@quantifiers_skolemize (∀ a, …)` of the ground instances of a `∀` in
   a premise — map back to nothing; `Tests/QuantifiedInstance.lean`.) Over a type with neither,
   a `∀` in a premise stays: the solver assumes nonempty sorts, so its proof does not cover an
   empty one. A hypothesis
   whose normal form would still contain nested quantifiers, or is not reached in 0.5 s (an `↔`
   between quantified formulas: clauses of clauses), is kept as it is. This is a second
   attempt, made only when the solver proved the goal but the replay failed (with nested
   quantifiers, the first attempt's replay stops at 3/4 of the time budget, so that the second
   gets a chance). With
   `smt.normalizeFirst true`, the normalised problem comes first (with half of the budget) when a
   hypothesis or the negated goal has an `∃` under a `∀` (`hasExistsUnderForall`: the solver
   would skolemise it into a function, whose instances cannot be replayed). That is faster on
   Veil VCs (`bench/veil/repros`: 5 of 6 faster, one more solved), but not the default: on
   SMT-LIB problems the normal form often makes the solver's or `grind`'s job harder while the
   original problem works.
1. **Collect facts.** These are the local hypotheses, the user-given facts, and the `@[smt]` lemmas
   (`Smgmt/Attr.lean`). Tagging a *definition* means "use its equation lemmas" (eta-expanded for
   point-free definitions); giving an inductive predicate means "use its constructors". Facts
   like `Function.Injective f` are also given unfolded.
2. **Relevance + monomorphisation** (`Smgmt/Mono.lean`). A lemma is kept only if it shares a
   non-builtin constant with the problem (or, in round 2, if its left-hand side constants occur in
   the problem or in a lemma whose left-hand side does); `Nonempty` / `Inhabited` do not count
   (every Veil VC has `Nonempty node`, and the `[Nonempty α]` of a list lemma pulled the list library
   into all of them). Polymorphic lemmas get their leading type/instance
   binders instantiated by matching the *key arguments* (implicit/instance/type arguments) of the
   constant applications they contain against those in the problem. This runs for 2 rounds.
   The tactic first tries a **cheap problem**: one round only (lemmas at the types occurring in
   the problem itself) and a *strict* relevance filter (all constants of the lemma's left-hand
   side, read as a rewrite rule, occur in the problem), with solver limit `smt.fastTimeout`. If
   that does not give a proof, the full problem (the filter above, 2 rounds) is solved with
   `smt.timeout`. The cheap problem is a subset of the full one, so this costs at most
   `smt.fastTimeout` and never a goal; usually it makes every step below several times faster.
   If it is already the full one (no lemma is relevant, as in Veil's VCs), it is solved once,
   with `smt.timeout`.
3. **Translate** (`Smgmt/Translate.lean`).
   - *Native:* Prop/Bool connectives, `=`, `ite`, ∀/∃ (also over `Prop`, as `Bool`: `∃ p : Prop, p`),
     and `Int`/`Nat` arithmetic (only when all
     type arguments of `HAdd α β γ` etc. are the same `Int`/`Nat`), `k ∣ b` for a numeral `k`. `Nat`
     is encoded as `Int` with `≥ 0` guards; truncated subtraction and `x/0 = 0` are encoded faithfully,
     as are `Int.fdiv`/`tdiv`/`fmod`/`tmod`/`ediv`/`emod`/`sign` (through SMT's Euclidean `div`).
     `a == b` is `=` for every lawful `BEq` (`LawfulBEq α` is synthesised: `List Nat`'s, and
     the standard instances of `Nat`/`Int`/`Bool`; a local unlawful `BEq Nat` is not `=`).
     `BitVec w` (numeral `w > 0`) is SMT `(_ BitVec w)`: literals (`5#8`, `(5 : BitVec 8)`, modulo
     `2 ^ w`), `+ - *`, negation, `&&& ||| ^^^ ~~~`, `/` (`x / 0 = 0`), `%`, shifts by a numeral,
     `<`/`≤` (unsigned), `BitVec.ult`/`ule`/`slt`/`sle`; solver constants (`#b01`) map back to
     literals, and `grind` replays literals, the ring operations and the orders. (Before, `BitVec`
     was an abstract sort with opaque literals: `(0 : BitVec 1) ≠ 1` was `sat`; `Tests/BitVec.lean`.)
     `Rat` is SMT `Real` (`+ - * / ⁻¹`, `x / 0 = 0`, `<`, `≤`, `min`/`max`, numerals, casts from
     `Nat`/`Int`): SMT-LIB has no rationals, and `Real` keeps the solvers' arithmetic decision
     procedures. ℚ and ℝ agree on linear arithmetic (both are models of the complete theory of
     ordered divisible abelian groups) and on ground problems (a rational counterexample is a real
     one), so instantiation-based refutations carry over. They differ on *nonlinear arithmetic
     with quantifiers*: the false `∃ x : ℚ, x * x = 2` is valid over ℝ, and z3's nonlinear
     procedure can prove it. Normal mode is unaffected (a witness such as √2 cannot be mapped back
     to a Lean term, and the kernel checks whatever is replayed); trust mode can prove such false
     goals — one more reason it is for debugging only. `grind` replays the arithmetic.
   - *Types* are identified up to reducible unfolding (`normType`): with `abbrev State := List (Var
     × Val)`, `State`, `List (Var × Val)` and `Option State` / `Option (List (Var × Val))` are one
     sort each (two sorts made `if c then (x, v) :: σ else σ'` an ill-sorted `ite`). A `def` is
     not unfolded (`def MyInt := Int` is an abstract sort), except a non-dependent function type
     behind one (`def IntFn := Int → Int`, without an `@[smt_sort]`): Lean unfolds it to
     type-check `f x` for `f : IntFn`, so it is the function sort of `Int → Int` (`defFunType?`).
     Where Lean uses a term at such an unfolded type (`x : MyInt` in `@Eq Int x 5`, `g x` for
     `g : Int → Int`), the argument is converted to the parameter's sort (`castTo`) by an
     uninterpreted function, with its inverse and the axioms that they are inverse bijections
     (ground instances for a ground argument): both are the identity in Lean, so the axioms are
     true and their instances are `x = x`. Before, the script was ill-sorted.
   - *Everything else is abstract:* a type (`List Int`) becomes a `declare-sort`; an application
     (`@List.append Int xs ys`) becomes an uninterpreted function. A function symbol's identity is
     a **key lambda** `fun xs ys => @List.append Int xs ys` over its value arguments, so SMT terms
     map back to Lean terms by application. Its binders have the types of the constant's
     signature, not of the arguments (`g a` and `g b` for `a : State`, `b : List (Var × Val)` are
     one symbol), and its type and instance arguments are taken up to reducible unfolding
     (`normKeyArg`: `@g State a` and `@g (List (Var × Val)) b` are one symbol; also the
     occurrences of the monomorphisation, so a polymorphic lemma gets one instance for both).
     A `def` type argument is not unfolded: `grind` would not identify the terms in the replay.
     A value argument that the type of a later value argument or of the result depends on (the
     `n` of `f (n : Nat) (i : Fin n)`) is part of the key (`valSortDeps`): the symbol's sorts
     depend on it.
   - Ground subterms that can't be translated become opaque constants. Function-typed values get
     an abstract sort with a curried applicator (and the applicator maps back as application).
   - *Local functions* (`f : Int → Int → Int` in the context) are first-order: `f x y` becomes
     `(f x y)` with `(declare-fun f (Int Int) Int)` and key lambda `fun x y => f x y`. Only a
     partial application or a use as a value (`List.map f`, or when a quantifier ranges over
     `Int → Int → Int`) gets a function-sorted symbol `f_pk`, with the bridging axiom
     `∀ xs y, ap (f_pk xs) y = f_p(k+1) xs y`. Both sides are the same Lean term, so the bridge
     needs no proof. Quantified function variables stay higher-order (applicators).
   - *Lambdas* (and partial applications) are lifted: `fun x => t[x, ys]` becomes a symbol `λₖ ys`
     of a function sort with the β-axiom `∀ ys x, ap (λₖ ys) x = t[x, ys]`, which needs no proof
     either (both sides are the same Lean term up to β-reduction). They are eta-reduced first
     (`fun x => f x` is `f`), and have their own cache (`lamFuns`: the lifted `fun v w => op.eval v
     w` capturing `op` has the key of the 3-ary `BinOp.eval` itself). *Extensionality:* for each pair
     `f`, `g` of closed lifted lambdas of the same type (at most 6 per type), the proved ground fact
     `funDiff_spec f g : f (funDiff f g) = g (funDiff f g) → f = g` (`funDiff` = `Classical.epsilon`
     of a point where they differ) is added, so `f (fun x => k x a) = f (fun x => k x b)` follows
     from `a = b`. An over-applied `ite`/`dite`/`cond`/`id` (`(if c then f else g) x`) is
     translated with the application pushed into the branches (the replay rewrites with
     `Smgmt.ite_app` etc. / `id_eq`).
   - *`match`:* a matcher application whose discriminants decide the case (`match (1, x) with |
     (0, a) => a | _ => 7`) is translated as the alternative it reduces to (definitional). The
     others stay uninterpreted, with the `match` equations (`Match.getEquationsFor`: `∀ pvs,
     overlap → m motive pats alts = altᵢ pvs`) instantiated at the application's motive and
     alternatives as proved facts (`smt.matchEqns`, at most 16 alternatives); `match` motives are
     key arguments (they are type families, not values). The replay then also tries `grind only`,
     which E-matches `match` equations itself.
   - *Proofs* are erased: a proof argument (`a[i]'h`, `xs.set i v h`) is abstracted in the key
     lambda, so `a[i]'h` is the same symbol for every `h` (mapping back finds a proof in the
     context), and a premise may be used in proof positions (`∀ j (h : j < a.size), 0 ≤ a[j]'h`).
     Instance arguments that are propositions (`[LawfulBEq α]`) are discharged by instance
     synthesis when a lemma is monomorphised, and type indices (`{n}` of `Fin n`) are instantiated
     like types.
   - *User inductive types* (`smt.datatypes`, default `axioms`; non-indexed, non-nested, not from
     `Init`/`Std`/`Lean` unless `smt.datatypesLibrary`): an abstract sort whose constructors and
     selectors are function symbols, with injectivity (`sel_i (c xs) = x_i`) and distinctness
     axioms. `grind` knows these facts natively, so they need no proof in the replay. Structure
     projections are the selectors. An *enumeration* (constructors without fields) also gets
     exhaustiveness as a **proved** fact, `∀ x, x = c₁ ∨ … ∨ x = cₙ` (`cases`), and its instances
     `∀ bvs, t = c₁ ∨ … ∨ t = cₙ` at the problem's terms `t` of that type (applications of
     uninterpreted symbols; the `∀ x` form has no E-matching trigger, cvc5 cannot use it), which
     the replay uses like any fact: without it, `m ≠ .Req → m ≠ .Ack → m = .Rel` was `sat`
     (`Tests/Exhaustive.lean`; for other types, `∀ x, ∃ ys, x = c ys ∨ …` would give solver
     skolems, and structure eta is definitional, so `grind` reduces its instances to `True`).
     With `smt.datatypes "smt"`, SMT-LIB datatypes are used instead (more power, exhaustiveness
     and acyclicity, but `grind` cannot replay those steps); enumerations get the encoding above
     there too. A `Nat` field is an `Int` field of the SMT datatype, which therefore also has
     `(c (- 1))`: its guard `sel t ≥ 0` (under `is-c t`) is asserted for the problem's terms `t`
     of the sort (declared constants and function results, `natFieldGuards`), one level deep, not
     for all `x` (that made every such problem `unsat`, `Tests/Translate.lean`).
   - *Constants of other libraries* (`Smgmt/Foreign.lean`), recognised by name without an
     import: lean-smt's `distinctN [x₁, …, xₙ]` (Veil's enum distinctness facts; root namespace,
     also `Smt.distinctN`) is an atom, and the solver gets the proved fact `distinctN [x₁, …, xₙ]
     ↔ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ …` (`Iff.rfl`: the unfolding is checked to be definitional, so a
     constant of the same name with another definition stays uninterpreted). Before, it was an
     uninterpreted predicate over a `List` sort (`unknown` on 257 VCs of a
     private benchmark; `Tests/Foreign.lean`). A ground `distinctN` of more than 16 elements (Veil's 240-element
     `enum`: 28 680 pairs, "maximum recursion depth") gets linear *index* facts instead,
     `distinctN xs → listIdx xs xᵢ = i`, each proved by a lemma about our copy of lean-smt's
     definition (`Smgmt/ForeignDefs.lean`; lean-smt's `@distinctN α` is checked to be
     definitionally equal to the copy, once, by the kernel), without unfolding the list; the
     replay uses those in the unsat core (`Tests/ForeignLarge.lean`). The table `foreignDefs`
     takes more such constants.
   - Symbols that clash with SMT-LIB built-ins (`String`, `Array`, `Set`, `str.*` …) are renamed.
   - Each fact becomes one prenexed quantifier `(! (forall (vals) (=> premises body)) :named n :qid n)`.
   - *Sort checking* (`Smgmt/SortCheck.lean`, `smt.checkSorts` or `SMT_CHECK_SORTS=1`; on in
     `Tests/Translate.lean`): the script is sort-checked before it is sent, and an ill-sorted term
     is reported as a translation bug instead of a solver parse error.
4. **Solve** (`Smgmt/Solver.lean`). The output is `unsat`, an unsat core, and (cvc5 with
   `--dump-instantiations --dag-thresh=0 --print-skolem-definitions`) the instantiation tuples per
   `:qid`. cvc5 *purifies* terms its theory solvers do not take as they are — an `if` of a
   non-Boolean sort (`f (ite c a b)` is solved as `f k`, `k = ite c a b`), a non-linear
   `div`/`mod` — and states instances at the skolem `k`. With `--print-skolem-definitions` it
   prints `k` as `(@purify (ite c a b))`, which is replaced by its definition (`SExpr.unSkolem`;
   cvc5's expansion of `div`/`mod` by a possible zero back to `div`/`mod`); other skolems stay
   solver-internal. (Before, these instances were dropped: on Veil-style state updates
   `seqLen (if … then seqAppend (if … then seqTail … else net p q) m else …)` cvc5 proved
   a mutual-exclusion protocol's VCs in ~40 ms and the replay failed; `Tests/Purify.lean`,
   `Tests/PurifySeq.lean`.) A problem without
   quantifiers is declared `QF_UFNIA` (`QF_ALL` if non-linear): with `ALL`, cvc5 times out on
   if-chains it solves in milliseconds as `QF_UFNIA`; with linear `mod`/`div` (by numerals) it is
   `QF_UFLIA` (cvc5's non-linear strategy times out on `x % 3 ≤ 2 * x % 3 → 4 * x % 3 ≤ 2 * x %
   3`). If cvc5 refutes a quantified core fact
   without reporting an instance (preprocessing such as variable elimination), it is asked again with
   `--no-var-elim-quant --no-var-ineq-elim-quant --miniscope-quant=off --cond-var-split-quant=off`
   (time limit: 3× that of the first answer). If that gives no replayed answer either, cvc5 is
   asked once more with its original options and the proof elaborated, not printed
   (`--check-proofs --proof-check=none`, `elaborateArgs`): the instantiations of an elaborated
   proof include those inside the rewriter's proofs. (`∀ x y, f x = y` is split into
   `∀ x, ∀ y, y = f x`, and the inner quantifier is false — variable elimination — by its instance
   at `y := f x - 1`; without that rewrite cvc5 answers `unknown`, it tries `y := 0` only; an
   answer that came with a certificate, `auto` on a small problem, has them already.
   `Tests/InstancesElaborated.lean`.) Instances of quantifiers that cvc5's miniscoping
   derived from ours (a ground disjunct pulled out, or `∀ x y, A x ∨ B y` split into
   `(∀ x, A x) ∨ (∀ y, B y)`) are mapped back to our facts (`Smgmt/Instances.lean`): by the
   (unique) names of our bound variables, combining the instances of the parts, and filling parts
   that cvc5 shares with other facts or renamed from quantifiers with the same variable sorts and
   symbols (an over-approximation; every instance is true). A binder of the fact that is free in
   such a quantifier (the `x` of `∀ y, y = f x` above) takes the values of the instances of the
   fact's quantifiers over it, substituted into the others' instances too (`bindFree`), or an
   arbitrary element (`freeVarElem`: the instance holds for every value; one fresh constant per
   sort in the ground problem, any term of the type in the replay). The applications `(@ f a)` of
   an elaborated proof's terms are read as `(f a)` (`SExpr.unSkolemDefs`; they were taken for
   skolems). **Quick replay:** at most 16
   instances, all of our facts' own quantifiers and without solver skolems (most Veil VCs: 1–10),
   are replayed at once by the first `grind` stage (step 5, unsat core only); only if that fails
   come the ground check and the full replay. **Ground check:** the solver is then
   asked whether these instances, with the ground facts and the goal, are contradictory; the
   unsat core of that ground problem selects the instances to replay first (cvc5 reports every
   instance it tried — e.g. 22 of 122 are needed in a Veil VC). Range axioms `∀ x̄, f x̄ ≥ 0` of
   `Nat`-valued symbols are sent there as their instances at the applications of `f` in the ground
   problem (equisatisfiable if no other quantified assertion mentions `f`; `groundRangeAxioms`):
   with the quantifier, cvc5 answered `unknown` instead of `sat` on a protocol's VCs (the
   `listIdx` of a long `distinctN`), so their answers were replayed by E-matching instead of
   normalised, and ran out of the budget (`Tests/GroundRange.lean`). If they are not contradictory
   (instances with solver skolems), cvc5 is asked again without quantifier rewriting before the
   replay. **Proof instances** (`smt.proofInstances`, default on): cvc5 runs with
   `--produce-proofs` on quantified problems, and then reports only the instances its refutation
   uses (on the 173 queries of the 20 slow Veil VCs of `bench/veil-main/slow`: 810 instead of
   13,280 instances; their race takes 16.1 s instead of 18.0 s in all, the median query 6 ms
   longer). If these can all be replayed — every quantifier cvc5 instantiated maps back to one of
   our facts, no instance has a skolem, the facts' bodies are quantifier-free, and every
   quantified fact of the unsat core has an instance (cvc5 can refute one by preprocessing) — the
   ground check is skipped (`proofInstancesSuffice`, `Tests/ProofInstances.lean`); otherwise it
   runs on them. (A proof's instance of a fact with a nested quantifier counts as one with
   skolems: the proof goes on from its skolem, which cvc5 does not always report.) If cvc5 fails
   with proofs (it refuses some options with them, e.g. `--sygus`) or runs out of memory, the
   problem is solved again without them; if the replay of a proof's instances fails, so is it
   (the instances of facts outside the unsat core that cvc5 tried can help `grind`'s
   E-matching). On those 20 VCs (3 runs each, interleaved with master's): ground checks 4.7 s
   → 0.8 s, the tactic 36.9 s → 30.2 s, all 20 proved. Instances with solver-internal terms (skolems, finite model finding's `(_ fmf.card …)`)
   are never written back, and a solver error in these auxiliary queries only makes them
   inconclusive. **Finite model finding** (`--finite-model-find` in `smt.solverArgs`) times out on
   some problems that cvc5's default strategy refutes at once, and vice versa: if it has not
   answered after 100 ms, cvc5 is also started without it, and the first answer wins
   (`Smgmt/Portfolio.lean`). Likewise `--enum-inst-interleave` (Veil passes it with
   `--finite-model-find`): with it in `smt.solverArgs`, cvc5 is also started with neither after
   500 ms (E-matching before enumerative instantiation, our default; a race then runs up to four
   processes). On the normalised problem of Veil's SCP `receive_accept_commit_intertwined_safe`
   only that configuration answers (0.5 s; the others > 60 s), on the full problem of FloodSet's
   `net_next_round_settled` cvc5 without `--finite-model-find` but with `--enum-inst-interleave`
   answers in 0.4 s, with neither in 22 s (`Tests/VeilMainRecon.lean`).
   **Solver portfolio** (`smt.portfolio`, default on with cvc5): if cvc5 has not answered after
   `smt.portfolioDelay` (200 ms, at most half of the solver's time limit), or gave up (`unknown`)
   before, z3 is started on the same problem (the script differs only in the logic name), and
   the first definite answer (`unsat`/`sat`) wins; the other process is killed. z3's MBQI and
   arithmetic close problems on which cvc5 gives up or times out (`hard_pigeonhole`: `∀ x, f x <
   3` and injectivity, no ground terms; linear `mod` by constants), and a z3 `sat` ends a hopeless
   call early. With `smt.trust`, z3's `unsat` suffices. Otherwise its answer has no
   instantiations (nor has an answer of z3 as the solver, `smt.solver "z3"`, which was replayed
   with no instance at all until the fix of `fromZ3`: `∀ y, c = y` failed, `Tests/Portfolio.lean`):
   z3 is asked again, on its unsat core only, for a **proof**
   (`Smgmt/Z3Proof.lean`), whose `(_ quant-inst t₁ … tₙ)` steps instantiate z3's preprocessed
   version of our facts, which keeps our `:qid` and the unique names of our bound variables, so
   the `tᵢ` are instances of our facts (destructive equality resolution, which eliminates bound
   variables, is turned off for this call, `rewriter.enable_der=false`; a variable eliminated
   anyway gets its value from an equation of the body). These instances go through the same
   ground check and replay as cvc5's (z3's skolems and model values of uninterpreted sorts are
   solver-internal and dropped). If that replay fails, cvc5 is run on z3's unsat core (a much
   smaller problem) and its instances are replayed (`smt.portfolioReplay`: `auto` = both,
   `proof`, `cvc5`, or `none` = only `grind` E-matching on the core facts). On the five
   z3-only problems of our suites: `proof` 5/5, `cvc5` 2/5, `none` 2/5.
   Paired with the previous version: solved +1 on the main
   suite (both modes), +1 on xeval, +4 on SMT-LIB (ours 63 → 67, trust 71 → 75), scaling and ext
   unchanged; median time on solved problems unchanged (±0.01 s); xeval failures end sooner
   (median time-to-fail 10.1 s → 0.4 s: z3 answers `sat`). On Veil it is part of the checkpoint
   runs (*Benchmarks*). z3's script is rendered and written only when z3 starts.
5. **Reconstruct** (`Smgmt/Reconstruct.lean`, `Smgmt/Tactic.lean`). Each instantiation tuple is
   mapped back to Lean terms (`toLean`): terms of the problem are found up to linear arithmetic
   normalisation (cvc5 prints `(+ 1 x)` for our `(+ x 1)`), arithmetic is rebuilt structurally at
   the expected `Int`/`Nat` type, and uninterpreted symbols and curried applicators are mapped
   through their key lambdas; an `ite` becomes the `if` of the problem with the same branches if
   there is one (cvc5 rewrites the conditions of purified `if`s: `q = p ∧ p = q` to `p = q`), else
   it is rebuilt with the condition mapped back as a proposition (connectives, `=`, comparisons);
   tuples with other solver skolems are dropped, those with quantifier skolems are mapped back
   (*Skolems*, below);
   solver-chosen arbitrary elements (`@ground_term_…`, finite model finding's `@uc_…`) become a
   local of that type or `Classical.ofNonempty`.
   The fact is re-instantiated *in Lean* and type-checked (`instantiateFact`). These ground
   instances (plus binder-free core lemmas) are added as hypotheses: first only the instances of
   facts in the unsat core (those in the ground check's core, if it has one), with the hypotheses
   outside the core cleared; then, if that fails and
   there is something more, all instances in the full context. The goal is closed by
   `grind (ematch := 0) only` (congruence closure + arithmetic, no E-matching; skipped if no
   instance of a quantified core fact could be mapped back); if that fails and quantifiers are
   left, the same after `smgmt_abstract_quantifiers` (`Smgmt/Atoms.lean`: every closed
   quantified subformula at a propositional position of the goal or a hypothesis becomes a
   propositional variable, alpha-equivalent ones the same, and a hypothesis `∀ x, ¬ Q x` is read
   as `¬ ∃ x, Q x` (the negated goal `¬ ∃ m, …` of a distributed-protocol VC, an
   instance of a fact `∀ S, ∃ m, …`), as for the solver's SAT layer — an
   instance can still contain quantifiers, e.g. in another such VC, where it *is*
   the goal, and `grind` normalises the negated goal's copy of such a subformula differently from
   the hypothesis's; also in the quick replay), then
   the same with `+splitImp` (case splits on non-arithmetic premises of implications), then
   `grind only` (E-matching local hypotheses, if any are quantified), `grind only [core lemmas]`,
   then (not in the quick replay) the ground stages and `grind only` again with the case splits
   `Bool.eq_false_or_eq_true t` of the `Bool` terms `t` of an equation or disequation between two
   non-literal `Bool`s (`p ≠ x`, `(b = true) = (x ≠ c)`; at most 32): the solver uses that `Bool`
   has two values (`p ≠ x`, `x ≠ c` give `p = c`), `grind` does not split a `Bool` by itself
   (Veil's EmbeddingMaxSteps `c_receive_inv_1`, `Tests/VeilMainRecon.lean`; a stage of its own,
   as the splits could slow down the stages that succeed without them),
   and finally `grind` with sign rules of products and the range of `%` instantiated at the
   non-linear subterms (`Smgmt.NL`). *Stage order by the ground check:* if it found the
   replayable instances satisfiable, ground reasoning over them is unlikely to succeed:
   `grind only` (E-matching, which also does all the ground reasoning) comes first, then the
   `+splitImp` stage (`InstanceOfExpr_203`: 5.7 s of failing ground stages saved). If it found
   them contradictory and the replay context has at least 8 disjunctions, **solver-guided case
   splits** come first (`groundSplit`): `grind` has no clause learning, and on such problems can
   explore millions of branches where cvc5 needs a few dozen conflicts (GRASShopper's
   `insert_postcondition_of_insert_49_4`: 48 facts, 26 disjunctions; cvc5 22 conflicts, `grind`
   no proof in 60 s). At each node, cvc5's unsat core of the node's ground hypotheses (minimal at
   the root, `--minimal-unsat-cores`) selects the hypotheses kept, `grind` gets 150 ms, and
   otherwise the largest disjunction of the core is split by `cases` (at most 64 nodes; there:
   29 nodes, 5.5 s). The replay of instances the ground check confirmed is not speculative: the
   time limits of a speculative attempt (step 0) do not apply to it, but it leaves half of the
   remaining time to the original answer's replay. The solver has found a proof, so these run with raised grind
   limits (`smt.grindLimits`) and `maxRecDepth`, and each is bounded by `smt.reconstructTimeout`
   instead; all errors in them (also "maximum recursion depth") count as stage failures. The
   kernel checks the final proof, so translation bugs can only cause failures, never unsoundness.

### Time budget and heartbeats (`Smgmt/Budget.lean`)

One call of `smt` has a wall-clock budget, `smt.budget` (seconds; default 0 = 2 × `smt.timeout`,
i.e. 20 s). Every phase draws on it: each solver call (cheap attempt, full attempt, ground check,
re-ask) is given `min (its own limit) (what is left)` (and the answers `sat`/`unsat` are cached
per call: the deferred replay of the original answer after the normalised attempt does not solve
the same query again), each `grind` stage
`min smt.reconstructTimeout (what is left)`, normalisation and the mapping of instances back stop
at the deadline, and phases are skipped once less than 50 ms is left. The call then fails with
`smt: time budget exhausted after 20.0s (`smt.budget` 20s); the solver said `unsat` (unsat core
of 9 facts) — reconstruction incomplete` (or `the solver returned `unknown``). Before, a failing
call ran every phase to its own limit: both attempts, two problem sizes each, each answer replayed
in up to eleven `grind` stages of 10 s (30–70 s on failing Veil VCs, > 30 s on SMT-LIB). Why 2 × `smt.timeout`: the full attempt's solver
call alone may use `smt.timeout`; the same again covers the cheap attempt, the ground check,
the re-ask and the replay of a proof the solver found late. No problem of our suites that is
solved needs more (with native code, see below; the slowest, `scale_unroll_256`, takes 17 s).
Cheap signals end a call early: `sat` for the full problem fails at once (with its counterexample,
see *Counterexamples*; the normalised
problem, which is equisatisfiable, is not tried); a phase whose problem is not larger than the
previous one is skipped unless the solver timed out on that; the normalised second attempt runs
only after an `unsat` whose replay failed (the two problems are equisatisfiable: after `sat`,
`unknown` or a solver timeout the other one is unlikely to do better), and the first attempt's
replay leaves it a quarter of the budget (step 0).

The `grind` stages and normalisation are bounded by wall-clock time, not heartbeats. They run
without a heartbeat limit and *without charging their heartbeats to the declaration*
(`withIsolatedHeartbeats`: Lean's heartbeat counter is per thread and `maxHeartbeats` is checked
against it from the start of the declaration, so a long replay used to make the user's
declaration fail later with "(deterministic) timeout at `tactic execution`", or the stage itself
with "heartbeats exhausted" under a low `maxHeartbeats`; `Tests/Budget.lean`).

The library is compiled to native code (`precompileModules`; `lake build` and the editor load
it). Interpreted, our own steps were slow on large problems: parsing a 5.5 MB cvc5 answer took
7 s (now 0.1 s), translation and mapping back 10×–100× longer.

### Counterexamples (`Smgmt/Counterexample.lean`)

When an attempt (`evalSmtMain`) fails with a **final** `sat` — the full problem's, or the cheap
problem's when it is the full one (no larger problem follows) — the tactic shows a counterexample
(`smt.counterexample`, default on). A `sat` of the cheap problem that the full one follows is not
final, and an `unsat` path is unchanged: nothing is computed before the attempt has failed.

* **The model.** The configuration that answered (cvc5 with the winner's options, or z3) is run
  again on the same script, with `(set-option :produce-models true)` and `(get-value (…))`,
  `(get-model)` instead of `(get-unsat-core)` (and without `--produce-proofs`). It is asked for the
  values of the goal's local variables (their 0-ary symbols), of the closed 0-ary symbols of
  abstract sorts (constructors: they name the solver's elements), and of at most 8 uninterpreted
  terms of the hypotheses and the goal (`double a`, `xs.length`: what the solver assumed); the
  local functions' interpretations come from the model. Time limit: three times the answer's
  time plus 0.5 s, at least 1 s, at most `smt.timeout`. This and the check below come after the
  call's final answer and are not counted against `smt.budget`. The message is cached per call
  (`Budget.cexCache`): `auto`'s instance route comes back to the proof route's problem.
* **Mapping back** (`Cex.toVal`): numerals at `Int`, `Nat` (non-negative), `Rat` (`(/ 1 3)`) and
  `BitVec w`; `true`/`false` at `Bool` and `Prop`; a local function's `define-fun` as `fun x y =>
  …` with `if`, `=`, comparisons, connectives and arithmetic (z3's auxiliary functions `f!1`
  inlined). Function values: SMT arrays (`smt_sort … "(Array Int Int)"`) — `store` chains over
  `((as const (Array …)) v)` (cvc5, z3), z3's `(_ as-array k)` and `lambda` — become `fun x => if
  x = 3 then 7 else 0` at a Lean type that unfolds to a function type (`def Mem := Int → Int`);
  an element of a function sort (`Fun_Int_Int`, the encoding of higher-order values: `F true` for
  `F : Bool → Int → Int`) becomes the function its applicator's model gives at it (equalities
  between elements simplified: distinct elements are distinct), and a local's partial
  application symbol (`F_p1`) its model, not the local itself. These are guesses like the rest:
  the check decides. Two elements of a function sort that the model distinguishes can have the
  same applicator values (the model is not extensional): a value that compares them (`if x = fun
  x => 2 then …`) uses classical equality and stays unchecked. Elements of abstract sorts (cvc5's `(as @U_0 U)`, z3's `U!val!0`) are the closed
  terms of the problem that the model identifies them with (`Color.red`: the constructors of an
  enumeration), else fresh locals `a₀, a₁, …` (the letter after the type), distinct elements.
  An algebraic number (z3's `root-obj`: `Rat` is SMT `Real`) is an irrational value; anything
  else that does not map back is shown as the solver printed it.
* **Datatype values.** In the `axioms` encoding of a user inductive (an abstract sort), the
  model query also asks, breadth-first from the variables, for the constructor index
  (`I.ctorIdx x`) and the selectors (`I.cons.t x`) down to depth 8 (at most 256 terms,
  `Cex.Plan.shapeQs`): an element whose constructor and fields the model gives is that
  constructor applied to the fields' values (`Cex.shapes`); the fields that are not known stay
  abstract (a cyclic model, `l = cons 0 l`, ends at the depth). Library types (`List`, `Option`,
  `Prod`: abstract without `smt.datatypesLibrary`) and user inductives whose values stay
  abstract or unchecked: the same goal and facts are translated again with `smt.datatypes "smt"`
  and `smt.datatypesLibrary` (`datatypesModel` in `Smgmt/Tactic.lean`), and the same solver
  configuration is asked for a model of that problem (with the model query's time limit); its
  values are constructor terms (`(cons 1 (cons 2 nil))` ↦ `[1, 2]`, `(some 3)`, `(mk 1 0)` ↦
  `(1, 0)`). Its message replaces the first one only if its check decides (a counterexample, or
  not one); if it does not answer `sat`, the first message stays. Either model is only a source
  of candidate values: the check below is the same.
* **The check** (`Cex.validate`) is against the goal as the user stated it (`CexOrigin`, recorded
  at the tactic's entry, whose `intros` makes the target's binders locals of every preprocessed
  goal), not against the goal the solver saw (after `preprocess`, the splits and normalisation:
  a split goal's or a destructured `∃`'s new locals are not the user's). Every local of the
  user's goal needs a value: the model's (for the locals the preprocessed goal kept), a
  synthesised instance, or — for a local in neither a hypothesis nor the goal at the values,
  which the solver did not see — a value of its type (`Cex.defaultCandidates`: a synthesised
  instance, `0`–`3`, `default`, a one-element stand-in for a type), chosen so that the types of
  the later locals have values too (`Cex.defaultValues`: backtracking over the values of the
  locals a later type depends on, at most 8 each and 64 alternatives in all: `n := 1` for
  `(n : Nat) (i : Fin n)`), shown with a verdict and marked "(not from the solver)"; an
  instance argument the hypotheses or the goal use is shown as `[Inhabited Nat] :=
  instInhabitedNat`. If a type has no value and Lean proves it empty at the model's values
  (`nofun`, `decide`: `i : Fin 0` in `(n : Nat) (i : Fin n) : n > 0` at `n := 0`), the model is
  not a counterexample (the solver's sorts are never empty); if it is empty only at the chosen
  values (`Fin (n - n)`), the counterexample is not checked ("no value for `i`"). The parts —
  each hypothesis of the user's goal, and its negated target — must be closed (no abstract
  element, type or function without a value left) and decidable (a `Decidable` instance is
  synthesised; a quantifier over an infinite type has none). The claim `¬ ∀ x₁ … xₙ, goal` is
  proved by `fun h => hng (h v₁ … vₙ)`, with the parts' proof `of_decide_eq_true (Eq.refl
  true)` of `h₁ ∧ … ∧ hₙ ∧ ¬goal` (its projections are the hypotheses' proofs and `hng`), and
  type-checked by `Environment.addDeclCore` — the kernel evaluates `decide` there — and the
  resulting environment is discarded: nothing is added to the user's environment, no auxiliary
  theorem or axiom. If `decide P` is `false` (the same with
  `= false`), the parts are evaluated one by one: a failing hypothesis, or the goal holding,
  means the solver's model is not a counterexample in Lean (it did not know a fact that holds in
  Lean: a lemma, a definition — `smt only []` makes `double` uninterpreted, and its model has
  `double 0 = 5`). The negated target is recognised by its position among the parts, not by a
  name: a user's hypothesis may be called `hneg` or `hng` (the preprocessing's own locals for
  the negated goal have inaccessible names, so that `smt [hneg]` means the user's). If it gets stuck, the reason is guessed: an `opaque` or axiom in the part, or
  classical choice. A local type `α : Type` whose elements occur is then checked as `Fin n` (`n`
  the number of its elements in the model; `if`s of function values get `Fin`'s decidable
  equality); `α : Type u` as `ULift.{u} (Fin n)` (shown as `ULift.up 0`; the check is
  universe-polymorphic in `u`, and the `Decidable` instances of `∀`/`∃` over `ULift (Fin n)` are
  scoped ones of `Smgmt/CexDefs.lean`, activated only in the discarded environment of the check),
  `α : Sort u` with one element as `PUnit.{u}` (with two or more it stays abstract: `Sort u` may
  be `Prop`). This is a counterexample to the goal, which is universally quantified over `α` (a
  local of the user's goal; its hypotheses about `α`, instances included, are part of the
  check), but only a confirmed check is reported (a refuted one is not conclusive: the model restricted to
  the elements it names need not satisfy an `∃` hypothesis).
* **Proofs, where `decide` does not decide** (`Cex.proveParts`): a part without a `Decidable`
  instance (a quantifier over `Int`, the `∀ x, ¬B` of an `∃` goal, an equality of functions, a
  type without `DecidableEq`), or a `decide` the kernel cannot reduce. First, the decidable parts
  are evaluated: one that fails refutes the model. Then the tactics `grind` and `smgmt` try, in
  this order, to prove the conjunction of the parts (a counterexample: the claim is built from
  that proof and type-checked) and the negation of each part (a hypothesis fails, or the goal holds: not a counterexample). The proof must be closed
  (no metavariables, no `sorry`) and is type-checked by the kernel against the statement, as
  `decide` (`Environment.addDeclCore`, discarded environment); `collectAxioms` must find only
  `propext`, `Classical.choice` and `Quot.sound` (no `sorryAx`, no `Lean.ofReduceBool`, no user
  axiom). The tactics run in the empty local context (the statement is closed; the goal's
  hypotheses must not leak in), with `Elab.async false` and `debug.skipKernelTC false` (their
  auxiliary lemmas are kernel-checked when they are added, not in a background task), and
  everything they do — auxiliary declarations, messages, metavariables — is discarded. `smgmt`
  runs without counterexamples (no recursion), without trust, without `smt.dump`, and with cvc5
  (`smt.solver`, `smt.solverArgs` reset: z3's answers are replayed through instances, which
  failed where cvc5's certificate did not). The attempts share what is left of
  `smt.counterexampleTimeout` (each gets an equal share of the time left for the attempts left,
  also as `smgmt`'s `smt.timeout`/`smt.budget`; a tactic is interrupted at its share). Which
  tactic decided is traced (`trace.smgmt.counterexample`), not shown: the guarantee is the same,
  a kernel-checked proof. Without a proof the reason stays `decide`'s ("has a quantifier over
  `Int` (no `Decidable` instance)").
* **After `unknown`** (`smt.counterexampleUnknownTimeout`, 2000 ms; 0: off): when an attempt's
  final answer is `unknown`, the attempt records its problem and a candidate search
  (`Budget.unknownRef`), which runs only if the whole call then fails with exactly that message
  (`evalSmtCore`): never on a proof, never on the `unsat` path, and not when the budget's
  exhaustion is the message. The candidates, each solver call an equal share of what is left of
  the limit: the problem with SMT-LIB datatypes (if it has abstract inductive types, as above)
  with z3 and with cvc5 `--finite-model-find`, then the same problem with cvc5
  `--finite-model-find` (unless the answer already had it) and with z3; a model is read after
  `sat` or `unknown` (z3 has none after its time limit). A candidate's check gets what is left of
  `smt.counterexampleTimeout` after the solver limit. Only a **confirmed** candidate is shown,
  with the usual message (a kernel-checked counterexample: the goal is false); a candidate that
  is not a counterexample, or not checked, leaves the `unknown` message (traced,
  `trace.smgmt.counterexample`). So a failing call takes at most
  `smt.counterexampleUnknownTimeout + smt.counterexampleTimeout` longer. Goals whose problems
  need the lemma library's quantified facts (`xs ++ ys = ys ++ xs` with `smt`) usually stay
  `unknown`: the solvers find no model of those within the limit.
* **Why the preprocessed goal**: every preprocessing step keeps counterexamples. Introduced
  binders are the goal's variables; a destructured `∃`-hypothesis keeps its witness (shown, as
  `w✝`); clauses are equivalent to the hypothesis they replace; a split goal's hypotheses imply
  the original ones and its target implies the original target; an `∃`-goal is `False` with the
  hypothesis `∀ x, ¬B` (whose quantifier is usually not decidable, but often proved: see the
  proofs above); normalisation's skolem functions are locals whose values the model gives.
* **Time limit**: the whole check runs under `smt.counterexampleTimeout` (`withDeadline`, without
  charging heartbeats), and the kernel checks the cancellation token: the evaluation of
  `((List.range 2000).all fun i => (List.range 2000).all fun j => i * j + n + 1 != 0)` is
  interrupted (a 1-s limit: the whole call takes 1.4 s; with limits of 5, 10, 20 s the kernel
  returns after 6.5, 13, 26 s, freeing its caches; it had 7 GB resident after 20 s).
  `Tests/Counterexample.lean` checks the 1-s case.
* **Native evaluation** (`smt.counterexampleNative`): `decide P` is compiled and run, as `decide
  +native` does (`addAndCompile` and `evalConst`, inside `withoutModifyingEnv`, the declaration
  name generator restored), but without its axiom: nothing is added to the environment. It
  trusts the compiler (and the compiled code of everything `P` uses), and it **cannot be
  interrupted**: a native evaluation ran for 365 s despite a 2-s cancellation token, so
  `smt.counterexampleTimeout` does not bound it.

Messages (`Tests/Counterexample.lean`):
```
smt: the goal is false: kernel-checked counterexample
  α := Fin 3
  f := fun x => if x = 0 then 1 else 2
  a := 0
  b := 1
smt: the solver's model is not a counterexample in Lean: hypothesis `h` fails at
  a := 0
the solver assumed
  double a = 5
hint: the solver did not know a fact that holds in Lean (…): give it more facts, e.g. `smt [lemma]`
smt: the solver found a counterexample, not checked: value of an abstract type `List Int`
  xs := l₀
  ys := l₁
  (l₀, l₁: distinct elements of `List Int`)
the solver assumed
  xs.length = 3
  (xs ++ ys).length = 0
```

### Extending: teaching `smt` about things outside its theory

Three levels, from no code to meta-programming (`Smgmt/Attr.lean`, `Smgmt/Theory.lean`,
`Smgmt/Translate.lean`; every example below is in `Tests/Extension.lean`). Everything can be
declared in the file that uses it, attributes can be `local`/`scoped`, and the solver stays
untrusted: an interpretation only has to be *replayable*, the kernel checks the proof.

**1. Facts (abstract, no code).** `attribute [smt] f₁ f₂ …` (theorems; definitions = their
equations; inductive predicates = their constructors). Unknown types become sorts and their
functions uninterpreted symbols (`Std.HashMap K V`, `insert`, `m[k]?`).
* *Relevance:* facts given in `smt [...]` are always used; `@[smt]` facts are filtered (step 2
  above). Facts registered in the current file (the user's own theory) are followed for two more
  rounds; facts about the constructors of a type (exhaustiveness `l = red ∨ l = yellow ∨ l = green`,
  `some a ≠ none`) are relevant whenever the type occurs; `@[smt always]` exempts a fact;
  `@[smt guarded]` keeps a fact only when the constants it needs occur (premises and left-hand
  side of a rewrite rule, else all), not merely when it shares one with the problem (the default
  library's additions from core's `@[grind]` set).
* *Handled automatically:* instance arguments that are propositions (`[EquivBEq α]
  [LawfulHashable α]`, so the `Std.HashMap` lemma library works as is) are discharged by instance
  synthesis (`[Nonempty α]` also from a local `x : α`); proof arguments are erased (`a[i]'h`, `xs.set i v h`, hypotheses `∀ j (h : j <
  a.size), 0 ≤ a[j]`); an equality of proofs (`h1 = h2`, `HEq h1 h2` of one proposition) is
  `true` and `h1 ≠ h2` is `false`, by proof irrelevance; type indices (`n` in `Fin.isLt : ∀ {n} (i : Fin n), ↑i < n`) are
  instantiated like types; lambdas get β-axioms (`xs.filter (fun x => x > 0)`); arithmetic on
  literals is evaluated (`2 ^ 3`, `12 &&& 10`, shifts).
* A given fact that cannot be used is reported: `warning: smt: the given fact … is not used: …`.

**2. Declarative interpretation (no meta-programming).**
```lean
@[smt_inline] def iabs (x : Int) : Int := if x < 0 then -x else x  -- or on an equation `f xs = rhs`
-- the translator unfolds `iabs t` (native `ite`); the replay rewrites with the same equation

attribute [smt_sort "(Set $0)"] MSet                 -- `$i`: the i-th explicit type argument
attribute [smt_op "set.member"] MSet.mem             -- a bare symbol: applied to the value arguments
attribute [smt_op "(as set.empty $sort)"] MSet.empty -- `$i`: i-th value argument, `$sort`: its sort
attribute [smt_replay] MSet.mem_ins MSet.mem_empty   -- how the replay (`grind`) sees the theory

smt_theory memArrays                      -- a bundle; active when one of its constants occurs
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  axiom Mem.clear_eq                      -- PROVED lemmas, sent to the solver, replayed as facts
  replay Mem.rd_wr                        -- rewrite rules for the replay (`simp only … at *`)
  replay_tactic (apply Mem.ext; intro j)  -- tried before `grind` (array extensionality)
```
Value arguments are the explicit ones that are not types, instances or proofs; a template may use
any number of them, and a `$i` beyond them (beyond the explicit arguments of a sort) is rejected
when the attribute is declared. An application the
template does not fit is uninterpreted (`trace.smgmt` says why): an argument of another sort than
its parameter's, or a template that is ill-sorted on the arguments or of another sort than the
application, as far as the sort checker knows its symbols (core, arithmetic, arrays, sets), e.g.
`"select"` on a function of three value parameters, or on one whose application is a function
(over-applied). A partial application (`Mem.rd m` as a function) is a lifted lambda whose
β-axiom uses the template. The replay of a
theory problem rewrites the hypotheses with the theory's `replay` rules, the global
`@[smt_replay]` rules and the `@[smt_inline]` equations used, optionally runs its replay tactic,
and closes the goal with `grind`; the solver's instances of the theory's axioms are replayed like
those of any fact.

**3. Programmatic handlers.** An `SmtHandler` gets the term and sort translators and can add
proved facts to the problem (they are named and replayed like hypotheses):
```lean
@[smt_handler Std.HashMap.insert] def hashMapInsert : SmtHandler := fun ctx e => do
  let (``Std.HashMap.insert, #[_, _, _, _, m, k, v]) := e.getAppFnArgs | return none
  addFact (← mkAppM ``Option.some_ne_none #[v])            -- a proved fact
  let some_v ← ctx.trans (← mkAppM ``Option.some #[v])
  return some (.list [.atom "store", ← ctx.trans m, ← ctx.trans k, some_v])
```
(`none` = not mine; with no constants after `@[smt_handler]` it is called on every term.) Sorts:
`@[smt_sort_handler]` on a `SortHandler`. The original `@[smt_term_handler]` (`TermHandler`, gets
only the term translator) still works (`Tests/ReplayDefs.lean`). The three handler attributes
respect `local`/`scoped` like the others (`attribute [local smt_handler c] h` ends with its
section and is not exported; `Tests/HandlerScope.lean`). Complete example: `bench/ExtHandlers.lean` (`Std.HashMap` ↦ SMT
arrays); the `h_*` preambles of `bench/ext_problems.lean` use levels 2 and 3.

## Layout

* `Smgmt/` — the library (`Smgmt/Core.lean`: all but the keyword `smt`, which
  `Smgmt/SmtSyntax.lean` adds; `Smgmt.lean` imports both). `Smgmt/Lemmas/` holds the standard `@[smt]` lemma sets (`List`,
  `Sublist` / `Perm`, `Option`, `Prod`, `Nat`).
* `Tests/` — toy examples (`lake build Tests`).
* `Bench/` — benchmark problems; `bench/` holds the harness and the separate lean-smt
  sub-project (`bench/leansmt`, Lean v4.36.0, lean-smt `no_mathlib` branch) and the lean-auto + Duper
  sub-project (`bench/leanauto`, v4.36.0, no Mathlib).

## Benchmarks

Current results: checkpoint 3: master's version of 2026-12-14,
all tools, one sequential pass at one commit on an otherwise idle machine (`bench/run.py --jobs 4`,
load ~4, 1 h 27 min), with checkpoint 2's settings; solved counts. smgmt and `grind` run on Lean
v4.37.0-rc1, lean-smt (`no_mathlib` branch, `smt +mono [*, hints]`) and lean-auto (+ Duper) on
v4.36.0 (the same builds as at checkpoint 2). Our library is precompiled to native code
(`precompileModules`); lean-smt's cvc5 FFI is native too. Times are net of imports. Best lean-smt =
`smt` / `smt +trust`, best lean-auto = z3 / cvc5 (trust) or Duper (proof); "proof / trust" =
reconstructing / trusting the solver.

| suite | problems | `smt` | `smt` (`smt.trust`) | `grind` | best lean-smt (proof / trust) | best lean-auto (Duper / trust) |
|---|---:|---:|---:|---:|---:|---:|
| own suite, hints (`bench/problems.lean`) | 61 | **59** | **59** | 54 | 37 / 44 | 22 / 59 |
| own suite, default lemma DBs | 61 | **59** | **59** | 53 | 37 / 44 | 22 / 59 |
| lean-smt's test suite (`bench/xeval_problems.lean`, `lsmt_*`) | 130 | **130** | **130** | 115 | 120 / 121 | 80 / 123 |
| grind's test suite, v4.37.0-rc1 sample (`gt_*`) | 142 | 130 | 130 | **136** | 59 / 67 | 42 / 83 |
| SMT-LIB 2024 UFLIA, verification families (`bench/smtlib_problems.lean`, 30 s) | 81 | **73** | **76** | 46 | 45 / 45 | 24 / 61 |
| scaling families, n = 1…256 (`bench/scaling_problems.lean`, 60 s) | 72 | **61** | **65** | 40 | 47 / 49 | 5 / 62 |
| extensibility, hints (`bench/ext_problems.lean`) | 74 | **73** | **73** | 55 | 40 / 45 | 41 / 60 |
| extensibility, registered handlers | 74 | **73** | **73** | 68 | 21 / 26 | 32 / 56 |

Median time on solved problems: smgmt 0.07–0.22 s (SMT-LIB 0.33 s, trust 0.18 s), `grind`
0.02–0.04 s (0.24 s), lean-smt 0.28–0.68 s (1.29 s), lean-auto trust 0.18–0.30 s (0.44–0.46 s).
These times are wall-clock to the end of the file's last command, minus an import-only baseline
measured the same way (below, *Timing*: unlike checkpoint 2's, they no longer include the 0-or-80 ms
cost of the process exit). Total time on the problems solved at both checkpoints, smgmt: own suite
7.6 → 4.3 s, xeval 44.6 → 23.6 s, SMT-LIB 218.8 → 52.2 s, scaling 85.4 → 52.6 s.

Veil (`#check_invariants` of its 24 examples, 1653 VCs, Lean v4.35.0, this branch (`lean-v4.35.0`), version of 2026-12-14,
Veil `smgmt-pr` c596f35e; `bench/veil-main/run.py`, `veil.smt.timeout 10`, `LEAN_NUM_THREADS=2`,
three files at a time on 8 cores, the same settings as the previous Lean v4.35.0 run; time per VC =
Veil's `totalTime` of the VC and its TR alternative, all VCs):

| config | proved | median VC s | p90 VC s | total VC s |
|---|---:|---:|---:|---:|
| smgmt (`veil.smt.backend "smgmt"`, `auto`) | **1652** | 0.141 | 0.344 | **309** |
| lean-smt, reconstructing (`veil.smt.trust false`) | 1650 | 0.076 | 0.414 | 427 |
| lean-smt, trusted (Veil as shipped) | 1649 | 0.053 | 0.192 | 309 |

smgmt misses VerticalPaxos `propose_choosable_proposal` (time budget; as in the previous run),
lean-smt both VerticalPaxos `join_round_*choosable*` VCs and SCP
`receive_accept_commit_intertwined_safe` (`unknown`; in the previous run the latter was still a
manual proof in Veil, which its `smgmt-pr` branch has dropped because smgmt proves it), and lean-smt
trusted also `propose_choosable_proposal`.

Compared with checkpoint 2, smgmt gained 1 problem on the own suite (`hard_nonlinear`, both modes:
the certificate route), 3 / 2 on xeval (proof / trust: `gt_11515_L43`, `gt_constProp_L300`,
`gt_constProp_L360`) and 2 on SMT-LIB (`Typeof_ctor`, `FormalParaDeclVec_007`), and lost none. The
other tools solved the same problems as at checkpoint 2, except lean-auto trust (z3 and cvc5), which
gained two SMT-LIB problems that it solves at 21–27 s of the 30-s limit (the machine was quieter).

### Checkpoint 2 (history)

Checkpoint 2 at master 2f01b30, all tools, one sequential pass at one commit
(`bench/run.py --jobs 4`, load ~4-9), solved counts; Veil re-run for smgmt after the fix of its
relevance regression (master 0ae8f3c). Same toolchains and tools as checkpoint 3.

| suite | problems | `smt` | `smt` (`smt.trust`) | `grind` | best lean-smt (proof / trust) | best lean-auto (Duper / trust) |
|---|---:|---:|---:|---:|---:|---:|
| own suite, hints (`bench/problems.lean`) | 61 | **58** | **59** | 54 | 37 / 44 | 22 / 59 |
| own suite, default lemma DBs | 61 | **58** | **59** | 53 | 37 / 44 | 22 / 59 |
| lean-smt's test suite (`bench/xeval_problems.lean`, `lsmt_*`) | 130 | **130** | **130** | 115 | 120 / 121 | 80 / 123 |
| grind's test suite, v4.37.0-rc1 sample (`gt_*`) | 142 | 127 | 128 | **136** | 59 / 67 | 42 / 83 |
| SMT-LIB 2024 UFLIA, verification families (`bench/smtlib_problems.lean`, 30 s) | 81 | **71** | **76** | 46 | 45 / 45 | 24 / 59 |
| scaling families, n = 1…256 (`bench/scaling_problems.lean`, 60 s) | 72 | **61** | **65** | 40 | 47 / 49 | 5 / 62 |
| extensibility, hints (`bench/ext_problems.lean`) | 74 | **73** | **73** | 55 | 40 / 45 | 41 / 60 |
| extensibility, registered handlers | 74 | **73** | **73** | 68 | 21 / 26 | 32 / 56 |

Median time on solved problems: smgmt 0.13–0.28 s (SMT-LIB 0.77 s, trust 0.58 s), `grind`
0.04–0.07 s (0.30 s), lean-smt 0.46–0.95 s (1.32 s), lean-auto trust 0.24–0.38 s (0.81–0.89 s).
These times are wall-clock to the process exit (minus an import-only baseline), which carries a
kernel cost of 0 or ~80 ms by chance (*Timing*); differences of < 0.1 s between tools on small
problems are within it.

Veil (`#check_invariants` of its 24 examples, 1476 SMT VCs, 10 s solver limit; `bench/veil/`):

| config | proved | median VC s | p90 VC s | total VC s |
|---|---:|---:|---:|---:|
| Veil stock (lean-smt, trust) | 1476 (100%) | 0.08 | 0.19 | 247 |
| lean-smt trust / reconstruct | 1476 / 1476 | 0.08 / 0.17 | 0.17 / 0.36 | 231 / 390 |
| smgmt `smt` (reconstruct) | **1476 (100%)** | 0.09 | 0.33 | 305 |
| smgmt `smt` (`smt.trust`) | **1476 (100%)** | **0.07** | **0.13** | **138** |

(`--jobs 4 --workers 1`; Veil's whole VC time. smgmt rows: the re-run after the
relevance fix, the other rows: the checkpoint-2 run, same settings and Veil build.)

Compared with checkpoint 1 (master 38e09fb), smgmt gained 1 problem on the
own suite (`hard_pigeonhole`), 29 on xeval and 8 / 5 on SMT-LIB (proof / trust), and lost one
(`scale_cases_256`, trust). Checkpoint 2 itself had lost 6 / 3 Veil VCs (1470 / 1473: Paxos
`decide_coherence` and FloodSet `advanceRound`: solver `unknown` or reconstruction failure), because
`Nonempty` / `Inhabited` made the list library relevant to every VC (step 2). With that fixed (and
the speculative attempt given at least 4 s, step 0) all 1476 are proved, in less total time than at
checkpoint 2 (ours 457 → 305 s, trust 173 → 138 s; checkpoint 1: 319 / 132 s).

**Robustness.** A call cannot run away: it has one wall-clock budget for all its solver calls and
replay stages (`smt.budget`, default 2 × `smt.timeout`; *Time budget* above), and its `grind`
stages do not charge heartbeats to the declaration. Cancellation (the editor re-elaborating a
command) kills the running solvers and ends the call. Each solver process has a memory cap
(`smt.solverMemory`, default 4096 MB; running out counts as `unknown`), no core dumps, and dies
with the Lean process (`setpriv --pdeathsig`); losers of a race, solvers at their time limit and
solvers of a call that throws are killed and reaped before the call returns, and the threads that
read their output are joined (`Tests/Processes.lean`). See the options at the top.

**Timing.** The exit of a Lean process that imports the library (~12 500 mappings, oleans and
shared libraries) costs ~80 ms of kernel time after `exit_group`, or nothing when the kernel
happens to tear the address space down in a worker thread: on Linux 6.16+, if the process exits
within ~10–20 ms of a resize of its private futex hash (the first time it starts its 6th or 10th
thread), the last reference to the address space is dropped from an RCU callback. Which
case a one-problem process gets depends on when its threads are started, not on the proof: with
`smt.portfolio` (one thread fewer per solver call) 29/30 isolated runs of a tiny problem paid the
80 ms, without it 14/30, the import-only file 28/30, while the time to the end of the last command
was the same (median 614 / 615 ms). A file with several `smt` calls practically always pays it
(the hash reaches its final size at the first call). `bench/run.py` now stops the clock at the end
of the file's last command (a final `#eval` prints `IO.monoNanosNow`), in the problem files and
the baseline alike (checkpoint 3 on); checkpoint 2's numbers include the exit.

**Time budget** (paired runs, `--interleave --jobs 2`: the version that
introduced `smt.budget` vs. the one before it, `ours-base`, interpreted as it was; time-to-fail = time of the unsolved problems,
a harness timeout counts as its limit):

| suite | solved before → after | median solved (s) | time-to-fail median / max (s) |
|---|---:|---:|---:|
| own suite, hints | 57 → 57 | 0.15 → 0.14 | 5.3 / 10.5 → 5.3 / 10.4 |
| lean-smt + grind tests | 228 → 228 | 0.14 → 0.12 | 10.4 / 11.0 → 10.3 / 11.0 |
| SMT-LIB (`--timeout 30`) | 64 → 64 | 0.54 → 0.49 | 30.1 (9 harness timeouts) / 30.1 → 20.3 / 30.1¹ |
| scaling (`--timeout 60`) | 61 → 61 | 0.22 → 0.19 | 11.5 / 30.6 → 10.8 / 20.9 |

¹ `SES_Sx_IsBool`: `smt` succeeds after 12 s, but the kernel check of the proof exceeds the
harness limit. Total time on solved scaling problems: 117 s → 64 s (`scale_unroll_256`: 52 s → 17 s).
Where every phase ends at its own limit (most failures: the solver's `unknown` after `smt.timeout`),
nothing changes; the budget cuts the long tail (SMT-LIB: 9 calls of ≥ 30 s now fail at 20 s).
Runs before merging the extensibility work also had the
variants `ours-alt` (`smt.normalizeFirst true`: same solved counts, but SMT-LIB median 0.97 s
and `InstanceOfExpr_203` lost, `Fundamental_Theorem` gained) and `ours-interp` (the library
interpreted: `scale_unroll_256` exceeds the budget); a preliminary run had the first variant
(normalised attempt always first when there are nested quantifiers: SMT-LIB time-to-fail median
21 s instead of 12 s, 2 problems lost).

**Whole goal first, skolems mapped back** (`smt.pipeline "whole"`, `smt.mapSkolems`; paired with
master ce1969b, `smt.pipeline "split"` being its behaviour):
on the 20 slow Veil goals (`bench/veil-main/slow`, 2 runs each, medians) 20/20 solved in 23.9 s
of tactic time instead of 30.0 s; the whole goal alone (`smt.wholeFallback false`) solves 13 of
them in 14.0 s (ReliableBroadcast `node_recv2_*`: 0.2–0.4 s instead of 1.1–2.4 s, FloodSet
`node_round2_settled` 1.5 s instead of 6.0 s), the other 7 fall back (0.3–2.6 s more each).
veil-mini (83 VCs): 83/83, total VC time 56.2 s instead of 60.9 s, median 0.24 s instead of 0.36 s.

**Skolems** (`smt.mapSkolems`, `Smgmt/Reconstruct.lean`: `skolemTerm`, `nestedInstanceLemmas`,
`subformulaSkolemLemmas`; `Tests/SkolemMap.lean`). With `--print-skolem-definitions`, cvc5 prints
a skolem as `(@quantifiers_skolemize (forall ((x₁ σ₁) … (xₙ σₙ)) φ) i)`: the `i`-th witness of
`∃ x₁ … xₙ, ¬φ`, introduced when `¬∀ x⃗, φ` became true — an `∃` of a hypothesis, a `∀` of the
negated goal or of a premise, at an instance of the enclosing quantifiers (cvc5 skolemises lazily,
per instance: there are no skolem *functions*), `φ` being cvc5's rewritten form, possibly with
other skolems and instance terms. Its other quantifiers (`(instantiations (forall …) …)` that are
not our prenex facts) are the nested quantifiers of our formulas. Both keep the unique names of
our bound variables (`q!33`); the translation records each quantifier below a fact's prenex
binders, by its variable's name, with its Lean formula over the enclosing variables (`QuantInfo`).
A variable that cvc5 renamed (`BOUND_VARIABLE_k`: prenexing `∀ v, (∃ q, …) → ∀ N V, …` into one
block, miniscoping copies) is matched to an enclosing or inner quantifier of a named one of its
sort, in the translation's order (`SkMap.qBinders`); the values of the enclosing variables come
from matching our translation against cvc5's formula, application by application
(`SkMap.unify`), and are mapped back by `toLean` (recursively: they may be skolems). Then:
* a skolem is the **canonical witness** of the Lean formula `L` of its variable at those values:
  `ε x, b x` for `L = ∃ x, b x`, with the proved hypothesis `L → b (ε x, b x)`, and
  `ε x, ¬b x` for `L = ∀ x, b x`, with `¬L → ¬b (ε x, ¬b x)` (`Classical.epsilon`, which needs
  `Nonempty`: an instance or a local; the properties hold whatever `L` is, so a wrong match only
  gives a useless hypothesis); a later variable of a block gets the witness of its formula with
  the earlier ones' witnesses substituted;
* an instance at `t` of a nested quantifier is the proved `L → b t` (`∀`), `¬L → ¬b t` (`∃`);
* the closed quantified subformulas of the goal, the hypotheses, the instances and these lemmas
  (two rounds) get their canonical witnesses too: cvc5's miniscoping removes some quantifiers
  instead of skolemising them (`∀ v, ¬A v ∨ G` is `(¬∃ v, A v) ∨ G`), and with proofs
  (`smt.proofInstances`) it reports neither the skolems that only its propositional reasoning
  used nor its `(skolem …)` blocks (without proofs, those are read too).
`grind` connects these to the instances propositionally: `L` occurs in them syntactically. The
replay then has many disjunctive hypotheses over quantified atoms and witnesses that embed whole
formulas: the witnesses are generalised to local constants (`generalizeTerms`), the stage with
quantified subformulas as atoms (`smgmt_abstract_quantifiers`, also below propositional `if`s)
comes first, and before it the solver's unsat core of the replay context as a ground problem
(quantified subformulas as atoms, witnesses as constants) selects the hypotheses, closed by
solver-guided case splits (`groundSplit`; FloodSet's `node_round2_settled`: 76 hypotheses, no
`grind` proof in 3 s, 16 in the minimal core). Everything stays kernel-checked.

Main remaining gaps:
* **grind's own tests:** goals that rely on grind's built-in theories (rings, AC, `Fin`/`Array`,
  `match`) or on lemma coverage we lack.
* **if-chains of 16 or more (`scale_cases`):** cvc5 proves them, but grind's case splitting is
  exponential during replay.
* **instances that cannot be replayed:** skolems other than cvc5's quantifier skolems, z3's
  skolems; whole-goal replays where cvc5's reasoning used rewritings we do not mirror (those fall
  back to the split and normalised problems).
* **non-linear problems beyond the helper facts.**
