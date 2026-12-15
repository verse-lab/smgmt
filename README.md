# smgmt: (yet another) SMT for Lean 4

`smt` is a Lean 4 tactic that hands the goal to an SMT solver (cvc5 and z3) and then rebuilds
the solver's reasoning as a Lean proof. It is aimed at software-verification goals: arithmetic,
quantifiers, your own definitions and data types, and anything else as uninterpreted functions.
No Mathlib needed.

**The solver's answer is never trusted.** SMT solvers and Lean-to-SMT translations both have
soundness bugs, cvc5 and lean-smt's translation included, and an SMT encoding can differ from
Lean's semantics in corner cases. Trusting them makes it easy to "prove" `False`. So smgmt
treats the solver as an untrusted oracle and **always reconstructs a proof that the Lean
kernel checks**. A bug in the solver or in our translation can only make `smt` fail, never
prove something false.

## Installation

1. **Lean.** smgmt is tagged by Lean version, as Mathlib is: tag `v4.37.0-rc1` for
   `leanprover/lean4:v4.37.0-rc1` (branch `master`), and tag `v4.35.0` for Lean v4.35.0 (branch
   `lean-v4.35.0`, the same tactic). Use the tag of your project's Lean version.
   This is branch `lean-v4.35.0`. How it differs from `master` is listed in
   [DETAILS.md](DETAILS.md#v435-differences).
2. **Add the dependency** to your lakefile:
   ```toml
   [[require]]
   name = "smgmt"
   git = "https://github.com/verse-lab/smgmt"
   rev = "v4.35.0"       # the tag of your Lean version, e.g. "v4.37.0-rc1"
   ```
   or, in `lakefile.lean`: `require smgmt from git "https://github.com/verse-lab/smgmt" @ "v4.35.0"`.
3. **Install the solvers**: [cvc5](https://github.com/cvc5/cvc5/releases) (tested with 1.3.2) and
   [z3](https://github.com/Z3Prover/z3/releases) (tested with 4.13.3). They must be on `PATH`, or
   set `SMT_CVC5_PATH` / `SMT_Z3_PATH`.

## Usage

```lean
import Smgmt

example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smt

def double (n : Nat) : Nat := 2 * n
theorem double_pos (n : Nat) (h : 0 < n) : 0 < double n := by unfold double; omega

example (a : Nat) (h : 0 < a) : 1 < double a + 1 := by smt [double]       -- unfold `double`
example (a : Nat) (h : 0 < a) : 0 < double a := by smt only [double_pos]  -- only these facts
```

* `smt` uses the goal, all hypotheses in the context, and the registered `@[smt]` lemmas that
  are relevant to the goal.
* `smt [a, b, …]` adds lemmas, definitions (their equations are used) and proof terms. A local
  that is not a proof (`x : Nat`, `p : Prop`) is not a fact: `smt [x]` is an error.
* `smt only [a, b, …]` uses the hypotheses and exactly the listed facts.

When `smt` fails, it says why:
* the solver said **`sat`**: the goal does not follow from the facts it was given. It may be
  false, or a lemma may be missing. `smt` shows a **counterexample** (below);
* the solver said **`unknown`** or ran out of time (a counterexample is shown if a candidate
  model passes the kernel's check);
* the solver proved the goal, but **reconstruction failed**. The goal is then not closed.

## Counterexamples

```lean
example (a b : Int) (h : a > 2) : a < b := by smt
-- error: smt: the goal is false: kernel-checked counterexample
--   a := 3
--   b := 0
```

When the solver says `sat`, `smt` asks it for a model and shows the values of the goal's
variables, functions (also SMT arrays) as `fun x => if x = 0 then 5 else 7`. Then it
substitutes them into the goal and lets the Lean kernel evaluate the hypotheses and the goal with
`decide`; where `decide` cannot (a quantifier over `Int`, an `∃` goal, an equality of functions),
the kernel checks a proof by `grind` or by `smt` itself instead. One of three things is reported:
* **kernel-checked counterexample**: the goal is false;
* **not a counterexample in Lean**: a hypothesis fails at these values, or the goal holds. The
  solver did not know some fact, such as a lemma or a definition to unfold. Give it more facts.
  Or a variable has no value at the solver's values (`i : Fin 0` at `n := 0`: the solver's types
  are never empty). Values of variables the solver did not see are chosen by `smt` (so that the
  types of the others have values) and marked "(not from the solver)";
* **not checked**, with the reason: a value of an abstract type (`String`), a quantifier over
  an infinite type or no `Decidable` instance (and no proof found), a function without a
  definition, or the time limit.

An abstract type `α : Type` of the goal is checked as `Fin n`, with the model's `n` elements
(`ULift (Fin n)` for `α : Type u`). Values of `List`, `Option`, `Prod` and your inductive types
come from the model of the same problem with SMT-LIB datatypes (`[1, 2]`, `some 3`, `(1, 0)`).

## What it understands

* **Logic:** `∧ ∨ ¬ → ↔`, `if then else`, `=`, `∀` and `∃`, `Prop` and `Bool`.
* **Arithmetic:** `Int` and `Nat` (with Lean's truncated subtraction and division by zero),
  `Rat` (as SMT `Real`), and `BitVec w` for a numeral `w`.
* **Your definitions**, given as `smt [f]` or registered with `@[smt]`: used through their
  equations, including `match` equations. `@[smt_inline]` unfolds a definition instead. Lambdas,
  `let` and structure projections are handled.
* **Your inductive types and structures:** constructors, injectivity, distinctness, and
  exhaustiveness for enumerations.
* **Everything else** becomes an abstract type with uninterpreted functions, for example
  `Std.HashMap K V` with `insert` and `m[k]?`. Give the facts you need as lemmas.
* **A standard lemma library** for `List`, `Option`, `Prod` and `Nat`, registered with `@[smt]`.

## Registering lemmas: `@[smt]`

```lean
structure Account where
  balance : Int
def deposit (acc : Account) (x : Int) : Account := ⟨acc.balance + x⟩

@[smt] theorem deposit_balance (acc : Account) (x : Int) :
    (deposit acc x).balance = acc.balance + x := rfl

example (acc : Account) (x : Int) (hx : 0 < x) :
    acc.balance < (deposit acc x).balance := by smt
```

* `attribute [smt] f₁ f₂` registers existing theorems. For definitions it registers their
  equations, and for inductive predicates their constructors. `local` and `scoped` work as
  usual.
* `smt` sends a registered lemma to the solver only when the lemma is relevant to the goal.
  `@[smt always]` always sends it; `@[smt guarded]` sends it only when all the constants it
  needs occur in the goal.
* A lemma given in `smt [...]` that cannot be used is reported as a warning.

## Options

| option | default | meaning |
|---|---|---|
| `smt.timeout` | 10 | seconds per solver call |
| `smt.budget` | 2 × `smt.timeout` | seconds for the whole call, reconstruction included |
| `smt.solver` | `"cvc5"` | main solver; z3 is raced alongside it (`smt.portfolio`) |
| `smt.reconstruction` | `"auto"` | how the proof is rebuilt: `"proof"` replays cvc5's proof certificate step by step, `"instances"` replays the solver's quantifier instances and closes the rest with `grind`, `"auto"` picks per problem (certificate for large problems, instances for small ones, falling back to the other) |
| `smt.solverArgs` | `""` | extra solver options, for example `"--finite-model-find"` |
| `smt.dump` | `""` | file to write the SMT-LIB query to |
| `smt.counterexample` | true | show a counterexample when the solver says `sat` |
| `smt.counterexampleTimeout` | 5000 | milliseconds for checking it with the kernel |
| `smt.counterexampleUnknownTimeout` | 2000 | after `unknown`: milliseconds for asking solvers for a candidate model, shown only if the kernel confirms it (0: off) |
| `smt.counterexampleNative` | false | check it with compiled code instead (`decide +native`): trusts the compiler, and cannot be interrupted |
| `trace.smgmt` | false | what the tactic does; `trace.smgmt.profile` gives the time per step |

The default time limits are short, so failures come fast while you develop. For hard goals, set
larger ones, for example `set_option smt.timeout 60 in`.

## Next to lean-smt (e.g. in Veil), and in modules

lean-smt also has a tactic called `smt`. To use both in one project, import **`Smgmt.Core`**
instead of `Smgmt`. It provides the same tactic, named `smgmt`, and leaves `smt` to lean-smt:

```lean
import Veil               -- or anything else that imports lean-smt
import Smgmt.Core

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt
```

The library uses Lean's module system, so both `module`s and ordinary files can import it
(`public import Smgmt.Core` in a `module`).

## Extending

To teach `smt` about something outside its theories, there are three levels:

1. **Facts:** `@[smt]` lemmas about the abstract type, as above.
2. **Mapping to SMT theories**, without meta-programming: `@[smt_sort]` and `@[smt_op]` map a type
   or function to an SMT-LIB sort or operator, `@[smt_inline]` unfolds a definition, and
   `smt_theory` bundles all of these.
3. **Handlers:** `@[smt_handler]` is Lean code that translates terms itself.

An interpretation only has to be replayable; the kernel still checks every proof. Examples are in
`Tests/Extension.lean` and in [DETAILS.md](DETAILS.md#extending-teaching-smt-about-things-outside-its-theory).

## Debugging: `smt.trust`

`set_option smt.trust true` closes the goal as soon as the solver says `unsat`, through the
axiom `Smgmt.smtTrusted`, without reconstruction. **This is unsound, and it is for debugging
only**, for example to tell whether a failure comes from the solver or from the
reconstruction. It warns on every use, and `#print axioms` lists `Smgmt.smtTrusted` in every
theorem that depends on it.

## Results

All numbers are for proofs the kernel checks.

* **Veil** (all 24 `#check_invariants` examples, 1653 VCs, on Lean v4.35.0): smgmt proves 1652 in
  309 s; lean-smt with proof reconstruction proves 1650 in 427 s. smgmt also makes 5 manual
  proofs in the examples unnecessary.
* **Benchmark suites**, as the number of problems solved:

  | suite | problems | `smt` | `grind` | lean-smt | lean-auto (Duper) |
  |---|---:|---:|---:|---:|---:|
  | own suite (lists, arithmetic, quantifiers) | 61 | **59** | 54 | 37 | 22 |
  | lean-smt's test suite | 130 | **130** | 115 | 120 | 80 |
  | grind's test suite (sample) | 142 | 130 | **136** | 59 | 42 |
  | SMT-LIB UFLIA, verification families | 81 | **73** | 46 | 45 | 24 |
  | scaling families | 72 | **61** | 40 | 47 | 5 |
  | extensibility (user types and theories) | 74 | **73** | 55 | 40 | 41 |

Setups, timings and the history of these runs are in [DETAILS.md](DETAILS.md#benchmarks).

## Limitations

* Counterexamples are values from the solver's model. Quantifiers over infinite types are
  checked only if `grind` or `smt` proves them, and with `smt only []` the solver does not know
  `List.length` or `++`, so many counterexamples cannot be checked in Lean, or are not
  counterexamples there. Goals over lists that need the lemma library usually end `unknown`,
  without a counterexample.
* Reconstruction can fail where the solver succeeds, for example on long chains of `if`s (16 or
  more) and on some non-linear arithmetic.
* On goals that need `grind`'s built-in theories (rings, `Fin`, `Array`), `grind` is often
  better.

## More

* [DETAILS.md](DETAILS.md): all options, the reconstruction pipeline, the extension API,
  benchmarks.
* [docs/proof-reconstruction.md](docs/proof-reconstruction.md): how cvc5's proof certificates are
  replayed.
* `Tests/`: small examples of every feature (`lake build Tests`).

## License

smgmt is licensed under the [Apache License 2.0](LICENSE), copyright 2026 Vasilii Nesterov. Its
benchmarks include third-party problems (SMT-LIB under CC BY 4.0; tests of lean-smt and Lean,
and goals from Veil's examples, under Apache 2.0; one Veil goal also comes from an
MIT-licensed specification): see [NOTICE](NOTICE).
