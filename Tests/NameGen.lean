import Smgmt
/-! A caller that resets the name generator (a benchmark harness that sets it to `_h.1`
in every attempt), under sequential elaboration.

The reset outlives the declaration: the next declaration's header is elaborated with ids from the
reset generator (`_t.<k>`, `_t.<k+1>`, …), and its proof resets it to `_t.1` again. The ids `smgmt`
then made were those of the header's metavariables: a fresh metavariable already assigned, a
declaration overwritten. In that harness's runs this gave `unknown free variable
_h.3979`, an ill-sorted script and stack overflows, only after particular earlier
declarations; here `B` failed with "`assertHypotheses` failed: The
metavariable below has already been assigned". `smgmt` now makes its ids with a generator of its
own (`withPrivateNGen`). -/
namespace SmgmtTests.NameGen

set_option Elab.async false
set_option linter.unusedVariables false

open Lean Elab Tactic in
/-- What that harness does. -/
elab "reset_ngen" : tactic => setNGen { namePrefix := `_t, idx := 1 }

def op {α : Type} (a b : α) : α := a
theorem op_self {α : Type} (a : α) : op a a = a := rfl
theorem op_absorb {α : Type} (a b : α) : op (op a b) b = op a b := rfl

-- (leaves the generator at `_t.<small>`: `B`'s header gets the ids `smgmt` makes first)
theorem A : True := by reset_ngen; trivial

theorem B (x y z : Int) (n m : Nat) (h1 : x + 1 + 2 + 3 < y * 2 * 3 + z) (h2 : n + 1 + 2 < m * 3 + 4)
    (h3 : (x : Int) + (n : Int) ≤ y - (m : Int)) (h4 : x * x + y * y ≥ 0) (h5 : z - 1 < z + 1)
    (p : Int → Prop) (hp : p (op x x)) : p x ∧ op (op n m) m = op n m := by
  reset_ngen
  smt [op_self, op_absorb]

/-! After the call, the caller's generator is one of the call's own, `_smgmt.<n>.caller` (see
`NameGen3` below for why not the caller's own, advanced). -/
open Lean Elab Tactic in
elab "check_ngen_after_smt" : tactic => do
  setNGen { namePrefix := `_c, idx := 1 }
  evalTactic (← `(tactic| smt))
  let ngen ← getNGen
  unless ngen.idx == 1 && ngen.namePrefix matches .str (.num `_smgmt _) "caller" do
    throwError "caller's name generator: {ngen.namePrefix}.{ngen.idx}"

example (a b : Int) (h : a < b) : a ≤ b := by check_ngen_after_smt

end SmgmtTests.NameGen

namespace SmgmtTests.NameGen2

/-! The caller's generator after the call is the same, `_smgmt.<n>.caller` at its first id,
whatever the call did (here: the certificate route, the instance route, `auto` with either first). Advanced by the number of
ids the call made, a harness that resets the generator (above) got different ids in the next
declaration's header depending on the route the call took: in its sequential runs, `auto`
(smgmt 3f2b180) got corrupted goals where `instances` got intact ones — a protocol VC
with an fvar of another context in an `Int` argument (printed as a type parameter: "ill-sorted
script"), another with a hypothesis it could not translate (the solver's `unknown`). -/
open Lean Elab Tactic in
elab "check_ngen_fixed " t:tactic : tactic => do
  setNGen { namePrefix := `_c, idx := 1 }
  evalTactic t
  let ngen ← getNGen
  unless ngen.idx == 1 && ngen.namePrefix matches .str (.num `_smgmt _) "caller" do
    throwError "caller's name generator: {ngen.namePrefix}.{ngen.idx}"

set_option smt.reconstruction "proof" in
example (a b : Int) (h : a < b) : a ≤ b := by check_ngen_fixed smt
set_option smt.reconstruction "instances" in
example (a b : Int) (h : a < b) : a ≤ b := by check_ngen_fixed smt
example (U : Type) (P : U → Prop) (a : U) (h : ∀ x, P x) : P a := by check_ngen_fixed smt
set_option smt.autoInstancesFirst 0 in
example (U : Type) (P Q : U → Prop) (a : U) (h : ∀ x, P x → Q x) (h' : P a) : Q a := by
  check_ngen_fixed smt

end SmgmtTests.NameGen2

namespace SmgmtTests.NameGen3

/-! Two declarations whose proofs, after the reset, make the same ids up to the `smgmt` call.
With the caller's generator advanced by a fixed `2 ^ 24` ids after the call (smgmt before this
test), the first call left it at `_t.<k + 2 ^ 24>`, so the second declaration's header was
elaborated with the ids from there; the second call left it at the same place, and what the proof
made after it got the ids of the header's metavariables and locals: here "Type mismatch",
the proof's `have`s taking the place of the header's `Int.instLTInt`. A protocol VC after
another of the same action (sequential, the harness resetting the generator): `smgmt` failed with
the solver's `unknown`, then Lean's error recovery reported "type expected <a state field>". Now the
caller goes on with `_smgmt.<n>.caller`, a generator no reset reaches. -/
set_option Elab.async false
set_option linter.unusedVariables false

open Lean Elab Tactic in
elab "reset_ngen" : tactic => setNGen { namePrefix := `_t, idx := 1 }

theorem A (a b : Int) (h : a < b) : a ≤ b ∧ True := by
  reset_ngen
  have h1 : a ≤ b := by smt
  exact ⟨h1, trivial⟩

theorem B (α : Type) (x : α) (a b : Int) (h : a < b) : a ≤ b ∧ x = x := by
  reset_ngen
  have h1 : a ≤ b := by smt
  have h2 : True := trivial
  have h3 : True := trivial
  have h4 : True := trivial
  have h5 : True := trivial
  exact ⟨h1, rfl⟩

end SmgmtTests.NameGen3
