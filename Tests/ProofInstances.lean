import Smgmt
-- (these tests are about the instance replay)
set_option smt.reconstruction "instances"
-- (v4.35 branch: these tests are about skipping the ground check of the proof's instances, which
-- `smt.groundCheckProofInstances` (default true there) does not do)
set_option smt.groundCheckProofInstances false
/-! The instances of cvc5's proof (`smt.proofInstances`): with `--produce-proofs`, cvc5 reports
only the quantifier instantiations its refutation uses; if they can all be replayed, the ground
check (a second solver call) is skipped (`proofInstancesSuffice`, `Smgmt/Tactic.lean`). -/

open Lean Smgmt

namespace SmgmtTests.ProofInstances

/-- E-matching instantiates `H0` at all six `P i`; the refutation needs `H0` and `H1` at 1 and 2. -/
def script : String := "(set-logic ALL)
(declare-fun P (Int) Bool)
(declare-fun Q (Int) Bool)
(declare-fun R (Int) Bool)
(assert (! (forall ((x!0 Int)) (! (=> (P x!0) (Q x!0)) :qid H0)) :named H0))
(assert (! (forall ((x!1 Int)) (! (=> (Q x!1) (R x!1)) :qid H1)) :named H1))
(assert (! (and (P 1) (P 2) (P 3) (P 4) (P 5) (P 6)) :named H2))
(assert (! (or (not (R 1)) (not (R 2))) :named H3))
(check-sat)
(get-unsat-core)
"

/-- The declarations and assertions of a script. -/
def parts (s : String) : Array SExpr × Array SExpr :=
  match SExpr.parseAll s with
  | .ok xs => (xs.filter fun | .list (.atom c :: _) => c.startsWith "declare" | _ => false,
      xs.filter fun | .list (.atom "assert" :: _) => true | _ => false)
  | .error _ => (#[], #[])

def nInsts (r : SolverResult) : Nat := r.insts.foldl (· + ·.2.size) 0

-- without proofs, every instance tried (8); with them, those of the proof (4), which suffice
#eval show IO Unit from do
  let plain ← runSolver .cvc5 10000 script (memMB := 4096)
  let r ← runSolver .cvc5 10000 script (extra := proofArgs) (memMB := 4096)
  unless plain.status == "unsat" && r.status == "unsat" do
    throw <| IO.userError s!"status: {plain.status} {r.status}"
  unless nInsts plain == 8 && nInsts r == 4 do
    throw <| IO.userError s!"instances: {nInsts plain} without proofs, {nInsts r} with"
  let (decls, asserts) := parts script
  let fb := FactBinders.ofProblem decls asserts
  let r := { r with fromProof := true }
  unless proofInstancesSuffice fb asserts r (fb.forFacts r) do
    throw <| IO.userError "the proof's instances should suffice"
  -- (not an answer of a proof: the ground check decides)
  if proofInstancesSuffice fb asserts plain (fb.forFacts plain) then
    throw <| IO.userError "instances not from a proof"

-- not when cvc5 refutes a quantified core fact without an instance (variable elimination turns
-- `∀ x, x ≥ 0 → x < 0` into `false`), nor for an instance with a skolem
#eval show IO Unit from do
  let s := "(set-logic ALL)
(declare-fun P (Int) Bool)
(assert (! (forall ((x!0 Int)) (! (=> (>= x!0 0) (< x!0 0)) :qid H0)) :named H0))
(check-sat)
(get-unsat-core)
"
  let r ← runSolver .cvc5 10000 s (extra := proofArgs) (memMB := 4096)
  unless r.status == "unsat" && r.core.contains "H0" && nInsts r == 0 do
    throw <| IO.userError s!"{r.status} {r.core} {nInsts r}"
  let (decls, asserts) := parts s
  let fb := FactBinders.ofProblem decls asserts
  let r := { r with fromProof := true }
  if proofInstancesSuffice fb asserts r (fb.forFacts r) then
    throw <| IO.userError "a core fact without instances"
  let (decls, asserts) := parts script
  let fb := FactBinders.ofProblem decls asserts
  let i1 : Array (Array SExpr) := #[#[.atom "1"], #[.atom "2"]]
  let i0 : Array (Array SExpr) := #[#[.atom "1"], #[.atom "@quantifiers_skolemize_1"]]
  let sk : SolverResult :=
    { status := "unsat", core := #["H0", "H1", "H2", "H3"], fromProof := true, insts := #[("H0", i0), ("H1", i1)] }
  if proofInstancesSuffice fb asserts sk (fb.forFacts sk) then
    throw <| IO.userError "an instance with a skolem"
  -- (an arbitrary element is replayable)
  let i0' : Array (Array SExpr) := #[#[.atom "1"], #[.atom "@ground_term_1"]]
  let arb := { sk with insts := #[("H0", i0'), ("H1", i1)] }
  unless proofInstancesSuffice fb asserts arb (fb.forFacts arb) do
    throw <| IO.userError "an instance with an arbitrary element"

/-! More instances than the quick replay takes (18 > `quickReplayMax`), all in cvc5's proof: replayed
without the ground check. -/
/-- [smgmt] ground check skipped: the 18 instances of the solver's proof are replayable -/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example (P Q R : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : ∀ x, Q x → R x)
    (hp : P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10)
    (hr : ¬R 1 ∨ ¬R 2 ∨ ¬R 3 ∨ ¬R 4 ∨ ¬R 5 ∨ ¬R 6 ∨ ¬R 7 ∨ ¬R 8 ∨ ¬R 9) : False := by
  smt

-- (the same with the ground check)
set_option smt.proofInstances false in
example (P Q R : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : ∀ x, Q x → R x)
    (hp : P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 ∧ P 9 ∧ P 10)
    (hr : ¬R 1 ∨ ¬R 2 ∨ ¬R 3 ∨ ¬R 4 ∨ ¬R 5 ∨ ¬R 6 ∨ ¬R 7 ∨ ¬R 8 ∨ ¬R 9) : False := by
  smt

/-! cvc5 refuses some options with proofs that it accepts without (`--sygus`: "sygus not supported
with proofs or unsat cores", while it accepts unsat cores): the problem is solved again without
proofs. -/
/-- [smgmt] solver with proofs: smt: could not parse solver output (solver error: (error "Fatal error in option parsing: sygus not supported with proofs or unsat cores")) -/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
set_option smt.portfolio false in
set_option smt.solverArgs "--sygus" in
example (P Q : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : P 1) : Q 1 := by smt

-- (in a race, z3 answers when cvc5 fails)
set_option smt.solverArgs "--sygus" in
example (P Q : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : P 1) : Q 1 := by smt

/-! The replay of the proof's instances (of the two core lemmas) fails; that of the answer without
proofs succeeds: `grind`'s E-matching in the full context needs instances of lemmas outside the
unsat core, which only that answer has. -/
/-- [smgmt] solver (without proofs): unsat -/
#guard_msgs (substring := true) in
set_option trace.smgmt true in
example {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) (a : α) (l : List α) :
    (l.insert a).all f = (f a && l.all f) := by smt

-- out of memory with proofs, and again without them: `unknown`, reported as such
/-- error: smt: solver returned `unknown` (out of memory, `smt.solverMemory` 30 MB) -/
#guard_msgs in
set_option smt.portfolio false in
set_option smt.solverMemory 30 in
example (P Q : Int → Prop) (h0 : ∀ x, P x → Q x) (h1 : P 1) : Q 1 := by smt

end SmgmtTests.ProofInstances
