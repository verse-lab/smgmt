import Smgmt
/-! Instance route: instances that cvc5's rewriter uses. cvc5 refutes `∀ x y, f x = y` without
instantiating it in its search: `∀ x, ∀ y, y = f x` is `∀ x, false`, because `∀ y, y = f x` is
false at `y := f x - 1` (variable elimination). The answer reports no instance (the ground check
is `sat`), and without that rewrite cvc5 answers `unknown` (it tries `y := 0` only), so all of
these failed in `instances` mode and in `auto` (whose certificate replay failed too,
`Tests/ProofReconPinned.lean`). Three gaps:
* the instance appears only in the elaborated proof (`--check-proofs`, `Tactic.elaborateArgs`;
  `auto` on a small problem gets it with the certificate);
* it is reported under the inner quantifier `(forall ((y!1 Int)) (= y!1 (@ f x!0)))`, with the
  other binder `x!0` of the fact free: `forFacts` fills such a binder from its own instances, or
  with an arbitrary element (`freeVarElem`; the instance holds for every value), and substitutes
  it in the others (`bindFree`);
* the proof's terms apply functions with `@` (`(@ (@ g x) y)`), which was read as a skolem
  (`SExpr.unSkolemDefs`). -/

open Smgmt

namespace InstancesElaborated

def parse1 (s : String) : SExpr := match SExpr.parseAll s with
  | .ok #[e] => e
  | _ => .atom "?"

-- higher-order application, as in elaborated proofs
#guard (SExpr.unSkolem (parse1 "(@ (@ g x!0) (@ f y!1))")).toString == "(g x!0 (f y!1))"
#guard (SExpr.unSkolem (parse1 "(+ (* (- 1) (@ f x!0)) 1)")).toString == "(+ (* (- 1) (f x!0)) 1)"

def fb : FactBinders := FactBinders.ofProblem
  #[parse1 "(declare-fun f (Int) Int)", parse1 "(declare-fun p (Int) Bool)"]
  #[parse1 "(assert (! (forall ((x!0 Int) (y!1 Int)) (! (=> (p x!0) (= (f x!0) y!1)) :qid H1_h)) :named H1_h))"]

-- the inner quantifier's instance, its free binder `x!0` at an arbitrary element
def inner : String × Array (Array SExpr) :=
  ("(forall ((y!1 Int)) (= y!1 (f x!0)))", #[#[parse1 "(+ (f x!0) (- 1))"]])
#guard (fb.forFacts { status := "unsat", insts := #[inner] }).exact.map (fun (q, ts) => (q, ts.map (·.map toString))) ==
  #[("H1_h", #[#["@ground_term_free!x!0", "(+ (f @ground_term_free!x!0) (- 1))"]])]
-- … and at the instances of `x!0` of another quantifier of the fact (`∀ x, ¬p x`)
#guard (fb.forFacts { status := "unsat", insts := #[("(forall ((x!0 Int)) (not (p x!0)))", #[#[.atom "0"]]), inner] }).exact.map
    (fun (q, ts) => (q, ts.map (·.map toString))) ==
  #[("H1_h", #[#["0", "(+ (f 0) (- 1))"]])]
-- the ground problem: one constant for the arbitrary elements of a sort, also inside terms
#guard
  let (decls, out, _) := fb.groundProblem {}
    #[parse1 "(assert (! (forall ((x!0 Int) (y!1 Int)) (! (=> (p x!0) (= (f x!0) y!1)) :qid H1_h)) :named H1_h))"]
    #[("H1_h", #[#[.atom "@ground_term_free!x!0", parse1 "(+ (f @ground_term_free!x!0) (- 1))"]])]
  decls.map toString == #["(declare-fun smgmt_arb_0 () Int)"] &&
    out.map toString == #["(assert (! (=> (p smgmt_arb_0) (= (f smgmt_arb_0) (+ (f smgmt_arb_0) (- 1)))) :named I0))"]

set_option smt.portfolio false

section
set_option smt.reconstruction "instances"

example (f : Int → Int) (h : ∀ x y, f x = y) : False := by smt
example (g : Int → Int → Int) (h : ∀ x y z, g x y = z) : False := by smt
example (f : Int → Int) (h : ∀ x y z, f x = y + z) : False := by smt
example (f : Int → Nat) (h : ∀ x y, f x = y) : False := by smt
example (f : Int → Int) (p : Int → Prop) (hp : p 0) (h : ∀ x, p x → ∀ y, f x = y) : False := by
  smt
example (f : Int → Int) (p : Prop) (h : ∀ x y, p ∨ f x = y) : p := by smt
-- (the normalised problem: `f (sk0 x) = z + x`, `(@ f (@ sk0 x!0))`)
example (f : Int → Int) (h : ∀ x, ∃ y, ∀ z, f y = z + x) : False := by smt

end

-- the default route (`auto`): the instance route first, with the certificate's instances
example (f : Int → Int) (h : ∀ x y, f x = y) : False := by smt
example (f : Int → Int) (h : ∀ x y, f x ≤ y) : False := by smt

end InstancesElaborated
