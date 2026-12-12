import Veil
import Smgmt.Core
/-!
# Coexistence of our library with lean-smt (which Veil imports)

`import Smgmt.Core` gives our tactic as `smgmt` only; `smt` stays lean-smt's. Both libraries'
trace classes and options load side by side (ours: trace classes `smgmt.*`, options `smt.*`;
lean-smt: trace classes `smt.*`, no options). Checked by `bench/veil/setup.sh` (built in the Veil
workspace after the snapshot).
-/

namespace SmgmtCoexist

-- our tactic
example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt

example (f : Int → Int) (h : ∀ x, f x > x) : f 3 > 3 := by smgmt only [h]

example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smgmt

-- our options and trace classes, and lean-smt's trace classes
set_option smt.timeout 5 in
set_option smt.solver "cvc5" in
set_option trace.smgmt false in
set_option trace.smgmt.reconstruct false in
set_option trace.smt false in
set_option trace.smt.reconstruct false in
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by smgmt

-- lean-smt's tactic, still under its own keyword (its syntax: `smt` with a config and hints)
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by smt [hp, hq]

end SmgmtCoexist
