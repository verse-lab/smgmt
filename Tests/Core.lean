import Smgmt.Core
/-! `import Smgmt.Core`: the tactic under the keyword `smgmt` only, so that a project can also
import lean-smt (whose tactic is `smt`); the trace classes are `smgmt.*`, the options `smt.*`. -/

namespace SmgmtTests.Core

-- `smt` is not a keyword here (it is with `import Smgmt`)
def smt : Nat := 1
example : smt = 1 := rfl

example (a b : Int) (h : a < b) : a + 1 ≤ b := by smgmt

example (f : Int → Int) (h : ∀ x, f x > x) : f 3 > 3 := by smgmt only [h]

example (f : Int → Int) (h : ∀ x, f x = x + 1) (y : Int) : f (f y) = y + 2 := by
  smgmt [h]

-- the trace classes (`set_option` fails on an unknown option)
set_option trace.smgmt false in
set_option trace.smgmt.script false in
set_option trace.smgmt.reconstruct false in
set_option trace.smgmt.normalize false in
set_option trace.smgmt.profile false in
set_option smt.timeout 5 in
example (xs ys : List Int) (h : xs.length = 3) : (xs ++ ys).length ≥ 3 := by smgmt

end SmgmtTests.Core
