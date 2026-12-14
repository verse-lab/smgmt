module
public import Smgmt.SExpr
public import Smgmt.Theory
public import Smgmt.Attr
public import Smgmt.Translate
public import Smgmt.Mono
public import Smgmt.Solver
public import Smgmt.Reconstruct
public import Smgmt.Budget
public import Smgmt.CexDefs
public import Smgmt.Counterexample
public import Smgmt.Normalize
public import Smgmt.Trust
public import Smgmt.Instances
public import Smgmt.Preprocess
public import Smgmt.Portfolio
public import Smgmt.SortCheck
public import Smgmt.Tactic
public import Smgmt.Lemmas
/-!
# Everything of `Smgmt` except the tactic keyword `smt`

The tactic is available as `smgmt` (same syntax and options). For projects that also import
lean-smt (whose tactic is `smt` too, e.g. through Veil); `import Smgmt` adds the keyword `smt`.
-/
