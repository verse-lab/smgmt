import Auto
import Duper
/-!
lean-auto with Duper as its native (proof-producing) backend, as in lean-auto's README:
`set_option auto.native true` makes `auto` hand its monomorphised problem to
`Auto.Native.solverFunc`, rebound here to Duper's portfolio mode. lean-auto has already done the
preprocessing (monomorphisation etc.), so Duper's own is disabled (as in Duper's test files).
-/
open Lean Auto

def LeanAutoBench.duperNative (ni : NativeInterface Lemma) : MetaM Expr := do
  let (formulas, extraFormulas) ← Duper.autoLemmasToFormulas ni.valids
  let formulas := formulas.map fun f => (f.1, f.2.1, f.2.2.1, f.2.2.2, none)
  let extraFormulas := extraFormulas.map fun f => (f.1, f.2.1, f.2.2.1, f.2.2.2, none)
  Duper.runDuperPortfolioMode formulas extraFormulas .none
    { portfolioMode := true, portfolioInstance := none, inhabitationReasoning := none,
      preprocessing := some .NoPreprocessing, includeExpensiveRules := none, selFunction := none }
    .none

attribute [rebind Auto.Native.solverFunc] LeanAutoBench.duperNative
