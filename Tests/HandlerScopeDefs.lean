import Smgmt
/-! Handlers registered `local`ly, `scoped`ly and globally, for `Tests/HandlerScope.lean`, which
imports this module: there only the global ones (and the scoped ones after `open`) are active.
Each operation is `+` in disguise; without its handler the solver does not know it, and
`smt only []` fails. -/
namespace HandlerScopeDefs
open Smgmt

/-- `+` for the applications of the constants it is registered for. -/
def plusH : SmtHandler := fun ctx e => do
  let #[a, b] := e.getAppArgs | return none
  return some (.list [.atom "+", ← ctx.trans a, ← ctx.trans b])

def localOp (a b : Int) : Int := a + b
theorem localOp_eq (a b : Int) : localOp a b = a + b := rfl
attribute [smt_replay] localOp_eq
attribute [local smt_handler localOp] plusH
example (x y : Int) : localOp x y = x + y := by smt only []

def scopedOp (a b : Int) : Int := a + b
theorem scopedOp_eq (a b : Int) : scopedOp a b = a + b := rfl
attribute [smt_replay] scopedOp_eq
attribute [scoped smt_handler scopedOp] plusH
example (x y : Int) : scopedOp x y = x + y := by smt only []

def globalOp (a b : Int) : Int := a + b
theorem globalOp_eq (a b : Int) : globalOp a b = a + b := rfl
attribute [smt_replay] globalOp_eq
attribute [smt_handler globalOp] plusH
example (x y : Int) : globalOp x y = x + y := by smt only []

/-- A term handler (for all terms: it checks the head itself) for `localTermOp` … -/
def localTermOp (a b : Int) : Int := a + b
theorem localTermOp_eq (a b : Int) : localTermOp a b = a + b := rfl
attribute [smt_replay] localTermOp_eq
def localTermH : TermHandler := fun trans e => do
  let some (a, b) := (if e.isAppOfArity ``localTermOp 2 then some (e.appFn!.appArg!, e.appArg!)
    else none) | return none
  return some (.list [.atom "+", ← trans a, ← trans b])
attribute [local smt_term_handler] localTermH
example (x y : Int) : localTermOp x y = x + y := by smt only []

/-- … and a global one for `globalTermOp`. -/
def globalTermOp (a b : Int) : Int := a + b
theorem globalTermOp_eq (a b : Int) : globalTermOp a b = a + b := rfl
attribute [smt_replay] globalTermOp_eq
def globalTermH : TermHandler := fun trans e => do
  let some (a, b) := (if e.isAppOfArity ``globalTermOp 2 then some (e.appFn!.appArg!, e.appArg!)
    else none) | return none
  return some (.list [.atom "+", ← trans a, ← trans b])
attribute [smt_term_handler] globalTermH

/-- Sort handlers (`none`: not mine; registered only to check where they are visible). -/
def localSortH : SortHandler := fun _ _ => return none
attribute [local smt_sort_handler] localSortH
def scopedSortH : SortHandler := fun _ _ => return none
attribute [scoped smt_sort_handler] scopedSortH
def globalSortH : SortHandler := fun _ _ => return none
attribute [smt_sort_handler] globalSortH

end HandlerScopeDefs
