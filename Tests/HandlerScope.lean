import Tests.HandlerScopeDefs
/-! `local` and `scoped` handlers (`@[smt_handler]`, `@[smt_term_handler]`,
`@[smt_sort_handler]`) are local and scoped, like `@[smt]` and the other declarative attributes:
a `local` one ends with its section (and its file), a `scoped` one is active in its namespace and
after `open`; global ones persist across imports (`Tests/HandlerScopeDefs.lean`). The registrations
ignored the attribute kind, so every handler was global. Without its handler the solver does not
know an operation, and `smt only []` (no library facts) fails: `fail_if_success`. -/
open Lean Smgmt

namespace HandlerScopeTests

/-- Is the declaration `n` a registered handler (of any kind) here? -/
def isHandler (n : Name) : CoreM Bool := do
  let env ← getEnv
  return (smtHandlerExt.getState env).any (·.1 == n) || (termHandlerExt.getState env).contains n ||
    (sortHandlerExt.getState env).contains n

/-- Fail unless `isHandler n = b`. -/
def expectHandler (n : Name) (b : Bool) : CoreM Unit := do
  unless (← isHandler n) == b do
    throwError "`{n}` is {if b then "not " else ""}a registered handler here"

/-- Fail unless some `@[smt_handler]` registration for the constant `c` is active here
(`b = true`), or none is. -/
def expectHandled (c : Name) (b : Bool) : CoreM Unit := do
  unless ((smtHandlerExt.getState (← getEnv)).any (·.2.contains c)) == b do
    throwError "`{c}` has {if b then "no" else "a"} `smt_handler` here"

/-! ## In one file -/

namespace Leak
def myOp (a b : Int) : Int := a + b
theorem myOp_eq (a b : Int) : myOp a b = a + b := rfl
attribute [smt_replay] myOp_eq
section
def myOpH : Smgmt.SmtHandler := fun ctx e => do
  let #[a, b] := e.getAppArgs | return none
  return some (.list [.atom "+", ← ctx.trans a, ← ctx.trans b])
attribute [local smt_handler myOp] myOpH
example (x y : Int) : myOp x y = x + y := by smt
example (x y : Int) : myOp x y = x + y := by smt only []
end
-- the handler is out of scope (`smt only []` has no library facts)
example (x y : Int) : myOp x y = x + y := by
  fail_if_success smt only []
  rfl
run_meta expectHandler ``myOpH false

-- `scoped`: active in the namespace and after `open`
namespace Sc
attribute [scoped smt_handler myOp] myOpH
example (x y : Int) : myOp x y = x + y := by smt only []
end Sc
example (x y : Int) : myOp x y = x + y := by
  fail_if_success smt only []
  rfl
section
open Sc
example (x y : Int) : myOp x y = x + y := by smt only []
end
example (x y : Int) : myOp x y = x + y := by
  fail_if_success smt only []
  rfl

-- a local term handler
def tOp (a b : Int) : Int := a + b
theorem tOp_eq (a b : Int) : tOp a b = a + b := rfl
attribute [smt_replay] tOp_eq
def tOpH : TermHandler := fun trans e => do
  let some (a, b) := (if e.isAppOfArity ``tOp 2 then some (e.appFn!.appArg!, e.appArg!)
    else none) | return none
  return some (.list [.atom "+", ← trans a, ← trans b])
section
attribute [local smt_term_handler] tOpH
example (x y : Int) : tOp x y = x + y := by smt only []
run_meta expectHandler ``tOpH true
end
example (x y : Int) : tOp x y = x + y := by
  fail_if_success smt only []
  rfl
run_meta expectHandler ``tOpH false

-- local and scoped sort handlers
def sH : SortHandler := fun _ _ => return none
section
attribute [local smt_sort_handler] sH
run_meta expectHandler ``sH true
end
run_meta expectHandler ``sH false
namespace ScS
attribute [scoped smt_sort_handler] sH
run_meta expectHandler ``sH true
end ScS
run_meta expectHandler ``sH false
section
open ScS
run_meta expectHandler ``sH true
end
run_meta expectHandler ``sH false
end Leak

/-! ## Across files: `Tests/HandlerScopeDefs.lean` -/

open HandlerScopeDefs in
-- (`open` here activates its scoped handlers only for this command: the global one)
example (x y : Int) : globalOp x y = x + y := by smt only []
example (x y : Int) : HandlerScopeDefs.globalTermOp x y = x + y := by smt only []
run_meta expectHandler ``HandlerScopeDefs.globalSortH true

-- the `local` ones of the imported file are not active here
example (x y : Int) : HandlerScopeDefs.localOp x y = x + y := by
  fail_if_success smt only []
  rfl
example (x y : Int) : HandlerScopeDefs.localTermOp x y = x + y := by
  fail_if_success smt only []
  rfl
run_meta expectHandled ``HandlerScopeDefs.localOp false
run_meta expectHandled ``HandlerScopeDefs.globalOp true
run_meta expectHandler ``HandlerScopeDefs.localTermH false
run_meta expectHandler ``HandlerScopeDefs.localSortH false

-- the scoped ones only after `open`
example (x y : Int) : HandlerScopeDefs.scopedOp x y = x + y := by
  fail_if_success smt only []
  rfl
run_meta expectHandled ``HandlerScopeDefs.scopedOp false
run_meta expectHandler ``HandlerScopeDefs.scopedSortH false
section
open HandlerScopeDefs
example (x y : Int) : scopedOp x y = x + y := by smt only []
run_meta expectHandled ``scopedOp true
run_meta expectHandler ``scopedSortH true
end

end HandlerScopeTests
