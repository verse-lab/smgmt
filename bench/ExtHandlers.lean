import Smgmt
/-!
# A programmatic handler for the extensibility benchmark (`bench/ext_problems.lean`, `h_hashmap`)

Imported (only by `ours`/`ours-trust`, `--mode default`) through the `h_hashmap` preamble's `@only`
section; build with `lake build ExtHandlers`. (A handler can also be declared in the file that uses
it; this one lives in a module to show the usual setup for a library.) The other handler groups
(`h_abs`, `h_set`, `h_store`) use the declarative interface instead (`@[smt_inline]`,
`smt_theory`), in their preambles.

`h_hashmap`: `Std.HashMap K V` ↦ `(Array K (Option V))` (`Option V` stays the tactic's abstract
sort), `insert`/`erase`/`m[k]?`/`contains`/`∅` ↦ `store`/`select`/`const`. The reconstruction gets
the matching `@[smt_replay]` rewrite rules from the preamble.
-/
namespace ExtHandlers
open Lean Meta Smgmt

private def a (s : String) : SExpr := .atom s
private def l (xs : List SExpr) : SExpr := .list xs

@[smt_sort_handler] def hashMapSort : SortHandler := fun transSort ty => do
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``Std.HashMap 4 do return none
  let args := ty.getAppArgs
  let k ← transSort args[0]!
  let o ← transSort (← mkAppM ``Option #[args[1]!])
  return some (l [a "Array", k, o])

/-- `some v`, translated by the tactic itself, with the *proved* fact `some v ≠ none` added to the
problem (`addFact`: it is named, and its instances are replayed like a hypothesis'). -/
private def someOf (ctx : HandlerCtx) (v : Expr) : TransM SExpr := do
  addFact (← mkAppM ``Option.some_ne_none #[v])
  ctx.trans (← mkAppM ``Option.some #[v])

private def noneOf (ctx : HandlerCtx) (V : Expr) : TransM SExpr := do
  ctx.trans (← mkAppOptM ``Option.none #[V])

@[smt_handler Std.HashMap.insert Std.HashMap.erase Std.HashMap.contains GetElem?.getElem?
  EmptyCollection.emptyCollection]
def hashMapHandler : SmtHandler := fun ctx e => do
  let isHashMap (ty : Expr) : MetaM Bool := return (← instantiateMVars ty).isAppOfArity ``Std.HashMap 4
  match e.getAppFnArgs with
  | (``Std.HashMap.insert, #[_, _, _, _, m, k, v]) =>
    return some (l [a "store", ← ctx.trans m, ← ctx.trans k, ← someOf ctx v])
  | (``Std.HashMap.erase, #[_, V, _, _, m, k]) =>
    return some (l [a "store", ← ctx.trans m, ← ctx.trans k, ← noneOf ctx V])
  | (``Std.HashMap.contains, #[_, V, _, _, m, k]) =>
    return some (l [a "not", l [a "=", l [a "select", ← ctx.trans m, ← ctx.trans k], ← noneOf ctx V]])
  | (``GetElem?.getElem?, #[coll, _, _, _, _, m, k]) =>
    unless ← isHashMap coll do return none
    return some (l [a "select", ← ctx.trans m, ← ctx.trans k])
  | (``EmptyCollection.emptyCollection, #[coll, _]) =>
    unless ← isHashMap coll do return none
    let V := coll.getAppArgs[1]!
    -- the sort translator comes with the context
    return some (l [l [a "as", a "const", ← ctx.transSort coll], ← noneOf ctx V])
  | _ => return none

/-! Readings for cvc5's proof certificates (`smt.reconstruction "proof"`): the array operators
the handler produces, as `Std.HashMap` operations (the declarative `op` templates are readings by
themselves; a programmatic handler's output needs these), and the bridge for `contains`, whose
encoding is not definitional. There is no extensionality for `Std.HashMap`: certificates that
use it (`array-store-overwrite`, `arrays_ext`) are not replayable, correctly. -/

/-- `select m k` -/
@[smt_reading "select"] def readSelect {K V : Type} [BEq K] [Hashable K] (m : Std.HashMap K V)
    (k : K) : Option V := m[k]?

/-- `store m k o`: `insert` for `some v`, `erase` for `none` -/
@[smt_reading "store"] def readStore {K V : Type} [BEq K] [Hashable K] (m : Std.HashMap K V)
    (k : K) : Option V → Std.HashMap K V
  | some v => m.insert k v
  | none => m.erase k

@[smt_bridge] theorem contains_bridge {K V : Type} [BEq K] [Hashable K] [EquivBEq K]
    [LawfulHashable K] (m : Std.HashMap K V) (k : K) :
    (m.contains k = true) = ¬ readSelect m k = none := by
  rw [readSelect, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_ne_none]

end ExtHandlers
