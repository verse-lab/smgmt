import Smgmt
import Std.Data.HashMap
/-! Proof route: cvc5's theories of sets and arrays, the target of `smt_theory` templates and of a
programmatic handler (the extension benchmark's `h_set`, `h_store`, `h_hashmap`,
`bench/ext_problems.lean`). Their operators had no reading ("unsupported operator `@list` at
[Int]", `set.inter`, `set.subset`, `set.member`, `store`/`select` at `[Mem, Int, Int]` and
`[Std.HashMap Int Int, Int, Option Int]`): every such certificate failed. Now `select m i` reads
as the template's `Mem.rd m i`, `(set.insert (@list a) s)` as `MSet.ins a s`, `set.singleton a`
(cvc5's own) as `MSet.ins a MSet.empty`, the handler's `store`/`select` as its `@[smt_reading]`
definitions; the theory steps (`sets-union-member`, `array-read-over-write`,
`array-store-overwrite`, `sets_ext`, …) are proved with the theory's lemmas and extensionality
(`funext`), without fallback tactics. -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconTheories

/-! ### Sets as predicates, mapped to cvc5's sets -/

def MSet (α : Type) := α → Prop

namespace MSet
variable {α : Type}
def mem (x : α) (s : MSet α) : Prop := s x
def empty : MSet α := fun _ => False
def ins (x : α) (s : MSet α) : MSet α := fun y => y = x ∨ s y
def union (s t : MSet α) : MSet α := fun y => s y ∨ t y
def inter (s t : MSet α) : MSet α := fun y => s y ∧ t y
def Sub (s t : MSet α) : Prop := ∀ y, mem y s → mem y t
theorem mem_ins (x y : α) (s : MSet α) : mem x (ins y s) ↔ x = y ∨ mem x s := Iff.rfl
theorem mem_union (x : α) (s t : MSet α) : mem x (union s t) ↔ mem x s ∨ mem x t := Iff.rfl
theorem mem_inter (x : α) (s t : MSet α) : mem x (inter s t) ↔ mem x s ∧ mem x t := Iff.rfl
theorem mem_empty (x : α) : mem x (empty : MSet α) ↔ False := Iff.rfl
theorem sub_iff (s t : MSet α) : Sub s t ↔ ∀ y, mem y s → mem y t := Iff.rfl
end MSet

smt_theory proofReconSets
  sort MSet := "(Set $0)"
  op MSet.mem := "set.member"
  op MSet.ins := "set.insert"
  op MSet.union := "set.union"
  op MSet.inter := "set.inter"
  op MSet.Sub := "set.subset"
  op MSet.empty := "(as set.empty $sort)"
  replay MSet.mem_ins, MSet.mem_union, MSet.mem_inter, MSet.mem_empty, MSet.sub_iff

-- `@list`, `set.singleton`, `sets-member-singleton`, `sets-insert-elim`, `sets-union-comm`
example (s : MSet Int) (a b : Int) : MSet.mem a (MSet.ins b (MSet.ins a s)) := by smt
-- `set.inter`, `sets-inter-member`, `sets-union-member`
example (s t : MSet Int) (x : Int) (h : MSet.mem x (MSet.inter s t)) : MSet.mem x (MSet.union t s) := by
  smt
-- `set.subset`, `sets-subset-elim`, `sets_ext` (`@sets_deq_diff`); the bridge of `MSet.Sub` to the
-- translation's `∀ y, …` (its unfolding)
example (s t u : MSet Int) (h1 : MSet.Sub s t) (h2 : MSet.Sub t u) : MSet.Sub s u := by smt
-- `(as set.empty (Set Int))`, `sets-union-emp1`
example (s : MSet Int) (a : Int) (h : MSet.mem a s) :
    MSet.Sub (MSet.ins a s) (MSet.union s MSet.empty) := by smt

/-! ### Memories mapped to SMT arrays -/

def Mem := Int → Int

namespace Mem
def rd (m : Mem) (a : Int) : Int := m a
def wr (m : Mem) (a v : Int) : Mem := fun j => if j = a then v else m j
theorem rd_wr (m : Mem) (a v b : Int) : (m.wr a v).rd b = if b = a then v else m.rd b := rfl
end Mem

smt_theory proofReconMem
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  replay Mem.rd_wr

-- `array-read-over-write`, `arrays_read_over_write`
example (m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x := by smt
example (m : Mem) (a b : Int) :
    ((m.wr a (m.rd b)).wr b (m.rd a)).rd a = m.rd b ∧ ((m.wr a (m.rd b)).wr b (m.rd a)).rd b = m.rd a := by
  smt
-- `array-store-overwrite`: extensionality by `funext`
example (m : Mem) (a v w : Int) : (m.wr a v).wr a w = m.wr a w := by smt

/-! ### `Std.HashMap` as an SMT array, by a programmatic handler (as `bench/ExtHandlers.lean`) -/

open Lean Meta Smgmt in
@[smt_sort_handler] def hashMapSort : SortHandler := fun transSort ty => do
  let ty ← instantiateMVars ty
  unless ty.isAppOfArity ``Std.HashMap 4 do return none
  let args := ty.getAppArgs
  let k ← transSort args[0]!
  let o ← transSort (← mkAppM ``Option #[args[1]!])
  return some (.list [.atom "Array", k, o])

open Lean Meta Smgmt in
@[smt_handler Std.HashMap.insert Std.HashMap.erase Std.HashMap.contains GetElem?.getElem?]
def hashMapHandler : SmtHandler := fun ctx e => do
  let isHashMap (ty : Expr) : MetaM Bool := return (← instantiateMVars ty).isAppOfArity ``Std.HashMap 4
  let some_ (v : Expr) : TransM SExpr := do
    addFact (← mkAppM ``Option.some_ne_none #[v])
    ctx.trans (← mkAppM ``Option.some #[v])
  match e.getAppFnArgs with
  | (``Std.HashMap.insert, #[_, _, _, _, m, k, v]) =>
    return some (.list [.atom "store", ← ctx.trans m, ← ctx.trans k, ← some_ v])
  | (``Std.HashMap.erase, #[_, V, _, _, m, k]) =>
    return some (.list [.atom "store", ← ctx.trans m, ← ctx.trans k, ← ctx.trans (← mkAppOptM ``Option.none #[V])])
  | (``Std.HashMap.contains, #[_, V, _, _, m, k]) =>
    return some (.list [.atom "not", .list [.atom "=", .list [.atom "select", ← ctx.trans m, ← ctx.trans k],
      ← ctx.trans (← mkAppOptM ``Option.none #[V])]])
  | (``GetElem?.getElem?, #[coll, _, _, _, _, m, k]) =>
    unless ← isHashMap coll do return none
    return some (.list [.atom "select", ← ctx.trans m, ← ctx.trans k])
  | _ => return none

/-- `select m k` -/
@[smt_reading "select"] def readSelect {K V : Type} [BEq K] [Hashable K] (m : Std.HashMap K V)
    (k : K) : Option V := m[k]?

/-- `store m k o` -/
@[smt_reading "store"] def readStore {K V : Type} [BEq K] [Hashable K] (m : Std.HashMap K V)
    (k : K) : Option V → Std.HashMap K V
  | some v => m.insert k v
  | none => m.erase k

@[smt_bridge] theorem contains_bridge {K V : Type} [BEq K] [Hashable K] [EquivBEq K]
    [LawfulHashable K] (m : Std.HashMap K V) (k : K) :
    (m.contains k = true) = ¬ readSelect m k = none := by
  rw [readSelect, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_ne_none]

attribute [local smt_replay] Std.HashMap.getElem?_insert Std.HashMap.getElem?_erase beq_iff_eq

-- the readings `readSelect`/`readStore` (bridged by unfolding), `arrays_read_over_write` by the
-- `smt_replay` lemmas
example (m : Std.HashMap Int Int) (a b x y : Int) (h : a ≠ b) : ((m.insert a x).insert b y)[a]? = some x := by
  smt
-- `contains` by the bridge lemma
example (m : Std.HashMap Int Int) (a x : Int) :
    ((m.insert a x).erase a)[a]? = none ∧ ((m.erase a).insert a x).contains a = true := by
  smt

end ProofReconTheories
