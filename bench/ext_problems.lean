/-
EXTENSIBILITY benchmark: how well can a user teach an SMT-style tactic about things outside its
built-in theory (Prop/Bool, =, ite, ∀/∃, Int/Nat arithmetic)?

Same marker format as bench/problems.lean (read its header), plus three preamble-only markers
(bench/run.py):

  -- @only GLOB[:MODE], ...   start of a section of the preamble that is emitted only for the tools
                              matching one of the globs (and only in that --mode, if given)
  -- @endonly                 end of that section. `--elab-check` drops all sections.
  -- @spec L1, L2, ...        the group's REGISTERED fact set (lemmas and definitions): in
                              `--mode default` the tools without a lemma database (leansmt*,
                              auto-*) get exactly these as hints (instead of the problem's @lemmas)

A line `import M` inside a section is moved to the top of the generated file.

Ids `ext_<group>_<n>`; category = group. `@note mech=…` names the kind of knowledge taught:
  adt       an abstract data type, known only through its API lemmas (implementation hidden)
  lib       library (core/Std) lemmas about a library type (`Std.HashMap`, `Array`, `String`, bits)
  defs      definition equations (recursive / `match` / mutual / well-founded definitions)
  eqlemma   the same, but taught through a proven equation lemma, the definition kept opaque
  ind       user inductive types / structures (constructor and field reasoning) + definitions
  class     type-class-polymorphic code, class laws as lemmas
  pred      user predicates / relations (definitions, inductive predicates, induction lemmas)
  hof       higher-order library functions with user lambdas
  nl        non-linear arithmetic taught by monotonicity lemmas
  handler   native translation (ours, --mode default): declarative `@[smt_inline]` (h_abs) and
            `smt_theory` (h_set, h_store) in the preambles, a programmatic `@[smt_handler]`
            (h_hashmap; module bench/ExtHandlers.lean, `lake build ExtHandlers`); the other tools
            and `--mode hints` get the definitions / lemmas instead

Teaching mechanisms (FAIRNESS PROTOCOL):
  --mode hints    every tool gets exactly the problem's @lemmas (lemmas AND definitions are listed
                  there; @defs is unused so that nothing leaks into --mode default).
  --mode default  "registered": ours = `attribute [smt] …` (+ handlers for the h_* groups),
                  grind = `attribute [grind =/→/…] …` (patterns chosen per lemma), both on the
                  whole group spec, written once per group; lean-smt and lean-auto have no
                  database usable by their tactic here (lean-auto's `#declare_lemdb` is a plain
                  name list, equivalent to passing the names), so they get the group's @spec as
                  hints. Their translation extension points (lean-smt `@[smt_translate]`, which
                  needs matching `@[smt_*_reconstruct]` for reconstruction) are not used.

All problems are TRUE: each is proved by `grind [hints]` (run.py --tools grind --mode hints) or by
its manual @proof (run.py --elab-check), and elaborates on v4.37.0-rc1 and v4.36.0.
-/

-- ===================================================================== preambles

-- @preamble stack
-- @spec Stack.pop_push, Stack.top_push, Stack.size_push, Stack.size_empty, Stack.isEmpty_iff, Stack.top_empty
/-- A stack, used only through its API lemmas below. -/
structure Stack (α : Type) where
  items : List α

namespace Stack
variable {α : Type}
def empty : Stack α := ⟨[]⟩
def push (s : Stack α) (x : α) : Stack α := ⟨x :: s.items⟩
def pop (s : Stack α) : Stack α := ⟨s.items.tail⟩
def top? (s : Stack α) : Option α := s.items.head?
def size (s : Stack α) : Nat := s.items.length
def isEmpty (s : Stack α) : Bool := s.items.isEmpty

theorem pop_push (s : Stack α) (x : α) : (s.push x).pop = s := rfl
theorem top_push (s : Stack α) (x : α) : (s.push x).top? = some x := rfl
theorem size_push (s : Stack α) (x : α) : (s.push x).size = s.size + 1 := rfl
theorem size_empty : (empty : Stack α).size = 0 := rfl
theorem isEmpty_iff (s : Stack α) : s.isEmpty = true ↔ s.size = 0 := by
  cases s with | mk l => cases l <;> simp [isEmpty, size]
theorem top_empty : (empty : Stack α).top? = none := rfl
end Stack
-- @only ours*:default
attribute [smt] Stack.pop_push Stack.top_push Stack.size_push Stack.size_empty Stack.isEmpty_iff
  Stack.top_empty
-- @endonly
-- @only grind:default
attribute [grind =] Stack.pop_push Stack.top_push Stack.size_push Stack.size_empty
  Stack.isEmpty_iff Stack.top_empty
-- @endonly
-- @end

-- @preamble queue
-- @spec Queue.toList_enqueue, Queue.toList_empty, Queue.dequeue_some, Queue.dequeue_none, List.append_assoc, List.length_append, List.length_cons, List.append_eq_nil_iff, List.cons_ne_nil
/-- A two-list (amortised) queue, specified by its model `toList`. -/
structure Queue (α : Type) where
  front : List α
  back : List α

namespace Queue
variable {α : Type}
def toList (q : Queue α) : List α := q.front ++ q.back.reverse
def empty : Queue α := ⟨[], []⟩
def enqueue (q : Queue α) (x : α) : Queue α := ⟨q.front, x :: q.back⟩
def dequeue? (q : Queue α) : Option (α × Queue α) :=
  match q.front, q.back.reverse with
  | x :: f, _ => some (x, ⟨f, q.back⟩)
  | [], x :: b => some (x, ⟨b, []⟩)
  | [], [] => none

theorem toList_enqueue (q : Queue α) (x : α) : (q.enqueue x).toList = q.toList ++ [x] := by
  simp [toList, enqueue]
theorem toList_empty : (empty : Queue α).toList = [] := rfl
theorem dequeue_some (q q' : Queue α) (x : α) (h : q.dequeue? = some (x, q')) :
    q.toList = x :: q'.toList := by
  rcases q with ⟨f, b⟩
  unfold dequeue? at h
  split at h <;> simp_all [toList] <;> (obtain ⟨rfl, rfl⟩ := h; simp_all)
theorem dequeue_none (q : Queue α) : q.dequeue? = none ↔ q.toList = [] := by
  rcases q with ⟨f, b⟩
  unfold dequeue?
  split <;> simp_all [toList]
end Queue
-- @only ours*:default
attribute [smt] Queue.toList_enqueue Queue.toList_empty Queue.dequeue_some Queue.dequeue_none
  List.append_eq_nil_iff List.cons_ne_nil
-- @endonly
-- @only grind:default
attribute [grind =] Queue.toList_enqueue Queue.toList_empty Queue.dequeue_none
attribute [grind →] Queue.dequeue_some
attribute [grind =] List.append_eq_nil_iff
-- (`List.cons_ne_nil`: no usable pattern; grind knows constructor disequality natively)
-- @endonly
-- @end

-- @preamble fmap
-- @spec FMap.get?_insert, FMap.get?_erase, FMap.get?_empty, FMap.contains_iff
/-- A finite map `Nat ⇀ Int`, used only through `get?`/`insert`/`erase`/`contains` lemmas. -/
structure FMap where
  fn : Nat → Option Int

namespace FMap
def empty : FMap := ⟨fun _ => none⟩
def get? (m : FMap) (k : Nat) : Option Int := m.fn k
def insert (m : FMap) (k : Nat) (v : Int) : FMap := ⟨fun j => if k = j then some v else m.fn j⟩
def erase (m : FMap) (k : Nat) : FMap := ⟨fun j => if k = j then none else m.fn j⟩
def contains (m : FMap) (k : Nat) : Bool := (m.fn k).isSome

theorem get?_insert (m : FMap) (k j : Nat) (v : Int) :
    (m.insert k v).get? j = if k = j then some v else m.get? j := rfl
theorem get?_erase (m : FMap) (k j : Nat) : (m.erase k).get? j = if k = j then none else m.get? j :=
  rfl
theorem get?_empty (k : Nat) : empty.get? k = none := rfl
theorem contains_iff (m : FMap) (k : Nat) : m.contains k = true ↔ m.get? k ≠ none := by
  simp [contains, get?, Option.isSome_iff_ne_none]
end FMap
-- @only ours*:default
attribute [smt] FMap.get?_insert FMap.get?_erase FMap.get?_empty FMap.contains_iff
-- @endonly
-- @only grind:default
attribute [grind =] FMap.get?_insert FMap.get?_erase FMap.get?_empty FMap.contains_iff
-- @endonly
-- @end

-- @preamble hashmap
-- @spec Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, Std.HashMap.contains_insert, Std.HashMap.contains_erase, Std.HashMap.size_insert, Std.HashMap.mem_iff_contains, beq_iff_eq
import Std.Data.HashMap
-- @only ours*:default
attribute [smt] Std.HashMap.getElem?_insert Std.HashMap.getElem?_erase Std.HashMap.contains_insert
  Std.HashMap.contains_erase Std.HashMap.size_insert Std.HashMap.mem_iff_contains beq_iff_eq
-- @endonly
-- @only grind:default
attribute [grind =] Std.HashMap.getElem?_insert Std.HashMap.getElem?_erase
  Std.HashMap.contains_insert Std.HashMap.contains_erase Std.HashMap.size_insert
  Std.HashMap.mem_iff_contains
-- `attribute [grind] beq_iff_eq` is rejected (no usable pattern): an explicit pattern instead
grind_pattern beq_iff_eq => a == b
-- @endonly
-- @end

-- @preamble bag
-- @spec cnt, IsPerm, cnt_append
/-- Multiplicity of `a` in a list (a multiset view). -/
def cnt (a : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x = a then 1 else 0) + cnt a xs

/-- Permutation, as equal multiplicities. -/
def IsPerm (l₁ l₂ : List Int) : Prop := ∀ a, cnt a l₁ = cnt a l₂

theorem cnt_append (a : Int) (xs ys : List Int) : cnt a (xs ++ ys) = cnt a xs + cnt a ys := by
  induction xs with
  | nil => simp [cnt]
  | cons x xs ih => simp [cnt, ih, Nat.add_assoc]
-- @only ours*:default
attribute [smt] cnt IsPerm cnt_append
-- @endonly
-- @only grind:default
attribute [grind] cnt IsPerm
attribute [grind =] cnt_append
-- @endonly
-- @end

-- @preamble record
-- @spec Account.deposit, Account.freeze, Account.withdraw
structure Account where
  owner : Nat
  balance : Int
  frozen : Bool

namespace Account
def deposit (a : Account) (amt : Int) : Account := { a with balance := a.balance + amt }
def freeze (a : Account) : Account := { a with frozen := true }
def withdraw (a : Account) (amt : Int) : Account :=
  if a.frozen || a.balance < amt then a else { a with balance := a.balance - amt }
end Account
-- @only ours*:default
attribute [smt] Account.deposit Account.freeze Account.withdraw
-- @endonly
-- @only grind:default
attribute [grind] Account.deposit Account.freeze Account.withdraw
-- @endonly
-- @end

-- @preamble enum
-- @spec Light.next, Light.canGo, Light.cases
inductive Light where
  | red | yellow | green
  deriving DecidableEq

namespace Light
def next : Light → Light
  | red => green
  | green => yellow
  | yellow => red
def canGo : Light → Bool
  | green => true
  | _ => false
/-- Exhaustiveness, taught as a lemma. -/
theorem cases (l : Light) : l = red ∨ l = yellow ∨ l = green := by cases l <;> simp
end Light
-- @only ours*:default
attribute [smt] Light.next Light.canGo Light.cases
-- @endonly
-- @only grind:default
attribute [grind] Light.next Light.canGo
-- `Light.cases` has no usable pattern; grind's own mechanism for exhaustiveness:
attribute [grind cases] Light
-- @endonly
-- @end

-- @preamble expr
-- @spec Ex.eval, Ex.fold
/-- Arithmetic expressions with variables and an evaluator. -/
inductive Ex where
  | lit : Int → Ex
  | var : Nat → Ex
  | add : Ex → Ex → Ex
  | neg : Ex → Ex

namespace Ex
def eval (env : Nat → Int) : Ex → Int
  | lit n => n
  | var i => env i
  | add a b => a.eval env + b.eval env
  | neg a => - a.eval env
/-- One step of constant folding (overlapping `match`). -/
def fold : Ex → Ex
  | add (lit a) (lit b) => lit (a + b)
  | neg (lit a) => lit (-a)
  | e => e
end Ex
-- @only ours*:default
attribute [smt] Ex.eval Ex.fold
-- @endonly
-- @only grind:default
attribute [grind] Ex.eval Ex.fold
-- @endonly
-- @end

-- @preamble result
-- @spec Res.bind, Res.getD, safeDiv
/-- An option-like result type. -/
inductive Res where
  | ok (v : Int)
  | err (code : Nat)

namespace Res
def bind (r : Res) (f : Int → Res) : Res :=
  match r with
  | ok v => f v
  | err c => err c
def getD (r : Res) (d : Int) : Int :=
  match r with
  | ok v => v
  | err _ => d
end Res
def safeDiv (a b : Int) : Res := if b = 0 then .err 1 else .ok (a / b)
-- @only ours*:default
attribute [smt] Res.bind Res.getD safeDiv
-- @endonly
-- @only grind:default
attribute [grind] Res.bind Res.getD safeDiv
-- @endonly
-- @end

-- @preamble recfun
-- @spec sumTo, fib, isEv, isOd, ilog2, triSum_succ, triSum_zero
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
mutual
def isEv : Nat → Bool
  | 0 => true
  | n + 1 => isOd n
def isOd : Nat → Bool
  | 0 => false
  | n + 1 => isEv n
end
/-- Well-founded recursion. -/
def ilog2 (n : Nat) : Nat := if h : n < 2 then 0 else 1 + ilog2 (n / 2)
termination_by n
decreasing_by omega
/-- Taught ONLY through the equation lemmas below (the definition is never given). -/
def triSum (n : Nat) : Nat := n * (n + 1) / 2
theorem triSum_zero : triSum 0 = 0 := rfl
theorem triSum_succ (n : Nat) : triSum (n + 1) = triSum n + (n + 1) := by
  simp only [triSum]
  have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm]; omega
  rw [this, Nat.add_mul_div_left _ _ (by decide)]
-- @only ours*:default
attribute [smt] sumTo fib isEv isOd ilog2 triSum_succ triSum_zero
-- @endonly
-- @only grind:default
attribute [grind] sumTo fib isEv isOd ilog2
attribute [grind =] triSum_succ triSum_zero
-- @endonly
-- @end

-- @preamble tclass
-- @spec Mon.op_assoc, Mon.unit_op, Mon.op_unit, mconcat, Pre.trans, Pre.refl, beq_iff_eq
class Mon (α : Type) where
  op : α → α → α
  unit : α
  op_assoc : ∀ a b c : α, op (op a b) c = op a (op b c)
  unit_op : ∀ a : α, op unit a = a
  op_unit : ∀ a : α, op a unit = a

def mconcat {α : Type} [Mon α] : List α → α
  | [] => Mon.unit
  | x :: xs => Mon.op x (mconcat xs)

class Pre (α : Type) where
  le : α → α → Prop
  refl : ∀ a, le a a
  trans : ∀ a b c, le a b → le b c → le a c
-- @only ours*:default
attribute [smt] Mon.op_assoc Mon.unit_op Mon.op_unit mconcat Pre.trans Pre.refl beq_iff_eq
-- @endonly
-- @only grind:default
attribute [grind =] Mon.op_assoc Mon.unit_op Mon.op_unit
grind_pattern beq_iff_eq => a == b
attribute [grind] mconcat
attribute [grind →] Pre.trans
attribute [grind .] Pre.refl
-- @endonly
-- @end

-- @preamble pred
-- @spec Sorted, AllPos, List.forall_mem_cons, List.mem_append, List.mem_cons
def Sorted : List Int → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≤ y ∧ Sorted (y :: rest)
def AllPos (l : List Int) : Prop := ∀ x ∈ l, 0 < x
-- @only ours*:default
attribute [smt] Sorted AllPos List.forall_mem_cons List.mem_append List.mem_cons
-- @endonly
-- @only grind:default
attribute [grind] Sorted AllPos
-- `List.forall_mem_cons` is rejected by every `grind` modifier (no usable pattern)
attribute [grind =] List.mem_append List.mem_cons
-- @endonly
-- @end

-- @preamble rel
-- @spec Star.refl, Star.step, Star.trans, Star.single, Star.inv, SysStep, SysInv
/-- Reflexive-transitive closure. -/
inductive Star (r : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (a : Nat) : Star r a a
  | step (a b c : Nat) : r a b → Star r b c → Star r a c

namespace Star
theorem trans {r : Nat → Nat → Prop} {a b c : Nat} (h₁ : Star r a b) (h₂ : Star r b c) :
    Star r a c := by
  induction h₁ with
  | refl => exact h₂
  | step a b' c' hab _ ih => exact .step _ _ _ hab (ih h₂)
theorem single {r : Nat → Nat → Prop} {a b : Nat} (h : r a b) : Star r a b := .step _ _ _ h (.refl _)
/-- The induction principle, as a lemma: invariants are preserved along `Star`. -/
theorem inv {r : Nat → Nat → Prop} (P : Nat → Prop) (hstep : ∀ a b, P a → r a b → P b)
    {a b : Nat} (ha : P a) (h : Star r a b) : P b := by
  induction h with
  | refl => exact ha
  | step a b c hab _ ih => exact ih (hstep a b ha hab)
end Star

/-- A two-counter transition system and its inductive invariant. -/
structure Sys where
  x : Int
  y : Int
def SysStep (s t : Sys) : Prop :=
  (0 < s.x ∧ t.x = s.x - 1 ∧ t.y = s.y + 1) ∨ (0 < s.y ∧ t.x = s.x + 1 ∧ t.y = s.y - 1)
def SysInv (s : Sys) : Prop := s.x + s.y = 10 ∧ 0 ≤ s.x ∧ 0 ≤ s.y
-- @only ours*:default
attribute [smt] Star Star.trans Star.single Star.inv SysStep SysInv
-- @endonly
-- @only grind:default
attribute [grind] Star.refl Star.step SysStep SysInv
attribute [grind →] Star.trans
attribute [grind] Star.single
-- @endonly
-- @end

-- @preamble index
-- @spec Array.getElem?_set, Array.getElem_set, Array.size_set, Array.size_push, Array.getElem?_push, List.getElem?_set_ne, Fin.isLt
-- @only ours*:default
attribute [smt] Array.getElem?_set Array.getElem_set Array.size_set Array.size_push Array.getElem?_push
  List.getElem?_set_ne Fin.isLt
-- @endonly
-- @only grind:default
attribute [grind =] Array.getElem?_set Array.getElem_set Array.size_set Array.size_push
  Array.getElem?_push List.getElem?_set_ne
attribute [grind .] Fin.isLt
-- @endonly
-- @end

-- @preamble string
-- @spec String.length_append, String.length_push
-- @only ours*:default
attribute [smt] String.length_append String.length_push
-- @endonly
-- @only grind:default
attribute [grind =] String.length_append String.length_push
-- @endonly
-- @end

-- @preamble bits
-- @spec Nat.and_le_left, Nat.and_le_right, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.pow_succ, Nat.pow_zero
-- @only ours*:default
attribute [smt] Nat.and_le_left Nat.and_le_right Nat.shiftLeft_eq Nat.shiftRight_eq_div_pow
  Nat.and_comm Nat.pow_succ Nat.pow_zero
-- @endonly
-- @only grind:default
-- `Nat.pow_zero` is rejected by every `grind` modifier (invalid pattern)
attribute [grind =] Nat.shiftLeft_eq Nat.shiftRight_eq_div_pow Nat.pow_succ
attribute [grind .] Nat.and_le_left Nat.and_le_right
attribute [grind _=_] Nat.and_comm
-- @endonly
-- @end

-- @preamble hof
-- @spec List.length_map, List.mem_filter, List.foldl_append, List.foldl_cons, List.foldl_nil, List.mem_map
-- @only ours*:default
attribute [smt] List.length_map List.mem_filter List.foldl_append List.foldl_cons List.foldl_nil
  List.mem_map
-- @endonly
-- @only grind:default
attribute [grind =] List.length_map List.mem_filter List.foldl_append List.foldl_cons
  List.foldl_nil List.mem_map
-- @endonly
-- @end

-- @preamble nonlin
-- @spec Int.mul_le_mul, Int.mul_le_mul_of_nonneg_left, sq_mono
theorem sq_mono (a b : Int) (h₀ : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Int.mul_le_mul h h h₀ (Int.le_trans h₀ h)
-- @only ours*:default
attribute [smt] Int.mul_le_mul Int.mul_le_mul_of_nonneg_left sq_mono
-- @endonly
-- @only grind:default
attribute [grind →] Int.mul_le_mul Int.mul_le_mul_of_nonneg_left sq_mono
-- @endonly
-- @end

-- ---------------------------------------------------------------- handler groups (h_*)

-- @preamble h_abs
-- @spec iabs, clamp, imax
def iabs (x : Int) : Int := if x < 0 then -x else x
def imax (a b : Int) : Int := if a ≤ b then b else a
def clamp (lo hi x : Int) : Int := if x < lo then lo else if hi < x then hi else x
theorem iabs_def (x : Int) : iabs x = if x < 0 then -x else x := rfl
theorem imax_def (a b : Int) : imax a b = if a ≤ b then b else a := rfl
theorem clamp_def (lo hi x : Int) : clamp lo hi x = if x < lo then lo else if hi < x then hi else x :=
  rfl
-- @only ours*:default
-- declarative: the translator unfolds the equations (native `ite` terms), the replay rewrites
attribute [smt_inline] iabs_def imax_def clamp_def
-- @endonly
-- @only grind:default
attribute [grind] iabs imax clamp
-- @endonly
-- @end

-- @preamble h_set
-- @spec MSet.mem_ins, MSet.mem_union, MSet.mem_inter, MSet.mem_empty, MSet.sub_iff
/-- Sets as predicates. -/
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
-- @only ours*:default
-- declarative: sets as cvc5's finite-set theory, replayed through the membership lemmas
smt_theory msets
  sort MSet := "(Set $0)"
  op MSet.mem := "set.member"
  op MSet.ins := "set.insert"
  op MSet.union := "set.union"
  op MSet.inter := "set.inter"
  op MSet.Sub := "set.subset"
  op MSet.empty := "(as set.empty $sort)"
  replay MSet.mem_ins, MSet.mem_union, MSet.mem_inter, MSet.mem_empty, MSet.sub_iff
-- @endonly
-- @only grind:default
attribute [grind =] MSet.mem_ins MSet.mem_union MSet.mem_inter MSet.mem_empty MSet.sub_iff
-- @endonly
-- @end

-- @preamble h_store
-- @spec Mem.rd_wr, Mem.ext
/-- A memory (total map) with read / write. -/
def Mem := Int → Int

namespace Mem
def rd (m : Mem) (a : Int) : Int := m a
def wr (m : Mem) (a v : Int) : Mem := fun j => if j = a then v else m j
theorem rd_wr (m : Mem) (a v b : Int) : (m.wr a v).rd b = if b = a then v else m.rd b := rfl
theorem ext (m m' : Mem) (h : ∀ j, m.rd j = m'.rd j) : m = m' := funext h
end Mem
-- @only ours*:default
-- declarative: memories as SMT arrays; the replay redoes array extensionality with `Mem.ext`
smt_theory memArrays
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  replay Mem.rd_wr
  replay_tactic (apply Mem.ext; intro j)
-- @endonly
-- @only grind:default
attribute [grind =] Mem.rd_wr
-- `[grind ←] Mem.ext` finds no pattern; grind's extensionality mechanism instead
attribute [ext] Mem.ext
attribute [grind ext] Mem.ext
-- @endonly
-- @end

-- @preamble h_hashmap
-- @spec Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, Std.HashMap.contains_insert, Std.HashMap.contains_erase, Std.HashMap.contains_eq_isSome_getElem?, beq_iff_eq
import Std.Data.HashMap
-- @only ours*:default
import ExtHandlers
attribute [smt_replay] Std.HashMap.getElem?_insert Std.HashMap.getElem?_erase
  Std.HashMap.contains_insert Std.HashMap.contains_erase beq_iff_eq
-- @endonly
-- @only grind:default
attribute [grind =] Std.HashMap.getElem?_insert Std.HashMap.getElem?_erase
  Std.HashMap.contains_insert Std.HashMap.contains_erase
grind_pattern beq_iff_eq => a == b
-- @endonly
-- @end

-- ===================================================================== stack (adt)

-- @problem ext_stack_1
-- @category stack
-- @uses stack
-- @lemmas Stack.pop_push, Stack.top_push
-- @note mech=adt
(s : Stack Int) (x y : Int) : ((s.push x).push y).pop.top? = some x
-- @end

-- @problem ext_stack_2
-- @category stack
-- @uses stack
-- @lemmas Stack.pop_push, Stack.size_push
-- @note mech=adt
(s : Stack Int) (x y : Int) : ((s.push x).push y).pop.pop = s ∧ ((s.push x).push y).size = s.size + 2
-- @end

-- @problem ext_stack_3
-- @category stack
-- @uses stack
-- @lemmas Stack.isEmpty_iff, Stack.size_push
-- @note mech=adt
(s : Stack Int) (x : Int) (h : s.isEmpty = true) : (s.push x).size = 1 ∧ (s.push x).isEmpty = false
-- @end

-- ===================================================================== queue (adt, model-based)

-- @problem ext_queue_1
-- @category queue
-- @uses queue
-- @lemmas Queue.toList_enqueue, List.append_assoc
-- @note mech=adt
(q : Queue Int) (a b : Int) : ((q.enqueue a).enqueue b).toList = q.toList ++ [a, b]
-- @end

-- @problem ext_queue_2
-- @category queue
-- @uses queue
-- @lemmas Queue.toList_enqueue, Queue.dequeue_some, List.length_append, List.length_cons
-- @note mech=adt
(q q' : Queue Int) (x : Int) (h : q.dequeue? = some (x, q')) :
    (q'.enqueue x).toList.length = q.toList.length
-- @proof
  rw [Queue.toList_enqueue, Queue.dequeue_some _ _ _ h]
  simp
-- @end

-- @problem ext_queue_3
-- @category queue
-- @uses queue
-- @lemmas Queue.toList_enqueue, Queue.dequeue_none, List.append_eq_nil_iff, List.cons_ne_nil
-- @note mech=adt
(q : Queue Int) (x : Int) : (q.enqueue x).dequeue? ≠ none
-- @proof
  intro h
  rw [Queue.dequeue_none, Queue.toList_enqueue] at h
  simp at h
-- @end

-- ===================================================================== fmap (adt)

-- @problem ext_fmap_1
-- @category fmap
-- @uses fmap
-- @lemmas FMap.get?_insert
-- @note mech=adt
(m : FMap) (a b : Nat) (x y : Int) (h : a ≠ b) : ((m.insert a x).insert b y).get? a = some x
-- @end

-- @problem ext_fmap_2
-- @category fmap
-- @uses fmap
-- @lemmas FMap.get?_insert, FMap.get?_erase
-- @note mech=adt
(m : FMap) (k j : Nat) (v : Int) :
    ((m.insert k v).erase k).get? k = none ∧ ((m.erase k).insert k v).get? k = some v ∧
    (k ≠ j → ((m.insert k v).erase k).get? j = m.get? j)
-- @end

-- @problem ext_fmap_3
-- @category fmap
-- @uses fmap
-- @lemmas FMap.get?_insert, FMap.contains_iff
-- @note mech=adt
(m : FMap) (k j : Nat) (v : Int) (h : m.contains j = true) : (m.insert k v).contains j = true
-- @end

-- ===================================================================== hashmap (lib: Std.HashMap)

-- @problem ext_hashmap_1
-- @category hashmap
-- @uses hashmap
-- @lemmas Std.HashMap.getElem?_insert, beq_iff_eq
-- @note mech=lib
(m : Std.HashMap Nat Int) (a b : Nat) (x : Int) (h : a ≠ b) : (m.insert a x)[b]? = m[b]?
-- @proof
  simp [Std.HashMap.getElem?_insert, h]
-- @end

-- @problem ext_hashmap_2
-- @category hashmap
-- @uses hashmap
-- @lemmas Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, beq_iff_eq
-- @note mech=lib
(m : Std.HashMap Nat Int) (a b : Nat) (x : Int) (h : a ≠ b) : ((m.insert a x).erase b)[a]? = some x
-- @proof
  simp [Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert, h, Ne.symm h]
-- @end

-- @problem ext_hashmap_3
-- @category hashmap
-- @uses hashmap
-- @lemmas Std.HashMap.contains_insert
-- @note mech=lib
(m : Std.HashMap Nat Int) (a b : Nat) (x : Int) (h : m.contains b = true) :
    (m.insert a x).contains b = true
-- @end

-- @problem ext_hashmap_4
-- @category hashmap
-- @uses hashmap
-- @lemmas Std.HashMap.size_insert, Std.HashMap.mem_iff_contains
-- @note mech=lib
(m : Std.HashMap Nat Int) (k : Nat) (v : Int) (h : m.contains k = false) :
    (m.insert k v).size = m.size + 1
-- @end

-- ===================================================================== bag (multiset / permutation)

-- @problem ext_bag_1
-- @category bag
-- @uses bag
-- @lemmas cnt, IsPerm
-- @note mech=defs
(xs : List Int) (a b : Int) : IsPerm (a :: b :: xs) (b :: a :: xs)
-- @end

-- @problem ext_bag_2
-- @category bag
-- @uses bag
-- @lemmas cnt, IsPerm
-- @note mech=defs
(xs ys : List Int) (a : Int) (h : IsPerm xs ys) : cnt a (a :: xs) = cnt a ys + 1
-- @end

-- @problem ext_bag_3
-- @category bag
-- @uses bag
-- @lemmas IsPerm, cnt_append
-- @note mech=defs
(xs ys zs : List Int) (h : IsPerm xs ys) : IsPerm (xs ++ zs) (zs ++ ys)
-- @end

-- ===================================================================== record (structures)

-- @problem ext_record_1
-- @category record
-- @uses record
-- @lemmas Account.deposit
-- @note mech=ind
(a : Account) (x : Int) :
    (a.deposit x).owner = a.owner ∧ (a.deposit x).balance = a.balance + x ∧
    (a.deposit x).frozen = a.frozen
-- @end

-- @problem ext_record_2
-- @category record
-- @uses record
-- @lemmas Account.withdraw
-- @note mech=ind
(a : Account) (x : Int) (h : 0 ≤ a.balance) : 0 ≤ (a.withdraw x).balance
-- @end

-- @problem ext_record_3
-- @category record
-- @uses record
-- @lemmas Account.withdraw, Account.freeze, Account.deposit
-- @note mech=ind
(a : Account) (x y : Int) : (a.freeze.withdraw x).balance = a.balance ∧
    ({ a with owner := 7 }.deposit y).owner = 7
-- @end

-- ===================================================================== enum (inductive enumeration)

-- @problem ext_enum_1
-- @category enum
-- @uses enum
-- @lemmas Light.next, Light.cases
-- @note mech=ind
(l : Light) : l.next.next.next = l
-- @proof
  cases l <;> rfl
-- @end

-- @problem ext_enum_2
-- @category enum
-- @uses enum
-- @lemmas Light.next, Light.canGo, Light.cases
-- @note mech=ind
(l : Light) (h : l.canGo = true) : l.next = Light.yellow
-- @proof
  cases l <;> simp_all [Light.canGo, Light.next]
-- @end

-- @problem ext_enum_3
-- @category enum
-- @uses enum
-- @lemmas Light.next, Light.cases
-- @note mech=ind
(l : Light) (h1 : l ≠ Light.red) (h2 : l ≠ Light.green) : l.next = Light.red
-- @proof
  cases l <;> simp_all [Light.next]
-- @end

-- ===================================================================== expr (AST + evaluator)

-- @problem ext_expr_1
-- @category expr
-- @uses expr
-- @lemmas Ex.eval
-- @note mech=ind
(env : Nat → Int) (a b : Ex) :
    (Ex.add a (Ex.neg (Ex.add b (Ex.lit 2)))).eval env = a.eval env - b.eval env - 2
-- @end

-- @problem ext_expr_2
-- @category expr
-- @uses expr
-- @lemmas Ex.eval, Ex.fold
-- @note mech=ind
(env : Nat → Int) (a b : Int) (e : Ex) :
    (Ex.add (Ex.fold (Ex.add (Ex.lit a) (Ex.lit b))) e).eval env = a + b + e.eval env
-- @end

-- @problem ext_expr_3
-- @category expr
-- @uses expr
-- @lemmas Ex.eval, Ex.fold
-- @note mech=ind
(env : Nat → Int) (i : Nat) (h : env i = 5) :
    (Ex.fold (Ex.neg (Ex.lit 3))).eval env + (Ex.fold (Ex.var i)).eval env = 2
-- @end

-- ===================================================================== result (option-like)

-- @problem ext_result_1
-- @category result
-- @uses result
-- @lemmas safeDiv, Res.getD
-- @note mech=ind
(a : Int) : (safeDiv a 0).getD 7 = 7
-- @end

-- @problem ext_result_2
-- @category result
-- @uses result
-- @lemmas Res.bind
-- @note mech=ind
(r : Res) (c : Nat) (h : r = .err c) : (r.bind fun v => .ok (v + 1)) = .err c
-- @end

-- @problem ext_result_3
-- @category result
-- @uses result
-- @lemmas safeDiv, Res.bind, Res.getD
-- @note mech=ind
(a b : Int) (h : b ≠ 0) : ((safeDiv a b).bind fun v => .ok (v + 1)).getD 0 = a / b + 1
-- @end

-- ===================================================================== recfun (recursive definitions)

-- @problem ext_recfun_1
-- @category recfun
-- @uses recfun
-- @lemmas sumTo
-- @note mech=defs
(n : Nat) : sumTo (n + 2) = sumTo n + 2 * n + 3
-- @end

-- @problem ext_recfun_2
-- @category recfun
-- @uses recfun
-- @lemmas fib
-- @note mech=defs
(n : Nat) (h1 : fib n = 3) (h2 : fib (n + 1) = 5) : fib (n + 3) = 13
-- @end

-- @problem ext_recfun_3
-- @category recfun
-- @uses recfun
-- @lemmas isEv, isOd
-- @note mech=defs
(n : Nat) (h : isEv n = true) : isEv (n + 2) = true ∧ isOd (n + 1) = true
-- @end

-- @problem ext_recfun_4
-- @category recfun
-- @uses recfun
-- @lemmas ilog2
-- @note mech=defs
(n : Nat) (h : 4 ≤ n) (h2 : ilog2 (n / 4) = 3) : ilog2 n = 5
-- @proof
  rw [ilog2, dif_neg (by omega), ilog2, dif_neg (by omega), Nat.div_div_eq_div_mul, h2]
-- @end

-- @problem ext_recfun_5
-- @category recfun
-- @uses recfun
-- @lemmas triSum_succ
-- @note mech=eqlemma
(n : Nat) (h : n ≤ triSum n) : 2 * n + 1 ≤ triSum (n + 1)
-- @end

-- ===================================================================== tclass (type classes)

-- @problem ext_tclass_1
-- @category tclass
-- @uses tclass
-- @lemmas Mon.unit_op, Mon.op_unit
-- @note mech=class
{α : Type} [Mon α] (a b : α) : Mon.op (Mon.op Mon.unit a) (Mon.op b Mon.unit) = Mon.op a b
-- @end

-- @problem ext_tclass_2
-- @category tclass
-- @uses tclass
-- @lemmas Mon.op_assoc
-- @note mech=class
{α : Type} [Mon α] (a b c d : α) :
    Mon.op (Mon.op a b) (Mon.op c d) = Mon.op a (Mon.op (Mon.op b c) d)
-- @end

-- @problem ext_tclass_3
-- @category tclass
-- @uses tclass
-- @lemmas mconcat, Mon.op_unit
-- @note mech=class
{α : Type} [Mon α] (a b : α) : mconcat [a, b] = Mon.op a b
-- @end

-- @problem ext_tclass_4
-- @category tclass
-- @uses tclass
-- @lemmas Pre.trans
-- @note mech=class
{α : Type} [Pre α] (a b c d : α) (h1 : Pre.le a b) (h2 : Pre.le b c) (h3 : Pre.le c d) :
    Pre.le a d
-- @end

-- @problem ext_tclass_5
-- @category tclass
-- @uses tclass
-- @lemmas beq_iff_eq
-- @note mech=class
{α : Type} [BEq α] [LawfulBEq α] (x y : α) (l : List α) (h : (x == y) = true) (hm : y ∈ l) :
    x ∈ l
-- @proof
  rw [beq_iff_eq] at h
  subst h
  exact hm
-- @end

-- ===================================================================== pred (user predicates)

-- @problem ext_pred_1
-- @category pred
-- @uses pred
-- @lemmas Sorted
-- @note mech=pred
(x y : Int) (l : List Int) (h : Sorted (y :: l)) (hxy : x ≤ y) : Sorted (x :: y :: l)
-- @end

-- @problem ext_pred_2
-- @category pred
-- @uses pred
-- @lemmas AllPos, List.forall_mem_cons
-- @note mech=pred
(x : Int) (l : List Int) (h : AllPos l) (hx : 0 < x) : AllPos (x :: l)
-- @proof
  simp only [AllPos, List.forall_mem_cons] at *
  exact ⟨hx, h⟩
-- @end

-- @problem ext_pred_3
-- @category pred
-- @uses pred
-- @lemmas AllPos, List.mem_append
-- @note mech=pred
(l m : List Int) (h1 : AllPos l) (h2 : AllPos m) : AllPos (l ++ m)
-- @end

-- ===================================================================== rel (relations, transition systems)

-- @problem ext_rel_1
-- @category rel
-- @uses rel
-- @lemmas Star.refl, Star.step
-- @note mech=pred
(r : Nat → Nat → Prop) (a b c : Nat) (h1 : r a b) (h2 : r b c) : Star r a c
-- @proof
  exact Star.step _ _ _ h1 (Star.step _ _ _ h2 (Star.refl _))
-- @end

-- @problem ext_rel_2
-- @category rel
-- @uses rel
-- @lemmas Star.trans, Star.single
-- @note mech=pred
(r : Nat → Nat → Prop) (a b c d : Nat) (h1 : Star r a b) (h2 : r b c) (h3 : Star r c d) :
    Star r a d
-- @proof
  exact Star.trans h1 (Star.step _ _ _ h2 h3)
-- @end

-- @problem ext_rel_3
-- @category rel
-- @uses rel
-- @lemmas Star.inv
-- @note mech=pred; needs a higher-order instance P := fun n => n % 2 = 0
(a b : Nat) (h : Star (fun s t => t = s + 2) a b) (ha : a % 2 = 0) : b % 2 = 0
-- @proof
  exact Star.inv (fun n => n % 2 = 0) (fun s t hs ht => by subst ht; omega) ha h
-- @end

-- @problem ext_rel_4
-- @category rel
-- @uses rel
-- @lemmas SysStep, SysInv
-- @note mech=pred
(s t : Sys) (hinv : SysInv s) (hstep : SysStep s t) : SysInv t
-- @end

-- ===================================================================== index (Array / List / Fin)

-- @problem ext_index_1
-- @category index
-- @uses index
-- @lemmas Array.getElem?_set
-- @note mech=lib
(a : Array Int) (i j : Nat) (v : Int) (hi : i < a.size) (hne : i ≠ j) : (a.set i v hi)[j]? = a[j]?
-- @end

-- @problem ext_index_2
-- @category index
-- @uses index
-- @lemmas Array.size_push, Array.getElem?_push
-- @note mech=lib
(a : Array Int) (x : Int) : (a.push x).size = a.size + 1 ∧ (a.push x)[a.size]? = some x
-- @end

-- @problem ext_index_3
-- @category index
-- @uses index
-- @lemmas List.getElem?_set_ne
-- @note mech=lib
(l : List Int) (i j k : Nat) (v w : Int) (h1 : i ≠ k) (h2 : j ≠ k) :
    ((l.set i v).set j w)[k]? = l[k]?
-- @end

-- @problem ext_index_4
-- @category index
-- @uses index
-- @lemmas Fin.isLt
-- @note mech=lib
(n : Nat) (i j : Fin n) (h : n ≤ 5) : i.val + j.val ≤ 8
-- @end

-- @problem ext_index_5
-- @category index
-- @uses index
-- @lemmas Array.getElem_set, Array.size_set
-- @note mech=lib; dependent quantifier over a proof of `j < a.size`
(a : Array Int) (i : Nat) (v : Int) (hi : i < a.size) (hv : 0 ≤ v)
    (hall : ∀ j (hj : j < a.size), 0 ≤ a[j]) : ∀ j (hj : j < a.size), 0 ≤ (a.set i v hi)[j]'(by simpa using hj)
-- @proof
  intro j hj
  rw [Array.getElem_set]
  split
  · exact hv
  · exact hall j hj
-- @end

-- ===================================================================== string

-- @problem ext_string_1
-- @category string
-- @uses string
-- @lemmas String.length_append, String.length_push
-- @note mech=lib
(s t : String) (c : Char) : ((s ++ t).push c).length = s.length + t.length + 1
-- @end

-- @problem ext_string_2
-- @category string
-- @uses string
-- @lemmas String.length_append
-- @note mech=lib
(s t : String) (h : s.length > 0) : (t ++ s).length > t.length
-- @end

-- ===================================================================== bits (Nat bit operations)

-- @problem ext_bits_1
-- @category bits
-- @uses bits
-- @lemmas Nat.and_le_left, Nat.and_le_right
-- @note mech=lib
(x y : Nat) : x &&& y ≤ x + y ∧ x &&& y ≤ y
-- @end

-- @problem ext_bits_2
-- @category bits
-- @uses bits
-- @lemmas Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.pow_zero
-- @note mech=lib
(x : Nat) (h : x < 16) : x <<< 2 < 64 ∧ x >>> 1 ≤ x
-- @proof
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  constructor <;> simp <;> omega
-- @end

-- @problem ext_bits_3
-- @category bits
-- @uses bits
-- @lemmas Nat.and_comm
-- @note mech=lib
(flags m : Nat) (h : flags &&& m = 0) : m &&& flags = 0
-- @end

-- ===================================================================== hof (higher-order functions)

-- @problem ext_hof_1
-- @category hof
-- @uses hof
-- @lemmas List.length_map
-- @note mech=hof
(xs : List Int) : (xs.map (fun x => x + 1)).length = xs.length
-- @end

-- @problem ext_hof_2
-- @category hof
-- @uses hof
-- @lemmas List.mem_filter
-- @note mech=hof
(xs : List Int) : ∀ y ∈ xs.filter (fun x => decide (x > 0)), y > 0
-- @end

-- @problem ext_hof_3
-- @category hof
-- @uses hof
-- @lemmas List.foldl_append, List.foldl_cons, List.foldl_nil
-- @note mech=hof
(xs : List Int) (x : Int) :
    (xs ++ [x]).foldl (fun acc y => acc + y) 0 = xs.foldl (fun acc y => acc + y) 0 + x
-- @end

-- @problem ext_hof_4
-- @category hof
-- @uses hof
-- @lemmas List.mem_map
-- @note mech=hof
(xs : List Int) (y : Int) (h : y ∈ xs.map (fun x => 2 * x)) : y % 2 = 0
-- @proof
  simp only [List.mem_map] at h
  obtain ⟨a, _, rfl⟩ := h
  omega
-- @end

-- ===================================================================== nonlin (non-linear lemmas)

-- @problem ext_nonlin_1
-- @category nonlin
-- @uses nonlin
-- @lemmas Int.mul_le_mul
-- @note mech=nl
(x y : Int) (hx : 0 ≤ x) (hx2 : x ≤ 10) (hy : 0 ≤ y) (hy2 : y ≤ 10) : x * y ≤ 100
-- @proof
  have := Int.mul_le_mul hx2 hy2 hy (by decide : (0 : Int) ≤ 10)
  omega
-- @end

-- @problem ext_nonlin_2
-- @category nonlin
-- @uses nonlin
-- @lemmas sq_mono
-- @note mech=nl
(i n : Int) (h0 : 0 ≤ i) (h : i < n) : i * i < n * n + 1
-- @proof
  have := sq_mono i n h0 (Int.le_of_lt h)
  omega
-- @end

-- ===================================================================== h_abs (handler: functions as SMT terms)

-- @problem ext_h_abs_1
-- @category h_abs
-- @uses h_abs
-- @lemmas iabs
-- @note mech=handler
(x y : Int) : iabs (x + y) ≤ iabs x + iabs y
-- @end

-- @problem ext_h_abs_2
-- @category h_abs
-- @uses h_abs
-- @lemmas clamp, imax
-- @note mech=handler
(lo hi x : Int) (h : lo ≤ hi) : lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi ∧ clamp lo hi x ≤ imax hi x
-- @end

-- @problem ext_h_abs_3
-- @category h_abs
-- @uses h_abs
-- @lemmas iabs, imax
-- @note mech=handler
(x : Int) : iabs (iabs x) = iabs x ∧ iabs (-x) = iabs x ∧ imax x (-x) = iabs x
-- @end

-- ===================================================================== h_set (handler: sets → SMT sets)

-- @problem ext_h_set_1
-- @category h_set
-- @uses h_set
-- @lemmas MSet.mem_ins
-- @note mech=handler
(s : MSet Int) (a b : Int) : MSet.mem a (MSet.ins b (MSet.ins a s))
-- @end

-- @problem ext_h_set_2
-- @category h_set
-- @uses h_set
-- @lemmas MSet.mem_inter, MSet.mem_union
-- @note mech=handler
(s t : MSet Int) (x : Int) (h : MSet.mem x (MSet.inter s t)) : MSet.mem x (MSet.union t s)
-- @end

-- @problem ext_h_set_3
-- @category h_set
-- @uses h_set
-- @lemmas MSet.sub_iff
-- @note mech=handler
(s t u : MSet Int) (h1 : MSet.Sub s t) (h2 : MSet.Sub t u) : MSet.Sub s u
-- @end

-- @problem ext_h_set_4
-- @category h_set
-- @uses h_set
-- @lemmas MSet.sub_iff, MSet.mem_ins, MSet.mem_union, MSet.mem_empty
-- @note mech=handler
(s : MSet Int) (a : Int) (h : MSet.mem a s) :
    MSet.Sub (MSet.ins a s) (MSet.union s MSet.empty)
-- @end

-- ===================================================================== h_store (handler: memory → SMT arrays)

-- @problem ext_h_store_1
-- @category h_store
-- @uses h_store
-- @lemmas Mem.rd_wr
-- @note mech=handler
(m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x
-- @end

-- @problem ext_h_store_2
-- @category h_store
-- @uses h_store
-- @lemmas Mem.rd_wr
-- @note mech=handler
(m : Mem) (a b : Int) :
    ((m.wr a (m.rd b)).wr b (m.rd a)).rd a = m.rd b ∧ ((m.wr a (m.rd b)).wr b (m.rd a)).rd b = m.rd a
-- @end

-- @problem ext_h_store_3
-- @category h_store
-- @uses h_store
-- @lemmas Mem.rd_wr, Mem.ext
-- @note mech=handler; extensionality
(m : Mem) (a v w : Int) : (m.wr a v).wr a w = m.wr a w
-- @proof
  apply Mem.ext
  intro j
  simp only [Mem.rd_wr]
  by_cases hj : j = a <;> simp [hj]
-- @end

-- ===================================================================== h_hashmap (handler: HashMap → SMT arrays)

-- @problem ext_h_hashmap_1
-- @category h_hashmap
-- @uses h_hashmap
-- @lemmas Std.HashMap.getElem?_insert, beq_iff_eq
-- @note mech=handler
(m : Std.HashMap Int Int) (a b x y : Int) (h : a ≠ b) : ((m.insert a x).insert b y)[a]? = some x
-- @proof
  rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
  simp [Ne.symm h]
-- @end

-- @problem ext_h_hashmap_2
-- @category h_hashmap
-- @uses h_hashmap
-- @lemmas Std.HashMap.getElem?_insert, Std.HashMap.getElem?_erase, Std.HashMap.contains_insert, Std.HashMap.contains_erase, beq_iff_eq
-- @note mech=handler
(m : Std.HashMap Int Int) (a x : Int) :
    ((m.insert a x).erase a)[a]? = none ∧ ((m.erase a).insert a x).contains a = true
-- @proof
  simp [Std.HashMap.getElem?_erase, Std.HashMap.contains_insert]
-- @end

-- @problem ext_h_hashmap_3
-- @category h_hashmap
-- @uses h_hashmap
-- @lemmas Std.HashMap.contains_insert, Std.HashMap.contains_erase, beq_iff_eq
-- @note mech=handler
(m : Std.HashMap Int Int) (a b x : Int) (h : m.contains b = true) (hab : a ≠ b) :
    ((m.insert a x).erase a).contains b = true
-- @proof
  simp [Std.HashMap.contains_erase, Std.HashMap.contains_insert, h, hab]
-- @end
