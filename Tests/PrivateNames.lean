import Smgmt
/-! Private constants in the replay scripts. The replay runs tactic scripts built as strings
(`simp only [@[smt_replay] rules, @[smt_inline] equations]`, `grind only [core lemmas]`); a
private name (`_private.M.0.x`) did not parse there, so every replay that needed a private rule or
lemma failed. (In a `module`, every non-`public` declaration is private: `Tests/ModuleUse*.lean`.) -/
namespace SmgmtTests.PrivateNames
open Smgmt

-- an `@[smt_inline]` private definition (its equation in `simp only [...]`)
@[smt_inline] private def imax (a b : Int) : Int := if a ≤ b then b else a

example (a b : Int) : a ≤ imax a b ∧ b ≤ imax a b := by smt

-- a private `@[smt_replay]` rule of a term handler
def pairDistinct (a b c : Int) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c
private theorem pairDistinct_iff (a b c : Int) : pairDistinct a b c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  Iff.rfl
attribute [smt_replay] pairDistinct_iff

@[smt_handler pairDistinct] def pairDistinctHandler : SmtHandler := fun ctx e => do
  let #[a, b, c] := e.getAppArgs | return none
  return some (.list [.atom "distinct", ← ctx.trans a, ← ctx.trans b, ← ctx.trans c])

example (x y z : Int) (h : pairDistinct x y z) (h1 : x = 1) : z ≠ 1 := by smt

-- a private theory rewrite rule (`replay`)
def Mem := Int → Int
def Mem.rd (m : Mem) (a : Int) : Int := m a
def Mem.wr (m : Mem) (a v : Int) : Mem := fun j => if j = a then v else m j
private theorem Mem.rd_wr (m : Mem) (a v b : Int) :
    (m.wr a v).rd b = if b = a then v else m.rd b := rfl

smt_theory privMem
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  replay Mem.rd_wr

example (m : Mem) (a b x y : Int) (h : a ≠ b) : ((m.wr a x).wr b y).rd a = x := by smt

end SmgmtTests.PrivateNames
