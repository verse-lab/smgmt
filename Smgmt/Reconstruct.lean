module
public meta import Lean
public meta import Smgmt.Translate
public meta import Smgmt.Mono

public meta section
/-!
# Mapping solver output back to Lean

* `toLean` turns an SMT term (from an instantiation reported by the solver) back into a Lean term,
  using the reverse cache of the translator, the key lambdas of uninterpreted symbols, and a few
  arithmetic constructors.
* `instantiateFact` re-instantiates a fact at those terms *in Lean*, producing a proof checked by
  the kernel.  Anything that does not type-check is silently dropped: the solver is untrusted.
-/
namespace Smgmt
open Lean Meta

private def natLit (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit n) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit n))

private def intLit (i : Int) : Expr :=
  let n := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Int) (mkRawNatLit i.natAbs)
    (mkApp (mkConst ``instOfNat) (mkRawNatLit i.natAbs))
  if i < 0 then mkApp3 (mkConst ``Neg.neg [0]) (mkConst ``Int) (mkConst ``Int.instNegInt) n else n

private def natCast (e : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) e

/-- Context for mapping solver terms back to Lean. -/
structure MapCtx where
  st : TransState
  /-- arithmetic-normalised SMT term ↦ the Lean terms it was translated from -/
  rev : Std.HashMap SExpr (Array Expr) := {}
  /-- applicator symbol ↦ the Lean function type of its first argument -/
  apTypes : Std.HashMap String Expr := {}
  /-- `if`-then-else terms of the problem by their branches: `(a, b)` ↦ the terms `ite c a b` -/
  ites : Std.HashMap (Expr × Expr) (Array Expr) := {}
  /-- the solver's skolems, atom ↦ definition (`SolverResult.skolems`); empty: skolems are not
  mapped back -/
  skDefs : Std.HashMap String SExpr := {}
  /-- the Lean witnesses of the solver's quantifier skolems so far, by atom (`skolemTerm`) -/
  skCache : Option (IO.Ref (Std.HashMap String (Option Expr))) := none
  /-- … and of all variables of a skolemised quantifier, by quantifier -/
  blockCache : Option (IO.Ref (Std.HashMap SExpr (Option (Array Expr)))) := none
  /-- proved hypotheses (proof, type) that the mapped terms come with: the properties of the
  skolems' witnesses (`canonWitness`) -/
  lemmas : Option (IO.Ref (Array (Expr × Expr))) := none

def MapCtx.ofState (st : TransState) : MapCtx := Id.run do
  let mut rev : Std.HashMap SExpr (Array Expr) := {}
  for (e, s) in st.termCache.toList do
    let k := s.normArith
    rev := rev.insert k ((rev.getD k #[]).push e)
  let mut apTypes : Std.HashMap String Expr := {}
  for (ty, srt) in st.sorts.toList do
    if let some ap := st.applies[srt.toString]? then
      unless apTypes.contains ap do apTypes := apTypes.insert ap ty
  let mut ites : Std.HashMap (Expr × Expr) (Array Expr) := {}
  for (e, _) in st.termCache.toList do
    if e.isAppOfArity ``ite 5 then
      let k := (e.getArg! 3, e.getArg! 4)
      ites := ites.insert k ((ites.getD k #[]).push e)
  return { st, rev, apTypes, ites }

/-- `ctx` mapping the solver's quantifier skolems (definitions `skDefs`) back to Lean witnesses
(`skolemTerm`), whose properties are collected in `lemmas`. -/
def MapCtx.withSkolems (ctx : MapCtx) (skDefs : Std.HashMap String SExpr) : IO MapCtx := do
  let skCache ← IO.mkRef {}
  let blockCache ← IO.mkRef {}
  let lemmas ← IO.mkRef #[]
  return { ctx with skDefs, skCache := some skCache, blockCache := some blockCache, lemmas := some lemmas }

/-- The proved hypotheses collected while mapping terms back (`MapCtx.lemmas`). -/
def MapCtx.collected (ctx : MapCtx) : IO (Array (Expr × Expr)) := do
  match ctx.lemmas with
  | some r => r.get
  | none => return #[]

/-- `e`, or `e` coerced between `Nat` and `Int`, at type `expected`. -/
def coerceTo (e expected : Expr) : MetaM (Option Expr) := do
  let ty ← inferType e
  if ← isDefEq ty expected then return some e
  if (← isNatType ty) && (← isIntType expected) then return some (natCast e)
  if (← isIntType ty) && (← isNatType expected) then
    match e.getAppFnArgs with
    | (``Nat.cast, #[_, _, n]) | (``NatCast.natCast, #[_, _, n]) | (``Int.ofNat, #[n]) => return some n
    | _ => return some (mkApp (mkConst ``Int.toNat) e)
  return none

private def checkTy (e expected : Expr) : MetaM (Option Expr) := do
  if ← isDefEq (← inferType e) expected then return some e else return none

/-- Lean term for the linear form `l` at the arithmetic type `expected` (`Nat` or `Int`), given
a translation `atom` of its monomials. For `Nat`, negative parts become truncated subtraction:
any term of the right type gives a sound instance, and this one is the solver's whenever the
difference is non-negative. -/
private def linToLean (l : SExpr.Lin) (isNat : Bool)
    (atom : SExpr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let lit (k : Nat) : Expr := if isNat then natLit k else intLit k
  let mut pos : Array Expr := #[]
  let mut neg : Array Expr := #[]
  for (t, k) in l.sorted do
    let some e ← atom t | return none
    let m ← if k.natAbs == 1 then pure e else mkAppM ``HMul.hMul #[lit k.natAbs, e]
    if k > 0 then pos := pos.push m else neg := neg.push m
  if l.const > 0 then pos := pos.push (lit l.const.natAbs)
  if l.const < 0 then neg := neg.push (lit l.const.natAbs)
  let sum (xs : Array Expr) : MetaM (Option Expr) := do
    if xs.isEmpty then return none
    return some (← xs[1:].foldlM (fun acc x => mkAppM ``HAdd.hAdd #[acc, x]) xs[0]!)
  match ← sum pos, ← sum neg with
  | none, none => return some (lit 0)
  | some p, none => return some p
  | some p, some n => return some (← mkAppM ``HSub.hSub #[p, n])
  | none, some n => if isNat then return some (lit 0) else return some (← mkAppM ``Neg.neg #[n])

/-- Solver-chosen arbitrary elements of a sort (`@ground_term_4`, finite model finding's
domain elements `@uc_U_0`). -/
def isArbitraryElem (a : String) : Bool :=
  a.startsWith "@ground_term" || a.startsWith "@uc_"

/-- Solver-internal symbols without a Lean counterpart: skolems (`@quantifiers_skolemize_3`) and
finite model finding's cardinality terms (`(_ fmf.card U 2)`, `(_ fmf.combined_card 4)`, which
cvc5 does not even accept as input). Not the arbitrary elements (`isArbitraryElem`). -/
def isSolverInternal (a : String) : Bool :=
  (a.startsWith "@" && !isArbitraryElem a) || a.startsWith "fmf."

/-- Some term of type `expected`: a local variable, or `Classical.ofNonempty`. -/
def arbitraryTerm (expected : Expr) : MetaM (Option Expr) := do
  if (← whnfR expected).isSort then return none
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then continue
    if ← isDefEq d.type expected then return some d.toExpr
  try
    let u ← getLevel expected
    let some inst ← synthInstance? (mkApp (mkConst ``Nonempty [u]) expected) | return none
    return some (mkApp2 (mkConst ``Classical.ofNonempty [u]) expected inst)
  catch _ => return none

/-- A closed term of type `expected` that occurs in `es` (at most `limit` subterms looked at). -/
partial def occurringTerm (es : Array Expr) (expected : Expr) (limit : Nat := 20000) :
    MetaM (Option Expr) := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let count ← IO.mkRef 0
  let rec go (e : Expr) : MetaM (Option Expr) := do
    if (← count.get) ≥ limit then return none
    if (← seen.get).contains e then return none
    seen.modify (·.insert e)
    count.modify (· + 1)
    if !e.hasLooseBVars && !e.hasMVar && !e.isSort then
      let ok ← try
          let t ← inferType e
          pure (!(← isProp t) && !(← whnfR t).isSort && (← isDefEq t expected))
        catch _ => pure false
      if ok then return some e
    match e with
    | .app f a => if let some r ← go f then return some r else go a
    | .lam _ t b _ | .forallE _ t b _ => if let some r ← go t then return some r else go b
    | .letE _ t v b _ =>
      if let some r ← go t then return some r
      if let some r ← go v then return some r
      go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return none
  for e in es do
    if let some r ← go (← instantiateMVars e) then return some r
  return none

/-- Some term of type `expected`: `arbitraryTerm`, or a closed term of that type in the goal
(`target` and the hypotheses): an element of a type without an instance, e.g. `l.getLast h : α`
or `⟨n, hn⟩ : {n // 0 < n}` (the default of the reading of an application whose proof argument
is not at hand, `Proof.symPhiBody`). -/
def elementOf (target expected : Expr) : MetaM (Option Expr) := do
  if let some e ← arbitraryTerm expected then return some e
  -- (`arbitraryTerm` gives no element of a sort: `Prop`, the type of a `Prop`-valued application
  -- `p i h`, has the instance `Nonempty Prop`)
  try
    let u ← getLevel expected
    if let some inst ← synthInstance? (mkApp (mkConst ``Nonempty [u]) expected) then
      return some (mkApp2 (mkConst ``Classical.ofNonempty [u]) expected inst)
  catch _ => pure ()
  if (← whnfR expected).isSort then return none
  let hs := (← getLCtx).foldl (init := #[target]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.type
  occurringTerm hs expected

/-- A proof of the proposition `ty` for an erased proof argument (`FunSym.proofMask`): a local
hypothesis, an instance (`[EquivBEq α]`), or `decide` for a closed decidable proposition. -/
def findProof (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  if ty.hasExprMVar then return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isDefEq d.type ty then return some d.toExpr
  if (← isClass? ty).isSome then
    if let some i ← (try synthInstance? ty catch _ => pure none) then return some i
  if !ty.hasFVar then
    try
      if (← whnfD (← mkDecide ty)).isConstOf ``true then return some (← mkDecideProof ty)
    catch _ => pure ()
  return none

/-- A rational constant as the solver prints it: `3`, `3.0`, `0.5`, `(- c)`, `(/ p q)`. -/
partial def ratConst? : SExpr → Option (Int × Nat)
  | .atom a =>
    match a.splitOn "." with
    | [x] => x.toNat?.map fun n => ((n : Int), 1)
    | [x, y] => do
      let n ← x.toNat?
      let f ← (if y.isEmpty then some 0 else y.toNat?)
      let d := 10 ^ y.length
      return ((n * d + f : Nat), d)
    | _ => none
  | .list [.atom "-", c] => (ratConst? c).map fun (n, d) => (-n, d)
  | .list [.atom "/", p, q] => do
    let (n₁, d₁) ← ratConst? p
    let (n₂, d₂) ← ratConst? q
    if n₂ == 0 then none
    -- (n₁/d₁) / (n₂/d₂) = n₁ d₂ / (d₁ n₂)
    let num := n₁ * d₂ * (if n₂ < 0 then -1 else 1)
    return (num, d₁ * n₂.natAbs)
  | _ => none

/-- The Lean `Rat` term `n / d` (numerals, `-`, `/`). -/
def ratLit (q : Int × Nat) : MetaM Expr := do
  let (n, d) := q
  let g := Nat.gcd n.natAbs d
  let (n, d) := if g > 1 then (n / g, d / g) else (n, d)
  let rat := mkConst ``Rat
  let num ← mkNumeral rat n.natAbs
  let num ← if n < 0 then mkAppM ``Neg.neg #[num] else pure num
  if d == 1 then return num
  mkAppM ``HDiv.hDiv #[num, ← mkNumeral rat d]

/-- The value of an SMT-LIB bitvector constant: `#b0101`, `#x0f`, `(_ bv5 8)`. -/
def bvConst? (s : SExpr) : Option Nat :=
  let digits (base : Nat) (ds : List Char) : Option Nat :=
    if ds.isEmpty then none else ds.foldl (init := some 0) fun acc c => acc.bind fun n =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
      d.bind fun d => if d < base then some (base * n + d) else none
  match s with
  | .atom a =>
    match a.toList with
    | '#' :: 'b' :: ds => digits 2 ds
    | '#' :: 'x' :: ds => digits 16 ds
    | _ => none
  | .list [.atom "_", .atom b, _] =>
    match b.toList with
    | 'b' :: 'v' :: ds => digits 10 ds
    | _ => none
  | _ => none

/-! ## The solver's quantifier skolems and nested quantifiers

cvc5 skolemises a quantified formula `¬∀ x₁ … xₙ, φ` that becomes true (an `∃` of the problem, a
`∀` in the negated goal or in a premise, at an instance of the enclosing quantifiers) by fresh
constants `(@quantifiers_skolemize (forall ((x₁ σ₁) … (xₙ σₙ)) φ) i)`, and instantiates the
quantifiers nested in our formulas (`(instantiations (forall … ψ) …)`, not one of our prenex
facts). Its formulas are its rewritten forms of subformulas of ours, which keep the unique names of
our bound variables (`x!33`; a variable that its prenexing or miniscoping copies gets a fresh
name `BOUND_VARIABLE_k`). By these names they are mapped to the quantifiers of the problem
(`QuantInfo`, recorded by the translation), and the values of the enclosing bound variables are
found by matching the translation of our formula against the solver's (`SkMap.unify`).

* A skolem becomes the *canonical witness* of the Lean formula `L` of its bound variable, with the
  enclosing variables at their values (`canonWitness`): `ε x, b x` for `L = ∃ x, b x`, with the
  proved property `L → b (ε x, b x)`, and `ε x, ¬b x` for `L = ∀ x, b x`, with `¬L → ¬b (ε x, ¬b x)`
  (`Classical.epsilon`, so the property holds whatever `L` is). A skolem of a later variable of a
  block is the witness of its formula with the earlier ones' witnesses substituted.
* An instance at `t` of a nested quantifier becomes the proved `L → b t` (`∀`), or `¬L → ¬b t`
  (`∃` in a negative position) (`nestedInstanceLemmas`).

`grind` connects these to the replayed instances propositionally: `L` is a subformula of an
instance (or the goal), syntactically. Nothing is trusted: every witness is a Lean term and every
property is proved; a wrong match only gives a useless hypothesis.
-/

namespace Sk

theorem exists_spec {α : Sort u} [h : Nonempty α] (p : α → Prop) :
    (∃ x, p x) → p (@Classical.epsilon α h p) := fun hex => Classical.epsilon_spec hex

theorem forall_spec {α : Sort u} [h : Nonempty α] (p : α → Prop) :
    (¬∀ x, p x) → ¬p (@Classical.epsilon α h fun x => ¬p x) := fun hn =>
  Classical.epsilon_spec (Classical.not_forall.mp hn)

theorem forall_inst {α : Sort u} (p : α → Prop) (t : α) : (∀ x, p x) → p t := fun h => h t

theorem exists_inst {α : Sort u} (p : α → Prop) (t : α) : (¬∃ x, p x) → ¬p t :=
  fun h hp => h ⟨t, hp⟩

theorem ite_prop_eq {c : Prop} [h : Decidable c] {a b : Prop} :
    @ite Prop c h a b = ((c → a) ∧ (¬c → b)) := by
  cases h with
  | isTrue hc => exact propext ⟨fun ha => ⟨fun _ => ha, fun hn => absurd hc hn⟩, fun h => h.1 hc⟩
  | isFalse hc => exact propext ⟨fun hb => ⟨fun h => absurd h hc, fun _ => hb⟩, fun h => h.2 hc⟩

end Sk

namespace SkMap

/-- `(= x true)` ↦ `x`, `(= x false)` ↦ `(not x)`, recursively (as cvc5 rewrites them). -/
partial def normBoolEq : SExpr → SExpr
  | .list [.atom "=", x, .atom "true"] | .list [.atom "=", .atom "true", x] => normBoolEq x
  | .list [.atom "=", x, .atom "false"] | .list [.atom "=", .atom "false", x] =>
    .list [.atom "not", normBoolEq x]
  | .list xs => .list (xs.map normBoolEq)
  | a => a

private def connectives : List String := ["and", "or", "not", "=>", "xor", "!"]

/-- The applications `(f args…)` in `s` other than connectives and binders. -/
partial def apps (s : SExpr) (acc : Array SExpr := #[]) : Array SExpr :=
  match s with
  | .atom _ => acc
  | .list [.atom "forall", _, body] | .list [.atom "exists", _, body] => apps body acc
  | .list (.atom h :: args) =>
    let acc := if connectives.contains h then acc else acc.push s
    args.foldl (fun acc a => apps a acc) acc
  | .list xs => xs.foldl (fun acc a => apps a acc) acc

/-- Match the pattern `p` (variables `vars`) against `t`, extending `σ`; `=` both ways. -/
partial def matchTerm (vars : Std.HashSet String) (p t : SExpr) (σ : Std.HashMap String SExpr) :
    Option (Std.HashMap String SExpr) :=
  match p with
  | .atom a =>
    if vars.contains a then
      match σ[a]? with
      | some u => if u == t || u.normArith == t.normArith then some σ else none
      | none => some (σ.insert a t)
    else if p == t then some σ else none
  | .list ps =>
    match t with
    | .list ts =>
      if ps.length != ts.length then none else
      match (ps.zip ts).foldlM (fun σ (p, t) => matchTerm vars p t σ) σ, ps, ts with
      | some σ, _, _ => some σ
      | none, [.atom "=", a, b], [.atom "=", c, d] => (matchTerm vars a d σ).bind (matchTerm vars b c ·)
      | _, _, _ => none
    | _ => none

/-- Values of the variables `pvars` of the pattern `pat` (our translation of a formula) that make
its applications those of `tgt` (the solver's rewritten instance of it): a search over the
applications containing variables, larger ones first, each matched with an application of `tgt`
with the same head or skipped (the solver may have simplified it away), at most `fuel` steps.
`none` if some variable gets no value. -/
def unify (pvars : Array String) (pat tgt : SExpr) (fuel : Nat := 2000) :
    Option (Std.HashMap String SExpr) := Id.run do
  if pvars.isEmpty then return some {}
  let vars : Std.HashSet String := pvars.foldl (·.insert ·) {}
  let pats := (apps (normBoolEq pat)).filter (·.anyAtom vars.contains)
  let mut seen : Std.HashSet SExpr := {}
  let mut ps : Array SExpr := #[]
  for p in pats do
    unless seen.contains p do seen := seen.insert p; ps := ps.push p
  ps := ps.qsort fun a b => a.toString.length > b.toString.length
  let key (s : SExpr) : String × Nat := match s with
    | .list (.atom h :: args) => (h, args.length)
    | _ => ("", 0)
  let mut byHead : Std.HashMap (String × Nat) (Array SExpr) := {}
  for t in apps (normBoolEq tgt) do
    byHead := byHead.insert (key t) ((byHead.getD (key t) #[]).push t)
  let allBound (σ : Std.HashMap String SExpr) : Bool := pvars.all σ.contains
  -- depth-first search (explicit stack: pattern index, assignment)
  let mut stack : Array (Nat × Std.HashMap String SExpr) := #[(0, {})]
  let mut steps := 0
  while h : stack.size > 0 do
    let (i, σ) := stack[stack.size - 1]
    stack := stack.pop
    steps := steps + 1
    if steps > fuel then return none
    if allBound σ then return some σ
    if h : i < ps.size then
      let p := ps[i]
      -- (skipping it is the last alternative: pushed first)
      stack := stack.push (i + 1, σ)
      if !(p.anyAtom fun a => vars.contains a && !σ.contains a) then continue
      let cands := byHead.getD (key p) #[]
      for t in cands.reverse do
        if let some σ' := matchTerm vars p t σ then stack := stack.push (i + 1, σ')
  return none

/-- `s` with the atoms in `m` replaced. -/
partial def substAtoms (s : SExpr) (m : Std.HashMap String SExpr) : SExpr :=
  match s with
  | .atom a => m.getD a s
  | .list xs => .list (xs.map (substAtoms · m))

/-- `(forall ((x s) …) body)` ↦ variables, sorts, body. -/
def forall? : SExpr → Option (Array String × Array SExpr × SExpr)
  | .list [.atom "forall", .list binders, body] => Id.run do
    let mut vs := #[]
    let mut ss := #[]
    for b in binders do
      let .list [.atom v, s] := b | return none
      vs := vs.push v
      ss := ss.push s
    return some (vs, ss, body)
  | _ => none

/-- The counter of an SMT name of ours, `x!33` ↦ `33`. -/
def counter? (n : String) : Option Nat :=
  match n.splitOn "!" with
  | [_, k] => k.toNat?
  | _ => none

/-- The names bound in `s` (by `forall`/`exists`). -/
partial def boundNames (s : SExpr) (acc : Array String := #[]) : Array String :=
  match s with
  | .atom _ => acc
  | .list [.atom q, .list bs, body] =>
    if q == "forall" || q == "exists" then
      let acc := bs.foldl (fun acc b => match b with | .list (.atom v :: _) => acc.push v | _ => acc) acc
      boundNames body acc
    else boundNames body (boundNames (.list bs) acc)
  | .list xs => xs.foldl (fun acc x => boundNames x acc) acc

/--
Our quantifiers (`QuantInfo` names) of the variables `vs` (sorts `ss`) of the solver's quantifier
with body `body`: a variable with one of our names is that quantifier's; a renamed one
(`BOUND_VARIABLE_k`, from the solver's prenexing or miniscoping) is an enclosing variable of one
of our quantifiers occurring in the formula, of its sort, in the order of the translation (our
names are numbered in that order, outer ones first): a run of renamed variables before a named
one gets the innermost candidates before it, a run after the last named one the next ones after
it.
-/
def qBinders (quants : Std.HashMap String QuantInfo) (vs : Array String) (ss : Array SExpr)
    (body : SExpr) : Option (Array String) := Id.run do
  let inner := boundNames body
  let named := (vs ++ inner).filter quants.contains
  if named.isEmpty then return none
  let taken : Std.HashSet String := (vs ++ inner).foldl (·.insert ·) {}
  -- the candidates: enclosing variables of the named quantifiers, (counter, name, sort)
  let mut pool : Array (Nat × String × SExpr) := #[]
  let mut inPool : Std.HashSet String := {}
  for n in named do
    for (_, on, _, os) in (quants.getD n default).outer do
      if on.isEmpty || taken.contains on || inPool.contains on then continue
      let some k := counter? on | continue
      let some srt := os | continue
      inPool := inPool.insert on
      pool := pool.push (k, on, srt)
  -- (and the quantifiers inside the named ones, which miniscoping can pull out of a disjunction:
  -- `∀ v, (∃ s, p s v) ∨ q v` ↦ `∀ v s, ¬p s v ∧ ¬q v`)
  let namedSet : Std.HashSet String := named.foldl (·.insert ·) {}
  for (n, qi) in quants.toArray do
    if taken.contains n || inPool.contains n then continue
    unless qi.outer.any (namedSet.contains ·.2.1) do continue
    let some k := counter? n | continue
    inPool := inPool.insert n
    pool := pool.push (k, n, qi.srt)
  pool := pool.qsort (·.1 < ·.1)
  let mut out : Array (Option String) := vs.map fun v => if quants.contains v then some v else none
  let mut used : Std.HashSet String := {}
  -- runs of renamed variables
  let mut i := 0
  while i < vs.size do
    if out[i]!.isSome then i := i + 1; continue
    let mut j := i
    while j < vs.size && out[j]!.isNone do j := j + 1
    let lo := if i == 0 then none else out[i - 1]!.bind counter?
    let hi := if j < vs.size then out[j]!.bind counter? else none
    if hi.isSome then
      -- right to left: the innermost candidates before the next named variable
      let mut bound := hi
      for p in (List.range (j - i)).reverse do
        let pos := i + p
        let cand := pool.reverse.find? fun (k, n, srt) =>
          srt == ss[pos]! && lo.all (· < k) && bound.all (k < ·) && !used.contains n
        let some (k, n, _) := cand | return none
        out := out.set! pos (some n); used := used.insert n; bound := some k
    else
      let mut bound := lo
      for pos in [i:j] do
        let cand := pool.find? fun (k, n, srt) =>
          srt == ss[pos]! && bound.all (· < k) && !used.contains n
        let some (k, n, _) := cand | return none
        out := out.set! pos (some n); used := used.insert n; bound := some k
    i := j
  if out.any (·.isNone) then return none
  return some (out.map (·.getD ""))

end SkMap

/-- An instance `Nonempty α`: synthesised, or from a local variable of type `α`. -/
def nonemptyInst (α : Expr) : MetaM (Option Expr) := do
  try
    let u ← getLevel α
    if let some i ← synthInstance? (mkApp (mkConst ``Nonempty [u]) α) then return some i
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      if ← isDefEq d.type α then return some (mkApp2 (mkConst ``Nonempty.intro [u]) α d.toExpr)
    return none
  catch _ => return none

/-- The canonical witness of the closed quantified formula `L` (see above) and its proved
property `(proof, type)`. -/
def canonWitness (L : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  match L.cleanupAnnotations with
  | .forallE n α b bi =>
    unless b.hasLooseBVars do return none
    let some inst ← nonemptyInst α | return none
    let u ← getLevel α
    let p := Expr.lam n α b bi
    let w := mkApp3 (mkConst ``Classical.epsilon [u]) α inst (.lam n α (mkNot b) bi)
    let prf := mkApp3 (mkConst ``Sk.forall_spec [u]) α inst p
    return some (w, prf, ← mkArrow (mkNot L) (mkNot (b.instantiate1 w)))
  | L' =>
    let .app (.app (.const ``Exists [u]) α) p := L' | return none
    let some inst ← nonemptyInst α | return none
    let w := mkApp3 (mkConst ``Classical.epsilon [u]) α inst p
    let prf := mkApp3 (mkConst ``Sk.exists_spec [u]) α inst p
    return some (w, prf, ← mkArrow L (mkApp p w).headBeta)

/-- The bound variable's type of the quantified formula `L`. -/
def quantDomain? (L : Expr) : Option Expr :=
  match L.cleanupAnnotations with
  | .forallE _ α _ _ => some α
  | .app (.app (.const ``Exists _) α) _ => some α
  | _ => none

mutual
/-- Map an SMT term back to a Lean term of type `expected`. Any well-typed result is fine (the
instance is re-checked); the aim is to recover the term the solver meant. -/
partial def toLean (s : SExpr) (expected : Expr) : ReaderT MapCtx MetaM (Option Expr) := do
  let ctx ← read
  let st := ctx.st
  -- 1. a term of the original problem (up to linear arithmetic normalisation)
  let cands := ctx.rev.getD s.normArith #[]
  for e in cands do
    if let some e ← checkTy e expected then return some e
  for e in cands do
    if let some e ← coerceTo e expected then return some e
  let isNat ← isNatType expected
  let isInt ← isIntType expected
  -- 2. structural reconstruction
  if ← isRatType expected then
    if let some q := ratConst? s then return some (← ratLit q)
    match s with
    | .list (.atom op :: args@(_ :: _)) =>
      if op == "to_real" then
        let [x] := args | return none
        let some x ← toLean x (mkConst ``Int) | return none
        return some (← mkAppOptM ``Int.cast #[expected, none, x])
      let some fn := (if op == "+" then some ``HAdd.hAdd else if op == "*" then some ``HMul.hMul
          else if op == "-" then some ``HSub.hSub else none) | pure ()
      let es ← args.mapM fun a => (toLean a expected).run ctx
      let es := es.filterMap id
      if es.length != args.length then return none
      if op == "-" && es.length == 1 then return some (← mkAppM ``Neg.neg #[es.head!])
      return some (← es.tail.foldlM (fun acc x => mkAppM fn #[acc, x]) es.head!)
    | _ => pure ()
  if isNat || isInt then
    if let some k := SExpr.intLit? s then
      return some (if isNat then natLit k.toNat else intLit k)
    if let .list (.atom op :: _) := s then
      if op == "+" || op == "-" || op == "*" then
        let l := s.toLin
        -- monomials are mapped at the same arithmetic type; `Nat`-typed atoms at `Int` are cast
        return ← linToLean l isNat fun t => do
          -- a non-linear product (an atom of the linear form): multiply its factors
          if let .list (.atom "*" :: fs@(_ :: _ :: _)) := t then
            let es ← fs.mapM fun f => (toLean f expected).run ctx
            let es := es.filterMap id
            if es.length != fs.length then return none
            return some (← es.tail.foldlM (fun acc x => mkAppM ``HMul.hMul #[acc, x]) es.head!)
          (toLean t expected).run ctx
  -- bitvectors: constants (`#b01`, `#x0f`, `(_ bv1 2)`) as Lean literals, the ring and bitwise
  -- operations structurally
  if let some w ← bitVecWidth? expected then
    if let some n := bvConst? s then return some (← mkNumeral expected (n % 2 ^ w))
    if let .list (.atom op :: args@(_ :: _)) := s then
      let fn? := match op with
        | "bvadd" => some ``HAdd.hAdd | "bvsub" => some ``HSub.hSub | "bvmul" => some ``HMul.hMul
        | "bvand" => some ``HAnd.hAnd | "bvor" => some ``HOr.hOr | "bvxor" => some ``HXor.hXor
        | "bvneg" => some ``Neg.neg | "bvnot" => some ``Complement.complement | _ => none
      if let some fn := fn? then
        let es ← args.mapM fun a => (toLean a expected).run ctx
        let es := es.filterMap id
        if es.length != args.length then return none
        try
          if let [x] := es then return some (← mkAppM fn #[x])
          return some (← es.tail.foldlM (fun acc x => mkAppM fn #[acc, x]) es.head!)
        catch _ => return none
  match s with
  | .atom a =>
    if a == "true" || a == "false" then
      let b := a == "true"
      if (← whnfR expected).isConstOf ``Bool then
        return some (mkConst (if b then ``Bool.true else ``Bool.false))
      if expected.isProp then return some (mkConst (if b then ``True else ``False))
      return none
    if let some e := st.symConsts[a]? then return ← coerceTo e expected
    -- a quantifier skolem: the canonical witness (`skolemTerm`)
    if ctx.skDefs.contains a then
      if let some w ← skolemTerm a then return ← coerceTo w expected
    -- an arbitrary element chosen by the solver (enumerative instantiation or finite model
    -- finding, for a sort without ground terms): any term of the type gives a sound instance
    if isArbitraryElem a then return ← arbitraryTerm expected
    if let some f := st.symFuns[a]? then
      if f.arity == 0 then return ← coerceTo f.key expected
    return none
  | .list (.atom "ite" :: [c, a, b]) =>
    let some a ← toLean a expected | return none
    let some b ← toLean b expected | return none
    -- an `if` of the problem with these branches: the solver's condition is the original one up
    -- to its rewriting (cvc5 simplifies `q = p ∧ p = q` to `p = q`; the instance terms of
    -- purified `if`s, `SExpr.unSkolem`, are its rewritten terms)
    for e in ctx.ites.getD (a, b) #[] do
      if let some e ← checkTy e expected then return some e
    let some c ← toLeanProp c | return none
    let inst ← (do
        let i? ← try synthInstance? (mkApp (mkConst ``Decidable) c) catch _ => pure none
        pure (i?.getD (mkApp (mkConst ``Classical.propDecidable) c)))
    try
      let u ← getLevel expected
      return some (mkApp5 (mkConst ``ite [u]) expected c inst a b)
    catch _ => return none
  | .list (.atom op :: args) =>
    -- curried applicator of a function-sorted term
    if let some fty := ctx.apTypes[op]? then
      let [f, x] := args | return none
      let .forallE _ dom _ _ ← whnfR fty | return none
      let some f ← toLean f fty | return none
      let some x ← toLean x dom | return none
      return ← coerceTo (mkApp f x).headBeta expected
    if let some f := st.symFuns[op]? then
      let some e ← symApp f args | return none
      return ← coerceTo e expected
    return none
  | _ => return none

/-- The application of the uninterpreted function `f` to the solver terms `args`. -/
partial def symApp (f : FunSym) (args : List SExpr) : ReaderT MapCtx MetaM (Option Expr) := do
  if f.arity != args.length then return none
  -- expected argument types are the binder types of the key lambda
  let mut key := f.key
  let mut vals := #[]
  let mut rest := args
  for i in [0:if f.proofMask.isEmpty then args.length else f.proofMask.size] do
    let .lam _ ty body _ := key | return none
    let ty := ty.instantiateRev vals
    if f.proofMask.getD i false then
      -- an erased proof argument
      let some p ← findProof ty | return none
      vals := vals.push p
    else
      let a :: rest' := rest | return none
      rest := rest'
      let some v ← toLean a ty | return none
      vals := vals.push v
    key := body
  return some (mkAppN f.key vals).headBeta

/-- Some Lean term for the solver term `s`, of whatever type: a term of the problem, an
application of an uninterpreted function or constant, or an integer term. -/
partial def toLeanAny (s : SExpr) : ReaderT MapCtx MetaM (Option Expr) := do
  let ctx ← read
  if let some e := (ctx.rev.getD s.normArith #[])[0]? then return some e
  match s with
  | .atom a =>
    if let some e := ctx.st.symConsts[a]? then return some e
    if let some f := ctx.st.symFuns[a]? then
      if f.arity == 0 then return some f.key
    if ctx.skDefs.contains a then return ← skolemTerm a
  | .list (.atom op :: args) =>
    if let some f := ctx.st.symFuns[op]? then
      if !ctx.apTypes.contains op then return ← symApp f args
    if op == "ite" then
      let [_, a, _] := args | return none
      let some a ← toLeanAny a | return none
      return ← toLean s (← inferType a)
  | _ => pure ()
  toLean s (mkConst ``Int)

/-- A Lean proposition for the solver formula `s` (the condition of an `ite`): a formula of the
problem, or built from its connectives, (dis)equalities and comparisons. Any proposition gives a
well-typed term (the instance is re-checked); the aim is the one the solver meant. -/
partial def toLeanProp (s : SExpr) : ReaderT MapCtx MetaM (Option Expr) := do
  let ctx ← read
  for e in ctx.rev.getD s.normArith #[] do
    if ← isProp e then return some e
  let all (xs : List SExpr) : ReaderT MapCtx MetaM (Option (List Expr)) := do
    let es ← xs.mapM toLeanProp
    return if es.all (·.isSome) then some (es.filterMap id) else none
  try
    match s with
    | .atom "true" => return some (mkConst ``True)
    | .atom "false" => return some (mkConst ``False)
    | .list [.atom "not", a] =>
      let some a ← toLeanProp a | return none
      return some (mkNot a)
    | .list (.atom "and" :: xs@(_ :: _)) =>
      let some es ← all xs | return none
      return some (es.dropLast.foldr Lean.mkAnd es.getLast!)
    | .list (.atom "or" :: xs@(_ :: _)) =>
      let some es ← all xs | return none
      return some (es.dropLast.foldr Lean.mkOr es.getLast!)
    | .list [.atom "=>", a, b] =>
      let some a ← toLeanProp a | return none
      let some b ← toLeanProp b | return none
      return some (← mkArrow a b)
    | .list [.atom op, a, b] =>
      if op == "=" || op == "<=" || op == "<" || op == ">=" || op == ">" then
        let some x ← toLeanAny a | return none
        let ty ← inferType x
        let some y ← toLean b ty | return none
        return some <| ← match op with
          | "=" => mkEq x y
          | "<=" => mkAppM ``LE.le #[x, y]
          | "<" => mkAppM ``LT.lt #[x, y]
          | ">=" => mkAppM ``GE.ge #[x, y]
          | _ => mkAppM ``GT.gt #[x, y]
    | _ => pure ()
    -- a Boolean-valued term
    let some e ← toLeanAny s | return none
    let ty ← whnfR (← inferType e)
    if ty.isProp then return some e
    if ty.isConstOf ``Bool then return some (← mkEq e (mkConst ``Bool.true))
    return none
  catch _ => return none

/-- The values of the enclosing variables of the block `bs` of our quantifiers (`SkMap.qBinders`
of the solver's quantifier `(forall (vs) body)`) outside it: by matching our translation of the
outermost one against the solver's formula, with its variables renamed to ours (`SkMap.unify`).
Returns the substitution, free variables ↦ Lean values. -/
partial def blockContext (vs bs : Array String) (body : SExpr) :
    ReaderT MapCtx MetaM (Option (Array Expr × Array Expr)) := do
  let ctx ← read
  let infos := bs.map (ctx.st.quants.getD · default)
  let some q0 := infos[0]? | return none
  let inBlock : Std.HashSet String := bs.foldl (·.insert ·) {}
  let mut ext : Array (FVarId × String × Expr) := #[]
  let mut seen : Std.HashSet FVarId := {}
  -- (only those the formulas mention: not the premises of a fact, or the variables of
  -- quantifiers that enclose ours but do not occur in it)
  let occurs (id : FVarId) : Bool := infos.any (·.expr.containsFVar id)
  for qi in infos do
    for (id, n, ty, _) in qi.outer do
      if inBlock.contains n || seen.contains id || !occurs id then continue
      seen := seen.insert id
      ext := ext.push (id, n, ty)
  -- (an enclosing proof, `∀ h : p, …`, has no value)
  if ext.any (·.2.1.isEmpty) then return none
  let ren : Std.HashMap String SExpr := (vs.zip bs).foldl (fun m (v, b) => m.insert v (.atom b)) {}
  let some σ := SkMap.unify (ext.map (·.2.1)) q0.smt (SkMap.substAtoms body ren)
    | trace[smgmt.reconstruct] "no match of {q0.smt} ({ext.map (·.2.1)}) in {SkMap.substAtoms body ren}"; return none
  let mut fvs := #[]
  let mut vals := #[]
  for (id, n, ty) in ext do
    let some t := σ[n]? | return none
    let some v ← toLean t (ty.replaceFVars fvs vals)
      | trace[smgmt.reconstruct] "enclosing variable {n} := {t}: not mapped back"; return none
    fvs := fvs.push (mkFVar id)
    vals := vals.push v
  return some (fvs, vals)

/-- The Lean witness of the solver's skolem `a` (`MapCtx.skDefs`), `(@quantifiers_skolemize
(forall (vs) body) i)`: the canonical witness (`canonWitness`) of the formula of our quantifier of
the `i`-th variable, at the values of its enclosing variables and with the earlier variables'
witnesses; their properties are collected in `MapCtx.lemmas`. -/
partial def skolemTerm (a : String) : ReaderT MapCtx MetaM (Option Expr) := do
  let ctx ← read
  let (some cache, some bcache, some lemmas) := (ctx.skCache, ctx.blockCache, ctx.lemmas)
    | return none
  if let some r := (← cache.get)[a]? then return r
  -- (no cycles: a skolem's formula does not mention it)
  cache.modify (·.insert a none)
  let some (.list [.atom "@quantifiers_skolemize", q, .atom k]) := ctx.skDefs[a]? | return none
  let some i := k.toNat? | return none
  let ws? ← match (← bcache.get)[q]? with
    | some ws? => pure ws?
    | none => do
      bcache.modify (·.insert q none)
      let ws? ← block q lemmas
      bcache.modify (·.insert q ws?)
      pure ws?
  let r := ws?.bind (·[i]?)
  cache.modify (·.insert a r)
  return r
where
  block (q : SExpr) (lemmas : IO.Ref (Array (Expr × Expr))) :
      ReaderT MapCtx MetaM (Option (Array Expr)) := do
    let ctx ← read
    let some (vs, ss, body) := SkMap.forall? q | return none
    let some bs := SkMap.qBinders ctx.st.quants vs ss body
      | trace[smgmt.reconstruct] "skolem of {q}: no quantifier of ours"; return none
    let some (fvs, vals) ← blockContext vs bs body
      | trace[smgmt.reconstruct] "skolem of {q} ({bs}): no values of the enclosing variables"; return none
    let mut fvs := fvs
    let mut vals := vals
    let mut ws := #[]
    let lctx ← getLCtx
    for b in bs do
      let qi := ctx.st.quants.getD b default
      let L := qi.expr.replaceFVars fvs vals
      if L.hasAnyFVar (fun id => !lctx.contains id) then
        trace[smgmt.reconstruct] "skolem of {q} ({bs}): free variables in {L}"; return none
      let some (w, prf, ty) ← canonWitness L
        | trace[smgmt.reconstruct] "skolem of {q} ({bs}): no witness of {L}"; return none
      lemmas.modify (·.push (prf, ty))
      ws := ws.push w
      fvs := fvs.push (mkFVar qi.bvar)
      vals := vals.push w
    return some ws
end

/-- The proved lemmas of the instances `tuples` of the solver's quantifier `q` (not one of our
prenex facts: one nested in our formulas, see above), mapped to our quantifiers (`SkMap.qBinders`):
for each variable, `L → b t` for a `∀` formula `L` of ours (`Sk.forall_inst`), `¬L → ¬b t` for an
`∃` (`Sk.exists_inst`), at the values of the enclosing variables and the earlier ones' instance
terms. At most `max` tuples. Returns the lemmas (proof, type) and the number of tuples not mapped. -/
def nestedInstanceLemmas (q : SExpr) (tuples : Array (Array SExpr)) (max : Nat := 1000) :
    ReaderT MapCtx MetaM (Array (Expr × Expr) × Nat) := do
  let ctx ← read
  let some (vs, ss, body) := SkMap.forall? q | return (#[], tuples.size)
  -- (an axiom of the encoding, `∀ x0!, f x0! ≥ 0` (`axVar`): nothing to replay)
  if !((vs ++ SkMap.boundNames body).any (SkMap.counter? · |>.isSome)) then return (#[], 0)
  let some bs := SkMap.qBinders ctx.st.quants vs ss body | return (#[], tuples.size)
  let some (fvs0, vals0) ← blockContext vs bs body | return (#[], tuples.size)
  let infos := bs.map (ctx.st.quants.getD · default)
  let lctx ← getLCtx
  let mut out := #[]
  let mut dropped := 0
  for tup in tuples[:max] do
    if tup.size != vs.size then dropped := dropped + 1; continue
    let mut fvs := fvs0
    let mut vals := vals0
    let mut ok := true
    let mut ls := #[]
    for h : j in [0:infos.size] do
      let qi := infos[j]
      let L := qi.expr.replaceFVars fvs vals
      if L.hasAnyFVar (fun id => !lctx.contains id) then ok := false; break
      let some α := quantDomain? L | ok := false; break
      let some t ← toLean tup[j]! α | ok := false; break
      let some u ← (try some <$> getLevel α catch _ => pure none) | ok := false; break
      match L.cleanupAnnotations with
      | .forallE n _ b bi =>
        ls := ls.push (mkApp3 (mkConst ``Sk.forall_inst [u]) α (.lam n α b bi) t,
          ← mkArrow L (b.instantiate1 t))
      | .app (.app (.const ``Exists _) _) p =>
        ls := ls.push (mkApp3 (mkConst ``Sk.exists_inst [u]) α p t,
          ← mkArrow (mkNot L) (mkNot (mkApp p t).headBeta))
      | _ => ok := false; break
      fvs := fvs.push (mkFVar qi.bvar)
      vals := vals.push t
    if ok then out := out ++ ls else dropped := dropped + 1
  return (out, dropped + (tuples.size - min tuples.size max))

/-- The closed quantified subformulas over values of the proposition `e` at propositional
positions (below `¬`, `∧`, `∨`, `↔`, implications, propositional `if`s; with `top`, `e` itself). -/
partial def quantSubformulas (e : Expr) (top : Bool) (acc : Array Expr) : MetaM (Array Expr) := do
  let e := e.consumeMData
  if e.hasLooseBVars then return acc
  let isQ ← match e with
    | .forallE _ d b _ => pure (b.hasLooseBVars && !(← isProp d) && !(← whnfR d).isSort)
    | _ =>
      if e.isAppOfArity ``Exists 2 then
        let α := e.appFn!.appArg!
        pure (!(← isProp α) && !(← whnfR α).isSort)
      else pure false
  if isQ then return if !top || acc.contains e then acc else acc.push e
  match e with
  | .forallE _ d b _ =>
    if b.hasLooseBVars || !(← isProp d) then return acc
    quantSubformulas b true (← quantSubformulas d true acc)
  | _ =>
    if e.isAppOfArity ``Not 1 then quantSubformulas e.appArg! true acc
    else if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      quantSubformulas e.appArg! true (← quantSubformulas e.appFn!.appArg! true acc)
    else if e.isAppOfArity ``ite 5 && (e.getArg! 0).isProp then
      let acc ← quantSubformulas (e.getArg! 1) true acc
      quantSubformulas (e.getArg! 4) true (← quantSubformulas (e.getArg! 3) true acc)
    else return acc

/-- The properties of the canonical witnesses (`canonWitness`) of the closed quantified
subformulas of `tops` (the goal: also itself) and `hyps` (hypotheses, instances, lemmas), and
then of those of the new properties, `rounds` times, at most `max` in all. The solver's rewriting
can remove a quantifier instead of skolemising it (miniscoping `∀ x, ¬p x ∨ r` to
`(¬∃ x, p x) ∨ r`, the `∃` being the problem's elsewhere), and with proofs (`smt.proofInstances`)
it reports only the skolems that its instances mention, not those it used propositionally: the
replay needs these witnesses anyway. -/
def subformulaSkolemLemmas (tops hyps : Array Expr) (rounds : Nat := 2) (max : Nat := 200) :
    MetaM (Array (Expr × Expr)) := do
  let lctx ← getLCtx
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  let mut todo : Array (Expr × Bool) := tops.map (·, true) ++ hyps.map (·, false)
  for _ in [0:rounds] do
    let mut fs : Array Expr := #[]
    for (e, top) in todo do
      fs ← quantSubformulas (← instantiateMVars e) top fs
    todo := #[]
    for L in fs do
      if out.size ≥ max then return out
      if seen.contains L then continue
      seen := seen.insert L
      if L.hasAnyFVar (!lctx.contains ·) then continue
      if let some (_, prf, ty) ← canonWitness L then
        out := out.push (prf, ty)
        todo := todo.push (ty, false)
  return out

/-- Instantiate the value binders of `f` with `terms`, keeping propositional premises. -/
def instantiateFact (f : Fact) (terms : Array Expr) : MetaM (Option (Expr × Expr)) := do
  forallTelescope f.type fun xs body => do
    let some (vals, props) ← splitTelescope xs body | return none
    if vals.size != terms.size then return none
    let prf ← mkLambdaFVars props (mkAppN f.proof xs)
    let ty ← mkForallFVars props body
    let prf := prf.replaceFVars vals terms
    let ty := ty.replaceFVars vals terms
    try
      Meta.check prf
      if ← isDefEq (← inferType prf) ty then return some (prf, ty) else return none
    catch _ => return none

/-- Expected Lean types of the value binders of a fact. -/
def valueBinderTypes (f : Fact) : MetaM (Option (Array Expr)) := do
  forallTelescope f.type fun xs body => do
    let some (vals, _) ← splitTelescope xs body | return none
    -- only non-dependent binder types can be used outside the telescope
    let tys ← vals.mapM fun v => inferType v
    if tys.any (fun t => t.hasAnyFVar (fun id => xs.any (·.fvarId! == id))) then return none
    return some tys

/-! ## Non-linear helper facts

The solver decides non-linear integer arithmetic; `grind` treats non-linear products and `%`/`/`
by a variable as atoms. The last reconstruction stage instantiates the following standard facts
(sign rules of products, range of `%`, the division identity) at the non-linear subterms of the
goal and hypotheses, which suffices for the usual sign and `mod` reasoning. -/

namespace NL

theorem int_mul (a b : Int) :
    (0 < a → 0 < b → 0 < a * b) ∧ (a < 0 → b < 0 → 0 < a * b) ∧
    (0 < a → b < 0 → a * b < 0) ∧ (a < 0 → 0 < b → a * b < 0) ∧
    (0 ≤ a → 0 ≤ b → 0 ≤ a * b) ∧ (a ≤ 0 → b ≤ 0 → 0 ≤ a * b) ∧
    (0 ≤ a → b ≤ 0 → a * b ≤ 0) ∧ (a ≤ 0 → 0 ≤ b → a * b ≤ 0) ∧
    (a * b = 0 ↔ a = 0 ∨ b = 0) :=
  ⟨Int.mul_pos, Int.mul_pos_of_neg_of_neg, Int.mul_neg_of_pos_of_neg, Int.mul_neg_of_neg_of_pos,
   Int.mul_nonneg, Int.mul_nonneg_of_nonpos_of_nonpos, Int.mul_nonpos_of_nonneg_of_nonpos,
   Int.mul_nonpos_of_nonpos_of_nonneg, Int.mul_eq_zero⟩

theorem int_mul_self (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem int_emod (a b : Int) :
    (b ≠ 0 → 0 ≤ a % b) ∧ (0 < b → a % b < b) ∧ (b < 0 → a % b < -b) ∧
    b * (a / b) + a % b = a := by
  refine ⟨Int.emod_nonneg a, Int.emod_lt_of_pos a, fun h => ?_, Int.mul_ediv_add_emod a b⟩
  have := Int.emod_lt_of_pos a (b := -b) (by omega)
  rwa [Int.emod_neg] at this

theorem nat_mul (a b : Nat) :
    (0 < a → 0 < b → 0 < a * b) ∧ (a * b = 0 ↔ a = 0 ∨ b = 0) ∧
    (0 < b → a ≤ a * b) ∧ (0 < a → b ≤ a * b) :=
  ⟨Nat.mul_pos, Nat.mul_eq_zero, Nat.le_mul_of_pos_right a, Nat.le_mul_of_pos_left b⟩

theorem nat_mod (a b : Nat) :
    (0 < b → a % b < b) ∧ a % b ≤ a ∧ b * (a / b) + a % b = a ∧ a / b ≤ a :=
  ⟨Nat.mod_lt a, Nat.mod_le a b, Nat.div_add_mod a b, Nat.div_le_self a b⟩

theorem sub_nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := Int.sub_nonneg_of_le h
theorem sub_one_nonneg_of_lt {a b : Int} (h : a < b) : 0 ≤ b - a - 1 := by omega
theorem mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb

end NL

/-- Is `e` a numeral (possibly negated)? -/
private def isNumeral (e : Expr) : Bool :=
  e.nat?.isSome || e.int?.isSome || e.rawNatLit?.isSome

/-- Is `e` the literal `true` or `false`? -/
private def isBoolLit (e : Expr) : Bool :=
  e.isConstOf ``Bool.true || e.isConstOf ``Bool.false

/--
`Bool.eq_false_or_eq_true t` for the closed `Bool` terms `t` of an equation or disequation between
two `Bool` terms of `es` neither of which is a literal (`p = q`, `p ≠ q`, `(b = true) = (x ≠ c)`),
at most `max` of them. The solver decides such equations with `Bool`'s two values (from `p ≠ x`
and `x ≠ c` follows `p = c`); `grind` does not split on a `Bool` term by itself and needs these
case splits (`Tests/Reconstruct.lean`, Veil's `c_receive_inv_1`).
-/
def boolCaseHelpers (es : Array Expr) (max : Nat := 32) : MetaM (Array (Expr × Expr)) := do
  let mut terms : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  for e in es do
    let e ← instantiateMVars e
    let mut stack := #[e]
    let mut visited : Std.HashSet Expr := {}
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if visited.contains x then continue
      visited := visited.insert x
      match x.getAppFnArgs with
      | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b]) =>
        if ty.isConstOf ``Bool && !isBoolLit a && !isBoolLit b then
          for t in [a, b] do
            if t.hasLooseBVars || t.hasMVar || seen.contains t || terms.size ≥ max then continue
            -- (an `if` is split by `grind` itself)
            if t.isAppOf ``ite || t.isAppOf ``dite || t.isAppOf ``cond then continue
            seen := seen.insert t
            terms := terms.push t
      | _ => pure ()
      match x with
      | .app f a => stack := stack.push f |>.push a
      | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | .mdata _ b | .proj _ _ b => stack := stack.push b
      | _ => pure ()
  terms.mapM fun t => do
    let prf := mkApp (mkConst ``Bool.eq_false_or_eq_true) t
    return (prf, ← inferType prf)

/--
Instances of the `NL` facts at the non-linear subterms of `es` (products of two non-numerals,
`%`/`/` by a non-numeral, over `Int` and `Nat`), at most `max` of them.
-/
def nonlinearHelpers (es : Array Expr) (max : Nat := 200) : MetaM (Array (Expr × Expr)) := do
  let mut seen : Std.HashSet Expr := {}
  let mut out : Array (Expr × Expr) := #[]
  let mut todo : Array (Name × Array Expr) := #[]
  for e in es do
    let e ← instantiateMVars e
    -- collect candidate subterms
    let cands := Id.run do
      let mut acc : Array Expr := #[]
      let mut stack := #[e]
      let mut visited : Std.HashSet Expr := {}
      while !stack.isEmpty do
        let x := stack.back!
        stack := stack.pop
        if visited.contains x then continue
        visited := visited.insert x
        match x.getAppFnArgs with
        | (``HMul.hMul, #[_, _, _, _, _, _]) | (``HMod.hMod, #[_, _, _, _, _, _])
        | (``HDiv.hDiv, #[_, _, _, _, _, _]) => acc := acc.push x
        | _ => pure ()
        match x with
        | .app f a => stack := stack.push f |>.push a
        | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
        | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
        | .mdata _ b | .proj _ _ b => stack := stack.push b
        | _ => pure ()
      return acc
    for x in cands do
      if x.hasLooseBVars || seen.contains x then continue
      seen := seen.insert x
      let (fn, args) := x.getAppFnArgs
      let ty := args[0]!
      let a := args[4]!
      let b := args[5]!
      let isInt ← isIntType ty
      let isNat ← isNatType ty
      unless isInt || isNat do continue
      if fn == ``HMul.hMul then
        if isNumeral a || isNumeral b then continue
        if a == b && isInt then todo := todo.push (``NL.int_mul_self, #[a])
        todo := todo.push (if isInt then ``NL.int_mul else ``NL.nat_mul, #[a, b])
      else
        if isNumeral b then continue
        todo := todo.push (if isInt then ``NL.int_emod else ``NL.nat_mod, #[a, b])
  let mut done : Std.HashSet Expr := {}
  for (c, args) in todo do
    if out.size ≥ max then break
    try
      let prf ← mkAppM c args
      let ty ← inferType prf
      if done.contains ty then continue
      done := done.insert ty
      out := out.push (prf, ty)
    catch _ => continue
  -- Products of pairs of linear bounds (degree-2 Positivstellensatz certificates): from the
  -- hypotheses `a ≤ b` / `a < b` over `Int` mentioning a variable of a non-linear product,
  -- `0 ≤ (b - a) * (d - c)` (`grind` normalises the products into monomials). E.g. `x * y ≤ 100`
  -- from `x ≤ 10` and `0 ≤ y`: `0 ≤ (10 - x) * y`.
  let nlVars : Std.HashSet FVarId := todo.foldl (init := {}) fun acc (c, args) =>
    if c == ``NL.int_mul || c == ``NL.int_mul_self then
      args.foldl (fun acc a => (collectFVars {} a).fvarIds.foldl (·.insert ·) acc) acc
    else acc
  if nlVars.isEmpty then return out
  let mut bounds : Array (Expr × Expr) := #[]   -- (proof of `0 ≤ t`, t)
  for d in ← getLCtx do
    if d.isImplementationDetail || bounds.size ≥ 8 then continue
    let ty ← instantiateMVars d.type
    let (rel, a, b) ← match ty.getAppFnArgs with
      | (``LE.le, #[α, _, a, b]) => pure (if ← isIntType α then some false else none, a, b)
      | (``LT.lt, #[α, _, a, b]) => pure (if ← isIntType α then some true else none, a, b)
      | (``GE.ge, #[α, _, b, a]) => pure (if ← isIntType α then some false else none, a, b)
      | (``GT.gt, #[α, _, b, a]) => pure (if ← isIntType α then some true else none, a, b)
      | _ => pure (none, ty, ty)
    let some strict := rel | continue
    unless (collectFVars {} ty).fvarIds.any nlVars.contains do continue
    try
      let h ← if ← isDefEq (← inferType d.toExpr) (← if strict then mkAppM ``LT.lt #[a, b] else mkAppM ``LE.le #[a, b]) then
          pure d.toExpr else continue
      let prf ← mkAppM (if strict then ``NL.sub_one_nonneg_of_lt else ``NL.sub_nonneg_of_le) #[h]
      let .app _ t := (← inferType prf) | continue
      bounds := bounds.push (prf, t)
    catch _ => continue
  for h : i in [0:bounds.size] do
    for h' : j in [i:bounds.size] do
      if out.size ≥ max then return out
      try
        let prf ← mkAppM ``NL.mul_nonneg #[bounds[i].1, bounds[j].1]
        out := out.push (prf, ← inferType prf)
      catch _ => continue
  return out

end Smgmt
