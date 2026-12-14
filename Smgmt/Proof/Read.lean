module
public meta import Lean
public meta import Smgmt.Translate
public meta import Smgmt.Reconstruct
public meta import Smgmt.Proof.Cpc

public meta section
/-!
# Reading proof terms back into Lean

Every node of a proof's term DAG gets one Lean term, its *reading* `R(t)`, at a *canonical* type
determined by the node's SMT sort: `Bool` ↦ `Prop`, `Int` ↦ `Int`, `Real` ↦ `Rat`, an
uninterpreted sort ↦ the Lean type it was translated from. So a `Nat`-valued symbol `n` reads
as `(↑n : Int)`, a `Bool`-valued `p x` as the proposition `p x = true`, an argument of type
`Bool` as `decide φ`.

The reading is **compositional**: the reading of an application `(op a₁ … aₙ)` is `Φ R(a₁) …
R(aₙ)` (β-reduced) for a lambda `Φ` that depends only on `op` and the *types* of the arguments
(`phiFor`), never on their shape. Hence reading commutes with substitution (`instantiate`:
`R(F[t/x]) = R(F)[R(t)/x]`) and `Φ` is the motive of congruence steps (`cong`).

Bound variables (`@var`) are local variables of the reconstruction's context; quantifiers
abstract them. Skolems (`@quantifiers_skolemize F i`) are local variables introduced by the
reconstruction of the `skolemize` step (an `Exists.elim`), registered in `ReadState.skolems`.
`@purify t` reads as `R(t)`.
-/
namespace Smgmt.Proof
open Lean Meta

/-- Fixed context of the reading. -/
structure ReadCtx where
  st : TransState
  /-- SMT sort (printed) ↦ Lean type -/
  sortTypes : Std.HashMap String Expr
  localInsts : LocalInstances
  /-- the goal's local context (without the reconstruction's locals) -/
  lctx0 : LocalContext := {}
  /-- the goal's target (its closed subterms are elements of their types, `elementOf`) -/
  target : Expr := mkConst ``True

structure ReadState where
  dag : Dag
  /-- node ↦ (reading, its type) -/
  memo : Std.HashMap Nat (Expr × Expr) := {}
  /-- variable node ↦ local variable -/
  vars : Std.HashMap Nat Expr := {}
  /-- skolem node ↦ its Lean term (a local variable of the reconstruction) -/
  skolems : Std.HashMap Nat Expr := {}
  /-- the local context of the reconstruction (bound variables, skolems, steps) -/
  lctx : LocalContext
  /-- `Φ` by operator and argument types: `(Φ, result type)` -/
  phis : Std.HashMap (String × List Expr) (Expr × Expr) := {}
  /-- counter for fresh names -/
  fresh : Nat := 0
  /-- addresses of the readings (`memo`): they mention no step of the replay, so traversals
  looking for steps' locals skip them (`Replay.abstractLets`) -/
  readPtrs : Std.HashSet USize := {}
  /-- the reconstruction's proofs (steps, assumptions of scopes, skolem facts) -/
  hyps : FVarIdSet := {}
  /-- every local made, by name (for error messages) -/
  names : Std.HashMap FVarId Name := {}
  /-- the locals of the bound variables (`vars`) -/
  varIds : FVarIdSet := {}
  /-- address ↦ the bound variables' locals in the term (`Replay.recordStep`: shared by all
  steps, the readings are large) -/
  varMemo : Std.HashMap USize (Array FVarId) := {}

abbrev RM := ReaderT ReadCtx (StateRefT ReadState MetaM)

/-- Run a `MetaM` computation in the reconstruction's local context. -/
def inCtx {α : Type} (x : MetaM α) : RM α := do
  withLCtx (← get).lctx (← read).localInsts x

/-- Add a local hypothesis/variable `n : ty` to the reconstruction's context. -/
def addLocal (n : Name) (ty : Expr) : RM Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLocalDecl id n ty, names := s.names.insert id n }
  -- (proofs: hidden from the fallback tactics, `Replay.tacProof`)
  if ← inCtx (isProp ty) then modify fun s => { s with hyps := s.hyps.insert id }
  return .fvar id

/-- Add a local definition `n : ty := v` to the reconstruction's context. -/
def addLet (n : Name) (ty v : Expr) : RM Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLetDecl id n ty v (nondep := true), names := s.names.insert id n,
                           hyps := s.hyps.insert id }
  return .fvar id

def freshName (pfx : String) : RM Name := do
  let k ← modifyGet fun s => (s.fresh, { s with fresh := s.fresh + 1 })
  return Name.mkSimple s!"{pfx}{k}"

/-! ## Lean constants of the canonical readings -/

def propE : Expr := mkSort 0
def intE : Expr := mkConst ``Int
def ratE : Expr := mkConst ``Rat
def natE : Expr := mkConst ``Nat
def boolE : Expr := mkConst ``Bool

def intLit (i : Int) : Expr :=
  let n := mkApp3 (mkConst ``OfNat.ofNat [0]) intE (mkRawNatLit i.natAbs)
    (mkApp (mkConst ``instOfNat) (mkRawNatLit i.natAbs))
  if i < 0 then mkApp3 (mkConst ``Neg.neg [0]) intE (mkConst ``Int.instNegInt) n else n

/-- `Classical.propDecidable p` -/
def clsDec (p : Expr) : Expr := mkApp (mkConst ``Classical.propDecidable) p

/-- `@decide p (Classical.propDecidable p)` -/
def mkDecideCls (p : Expr) : Expr := mkApp2 (mkConst ``Decidable.decide) p (clsDec p)

/-- The canonical type of a Lean type (`Nat` ↦ `Int`, `Bool` ↦ `Prop`). -/
def canonType (ty : Expr) : MetaM Expr := do
  let t ← whnfR ty
  if t.isConstOf ``Nat then return intE
  if t.isConstOf ``Bool then return propE
  return ty

/-- `x : from` as a term of the Lean type `to` (an argument of an uninterpreted symbol): `decide`
for `Prop → Bool`, `Int.toNat` for `Int → Nat`. -/
def coerceIn (x fromTy toTy : Expr) : MetaM Expr := do
  if fromTy == toTy then return x
  let t ← whnfR toTy
  if fromTy.isProp && t.isConstOf ``Bool then return mkDecideCls x
  if fromTy == intE && t.isConstOf ``Nat then return mkApp (mkConst ``Int.toNat) x
  if ← isDefEq fromTy toTy then return x
  throwError "smt proof: cannot pass a term of type {fromTy} as {toTy}"

/-- `e : ty` at its canonical type (`ty` a Lean type): `e = true` for `Bool`, `↑e` for `Nat`. -/
def coerceOut (e ty : Expr) : MetaM (Expr × Expr) := do
  let t ← whnfR ty
  if t.isConstOf ``Bool then return (← mkEq e (mkConst ``Bool.true), propE)
  if t.isConstOf ``Nat then
    return (mkApp3 (mkConst ``Nat.cast [0]) intE (mkConst ``instNatCastInt) e, intE)
  -- (the canonical type of the sort: a type that unfolds to `Int` by reducible unfolding, as the
  -- translation's `transSort` sees it, e.g. Veil's `IteratedArrow ℤ []`, `Tests/ProofReconTypes.lean`)
  if t.isConstOf ``Int || t.isConstOf ``Rat then return (e, t)
  return (e, ty)

/-! ## Sorts -/

/-- The canonical Lean type of an SMT sort. -/
partial def sortType (s : SExpr) : RM Expr := do
  match s with
  | .atom "Bool" => return propE
  | .atom "Int" => return intE
  | .atom "Real" => return ratE
  | .list [.atom "_", .atom "BitVec", .atom w] | .list [.atom "BitVec", .atom w] =>
    let some w := w.toNat? | throwError "smt proof: bad bitvector sort {s}"
    return mkApp (mkConst ``BitVec) (mkNatLit w)
  | .list (.atom "->" :: tys@(_ :: _)) =>
    let ts ← tys.toArray.mapM sortType
    return ts.pop.foldr (fun d c => mkForall `x .default d c) ts.back!
  | _ =>
    let key := match s with | .atom a => Dag.unquote a | s => s.toString
    if let some t := (← read).sortTypes[key]? then return t
    throwError "smt proof: unknown sort {s}"

/-! ## `Φ` of an operator -/

/-- Right-nested `∧`/`∨` of `xs` (`unit` for none). -/
def foldRight (f : Expr → Expr → Expr) (unit : Expr) (xs : Array Expr) : Expr :=
  if xs.isEmpty then unit else xs.pop.foldr f xs.back!

/-- The common arithmetic type of argument types (`Rat` if one is `Rat`), if all are `Int`/`Rat`. -/
def arithType? (tys : Array Expr) : Option Expr :=
  if tys.isEmpty then none
  else if tys.all (fun t => t == intE || t == ratE) then
    some (if tys.any (· == ratE) then ratE else intE)
  else if tys.all (fun t => t == tys[0]!) && tys[0]!.isAppOf ``BitVec then some tys[0]!
  else none

/-- `x : Int` cast to `Rat`, if `ty` is `Rat`. -/
def castTo (ty x xTy : Expr) : MetaM Expr := do
  if xTy == ty then return x
  if xTy == intE && ty == ratE then return ← mkAppOptM ``Int.cast #[ratE, none, x]
  throwError "smt proof: cannot cast {xTy} to {ty}"

/-- The body of `Φ` for a built-in operator, over the local variables `xs` (of types `tys`). -/
def builtinBody (op : String) (xs tys : Array Expr) : MetaM (Option Expr) := do
  let n := xs.size
  let bin (f : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
    if n != 2 then return none
    return some (← f xs[0]! xs[1]!)
  -- n-ary chains `(op a b c)` = `op a b ∧ op b c`
  let chain (f : Expr → Expr → MetaM Expr) : MetaM (Option Expr) := do
    if n < 2 then return none
    let mut cs := #[]
    for i in [0:n-1] do cs := cs.push (← f xs[i]! xs[i+1]!)
    return some (foldRight Lean.mkAnd (mkConst ``True) cs)
  let arith (k : Expr → Array Expr → MetaM Expr) : MetaM (Option Expr) := do
    let some ty := arithType? tys | return none
    let as ← (xs.zip tys).mapM fun (x, t) => castTo ty x t
    return some (← k ty as)
  let leftFold (fn : Name) (as : Array Expr) : MetaM Expr := do
    as[1:].foldlM (fun acc x => mkAppM fn #[acc, x]) as[0]!
  match op with
  | "not" => if n == 1 then return some (mkNot xs[0]!) else return none
  | "and" => return some (foldRight Lean.mkAnd (mkConst ``True) xs)
  | "or" => return some (foldRight Lean.mkOr (mkConst ``False) xs)
  | "=>" => if n < 2 then return none else return some (xs.pop.foldr (fun a b => mkForall `h .default a b) xs.back!)
  | "xor" => bin fun a b => return mkNot (← mkEq a b)
  | "=" => chain mkEq
  | "=true" => return some xs[0]!
  | "true=" => return some xs[1]!
  | "=false" => return some (mkNot xs[0]!)
  | "false=" => return some (mkNot xs[1]!)
  | "distinct" =>
    let mut cs := #[]
    for i in [0:n] do
      for j in [i+1:n] do cs := cs.push (mkNot (← mkEq xs[i]! xs[j]!))
    return some (foldRight Lean.mkAnd (mkConst ``True) cs)
  | "ite" =>
    if n != 3 || !tys[0]!.isProp then return none
    let u ← getLevel tys[1]!
    return some (mkApp5 (mkConst ``ite [u]) tys[1]! xs[0]! (clsDec xs[0]!) xs[1]! xs[2]!)
  | "+" => if n < 2 then return none else arith fun _ as => leftFold ``HAdd.hAdd as
  | "*" => if n < 2 then return none else arith fun _ as => leftFold ``HMul.hMul as
  | "-" =>
    if n == 1 then arith fun _ as => mkAppM ``Neg.neg #[as[0]!]
    else arith fun _ as => leftFold ``HSub.hSub as
  | "/" => if n < 2 then return none else arith fun ty as => do
      if ty != ratE then throwError "smt proof: `/` on {ty}"
      leftFold ``HDiv.hDiv as
  -- (SMT's `div`/`mod` are Euclidean like Lean's `/`/`%` on `Int`; by zero they are
  -- uninterpreted, and Lean's `x / 0 = 0`, `x % 0 = x` is one interpretation: cvc5's proof holds
  -- in all of them; `div_total`/`mod_total` are cvc5's total versions, which are Lean's)
  | "div" | "div_total" => if n != 2 then return none else arith fun _ as => mkAppM ``HDiv.hDiv #[as[0]!, as[1]!]
  | "mod" | "mod_total" => if n != 2 then return none else arith fun _ as => mkAppM ``HMod.hMod #[as[0]!, as[1]!]
  | "/_total" => if n != 2 then return none else arith fun _ as => mkAppM ``HDiv.hDiv #[as[0]!, as[1]!]
  | "@int_div_by_zero" | "@div_by_zero" =>
    if n != 1 then return none else arith fun ty as => do mkAppM ``HDiv.hDiv #[as[0]!, ← mkNumeral ty 0]
  | "@mod_by_zero" =>
    if n != 1 then return none else arith fun ty as => do mkAppM ``HMod.hMod #[as[0]!, ← mkNumeral ty 0]
  | "abs" =>
    if n != 1 then return none
    arith fun ty as => do
      let x := as[0]!
      let zero ← mkNumeral ty 0
      let c ← mkAppM ``LT.lt #[x, zero]
      let u ← getLevel ty
      return mkApp5 (mkConst ``ite [u]) ty c (clsDec c) (← mkAppM ``Neg.neg #[x]) x
  | "<" => chain fun a b => do
      let some ty := arithType? tys | throwError "smt proof: `<` on {tys}"
      mkAppM ``LT.lt #[← castTo ty a (← inferType a), ← castTo ty b (← inferType b)]
  | "<=" => chain fun a b => do
      let some ty := arithType? tys | throwError "smt proof: `<=` on {tys}"
      mkAppM ``LE.le #[← castTo ty a (← inferType a), ← castTo ty b (← inferType b)]
  | ">" => chain fun a b => do
      let some ty := arithType? tys | throwError "smt proof: `>` on {tys}"
      mkAppM ``GT.gt #[← castTo ty a (← inferType a), ← castTo ty b (← inferType b)]
  | ">=" => chain fun a b => do
      let some ty := arithType? tys | throwError "smt proof: `>=` on {tys}"
      mkAppM ``GE.ge #[← castTo ty a (← inferType a), ← castTo ty b (← inferType b)]
  | "to_real" =>
    if n != 1 || tys[0]! != intE then return none
    return some (← mkAppOptM ``Int.cast #[ratE, none, xs[0]!])
  | "to_int" =>
    if n != 1 || tys[0]! != ratE then return none
    return some (← mkAppM ``Rat.floor #[xs[0]!])
  | "is_int" =>
    if n != 1 || tys[0]! != ratE then return none
    return some (← mkEq (← mkAppOptM ``Int.cast #[ratE, none, ← mkAppM ``Rat.floor #[xs[0]!]]) xs[0]!)
  | _ => return none

/-- `Φ` of the uninterpreted symbol `f` at argument types `tys`: the key lambda with the
arguments coerced to its binder types and the result to its canonical type. -/
partial def symPhiBody (f : FunSym) (xs tys : Array Expr) (target : Expr := mkConst ``True) :
    MetaM Expr := do
  if f.arity != xs.size then throwError "smt proof: {f.name} applied to {xs.size} arguments"
  let n := if f.proofMask.isEmpty then xs.size else f.proofMask.size
  -- `go i j vals`: the binders from `i` on (`j` value arguments used), the applied key
  let rec go (i j : Nat) (key : Expr) (vals : Array Expr) : MetaM Expr := do
    if i == n then return (mkAppN f.key vals).headBeta
    let .lam _ bty body _ := key | throwError "smt proof: key of {f.name}"
    let bty := bty.instantiateRev vals
    if f.proofMask.getD i false then
      -- an erased proof argument: a hypothesis, an instance, `decide`; otherwise the application
      -- under `if h : bty` (the reading of `a[i]'h` is `if h : i < a.size then a[i]'h else d`,
      -- `d` an element of the type)
      if let some pf ← findProof bty then return ← go (i + 1) j body (vals.push pf)
      -- (`Nonempty α` from an element: a local of the goal's context)
      if bty.isAppOfArity ``Nonempty 1 then
        if let some el ← elementOf target (bty.getArg! 0) then
          let u ← getLevel (bty.getArg! 0)
          return ← go (i + 1) j body (vals.push (mkApp2 (mkConst ``Nonempty.intro [u]) (bty.getArg! 0) el))
      withLocalDeclD `h bty fun h => do
        let t ← go (i + 1) j body (vals.push h)
        let ty ← inferType t
        if ty.hasFVar && (ty.containsFVar h.fvarId!) then throwError "smt proof: dependent result of {f.name}"
        let u ← getLevel ty
        -- (the default: an element of the type in the goal's context, `elementOf`: a local, an
        -- instance, or a closed term of the goal of that type, e.g. the goal's own `l.getLast h`)
        let some d ← elementOf target ty |
          throwError "smt proof: no proof of {bty} for {f.name}, and no element of {ty}"
        let tl ← mkLambdaFVars #[h] t
        let el := Expr.lam `h (mkNot bty) d .default
        return mkApp5 (mkConst ``dite [u]) ty bty (mkApp (mkConst ``Classical.propDecidable) bty) tl el
    else
      go (i + 1) (j + 1) body (vals.push (← coerceIn xs[j]! tys[j]! bty))
  let e ← go 0 0 f.key #[]
  return (← coerceOut e (← inferType e)).1

/-! ## Theory operators (sets, arrays)

An SMT operator of a theory (`select`, `set.member`, …) produced by an `op` template or a
programmatic handler reads as the Lean constant it stands for (`OpReading`: the `op` templates,
`@[smt_reading]`), applied to the readings of its arguments as its value parameters, the others
(types, instances) by unification with the arguments' types: so `Φ` depends only on the operator
and the argument types, as for every other operator. Set operators that cvc5 introduces itself
are derived from the user's: `set.singleton x` is `set.insert x ∅`, an n-ary `set.insert` nested
binary ones (or unions with singletons). The skolems of extensionality, `@sets_deq_diff A B` /
`@array_deq_diff A B`, are `ε x, ¬ mem x A = mem x B` (`Classical.epsilon`). -/

/-- The reading `r` applied to `xs` (of canonical types), `resTy?` the expected type (for a
constant); `none` if its parameters do not fit. -/
def instReading (r : OpReading) (xs : Array Expr) (resTy? : Option Expr := none) :
    MetaM (Option Expr) := do
  let s ← saveState
  let fail : MetaM (Option Expr) := do s.restore; return none
  try
    let c ← mkConstWithFreshMVarLevels r.const
    -- (not reducing: a result type `Mem := Int → Int` is not more parameters)
    let (ms, bis, resT) ← forallMetaTelescope (← inferType c)
    -- the value parameters (explicit, not types or proofs)
    let mut vals := #[]
    for h : i in [0:ms.size] do
      unless bis[i]!.isExplicit do continue
      let t ← whnfR (← instantiateMVars (← inferType ms[i]))
      if t.isSort then continue
      if ← isProp t then continue
      vals := vals.push i
    if vals.size != xs.size then return ← fail
    let perm := if r.perm.isEmpty then (List.range xs.size).toArray else r.perm
    if perm.size != xs.size then return ← fail
    for h : k in [0:xs.size] do
      let m := ms[vals[perm[k]!]!]!
      let x := xs[k]
      let xTy ← inferType x
      let pTy ← instantiateMVars (← inferType m)
      let x' ← if ← isDefEq pTy xTy then pure x else
        try coerceIn x xTy (← instantiateMVars pTy) catch _ => return ← fail
      unless ← isDefEq m x' do return ← fail
    if let some rt := resTy? then
      unless ← isDefEq resT rt do return ← fail
    for h : i in [0:ms.size] do
      let m := ms[i]
      if bis[i]!.isInstImplicit && !(← m.mvarId!.isAssigned) then
        let some inst ← synthInstance? (← instantiateMVars (← inferType m)) | return ← fail
        unless ← isDefEq m inst do return ← fail
    let e ← instantiateMVars (mkAppN c ms)
    if e.hasMVar then return ← fail
    return some (← coerceOut e (← inferType e)).1
  catch _ => fail

/-- The types of the arguments of the reading `r` when the arguments of known types `tys` are
given (`none`: unknown), if they are determined. -/
def readingArgTypes (r : OpReading) (tys : Array (Option Expr)) : MetaM (Option (Array Expr)) := do
  let s ← saveState
  try
    let c ← mkConstWithFreshMVarLevels r.const
    let (ms, bis, _) ← forallMetaTelescope (← inferType c)
    let mut vals := #[]
    for h : i in [0:ms.size] do
      unless bis[i]!.isExplicit do continue
      let t ← whnfR (← instantiateMVars (← inferType ms[i]))
      if t.isSort then continue
      if ← isProp t then continue
      vals := vals.push i
    let perm := if r.perm.isEmpty then (List.range tys.size).toArray else r.perm
    if vals.size != tys.size || perm.size != tys.size then s.restore; return none
    for h : k in [0:tys.size] do
      if let some t := tys[k] then
        unless ← isDefEq (← inferType ms[vals[perm[k]!]!]!) t do s.restore; return none
    let mut out := #[]
    for k in [0:tys.size] do
      let t ← instantiateMVars (← inferType ms[vals[perm[k]!]!]!)
      if t.hasMVar then s.restore; return none
      out := out.push t
    s.restore
    return some out
  catch _ => s.restore; return none

/-- The readings of the theory operator `op` (none applies: `none`). -/
def directReading (op : String) (xs : Array Expr) (resTy? : Option Expr := none) :
    MetaM (Option Expr) := do
  for r in (← getTheoryState).readings.getD op #[] do
    if let some e ← instReading r xs resTy? then return some e
  return none

/-- `Φ`'s body for a theory operator (`OpReading`s, derived set operators, extensionality
skolems), over the locals `xs`. -/
partial def theoryBody (op : String) (xs : Array Expr) (resTy? : Option Expr := none) :
    MetaM (Option Expr) := do
  if let some e ← directReading op xs resTy? then return some e
  let readings := (← getTheoryState).readings
  match op, xs.size with
  | "set.singleton", 1 =>
    -- `set.insert x ∅`
    for r in readings.getD "set.insert" #[] do
      let some #[_, T] ← readingArgTypes r #[some (← inferType xs[0]!), none] | continue
      let some em ← directReading "as set.empty" #[] T | continue
      if let some e ← instReading r #[xs[0]!, em] then return some e
    return none
  | "set.insert", n =>
    if n < 2 then return none
    -- nested binary insertions, or unions with singletons
    let mut acc := xs.back!
    for x in xs.pop.reverse do
      let some e ← (do
          if let some e ← directReading "set.insert" #[x, acc] then return some e
          let some sg ← theoryBody "set.singleton" #[x] | return none
          directReading "set.union" #[sg, acc]) | return none
      acc := e
    return some acc
  | "@sets_deq_diff", 2 | "@array_deq_diff", 2 =>
    let sets := op == "@sets_deq_diff"
    let tA ← inferType xs[0]!
    let (sel, tys) := if sets then ("set.member", #[none, some tA]) else ("select", #[some tA, none])
    let elTy? ← (do
      for r in readings.getD sel #[] do
        if let some ts ← readingArgTypes r tys then return some ts[if sets then 0 else 1]!
      return none)
    let some elTy := elTy? | return none
    let some el ← arbitraryTerm elTy | return none
    withLocalDeclD `x elTy fun x => do
      let app (a : Expr) := directReading sel (if sets then #[x, a] else #[a, x])
      let some fa ← app xs[0]! | return none
      let some fb ← app xs[1]! | return none
      let p ← mkLambdaFVars #[x] (mkNot (← mkEq fa fb))
      let u ← getLevel elTy
      return some (mkApp3 (mkConst ``Classical.epsilon [u]) elTy
        (mkApp2 (mkConst ``Nonempty.intro [u]) elTy el) p)
  | _, _ => return none

/-! ## Reading -/

def isNumeral (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- A rational literal: `3/2`, `1.5`, `2.0`. -/
def ratLit? (s : String) : Option (Nat × Nat) :=
  match s.splitOn "/" with
  | [a, b] => do let n ← a.toNat?; let d ← b.toNat?; if d == 0 then none else some (n, d)
  | _ =>
    match s.splitOn "." with
    | [a, b] => do
      let n ← a.toNat?
      let f ← if b.isEmpty then some 0 else b.toNat?
      let d := 10 ^ b.length
      some (n * d + f, d)
    | _ => none

def ratLitE (n d : Nat) : MetaM Expr := do
  let g := Nat.gcd n d
  let (n, d) := if g > 1 then (n / g, d / g) else (n, d)
  let num ← mkNumeral ratE n
  if d == 1 then return num
  mkAppM ``HDiv.hDiv #[num, ← mkNumeral ratE d]

/-- A bitvector literal `#b…`, `#x…`, `(_ bvN w)`: (value, width). -/
def bvLit? (s : String) : Option (Nat × Nat) :=
  let digits (base : Nat) (ds : List Char) : Option Nat :=
    if ds.isEmpty then none else ds.foldl (init := some 0) fun acc c => acc.bind fun n =>
      let d := if c.isDigit then some (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
        else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none
      d.bind fun d => if d < base then some (base * n + d) else none
  match s.toList with
  | '#' :: 'b' :: ds => (digits 2 ds).map (·, ds.length)
  | '#' :: 'x' :: ds => (digits 16 ds).map (·, 4 * ds.length)
  | _ =>
    match s.splitOn " " with
    | ["(_", v, w] =>
      if v.startsWith "bv" then do
        let n ← (v.drop 2).toString.toNat?
        let w ← (w.toList.dropLast |> String.ofList).toNat?
        some (n, w)
      else none
    | _ => none

/-- `Φ` (and its result type) of operator `op` at argument types `tys`. -/
def phiFor (op : String) (tys : Array Expr) : RM (Expr × Expr) := do
  let key := (op, tys.toList)
  if let some r := (← get).phis[key]? then return r
  let st := (← read).st
  let ctx ← read
  -- (in the goal's context: `Φ` is closed, and the proofs of an erased argument come from the
  -- goal's hypotheses, never from the reconstruction's locals)
  let r ← withLCtx ctx.lctx0 ctx.localInsts do
    let decls := tys.mapIdx fun i t => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure t)
    withLocalDeclsD decls fun xs => do
      let ctorIdx? : Option Expr := (st.ctorIdxSyms.toList.find? (·.2 == op)).bind fun (srt, _) => ctx.sortTypes[srt]?
      let body ← if let some f := st.symFuns[op]? then symPhiBody f xs tys ctx.target
        else if let some ty := ctorIdx? then do
          let .const I _ := ty.getAppFn | throwError "smt proof: ctorIdx of {ty}"
          let e ← mkAppM (I ++ `ctorIdx) #[xs[0]!]
          pure (← coerceOut e (← inferType e)).1
        else match ← builtinBody op xs tys with
          | some b => pure b
          | none => match ← theoryBody op xs with
            | some b => pure b
            | none => throwError "smt proof: unsupported operator `{op}` at {tys}"
      let bty ← inferType body
      let bw ← whnfR bty
      return (← mkLambdaFVars xs body, if bw.isConstOf ``Int || bw.isConstOf ``Rat then bw else bty)
  modify fun s => { s with phis := s.phis.insert key r }
  return r

unsafe def exprAddrImpl (e : Expr) : USize := ptrAddrUnsafe e
@[implemented_by exprAddrImpl] opaque exprAddr (e : Expr) : USize

/-- A node (a sort) as an s-expression. -/
partial def nodeSExpr (i : Nat) : RM SExpr := do
  match (← get).dag.get i with
  | .atom a => return .atom a
  | .app op args => return .list (.atom op :: (← args.toList.mapM nodeSExpr))
  | _ => throwError "smt proof: node {i} is not a sort"

/-- The arguments of an application: CPC's n-ary `(set.insert (@list x₁ … xₙ) S)` as
`x₁ … xₙ S`. -/
def flatArgs (op : String) (args : Array Nat) : RM (Array Nat) := do
  if op == "set.insert" && args.size == 2 then
    if let .app "@list" xs := (← get).dag.get args[0]! then return xs.push args[1]!
  return args

/-- The (canonical) reading of node `i` and its type. -/
partial def readNode (i : Nat) : RM (Expr × Expr) := do
  if let some r := (← get).memo[i]? then return r
  let r ← readCore i
  modify fun s => { s with memo := s.memo.insert i r, readPtrs := s.readPtrs.insert (exprAddr r.1) }
  return r
where
  readCore (i : Nat) : RM (Expr × Expr) := do
    let st := (← read).st
    match (← get).dag.get i with
    | .atom a =>
      if a == "true" then return (mkConst ``True, propE)
      if a == "false" then return (mkConst ``False, propE)
      if isNumeral a then return (intLit a.toNat!, intE)
      if a.startsWith "-" && isNumeral (a.drop 1).toString then
        return (intLit (-((a.drop 1).toString.toNat! : Int)), intE)
      if let some (n, d) := ratLit? a then return (← ratLitE n d, ratE)
      if a.startsWith "-" then
        if let some (n, d) := ratLit? (a.drop 1).toString then
          return (← inCtx (mkAppM ``Neg.neg #[← ratLitE n d]), ratE)
      if let some (v, w) := bvLit? a then
        let ty := mkApp (mkConst ``BitVec) (mkNatLit w)
        return (← mkNumeral ty (v % 2 ^ w), ty)
      if let some e := st.symConsts[a]? then
        return ← inCtx (coerceOut e (← inferType e))
      if let some f := st.symFuns[a]? then
        if f.arity == 0 then return ← inCtx (coerceOut f.key (← inferType f.key))
      throwError "smt proof: unknown symbol `{a}`"
    | .var n srt =>
      if let some x := (← get).vars[i]? then return (x, ← sortType srt)
      let ty ← sortType srt
      let x ← addLocal (Name.mkSimple (sanitizeSymbol n)) ty
      modify fun s => { s with vars := s.vars.insert i x, varIds := s.varIds.insert x.fvarId! }
      return (x, ty)
    | .bind q vs b =>
      let xs ← vs.mapM fun v => do return (← readNode v).1
      let (body, bty) ← readNode b
      inCtx do
        match q with
        | "forall" => return (← mkForallFVars xs body, propE)
        | "exists" =>
          let mut e := body
          for x in xs.reverse do
            let ty ← inferType x
            let u ← getLevel ty
            e := mkApp2 (mkConst ``Exists [u]) ty (← mkLambdaFVars #[x] e)
          return (e, propE)
        | "lambda" =>
          let lam ← mkLambdaFVars xs body
          return (lam, ← mkForallFVars xs bty)
        | _ => throwError "smt proof: unknown binder {q}"
    | .app op args =>
      if op == "@quantifiers_skolemize" then
        if let some k := (← get).skolems[i]? then return (k, ← inCtx (inferType k))
        -- a closed definition by `Classical.epsilon` (then it needs no `skolemize` step before it)
        if args.size == 2 then
          if let some j := (match (← get).dag.get args[1]! with | .atom a => a.toNat? | _ => none) then
            if let some ks ← epsSkolems args[0]! then
              if let some k := ks[j]? then return (k, ← inCtx (inferType k))
        throwError "smt proof: skolem without a skolemize step: {i}"
      if op == "@purify" && args.size == 1 then return ← readNode args[0]!
      -- an arbitrary element of a sort (`(@const k S)`, `(@ground_term S)`): a local of its
      -- type, or `Classical.ofNonempty` (cvc5 assumes nonempty sorts; a Lean type may be empty)
      if (op == "@const" || op == "@ground_term") && args.size ≥ 1 then
        let .atom srt := (← get).dag.get args.back! | throwError "smt proof: {op} without a sort"
        let ty ← sortType (.atom srt)
        let some e ← withLCtx (← read).lctx0 (← read).localInsts (elementOf (← read).target ty) |
          throwError "smt proof: no element of {ty} for {op} (the type may be empty)"
        return (e, ty)
      -- a theory constant `(as op S)` (`(as set.empty (Set Int))`)
      if op == "as" && args.size == 2 then
        if let .atom c := (← get).dag.get args[0]! then
          let srt ← nodeSExpr args[1]!
          let ty ← sortType srt
          let ctx ← read
          let some e ← withLCtx ctx.lctx0 ctx.localInsts (theoryBody ("as " ++ c) #[] ty) |
            throwError "smt proof: unsupported constant `(as {c} {srt})`"
          return (e, ty)
      let as ← (← flatArgs op args).mapM readNode
      let (phi, ty) ← phiFor op (as.map (·.2))
      return (phi.beta (as.map (·.1)), ty)
  /-- The skolems of `¬∀ x₀ … xₙ₋₁, B` (node `q`) as closed terms: `kⱼ = ε xⱼ, ¬∀ xⱼ₊₁ …, B[k₀ … kⱼ₋₁]`
  (`Classical.epsilon`), registered in `skolems`; `none` if a type has no element in the goal's
  context (cvc5 assumes nonempty sorts). -/
  epsSkolems (q : Nat) : RM (Option (Array Expr)) := do
    let .bind "forall" vs _ := (← get).dag.get q | return none
    let (qE, _) ← readNode q
    let mut e := qE
    let mut ks := #[]
    for j in [0:vs.size] do
      let .forallE n α rest bi := e | return none
      let some el ← withLCtx (← read).lctx0 (← read).localInsts (elementOf (← read).target α) | return none
      let u ← inCtx (getLevel α)
      let inst := mkApp2 (mkConst ``Nonempty.intro [u]) α el
      let p := Expr.lam n α (mkNot rest) bi
      let k := mkApp3 (mkConst ``Classical.epsilon [u]) α inst p
      ks := ks.push k
      e := rest.instantiate1 k
    -- (register them: the nodes `(@quantifiers_skolemize q j)`)
    for h : j in [0:ks.size] do
      let (d, jn) := (← get).dag.intern (.atom (toString j))
      modify fun s => { s with dag := d }
      let (d, skN) := (← get).dag.intern (.app "@quantifiers_skolemize" #[q, jn])
      modify fun s => { s with dag := d, skolems := s.skolems.insert skN ks[j] }
    return some ks

/-- The reading of a node that must be a proposition. -/
def readProp (i : Nat) : RM Expr := do
  let (e, ty) ← readNode i
  unless ty.isProp do throwError "smt proof: node {i} is not a formula (type {ty})"
  return e

/-- `Φ` of an application node and its argument nodes. -/
def phiOfApp? (i : Nat) : RM (Option (Expr × Array Nat)) := do
  match (← get).dag.get i with
  | .app op args =>
    if op.startsWith "@" then return none
    let args ← flatArgs op args
    let tys ← args.mapM fun a => do return (← readNode a).2
    return some ((← phiFor op tys).1, args)
  | _ => return none

/-- The sort-name ↦ Lean type map of a translation. -/
def sortTypesOf (st : TransState) : Std.HashMap String Expr := Id.run do
  let mut m : Std.HashMap String Expr := {}
  for (ty, s) in st.sorts.toList do
    let k := match s with | .atom a => a | s => s.toString
    unless m.contains k do m := m.insert k ty
  return m

end Smgmt.Proof
