module
public meta import Lean
public meta import Smgmt.Attr
public meta import Smgmt.Translate

public meta section
/-!
# Fact collection, relevance filtering and monomorphisation

SMT solvers are first-order and monomorphic, so a polymorphic lemma such as
`List.length_append : ∀ {α} (as bs : List α), (as ++ bs).length = as.length + bs.length`
must be instantiated at concrete types before it is sent.  We open the leading type/instance
binders as metavariables and instantiate them by matching the *type-level arguments* of the
constant applications occurring in the lemma against those occurring in the goal (in the
style of Sledgehammer's monomorphiser).  This is iterated for a few rounds, since newly
instantiated lemmas introduce new applications.

The same "constant application" index gives a cheap relevance filter: a lemma is used only if it
mentions at least one non-builtin constant that also occurs in the problem.
-/
namespace Smgmt
open Lean Meta

inductive Origin where
  /-- a global lemma; `Name` is what is shown to `grind`. -/
  | const (n : Name)
  | fvar (id : FVarId)
  | term (e : Expr)
  deriving Inhabited, BEq

def Origin.toMessageData : Origin → MessageData
  | .const n => m!"{n}"
  | .fvar id => m!"{mkFVar id}"
  | .term e => m!"{e}"

instance : ToMessageData Origin := ⟨Origin.toMessageData⟩

/-- A monomorphic fact, ready to be translated. -/
structure Fact where
  proof : Expr
  type : Expr
  origin : Origin
  /-- `true` for local hypotheses and user-given facts; they skip the relevance filter. -/
  forced : Bool := false
  deriving Inhabited

/-- Constants interpreted by the translator: they do not count for relevance. -/
def builtinConsts : NameSet := .ofList [
  ``Eq, ``Ne, ``Not, ``And, ``Or, ``Iff, ``True, ``False, ``ite, ``dite, ``cond, ``decide,
  ``Bool.true, ``Bool.false, ``not, ``and, ``or, ``BEq.beq, ``bne, ``Exists,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg,
  ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Min.min, ``Max.max, ``Nat.succ, ``Nat.zero, ``Nat.cast,
  ``NatCast.natCast, ``Int.ofNat, ``OfNat.ofNat, ``Nat, ``Int, ``Bool]

/-- An occurrence of a constant applied to its type-level (key) arguments. -/
structure Occ where
  c : Name
  /-- key arguments with their positions -/
  keys : Array (Nat × Expr)
  deriving Inhabited, BEq, Hashable

/-- Is position `i` of constant `c` a "key" (implicit / instance / type) position? -/
private def keyPositions (c : Name) : MetaM (Array Bool) := do
  let info ← getConstInfo c
  let rec go (ty : Expr) (acc : Array Bool) : Array Bool :=
    match ty with
    | .forallE _ d b bi => go b (acc.push (!bi.isExplicit || (d.isSort && !d.isProp)))
    | _ => acc
  return go info.type #[]

/-- Collect constant occurrences (head positions only; we do not descend into key args). -/
partial def collectOccs (e : Expr) : StateT (Array Occ) MetaM Unit := do
  match e with
  | .forallE _ d b _ => collectOccs d; collectOccs b
  | .lam _ d b _ => collectOccs d; collectOccs b
  | .letE _ t v b _ => collectOccs t; collectOccs v; collectOccs b
  | .mdata _ b => collectOccs b
  | .proj _ _ b => collectOccs b
  | .app .. | .const .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      let kp ← keyPositions c
      let bis := binderInfos (← getConstInfo c).type
      let mut keys := #[]
      for h : i in [0:args.size] do
        if kp.getD i false then
          let a := args[i]
          -- (up to reducible unfolding, as the keys of the translation: `normKeyArg`; with
          -- `abbrev St := List Int`, `@g St xs` and `@g (List Int) ys` give one instance)
          unless a.hasLooseBVars do
            keys := keys.push (i, ← normKeyArg a (bis.getD i .default).isInstImplicit)
        else collectOccs args[i]
      modify (·.push { c, keys })
    | _ => collectOccs fn; for a in args do collectOccs a
  | _ => pure ()

/-- Remove duplicate occurrences, keeping the first one (order is preserved). -/
def dedupOccs (os : Array Occ) : Array Occ := Id.run do
  let mut seen : Std.HashSet Occ := {}
  let mut out := #[]
  for o in os do
    unless seen.contains o do
      seen := seen.insert o
      out := out.push o
  return out

def occsOf (e : Expr) : MetaM (Array Occ) := do
  let e ← instantiateMVars e
  let (_, s) ← (collectOccs e).run #[]
  return dedupOccs s

def constsOfOccs (os : Array Occ) : NameSet :=
  os.foldl (fun s o => if builtinConsts.contains o.c then s else s.insert o.c) {}

/-- Number of leading binders that are types, instances, or *type indices*: implicit value
binders that occur in the type of a later binder that is not a proposition (the `n` of
`Fin.isLt : ∀ {n} (i : Fin n), ↑i < n`). These are instantiated by matching, like types; a type
index cannot be a quantified variable for the solver (`Fin n` would be a sort depending on it). -/
private def typeLevelPrefix (type : Expr) : MetaM Nat := do
  forallTelescopeReducing type fun xs _ => do
    let mut k := 0
    for h : i in [0:xs.size] do
      let x := xs[i]
      let d ← x.fvarId!.getDecl
      let ty ← whnfR d.type
      if ty.isSort || d.binderInfo.isInstImplicit || (← isClass? ty).isSome then k := k + 1
      else if d.binderInfo.isImplicit && !(← isProp' d.type) &&
          (← xs[i+1:].toArray.anyM fun y => do
            let yTy ← inferType y
            return yTy.containsFVar x.fvarId! && !(← isProp' yTy)) then
        k := k + 1
      else break
    return k

/-- A proof of `Nonempty α` (the proposition `d`) from a local variable of type `α`. -/
def nonemptyOfLocal? (d : Expr) : MetaM (Option Expr) := do
  let_expr Nonempty α := d | return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isDefEq decl.type α then
      return some (mkApp2 (mkConst ``Nonempty.intro [← getLevel α]) α decl.toExpr)
  return none

/--
Discharge the instance arguments of a fact that are *propositions* (`[EquivBEq α]`,
`[LawfulHashable α]`, `[LawfulBEq α]` after a value binder) by instance synthesis: they are proofs,
so the solver must not see them as premises (they would be opaque atoms that are never true).
Returns the fact with these binders instantiated (or the fact itself).
-/
partial def dischargeInstArgs (proof type : Expr) : MetaM (Expr × Expr) := do
  let type ← instantiateMVars type
  -- a binder `[C …]` is an instance-implicit binder of a class type that is a proposition
  let rec hasPropInst : Expr → MetaM Bool
    | .forallE _ _ b bi => return bi.isInstImplicit || (← hasPropInst b)
    | _ => return false
  unless ← hasPropInst type do return (proof, type)
  let rec go (ty : Expr) (fvars args : Array Expr) (changed : Bool) : MetaM (Option (Expr × Expr)) := do
    match ty with
    | .forallE n d b bi =>
      if bi.isInstImplicit && !d.hasLooseBVars && (← isProp' d) && (← isClass? d).isSome then
        if let some inst ← (try synthInstance? d catch _ => pure none) then
          return ← go (b.instantiate1 inst) fvars (args.push inst) true
        -- `[Nonempty α]` also from a local variable `x : α` (`perm_of_count_countDiff`)
        if let some inst ← nonemptyOfLocal? d then
          return ← go (b.instantiate1 inst) fvars (args.push inst) true
      withLocalDecl n bi d fun x => go (b.instantiate1 x) (fvars.push x) (args.push x) changed
    | body =>
      if !changed then return none
      return some (← mkLambdaFVars fvars (mkAppN proof args), ← mkForallFVars fvars body)
  return (← go type #[] #[] false).getD (proof, type)

/--
All monomorphic instances of the (possibly polymorphic) fact `proof : type` whose type-level
arguments can be matched against `occs`. At most `maxInst` instances.
-/
def monomorphise (proof : Expr) (occs : Array Occ) (maxInst : Nat := 8) :
    MetaM (Array (Expr × Expr)) := do
  let type ← instantiateMVars (← inferType proof)
  let k ← typeLevelPrefix type
  if k == 0 then
    let p ← instantiateLevelMVars' proof
    return #[(p, ← instantiateMVars (← inferType p))]
  let (mvs, _, body) ← forallMetaTelescopeReducing type (some k)
  let pats := (← occsOf body).filter fun o => o.keys.any (·.2.hasMVar)
  let occsByHead : Std.HashMap Name (Array Occ) :=
    occs.foldl (fun m o => m.insert o.c ((m.getD o.c #[]).push o)) {}
  let results ← IO.mkRef (#[] : Array (Expr × Expr))
  let finish : MetaM Unit := do
    -- synthesise remaining instances, check everything is assigned
    for mv in mvs do
      let mv ← instantiateMVars mv
      if mv.isMVar then
        let ty ← instantiateMVars (← inferType mv)
        if (← isClass? ty).isSome then
          if ty.hasExprMVar then return
          let some inst ← (try synthInstance? ty catch _ => pure none) | return
          unless ← isDefEq mv inst do return
    let p ← instantiateMVars (mkAppN proof mvs)
    if p.hasExprMVar then return
    -- default leftover universe metavariables to 0
    let p ← instantiateLevelMVars' p
    let t ← inferType p
    let t ← instantiateMVars t
    unless (← results.get).any (·.2 == t) do
      results.modify (·.push (p, t))
  let rec search (ps : List Occ) : MetaM Unit := do
    if (← results.get).size ≥ maxInst then return
    let allAssigned ← mvs.allM fun mv => do
      let mv ← instantiateMVars mv
      return !mv.isMVar || (← isClass? (← inferType mv)).isSome
    if allAssigned then
      let s ← saveState; finish; s.restore
      -- `finish` stored the instance; nothing more to match
      return
    match ps with
    | [] => return
    | p :: ps =>
      let pKeys ← p.keys.mapM fun (i, a) => return (i, ← instantiateMVars a)
      if !pKeys.any (·.2.hasMVar) then search ps else
      for o in occsByHead.getD p.c #[] do
        let s ← saveState
        let ok ← pKeys.allM fun (i, a) => do
          match o.keys.find? (·.1 == i) with
          | some (_, b) => withReducible (isDefEq a b)
          | none => return true
        if ok then search ps
        s.restore
      search ps
  -- the results must survive backtracking: we store fully instantiated terms
  search pats.toList
  return (← results.get)
where
  instantiateLevelMVars' (e : Expr) : MetaM Expr := do
    let e ← instantiateMVars e
    if !e.hasLevelMVar then return e
    let ls := (Lean.collectLevelMVars {} e).result
    for l in ls do assignLevelMVar l Level.zero
    instantiateMVars e

/--
Unfold a Prop-valued definition at the head of a fact if that exposes a `∀`
(`Function.Injective f` becomes `∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂`): the translator only opens
syntactic `∀`s, so the folded form would be an opaque predicate. The result is defeq to `e`;
it is `e` itself if unfolding does not expose a `∀`.
-/
partial def unfoldPiHead (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  if fuel == 0 then return e
  let e ← instantiateMVars e
  let .const c _ := e.getAppFn | return e
  if builtinConsts.contains c then return e
  -- (constants of other libraries, `Smgmt/Foreign.lean`, are not `∀`s; unfolding lean-smt's
  -- `distinctN` of a 240-element list exceeded the recursion depth in `whnfCore`)
  if (foreignDef? c).isSome then return e
  let some (.defnInfo _) := (← getEnv).find? c | return e
  let some e' ← delta? e | return e
  let e' ← whnfCore e'
  if e'.isForall then return e'
  -- e.g. a definition in terms of another one
  let e'' ← unfoldPiHead e' (fuel - 1)
  return if e''.isForall then e'' else e

/--
For an equation `∀ xs, f xs = rhs` whose sides are functions (the equation of a point-free
definition `def g : A → B → C := h`), the eta-expanded `∀ xs (y₁ : A) (y₂ : B), f xs y₁ y₂ =
rhs y₁ y₂` (beta-reduced), with its proof by `congrFun`; otherwise the fact itself. The solver is
first-order: an equation between functions is of little use to it.
-/
def etaExpandFact (proof type : Expr) : MetaM (Expr × Expr) := do
  let r ← forallTelescope type fun xs body => do
    let some (_, lhs, rhs) := body.eq? | return none
    let lty ← whnfR (← inferType lhs)
    unless lty.isForall do return none
    forallTelescopeReducing lty fun ys _ => do
      if ys.isEmpty then return none
      for y in ys do
        if (← y.fvarId!.getBinderInfo) != .default then return none
      let mut h := mkAppN proof xs
      for y in ys do h ← mkCongrFun h y
      let ty ← mkEq (mkAppN lhs ys) (mkAppN rhs ys).headBeta
      return some (← mkLambdaFVars (xs ++ ys) h, ← mkForallFVars (xs ++ ys) ty)
  return r.getD (proof, type)

/-- Facts for a global name: theorems directly, definitions through their equation lemmas
(eta-expanded for point-free definitions by `selectLemmas`), inductive predicates through their
constructors (intro rules). A (non-Prop) inductive type gives no facts: when possible, it is
encoded as an SMT datatype anyway (`smt.datatypes`). -/
def factsOfConst (n : Name) : MetaM (Array Name) := do
  let info ← getConstInfo n
  if (← isProp info.type) then return #[n]
  if let .inductInfo iv := info then
    let isPred ← forallTelescopeReducing iv.type fun _ b => return b.isProp
    return if isPred then iv.ctors.toArray else #[]
  -- a definition: use its equations
  if let some eqns ← getEqnsFor? n then return eqns
  if let some e ← getUnfoldEqnFor? n (nonRec := true) then return #[e]
  throwError "smt: `{n}` is neither a theorem nor a definition with equations"

/--
The constants a lemma needs to be applicable ("trigger" constants): for a conclusion
`l = r` / `l ↔ r` (after the binders and premises) those of `l`, read as a rewrite rule from left
to right; otherwise those of the whole conclusion. Type formers do not count.
-/
def triggerConsts (type : Expr) : MetaM NameSet := do
  let rec concl : Expr → Expr
    | .forallE _ _ b _ => concl b
    | .mdata _ b => concl b
    | e => e
  let c := concl type
  let side := match c.eq? with
    | some (_, l, _) => l
    | none => match c.iff? with
      | some (l, _) => l
      | none => c
  let env ← getEnv
  let notType (n : Name) : Bool := !(env.find? n matches some (.inductInfo _))
  let cs := (constsOfOccs (← occsOf side)).toList.filter notType
  let cs ← if cs.isEmpty && side != c then
      pure <| (constsOfOccs (← occsOf c)).toList.filter notType
    else pure cs
  return .ofList cs

/--
The (non-indexed, non-predicate) inductive types `T params` occurring in `es` (anywhere, also as
type arguments) or as types of the local variables, as occurrences of each of their constructors
`@C params` (see `selectLemmas`).
-/
def typeCtorOccs (es : Array Expr) : MetaM (NameSet × Array Occ) := do
  let env ← getEnv
  let mut es := es
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push d.type
  let mut visited : Std.HashSet Expr := {}
  let mut types : Std.HashSet Expr := {}
  let mut stack := es
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if visited.contains x then continue
    visited := visited.insert x
    if !x.hasLooseBVars && !x.hasMVar then
      if let .const T _ := x.getAppFn then
        if let some (.inductInfo iv) := env.find? T then
          if iv.numIndices == 0 && x.getAppNumArgs == iv.numParams &&
              !x.getAppArgs.any (·.isSort) then
            types := types.insert x
    match x with
    | .app f a => stack := stack.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  let mut names : NameSet := {}
  let mut occs := #[]
  for ty in types do
    let .const T _ := ty.getAppFn | continue
    let some (.inductInfo iv) := env.find? T | continue
    if ← forallTelescopeReducing iv.type fun _ b => return b.isProp then continue
    names := names.insert T
    let keys := (List.range iv.numParams).toArray.map fun i => (i, ty.getArg! i)
    for c in iv.ctors do occs := occs.push { c, keys }
  return (names, occs)

/-- Is `c` an inductive *type* (not an inductive predicate such as `List.Sublist`)? -/
def isInductiveType (c : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  forallTelescopeReducing iv.type fun _ b => return !b.isProp

/-- The inductive type of a constructor `c`. -/
def ctorType? (c : Name) : CoreM (Option Name) := do
  match (← getEnv).find? c with
  | some (.ctorInfo ci) => return some ci.induct
  | _ => return none

/-- Classes that only say that a type is inhabited. A lemma does not become relevant by sharing one
of them with the problem: they occur in lemmas as side conditions (`[Nonempty α]`, discharged by
monomorphisation, `dischargeInstArgs`) and in problems as hypotheses about every sort (Veil's VCs
have `Nonempty node`, `Nonempty round`, …), so they say nothing about what the problem is about.
(`perm_of_count_countDiff`'s `[Nonempty α]` made it relevant to every Veil VC, none of which has a
list, and, its trigger being empty, its constants then pulled ~30 list lemmas in round 2, on which
cvc5 timed out: `Ivy_PaxosFirstOrder` `decide_coherence`.) Other classes do count: a problem with
`[LawfulBEq α]` uses `==`, which the `count` / `insert` / `erase` lemmas are about. -/
def inhabitationClasses : List Name := [``Nonempty, ``Inhabited]

/-- What `selectLemmas` needs of a candidate lemma; it depends only on the lemma's type. -/
structure LemmaInfo where
  occs : Array Occ
  /-- `constsOfOccs occs` -/
  consts : List Name
  /-- `consts` without `Nonempty` / `Inhabited` (`inhabitationClasses`): the constants by which
  the lemma can *share* a constant with the problem (`selectLemmas`). -/
  shares : List Name
  /-- `triggerConsts` -/
  trig : List Name
  /-- the inductive types of the trigger constants that are constructors (`ctorType?`) -/
  trigCtorTypes : List (Option Name)
  /-- what an `@[smt guarded]` fact needs: for a rewrite rule (`l = r`, `l ↔ r`) the constants of
  `l` and of the premises, otherwise all its constants; inductive predicates count, types not -/
  guard : List Name

/-- `LemmaInfo` per lemma (name and hash of its type: a constant of the same name may be
redefined when the language server re-elaborates a file): `selectLemmas` looks at every
candidate lemma in every round of every call, and the lemma sets are large. -/
initialize lemmaInfoCache : IO.Ref (Std.HashMap (Name × UInt64) LemmaInfo) ← IO.mkRef {}

def lemmaInfo (n : Name) (type : Expr) : MetaM LemmaInfo := do
  let key := (n, hash type)
  if let some i := (← lemmaInfoCache.get)[key]? then return i
  let occs ← occsOf type
  let trig := (← triggerConsts type).toList
  let consts := (constsOfOccs occs).toList
  let shares := consts.filter (!inhabitationClasses.contains ·)
  let rec concl : Expr → Expr
    | .forallE _ _ b _ => concl b
    | .mdata _ b => concl b
    | e => e
  let c := concl type
  -- (unlike `triggerConsts`, inductive predicates count)
  let side := match c.eq? with
    | some (_, l, _) => some l
    | none => c.iff?.map (·.1)
  let rec doms : Expr → List Expr
    | .forallE _ d b _ => d :: doms b
    | .mdata _ b => doms b
    | _ => []
  let guard ← match side with
    | some l => do
      let mut os := #[]
      for e in l :: doms type do os := os ++ (← occsOf e)
      (constsOfOccs os).toList.filterM fun c => return !(← isInductiveType c)
    | none => consts.filterM fun c => return !(← isInductiveType c)
  let i : LemmaInfo := { occs, consts, shares, trig, guard,
                         trigCtorTypes := ← trig.mapM fun c => ctorType? c }
  lemmaInfoCache.modify (·.insert key i)
  return i

/-- Does some candidate lemma share a non-builtin constant with the facts `base` (the first
condition of relevance in `selectLemmas`)? If not, and `selectLemmas` selects no lemma in its first
round, it selects none in any round. -/
def anyCandidateShares (cands : Array Name) (base : Array Fact) : MetaM Bool := do
  let mut occs : Array Occ := #[]
  for f in base do occs := occs ++ (← occsOf f.type)
  let consts := constsOfOccs occs
  cands.anyM fun n => do
    let li ← lemmaInfo n (← getConstInfo n).type
    return li.shares.any consts.contains

/--
Relevance + monomorphisation for a set of candidate global lemmas.

Relevance: a lemma is *triggered* if all its trigger constants (`triggerConsts`) occur in the
problem, where the problem's constants grow with the rounds by those of the triggered lemmas
(`tbar x = tfoo x + 1` makes `tfoo` relevant when `tbar` occurs). With `strict`, exactly the
triggered lemmas are kept; otherwise also those sharing a non-builtin constant with the *base*
facts (hypotheses, user facts, goal). Letting every kept lemma extend the problem's constants
(as before) pulled in most of the list library (~300 facts on the list scaling families, for no
solved goal). Facts about constructors are attached to their type: a fact whose trigger
constants are all constructors of types occurring in the base facts is always triggered. The
facts in `always` (`@[smt always]`) skip the filter; those in `guarded` (`@[smt guarded]`) are
kept only when all the constants they need occur (`LemmaInfo.guard`: those of the left-hand side of
a rewrite rule, all of them otherwise).
-/
def selectLemmas (cands : Array Name) (base : Array Fact) (rounds : Nat := 2)
    (maxInst : Nat := 8) (relevance := true) (strict := false) (always : NameSet := {})
    (preferred : NameSet := {}) (guarded : NameSet := {}) : MetaM (Array Fact) := do
  let mut occs : Array Occ := #[]
  for f in base do occs := occs ++ (← occsOf f.type)
  occs := dedupOccs occs
  let baseConsts := constsOfOccs occs
  -- facts about constructors are attached to their type (see below)
  let mut (presentTypes, ctorOccs) ← typeCtorOccs (base.map (·.type))
  let mut consts := baseConsts
  let mut out : Array Fact := #[]
  -- the types of the facts that are triggered (not merely sharing a constant with the problem)
  let mut trigTypes : Array Expr := #[]
  let mut seen : Std.HashSet Expr := {}
  -- the `preferred` facts (registered in the current file: the user's own theory) get up to 2
  -- more rounds, until nothing new is triggered
  let extra := if preferred.isEmpty then 0 else 2
  for round in [0:rounds + extra] do
    let mut newOccs := #[]
    let mut newConsts : Array Name := #[]
    let outSize := out.size
    for n in cands do
      if round ≥ rounds && !preferred.contains n then continue
      let info ← getConstInfo n
      let li ← lemmaInfo n info.type
      -- A fact whose trigger constants are all constructors of types occurring in the problem
      -- (exhaustiveness `l = red ∨ l = yellow ∨ l = green`, `some a ≠ none`) is relevant whenever
      -- the type occurs, and is monomorphised at the type's occurrences.
      let trig := li.trig
      let ctorFact := !trig.isEmpty && li.trigCtorTypes.all (·.any presentTypes.contains)
      let mut triggered := true
      -- `@[smt guarded]`: all its constants (but type formers) must occur
      if relevance && guarded.contains n && !li.guard.all consts.contains then continue
      if relevance && !always.contains n && !ctorFact then
        let lc := li.consts
        unless li.shares.any consts.contains do continue
        triggered := trig.all consts.contains
        if strict && !triggered then continue
        unless triggered || li.shares.any baseConsts.contains do continue
        -- only lemmas whose left-hand side occurs make their other constants relevant
        if triggered then newConsts := newConsts ++ lc.toArray
      -- fresh level metavariables
      let proof ← mkConstWithLevelParams n
      let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
      let proof := proof.instantiateLevelParams info.levelParams us
      -- (constructor facts only at the types that occur)
      for (p, t) in ← monomorphise proof (if ctorFact then ctorOccs else occs) maxInst do
        if seen.contains t then continue
        seen := seen.insert t
        let (p, t) ← dischargeInstArgs p t
        let (p', t') ← etaExpandFact p t
        out := out.push { proof := p', type := t', origin := .const n }
        -- `Function.Injective f`-style facts: also the unfolded `∀` (the folded form stays, to
        -- match other facts stated with the predicate)
        let tu ← unfoldPiHead t
        if tu != t then out := out.push { proof := p, type := tu, origin := .const n }
        newOccs := newOccs ++ (← occsOf t)
        if triggered && !ctorFact then trigTypes := trigTypes.push t
    occs := dedupOccs (occs ++ newOccs)
    consts := newConsts.foldl (·.insert ·) consts
    -- (the types occurring in the triggered facts occur in the problem too)
    unless trigTypes.isEmpty do
      (presentTypes, ctorOccs) ← typeCtorOccs (base.map (·.type) ++ trigTypes)
    if round ≥ rounds && out.size == outSize then break
  return out

/-- What the theories (`Smgmt/Theory.lean`) active in a problem contribute: their axioms
(monomorphised at the problem's types; proved, so replayable), their replay rewrite rules and
replay tactics. A theory is active if one of its constants occurs in `facts` or in the type of a
local variable. -/
def theoryContributions (facts : Array Fact) (rounds : Nat) :
    MetaM (Array Fact × Array Name × Array String) := do
  if (← getTheoryState).theories.isEmpty then return (#[], #[], #[])
  let mut consts : NameSet := {}
  for f in facts do
    for c in (← instantiateMVars f.type).getUsedConstants do consts := consts.insert c
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      for c in (d.type.getUsedConstants) do consts := consts.insert c
  let ts ← activeTheories consts
  if ts.isEmpty then return (#[], #[], #[])
  let axioms := ts.foldl (· ++ ·.axioms) #[]
  let axFacts ← if axioms.isEmpty then pure #[] else
    selectLemmas axioms facts (relevance := false) (rounds := rounds)
  return (axFacts, ts.foldl (· ++ ·.replay) #[], ts.foldl (· ++ ·.tactics) #[])

end Smgmt
