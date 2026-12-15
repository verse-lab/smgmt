module
public meta import Smgmt.SExpr
public meta import Smgmt.Solver
public meta import Smgmt.Reconstruct

public meta section
/-!
# The solver's instances, per fact

cvc5 reports its quantifier instantiations per quantified formula *as it ended up after
preprocessing*. Our facts are asserted as `(forall (xs) (! body :qid name))`, but cvc5's
quantifier rewriter may replace such a formula by others, whose instances are then reported under
the rewritten formula instead of our `:qid`:

* free-variable miniscoping pulls ground disjuncts out (`∀ x, p ∨ q x` ↦ `p ∨ ∀ x, q x`) and
  splits variable-disjoint disjunctions (`∀ x y, p x ∨ q y` ↦ `(∀ x, p x) ∨ (∀ y, q y)`); the
  bound variables keep their names;
* splitting a conjunction in the body (`∀ x, (p x ∨ r x) ∧ (q x ∨ r x)`) introduces fresh bound
  variables (`BOUND_VARIABLE_…`).

Turning those rewrites off (`--miniscope-quant=off`) can make cvc5 fail on problems it otherwise
solves in a second (e.g. normalised Veil invariants, whose skolemised clauses are
variable-disjoint), so `forFacts` maps such instances back to our facts instead:

* a rewritten quantifier whose variables are (some of) the uniquely named binders of one fact
  (`x!33`) gives instances of those positions; an instance of the fact is a combination of
  instances of quantifiers that partition its binders. (For a disjunction
  `(∀ x, A x) ∨ (∀ y, B y)` the conjunction of the instances `A aᵢ`, `B bⱼ` the solver used is
  equivalent to that of the combined instances `A aᵢ ∨ B bⱼ`, by distributivity.)
* positions not covered so (cvc5 shares α-equivalent quantifiers, and splitting a conjunction
  introduces fresh variables) are filled from the other quantifiers with the right variable sorts
  whose symbols all occur in the fact.

The second rule may produce more instances than the solver needed (every instance of a fact is
true, so this is sound): `groundProblem` builds the problem in which every quantified fact is
replaced by its instances, whose unsat core (the solver's answer to it) selects the instances to
replay.
-/
namespace Smgmt

/-- The prenex facts of a problem, read off its assertions
`(assert (! (forall (binders) (! body :qid q)) :named q))`. -/
structure FactBinders where
  /-- bound variable ↦ (fact, position) -/
  varPos : Std.HashMap String (String × Nat) := {}
  /-- fact ↦ (bound variables, their sorts, body) -/
  facts : Std.HashMap String (Array String × Array SExpr × SExpr) := {}
  /-- fact ↦ atoms of its body -/
  atoms : Std.HashMap String (Std.HashSet String) := {}
  /-- declared (uninterpreted) symbols of the problem -/
  declared : Std.HashSet String := {}

partial def SExpr.atoms (s : SExpr) (acc : Std.HashSet String := {}) : Std.HashSet String :=
  match s with
  | .atom a => acc.insert a
  | .list xs => xs.foldl (fun acc x => x.atoms acc) acc

partial def SExpr.subst (s : SExpr) (m : Std.HashMap String SExpr) : SExpr :=
  match s with
  | .atom a => m.getD a s
  | .list xs => .list (xs.map (·.subst m))

/-- `(forall ((x s) …) body)` ↦ variables, sorts, body. -/
def SExpr.forall? : SExpr → Option (Array String × Array SExpr × SExpr)
  | .list [.atom "forall", .list binders, body] => Id.run do
    let mut vs := #[]
    let mut ss := #[]
    for b in binders do
      let .list [.atom v, s] := b | return none
      vs := vs.push v
      ss := ss.push s
    return some (vs, ss, body)
  | _ => none

def FactBinders.ofProblem (decls asserts : Array SExpr) : FactBinders := Id.run do
  let mut fb : FactBinders := {}
  for d in decls do
    if let .list (.atom c :: .atom f :: _) := d then
      if c == "declare-fun" || c == "declare-const" then fb := { fb with declared := fb.declared.insert f }
  for a in asserts do
    let .list [.atom "assert", .list [.atom "!", f, .atom ":named", .atom q]] := a | continue
    let some (vs, ss, b) := f.forall? | continue
    let .list [.atom "!", body, .atom ":qid", .atom q'] := b | continue
    unless q == q' do continue
    let mut varPos := fb.varPos
    for h : i in [0:vs.size] do varPos := varPos.insert vs[i] (q, i)
    fb := { fb with varPos, facts := fb.facts.insert q (vs, ss, body), atoms := fb.atoms.insert q body.atoms }
  return fb

/-- Does an instance term mention a solver-internal symbol (other than an arbitrary element)? -/
def hasSolverSymbol (t : SExpr) : Bool := t.anyAtom isSolverInternal

/-- Does an instance term mention a solver-internal symbol other than a quantifier skolem (which
`skolemTerm` maps back)? -/
def hasUnmappable (t : SExpr) : Bool :=
  t.anyAtom fun a => isSolverInternal a && !a.startsWith "@quantifiers_skolemize"

/-- The arbitrary element that stands for the bound variable `v` of one of our facts where `v` is
free in a quantifier of the solver's (`FactBinders.forFacts`): an element of its sort
(`isArbitraryElem`; `groundProblem` makes it one fresh constant per sort, the replay any term of
the type, `arbitraryTerm`). -/
def freeVarElem (v : String) : String := s!"@ground_term_free!{v}"

/-- The bound variable of a `freeVarElem`. -/
def freeVarElem? (a : String) : Option String :=
  if a.startsWith "@ground_term_free!" then some (a.drop 18).toString else none

/-- Distinct elements, in order. -/
private def dedup (xs : Array (Array SExpr)) : Array (Array SExpr) := Id.run do
  let mut seen : Std.HashSet (Array SExpr) := {}
  let mut out := #[]
  for x in xs do
    unless seen.contains x do
      seen := seen.insert x
      out := out.push x
  return out

/-- A quantifier the solver reported instances of that is not one of our facts. -/
private structure Foreign where
  /-- the quantifier -/
  q : SExpr
  vars : Array String
  sorts : Array SExpr
  /-- the declared symbols of its body -/
  syms : Array String
  tuples : Array (Array SExpr)
  deriving Inhabited

/-- Partitions of `xs` into non-empty parts (each part in the order of `xs`). -/
partial def partitions (xs : List Nat) : List (List (List Nat)) :=
  match xs with
  | [] => [[]]
  | x :: rest =>
    -- the part of `x`: `x` and a subset of `rest`
    let subsets := rest.foldr (fun y acc => acc ++ acc.map (y :: ·)) [[]]
    subsets.flatMap fun sub =>
      let part := x :: rest.filter sub.contains
      (partitions (rest.filter (!sub.contains ·))).map (part :: ·)

/-- An instance `t` of a fact with binders `vs` whose elements may mention the binders themselves
(the instances of a quantifier of the solver's in which other binders of the fact are free): the
binders replaced by their values in `t`, as long as some are left (`none` if they are cyclic). -/
def bindFree (vs : Array String) (t : Array SExpr) : Option (Array SExpr) := Id.run do
  let mentions (x : SExpr) : Bool := x.anyAtom vs.contains
  let mut t := t
  for _ in [0:vs.size + 1] do
    unless t.any mentions do return some t
    let m : Std.HashMap String SExpr := (vs.zip t).foldl (init := {}) fun m (v, x) =>
      if mentions x then m else m.insert v x
    t := t.map (·.subst m)
  return none

/-- The instances of the solver's answer per fact (`FactBinders.forFacts`). -/
structure FactInstances where
  /-- instances reported for the fact, or combined from the quantifiers over its own binders -/
  exact : Array (String × Array (Array SExpr)) := #[]
  /-- further candidates (rule 2), for the ground problem only -/
  approx : Array (String × Array (Array SExpr)) := #[]
  /-- some quantifier of the solver's could not be attributed to any fact -/
  unmapped : Bool := false
  /-- the quantifiers of the solver's not over the binders of one fact (nested quantifiers of our
  formulas, `SolverResult.nested`) and their instances -/
  nested : Array (SExpr × Array (Array SExpr)) := #[]

/--
The solver's instances per fact of the problem: those reported under the fact's `:qid`, plus those
of quantifiers the solver derived from it (see the module docstring):
1. a quantifier over (some of) the binders of one fact gives instances of those positions; if
   these positions partition the binders, the combinations of the parts' instances are
   instances of the fact (`exact`);
2. other positions of a fact are filled from quantifiers with other variables (`approx`): cvc5
   shares α-equivalent quantifiers (a disjunct `∀ y, B y` common to two clauses is reported under
   the variable names of one of them), and splitting a conjunction in a body introduces fresh
   variables. For each partition of the remaining positions, each part is filled from the
   quantifiers whose variable sorts are those of the part and whose symbols all occur in the fact.
A binder of the fact that is free in a quantifier of rule 1 (cvc5 splits `∀ x y, φ` into
`∀ x, ∀ y, φ` and instantiates the inner quantifier with `x` free) is filled from the instances of
a quantifier over it, or else with an arbitrary element (`freeVarElem`: the instances hold for
every value of it), and its value substituted into the other positions (`bindFree`).
Rule 2 over-approximates (every instance of a fact is true, so this is sound); the ground problem
(`groundProblem`) selects what is needed. At most `maxPerFact` combinations per fact, and about
`maxApprox` from rule 2 in all.
-/
def FactBinders.forFacts (fb : FactBinders) (res : SolverResult) (maxPerFact : Nat := 2000)
    (maxApprox : Nat := 5000) (keepSkolems := false) :
    FactInstances := Id.run do
  let mut exact : Std.HashMap String (Array (Array SExpr)) := {}
  let mut order : Array String := #[]
  let mut foreign : Array Foreign := #[]
  let mut unmapped := false
  for (q, ts) in res.insts do
    if ts.isEmpty then continue
    if fb.facts.contains q then
      unless exact.contains q do order := order.push q
      exact := exact.insert q (exact.getD q #[] ++ ts)
      continue
    -- a quantifier of the solver's: parse it
    let some (qs, (vs, ss, body)) := (match SExpr.parseAll q with
        | .ok #[s] => s.forall?.map (s, ·)
        | _ => none) | unmapped := true; continue
    let syms := body.atoms.toArray.filter fun a => fb.declared.contains a && !vs.contains a
    foreign := foreign.push { q := qs, vars := vs, sorts := ss, syms, tuples := ts.filter (·.size == vs.size) }
  let mut used := Array.replicate foreign.size false
  -- 1. quantifiers over binders of one fact: fact ↦ (positions ↦ partial tuples)
  let mut parts : Std.HashMap String (Std.HashMap (Array Nat) (Array (Array SExpr))) := {}
  let mut ownOf : Array (Option String) := #[]
  -- fact ↦ positions of its binders that occur free in a quantifier of the solver's over its other
  -- binders (cvc5 splits `∀ x y, φ` into `∀ x, ∀ y, φ` and refutes or instantiates the inner
  -- quantifier with `x` free: `∀ y, y = f x` at `y := f x - 1`, Tests/QuantifiedInstance.lean)
  let mut freeOf : Std.HashMap String (Array Nat) := {}
  for h : i in [0:foreign.size] do
    let fq := foreign[i]
    let pos := fq.vars.filterMap fb.varPos.get?
    let some f := pos[0]?.map (·.1) | ownOf := ownOf.push none; continue
    unless pos.size == fq.vars.size && pos.all (·.1 == f) do ownOf := ownOf.push none; continue
    ownOf := ownOf.push (some f)
    used := used.set! i true
    if let some (fvs, _, _) := fb.facts.get? f then
      let atoms := fq.tuples.foldl (fun acc t => t.foldl (fun acc x => x.atoms acc) acc) fq.q.atoms
      for h : j in [0:fvs.size] do
        if atoms.contains fvs[j] && !fq.vars.contains fvs[j] then
          unless (freeOf.getD f #[]).contains j do freeOf := freeOf.insert f ((freeOf.getD f #[]).push j)
    let idx := pos.map (·.2)
    let perm := (List.range idx.size).toArray.qsort (fun a b => idx[a]! < idx[b]!)
    let key := perm.map (idx[·]!)
    let m := parts.getD f {}
    parts := parts.insert f (m.insert key (m.getD key #[] ++ fq.tuples.map fun t => perm.map (t[·]!)))
  -- combinations of a list of (positions, tuples) groups (tuples with solver symbols cannot be
  -- replayed: left out first)
  let combine (n : Nat) (groups : List (Array Nat × Array (Array SExpr))) : Array (Array SExpr) := Id.run do
    let mut combos : Array (Array (Option SExpr)) := #[Array.replicate n none]
    for (k, ts) in groups do
      let ts := dedup (ts.filter (!·.any fun t => if keepSkolems then hasUnmappable t else hasSolverSymbol t))
      let mut next := #[]
      for c in combos do
        for t in ts do
          if next.size ≥ maxPerFact then break
          let mut c' := c
          for h : j in [0:k.size] do c' := c'.set! k[j] t[j]!
          next := next.push c'
      combos := next
    return combos.filterMap fun c => if c.all (·.isSome) then some (c.map (·.get!)) else none
  let mut approx : Std.HashMap String (Array (Array SExpr)) := {}
  let mut approxOrder : Array String := #[]
  let mut approxTotal := 0
  for (f, (fvs, fss, _)) in fb.facts.toArray do
    if fvs.isEmpty then continue
    let own := (parts.getD f {}).toArray
    let covered := own.foldl (fun acc (k, _) => acc ++ k) #[]
    unless covered.toList.eraseDups.length == covered.size do continue
    -- (a binder free in a quantifier of the solver's over others: the instances of that quantifier
    -- hold for every value of it, so an arbitrary element if no quantifier over it has instances)
    let free := (freeOf.getD f #[]).filter (!covered.contains ·)
    let own := if free.isEmpty then own else own.push (free, #[free.map fun j => .atom (freeVarElem fvs[j]!)])
    let covered := covered ++ free
    -- (the instances of a quantifier with free binders mention them: their values in the
    -- combination, `bindFree`)
    let combine (n : Nat) (groups : List (Array Nat × Array (Array SExpr))) : Array (Array SExpr) :=
      if freeOf.contains f then (combine n groups).filterMap (bindFree fvs) else combine n groups
    let missing := (List.range fvs.size).filter (!covered.contains ·)
    if missing.isEmpty then
      unless exact.contains f do order := order.push f
      exact := exact.insert f (exact.getD f #[] ++ combine fvs.size own.toList)
      continue
    -- 2. fill the missing positions from the other quantifiers
    if missing.length > 6 || approxTotal ≥ maxApprox then continue
    let fatoms := fb.atoms.getD f {}
    let fillers := (List.range foreign.size).filter fun j =>
      ownOf[j]! != some f && foreign[j]!.syms.all fatoms.contains
    if fillers.isEmpty then continue
    let mut out : Array (Array SExpr) := #[]
    for part in partitions missing do
      let mut groups := own.toList
      let mut ok := true
      for S in part do
        let sorts := S.toArray.map (fss[·]!)
        let js := fillers.filter fun j => foreign[j]!.sorts == sorts
        if js.isEmpty then ok := false; break
        for j in js do used := used.set! j true
        groups := groups ++ [(S.toArray, js.foldl (fun acc j => acc ++ foreign[j]!.tuples) #[])]
      if ok && out.size < maxPerFact then out := out ++ combine fvs.size groups
    unless out.isEmpty do
      approxTotal := approxTotal + out.size
      unless approx.contains f do approxOrder := approxOrder.push f
      approx := approx.insert f (approx.getD f #[] ++ out)
  if used.any (!·) then unmapped := true
  let nested := (List.range foreign.size).toArray.filterMap fun j =>
    if ownOf[j]!.isNone && !foreign[j]!.tuples.isEmpty then some (foreign[j]!.q, foreign[j]!.tuples) else none
  return {
    exact := order.map fun q => (q, dedup (exact.getD q #[]))
    approx := approxOrder.map fun q => (q, dedup (approx.getD q #[]))
    unmapped, nested }

/--
The ground problem of the instances `insts` (fact ↦ tuples): the assertions `asserts` with every
quantified fact replaced by its instances (labels `I{k}`, new symbols: `freshSymbol` on the script's
symbols `used`), and without the named assertions with
nested quantifiers (the unnamed auxiliary axioms of the encoding stay). An instance element that is a
solver-chosen arbitrary element, and an arbitrary element standing for a free binder anywhere in it
(`freeVarElem`), becomes one fresh constant per sort (the replay, too, uses one term per type);
instances with other solver-internal symbols are left out. Returns the declarations of
those constants, the assertions and, per instance name, the fact and the tuple.
-/
def FactBinders.groundProblem (fb : FactBinders) (used : Std.HashSet String) (asserts : Array SExpr)
    (insts : Array (String × Array (Array SExpr))) :
    Array SExpr × Array SExpr × Std.HashMap String (String × Array SExpr) := Id.run do
  let byFact : Std.HashMap String (Array (Array SExpr)) := insts.foldl (fun m (q, ts) => m.insert q (m.getD q #[] ++ ts)) {}
  let mut out := #[]
  let mut decls := #[]
  let mut arb : Std.HashMap SExpr String := {}
  let mut names : Std.HashMap String (String × Array SExpr) := {}
  let mut used := used
  for a in asserts do
    let .list [.atom "assert", .list [.atom "!", _, .atom ":named", .atom q]] := a
      | out := out.push a; continue
    let some (vs, ss, body) := fb.facts.get? q
      -- a ground fact; a fact with nested quantifiers has no instances we could replay
      | unless a.hasQuant do out := out.push a
        continue
    -- (an instance with quantifiers would let the solver do more than our replay)
    if body.hasQuant then continue
    for t in byFact.getD q #[] do
      if t.size != vs.size then continue
      let mut t' := #[]
      for h : i in [0:t.size] do
        -- (the arbitrary elements in it: the element itself, at the binder's sort, and those
        -- standing for free binders, at theirs, `freeVarElem`)
        let elems : Array (String × SExpr) := match t[i] with
          | .atom e => if isArbitraryElem e then #[(e, ss[i]!)] else #[]
          | x => (x.atoms.toArray.filterMap fun a => do
              let v ← freeVarElem? a
              let (q', j) ← fb.varPos.get? v
              let (_, ss', _) ← fb.facts.get? q'
              return (a, ← ss'[j]?)).qsort (·.1 < ·.1)
        let mut m : Std.HashMap String SExpr := {}
        for (e, s) in elems do
          let c := arb.getD s (freshSymbol used s!"smgmt_arb_{arb.size}")
          unless arb.contains s do
            arb := arb.insert s c
            used := used.insert c
            decls := decls.push (.list [.atom "declare-fun", .atom c, .list [], s])
          m := m.insert e (.atom c)
        t' := t'.push (t[i].subst m)
      if t'.any (·.anyAtom fun a => a.startsWith "@" || isSolverInternal a) then continue
      let m : Std.HashMap String SExpr := (vs.zip t').foldl (fun m (v, s) => m.insert v s) {}
      let n := freshSymbol used s!"I{names.size}"
      used := used.insert n
      names := names.insert n (q, t)
      out := out.push (.list [.atom "assert", .list [.atom "!", body.subst m, .atom ":named", .atom n]])
  return (decls, out, names)

/-- The range axiom `(forall ((x₀ s₀) …) (>= (f x₀ …) 0))` of a `Nat`-valued uninterpreted symbol
`f` (`Smgmt/Translate.lean`, `natGuard`) ↦ `f` and the number of arguments. -/
def SExpr.rangeAxiom? (a : SExpr) : Option (String × Nat) := do
  let (vs, _, body) ← a.forall?
  let .list [.atom ">=", .list (.atom f :: args), .atom "0"] := body | none
  guard (args.length == vs.size && !vs.isEmpty)
  guard ((args.zip vs.toList).all fun (x, v) => x == .atom v)
  return (f, vs.size)

/-- The distinct applications `(f t₁ … tₖ)` in `s` (innermost first), added to `acc`. -/
partial def SExpr.appsOf (f : String) (k : Nat) (s : SExpr)
    (acc : Array SExpr × Std.HashSet SExpr := (#[], {})) : Array SExpr × Std.HashSet SExpr :=
  match s with
  | .atom _ => acc
  | .list xs =>
    let acc := xs.foldl (fun acc x => x.appsOf f k acc) acc
    match xs with
    | .atom g :: args =>
      if g == f && args.length == k && !acc.2.contains s then (acc.1.push s, acc.2.insert s)
      else acc
    | _ => acc

/--
The auxiliary assertions `aux` of the ground problem `gasserts` (`groundProblem`) with the range
axioms `∀ x̄, f x̄ ≥ 0` of `Nat`-valued uninterpreted symbols (`declared`) replaced by their
instances at the applications of `f` in the problem, if `f` occurs in no quantified assertion of
it. The result is equisatisfiable (a model of the instances becomes one of the axiom by setting
`f` to `0` at the arguments not denoted by those applications), and quantifier-free if these
were its only quantifiers: with such an axiom (from the `Nat`-valued `listIdx` of a long
`distinctN`, `Smgmt/Foreign.lean`) cvc5 answered `unknown` instead of `sat` on the ground
problems of a protocol's VCs (without `--finite-model-find`), so the answer was not
passed on to the normalised problem, and its E-matching replay ran out of the time budget
(`Tests/GroundRange.lean`).
-/
def groundRangeAxioms (declared : Std.HashSet String) (aux gasserts : Array SExpr) : Array SExpr :=
  Id.run do
  let quantified := (aux ++ gasserts).filter (·.hasQuant)
  let ground := (aux ++ gasserts).filter (!·.hasQuant)
  let mut out := #[]
  for a in aux do
    let some (f, k) := a.rangeAxiom? | out := out.push a; continue
    let others := quantified.filter (· != a)
    unless declared.contains f && !others.any (·.anyAtom (· == f)) do
      out := out.push a; continue
    let apps := ground.foldl (fun acc g => g.appsOf f k acc) (#[], {})
    for t in apps.1 do out := out.push (.list [.atom ">=", t, .atom "0"])
  return out

end Smgmt
