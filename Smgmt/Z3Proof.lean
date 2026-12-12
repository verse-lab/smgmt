module
public meta import Smgmt.Instances

public meta section
/-!
# Quantifier instances from a z3 proof

z3 reports no instantiations, but its proof object (`(set-option :produce-proofs true)`,
`(get-proof)`) contains one step per instance it used:
`((_ quant-inst t₁ … tₙ) (or (not (forall ((x₁ s₁) … (xₙ sₙ)) (! body … :qid q))) body[t/x]))`.
The quantifier is z3's preprocessed version of one of our facts: it keeps the `:qid` and the
(unique) names of our bound variables, so `t₁ … tₙ` are an instance of the fact at the positions
of `x₁ … xₙ`. Preprocessing may have eliminated bound variables (destructive equality resolution:
`∀ x y, x ≠ t ∨ p x y` ↦ `∀ y, p t y`); their values are recovered from the equations `x = t` of the
fact's body (`recoverMissing`). The proof is printed as a `let`-DAG, which is walked iteratively
(it is deeply nested) without being expanded; only the instance terms are expanded.
-/
namespace Smgmt

/-- The `(proof …)` term of z3's output (the answer to `(get-proof)`). -/
def findZ3Proof (sexps : Array SExpr) : Option SExpr := Id.run do
  for s in sexps do
    if let .list xs := s then
      for x in xs do
        if let .list [.atom "proof", p] := x then return some p
  return none

/-- Expand the `let`-bound names of `env` in `e` (with a cache), giving up (`none`) beyond
`maxNodes` nodes. -/
partial def expandEnv (env : Std.HashMap String SExpr) (e : SExpr) (maxNodes : Nat := 5000) :
    Option SExpr :=
  let rec go (e : SExpr) : StateT (Std.HashMap String SExpr × Nat) Option SExpr := do
    let (cache, n) ← get
    if n > maxNodes then failure
    set (cache, n + 1)
    match e with
    | .atom a =>
      match cache.get? a with
      | some v => return v
      | none =>
        match env.get? a with
        | some v =>
          let v' ← go v
          modify fun (c, n) => (c.insert a v', n)
          return v'
        | none => return e
    | .list xs => return .list (← xs.mapM go)
  (go e |>.run' ({}, 0)).map (·.expandLets)

/-- Follow `let`-bound names. -/
private def resolve (env : Std.HashMap String SExpr) (e : SExpr) : SExpr := Id.run do
  let mut e := e
  for _ in [0:10000] do
    match e with
    | .atom a => match env.get? a with
      | some v => e := v
      | none => return e
    | _ => return e
  return e

/-- The `quant-inst` steps of a z3 proof: (bound variables of the instantiated quantifier, the
instance terms). -/
def z3QuantInsts (proof : SExpr) : Array (Array String × Array SExpr) := Id.run do
  let mut env : Std.HashMap String SExpr := {}
  let mut steps : Array (List SExpr × SExpr) := #[]
  let mut todo : Array SExpr := #[proof]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    match e with
    | .atom _ => pure ()
    | .list [.atom "let", .list binds, body] =>
      for b in binds do
        if let .list [.atom x, v] := b then
          env := env.insert x v
          todo := todo.push v
      todo := todo.push body
    | .list (.list (.atom "_" :: .atom "quant-inst" :: args) :: concl :: _) =>
      steps := steps.push (args, concl)
    -- (the instance terms are ground: no need to look into quantifiers)
    | .list (.atom "forall" :: _) | .list (.atom "exists" :: _) | .list (.atom "lambda" :: _) => pure ()
    | .list xs => for x in xs do todo := todo.push x
  let mut out := #[]
  for (args, concl) in steps do
    let .list (.atom "or" :: d :: _) := resolve env concl | continue
    let .list [.atom "not", q] := resolve env d | continue
    let .list [.atom "forall", .list binders, _] := resolve env q | continue
    let vs := binders.toArray.filterMap fun | .list (.atom v :: _) => some v | _ => none
    unless vs.size == binders.length && vs.size == args.length do continue
    let ts := args.toArray.filterMap (expandEnv env)
    unless ts.size == vs.size do continue
    out := out.push (vs, ts)
  return out

/-- The subterms `(= a b)` of `e`. -/
private partial def equations (e : SExpr) (acc : Array (SExpr × SExpr) := #[]) : Array (SExpr × SExpr) :=
  match e with
  | .atom _ => acc
  | .list [.atom "=", a, b] => equations b (equations a (acc.push (a, b)))
  | .list xs => xs.foldl (fun acc x => equations x acc) acc

/-- Fill the positions of a fact's tuple that z3 eliminated: a variable not in the body is
arbitrary; otherwise its value is taken from an equation `x = t` (or `t = x`) of the body whose
other side has no unknown variables (repeated, for chains). `none` if a position stays unknown.
(Any value gives a true instance, so a wrong guess costs only a useless instance.) -/
def recoverMissing (vs : Array String) (body : SExpr) (tuple : Array (Option SExpr)) :
    Option (Array SExpr) := Id.run do
  let mut t := tuple
  let bodyAtoms := body.atoms
  for h : i in [0:vs.size] do
    if t[i]!.isNone && !bodyAtoms.contains vs[i] then t := t.set! i (some (.atom "@ground_term_z3"))
  if t.all (·.isSome) then return some (t.map (·.get!))
  let eqs := equations body
  for _ in [0:vs.size] do
    let unknown : Std.HashSet String := (List.range vs.size).foldl (init := {}) fun acc i =>
      if t[i]!.isNone then acc.insert vs[i]! else acc
    if unknown.isEmpty then break
    let known : Std.HashMap String SExpr := (List.range vs.size).foldl (init := {}) fun acc i =>
      match t[i]! with | some s => acc.insert vs[i]! s | none => acc
    let mut progress := false
    for (a, b) in eqs do
      for (x, other) in [(a, b), (b, a)] do
        let .atom xv := x | continue
        unless unknown.contains xv do continue
        let some i := vs.findIdx? (· == xv) | continue
        if t[i]!.isSome then continue
        if other.atoms.toList.any unknown.contains then continue
        t := t.set! i (some (other.subst known))
        progress := true
    unless progress do break
  if t.all (·.isSome) then return some (t.map (·.get!)) else return none

/-- Mark the atoms of an instance term that z3 made up (skolems `x!1!5`, model values `S!val!0`:
names with a `!` that the problem does not declare) as solver-internal (`isSolverInternal`). -/
private partial def markInternal (declared : Std.HashSet String) : SExpr → SExpr
  | .atom a => if a.contains '!' && !declared.contains a then .atom s!"@z3_{a}" else .atom a
  | .list xs => .list (xs.map (markInternal declared))

/-- The instances of our facts (fact ↦ tuples, in our binder order) in z3's output `out`
(with a proof), see the module docstring. Instances of quantifiers that are not one fact's
(the unnamed auxiliary axioms of the encoding) are left out. -/
def z3ProofInstances (fb : FactBinders) (out : Array SExpr) : Array (String × Array (Array SExpr)) := Id.run do
  let some proof := findZ3Proof out | return #[]
  let mut byFact : Std.HashMap String (Array (Array SExpr)) := {}
  let mut order : Array String := #[]
  for (vs, ts) in z3QuantInsts proof do
    let pos := vs.filterMap fb.varPos.get?
    let some f := pos[0]?.map (·.1) | continue
    unless pos.size == vs.size && pos.all (·.1 == f) do continue
    let some (fvs, _, body) := fb.facts.get? f | continue
    let mut tup : Array (Option SExpr) := Array.replicate fvs.size none
    for h : i in [0:pos.size] do
      tup := tup.set! pos[i].2 (some (markInternal fb.declared ts[i]!))
    let some full := recoverMissing fvs body tup | continue
    let prev := byFact.getD f #[]
    if prev.contains full then continue
    unless byFact.contains f do order := order.push f
    byFact := byFact.insert f (prev.push full)
  return order.map fun f => (f, byFact.getD f #[])

end Smgmt
