module
public meta import Lean
public meta import Smgmt.Translate
public meta import Smgmt.Solver
public meta import Smgmt.Reconstruct
public meta import Smgmt.Budget

public meta section
/-!
# Counterexamples (`smt.counterexample`)

When the solver's final answer is `sat`, the tactic asks it again, with models on, for the values
of the goal's variables (`get-value`), the interpretation of its local functions (`get-model`),
and the values of the uninterpreted terms of the goal (what the solver assumed, e.g. `double 0 =
5` for a `double` it did not know). The values are mapped back to Lean terms (`toVal`): numerals
of `Int`, `Nat`, `Rat`, `BitVec`, `Bool` and `Prop`, functions as `fun x => if x = 0 then 5 else
7`, elements of abstract sorts as the closed terms the model identifies them with (`Color.red`,
the constructors of an enumeration) or else as fresh names `a₀, a₁`, distinct elements of the
type.

The counterexample is then **checked by the Lean kernel**: the values are substituted for the
goal's local variables, and the kernel evaluates `decide (h₁ ∧ … ∧ hₙ ∧ ¬ goal)` (a theorem
`decide P = true := rfl` that is type-checked by `Environment.addDeclCore` and *not* added to
the environment), with the wall-clock limit `smt.counterexampleTimeout` (the kernel checks the
cancellation token). If `decide P` is `false`, the hypotheses and the goal are evaluated one by
one to say which hypothesis fails at the values (or that the goal holds there): the solver's
model is then not a Lean counterexample, the solver did not know some fact that holds in Lean.
With `smt.counterexampleNative`, `decide P` is compiled and run instead (`decide +native`'s
evaluation, without its axiom: nothing is added to the environment), which trusts the compiler and
cannot be interrupted. Where `decide` does not decide (no `Decidable` instance: a quantifier over
`Int`, an equality of functions), `grind` and `smgmt` try to prove `P`, or the negation of one of
its parts (`proveParts`); the kernel type-checks the proof, as above.

The check is made in the context of the preprocessed goal (`preprocess`, splits, normalisation):
every preprocessing step keeps counterexamples (introduced binders are the goal's variables,
destructured `∃`-hypotheses keep their witnesses, clauses are equivalent to their hypothesis, a
split goal's hypotheses imply the original ones, an `∃`-goal `∃ x, B` is `False` with the
hypothesis `∀ x, ¬ B`), so values that make the preprocessed goal false make the user's goal false.
-/
namespace Smgmt
open Lean Meta

register_option smt.counterexample : Bool := {
  defValue := true
  descr := "when the solver's final answer is `sat`, ask it for a model and show the values of \
    the goal's variables, checked in Lean by the kernel (`decide`) if possible \
    (`smt.counterexampleTimeout`); false: only report `sat`"
}

register_option smt.counterexampleTimeout : Nat := {
  defValue := 5000
  descr := "time limit (ms) for checking a counterexample in Lean (instance synthesis and the \
    kernel's evaluation of `decide`, which is interrupted at the limit)"
}

register_option smt.counterexampleUnknownTimeout : Nat := {
  defValue := 2000
  descr := "when the call fails with the solver's `unknown`, the time limit (ms) for asking \
    solvers for a candidate model (cvc5 with `--finite-model-find`, z3, and the problem with \
    SMT-LIB datatypes); a candidate is shown only if its check confirms it (kernel), within \
    `smt.counterexampleTimeout` more. Adds only to failing calls; 0: off"
}

register_option smt.counterexampleNative : Bool := {
  defValue := false
  descr := "check counterexamples by compiling and running `decide` (as `decide +native`, but \
    without adding an axiom or anything else to the environment) instead of by the kernel: \
    faster on heavy computations, but it trusts the compiler, and it CANNOT be interrupted \
    (`smt.counterexampleTimeout` does not bound it)"
}

initialize registerTraceClass `smgmt.counterexample

namespace Cex

/-! ## The model -/

/-- The solver's answer to the model query. -/
structure Model where
  status : String
  /-- the values of the queried terms, in order -/
  values : Array SExpr := #[]
  /-- `define-fun`s of the model: name ↦ parameter names, body -/
  defs : Std.HashMap String (Array String × SExpr) := {}

private def isModelItem : SExpr → Bool
  | .list (.atom h :: _) => h == "define-fun" || h == "declare-fun" || h == "forall" ||
      h == "declare-sort" || h == "define-sort" || h == "define-fun-rec"
  | _ => false

/-- Parse the output of the model query (`(check-sat)`, `(get-value …)` with `nTerms` terms,
`(get-model)`); cvc5's dumped instantiations and skolems are skipped. -/
def parseModel (out : String) (nTerms : Nat) : Except String Model := do
  let sexps ← SExpr.parseAll out
  let mut m : Model := { status := "unknown" }
  let mut sawStatus := false
  for s in sexps do
    match s with
    | .atom a => if !sawStatus then m := { m with status := a }; sawStatus := true
    | .list (.atom "error" :: _) => throwThe String s!"solver error: {s}"
    | .list (.atom "instantiations" :: _) | .list (.atom "skolem" :: _) => pure ()
    | .list xs =>
      if xs.all isModelItem then
        for x in xs do
          if let .list [.atom "define-fun", .atom f, .list ps, _, body] := x then
            let names := ps.filterMap fun | .list [.atom p, _] => some p | _ => none
            m := { m with defs := m.defs.insert f (names.toArray, body.expandLets) }
      else if nTerms > 0 && m.values.isEmpty && xs.length == nTerms &&
          xs.all (· matches .list [_, _]) then
        m := { m with values := xs.toArray.filterMap fun | .list [_, v] => some v.expandLets | _ => none }
  return m

/-- An element of an abstract sort in a model: cvc5's `(as @U_0 U)`, z3's `U!val!0`, and the
arbitrary elements of finite model finding and enumerative instantiation. -/
def isElem : SExpr → Bool
  | .list [.atom "as", .atom e, _] => e.startsWith "@"
  | .atom a => (a.splitOn "!val!").length == 2 || isArbitraryElem a
  | _ => false

/-- An irrational algebraic number (z3's `root-obj`, cvc5's `real_algebraic_number`). -/
def isAlgebraic (s : SExpr) : Bool :=
  s.anyAtom fun a => a == "root-obj" || a.startsWith "real_algebraic_number" || a == "_real_algebraic_number"

/-- Substitute the atoms of `s` (a model function's body, no binders). -/
partial def substAtoms (s : SExpr) (m : Std.HashMap String SExpr) : SExpr :=
  match s with
  | .atom a => m.getD a s
  | .list xs => .list (xs.map (substAtoms · m))

/-! ## Mapping values back to Lean -/

structure VCtx where
  st : TransState
  defs : Std.HashMap String (Array String × SExpr)
  /-- elements identified with closed terms of the problem (`Color.red`) -/
  reps : Std.HashMap SExpr Expr
  /-- the other elements of abstract sorts in the model, as locals (`a₀`, `a₁`) -/
  elems : Std.HashMap SExpr Expr
  /-- elements of datatype sorts in the `axioms` encoding whose constructor (`ctorIdx`) and
  fields (selectors) the model gives (`Plan.shapeQs`): constructor symbol, field values -/
  shapes : Std.HashMap SExpr (String × Array SExpr) := {}

private def subscript (n : Nat) : String :=
  String.ofList ((toString n).toList.map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080))

/-- The letter of the elements of type `ty`: `a` for `α`, `l` for `List Int`, `f` for functions. -/
private def elemLetter (ty : Expr) : MetaM String := do
  let ty ← instantiateMVars ty
  if ty.isForall then return "f"
  let n ← match ty.getAppFn with
    | .fvar id => pure (← id.getDecl).userName
    | .const n _ => pure n
    | _ => pure Name.anonymous
  let s := match n.eraseMacroScopes with
    | .str _ s => s
    | _ => ""
  let greek := [('α', 'a'), ('β', 'b'), ('γ', 'c'), ('δ', 'd'), ('ε', 'e'), ('ι', 'i'),
    ('κ', 'k'), ('σ', 's'), ('τ', 't'), ('ρ', 'r')]
  match s.toList.head? with
  | some c =>
    if let some (_, l) := greek.find? (·.1 == c) then return l.toString
    if c.isAlpha && c.toNat < 128 then return c.toLower.toString
    return "e"
  | none => return "e"

/-- The sort of a solver element (`(as @U_0 U)`, `U!val!0`). -/
def elemSort? : SExpr → Option SExpr
  | .list [.atom "as", .atom e, srt] => if e.startsWith "@" then some srt else none
  | .atom a => match a.splitOn "!val!" with
    | [srt, n] => if n.isNat then some (.atom srt) else none
    | _ => none
  | _ => none

/-- The elements of abstract sorts in `s`, in order of occurrence, added to `acc`. -/
partial def collectElems (s : SExpr) (acc : Array SExpr) : Array SExpr :=
  if isElem s then (if acc.contains s then acc else acc.push s) else
  match s with
  | .list xs => xs.foldl (fun acc x => collectElems x acc) acc
  | _ => acc

/-- Simplify a model term after substitution: equalities between elements of abstract sorts
(distinct elements are distinct) and numerals, and the connectives and `ite`s they decide (the
applicator of a function sort at one of its elements). A heuristic: the values are checked. -/
partial def simpModel (s : SExpr) : SExpr :=
  match s with
  | .list (.atom op :: args) =>
    let args := args.map simpModel
    let isVal (a : SExpr) : Bool := isElem a || a.intLit?.isSome || a == .atom "true" || a == .atom "false"
    match op, args with
    | "=", [a, b] => if a == b then .atom "true" else if isVal a && isVal b then .atom "false" else .list [.atom op, a, b]
    | "not", [.atom "true"] => .atom "false"
    | "not", [.atom "false"] => .atom "true"
    | "ite", [.atom "true", a, _] => a
    | "ite", [.atom "false", _, b] => b
    | "and", _ =>
      if args.contains (.atom "false") then .atom "false" else
      match args.filter (· != .atom "true") with
      | [] => .atom "true"
      | [a] => a
      | as => .list (.atom "and" :: as)
    | "or", _ =>
      if args.contains (.atom "true") then .atom "true" else
      match args.filter (· != .atom "false") with
      | [] => .atom "false"
      | [a] => a
      | as => .list (.atom "or" :: as)
    | _, _ => .list (.atom op :: args)
  | .list xs => .list (xs.map simpModel)
  | a => a

/-- A function value of a model (`funVal`): an array (a `store` chain over a constant array,
z3's `(_ as-array k)` and `lambda`), or an element of a function sort whose applicator has a
model. -/
def isFunShape (c : Std.HashMap String String) (defs : Std.HashMap String (Array String × SExpr))
    (s : SExpr) : Bool :=
  match s with
  | .list [.atom "store", _, _, _] => true
  | .list [.list [.atom "as", .atom "const", _], _] => true
  | .list [.atom "_", .atom "as-array", _] => true
  | .list [.atom "lambda", .list [_], _] => true
  | _ => match elemSort? s with
    | some srt => (c[srt.toString]?).any defs.contains
    | none => false

/-- `headBeta` until the head is not a `fun` applied to arguments. -/
partial def headBetaAll (e : Expr) : Expr :=
  let e' := e.headBeta
  if e' == e then e else headBetaAll e'

private def intLit (i : Int) : Expr :=
  let n := mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Int) (mkRawNatLit i.natAbs)
    (mkApp (mkConst ``instOfNat) (mkRawNatLit i.natAbs))
  if i < 0 then mkApp3 (mkConst ``Neg.neg [0]) (mkConst ``Int) (mkConst ``Int.instNegInt) n else n

/-- A `Decidable` instance of `p`, classical if none is found (for display: an `if` in a function
value over an abstract type). -/
def decInst (p : Expr) : MetaM Expr := do
  if let some i ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none) then
    return i
  return mkApp (mkConst ``Classical.propDecidable) p

abbrev M := ExceptT String MetaM

mutual
/-- The Lean value of type `ty` for the solver's value `s`; `vars`: the parameters of a function
value. Throws why it is not representable. -/
partial def toVal (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (ty : Expr)
    (fuel : Nat := 32) : M Expr := do
  if let .atom a := s then
    if let some x := vars[a]? then return x
  if let some e := c.reps[s]? then
    if ← isDefEq (← inferType e) ty then return e
  -- a function value: an array (`store` chains, z3's `as-array` and `lambda`), or an element of
  -- a function sort with the applicator's model
  if isFunShape c.st.applies c.defs s && fuel > 0 then
    if let some e ← funVal c vars s ty fuel then return e
  -- an element of a datatype sort whose constructor and fields the model gives
  if let some (ctor, fields) := c.shapes[s]? then
    if fuel > 0 then
      if let some e ← tryCatchThe String (app c vars ctor fields.toList (fuel - 1)) (fun _ => pure none) then
        if ← isDefEq (← inferType e) ty then return e
  if isElem s then
    if let some e := c.elems[s]? then return e
    throwThe String s!"an element of an unknown sort: {s}"
  if isAlgebraic s then throwThe String "irrational"
  if ty.isProp then return ← toProp c vars s fuel
  if (← whnfR ty).isConstOf ``Bool then
    if s == .atom "true" then return mkConst ``Bool.true
    if s == .atom "false" then return mkConst ``Bool.false
  let isNat ← isNatType ty
  let isInt ← isIntType ty
  let isRat ← isRatType ty
  if isNat || isInt then
    if let some k := s.intLit? then
      if isInt then return intLit k
      if k ≥ 0 then return mkNatLit k.toNat
  if isRat then
    if let some q := ratConst? s then return ← ratLit q
  if let some w ← bitVecWidth? ty then
    if let some n := bvConst? s then return ← mkNumeral ty (n % 2 ^ w)
  match s with
  | .list [.atom "ite", cnd, a, b] =>
    let p ← toProp c vars cnd fuel
    let a ← toVal c vars a ty fuel
    let b ← toVal c vars b ty fuel
    let u ← getLevel ty
    return mkApp5 (mkConst ``ite [u]) ty p (← decInst p) a b
  | .list (.atom op :: args) =>
    if (isNat || isInt || isRat) && (op == "+" || op == "-" || op == "*") && !args.isEmpty then
      let es ← args.mapM (toVal c vars · ty fuel)
      if op == "-" && es.length == 1 && !isNat then return ← mkAppM ``Neg.neg #[es.head!]
      let fn := if op == "+" then ``HAdd.hAdd else if op == "-" then ``HSub.hSub else ``HMul.hMul
      return ← es.tail.foldlM (fun acc x => mkAppM fn #[acc, x]) es.head!
    -- (a function of the model, z3's auxiliary `f!1`: inlined at the expected type)
    if !c.st.symFuns.contains op then
      if let some (ps, body) := c.defs[op]? then
        if fuel > 0 && ps.size == args.length then
          let m := (ps.toList.zip args).foldl (fun m (p, a) => m.insert p a) {}
          return ← toVal c vars (substAtoms body m) ty (fuel - 1)
    if let some e ← app c vars op args fuel then
      if ← isDefEq (← inferType e) ty then return e
    throwThe String s!"not representable: {s}"
  | .atom a =>
    if let some e ← constOf c a then
      if ← isDefEq (← inferType e) ty then return e
    throwThe String s!"not representable: {s}"
  | _ => throwThe String s!"not representable: {s}"

/-- The Lean function (`fun x => …`) of type `ty` (a function type, up to unfolding) for the
solver's function value `s` (`isFunShape`); `none` if `ty` is not a function type. -/
partial def funVal (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (ty : Expr)
    (fuel : Nat) : M (Option Expr) := do
  let .forallE _ dom cod _ ← whnfD ty | return none
  if cod.hasLooseBVars then return none
  if (← isProp dom) then return none
  -- (the parameter's atom: distinct at each depth of nested function values)
  let xa := s!"@cex_x{fuel}"
  withLocalDeclD `x dom fun x => do
    let vars := vars.insert xa x
    let body ← funBody c vars xa x dom cod s fuel
    return some (← mkLambdaFVars #[x] body)

/-- The value at `x` (atom `xa`) of the solver's function value `s` (`funVal`). -/
partial def funBody (c : VCtx) (vars : Std.HashMap String Expr) (xa : String) (x dom cod : Expr)
    (s : SExpr) (fuel : Nat) : M Expr := do
  let apply (ps : Array String) (body : SExpr) (pre : Array SExpr) : M Expr := do
    unless ps.size == pre.size + 1 do throwThe String s!"not representable: {s}"
    let m := ((ps.toList.zip (pre.toList ++ [.atom xa])).foldl (fun m (p, a) => m.insert p a) {})
    toVal c vars (simpModel (substAtoms body m)) cod (fuel - 1)
  match s with
  | .list [.atom "store", a, i, v] =>
    let i ← toVal c vars i dom fuel
    let v ← toVal c vars v cod fuel
    let rest ← funBody c vars xa x dom cod a fuel
    let p ← mkEq x i
    return mkApp5 (mkConst ``ite [← getLevel cod]) cod p (← decInst p) v rest
  | .list [.list [.atom "as", .atom "const", _], v] => toVal c vars v cod fuel
  | .list [.atom "_", .atom "as-array", .atom k] =>
    let some (ps, body) := c.defs[k]? | throwThe String s!"no model of `{k}`"
    apply ps body #[]
  | .list [.atom "lambda", .list [.list [.atom p, _]], body] => apply #[p] body #[]
  | _ =>
    -- an element of a function sort: its applicator's model, at the element
    let some srt := elemSort? s | throwThe String s!"not representable: {s}"
    let some ap := c.st.applies[srt.toString]? | throwThe String s!"not representable: {s}"
    let some (ps, body) := c.defs[ap]? | throwThe String s!"no model of `{ap}`"
    apply ps body #[s]

/-- A closed Lean term of the problem for the symbol `a` (a 0-ary function or constant). -/
partial def constOf (c : VCtx) (a : String) : MetaM (Option Expr) := do
  if let some f := c.st.symFuns[a]? then
    if f.arity == 0 && !f.key.hasFVar && !f.key.hasMVar then return some f.key
  if let some e := c.st.symConsts[a]? then
    if !e.hasFVar && !e.hasMVar then return some e
  return none

/-- `op args`: a function of the model (z3's auxiliary `f!1`), inlined; or a function of the
problem, applied through its key lambda. -/
partial def app (c : VCtx) (vars : Std.HashMap String Expr) (op : String) (args : List SExpr)
    (fuel : Nat) : M (Option Expr) := do
  if !c.st.symFuns.contains op then
    if let some (ps, body) := c.defs[op]? then
      if fuel == 0 || ps.size != args.length then return none
      let m := (ps.toList.zip args).foldl (fun m (p, a) => m.insert p a) {}
      return some (← toAny c vars (substAtoms body m) (fuel - 1))
    return none
  let some f := c.st.symFuns[op]? | return none
  if f.arity != args.length || !f.proofMask.isEmpty then return none
  let mut key := f.key
  let mut vals := #[]
  for a in args do
    let .lam _ ty body _ := key | return none
    vals := vals.push (← toVal c vars a (ty.instantiateRev vals) fuel)
    key := body
  -- (`(fun g x => g x) (fun x => 3) x`: until no redex is left at the head)
  let r := headBetaAll (mkAppN f.key vals)
  -- a function of a local (`F_p1`, the partial application `F x` of a local `F`) with a model:
  -- its model's value (otherwise the value of `F` would refer to `F`)
  if f.key.hasFVar && !args.isEmpty && fuel > 0 then
    if let some (ps, body) := c.defs[op]? then
      if ps.size == args.length then
        let m := (ps.toList.zip args).foldl (fun m (p, a) => m.insert p a) {}
        let ty ← inferType r
        if let some v ← tryCatchThe String (some <$> toVal c vars (simpModel (substAtoms body m)) ty (fuel - 1))
            (fun _ => pure none) then
          return some v
  return some r

/-- A Lean term for `s` whose type follows from `s` itself (a parameter, a function
application, arithmetic over those); throws if there is none. -/
partial def toAny (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (fuel : Nat) : M Expr := do
  match s with
  | .atom a =>
    if let some x := vars[a]? then return x
    if let some e := c.reps[s]? then return e
    if let some e ← constOf c a then return e
  | .list (.atom op :: args) =>
    if op == "ite" then
      if let [_, a, b] := args then
        let ty ← (do inferType (← toAny c vars a fuel)) <|> (do inferType (← toAny c vars b fuel))
        return ← toVal c vars s ty fuel
    if op == "+" || op == "-" || op == "*" then
      for a in args do
        if let some e ← tryCatchThe String (some <$> toAny c vars a fuel) (fun _ => pure none) then
          return ← toVal c vars s (← inferType e) fuel
    if let some e ← app c vars op args fuel then return e
  | _ => pure ()
  throwThe String s!"not representable: {s}"

/-- The Lean proposition for the solver's formula `s`. -/
partial def toProp (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (fuel : Nat) : M Expr := do
  match s with
  | .atom "true" => return mkConst ``True
  | .atom "false" => return mkConst ``False
  | .list [.atom "not", a] => return mkNot (← toProp c vars a fuel)
  | .list (.atom "and" :: a :: as) =>
    let es ← (a :: as).mapM (toProp c vars · fuel)
    return es.dropLast.foldr Lean.mkAnd es.getLast!
  | .list (.atom "or" :: a :: as) =>
    let es ← (a :: as).mapM (toProp c vars · fuel)
    return es.dropLast.foldr Lean.mkOr es.getLast!
  | .list [.atom "=>", a, b] => return ← mkArrow (← toProp c vars a fuel) (← toProp c vars b fuel)
  | .list [.atom "ite", cnd, a, b] =>
    let p ← toProp c vars cnd fuel
    return mkApp5 (mkConst ``ite [1]) (mkSort 0) p (← decInst p) (← toProp c vars a fuel)
      (← toProp c vars b fuel)
  | .list (.atom op :: args@(_ :: _ :: _)) =>
    if op == "=" || op == "distinct" || op == "<=" || op == "<" || op == ">=" || op == ">" then
      -- the type of the arguments: from one that determines it
      let mut ty? : Option Expr := none
      for a in args do
        if let some e ← tryCatchThe String (some <$> toAny c vars a fuel) (fun _ => pure none) then
          ty? := some (← inferType e)
          break
      let some ty := ty? | throwThe String s!"not representable: {s}"
      -- (`x = 0` rather than the solver's `0 = x`)
      let args := match args with
        | [a, b@(.atom v)] => if op == "=" && vars.contains v && !(a matches .atom _ && vars.contains a.toString)
            then [b, a] else args
        | _ => args
      let es ← args.mapM (toVal c vars · ty fuel)
      let rel (x y : Expr) : MetaM Expr := do
        match op with
        | "=" | "distinct" =>
          let e ← if ty.isProp then pure (mkIff x y) else mkEq x y
          return if op == "=" then e else mkNot e
        | "<=" => mkAppM ``LE.le #[x, y]
        | "<" => mkAppM ``LT.lt #[x, y]
        | ">=" => mkAppM ``GE.ge #[x, y]
        | _ => mkAppM ``GT.gt #[x, y]
      let pairs := if op == "distinct" then
          (es.zipIdx.flatMap fun (x, i) => (es.drop (i + 1)).map (x, ·))
        else es.zip es.tail
      let ps ← pairs.mapM fun (x, y) => rel x y
      return ps.dropLast.foldr Lean.mkAnd ps.getLast!
    let e ← toAny c vars s fuel
    boolProp e
  | _ =>
    let e ← toAny c vars s fuel
    boolProp e
where
  boolProp (e : Expr) : M Expr := do
    let ty ← whnfR (← inferType e)
    if ty.isProp then return e
    if ty.isConstOf ``Bool then return ← mkEq e (mkConst ``Bool.true)
    throwThe String s!"not a formula: {s}"
end

/-! ## Checking in Lean -/

/-- The verdict of the check. -/
inductive Verdict where
  /-- the values falsify the goal: checked by the kernel, or by native evaluation -/
  | confirmed (native : Bool)
  /-- the values do not falsify the goal in Lean: hypothesis `h` fails (`some h`), or the goal
  holds (`none`) -/
  | refuted (hyp : Option Name)
  /-- not checked, why -/
  | unchecked (why : MessageData)

/-- How evaluating `decide p` ended. -/
inductive Eval where
  | value (b : Bool)
  /-- the evaluation did not give `true` or `false` (why) -/
  | stuck (why : MessageData)

/-- The kernel's value of `decide p` (`inst : Decidable p`, `p` closed): the theorems
`decide p = true := rfl` and `decide p = false := rfl` are type-checked by the kernel
(`Environment.addDeclCore`), and the resulting environment is discarded. The cancellation token of
the context interrupts the kernel (then the interrupt is thrown). -/
def kernelEval (p inst : Expr) : MetaM Eval := do
  let env ← getEnv
  let lvls := (collectLevelParams {} p).params.toList
  let d := mkApp2 (mkConst ``Decidable.decide) p inst
  let base := (env.asyncPrefix?.getD .anonymous) ++ `_smgmt_counterexample_check
  let mut name := base
  let mut i := 0
  while env.contains name do
    i := i + 1
    name := base.appendIndexAfter i
  let tk? := (← readThe Core.Context).cancelTk?
  let maxRec := maxRecDepth.get (← getOptions)
  let maxRec : USize := if maxRec < USize.size then maxRec.toUSize else 0
  for b in [true, false] do
    let bv := mkConst (if b then ``Bool.true else ``Bool.false)
    let decl := Declaration.thmDecl {
      name, levelParams := lvls
      type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) d bv
      value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) bv }
    match env.addDeclCore 0 maxRec decl tk? with
    | .ok _ => return .value b
    | .error .interrupted => Core.checkInterrupted; throwInterruptException
    | .error (.deepRecursion) => return .stuck m!"maximum recursion depth (`maxRecDepth`)"
    | .error _ => pure ()
  return .stuck m!"the kernel could not reduce `decide` to `true` or `false` (an opaque or \
    noncomputable definition, a classical `Decidable` instance, or well-founded recursion?)"

/-- The value of `decide p` (`inst : Decidable p`, `p` closed) by compiling and running it, as
`decide +native` does, but without its axiom; nothing is added to the environment (and the
declaration name generator is restored). Cannot be interrupted. -/
private def nativeEvalCore (d : Expr) : MetaM Eval := withoutModifyingEnv do
  let n ← mkAuxDeclName `_smgmt_counterexample_native
  let decl := Declaration.defnDecl {
    name := n, levelParams := [], type := mkConst ``Bool, value := d,
    hints := .abbrev, safety := .safe }
  modifyEnv (markMeta · n)
  try
    -- (as `nativeEqTrue`: no asynchronous or postponed compilation, so that its errors are caught)
    withOptions (fun o => ((o.setBool `Elab.async false).setBool `compiler.postponeCompile false).setBool
        `compiler.relaxedMetaCheck true) do
      addAndCompile decl
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return .stuck m!"cannot compile it: {ex.toMessageData}"
  try
    return .value (← unsafe evalConst Bool n)
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return .stuck m!"cannot evaluate it: {ex.toMessageData}"

def nativeEval (p inst : Expr) : MetaM Eval := do
  unless (collectLevelParams {} p).params.isEmpty do
    return .stuck m!"universe-polymorphic statement"
  let ng ← getDeclNGen
  try nativeEvalCore (mkApp2 (mkConst ``Decidable.decide) p inst)
  finally setDeclNGen ng

/-- Does `e` quantify over values (a `∀` over a non-proposition, or an `∃`)? Its domain. -/
partial def valueQuantDomain? (e : Expr) : MetaM (Option Expr) := do
  let r ← IO.mkRef (none : Option Expr)
  let rec go (e : Expr) : MetaM Unit := do
    if (← r.get).isSome then return
    match e with
    | .forallE n d b bi =>
      if !(← isProp d) then
        r.set (some d)
        return
      go d
      withLocalDecl n bi d fun x => go (b.instantiate1 x)
    | .app .. =>
      if e.isAppOfArity ``Exists 2 then
        r.set (some e.appFn!.appArg!)
        return
      for a in e.getAppArgs do go a
    | .lam n d b bi => withLocalDecl n bi d fun x => go (b.instantiate1 x)
    | .mdata _ b => go b
    | _ => pure ()
  go e
  r.get

/-- Why `decide p` may not evaluate: a constant of `p` without a definition (an `opaque`, an
axiom: an uninterpreted function without a value in Lean), or a classical choice. -/
def blame (p : Expr) : MetaM (Option MessageData) := do
  let env ← getEnv
  let cs := p.getUsedConstants
  for c in cs do
    match env.find? c with
    | some (.opaqueInfo _) => return some m!"`{.ofConstName c}` is opaque (no definition to evaluate)"
    | some (.axiomInfo _) =>
      unless [``Classical.choice, ``propext, ``Quot.sound].contains c do
        return some m!"`{.ofConstName c}` is an axiom (no definition to evaluate)"
    | _ => pure ()
  if cs.contains ``Classical.choice || cs.contains ``Classical.propDecidable then
    return some m!"it uses classical choice"
  return none

/-- The hypothesis that `preprocess` (`hneg`) or `normalizeGoal` (`hng`) made of the negated goal. -/
def isNegGoal (n : Name) : Bool := n == `hneg || n == `hng

/-- A hypothesis' name as the goal display shows it: `a✝` for an inaccessible one (introduced by
the preprocessing: `a._@._internal…`). -/
def hypName (n : Name) : String :=
  if n.hasMacroScopes then s!"{n.eraseMacroScopes}✝" else n.toString

/-- What a part is: `hypothesis `h``, or `the goal`. -/
def partName (n? : Option Name) : MessageData := match n? with
  | some n => if isNegGoal n then m!"the goal" else m!"hypothesis `{hypName n}`"
  | none => m!"the goal"

/-- Check by `decide` that the closed propositions `parts` (the instantiated hypotheses, by name,
and the negated goal, `none`) all hold, by the kernel or natively; if not, which one fails. -/
def decideParts (parts : Array (Option Name × Expr)) (native : Bool) : MetaM Verdict := do
  let what := partName
  let eval (p i : Expr) : MetaM Eval := if native then nativeEval p i else kernelEval p i
  -- decidability
  let mut insts := #[]
  let mut undecidable : Option MessageData := none
  for (n?, p) in parts do
    match ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none) with
    | some i => insts := insts.push (some i)
    | none =>
      insts := insts.push none
      if undecidable.isNone then
        undecidable := some (← match ← valueQuantDomain? p with
          | some d => pure m!"{what n?} has a quantifier over `{d}` (no `Decidable` instance)"
          | none => pure m!"{what n?} is not decidable (no `Decidable` instance)")
  if let some why := undecidable then
    -- (a decidable part that fails: not a counterexample)
    for (n?, p) in parts, i? in insts do
      let some i := i? | continue
      if let .value false ← eval p i then return .refuted n?
    return .unchecked why
  let insts' := insts.filterMap id
  let some (_, last) := parts.back? | return .confirmed native
  let all := (parts.pop.foldr (fun (_, p) acc => Lean.mkAnd p acc) last)
  let some allInst ← (try synthInstance? (mkApp (mkConst ``Decidable) all) catch _ => pure none)
    | return .unchecked m!"no `Decidable` instance"
  match ← eval all allInst with
  | .value true => return .confirmed native
  | r =>
    -- which part fails (or cannot be evaluated)
    let mut stuck : Option MessageData := none
    for (n?, p) in parts, i in insts' do
      match ← eval p i with
      | .value true => pure ()
      | .value false =>
        -- (the last part is the negated goal)
        return .refuted n?
      | .stuck why =>
        if stuck.isNone then
          stuck := some (← match ← blame p with
            | some b => pure m!"{what n?} cannot be evaluated: {b}"
            | none => pure m!"{what n?}: {why}")
    match r, stuck with
    | _, some why => return .unchecked why
    | .stuck why, none => return .unchecked why
    | _, none => return .unchecked m!"inconsistent evaluation"

/-- The tactics that may prove a check statement that `decide` does not decide, in order. -/
def proofTactics : List String := ["grind", "smgmt"]

/-- The axioms a kernel-checked proof of a check statement may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Prove the closed proposition `p` with the tactic `tac` (`proofTactics`) and let the kernel
type-check the proof against `p` (`Environment.addDeclCore`, as `kernelEval`); the proof may use
only the standard axioms (`allowedAxioms`: no `sorryAx`, no `Lean.ofReduceBool`). Everything the
tactic did — auxiliary declarations, which `Elab.async false` makes it check synchronously,
messages, metavariables — is discarded. `smgmt` runs without counterexamples (no recursion),
without trust, without dumping, with cvc5 and its default options, within `limitMs`. -/
def proveByTactic (p : Expr) (tac : String) (limitMs : Nat) : MetaM Bool := do
  let saved ← saveState
  try
    tryCatchRuntimeEx (do
      let env0 ← getEnv
      let .ok stx := Parser.runParserCategory env0 `tactic tac | return false
      let opts (o : Options) : Options :=
        let o := (o.setBool `Elab.async false).setBool `debug.skipKernelTC false
        let o := (smt.counterexample.set o false).setBool `smt.trust false
        let o := smt.counterexampleUnknownTimeout.set o 0
        let o := o.set `smt.dump ""
        -- (cvc5, whose proof certificates `smgmt` replays: z3's answers go through instances,
        -- whose replay can fail where cvc5's certificate does not; the user's choice of solver
        -- is for the goal, not for these closed statements)
        let o := (o.set `smt.solver "cvc5").erase `smt.solverArgs
        -- (`smgmt`'s own limits: the share of the attempt; `withDeadline` enforces it)
        let secs := max 1 ((limitMs + 999) / 1000)
        (o.set `smt.timeout secs).set `smt.budget secs
      -- (in the empty context: the statement is closed, and the tactics must not use the
      -- goal's hypotheses)
      withOptions opts <| withLCtx {} {} do
        let g ← mkFreshExprMVar p
        let rest ← Elab.Term.TermElabM.run' <| Elab.Tactic.run g.mvarId! <|
          Elab.withEnableInfoTree false (Elab.Tactic.evalTactic stx)
        unless rest.isEmpty do return false
        let pf ← instantiateMVars g
        if pf.hasMVar || pf.hasSorry then return false
        let env ← getEnv
        let lvls := (collectLevelParams (collectLevelParams {} p) pf).params.toList
        let base := (env.asyncPrefix?.getD .anonymous) ++ `_smgmt_counterexample_proof
        let mut name := base
        let mut i := 0
        while env.contains name do
          i := i + 1
          name := base.appendIndexAfter i
        let maxRec := maxRecDepth.get (← getOptions)
        let maxRec : USize := if maxRec < USize.size then maxRec.toUSize else 0
        let decl := Declaration.thmDecl { name, levelParams := lvls, type := p, value := pf }
        match env.addDeclCore 0 maxRec decl (← readThe Core.Context).cancelTk? with
        | .ok env' =>
          let axs ← withoutModifyingEnv do
            setEnv env'
            collectAxioms name
          if let some a := axs.find? (!allowedAxioms.contains ·) then
            trace[smgmt.counterexample] "`{tac}`: the proof uses the axiom `{a}`"
            return false
          return true
        | .error .interrupted => Core.checkInterrupted; throwInterruptException
        | .error e =>
          trace[smgmt.counterexample] "`{tac}`: the kernel rejects the proof: {e.toMessageData {}}"
          return false)
      fun ex => do
        if ex.isInterrupt then throw ex
        trace[smgmt.counterexample] "`{tac}` failed: {ex.toMessageData}"
        return false
  finally saved.restore

/-- The verdict on `parts` when `decide` does not decide it: their conjunction, or the negation
of a part (a failing hypothesis, the goal holding), proved by kernel-checked tactics
(`proveByTactic`) before `deadline`. Each tactic in turn on each statement; an attempt gets an
equal share of the time left for the attempts left (`smgmt` can answer `unknown` only at its time
limit on the true statement, after a `sat` model of the false one). -/
def proveParts (parts : Array (Option Name × Expr)) (deadline : Nat) : MetaM (Option Verdict) := do
  let some (_, last) := parts.back? | return none
  let all := (parts.pop.foldr (fun (_, p) acc => Lean.mkAnd p acc) last)
  -- (`none`: the conjunction; `some n?`: the negation of the part `n?`)
  let stmts : Array (Option (Option Name) × Expr) := #[(none, all)] ++ parts.map fun (n?, p) =>
    (some n?, if p.isAppOfArity ``Not 1 then p.appArg! else mkNot p)
  let mut left := proofTactics.length * stmts.size
  for tac in proofTactics do
    for (what, p) in stmts do
      let now ← IO.monoMsNow
      if now + 50 ≥ deadline then return none
      let share := (deadline - now) / left
      left := left - 1
      let ok ← withDeadline (now + share) (proveByTactic p tac share)
      match ok, what with
      | some true, none =>
        trace[smgmt.counterexample] "counterexample confirmed: `{tac}` proved the check statement"
        return some (.confirmed false)
      | some true, some n? =>
        trace[smgmt.counterexample] "not a counterexample: `{tac}` proved that {partName n?} fails"
        return some (.refuted n?)
      | none, _ => trace[smgmt.counterexample] "`{tac}`: time limit ({share} ms)"
      | some false, _ => pure ()
  return none

/-- Check that the closed propositions `parts` (the instantiated hypotheses, by name, and the
negated goal, `none`) all hold, by `decide` (`decideParts`) or, if it does not decide them, by
kernel-checked proofs (`proveParts`, until `deadline`); if not, which one fails. -/
def check (parts : Array (Option Name × Expr)) (native : Bool) (deadline : Nat) : MetaM Verdict := do
  let v ← decideParts parts native
  let .unchecked why := v | return v
  if let some v ← proveParts parts deadline then return v
  return .unchecked why

/-! ## The counterexample -/

/-- What to ask the solver: the values of the goal's variables (0-ary symbols), of closed
0-ary symbols of abstract sorts (constructors: they name the elements), and of the uninterpreted
terms of the goal; the local functions' models come from `(get-model)`. -/
structure Plan where
  terms : Array SExpr := #[]
  /-- local variable ↦ index in `terms` -/
  consts : Std.HashMap FVarId Nat := {}
  /-- closed terms of abstract sorts, by index in `terms` -/
  reps : Array (Nat × Expr) := #[]
  /-- the uninterpreted terms of the goal, by index in `terms` -/
  shown : Array (Nat × Expr) := #[]
  /-- the local functions (first-order symbols) -/
  fns : Std.HashMap FVarId FunSym := {}
  /-- terms of datatype sorts in the `axioms` encoding whose constructor index and selectors
  are asked for too (with their sort): the variables, their fields, down to `maxShapeDepth` -/
  shapeQs : Array (SExpr × String) := #[]

/-- The depth down to which the fields of datatype values are asked for (`Plan.shapeQs`). -/
def maxShapeDepth : Nat := 8

/-- At most this many terms are asked for to get datatype values (`Plan.shapeQs`). -/
def maxShapeTerms : Nat := 256

/-- At most this many uninterpreted terms of the goal are shown. -/
def maxShown : Nat := 8

/-- At most this many values of variables are shown. -/
def maxValuesShown : Nat := 40

/-- The query (`Plan`) for goal `g` and the problem `st`. -/
def plan (g : MVarId) (st : TransState) : MetaM Plan := g.withContext do
  let lctx ← getLCtx
  let mut abstractSorts : Std.HashSet String := {}
  let mut symSort : Std.HashMap String SExpr := {}
  for d in st.decls do
    match d with
    | .list [.atom "declare-sort", .atom s, _] => abstractSorts := abstractSorts.insert s
    | .list [.atom "declare-fun", .atom n, .list [], s] => symSort := symSort.insert n s
    | _ => pure ()
  let isAbstract (n : String) : Bool := match symSort[n]? with
    | some (.atom s) => abstractSorts.contains s
    | _ => false
  let mut p : Plan := {}
  -- (sorted by name: the same query for the same problem)
  for (nm, e) in st.symConsts.toArray.qsort (·.1 < ·.1) do
    if let .fvar id := e then
      if (lctx.find? id).any (!·.isImplementationDetail) then
        p := { p with consts := p.consts.insert id p.terms.size, terms := p.terms.push (.atom nm) }
    else if !e.hasFVar && !e.hasMVar && isAbstract nm then
      p := { p with reps := p.reps.push (p.terms.size, e), terms := p.terms.push (.atom nm) }
  for (nm, f) in st.symFuns.toArray.qsort (·.1 < ·.1) do
    if f.arity == 0 then
      if !f.key.hasFVar && !f.key.hasMVar && isAbstract nm then
        p := { p with reps := p.reps.push (p.terms.size, f.key), terms := p.terms.push (.atom nm) }
    else if f.proofMask.isEmpty then
      -- a local function, first-order (all its value arguments)
      let ok ← lambdaTelescope f.key fun xs body => do
        let .fvar id := body.getAppFn | return none
        unless body.getAppNumArgs == xs.size && xs.size == f.arity do return none
        unless (lctx.find? id).any (!·.isImplementationDetail) do return none
        if (← whnfR (← inferType body)).isForall then return none
        return some id
      if let some id := ok then p := { p with fns := p.fns.insert id f }
  -- the uninterpreted terms of the hypotheses and the goal (not local functions, not
  -- constructors), in order of occurrence
  let mut seen : Std.HashSet SExpr := {}
  let mut props := #[]
  for d in lctx do
    if d.isImplementationDetail || d.isLet then continue
    if ← isProp d.type then props := props.push (← instantiateMVars d.type)
  props := props.push (← instantiateMVars (← g.getType))
  for t in props do
    let subs ← IO.mkRef (#[] : Array Expr)
    t.forEach fun e => do
      if e.hasLooseBVars then return
      if let some s := st.termCache[e]? then
        if let .list (.atom f :: _) := s then
          if let some fs := st.symFuns[f]? then
            if !fs.key.hasFVar then
              subs.modify (·.push e)
    for e in ← subs.get do
      if p.shown.size ≥ maxShown then break
      let some s := st.termCache[e]? | continue
      if seen.contains s then continue
      if e.getAppFn.isConstOf ``Nat.cast then continue
      if let .const c _ := e.getAppFn then
        if (← getEnv).isConstructor c then continue
      let ty ← inferType e
      if (← isProp ty) || ty.isProp || (← whnfR ty).isSort then continue
      if ← isProp e then continue
      seen := seen.insert s
      p := { p with shown := p.shown.push (p.terms.size, e), terms := p.terms.push s }
  -- the values of datatype sorts in the `axioms` encoding (abstract sorts): their constructor
  -- index and fields, breadth-first from the variables
  unless st.dtCtorSels.isEmpty do
    let mut funSort : Std.HashMap String String := {}
    for d in st.decls do
      if let .list [.atom "declare-fun", .atom n, .list [_], .atom r] := d then
        funSort := funSort.insert n r
    let mut queue : Array (SExpr × String × Nat) := #[]
    for (nm, e) in st.symConsts.toArray.qsort (·.1 < ·.1) do
      if let .fvar id := e then
        if p.consts.contains id then
          if let some (.atom srt) := symSort[nm]? then
            if st.dtCtorSels.contains srt then queue := queue.push (.atom nm, srt, 0)
    let mut i := 0
    let mut asked : Std.HashSet SExpr := p.terms.foldl (·.insert ·) {}
    while h : i < queue.size do
      let (t, srt, d) := queue[i]
      i := i + 1
      if asked.size ≥ maxShapeTerms then break
      let some idx := st.ctorIdxSyms[srt]? | continue
      let some ctors := st.dtCtorSels[srt]? | continue
      let mut ts := #[t, .list [.atom idx, t]]
      for (_, sels) in ctors do
        for sel in sels do
          let st' := SExpr.list [.atom sel, t]
          ts := ts.push st'
          if let some fs := funSort[sel]? then
            if st.dtCtorSels.contains fs && d + 1 < maxShapeDepth then
              queue := queue.push (st', fs, d + 1)
      for x in ts do
        unless asked.contains x do
          asked := asked.insert x
          p := { p with terms := p.terms.push x }
      p := { p with shapeQs := p.shapeQs.push (t, srt) }
  return p

/-- Run `x`, turning errors (not interrupts) into `.error`. -/
def runM (x : M Expr) : MetaM (Except String Expr) := do
  try x.run
  catch ex =>
    if ex.isInterrupt || ex.isRuntime then throw ex
    return .error (← ex.toMessageData.toString)

/-- A time limit for messages: `5 s`, `500 ms`. -/
def msStr (ms : Nat) : String :=
  if ms % 1000 == 0 then s!"{ms / 1000} s" else s!"{ms} ms"

/-- A local function's value `fun x y => body`. -/
def fnValue (c : VCtx) (f : FunSym) (ps : Array String) (body : SExpr) : M Expr := do
  let doms ← lambdaTelescope f.key fun xs _ => (xs.mapM inferType : MetaM _)
  unless doms.size == ps.size do throwThe String "arity"
  let names := if doms.size ≤ 3 then #[`x, `y, `z] else
    (Array.range doms.size).map fun i => Name.mkSimple s!"x{subscript (i + 1)}"
  let decls := doms.zipIdx.map fun (d, i) => (names[i]!, fun (_ : Array Expr) => pure d)
  withLocalDeclsD decls fun xs => do
    let resTy ← inferType (mkAppN f.key xs).headBeta
    let vars := (ps.zip xs).foldl (fun m (p, x) => m.insert p x) {}
    let v ← toVal c vars body resTy
    mkLambdaFVars xs v

/-- Substitute the values `vals` for the locals of the goal (target `target`; the elements `es`
are locals of the context), and check the instantiated hypotheses and negated goal (`check`). -/
def validate (target : Expr) (vals : Array (FVarId × Except String Expr × SExpr))
    (es : Array (SExpr × FVarId × Name × Expr)) (native : Bool) (deadline : Nat)
    (extra : Array (Expr × Expr) := #[]) : MetaM Verdict := do
  let lctx ← getLCtx
  let mut xs : Array Expr := extra.map (·.1)
  let mut vs : Array Expr := extra.map (·.2)
  let mut issues : Std.HashMap FVarId String := {}
  for (id, v, _) in vals do
    match v with
    | .ok e => xs := xs.push (mkFVar id); vs := vs.push e
    | .error why => issues := issues.insert id why
  let subst (xs vs : Array Expr) (e : Expr) : MetaM Expr := do
    let mut e ← instantiateMVars e
    -- (a value can mention another local: a function value through another one)
    for _ in [0:3] do
      let e' := e.replaceFVars xs vs
      if e' == e then break
      e := e'
    e ← Core.betaReduce e
    -- (an `if` of a function value over an abstract type, now `Fin n`: a decidable condition)
    Meta.transform e (post := fun e => do
      if e.isAppOfArity ``ite 5 && (e.getArg! 2).isAppOf ``Classical.propDecidable then
        let c := e.getArg! 1
        unless c.hasLooseBVars do
          if let some i ← (try synthInstance? (mkApp (mkConst ``Decidable) c) catch _ => pure none) then
            let as := e.getAppArgs
            return .done (mkAppN e.getAppFn (as.set! 2 i))
      return .done e)
  -- the parts: the hypotheses and the negated goal
  let mut parts : Array (Option Name × Expr) := #[]
  let mut locals : Array LocalDecl := #[]
  for d in lctx do
    if d.isImplementationDetail || d.isLet then continue
    if es.any (·.2.1 == d.fvarId) then continue
    if ← isProp d.type then parts := parts.push (some d.userName, ← subst xs vs d.type)
    else locals := locals.push d
  parts := parts.push (none, mkNot (← subst xs vs target))
  -- instance arguments of closed types: synthesised
  for d in locals do
    if !d.binderInfo.isInstImplicit || xs.contains d.toExpr then continue
    let ty ← subst xs vs d.type
    if ty.hasFVar || ty.hasMVar then continue
    if let some i ← (try synthInstance? ty catch _ => pure none) then
      parts := parts.map fun (n, p) => (n, p.replaceFVar d.toExpr i)
      xs := xs.push d.toExpr; vs := vs.push i
  -- what is left open
  let allParts := parts.map (·.2)
  let occurs (id : FVarId) : Bool := allParts.any (·.containsFVar id)
  for d in locals do
    unless occurs d.fvarId do continue
    let ty ← whnfR d.type
    if ty.isSort then return .unchecked m!"`{d.toExpr}` is an abstract type"
    if let some why := issues[d.fvarId]? then
      if why == "irrational" then return .unchecked m!"irrational value of `{d.toExpr}`"
      if ty.isForall then
        return .unchecked m!"the function `{d.toExpr}` has no value in Lean ({why})"
      return .unchecked m!"the value of `{d.toExpr}` is not representable in Lean ({why})"
    if ty.isForall then
      return .unchecked m!"the function `{d.toExpr}` is uninterpreted (no value)"
    return .unchecked m!"no value for `{d.toExpr}`"
  for (_, id, _, ty) in es do
    if occurs id then return .unchecked m!"value of an abstract type `{ty}`"
  if allParts.any (·.hasFVar) then return .unchecked m!"a local without a value"
  if allParts.any (·.hasMVar) then return .unchecked m!"metavariables"
  for p in allParts do
    try Meta.check p
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      return .unchecked m!"the values do not type-check: {ex.toMessageData}"
  check parts native deadline

/-- The constructors and fields of the elements of datatype sorts that the model gives
(`Plan.shapeQs`). -/
def shapes (p : Plan) (model : Model) (st : TransState) : Std.HashMap SExpr (String × Array SExpr) := Id.run do
  if p.shapeQs.isEmpty then return {}
  let valueOf : Std.HashMap SExpr SExpr :=
    (p.terms.zip model.values).foldl (fun m (t, v) => m.insert t v) {}
  let mut out : Std.HashMap SExpr (String × Array SExpr) := {}
  for (t, srt) in p.shapeQs do
    let some v := valueOf[t]? | continue
    unless isElem v do continue
    if out.contains v then continue
    let some idx := st.ctorIdxSyms[srt]? | continue
    let some k := (valueOf[SExpr.list [.atom idx, t]]?).bind (·.intLit?) | continue
    if k < 0 then continue
    let some (ctor, sels) := (st.dtCtorSels[srt]?).bind (·[k.toNat]?) | continue
    let fields := sels.filterMap fun sel => valueOf[SExpr.list [.atom sel, t]]?
    unless fields.size == sels.size do continue
    out := out.insert v (ctor, fields)
  return out

/-- A finite type of `n` elements in `Sort l` (the type of a local `α : Sort l`), and its `i`-th
element: `Fin n` in `Type`, `ULift.{u} (Fin n)` in `Type u`, `PUnit.{u}` in `Sort u` if `n = 1`
(`Sort u` may be `Prop`: no type of two elements). -/
def standIn (l : Level) (n : Nat) : MetaM (Option (Expr × (Nat → MetaM Expr))) := do
  let fin := mkApp (mkConst ``Fin) (mkNatLit n)
  match l.normalize with
  | .succ .zero => return some (fin, fun i => mkNumeral fin i)
  | .succ l' =>
    return some (mkApp (mkConst ``ULift [l', .zero]) fin,
      fun i => return mkApp2 (mkConst ``ULift.up [l', .zero]) fin (← mkNumeral fin i))
  | l' =>
    if n == 1 then return some (mkConst ``PUnit [l'], fun _ => pure (mkConst ``PUnit.unit [l']))
    return none

/-- The message: the values of the goal's variables (`p`, `model`), checked (`validate`) within
`timeoutMs`. -/
def report (g : MVarId) (st : TransState) (p : Plan) (model : Model) (timeoutMs : Nat)
    (native : Bool) : MetaM (Verdict × MessageData) := g.withContext do
  let env ← getEnv
  let isCtor (e : Expr) : Bool := match e.getAppFn with
    | .const c _ => env.isConstructor c
    | _ => false
  -- elements named by closed terms of the problem (constructors first)
  let mut reps : Std.HashMap SExpr Expr := {}
  for (i, e) in p.reps do
    let some v := model.values[i]? | continue
    match reps[v]? with
    | some old => if !isCtor old && isCtor e then reps := reps.insert v e
    | none => reps := reps.insert v e
  -- the other elements, as locals named after their type (`a₀` for `α`), in order of occurrence
  let mut found : Array SExpr := #[]
  for d in ← getLCtx do
    if let some i := p.consts[d.fvarId]? then
      if let some v := model.values[i]? then found := collectElems v found
  for d in ← getLCtx do
    if let some f := p.fns[d.fvarId]? then
      if let some (_, body) := model.defs[f.name]? then found := collectElems body found
  for (i, _) in p.shown do
    if let some v := model.values[i]? then found := collectElems v found
  -- (the fields of datatype values, breadth-first: the elements whose fields are not known stay
  -- abstract)
  let shp := shapes p model st
  for (_, fs) in shp.values do
    for f in fs do found := collectElems f found
  let mut sortTy : Std.HashMap SExpr Expr := {}
  for (ty, srt) in st.sorts.toList do
    unless sortTy.contains srt do sortTy := sortTy.insert srt ty
  let mut es : Array (SExpr × FVarId × Name × Expr) := #[]
  let mut count : Std.HashMap String Nat := {}
  for e in found do
    if reps.contains e then continue
    let some ty := (elemSort? e).bind (sortTy[·]?) | continue
    let l ← elemLetter ty
    let k := count.getD l 0
    count := count.insert l (k + 1)
    es := es.push (e, ← mkFreshFVarId, Name.mkSimple s!"{l}{subscript k}", ty)
  let lctx := es.foldl (fun l (_, id, n, ty) => l.mkLocalDecl id n ty) (← getLCtx)
  withLCtx lctx (← getLocalInstances) do
  let c : VCtx := { st, defs := model.defs, reps, shapes := shp,
                    elems := es.foldl (fun m (e, id, _, _) => m.insert e (mkFVar id)) {} }
  -- the values of the locals, in the order of the context
  let mut vals : Array (FVarId × Except String Expr × SExpr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    if let some i := p.consts[d.fvarId]? then
      let some s := model.values[i]? | continue
      vals := vals.push (d.fvarId, ← runM (toVal c {} s d.type), s)
    else if let some f := p.fns[d.fvarId]? then
      match model.defs[f.name]? with
      | none => vals := vals.push (d.fvarId, .error "no value", .atom "?")
      | some (ps, body) =>
        let raw := SExpr.list [.atom "lambda", .list (ps.toList.map .atom), body]
        vals := vals.push (d.fvarId, ← runM (fnValue c f ps body), raw)
  -- the solver's values of the uninterpreted terms of the goal (not those that are abstract
  -- elements: nothing to see)
  let mut shown : Array (Expr × Except String Expr × SExpr) := #[]
  for (i, e) in p.shown do
    let some s := model.values[i]? | continue
    if c.elems.contains s then continue
    let ty ← inferType e
    shown := shown.push (e, ← runM (toVal c {} s ty), s)
  -- (only the elements that are shown)
  let used (id : FVarId) : Bool :=
    vals.any (fun (_, v, _) => match v with | .ok e => e.containsFVar id | _ => false) ||
    shown.any (fun (_, v, _) => match v with | .ok e => e.containsFVar id | _ => false)
  let es := es.filter fun (_, id, _, _) => used id
  let target ← g.getType
  do
    -- the abstract types (locals `α : Type u`) whose elements occur: a finite stand-in for them
    -- (`standIn`) is a counterexample too, if the check confirms it (the goal is universally
    -- quantified over `α`)
    let mut finCand : Array (Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      let .sort l ← instantiateMVars d.type | continue
      let elts := es.filter (·.2.2.2 == d.toExpr)
      if elts.isEmpty then continue
      let some (finTy, elt) ← standIn l elts.size | continue
      finCand := finCand.push (d.toExpr, finTy)
      for (_, id, _, _) in elts, i in List.range elts.size do
        finCand := finCand.push (mkFVar id, ← elt i)
    let t0 ← IO.monoMsNow
    -- (the tactics' deadline: shortly before the check's own, so that their time limit is not
    -- the check's)
    let deadline := t0 + timeoutMs - min 100 (timeoutMs / 10)
    let (verdict, fin) ← match ← withDeadline (t0 + timeoutMs) (withIsolatedHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <| withoutModifyingEnv do
          -- (the `Decidable` instances of quantifiers over the stand-ins, `Smgmt/CexDefs.lean`:
          -- scoped, active only here)
          activateScoped `Smgmt.Cex
          let v ← validate target vals es native deadline
          if !(v matches .unchecked _) || finCand.isEmpty then return (v, #[])
          match ← validate target vals es native deadline (extra := finCand) with
          | v'@(.confirmed _) => return (v', finCand)
          | _ => return (v, #[])) with
      | some v => pure v
      | none => pure (.unchecked m!"time limit ({msStr timeoutMs}, `smt.counterexampleTimeout`)", #[])
    -- (`ULift.up 0` rather than `{ down := 0 }`)
    let showVal (e : Expr) : MetaM MessageData := do
      if (e.find? (·.isConstOf ``ULift.up)).isSome then
        withOptions (pp.structureInstances.set · false) (addMessageContext m!"{e}")
      else pure m!"{e}"
    let line (x : MessageData) (v : Except String Expr) (s : SExpr) : MetaM MessageData := do
      match v with
      | .ok e => return m!"\n  {x} := {← showVal (e.replaceFVars (fin.map (·.1)) (fin.map (·.2)))}"
      | .error _ => return m!"\n  {x} := {s}"
    let mut body : MessageData := m!""
    let mut nVals := 0
    for d in ← getLCtx do
      if d.type.isSort then
        if let some (_, t) := fin.find? (·.1 == d.toExpr) then
          body := body ++ m!"\n  {d.toExpr} := {t}"
      if let some (_, v, s) := vals.find? (·.1 == d.fvarId) then
        nVals := nVals + 1
        if nVals ≤ maxValuesShown then body := body ++ (← line d.toExpr v s)
    if nVals > maxValuesShown then body := body ++ m!"\n  … ({nVals - maxValuesShown} more)"
    let es := es.filter fun (_, id, _, _) => !fin.any (·.1 == mkFVar id)
    unless es.isEmpty do
      let mut byTy : Array (Expr × Array Name) := #[]
      for (_, _, n, ty) in es do
        match byTy.findIdx? (·.1 == ty) with
        | some j => byTy := byTy.modify j fun (t, ns) => (t, ns.push n)
        | none => byTy := byTy.push (ty, #[n])
      for (ty, ns) in byTy do
        let names := ", ".intercalate (ns.toList.map toString)
        let what := if ns.size == 1 then "an element" else "distinct elements"
        body := body ++ m!"\n  ({names}: {what} of `{ty}`)"
    let assumed : MessageData := if shown.isEmpty then m!"" else
      shown.foldl (fun acc (e, v, s) => acc ++ (match v with
        | .ok x => m!"\n  {e} = {x}"
        | .error _ => m!"\n  {e} = {s}")) m!"\nthe solver assumed"
    let msg := match verdict with
      | .confirmed false => m!"smt: the goal is false: kernel-checked counterexample{body}"
      | .confirmed true =>
        m!"smt: the goal is false: counterexample checked by native evaluation (trusts the \
          compiler){body}"
      | .unchecked why => m!"smt: the solver found a counterexample, not checked: {why}{body}{assumed}"
      | .refuted h? =>
        let what := match h? with
          | some h => if isNegGoal h then m!"the goal holds at" else m!"hypothesis `{hypName h}` fails at"
          | none => m!"the goal holds at"
        m!"smt: the solver's model is not a counterexample in Lean: {what}{body}{assumed}\n\
          hint: the solver did not know a fact that holds in Lean (a lemma, a definition to \
          unfold, or a detail of the encoding): give it more facts, e.g. `smt [lemma]`"
    return (verdict, ← addMessageContext msg)

/-- Does the problem have abstract sorts for inductive types (`List Int` without
`smt.datatypesLibrary`, a user inductive in the `axioms` encoding), whose values an SMT-LIB
datatype encoding of the same goal would give as constructor terms? -/
def hasAbstractInductive (st : TransState) : MetaM Bool := do
  let mut declared : Std.HashSet SExpr := {}
  for d in st.decls do
    if let .list [.atom "declare-sort", s, _] := d then declared := declared.insert s
  for (ty, srt) in st.sorts.toList do
    unless declared.contains srt do continue
    let .const I _ := (← whnfR ty).getAppFn | continue
    let some (.inductInfo iv) := (← getEnv).find? I | continue
    if iv.numIndices != 0 || iv.isNested || iv.ctors.isEmpty then continue
    if (← isClass? ty).isSome then continue
    -- (an enumeration gets the `axioms` encoding in both: its elements are named anyway)
    let enum ← iv.ctors.allM fun c => return constArityOf (← getConstInfo c).type == iv.numParams
    if enum then continue
    return true
  return false
where
  constArityOf : Expr → Nat
    | .forallE _ _ b _ => constArityOf b + 1
    | _ => 0

end Cex

/-- The counterexample message for goal `g` after the solver's final `sat` on the problem `st`:
`render terms` is the model query asking for the values of `terms`, `run script` runs it. With
the message, the verdict of the check (`none`: no model). `accept`: the answers with a model
(`sat`; also `unknown` for a candidate model, `smt.counterexampleUnknownTimeout`). -/
def counterexampleMessage (g : MVarId) (st : TransState) (render : Array SExpr → String)
    (run : String → MetaM SolverResult) (accept : String → Bool := (· == "sat")) :
    MetaM (Option Cex.Verdict × MessageData) := do
  let opts ← getOptions
  let noModel (why : MessageData) : Option Cex.Verdict × MessageData :=
    (none, m!"smt: solver returned `sat` (the goal may be false, or more lemmas are needed); no \
      counterexample: {why}")
  let p ← Cex.plan g st
  let res ← run (render p.terms)
  if !accept res.status then
    return noModel m!"asked for a model, the solver answered `{res.status}`{if res.timedOut then " (time limit)" else ""}"
  let model ← match Cex.parseModel res.raw p.terms.size with
    | .ok m => pure m
    | .error e => return noModel m!"cannot read the model ({e})"
  if model.values.size != p.terms.size then
    return noModel m!"cannot read the model's values"
  let (v, msg) ← Cex.report g st p model (smt.counterexampleTimeout.get opts)
    (smt.counterexampleNative.get opts)
  return (some v, msg)

end Smgmt
