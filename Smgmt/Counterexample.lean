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

"Kernel-checked" is structural: the verdict is given only for a theorem whose type is the negation
of the goal as the user stated it, closed over all its locals, `¬ ∀ x₁ … xₙ, goal` (`Claim`;
`CexOrigin.statement`: the goal and its context at the tactic's entry, hypotheses and instance
arguments as binders, the locals whose value the problem has — `let`s, and `have`s of values
that are not proofs (`revealHaves`) — as `let`s with their values; the statement is built in that
one place, and the kernel checks the claim's proof against it), that the kernel has type-checked (in a discarded environment, as above): a hypothetical
proof of the goal is applied to a value of every local without one and to proofs of the
hypotheses at the values, and the goal is refuted there (`validate`). With native evaluation, the
proof of the decided parts is an axiom `decide P = true`, which the claim then uses. The values
are the model's for the locals that the preprocessed goal (`preprocess`, splits, normalisation)
has kept; its other locals (the witnesses of destructured `∃`-hypotheses, the binders of a split
goal's branches, skolem functions) are not the user's: their values do not make the claim, the
hypotheses and the goal of the user are checked at the values of the user's locals. A local that
the solver did not see (it occurs in no hypothesis and not in the goal: `i : Fin n` in
`(n : Nat) (i : Fin n) : n > 0`) still needs a value: one of its type, chosen so that the types
of the later locals have values too (`defaultValues`: `n := 1` for `(n : Nat) (i : Fin n) (x :
Nat) : x = 1`), shown marked "(not from the solver)"; or, if Lean proves its type empty at the
model's values (`Fin 0` at the model's `n := 0`), the model is not a counterexample — the
solver's sorts are never empty. A type empty only at chosen values is no verdict on the model:
the counterexample is then not checked.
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

/-- The parameter `x` of a function value (`funVal`) at the expected type `ty`: both `Bool` and
`Prop` are the SMT sort `Bool`, so a `Bool` parameter in a `Prop` position (the body of
`Q : Bool → Prop`, `fun x => x`) is `x = true`, and a `Prop` parameter in a `Bool` position is
`decide x`. -/
def atType (x ty : Expr) : MetaM Expr := do
  let xTy ← inferType x
  if xTy == ty then return x
  if ty.isProp then
    if (← whnfR xTy).isConstOf ``Bool then return ← mkEq x (mkConst ``Bool.true)
  else if xTy.isProp then
    if (← whnfR ty).isConstOf ``Bool then return mkApp2 (mkConst ``Decidable.decide) x (← decInst x)
  return x

mutual
/-- The Lean value of type `ty` for the solver's value `s`; `vars`: the parameters of a function
value. Throws why it is not representable. -/
partial def toVal (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (ty : Expr)
    (fuel : Nat := 32) : M Expr := do
  if let .atom a := s then
    if let some x := vars[a]? then return ← atType x ty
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
    -- a formula at `Bool` (cvc5 prints a `Bool`-valued function's body with connectives,
    -- `(lambda ((x Bool)) (not x))`; z3 with `ite`): `Bool`'s connectives, a relation as `decide`
    if let some e ← boolFormula c vars s ty fuel then return e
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

/-- The `Bool` (`ty`) for the solver's formula `s` whose head is a connective (`not`, `and`,
`or`, `xor`, `=>`: `!`, `&&`, `||`, `xor`, `!a || b`) or a relation (`=`, `distinct`, `<=`, `<`,
`>=`, `>`: `decide` of the proposition, `toProp`); `none` for another head. -/
partial def boolFormula (c : VCtx) (vars : Std.HashMap String Expr) (s : SExpr) (ty : Expr)
    (fuel : Nat) : M (Option Expr) := do
  let .list (.atom op :: args@(a :: as)) := s | return none
  let sub (x : SExpr) : M Expr := toVal c vars x ty fuel
  let bin (f : Name) : M Expr := do
    let es ← args.mapM sub
    return es.tail.foldl (fun acc x => mkApp2 (mkConst f) acc x) es.head!
  match op with
  | "not" => if as.isEmpty then return some (mkApp (mkConst ``Bool.not) (← sub a)) else return none
  | "and" => return some (← bin ``Bool.and)
  | "or" => return some (← bin ``Bool.or)
  | "xor" => return some (← bin ``Bool.xor)
  | "=>" =>
    -- (right-associative: `(=> a b c)` is `a → (b → c)`)
    let es ← args.mapM sub
    return some (es.dropLast.foldr (fun x acc => mkApp2 (mkConst ``Bool.or) (mkApp (mkConst ``Bool.not) x) acc)
      es.getLast!)
  | "=" | "distinct" | "<=" | "<" | ">=" | ">" =>
    if as.isEmpty then return none
    let p ← toProp c vars s fuel
    return some (mkApp2 (mkConst ``Decidable.decide) p (← decInst p))
  | _ => return none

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
    -- a formula: a `Bool` (`toProp` turns it into a proposition where one is expected)
    if let some e ← boolFormula c vars s (mkConst ``Bool) fuel then return e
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
  | .list (.atom "=>" :: a :: as@(_ :: _)) =>
    -- (right-associative)
    let es ← (a :: as).mapM (toProp c vars · fuel)
    return ← es.dropLast.foldrM (fun x acc => mkArrow x acc) es.getLast!
  | .list (.atom "xor" :: a :: as@(_ :: _)) =>
    -- (left-associative: `(xor a b c)` is `(a xor b) xor c`)
    let es ← (a :: as).mapM (toProp c vars · fuel)
    return es.tail.foldl (fun acc x => mkNot (mkIff acc x)) es.head!
  | .list [.atom "ite", cnd, a, b] =>
    let p ← toProp c vars cnd fuel
    return mkApp5 (mkConst ``ite [1]) (mkSort 0) p (← decInst p) (← toProp c vars a fuel)
      (← toProp c vars b fuel)
  | .list (.atom op :: args@(_ :: _ :: _)) =>
    if op == "=" || op == "distinct" || op == "<=" || op == "<" || op == ">=" || op == ">" then
      -- the type of the arguments: from one that determines it (a formula last: `toAny` makes
      -- it a `Bool`, where another argument may say `Prop`)
      let isFormula (a : SExpr) : Bool := match a with
        | .list (.atom o :: _) => ["not", "and", "or", "xor", "=>", "=", "distinct", "<=", "<", ">=",
            ">"].contains o
        | _ => false
      let mut ty? : Option Expr := none
      for a in args.filter (!isFormula ·) ++ args.filter isFormula do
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
  /-- the values do not make the goal false in Lean: the local `x` has no value, its type `ty`
  (at the values) has no element -/
  | empty (x : Name) (ty : Expr)

/-- The claim that the values refute the user's goal: the proposition `type`, `¬ statement`,
the user's goal closed over all its locals (`CexOrigin.statement`: `¬ ∀ x₁ … xₙ, goal`, the
locals whose value the problem has `let`s), and its proof from a proof of the conjunction of the parts (the
instantiated hypotheses and the negated goal, `ofParts`). Made by `Claim.ofOrigin` only: the
statement that the kernel checks is the user's goal itself, not one rebuilt alongside the proof
(the proof's own view of it, zeta-reduced, must be the same up to the kernel's definitional
equality, or the kernel rejects the claim). -/
structure Claim where
  private mk ::
  statement : Expr
  ofParts : Expr → Expr

/-- The claim refuting the user's goal `o`: its `statement`, and the proof `ofParts` that
`proof` makes for it (or why there is none). -/
def Claim.ofOrigin (o : CexOrigin) (proof : Expr → MetaM (Except MessageData (Expr → Expr))) :
    MetaM (Except MessageData Claim) := do
  let s ← o.statement
  -- (no claim about a goal whose locals with values are quantified over: `checkStatement`)
  if let some why ← o.checkStatement s then return .error why
  return (← proof s).map (.mk s)

/-- The proposition that the kernel checks: `¬ statement`. -/
def Claim.type (c : Claim) : Expr := mkNot c.statement

/-- A name for a declaration of the check, not in the environment. -/
def freshCheckName (base : Name) : MetaM Name := do
  let env ← getEnv
  let base := (env.asyncPrefix?.getD .anonymous) ++ base
  let mut name := base
  let mut i := 0
  while env.contains name do
    i := i + 1
    name := base.appendIndexAfter i
  return name

/-- The axioms a kernel-checked proof of a check statement may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Let the kernel type-check the theorem `type := value` (`Environment.addDeclCore`, after the
declarations `pre`: the axiom of a native evaluation) in the current environment, which is then
discarded; the proof may use only `allowedAxioms` and `extraAxioms`. `none` if it is accepted,
otherwise why not. The cancellation token of the context interrupts the kernel (then the interrupt
is thrown). -/
def kernelCheck (type value : Expr) (pre : Array Declaration := #[]) (extraAxioms : List Name := []) :
    MetaM (Option MessageData) := do
  let mut env ← getEnv
  let tk? := (← readThe Core.Context).cancelTk?
  let maxRec := maxRecDepth.get (← getOptions)
  let maxRec : USize := if maxRec < USize.size then maxRec.toUSize else 0
  let err (e : Kernel.Exception) : MetaM MessageData := do
    match e with
    | .interrupted => Core.checkInterrupted; throwInterruptException
    | .deepRecursion => return m!"maximum recursion depth (`maxRecDepth`)"
    | e => return e.toMessageData {}
  for d in pre do
    match env.addDeclCore 0 maxRec d tk? with
    | .ok env' => env := env'
    | .error e => return some (← err e)
  let name ← freshCheckName `_smgmt_counterexample_claim
  let lvls := (collectLevelParams (collectLevelParams {} type) value).params.toList
  match env.addDeclCore 0 maxRec (.thmDecl { name, levelParams := lvls, type, value }) tk? with
  | .ok env' =>
    let axs ← withoutModifyingEnv do
      setEnv env'
      collectAxioms name
    if let some a := axs.find? fun a => !allowedAxioms.contains a && !extraAxioms.contains a then
      return some m!"the proof uses the axiom `{a}`"
    return none
  | .error e => return some (← err e)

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
  let name ← freshCheckName `_smgmt_counterexample_check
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

/-- A hypothesis' name as the goal display shows it: `a✝` for an inaccessible one (introduced by
the preprocessing: `a._@._internal…`). -/
def hypName (n : Name) : String :=
  if n.hasMacroScopes then s!"{n.eraseMacroScopes}✝" else n.toString

/-- What a part is: `hypothesis `h``, or `the goal` (`none`: the negated goal is identified by
its position among the parts, not by a name — a user's hypothesis may be called `hneg`). -/
def partName (n? : Option Name) : MessageData := match n? with
  | some n => m!"hypothesis `{hypName n}`"
  | none => m!"the goal"

/-- The conjunction `p₁ ∧ (p₂ ∧ … pₙ)` of `ps` (not empty). -/
def conj (ps : Array Expr) : Expr := ps.pop.foldr Lean.mkAnd ps.back!

/-- The proofs of the conjuncts `ps` (not empty) from a proof `pf` of `conj ps`. -/
def conjProjs (ps : Array Expr) (pf : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut cur := pf
  for i in [0:ps.size - 1] do
    let rest := conj (ps.extract (i + 1) ps.size)
    out := out.push (mkApp3 (mkConst ``And.left) ps[i]! rest cur)
    cur := mkApp3 (mkConst ``And.right) ps[i]! rest cur
  return out.push cur

/-- Check by `decide` that the closed propositions `parts` (the instantiated hypotheses, by name,
and the negated goal, `none`) all hold, by the kernel or natively, and then the claim (`claim`)
from that proof (`decide`'s, or `decide +native`'s axiom); if not, which part fails. -/
def decideParts (parts : Array (Option Name × Expr)) (native : Bool) (claim : Claim) :
    MetaM Verdict := do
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
  if parts.isEmpty then return .unchecked m!"nothing to check"
  let all := conj (parts.map (·.2))
  let some allInst ← (try synthInstance? (mkApp (mkConst ``Decidable) all) catch _ => pure none)
    | return .unchecked m!"no `Decidable` instance"
  -- the claim, from `decide all = true`: by `rfl` (the kernel evaluates it while checking the
  -- claim), or by the axiom of a native evaluation (as `decide +native`)
  let decideTrue := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool)
    (mkApp2 (mkConst ``Decidable.decide) all allInst) (mkConst ``Bool.true)
  let ofDecide (h : Expr) := mkApp3 (mkConst ``of_decide_eq_true) all allInst h
  let claimRejected (why : MessageData) : Verdict :=
    .unchecked m!"the kernel rejects the claim that the values refute the goal: {why}"
  let mut r := Eval.stuck m!""
  if native then r ← nativeEval all allInst
  else
    match ← kernelCheck claim.type (claim.ofParts (ofDecide
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))) with
    | none => return .confirmed false
    | some why =>
      r ← eval all allInst
      if r matches .value true then return claimRejected why
  match r with
  | .value true =>
    -- (native: `decide all = true` holds by native evaluation)
    let ax ← freshCheckName `_smgmt_counterexample_native_ax
    let axDecl := Declaration.axiomDecl
      { name := ax, levelParams := [], type := decideTrue, isUnsafe := false }
    match ← kernelCheck claim.type (claim.ofParts (ofDecide (mkConst ax))) #[axDecl] [ax] with
    | none => return .confirmed true
    | some why => return claimRejected why
  | _ =>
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

/-- Prove the closed proposition `p` with the tactic `tac` (`proofTactics`) and let the kernel
type-check the proof against `p` (`Environment.addDeclCore`, as `kernelEval`) — or, with `claim?`,
the claim's proof from it against the claim; the proof may use only the standard axioms
(`allowedAxioms`: no `sorryAx`, no `Lean.ofReduceBool`). Everything the
tactic did — auxiliary declarations, which `Elab.async false` makes it check synchronously,
messages, metavariables — is discarded. `smgmt` runs without counterexamples (no recursion),
without trust, without dumping, with cvc5 and its default options, within `limitMs`. -/
def proveByTactic (p : Expr) (tac : String) (limitMs : Nat) (claim? : Option Claim := none) :
    MetaM Bool := do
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
        let (type, value) := match claim? with
          | some c => (c.type, c.ofParts pf)
          | none => (p, pf)
        match ← kernelCheck type value with
        | none => return true
        | some why =>
          trace[smgmt.counterexample] "`{tac}`: the kernel rejects the proof: {why}"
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
def proveParts (parts : Array (Option Name × Expr)) (deadline : Nat) (claim : Claim) :
    MetaM (Option Verdict) := do
  if parts.isEmpty then return none
  let all := conj (parts.map (·.2))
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
      let ok ← withDeadline (now + share)
        (proveByTactic p tac share (claim? := if what.isNone then some claim else none))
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
kernel-checked proofs (`proveParts`, until `deadline`), and the claim from that proof; if not,
which one fails. -/
def check (parts : Array (Option Name × Expr)) (native : Bool) (deadline : Nat) (claim : Claim) :
    MetaM Verdict := do
  let v ← decideParts parts native claim
  let .unchecked why := v | return v
  if let some v ← proveParts parts deadline claim then return v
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

/-- At most this many values are tried for a local the solver gave no value (`defaultValues`),
if the type of a later such local depends on it. -/
def maxDefaultCandidates : Nat := 8

/-- At most this many alternative values are tried in all (`defaultValues`). -/
def maxDefaultTries : Nat := 64

/-- Values of the closed type `ty`, at most `max`, for a local of the goal that the check does
not need a particular value of (it occurs in neither a hypothesis nor the goal at the values;
the solver did not see it): a type of one element (`standIn`) for a type; else a synthesised
instance (global instances only) for a class, `0`, `1`, `2`, `3`, `default`,
`Classical.ofNonempty`. None: Lean has no value of `ty` at hand (it may be empty). -/
def defaultCandidates (ty : Expr) (max : Nat) : MetaM (Array Expr) := do
  let attempt (x : MetaM Expr) : MetaM (Option Expr) := do
    try
      let v ← x
      -- (`mkAppOptM` may leave an instance it could not synthesise as a metavariable)
      let v ← instantiateMVars v
      if v.hasMVar then return none
      return some v
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      return none
  if let .sort l ← whnfR ty then
    return ((← standIn l 1).map (·.1)).toArray
  let mut out : Array Expr := #[]
  let mut tries : Array (MetaM Expr) := #[]
  if (← isClass? ty).isSome then
    tries := tries.push do
      let some i ← withLCtx (← getLCtx) #[] (synthInstance? ty) | throwError "no instance"
      return i
  tries := tries ++ (#[0, 1, 2, 3].map (mkNumeral ty ·))
  tries := tries ++ #[mkAppOptM ``Inhabited.default #[ty, none],
    mkAppOptM ``Classical.ofNonempty #[ty, none]]
  for t in tries do
    if out.size ≥ max then break
    if let some v ← attempt t then
      unless out.contains v do out := out.push v
  return out

/-- Values for the locals `ds` that the solver gave none (each `(local, its type with the
`let`s zeta-reduced, whether a later one's type depends on it)`, in order) such that the type of
each has a value (`defaultCandidates`) at the values of the earlier ones: depth-first, with
backtracking over the values of the locals that a later type depends on (`maxDefaultCandidates`
each, `maxDefaultTries` alternatives in all, counted in `tries`). `subst xs vs` substitutes the
values `vs` for the locals `xs`. The values, or the index of the deepest local that got none. -/
partial def defaultValues (subst : Array Expr → Array Expr → Expr → MetaM Expr)
    (ds : Array (LocalDecl × Expr × Bool)) (xs vs : Array Expr) (tries : IO.Ref Nat)
    (k : Nat := 0) : MetaM (Except Nat (Array Expr)) := do
  let some (d, ty, branch) := ds[k]? | return .ok #[]
  let ty ← subst xs vs ty
  if ty.hasFVar || ty.hasMVar then return .error k
  let cands ← defaultCandidates ty (if branch then maxDefaultCandidates else 1)
  let mut deepest := k
  for v in cands, i in List.range cands.size do
    if i > 0 then
      if (← tries.get) ≥ maxDefaultTries then break
      tries.modify (· + 1)
    match ← defaultValues subst ds (xs.push d.toExpr) (vs.push v) tries (k + 1) with
    | .ok rest => return .ok (#[v] ++ rest)
    | .error j => deepest := max deepest j
  return .error deepest

/-- A value of the user's local `id` in the check that is not the solver's: a value of its type
(`defaultCandidates`), shown marked, or a synthesised instance of `inst?` (the instance argument's
type at the values), shown as `[inst?] := val` if the hypotheses or the goal use it. -/
structure Chosen where
  id : FVarId
  val : Expr
  inst? : Option Expr := none

/-- Is the closed type `ty` empty: a kernel-checked proof of `ty → False` (`nofun`, `decide`)
before `deadline`? -/
def isEmptyType (ty : Expr) (deadline : Nat) : MetaM Bool := do
  let p ← mkArrow ty (mkConst ``False)
  for tac in ["nofun", "decide"] do
    let now ← IO.monoMsNow
    if now + 50 ≥ deadline then return false
    let ms := min 2000 (deadline - now)
    if (← withDeadline (now + ms) (proveByTactic p tac ms)) == some true then return true
  return false

/-- Check that the values `vals` of the preprocessed goal's locals (the elements `es` are locals
of the context; `extra`: further values, the finite stand-ins of abstract types and of their
elements) refute the user's goal `o`: the claim `¬ ∀ x₁ … xₙ, goal` over all the user's locals
(those of the context and those the target's binders introduce), proved by applying a
hypothetical proof of the goal to a value of every local and proofs of the hypotheses at the
values, and refuting the goal there (`check`). The values are the model's for the locals the
preprocessed goal has kept (the same free variables), a synthesised instance, or, for a local
that occurs in neither a hypothesis nor the goal at the values, a value of its type
(`defaultValues`: such that the types of the later locals have values too). The values that
are not the model's are returned, to be shown (`Chosen`). A local's type that is empty at the
model's values (`Fin 0` for `n := 0`) makes the verdict `empty`; one that is empty only at the
values chosen for other locals does not (they are not the model's): the counterexample is then
not checked. Locals of the preprocessed goal that are not the user's
(witnesses of destructured `∃`s, the binders of a split goal's branches, skolem functions) are
not quantified over by the claim: their values serve only to substitute those of other values. -/
def validate (o : CexOrigin) (vals : Array (FVarId × Except String Expr × SExpr))
    (es : Array (SExpr × FVarId × Name × Expr)) (native : Bool) (deadline : Nat)
    (extra : Array (Expr × Expr) := #[]) : MetaM (Verdict × Array Chosen) := do
  let lctx := es.foldl (fun l (_, id, n, ty) => l.mkLocalDecl id n ty) o.lctx
  withLCtx lctx o.insts do
  let mut xs : Array Expr := extra.map (·.1)
  let mut vs : Array Expr := extra.map (·.2)
  let mut issues : Std.HashMap FVarId String := {}
  for (id, v, _) in vals do
    match v with
    | .ok e => xs := xs.push (mkFVar id); vs := vs.push e
    | .error why => issues := issues.insert id why
  -- (an `if` of a function value over an abstract type, now `Fin n`: a decidable condition; in the
  -- values themselves too, so that the claim's instances are the parts')
  let decIte (e : Expr) : MetaM Expr :=
    Meta.transform e (post := fun e => do
      if e.isAppOfArity ``ite 5 && (e.getArg! 2).isAppOf ``Classical.propDecidable then
        let c := e.getArg! 1
        unless c.hasLooseBVars do
          if let some i ← (try synthInstance? (mkApp (mkConst ``Decidable) c) catch _ => pure none) then
            let as := e.getAppArgs
            return .done (mkAppN e.getAppFn (as.set! 2 i))
      return .done e)
  let subst (xs vs : Array Expr) (e : Expr) : MetaM Expr := do
    let mut e ← instantiateMVars e
    -- (a value can mention another local: a function value through another one)
    for _ in [0:3] do
      let e' := e.replaceFVars xs vs
      if e' == e then break
      e := e'
    e ← Core.betaReduce e
    decIte e
  -- (`let`s and let-bound locals zeta-reduced: in `o.lctx`, the `have`s whose values the
  -- problem has are `let`s too, `revealHaves`, as in the claim's statement)
  let zeta (e : Expr) : MetaM Expr := do zetaReduce (← instantiateMVars e)
  -- the user's locals (`let`s are zeta-reduced away), and whether each is a proof
  let mut decls : Array (LocalDecl × Bool) := #[]
  for id in o.ctx ++ o.intros do
    let some d := lctx.find? id | return (.unchecked m!"a local of the goal is missing", #[])
    if d.isLet || d.isImplementationDetail then continue
    decls := decls.push (d, ← isProp d.type)
  -- (the hypotheses and the goal before the substitution: the instance arguments they use are
  -- shown)
  let mut used : Array Expr := #[← zeta o.body]
  for (d, isPf) in decls do
    if isPf then used := used.push (← zeta d.type)
  let isUsed (id : FVarId) : Bool := used.any (·.containsFVar id)
  let mut chosen : Array Chosen := #[]
  -- instance arguments of closed types: synthesised (from the global instances: the local ones
  -- are the arguments themselves)
  let mut missing : Array LocalDecl := #[]
  for (d, isPf) in decls do
    if isPf || xs.contains d.toExpr then continue
    if d.binderInfo.isInstImplicit then
      let ty ← subst xs vs (← zeta d.type)
      if !ty.hasFVar && !ty.hasMVar then
        if let some i ← (try withLCtx lctx #[] (synthInstance? ty) catch _ => pure none) then
          xs := xs.push d.toExpr; vs := vs.push i
          if isUsed d.fvarId then chosen := chosen.push { id := d.fvarId, val := i, inst? := ty }
          continue
    missing := missing.push d
  -- the parts: the hypotheses and the negated goal
  let mut parts : Array (Option Name × Expr) := #[]
  for (d, isPf) in decls do
    if isPf then parts := parts.push (some d.userName, ← subst xs vs (← zeta d.type))
  parts := parts.push (none, mkNot (← subst xs vs (← zeta o.body)))
  -- what is left open
  let allParts := parts.map (·.2)
  let occurs (id : FVarId) : Bool := allParts.any (·.containsFVar id)
  let mut pending : Array (LocalDecl × Expr × MessageData) := #[]
  for d in missing do
    let ty ← whnfR d.type
    let why : MessageData ← do
      if ty.isSort then pure m!"`{d.toExpr}` is an abstract type"
      else if let some why := issues[d.fvarId]? then
        if why == "irrational" then pure m!"irrational value of `{d.toExpr}`"
        else if ty.isForall then pure m!"the function `{d.toExpr}` has no value in Lean ({why})"
        else pure m!"the value of `{d.toExpr}` is not representable in Lean ({why})"
      else if ty.isForall then pure m!"the function `{d.toExpr}` is uninterpreted (no value)"
      else pure m!"no value for `{d.toExpr}`"
    if occurs d.fvarId then return (.unchecked why, #[])
    -- (in no part: any value of its type, which must have one — the solver did not see the
    -- local, and its sorts are never empty; if its type at the model's values has none and is
    -- empty, the model is not a counterexample)
    let zty ← zeta d.type
    let ty ← subst xs vs zty
    if !ty.hasFVar && !ty.hasMVar && (← defaultCandidates ty 1).isEmpty then
      if ← isEmptyType ty deadline then return (.empty d.userName ty, #[])
      return (.unchecked why, #[])
    pending := pending.push (d, zty, why)
  -- (the values of the others: such that the types of the later ones have values too)
  let ds := pending.mapIdx fun i (d, ty, _) =>
    (d, ty, pending.toList.drop (i + 1) |>.any (·.2.1.containsFVar d.fvarId))
  match ← defaultValues subst ds xs vs (← IO.mkRef 0) with
  | .error k => return (.unchecked (pending[k]?.map (·.2.2) |>.getD m!"no value"), #[])
  | .ok dvs =>
    for (d, ty, _) in ds, v in dvs do
      if d.binderInfo.isInstImplicit then
        if isUsed d.fvarId then
          chosen := chosen.push { id := d.fvarId, val := v, inst? := ← subst xs vs ty }
      else chosen := chosen.push { id := d.fvarId, val := v }
      xs := xs.push d.toExpr; vs := vs.push v
  -- the values of the user's locals (proofs: from the parts' proof, `Claim.ofParts`)
  let mut args : Array Expr := #[]
  for (d, isPf) in decls do
    unless isPf do args := args.push (← decIte (← subst xs vs d.toExpr))
  for (_, id, _, ty) in es do
    if occurs id || args.any (·.containsFVar id) then
      return (.unchecked m!"value of an abstract type `{ty}`", chosen)
  if allParts.any (·.hasFVar) || args.any (·.hasFVar) then
    return (.unchecked m!"a local without a value", chosen)
  if allParts.any (·.hasMVar) || args.any (·.hasMVar) then
    return (.unchecked m!"metavariables", chosen)
  for p in allParts ++ args do
    try Meta.check p
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      return (.unchecked m!"the values do not type-check: {ex.toMessageData}", chosen)
  -- the claim: `¬ statement`, the user's goal `¬ ∀ x₁ … xₙ, goal` over the user's locals,
  -- those whose value the problem has `let`s (`CexOrigin.statement`), proved by `fun h => hng (h v₁ … vₙ)` (a
  -- value for each other local, a proof for a hypothesis, `hng` for the negated goal), `h` of
  -- the statement zeta-reduced (definitionally equal: the binders are those of `decls`)
  let kinds := decls.map (·.2)
  let claim? ← Claim.ofOrigin o fun stmt => do
    if stmt.hasFVar then return .error m!"the goal depends on a local that is not its own"
    if stmt.hasMVar then return .error m!"metavariables"
    let goal ← zeta stmt
    return .ok fun pf => Id.run do
      let pfs := conjProjs allParts pf
      let mut as := #[]
      let mut i := 0
      let mut j := 0
      for isPf in kinds do
        if isPf then
          as := as.push pfs[i]!
          i := i + 1
        else
          as := as.push args[j]!
          j := j + 1
      return .lam `h goal (mkApp pfs.back! (mkAppN (.bvar 0) as)) .default
  let claim ← match claim? with
    | .ok c => pure c
    | .error why => return (.unchecked why, chosen)
  return (← check parts native deadline claim, chosen)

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

/-- The message: the values of the goal's variables (`p`, `model`), checked (`validate`) within
`timeoutMs` against the user's goal `o?`. -/
def report (g : MVarId) (st : TransState) (p : Plan) (model : Model) (timeoutMs : Nat)
    (native : Bool) (o? : Option CexOrigin) : MetaM (Verdict × MessageData) := g.withContext do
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
    let (verdict, fin, defaults) ← match ← withDeadline (t0 + timeoutMs) (withIsolatedHeartbeats <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) <| withoutModifyingEnv do
          -- (the `Decidable` instances of quantifiers over the stand-ins, `Smgmt/CexDefs.lean`:
          -- scoped, active only here)
          activateScoped `Smgmt.Cex
          let some o := o? | return (.unchecked m!"the user's goal is not known", #[], #[])
          let (v, dflt) ← validate o vals es native deadline
          if !(v matches .unchecked _) || finCand.isEmpty then return (v, #[], dflt)
          match ← validate o vals es native deadline (extra := finCand) with
          | (v'@(.confirmed _), dflt') => return (v', finCand, dflt')
          | _ => return (v, #[], dflt)) with
      | some v => pure v
      | none => pure (.unchecked m!"time limit ({msStr timeoutMs}, `smt.counterexampleTimeout`)", #[], #[])
    -- (the values chosen for the locals the solver did not see, and the instances the hypotheses
    -- and the goal use: shown with a verdict)
    let defaults := if verdict matches .unchecked _ then #[] else defaults
    -- (`ULift.up 0` rather than `{ down := 0 }`)
    let showVal (e : Expr) : MetaM MessageData := do
      if (e.find? (·.isConstOf ``ULift.up)).isSome then
        withOptions (pp.structureInstances.set · false) (addMessageContext m!"{e}")
      else pure m!"{e}"
    let line (x : MessageData) (v : Except String Expr) (s : SExpr) : MetaM MessageData := do
      match v with
      | .ok e => return m!"\n  {x} := {← showVal (e.replaceFVars (fin.map (·.1)) (fin.map (·.2)))}"
      | .error _ => return m!"\n  {x} := {s}"
    -- (a value that is not the model's: marked; a synthesised instance as `[C α] := inst`)
    let chosenLine (x : MessageData) (c : Chosen) : MetaM MessageData := do
      match c.inst? with
      | some ty => return m!"\n  [{ty}] := {← showVal c.val}"
      | none => return m!"\n  {x} := {← showVal c.val}  (not from the solver)"
    let mut body : MessageData := m!""
    let mut nVals := 0
    for d in ← getLCtx do
      if d.type.isSort then
        if let some (_, t) := fin.find? (·.1 == d.toExpr) then
          body := body ++ m!"\n  {d.toExpr} := {t}"
      -- (the value checked: a chosen one, if the model's was not used)
      if let some c := defaults.find? (·.id == d.fvarId) then
        nVals := nVals + 1
        if nVals ≤ maxValuesShown then body := body ++ (← chosenLine d.toExpr c)
      else if let some (_, v, s) := vals.find? (·.1 == d.fvarId) then
        nVals := nVals + 1
        if nVals ≤ maxValuesShown then body := body ++ (← line d.toExpr v s)
    -- (the values of the user's locals that the preprocessed goal does not have)
    if let some o := o? then
      for c in defaults do
        if (← getLCtx).contains c.id then continue
        let some d := o.lctx.find? c.id | continue
        nVals := nVals + 1
        if nVals ≤ maxValuesShown then body := body ++ (← chosenLine (hypName d.userName) c)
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
      | .empty x ty =>
        m!"smt: the solver's model is not a counterexample in Lean: `{hypName x} : {ty}` has no \
          element{body}{assumed}"
      | .refuted h? =>
        let what := match h? with
          | some h => m!"hypothesis `{hypName h}` fails at"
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

/-- The counterexample message for goal `g` (a preprocessed goal of the user's goal `origin?`)
after the solver's final `sat` on the problem `st`:
`render terms` is the model query asking for the values of `terms`, `run script` runs it. With
the message, the verdict of the check (`none`: no model). `accept`: the answers with a model
(`sat`; also `unknown` for a candidate model, `smt.counterexampleUnknownTimeout`). -/
def counterexampleMessage (g : MVarId) (st : TransState) (origin? : Option CexOrigin)
    (render : Array SExpr → String)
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
    (smt.counterexampleNative.get opts) origin?
  return (some v, msg)

end Smgmt
