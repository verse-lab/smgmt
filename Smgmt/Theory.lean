module
public meta import Lean
public meta import Smgmt.SExpr
public meta import Smgmt.SortCheck

public meta section
/-!
# Teaching `smt` a theory: declarative interpretations and theory bundles

The extension API has three levels (README, "Extending"):

1. **Facts** (`Smgmt/Attr.lean`): `@[smt]` lemmas and definitions, kept abstract
   (uninterpreted). `@[smt always]` marks a fact as always relevant.
2. **Declarative interpretation** (this file), no meta-programming:
   * `@[smt_inline]` on an equation `∀ xs, f xs = rhs` (or on a non-recursive definition, meaning
     its unfolding equation): the translator replaces `f args` by `rhs` (so e.g. an `ite`-defined
     `abs` becomes a native SMT term), and the replay rewrites with the same equation before
     `grind` (`simp only`).
   * `@[smt_op "tmpl"]` on a constant and `@[smt_sort "tmpl"]` on a type constant: translate
     applications (types) to an SMT-LIB term (sort). A bare symbol `"select"` means
     `(select $0 $1 …)`. In a template, `$i` is the translation of the `i`-th *value* argument
     (explicit, not a type, instance or proof), and `$sort` the translated sort of the whole
     term; for a sort, `$i` is the translation of the `i`-th (explicit) type argument.
   * `smt_theory T …` bundles sort and operator mappings with **proved** Lean lemmas: `axiom`s
     are sent to the solver whenever the theory is active (one of its constants occurs in the
     problem) and their instances are replayed like any other fact, `replay` rules are rewrite
     rules for the reconstruction, and `replay_tactic (tac)` is tried before `grind` in the
     reconstruction (e.g. an extensionality step, which `grind` does not do by itself).
3. **Programmatic handlers** (`Smgmt/Translate.lean`): `@[smt_handler c₁ c₂ …]` on a
   `Smgmt.SmtHandler`, which gets the term and sort translators and can add named, *proved*
   facts to the problem (`Smgmt.addFact`). The older `@[smt_term_handler]` /
   `@[smt_sort_handler]` still work.

All declarations here can be `local` / `scoped`, and can be made in the file that uses them.
-/
namespace Smgmt
open Lean Meta Elab Command

/-- One entry of a theory. -/
inductive TheoryItem where
  /-- type constant `c` ↦ SMT-LIB sort template -/
  | sort (c : Name) (tmpl : String)
  /-- constant `c` ↦ SMT-LIB term template -/
  | op (c : Name) (tmpl : String)
  /-- the equation `eqn : ∀ xs, head … = rhs`, used as a translation macro and replay rule -/
  | inline (head : Name) (eqn : Name)
  /-- a proved lemma sent to the solver whenever the theory is active -/
  | axiom (lem : Name)
  /-- a rewrite rule (`simp only`) applied in the replay when the theory is active -/
  | replay (lem : Name)
  /-- a tactic (source text) tried in the replay before `grind`, when the theory is active -/
  | tactic (tac : String)
  /-- `@[smt_reading "op"]`: the definition `c` is the reading of the SMT operator `op` in proof
  certificates (its value parameters are the operator's arguments, in order) -/
  | reading (c : Name) (op : String)
  /-- `@[smt_bridge]`: an equation `∀ xs, lhs = rhs` (or `↔`) between a Lean term and the reading
  of its translation, for the proof reconstruction's bridges (an encoding that is not
  definitional, e.g. `(m.contains k = true) = ¬ m[k]? = none`) -/
  | bridge (lem : Name)
  deriving Inhabited, BEq, Repr

/-- A reading of an SMT operator in a proof certificate (`Smgmt/Proof/Read.lean`): the Lean
constant `const` applied to the operator's arguments as its value parameters, the `k`-th argument
as the value parameter `perm[k]` (`perm` empty: in order). From the `op` templates (a bare symbol
`"select"`, or `"(op $i₁ … $iₙ)"`, `"(as op $sort)"` for a constant) and `@[smt_reading]`. -/
structure OpReading where
  const : Name
  perm : Array Nat := #[]
  /-- a definition of `@[smt_reading]` (unfolded by the reconstruction of theory steps) -/
  isDef : Bool := false
  deriving Inhabited, BEq, Repr

/-- A theory: what the translator interprets natively, and what the replay needs to redo it. -/
structure Theory where
  name : Name
  sorts : Array (Name × String) := #[]
  ops : Array (Name × String) := #[]
  inlines : Array (Name × Name) := #[]
  axioms : Array Name := #[]
  replay : Array Name := #[]
  tactics : Array String := #[]
  deriving Inhabited

/-- The constants whose occurrence in a problem activates the theory. -/
def Theory.triggers (t : Theory) : Array Name :=
  t.sorts.map (·.1) ++ t.ops.map (·.1) ++ t.inlines.map (·.1)

structure TheoryState where
  theories : Std.HashMap Name Theory := {}
  sortTmpl : Std.HashMap Name String := {}
  opTmpl : Std.HashMap Name String := {}
  /-- head constant ↦ inline equations -/
  inlineEqns : Std.HashMap Name (Array Name) := {}
  /-- SMT operator ↦ its readings (`OpReading`); a constant `(as op S)` under the key `as op` -/
  readings : Std.HashMap String (Array OpReading) := {}
  /-- `@[smt_bridge]` lemmas -/
  bridges : Array Name := #[]
  deriving Inhabited

/-- The SMT operator and argument order of an `op` template, as a reading (`OpReading`): a bare
symbol, `(op $i₁ … $iₙ)` with distinct `$i`s, or `(as op $sort)` (key `as op`). -/
def readingOfTemplate (tmpl : String) : Option (String × Array Nat) := do
  let tmpl := tmpl.trimAscii.toString
  if !tmpl.startsWith "(" && !tmpl.contains '$' then return (tmpl, #[])
  let .ok #[t] := SExpr.parseAll tmpl | none
  match t with
  | .list [.atom "as", .atom op, .atom "$sort"] => return ("as " ++ op, #[])
  | .list (.atom op :: args) =>
    if op.startsWith "$" then none
    let is ← args.toArray.mapM fun
      | .atom a => if a.startsWith "$" then (a.drop 1).toString.toNat? else none
      | _ => none
    -- (a permutation of `0 … n-1`)
    unless (List.range is.size).all is.contains do none
    return (op, is)
  | _ => none

def TheoryState.addReading (s : TheoryState) (op : String) (r : OpReading) : TheoryState :=
  let rs := s.readings.getD op #[]
  if rs.contains r then s else { s with readings := s.readings.insert op (rs.push r) }

def TheoryState.add (s : TheoryState) (thy : Name) (it : TheoryItem) : TheoryState :=
  let t := s.theories.getD thy { name := thy }
  let (t, s) := match it with
    | .sort c tmpl => ({ t with sorts := t.sorts.push (c, tmpl) }, { s with sortTmpl := s.sortTmpl.insert c tmpl })
    | .op c tmpl =>
      let s := match readingOfTemplate tmpl with
        | some (op, perm) => s.addReading op { const := c, perm }
        | none => s
      ({ t with ops := t.ops.push (c, tmpl) }, { s with opTmpl := s.opTmpl.insert c tmpl })
    | .reading c op => (t, s.addReading op { const := c, isDef := true })
    | .bridge l => (t, if s.bridges.contains l then s else { s with bridges := s.bridges.push l })
    | .inline h e => ({ t with inlines := t.inlines.push (h, e) },
        { s with inlineEqns := s.inlineEqns.insert h ((s.inlineEqns.getD h #[]).push e) })
    | .axiom l => ({ t with axioms := t.axioms.push l }, s)
    | .replay l => ({ t with replay := t.replay.push l }, s)
    | .tactic tac => ({ t with tactics := t.tactics.push tac }, s)
  { s with theories := s.theories.insert thy t }

initialize smtTheoryExt : SimpleScopedEnvExtension (Name × TheoryItem) TheoryState ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (thy, it) => s.add thy it
  }

def getTheoryState : CoreM TheoryState := return smtTheoryExt.getState (← getEnv)

/-- The theories activated by the constants `consts` of a problem. -/
def activeTheories (consts : NameSet) : CoreM (Array Theory) := do
  let s ← getTheoryState
  return s.theories.fold (init := #[]) fun acc _ t =>
    if t.triggers.any consts.contains then acc.push t else acc

/-! ## Templates -/

/-- Instantiate an operator template: `$i` ↦ `args[i]`, `$sort` ↦ `sort`. A bare symbol is applied
to all arguments. -/
def instTemplate (tmpl : String) (args : Array SExpr) (sort : Option SExpr) :
    Except String SExpr := do
  let tmpl := tmpl.trimAscii.toString
  if !tmpl.startsWith "(" && !tmpl.contains '$' then
    return if args.isEmpty then .atom tmpl else .list (.atom tmpl :: args.toList)
  let #[t] ← SExpr.parseAll tmpl | throw s!"template `{tmpl}` is not one s-expression"
  let rec go : SExpr → Except String SExpr
    | .atom a =>
      if a == "$sort" then
        match sort with | some s => pure s | none => throw "`$sort` is not available here"
      else if a.startsWith "$" then
        match (a.drop 1).toString.toNat? with
        | some i => match args[i]? with
          | some x => pure x
          | none => throw s!"template `{tmpl}`: no argument {a} (there are {args.size})"
        | none => pure (.atom a)
      else pure (.atom a)
    | .list xs => return .list (← xs.mapM go)
  go t

/-- The sort of an operator template applied to arguments of sorts `argSorts` (`none`: unknown),
as far as `Smgmt.SortCheck` knows its symbols (`none`: unknown), or the error if it is ill-sorted:
an `smt_op "select"` on a function with three value parameters gives `(select m a b)`, and one
whose Lean application is of a function sort (`rd : Mem → Int → (Int → Int)`, over-applied as
`rd m a b`) gives `(select m a)` of sort `Int` where a function value is needed. The template is
instantiated with placeholder variables of these sorts. -/
def templateSort (tmpl : String) (argSorts : Array (Option SExpr)) (sort : Option SExpr) :
    Except String (Option SExpr) := do
  let names := (List.range argSorts.size).toArray.map fun i => s!"smgmt_arg!{i}"
  let t ← instTemplate tmpl (names.map .atom) sort
  let vars := (names.zip argSorts).foldl (init := {}) fun m (n, s?) =>
    match s? with | some s => m.insert n s | none => m
  let (s, errs) := ((SortCheck.infer vars t).run #[]).run {}
  unless errs.isEmpty do throw (", ".intercalate errs.toList)
  return s

/-- The number of arguments `$i` of a template for the constant `c` (`Translate.lean`): of an
operator (`smt_op`, `theoryApp?`), the explicit parameters that are neither proofs nor types; of a
sort (`smt_sort`, `templateSort?`), the explicit parameters. -/
def templateArity (c : Name) (sort : Bool) : MetaM Nat := do
  forallTelescope (← getConstInfo c).type fun xs _ => do
    let mut n := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do continue
      unless sort do
        if (← try Meta.isProp d.type catch _ => pure false) || (← whnfR d.type).isSort then continue
      n := n + 1
    return n

/-- Check the template of the constant `c` (`sort`: an `smt_sort` template) at declaration time:
it parses, and uses only `$sort` and the `$i` of its arguments (`templateArity`). -/
def checkTemplate (tmpl : String) (c : Name) (sort : Bool) : MetaM Unit := do
  let n ← templateArity c sort
  match instTemplate tmpl ((List.range n).toArray.map fun i => .atom s!"x{i}") (some (.atom "S")) with
  | .ok _ => pure ()
  | .error e =>
    let which := if sort then "explicit arguments" else "explicit arguments that are neither types nor proofs"
    let why := if (e.splitOn "no argument").length > 1 then s!"; `$i` is the `i`-th of its {which}, from `$0`" else ""
    throwError "smt: invalid SMT-LIB template for `{c}`: {e}{why}"

/-! ## Inline equations -/

/-- The head constant of the left-hand side of an equation `∀ xs, c … = rhs` (or `↔`), checking
that `c` does not occur on the right-hand side (the translator would loop). -/
def inlineHead (eqn : Name) : MetaM Name := do
  let info ← getConstInfo eqn
  forallTelescope info.type fun _ body => do
    let (lhs, rhs) ← match body.eq?, body.iff? with
      | some (_, l, r), _ => pure (l, r)
      | none, some (l, r) => pure (l, r)
      | none, none => throwError "smt_inline: `{eqn}` is not an equation `f xs = rhs`"
    let some c := lhs.getAppFn.constName? |
      throwError "smt_inline: the left-hand side of `{eqn}` is not an application of a constant"
    if (rhs.find? (·.isConstOf c)).isSome then
      throwError "smt_inline: `{c}` occurs on the right-hand side of `{eqn}` (recursive): use \
        `@[smt]` for recursive definitions"
    return c

/-- The equation to inline for a declaration: a theorem itself, a definition its unfolding
equation. -/
def inlineEqnOf (n : Name) : MetaM Name := do
  let info ← getConstInfo n
  if ← isProp info.type then return n
  if let some e ← getUnfoldEqnFor? n (nonRec := true) then return e
  throwError "smt_inline: `{n}` is neither an equation nor a definition with an unfolding equation"

/-! ## Attributes -/

syntax (name := smtOpAttr) "smt_op " str : attr
syntax (name := smtSortAttr) "smt_sort " str : attr

initialize registerBuiltinAttribute {
  name := `smtOpAttr
  descr := "translate applications of this constant to an SMT-LIB term (template, see \
    `Smgmt/Theory.lean`)"
  add := fun decl stx kind => do
    let tmpl := stx[1].isStrLit?.getD ""
    (checkTemplate tmpl decl (sort := false)).run'
    smtTheoryExt.add (decl, .op decl tmpl) kind
}

initialize registerBuiltinAttribute {
  name := `smtSortAttr
  descr := "translate this type constant to an SMT-LIB sort (template, see `Smgmt/Theory.lean`)"
  add := fun decl stx kind => do
    let tmpl := stx[1].isStrLit?.getD ""
    (checkTemplate tmpl decl (sort := true)).run'
    smtTheoryExt.add (decl, .sort decl tmpl) kind
}

syntax (name := smtReadingAttr) "smt_reading " str : attr

initialize registerBuiltinAttribute {
  name := `smtReadingAttr
  descr := "the reading of an SMT operator in cvc5's proof certificates (`smt.reconstruction \
    \"proof\"`): a definition whose value parameters are the operator's arguments, for operators \
    that a programmatic handler (`@[smt_handler]`) produces (`smt_op` templates are readings \
    already)"
  add := fun decl stx kind => do
    let op := stx[1].isStrLit?.getD ""
    if op.isEmpty then throwError "smt_reading: expected an SMT operator"
    smtTheoryExt.add (decl, .reading decl op) kind
}

initialize registerBuiltinAttribute {
  name := `smt_bridge
  descr := "an equation `∀ xs, lhs = rhs` (or `↔`) between a Lean term and the reading of its \
    translation in cvc5's proof certificates, for an encoding of a handler that is not \
    definitional (`smt.reconstruction \"proof\"`)"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    smtTheoryExt.add (decl, .bridge decl) kind
}

initialize registerBuiltinAttribute {
  name := `smt_inline
  descr := "equation (or non-recursive definition) that the `smt` translator unfolds, and that \
    its proof reconstruction rewrites with"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    let (h, e) ← MetaM.run' do
      let e ← inlineEqnOf decl
      return (← inlineHead e, e)
    smtTheoryExt.add (h, .inline h e) kind
}

/-! ## `smt_theory` -/


declare_syntax_cat smtTheoryItem (behavior := both)
syntax (name := thySort) &"sort " ident " := " str : smtTheoryItem
syntax (name := thyOp) &"op " ident " := " str : smtTheoryItem
syntax (name := thyInline) &"inline " ident,+ : smtTheoryItem
syntax (name := thyAxiom) &"axiom " ident,+ : smtTheoryItem
syntax (name := thyReplay) &"replay " ident,+ : smtTheoryItem
syntax (name := thyTactic) &"replay_tactic " "(" tacticSeq ")" : smtTheoryItem

/--
`smt_theory T` followed by items declares (or extends) the theory `T`:
```
smt_theory memArrays
  sort Mem := "(Array Int Int)"
  op Mem.rd := "select"
  op Mem.wr := "store"
  replay Mem.rd_wr                    -- rewrite rules for the reconstruction
  axiom Mem.ext_diff                  -- proved lemmas, given to the solver
  replay_tactic (apply Mem.ext; intro j)
```
The theory is active in a problem that mentions one of its `sort`, `op` or `inline` constants.
-/
syntax (name := smtTheoryCmd) (docComment)? "smt_theory " ident (ppLine smtTheoryItem)* : command

@[command_elab smtTheoryCmd] def elabSmtTheory : CommandElab := fun stx => do
  let thy := stx[2].getId
  let resolve (id : Syntax) : CommandElabM Name :=
    liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let add (it : TheoryItem) : CommandElabM Unit := modifyEnv (smtTheoryExt.addEntry · (thy, it))
  for item in stx[3].getArgs do
    let k := item.getKind
    if k == ``thySort || k == ``thyOp then
      let c ← resolve item[1]
      let some s := item[3].isStrLit? | throwErrorAt item[3] "smt_theory: expected a string"
      liftTermElabM <| checkTemplate s c (sort := k == ``thySort)
      add (if k == ``thySort then .sort c s else .op c s)
    else if k == ``thyInline || k == ``thyAxiom || k == ``thyReplay then
      for id in item[1].getSepArgs do
        let c ← resolve id
        if k == ``thyInline then
          let (h, e) ← liftTermElabM do
            let e ← inlineEqnOf c
            return (← inlineHead e, e)
          add (.inline h e)
        else if k == ``thyAxiom then
          unless ← liftTermElabM (isProp (← getConstInfo c).type) do
            throwErrorAt id "smt_theory: axiom `{c}` is not a theorem"
          add (.axiom c)
        else add (.replay c)
    else if k == ``thyTactic then
      let some src := item[2].reprint | throwErrorAt item "smt_theory: cannot print the tactic"
      add (.tactic src.trimAscii.toString)
    else throwErrorAt item "smt_theory: unexpected item"

end Smgmt
