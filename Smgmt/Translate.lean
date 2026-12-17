module
public meta import Lean
public meta import Smgmt.SExpr
public meta import Smgmt.Theory
public meta import Smgmt.Foreign

public meta section
/-!
# Lean → SMT-LIB translation

Only a small core is interpreted natively:

* propositional logic, `=`, `ite`, quantifiers over translatable types;
* `Bool` (identified with `Prop`);
* linear/non-linear `Int` and `Nat` arithmetic (`Nat` is encoded as `Int` + non-negativity).

**Everything else is abstract.**  A type such as `List Int` becomes an uninterpreted sort, and an
application of a constant such as `@List.append Int xs ys` becomes an application of an
uninterpreted function symbol.  The *key* of a function symbol is the Lean constant together with
its implicit/instance/type arguments, stored as a lambda over the remaining (value) arguments, so
that an SMT term can be mapped back to a Lean term by plain application.  This is what makes
reconstruction of solver-chosen quantifier instances possible.

Ground subterms the translator does not understand become opaque constants. Lambdas and partial
applications are lifted to function symbols with β-axioms (`liftLambda`); proof arguments are
erased (`FunSym.proofMask`).

Local functions (non-quantified fvars `f : A → B → C`) are encoded first-order, `(f a b)`, with
function-sorted symbols and bridging axioms only for their partial applications / uses as values
(`fvarSym`). Quantified function variables are values of a function sort with an applicator.
User inductive types get constructor axioms or SMT datatypes (`datatypeSort`). `let` is
zeta-reduced.

The translation is *untrusted*: it may be lossy or even wrong, since every result coming back from
the solver is re-checked by Lean.

Extensibility (README, "Extending"): programmatic handlers (`@[smt_handler]` with a
`HandlerCtx`, and the original `@[smt_term_handler]` / `@[smt_sort_handler]`), then the declarative
interpretations of `Smgmt/Theory.lean` (`@[smt_op]`, `@[smt_sort]`, `@[smt_inline]`,
`smt_theory`), are consulted before the built-in interpretation and the uninterpreted fallback.
-/
namespace Smgmt
open Lean Meta

universe u v

/-- A point where `f` and `g` differ, if there is one (function extensionality; see
`TransState.lamFuns` and `extFacts`). -/
noncomputable def funDiff {α : Sort u} {β : Sort v} [Nonempty α] (f g : α → β) : α :=
  Classical.epsilon fun x => f x ≠ g x

/-- Function extensionality without a quantifier: functions that agree at `funDiff f g` are
equal. Its ground instances at pairs of lifted lambdas are given to the solver, which knows
nothing about function sorts (`fun x => k x a` vs. `fun x => k x b` with `a = b`). -/
theorem funDiff_spec {α : Sort u} {β : Sort v} [Nonempty α] (f g : α → β)
    (h : f (funDiff f g) = g (funDiff f g)) : f = g := by
  funext x
  apply Classical.byContradiction
  intro hne
  exact Classical.epsilon_spec (p := fun x => f x ≠ g x) ⟨x, hne⟩ h

/-! Rewrite rules for the replay of `pushOverApplied` (added to `TransState.usedInlines`). -/
theorem ite_app {α : Sort u} {β : α → Sort v} (c : Prop) [Decidable c] (f g : (x : α) → β x)
    (x : α) : (if c then f else g) x = if c then f x else g x := by
  by_cases h : c <;> simp [h]
theorem dite_app {α : Sort u} {β : α → Sort v} (c : Prop) [Decidable c] (f : c → (x : α) → β x)
    (g : ¬c → (x : α) → β x) (x : α) :
    (if h : c then f h else g h) x = if h : c then f h x else g h x := by
  by_cases h : c <;> simp [h]
theorem cond_app {α : Sort u} {β : α → Sort v} (c : Bool) (f g : (x : α) → β x) (x : α) :
    (cond c f g) x = cond c (f x) (g x) := by
  cases c <;> rfl

/-- An uninterpreted function symbol. -/
structure FunSym where
  name : String
  /-- `fun v₁ … vₙ => c keyArgs… v₁ … vₙ` (value positions interleaved as in the original). -/
  key : Expr
  arity : Nat
  /-- Per binder of `key`: `true` for a *proof* argument (e.g. the `h` of `a[i]'h`). Proofs are
  erased in the translation (not SMT arguments: `arity` counts the other binders); mapping back
  has to find a proof (`Reconstruct.findProof`). Empty = no proof binders. -/
  proofMask : Array Bool := #[]
  deriving Inhabited

/-- A quantifier of the problem below the prenex binders of its fact (`transQuant`), by the SMT
name of its bound variable: the solver's instances of it, and its skolems
(`@quantifiers_skolemize`), are mapped back through it (`Smgmt.skolemTerm`). -/
structure QuantInfo where
  isForall : Bool
  /-- the Lean formula `∀ x : α, b` / `∃ x : α, b`; the enclosing bound variables `outer` occur
  in it as free variables (of the translation's local context) -/
  expr : Expr
  /-- the bound variable of the translated body -/
  bvar : FVarId
  /-- its SMT sort -/
  srt : SExpr
  /-- the enclosing bound variables (fact binders, other quantifiers), outermost first: free
  variable, SMT name (`""` for a proof), Lean type, SMT sort (`none` for a proof) -/
  outer : Array (FVarId × String × Expr × Option SExpr)
  /-- the translation (the enclosing variables' SMT names free in it) -/
  smt : SExpr
  deriving Inhabited

structure TransState where
  /-- `declare-sort` / `declare-fun` commands in dependency order. -/
  decls : Array SExpr := #[]
  /-- Extra axioms produced by the encoding (e.g. `Nat`-valued symbols are non-negative). -/
  auxAsserts : Array SExpr := #[]
  sorts : Std.HashMap Expr SExpr := {}
  /-- Applicator symbols for (curried) function sorts: sort name ↦ symbol. -/
  applies : Std.HashMap String String := {}
  funs : Std.HashMap Expr FunSym := {}
  /-- Lifted lambdas (`liftLambda`) by key `fun ys => orig`. Separate from `funs`: the key of the
  lifted `fun v₁ v₂ => op.eval v₁ v₂` capturing `op` is `fun op v₁ v₂ => BinOp.eval op v₁ v₂`,
  which is also the key of the 3-ary symbol `BinOp.eval` (the lambda then became `(BinOp.eval op)`,
  a partial application cvc5 rejects). -/
  lamFuns : Std.HashMap Expr FunSym := {}
  /-- Matcher applications (head with parameters, motive, alternatives) whose equations were
  added (`addMatchEqns`). -/
  matchEqnsDone : Std.HashSet Expr := {}
  /-- Types of the facts added by `addMatchEqns`: translated without reducing matchers (their
  left-hand sides `m motive 0 alts` would reduce to their right-hand sides). -/
  matchEqnTypes : Std.HashSet Expr := {}
  /-- Reduce matcher applications on known discriminants (`reduceMatcher?`); off while a
  `matchEqnTypes` fact is translated. -/
  reduceMatchers : Bool := true
  /-- SMT symbol ↦ uninterpreted function. -/
  symFuns : Std.HashMap String FunSym := {}
  /-- The symbols of the script other than bound variables (`freshName`): declared sorts and
  functions, datatypes, constructors, selectors, labels and `:qid`s, helper symbols. None contains
  `!` (`sanitizeSymbol`); every bound variable's name does (`boundVarName`, `axVar`). -/
  usedNames : Std.HashSet String := {}
  /-- The label of the negated goal's assertion (`freshName "goal"`; a local `goal` must not
  clash with it, verse-lab/smgmt#3). -/
  goalName : String := "goal"
  /-- Quantifier-bound variables currently in scope. -/
  bound : Std.HashMap FVarId String := {}
  counter : Nat := 0
  /-- Cache of translated *ground* terms. -/
  termCache : Std.HashMap Expr SExpr := {}
  /-- Reverse cache: SMT term ↦ Lean term it was produced from (ground terms only). -/
  revCache : Std.HashMap SExpr Expr := {}
  /-- Lean types that are encoded as SMT `Int` but are `Nat` in Lean, by SMT term. -/
  natTerms : Std.HashSet SExpr := {}
  /-- Constant symbols of the encoding, needed when mapping back. -/
  symConsts : Std.HashMap String Expr := {}
  /-- Constructors of SMT datatypes: (datatype sort, Lean constructor) ↦ symbol. -/
  ctorSyms : Std.HashMap (String × Name) FunSym := {}
  /-- Selectors of SMT datatypes that encode Lean *structures*: (sort, field index) ↦ symbol. -/
  selSyms : Std.HashMap (String × Nat) String := {}
  /-- The `Nat` fields of SMT-LIB datatypes (`smt.datatypes "smt"`), by sort: (constructor,
  selector). Their guards are ground (`natFieldGuards`): `∀ x, is-c x → sel x ≥ 0` is false over
  the SMT datatype, which has `(some (- 1))`. -/
  dtNatSels : Std.HashMap String (Array (String × String)) := {}
  /-- The constructors of datatype sorts in the `axioms` encoding, in the order of their index
  (`ctorIdxSyms`), each with its selectors: for counterexamples, which query them. -/
  dtCtorSels : Std.HashMap String (Array (String × Array String)) := {}
  /-- Constructor index functions of datatype sorts (`smt.datatypes "axioms"`). -/
  ctorIdxSyms : Std.HashMap String String := {}
  /-- Enumeration sorts with their exhaustiveness fact (`exhaustivenessFact`, a proof of
  `∀ x, x = c₁ ∨ … ∨ x = cₙ`) and constructor symbols (`enumInstance`). -/
  enumExh : Std.HashMap String (Expr × Array String) := {}
  /-- Local (non-bound) functions encoded first-order, by their Lean type (`normType`; see
  `fvarSym`). -/
  localFuns : Std.HashMap Expr (Array Expr) := {}
  /-- Function types whose sort was declared since the last `flushFunSorts`. -/
  pendingFunTys : Array Expr := #[]
  /-- Proved facts added by handlers (`addFact`), translated with the problem's facts. -/
  extraFacts : Array Expr := #[]
  /-- `@[smt_inline]` equations used by the translation (the replay rewrites with them). -/
  usedInlines : Array Name := #[]
  /-- Replay rewrite rules and tactics of the theories active in the problem (set by the tactic
  before the translation; `Mono.theoryContributions`). -/
  replayRules : Array Name := #[]
  replayTactics : Array String := #[]
  /-- the quantifiers below the prenex binders of the facts, by bound variable (`QuantInfo`) -/
  quants : Std.HashMap String QuantInfo := {}
  /-- Conversion symbols between two sorts of definitionally equal types (`castTo`): (from, to)
  ↦ (conversion, inverse). -/
  casts : Std.HashMap (SExpr × SExpr) (String × String) := {}
  /-- The axioms of the conversions sent so far (`castTo`). -/
  castAxioms : Std.HashSet SExpr := {}
  /-- The functions that `OfNat.ofNat` applications with a non-literal value were unfolded to
  (`UInt32.ofNat` from `UInt32.instOfNat n`; `ofNatUnfold?`), and the ground literals of other
  types than the native ones, translated as constants: each literal whose instance unfolds to
  one of the functions gets the proved link `lit = f k` (`addOfNatLinks`). -/
  ofNatFuns : Std.HashSet Name := {}
  ofNatLits : Array Expr := #[]
  ofNatLinked : Std.HashSet Expr := {}

abbrev TransM := StateRefT TransState MetaM

register_option smt.datatypes : String := {
  defValue := "axioms"
  descr := "encoding of (non-indexed, non-nested) inductive types: `axioms` (abstract sort plus \
    constructor distinctness and injectivity axioms, which `grind` replays natively, and the \
    proved exhaustiveness of enumerations), `smt` (SMT-LIB datatypes: also exhaustiveness and \
    acyclicity, which the replay cannot use; enumerations get the `axioms` encoding), or \
    `none` (abstract sort, constructors are plain uninterpreted functions). See \
    `smt.datatypesLibrary` for which types"
}

register_option smt.matchEqns : Bool := {
  defValue := true
  descr := "give the solver the equations of the `match`es of the problem (`addMatchEqns`)"
}

register_option smt.datatypesLibrary : Bool := {
  defValue := false
  descr := "apply `smt.datatypes` also to inductive types declared in `Init`/`Std`/`Lean` \
    (`List`, `Option`, `Prod`, …); by default these stay abstract sorts and the solver only \
    knows their `@[smt]` lemmas"
}

/-- A theory handler for terms (the original interface; see `SmtHandler`). It receives the
recursive translator. `none` = not mine. -/
abbrev TermHandler := (Expr → TransM SExpr) → Expr → TransM (Option SExpr)
/-- A theory handler for types. It receives the recursive sort translator. -/
abbrev SortHandler := (Expr → TransM SExpr) → Expr → TransM (Option SExpr)

/-- What a programmatic handler (`SmtHandler`) gets from the translator. -/
structure HandlerCtx where
  /-- the term translator (for subterms) -/
  trans : Expr → TransM SExpr
  /-- the sort translator (consults `@[smt_sort]` templates and sort handlers) -/
  transSort : Expr → TransM SExpr

/--
A programmatic term handler, registered with `@[smt_handler c₁ c₂ …]` (called only for
applications of the constants `cᵢ`; with no constants, for every term). It returns the SMT-LIB
translation of the term, or `none` (not mine). It can add *proved* facts to the problem with
`Smgmt.addFact`: they are translated and named like hypotheses, so that the solver's instances of
them are replayed by the reconstruction. (`auxAsserts` are unproved and unnamed: only for facts
that `grind` knows anyway.)
-/
abbrev SmtHandler := HandlerCtx → Expr → TransM (Option SExpr)

/-- Add the proved fact `proof : P` (a closed proposition, possibly with leading `∀`s) to the
problem being translated (for handlers). -/
def addFact (proof : Expr) : TransM Unit := do
  let ty ← instantiateMVars (← inferType proof)
  for p in (← get).extraFacts do
    if (← instantiateMVars (← inferType p)) == ty then return
  modify fun st => { st with extraFacts := st.extraFacts.push proof }

/-! ## Handler registration -/

/-- `SmtHandler`s: (declaration, the constants it handles; empty = all terms). The handler
registries are scoped extensions, like those of `@[smt]` and `@[smt_op]`: `attribute [local
smt_handler c] h` ends with its section, `scoped` is active in its namespace and after `open`,
and only global registrations are exported to importing files. -/
initialize smtHandlerExt :
    SimpleScopedEnvExtension (Name × Array Name) (Array (Name × Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := Array.push
  }

syntax (name := smt_handler) "smt_handler" (ppSpace ident)* : attr

initialize registerBuiltinAttribute {
  name := `smt_handler
  descr := "register a `Smgmt.SmtHandler` (for applications of the given constants) used by the \
    `smt` tactic's translator"
  add := fun decl stx kind => do
    let cs ← stx[1].getArgs.mapM fun id => Elab.realizeGlobalConstNoOverloadWithInfo id
    smtHandlerExt.add (decl, cs) kind
}

/-- The `SmtHandler`s for applications of `c` (and those for all terms). -/
def getSmtHandlers (c : Option Name) : MetaM (Array SmtHandler) := do
  let mut hs := #[]
  for (n, cs) in smtHandlerExt.getState (← getEnv) do
    if cs.isEmpty || c.any cs.contains then
      hs := hs.push (← unsafe evalConstCheck SmtHandler ``SmtHandler n)
  return hs

/-- `TermHandler`s (scoped, as `smtHandlerExt`). -/
initialize termHandlerExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := Array.push
  }

/-- `SortHandler`s (scoped, as `smtHandlerExt`). -/
initialize sortHandlerExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension {
    initial := #[]
    addEntry := Array.push
  }

initialize registerBuiltinAttribute {
  name := `smt_term_handler
  descr := "register a `Smgmt.TermHandler` used by the `smt` tactic's translator"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    termHandlerExt.add decl kind
}

initialize registerBuiltinAttribute {
  name := `smt_sort_handler
  descr := "register a `Smgmt.SortHandler` used by the `smt` tactic's translator"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    sortHandlerExt.add decl kind
}

def getTermHandlers : MetaM (Array TermHandler) := do
  let env ← getEnv
  (termHandlerExt.getState env).mapM fun n =>
    unsafe evalConstCheck TermHandler ``TermHandler n

def getSortHandlers : MetaM (Array SortHandler) := do
  let env ← getEnv
  (sortHandlerExt.getState env).mapM fun n =>
    unsafe evalConstCheck SortHandler ``SortHandler n

/-! ## Utilities -/

/-- SMT-LIB reserved words and theory symbols that a sanitised Lean name could clash with. -/
def reservedSymbols : Std.HashSet String := .ofList [
  "true", "false", "not", "and", "or", "xor", "=>", "=", "distinct", "ite", "let", "forall",
  "exists", "match", "par", "as", "_", "!", "Int", "Bool", "Real", "div", "mod", "abs", "-",
  "+", "*", "/", "<", "<=", ">", ">=", "select", "store", "to_real", "to_int", "is_int",
  "NUMERAL", "DECIMAL", "STRING", "BINARY", "HEXADECIMAL",
  -- commands and further reserved words
  "assert", "check-sat", "declare-fun", "declare-sort", "declare-const", "define-fun",
  "declare-datatype", "declare-datatypes", "define-sort", "push", "pop", "exit",
  "lambda", "is", "const",
  -- built-in sorts of the theories cvc5 / z3 load under `(set-logic ALL)`
  "String", "RegLan", "Array", "Seq", "Set", "Bag", "BitVec", "FloatingPoint", "Float16",
  "Float32", "Float64", "Float128", "RoundingMode", "Tuple", "UnitTuple", "Relation", "Table",
  "Nullable", "FiniteField", "Char", "Unit",
  -- theory function symbols without a dotted prefix
  "concat", "extract", "repeat", "union", "intersection", "setminus", "member", "singleton",
  "insert", "complement", "subset", "card", "choose", "iand", "int2bv", "bv2nat", "nat2bv",
  "pi", "exp", "sin", "cos", "tan", "sqrt", "divisible", "re.none", "re.all", "re.allchar",
  "char", "tuple", "nullable.null", "witness", "seq.empty", "set.empty", "bag.empty",
  "RNE", "RNA", "RTP", "RTN", "RTZ", "roundNearestTiesToEven", "roundNearestTiesToAway",
  "roundTowardPositive", "roundTowardNegative", "roundTowardZero", "fp", "to_fp",
  "to_fp_unsigned", "real.pi"]

/-- Prefixes of theory symbol families (`str.len`, `seq.nth`, `set.union`, `bvadd`, `fp.add` …). -/
def reservedPrefixes : List String := [
  "str.", "seq.", "re.", "set.", "bag.", "rel.", "table.", "fp.", "ff.", "int.", "real.",
  "tuple.", "nullable.", "char.", "array.", "bv", "@", "."]

def isReservedSymbol (s : String) : Bool :=
  reservedSymbols.contains s || reservedPrefixes.any (s.startsWith ·)

/-- A symbol for `base` that is not in `used`: sanitised (`sanitizeSymbol`, so without `!`), not
reserved, with the least suffix `_i` that makes it new. -/
def freshSymbol (used : Std.HashSet String) (base : String) : String := Id.run do
  let base := sanitizeSymbol base
  let base := if isReservedSymbol base then "s_" ++ base else base
  let mut n := base
  let mut i := 0
  while used.contains n do
    i := i + 1
    n := s!"{base}_{i}"
  return n

/--
A new symbol of the script for `base`, registered in `usedNames`. Every symbol of the script that
is not a bound variable comes from here, whether it is made from a user's name or generated
(labels, `lam`, `ap_…`, `cast_…`): one registry, first come first served, so no two things share
a symbol, whatever the order in which they are named. Bound variables are named apart by their
`!` (`boundVarName`, `axVar`), which these symbols never contain.
-/
def freshName (base : String) : TransM String := do
  let n := freshSymbol (← get).usedNames base
  modify fun s => { s with usedNames := s.usedNames.insert n }
  return n

/-- The name of a new variable bound by a quantifier of the problem (a fact's prenex binder, a
nested quantifier, a binder of a β-axiom) with user name `n`: `n!k`, `n` sanitised (without
`!`), `k` the translation's counter (`Reconstruct.SkMap.counter?` reads it back). Distinct from
every other bound variable (by `k`), from the variables of the encoding's axioms (`axVar`: no
digits after the `!`) and from every symbol of the registry (`freshName`: no `!`). -/
def boundVarName (n : String) : TransM String := do
  let st ← get
  modify fun st => { st with counter := st.counter + 1 }
  return s!"{sanitizeSymbol n}!{st.counter}"

/-- The `i`-th variable of an axiom of the encoding (range, constructor, selector and
applicator axioms): `x{i}!`, which no symbol of the registry (no `!`) and no `boundVarName`
(digits after the `!`) can be. A plain `x0` captured a local function `x0 : Nat → Nat` in its
range axiom `(forall ((x0 Int)) (>= (x0 x0) 0))`. -/
def axVar (i : Nat) : SExpr := .atom s!"x{i}!"

def isBoundFVar (e : Expr) : TransM Bool := do
  let b := (← get).bound
  return e.hasAnyFVar (b.contains ·)

def isGround (e : Expr) : TransM Bool := do
  if e.hasLooseBVars || e.hasMVar then return false
  return !(← isBoundFVar e)

/-- The quantifier-bound variables `e` depends on (with those their types depend on), in context
order: `mkLambdaFVars (← boundFVarsOf e) …` closes a fact about `e`. -/
def boundFVarsOf (e : Expr) : TransM (Array Expr) := do
  let bound := (← get).bound
  let mut todo := (collectFVars {} e).fvarIds.filter bound.contains
  let mut bvs : Array FVarId := #[]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if bvs.contains x then continue
    bvs := bvs.push x
    todo := todo ++ (collectFVars {} (← x.getType)).fvarIds.filter bound.contains
  let lctx ← getLCtx
  return (bvs.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index).map mkFVar

def throwUnsupported (e : Expr) (why : String := "") : TransM α := do
  throwError "smt: cannot translate {indentExpr e}{if why.isEmpty then "" else "\n" ++ why}"

def isNatType (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isConstOf ``Nat

def isIntType (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isConstOf ``Int

/-- `Rat`, encoded as SMT `Real` (`ratApp?`). -/
def isRatType (ty : Expr) : MetaM Bool := do
  return (← whnfR ty).isConstOf ``Rat

/-- The width `w` of `BitVec w` for a numeral `w > 0` (SMT-LIB has no bitvectors of width 0). -/
def bitVecWidth? (ty : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR ty
  unless ty.isAppOfArity ``BitVec 1 do return none
  let some w ← evalNat (← instantiateMVars ty.appArg!) |>.run | return none
  return if w == 0 then none else some w

/-- The SMT-LIB sort `(_ BitVec w)`. -/
def bvSort (w : Nat) : SExpr := .list [.atom "_", .atom "BitVec", SExpr.num w]

/-- The SMT-LIB bitvector constant `(_ bvN w)` (`n` taken modulo `2 ^ w`, as Lean's literals). -/
def bvLit (w n : Nat) : SExpr := .list [.atom "_", .atom s!"bv{n % 2 ^ w}", SExpr.num w]

def isArithType (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  return ty.isConstOf ``Nat || ty.isConstOf ``Int

/-- Is `ty` (up to reducible whnf) a universe of *types*, `Sort u` other than `Prop`? A binder
over `Prop` ranges over propositions, which are values (SMT `Bool`); one over `Type u` does not. -/
def isTypeUniverse (ty : Expr) : MetaM Bool := do
  let ty ← whnfR ty
  return ty.isSort && !ty.isProp

/-- Is `e` a proposition (its type is `Prop`)? -/
def isProp' (e : Expr) : MetaM Bool := do
  try Meta.isProp e catch _ => return false

/-! ## Sorts -/

def boolSort : SExpr := .atom "Bool"
def intSort : SExpr := .atom "Int"
def realSort : SExpr := .atom "Real"

private def typeDisplayName (ty : Expr) : MetaM String := do
  let s := toString (← ppExpr ty)
  let s := s.replace " " "_"
  return if s.length > 40 then (s.take 40).toString else s

/-- Wrap a translation of a `Nat`-typed quantified variable with its guard. -/
def natGuard (x : SExpr) : SExpr := .list [.atom ">=", x, .atom "0"]

/-- The ground terms of `t` whose head symbol has a result sort in `resSort` (with the sort);
`bound`: the quantifier- and `let`-bound variables in scope. -/
partial def groundTermsOf (resSort : Std.HashMap String String) (bound : List String) (t : SExpr)
    (acc : Array (SExpr × String)) : Array (SExpr × String) :=
  match t with
  | .atom a => if bound.contains a then acc else match resSort[a]? with
    | some srt => acc.push (t, srt)
    | none => acc
  | .list xs =>
    let binder? : Option (List String × List SExpr) := match xs with
      | .atom q :: .list bs :: rest =>
        if q == "forall" || q == "exists" || q == "let" then
          some (bs.filterMap (fun | .list (.atom v :: _) => some v | _ => none), rest)
        else none
      | _ => none
    match binder? with
    | some (names, rest) => rest.foldl (fun acc x => groundTermsOf resSort (names ++ bound) x acc) acc
    | none =>
      -- (the head is a function symbol, not a term)
      let acc := match xs with
        | .atom _ :: args => args.foldl (fun acc x => groundTermsOf resSort bound x acc) acc
        | _ => xs.foldl (fun acc x => groundTermsOf resSort bound x acc) acc
      match xs with
      | .atom f :: _ :: _ =>
        match resSort[f]? with
        | some srt => if !t.anyAtom (bound.contains ·) then acc.push (t, srt) else acc
        | none => acc
      | _ => acc

/-- The ground guards of the `Nat` fields of SMT-LIB datatypes (`TransState.dtNatSels`): for each
ground term `t` of the problem (`terms`, the assertions; a declared constant, or an application of
a declared function without quantifier-bound variables) whose sort `D` has them,
`is-c t → sel t ≥ 0`. Such a term is the translation of a Lean term, whose `Nat` fields are
non-negative. Not for all arguments of a function (`∀ xs, is-c (f xs) → sel (f xs) ≥ 0`): they
range over the datatype's junk too (`(some (- 1))`), which a lemma can relate to the result
(`∀ a, getD none a = a`: `unsat`). One level: the fields of `(tail xs)` are not guarded; the
solver's models may have negative `Nat`s there, which the counterexample check rejects. -/
def natFieldGuards (decls terms : Array SExpr)
    (dtNatSels : Std.HashMap String (Array (String × String))) : Array SExpr := Id.run do
  if dtNatSels.isEmpty then return #[]
  let mut resSort : Std.HashMap String String := {}
  let mut out : Array SExpr := #[]
  let mut seen : Std.HashSet SExpr := {}
  for d in decls do
    if let .list [.atom "declare-fun", .atom f, .list _, .atom srt] := d then
      if dtNatSels.contains srt then resSort := resSort.insert f srt
  let mut found : Array (SExpr × String) := #[]
  for t in terms do found := groundTermsOf resSort [] t found
  for (t, srt) in found do
    if seen.contains t then continue
    seen := seen.insert t
    let some sels := dtNatSels[srt]? | continue
    let gs := sels.toList.map fun (c, sel) =>
      SExpr.list [.atom "=>", .list [.list [.atom "_", .atom "is", .atom c], t], natGuard (.list [.atom sel, t])]
    out := out.push (match gs with | [g] => g | gs => .list (.atom "and" :: gs))
  return out

/-- Is `n` declared in the Lean core library (`Init`, `Std`, `Lean`)? -/
def isLibraryDecl (n : Name) : CoreM Bool := do
  let env ← getEnv
  match env.getModuleIdxFor? n with
  | none => return false
  | some idx =>
    let some m := env.header.moduleNames[idx.toNat]? | return false
    return [`Init, `Std, `Lean].contains m.getRoot

/-- The fields of a constructor type `∀ fields, I params` (params already instantiated), or
`none` if some field is implicit, dependent, a proof or a type, or mentions the inductive `I`
other than as exactly `self` (the type being encoded). -/
partial def ctorFields? (I : Name) (self : Expr) (cty : Expr) :
    MetaM (Option (Array (Name × Expr))) := go cty #[]
where
  go (cty : Expr) (acc : Array (Name × Expr)) : MetaM (Option (Array (Name × Expr))) := do
    match cty with
    | .forallE n d b bi =>
      if !bi.isExplicit || b.hasLooseBVars || d.hasLooseBVars then return none
      let dW ← whnfR d
      if dW.isSort || (← isProp' d) then return none
      if dW != self && ((d.find? (·.isConstOf I)).isSome || (dW.find? (·.isConstOf I)).isSome) then
        return none
      go b (acc.push (n, d))
    | _ => return if (← whnfR cty) == self then some acc else none

def mkAnd : List SExpr → SExpr
  | [] => .atom "true"
  | [a] => a
  | as => .list (.atom "and" :: as)

def mkImp (hyps : List SExpr) (b : SExpr) : SExpr :=
  if hyps.isEmpty then b else .list [.atom "=>", mkAnd hyps, b]

/-- Number of explicit `∀` binders of a constant's type (syntactic arity). -/
def constArity (ty : Expr) : Nat :=
  match ty with
  | .forallE _ _ b _ => constArity b + 1
  | _ => 0

/-- Binder infos of the leading binders. -/
def binderInfos (ty : Expr) : List BinderInfo :=
  match ty with
  | .forallE _ _ b bi => bi :: binderInfos b
  | _ => []

/-- For each of the first `n` binders of the type `ty` (and, at index `n`, the type after them):
the earlier binders its type mentions (syntactically; see `valSortDeps`). -/
def sortDeps (ty : Expr) (n : Nat) : Array (Array Nat) := Id.run do
  let mut out := #[]
  let mut t := ty
  for i in [0:n + 1] do
    let d := if i < n then (match t with | .forallE _ d _ _ => d | _ => .sort .zero) else t
    out := out.push (((List.range i).filter fun j => d.hasLooseBVar (i - 1 - j)).toArray)
    if let .forallE _ _ b _ := t then t := b else if i < n then t := .sort .zero
  return out

/-- The value positions `vals` of the application `c args` that the type of a later value argument
or of the result mentions, with the other arguments instantiated and β-reduced (`n` for
`f (n : Nat) (i : Fin n)`; not the discriminant `x` of a matcher application whose motive is
constant: `motive x` is then `Nat`). -/
partial def valSortDeps (c : Name) (us : List Level) (args : Array Expr) (vals : Array Nat) :
    MetaM (Array Nat) := do
  let cinfo ← getConstInfo c
  go (cinfo.type.instantiateLevelParams cinfo.levelParams us) 0 #[] #[]
where
  go (ty : Expr) (i : Nat) (xs : Array (Nat × Expr)) (acc : Array Nat) : MetaM (Array Nat) := do
    let mentioned (t : Expr) (acc : Array Nat) : MetaM (Array Nat) := do
      let t ← Core.betaReduce t
      return acc ++ xs.filterMap fun (j, x) =>
        if t.containsFVar x.fvarId! && !acc.contains j then some j else none
    if h : i < args.size then
      let ty ← if ty.isForall then pure ty else whnf ty
      let .forallE n d b _ := ty | return acc
      if vals.contains i then
        let acc ← mentioned d acc
        withLocalDeclD n d fun x => go (b.instantiate1 x) (i + 1) (xs.push (i, x)) acc
      else go (b.instantiate1 args[i]) (i + 1) xs acc
    else mentioned ty acc

/-- `fun (x₁ : d₁) … (xₙ : dₙ) => head x₁ … xₙ` (the `dᵢ` are closed). -/
def mkKeyLambda (head : Expr) (doms : Array Expr) : Expr := Id.run do
  let n := doms.size
  let mut body := mkAppN head ((List.range n).map fun i => mkBVar (n - 1 - i)).toArray
  for i in [0:n] do
    body := .lam `x doms[n - 1 - i]! body .default
  return body

/-- For a type `ty` (in reducible whnf, a constant application) that is a non-dependent
function type (from a value domain) only up to unfolding `def`s (`def IntFn := Int → Int`, also
`def F := IntFn`): `ty` with its head definition unfolded once. `none` for any other type
(`def MyInt := Int` stays an abstract sort: Lean does not unfold a `def` by itself) and for a
type with an `@[smt_sort]` template (`def Mem := Int → Int` with `(Array Int Int)`). -/
def defFunType? (ty : Expr) : MetaM (Option Expr) := withTransparency .default do
  let .const c _ := ty.getAppFn | return none
  if (← getTheoryState).sortTmpl.contains c then return none
  let .forallE _ dom cod _ ← whnf ty | return none
  if cod.hasLooseBVars || (← isProp' dom) then return none
  unfoldDefinition? ty

/-- A type with its reducible definitions unfolded, at the head and in type arguments and
non-dependent function domains/codomains (`abbrev State := List (Var × Val)`: `State`,
`List (Var × Val)` and `Option State` vs. `Option (List (Var × Val))` must be one sort each,
otherwise terms that Lean identifies by unfolding get different SMT sorts — an ill-sorted `ite`
or `=`). Value arguments (`Fin n`) are left alone. So are `def`s, except a non-dependent function
type behind one (`defFunType?`): Lean unfolds `def IntFn := Int → Int` to type-check `f x` for
`f : IntFn`, so `IntFn` must be a function sort (with an applicator), and the one of `Int → Int`.
With `defFuns := false`, only reducible definitions are unfolded (the type arguments of keys,
`normKeyArg`: `grind` identifies `@g St x` with `@g (List Int) x`, not `@g IntFn f` with
`@g (Int → Int) f`). -/
partial def normType (ty : Expr) (defFuns := true) : MetaM Expr := do
  let ty ← whnfR (← instantiateMVars ty).cleanupAnnotations
  match ty with
  | .forallE n d b bi =>
    if b.hasLooseBVars then return ty
    return .forallE n (← normType d defFuns) (← normType b defFuns) bi
  | _ =>
    let fn := ty.getAppFn
    unless fn.isConst do return ty
    if defFuns && !ty.hasLooseBVars && !ty.hasMVar then
      if let some ty' ← defFunType? ty then return ← normType ty'
    let args ← ty.getAppArgs.mapM fun a => do
      if a.hasLooseBVars || a.hasMVar then return a
      let isTy ← (try return (← whnfR (← inferType a)).isSort catch _ => pure false)
      if isTy then normType a defFuns else return a
    return mkAppN fn args

/-- A type or instance argument of a function symbol's key (`mkAbstractedKey`) with its types up
to reducible unfolding (`normType (defFuns := false)`; in an instance, its type arguments): with
`abbrev St := List Int`, `@g St xs` and `@g (List Int) ys` (also `xs ++ ys` at `St`, whose
instance is `@instHAppendOfAppend St …`) are one symbol, as they are one sort. Other arguments
(values, propositions) are left alone. -/
partial def normKeyArg (a : Expr) (inst : Bool := false) : MetaM Expr := do
  if a.hasLooseBVars || a.hasMVar then return a
  if inst then
    -- an instance `c args`: its type and instance arguments (by `c`'s binders)
    let .const c _ := a.getAppFn | return a
    let some ci := (← getEnv).find? c | return a
    let bis := binderInfos ci.type
    let args ← a.getAppArgs.mapIdxM fun i x => normKeyArg x (bis.getD i .default).isInstImplicit
    return mkAppN a.getAppFn args
  let some aTy ← (try some <$> inferType a catch _ => pure none) | return a
  let aTyW ← whnfR aTy
  if aTyW.isSort && !aTyW.isProp then return ← normType a (defFuns := false)
  return a

/-- A projection of a constructor application, reduced: `S.fᵢ ps (S.mk ps a₁ … aₙ) ys` (also a
class projection: `@Bg.wb node nset (Bg.mk wb member ax) n`) and `Expr.proj S i (S.mk …)` give
`aᵢ ys`. Purely syntactic (no unfolding: an instance constant such as `instHAdd` is not a
constructor application, so `a + b` stays as it is). -/
def projCtorReduce? (env : Environment) (e : Expr) : Option Expr := do
  let ctorField (s : Expr) (i : Nat) : Option Expr := do
    let .const c _ := s.getAppFn | none
    let some (.ctorInfo cv) := env.find? c | none
    guard (s.getAppNumArgs == cv.numParams + cv.numFields && i < cv.numFields)
    return s.getArg! (cv.numParams + i)
  match e with
  | .proj _ i s => ctorField s i
  | .app .. =>
    let .const f _ := e.getAppFn | none
    let info ← env.getProjectionFnInfo? f
    let args := e.getAppArgs
    guard (args.size > info.numParams)
    let s := args[info.numParams]!
    guard (s.getAppFn.constName? == some info.ctorName)
    let a ← ctorField s info.i
    return (mkAppN a (args.extract (info.numParams + 1) args.size)).headBeta
  | _ => none

/-- Reduce the projections of constructor applications in `e` (`projCtorReduce?`), e.g. those
of a class instance built by `{ wb := …, … }` (Veil's SCP: `(Background.mk bg.well_behaved …)
.well_behaved N` for `bg.well_behaved N`). Definitional; the translator would otherwise see two
different atoms (`Tests/ProjCtor.lean`). -/
def reduceProjCtors (e : Expr) : CoreM Expr := do
  let env ← getEnv
  if (e.find? fun x => (projCtorReduce? env x).isSome).isNone then return e
  Core.transform e (post := fun x =>
    return match projCtorReduce? env x with
      | some x' => .visit x'
      | none => .done x)

/-- `x = c₁ ∨ … ∨ x = cₙ` (or `x = c₁` for one constructor) closed by `rfl` at the disjunct
whose sides are definitionally equal (a goal of `cases x`), or `none`. -/
partial def proveDisjRefl (t : Expr) : MetaM (Option Expr) := do
  if let some (a, b) := t.app2? ``Or then
    if let some p ← proveDisjRefl a then return some (← mkAppOptM ``Or.inl #[a, b, p])
    let some p ← proveDisjRefl b | return none
    return some (← mkAppOptM ``Or.inr #[a, b, p])
  let some (_, l, r) := t.eq? | return none
  if ← isDefEq l r then return some (← mkEqRefl l) else return none

/--
Exhaustiveness of an enumeration `ty` (an inductive type whose constructors `ctors`, applied to
the parameters, have no fields), as a *proved* fact: `∀ x : ty, x = c₁ ∨ … ∨ x = cₙ`, proved by
`cases x` and `rfl`. `datatypeSort` sends injectivity and distinctness as axioms that `grind`
knows, but not this: `grind` does not case-split on a variable of an inductive type by itself,
and without it `m ≠ .A → m ≠ .B → m = .C` was `sat` (a protocol VC). Its instances
are ground disjunctions, which the replay uses like those of any fact (`Tests/Exhaustive.lean`).

Not for other inductive types: `∀ x, (∃ ys, x = c ys) ∨ …` would be skolemised by the solver, and
those instances cannot be replayed; structure eta `∀ x, x = mk x.1 … x.n` is definitional, so
`grind` reduces its instances to `True` (measured: the solver proves `s.1 = t.1 → s.2 = t.2 →
s = t` with it, the replay fails).
-/
def exhaustivenessFact (ty : Expr) (ctors : Array Expr) : MetaM (Option Expr) := do
  if ctors.isEmpty then return none
  let stmt ← withLocalDeclD `x ty fun x => do
    let eqs ← ctors.mapM (mkEq x)
    mkForallFVars #[x] (eqs.pop.foldr Lean.mkOr eqs.back!)
  let mv ← mkFreshExprMVar stmt
  let (x, g) ← mv.mvarId!.intro1
  for sg in ← g.cases x do
    let some p ← proveDisjRefl (← instantiateMVars (← sg.mvarId.getType)) | return none
    sg.mvarId.assign p
  let pf ← instantiateMVars mv
  if pf.hasExprMVar then return none
  return some (← mkExpectedTypeHint pf stmt)

mutual

partial def transSort (ty : Expr) : TransM SExpr := do
  let ty ← instantiateMVars ty
  let ty := ty.cleanupAnnotations
  if ty.isProp then return boolSort
  let tyW ← whnfR ty
  if tyW.isConstOf ``Bool then return boolSort
  if tyW.isConstOf ``Int || tyW.isConstOf ``Nat then return intSort
  if tyW.isConstOf ``Rat then return realSort
  if let some w ← bitVecWidth? tyW then return bvSort w
  if let some s := (← get).sorts[ty]? then return s
  -- `@[smt_sort "tmpl"]` / `smt_theory … sort`
  if let some s ← templateSort? ty then
    modify fun st => { st with sorts := st.sorts.insert ty s }
    return s
  for h in ← getSortHandlers do
    if let some s ← h transSort ty then
      modify fun st => { st with sorts := st.sorts.insert ty s }
      return s
  -- one sort per type up to reducible unfolding (`normType`)
  let tyN ← normType ty
  if tyN != ty then
    let s ← transSort tyN
    modify fun st => { st with sorts := st.sorts.insert ty s }
    return s
  unless ← isGround ty do throwUnsupported ty "type depends on a bound variable"
  if let some s ← datatypeSort ty tyW then return s
  -- A non-dependent function type becomes an abstract sort with an applicator symbol.
  if let .forallE _ dom cod _ := tyW then
    if !cod.hasLooseBVars && !(← isProp' dom) then
      let d ← transSort dom
      let c ← transSort cod
      let nm ← freshName s!"Fun_{d}_{c}"
      let ap ← freshName s!"ap_{nm}"
      -- the applicator maps back to Lean application: key `fun (g : dom → cod) (x : dom) => g x`
      let apKey := Expr.lam `g ty (.lam `x dom (mkApp (mkBVar 1) (mkBVar 0)) .default) .default
      modify fun st => { st with
        decls := st.decls.push (.list [.atom "declare-sort", .atom nm, .atom "0"])
          |>.push (.list [.atom "declare-fun", .atom ap, .list [.atom nm, d], c])
        sorts := st.sorts.insert ty (.atom nm)
        applies := st.applies.insert nm ap
        symFuns := st.symFuns.insert ap { name := ap, key := apKey, arity := 2 }
        pendingFunTys := st.pendingFunTys.push ty }
      if ← isNatType cod then
        let ax : SExpr := .list [.atom "forall", .list [.list [axVar 0, .atom nm], .list [axVar 1, d]],
            .list [.atom ">=", .list [.atom ap, axVar 0, axVar 1], .atom "0"]]
        modify fun st => { st with auxAsserts := st.auxAsserts.push ax }
      return .atom nm
  let nm ← freshName (← typeDisplayName ty)
  modify fun st => { st with
    decls := st.decls.push (.list [.atom "declare-sort", .atom nm, .atom "0"])
    sorts := st.sorts.insert ty (.atom nm) }
  return .atom nm

/-- The sort of a type `c args` whose constant has an `@[smt_sort]` template: `$i` is the
translation of the `i`-th explicit argument. -/
partial def templateSort? (ty : Expr) : TransM (Option SExpr) := do
  let tmplOf (t : Expr) : TransM (Option (Name × String)) := do
    let .const c _ := t.getAppFn | return none
    return ((← getTheoryState).sortTmpl[c]?).map (c, ·)
  let (t, some (c, tmpl)) ← (do
      if let some r ← tmplOf ty then return (ty, some r)
      let tyW ← whnfR ty
      return (tyW, ← tmplOf tyW)) | return none
  let bis := binderInfos (← getConstInfo c).type
  let mut args := #[]
  for i in [0:t.getAppNumArgs] do
    if (bis.getD i .default).isExplicit then args := args.push (← transSort (t.getArg! i))
  match instTemplate tmpl args none with
  | .ok s => return some s
  | .error e => throwError "smt: sort template of `{c}`: {e}"

/--
Constructor facts for a (non-indexed, non-nested, non-mutual) inductive type `I params`; which
inductives qualify and how they are encoded is set by `smt.datatypes` / `smt.datatypesLibrary`.
Each Lean constructor becomes an SMT function symbol (key lambda `fun fields => @I.c params
fields`, so that solver terms map back), each field a selector; for a *structure* the projections
are translated as the selectors (see `datatypeApp?`).

* `axioms` (default): `I params` is an abstract sort, and the solver gets the axioms
  `∀ xs, sel_i (c xs) = x_i` (injectivity, and projections of constructors) and distinctness of
  constructors: `∀ xs, idx (c_k xs) = k` for a fresh `idx` (the translation of `I.ctorIdx`), and
  `(distinct c₁ … cₙ)` for an enumeration. These are facts `grind` knows natively (verified for
  `grind (ematch := 0)`), so they are sent without a Lean proof and the replay needs nothing for
  them. An enumeration also gets exhaustiveness, `∀ x, x = c₁ ∨ … ∨ x = cₙ`, as a *proved* fact
  (`exhaustivenessFact`, `addFact`), whose instances the replay uses.
* `smt`: an SMT-LIB datatype (except for enumerations, which get the axioms and the
  exhaustiveness fact: the solver then knows everything the datatype would tell it, and its
  refutations replay). The solver then also knows exhaustiveness, acyclicity and structure
  eta, which `grind (ematch := 0)` does not (refutations using them are not replayable), and
  cvc5's datatype reasoning instantiates quantifiers over the sort with many constructor terms
  (lean-smt's `sum_succ`: >400 instead of 187 instances, the replay then fails).
-/
partial def datatypeSort (ty tyW : Expr) : TransM (Option SExpr) := do
  let .const I us := tyW.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? I | return none
  let opts ← getOptions
  let mode := smt.datatypes.get opts
  unless mode == "axioms" || mode == "smt" do return none
  if !smt.datatypesLibrary.get opts && (← isLibraryDecl I) then return none
  if iv.numIndices != 0 || iv.isNested || iv.all.length != 1 || iv.isUnsafe then return none
  if iv.ctors.isEmpty then return none
  let params := tyW.getAppArgs
  if params.size != iv.numParams then return none
  if (← isClass? tyW).isSome then return none
  -- Prop-valued inductives are predicates, not sorts
  if ← isProp' tyW then return none
  let mut ctors : Array (Name × Array (Name × Expr)) := #[]
  for c in iv.ctors do
    let cinfo ← getConstInfo c
    let cty ← instantiateForall (cinfo.type.instantiateLevelParams cinfo.levelParams us) params
    let some fields ← ctorFields? I tyW cty | return none
    ctors := ctors.push (c, fields)
  let isSelf (d : Expr) : MetaM Bool := return (← whnfR d) == tyW
  -- SMT datatypes must be well-founded: some constructor has no recursive field
  unless ← ctors.anyM (fun (_, fs) => fs.allM fun (_, d) => return !(← isSelf d)) do return none
  -- sorts of the non-recursive fields first (they are declared before the datatype)
  let s0 ← get
  let fieldSorts? ← (try
      some <$> ctors.mapM fun (_, fs) => fs.mapM fun (_, d) => do
        if ← isSelf d then return none else return some (← transSort d)
    catch _ => pure none)
  let some fieldSorts := fieldSorts? | set s0; return none
  let dtName ← freshName (← typeDisplayName ty)
  let dt := SExpr.atom dtName
  let enum := ctors.all (·.2.isEmpty)
  -- an enumeration always gets the axioms (and the proved exhaustiveness fact): with them the
  -- solver knows all an SMT datatype tells it, and its refutations are replayable
  let axioms := mode == "axioms" || enum
  if axioms then
    modify fun st => { st with decls := st.decls.push (.list [.atom "declare-sort", dt, .atom "0"]) }
  let env ← getEnv
  let isStruct := isStructure env I && ctors.size == 1
  let projFns := if isStruct then (getStructureFields env I).map (getProjFnForField? env I) else #[]
  -- the constructor index (also the translation of Lean's `I.ctorIdx`, see `datatypeApp?`)
  let idx ← if axioms then some <$> freshName s!"{I}.ctorIdx" else pure none
  if let some idx := idx then
    modify fun st => { st with
      decls := st.decls.push (.list [.atom "declare-fun", .atom idx, .list [dt], intSort])
      ctorIdxSyms := st.ctorIdxSyms.insert dtName idx
      auxAsserts := st.auxAsserts.push (.list [.atom "forall", .list [.list [axVar 0, dt]],
        natGuard (.list [.atom idx, axVar 0])]) }
  let mut ctorDecls : Array SExpr := #[]
  let mut ctorNames : Array SExpr := #[]
  let mut axs : Array SExpr := #[]
  for h : ci in [0:ctors.size] do
    let (c, fs) := ctors[ci]
    let cName ← freshName c.toString
    ctorNames := ctorNames.push (.atom cName)
    let f : FunSym := { name := cName, key := mkKeyLambda (mkAppN (mkConst c us) params) (fs.map (·.2)),
                        arity := fs.size }
    let srts := (List.range fs.size).toArray.map fun i => (fieldSorts[ci]!)[i]!.getD dt
    let vars := (List.range fs.size).map axVar
    let binders := (vars.zip srts.toList).map fun (v, s) => SExpr.list [v, s]
    let app := SExpr.app cName vars
    -- `Nat` fields range over the non-negative integers only: without these guards, the
    -- selector axiom `sel (c x) = x` at a negative `x` contradicts `sel _ ≥ 0` below
    let mut natGuards : List SExpr := []
    for h : i in [0:fs.size] do
      if ← isNatType fs[i].2 then natGuards := natGuards ++ [natGuard vars[i]!]
    -- `∀ binders, guards → body` with trigger `c xs`
    let mkAx (body : SExpr) : SExpr := if binders.isEmpty then body else
      .list [.atom "forall", .list binders,
        .list [.atom "!", mkImp natGuards body, .atom ":pattern", .list [app]]]
    if axioms then
      modify fun st => { st with decls := st.decls.push (.list [.atom "declare-fun", .atom cName, .list srts.toList, dt]) }
      if let some idx := idx then
        axs := axs.push (mkAx (.list [.atom "=", .list [.atom idx, app], SExpr.int ci]))
    let mut sels : Array SExpr := #[]
    for h : i in [0:fs.size] do
      let (fn, d) := fs[i]
      let sName ← freshName s!"{c}.{fn}"
      sels := sels.push (.list [.atom sName, srts[i]!])
      if axioms then
        modify fun st => { st with decls := st.decls.push (.list [.atom "declare-fun", .atom sName, .list [dt], srts[i]!]) }
        axs := axs.push (mkAx (.list [.atom "=", .list [.atom sName, app], vars[i]!]))
      if isStruct then
        if let some (some pf) := projFns[i]? then
          let sKey := Expr.lam `x ty (mkApp (mkAppN (mkConst pf us) params) (mkBVar 0)) .default
          modify fun st => { st with
            selSyms := st.selSyms.insert (dtName, i) sName
            symFuns := st.symFuns.insert sName { name := sName, key := sKey, arity := 1 } }
      -- `Nat` fields: the selector is non-negative (on that constructor). Over an abstract sort
      -- (`axioms`), whose elements are Lean values, for all elements; over an SMT datatype,
      -- which also has `(c (- 1))`, only for the problem's terms of the sort (`natFieldGuards`;
      -- the universal guard made every such problem `unsat`)
      if ← isNatType d then
        let x := SExpr.atom "x"
        let g := natGuard (.list [.atom sName, x])
        if axioms then
          if ctors.size == 1 then
            axs := axs.push (.list [.atom "forall", .list [.list [x, dt]], g])
        else
          modify fun st => { st with
            dtNatSels := st.dtNatSels.insert dtName ((st.dtNatSels.getD dtName #[]).push (cName, sName)) }
    ctorDecls := ctorDecls.push (.list (.atom cName :: sels.toList))
    modify fun st => { st with
      ctorSyms := st.ctorSyms.insert (dtName, c) f
      symFuns := st.symFuns.insert cName f }
    if axioms then
      let selNames := sels.filterMap fun | .list [.atom n, _] => some n | _ => none
      modify fun st => { st with
        dtCtorSels := st.dtCtorSels.insert dtName ((st.dtCtorSels.getD dtName #[]).push (cName, selNames)) }
  if axioms && enum && ctors.size > 1 then
    axs := axs.push (.list (.atom "distinct" :: ctorNames.toList))
  -- exhaustiveness of an enumeration, as a proved fact (the solver's instances are replayed)
  if axioms && enum then
    try
      if let some pf ← exhaustivenessFact ty (ctors.map fun (c, _) => mkAppN (mkConst c us) params) then
        addFact pf
        modify fun st => { st with enumExh := st.enumExh.insert dtName (pf, ctorNames.filterMap fun
          | .atom a => some a | _ => none) }
    catch ex => trace[smgmt] "no exhaustiveness fact for {ty}: {ex.toMessageData}"
  unless axioms do
    modify fun st => { st with
      decls := st.decls.push (.list [.atom "declare-datatypes", .list [.list [dt, .atom "0"]],
        .list [.list ctorDecls.toList]]) }
  modify fun st => { st with sorts := st.sorts.insert ty dt, auxAsserts := st.auxAsserts ++ axs }
  return some dt

end

/-! ## Terms -/

/-- Declare an opaque constant for a ground term the translator does not interpret. -/
def opaqueConst (e : Expr) : TransM SExpr := do
  let ty ← inferType e
  let s ← transSort ty
  let base := match e with
    -- (without macro scopes: the name of a local that `cases`/`intro` made would depend on the
    -- macro-scope counter, i.e. on what ran before, and the same problem would get different
    -- scripts — no cached answer — in `auto`'s two routes; a protocol benchmark)
    | .fvar id => (do let d ← id.getDecl; pure d.userName.eraseMacroScopes.toString)
    | .const n _ => pure n.toString
    | _ => pure "t"
  let nm ← freshName (← base)
  modify fun st => { st with
    decls := st.decls.push (.list [.atom "declare-fun", .atom nm, .list [], s])
    symConsts := st.symConsts.insert nm e }
  if ← isNatType ty then
    modify fun st => { st with auxAsserts := st.auxAsserts.push (natGuard (.atom nm)) }
  return .atom nm

/-- The conversion symbols between the sorts `sa` (of `aTy`) and `se` (of `expTy`) of
definitionally equal types (`castTo`): `(cast, back)`, declared on first use. In Lean both are the
identity (key `fun x : aTy => x`), so they are inverse bijections. -/
def castSyms (aTy expTy : Expr) (sa se : SExpr) : TransM (String × String) := do
  if let some f := (← get).casts[(sa, se)]? then return f
  let decl (fromTy : Expr) (sf st : SExpr) : TransM String := do
    let nm ← freshName s!"cast_{sf}_{st}"
    let f : FunSym := { name := nm, key := .lam `x fromTy (mkBVar 0) .default, arity := 1 }
    modify fun s => { s with
      decls := s.decls.push (.list [.atom "declare-fun", .atom nm, .list [sf], st])
      symFuns := s.symFuns.insert nm f }
    return nm
  let c ← decl aTy sa se
  let b ← decl expTy se sa
  modify fun s => { s with casts := s.casts.insert (sa, se) (c, b) |>.insert (se, sa) (b, c) }
  return (c, b)

/--
The translation `s` of the term `a` at a position of type `expTy` (an argument whose parameter
has that type): `s` if the types are one sort, otherwise `(cast s)` (`castSyms`). Lean
type-checks such a position up to unfolding (`x : MyInt` in `@Eq Int x 5`, `f x` for
`f : Int → Int`, with `def MyInt := Int`), the translation identifies types only up to `normType`
(`MyInt` is an abstract sort): without the conversion the script was ill-sorted. The conversion
is uninterpreted, so the translation stays sound; the solver gets that it is injective,
`back (cast s) = s` (and non-negative into `Nat`), for a ground `a`, and for a non-ground one that
`cast` and `back` are inverse bijections (`∀ x, back (cast x) = x`, `∀ y, cast (back y) = y`,
guarded for a `Nat` side). These are true in Lean, where both are the identity: their instances
are `x = x`, and like the other `auxAsserts` they are not replayed. (Ground instances keep a
ground problem ground: its `sat` answers stay counterexamples.) So
`(x : MyInt) (h : @Eq Int x 5) : @Eq Int x 5` is proved. Types that cannot be translated: `s`
unchanged.
-/
def castTo (s : SExpr) (a expTy : Expr) : TransM SExpr := do
  let aTy := (← instantiateMVars (← inferType a)).cleanupAnnotations
  let expTy := (← instantiateMVars expTy).cleanupAnnotations
  if aTy == expTy || aTy.isProp || aTy.hasLooseBVars || expTy.hasLooseBVars then return s
  if (← whnfR aTy).isSort then return s
  let some sa ← (try some <$> transSort aTy catch _ => pure none) | return s
  let some se ← (try some <$> transSort expTy catch _ => pure none) | return s
  if sa == se then return s
  let (c, b) ← castSyms aTy expTy sa se
  let cs := SExpr.list [.atom c, s]
  let aNat ← isNatType aTy
  let eNat ← isNatType expTy
  let mut axs : Array SExpr := #[]
  if ← isGround a then
    axs := axs.push (.list [.atom "=", .list [.atom b, cs], s])
    if eNat then axs := axs.push (natGuard cs)
  else
    let x := SExpr.atom "x"
    let roundTrip (f g : String) (srt : SExpr) (isNat : Bool) : SExpr :=
      let fx := SExpr.list [.atom f, x]
      .list [.atom "forall", .list [.list [x, srt]],
        .list [.atom "!", mkImp (if isNat then [natGuard x] else [])
          (.list [.atom "=", .list [.atom g, fx], x]), .atom ":pattern", .list [fx]]]
    axs := #[roundTrip c b sa aNat, roundTrip b c se eNat]
    if eNat then axs := axs.push (.list [.atom "forall", .list [.list [x, sa]], natGuard (.list [.atom c, x])])
    if aNat then axs := axs.push (.list [.atom "forall", .list [.list [x, se]], natGuard (.list [.atom b, x])])
  for ax in axs do
    unless (← get).castAxioms.contains ax do
      modify fun st => { st with castAxioms := st.castAxioms.insert ax, auxAsserts := st.auxAsserts.push ax }
  return cs

/-- The types of the parameters of `fn` for the arguments `args`, each instantiated with the
earlier arguments (unfolding the type as Lean does to type-check the application). -/
def paramTypes (fn : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  try
    let mut ty ← inferType fn
    let mut out := #[]
    for a in args do
      ty ← if ty.isForall then pure ty else whnf ty
      let .forallE _ d b _ := ty | break
      out := out.push d
      ty := b.instantiate1 a
    return out
  catch _ => return #[]

/-- The type of the `i`-th parameter of `fn` for the arguments `args` (`paramTypes`). -/
def paramType? (fn : Expr) (args : Array Expr) (i : Nat) : MetaM (Option Expr) := do
  return (← paramTypes fn (args.extract 0 (i + 1)))[i]?

/-- `α`, `β`, `γ` (of `HAdd α β γ` etc.) are the same arithmetic type (`Int` or `Nat`). -/
def homArith (α β γ : Expr) : MetaM Bool := do
  let α ← whnfR α
  unless α.isConstOf ``Nat || α.isConstOf ``Int do return false
  return (← whnfR β) == α && (← whnfR γ) == α

/-- An integer numeral (as translated): its value. -/
def smtNumeral? : SExpr → Option Int
  | .atom a => a.toNat?.map Int.ofNat
  | .list [.atom "-", .atom a] => a.toNat?.map fun n => -(n : Int)
  | _ => none

/-- The key lambda of an application `c args` abstracting the positions `abs` (values and
proofs), with the binder types of `c`'s signature (they may depend on earlier binders: a proof
of `i < xs.size` on `xs` and `i`), and the other arguments up to reducible unfolding of their
types (`normKeyArg`). -/
partial def mkAbstractedKey (c : Name) (us : List Level) (args : Array Expr) (abs : Array Bool) :
    MetaM Expr := do
  let cinfo ← getConstInfo c
  go (cinfo.type.instantiateLevelParams cinfo.levelParams us) 0 #[] #[]
where
  go (ty : Expr) (i : Nat) (fvars appArgs : Array Expr) : MetaM Expr := do
    if h : i < args.size then
      let ty ← if ty.isForall then pure ty else whnf ty
      let .forallE n d b bi := ty | throwError "smt: unexpected type of `{c}`"
      if abs[i]! then
        withLocalDeclD n d.cleanupAnnotations fun x =>
          go (b.instantiate1 x) (i + 1) (fvars.push x) (appArgs.push x)
      else
        let a ← normKeyArg args[i] bi.isInstImplicit
        go (b.instantiate1 a) (i + 1) fvars (appArgs.push a)
    else mkLambdaFVars fvars (mkAppN (mkConst c us) appArgs)

/-- `Int.fdiv a b` (rounding down): `0` for `b = 0`, otherwise `div a b` for `b > 0` and
`div (-a) (-b)` for `b < 0` (SMT `div` is Euclidean: rounding down for a positive divisor). -/
def fdivS (a b : SExpr) : SExpr :=
  let neg (x : SExpr) : SExpr := .list [.atom "-", x]
  .list [.atom "ite", .list [.atom "=", b, .atom "0"], .atom "0",
    .list [.atom "ite", .list [.atom ">", b, .atom "0"], .list [.atom "div", a, b],
      .list [.atom "div", neg a, neg b]]]

/-- `Int.tdiv a b` (rounding toward zero), by the signs of `a` and `b`. -/
def tdivS (a b : SExpr) : SExpr :=
  let neg (x : SExpr) : SExpr := .list [.atom "-", x]
  let dv (x y : SExpr) : SExpr := .list [.atom "div", x, y]
  .list [.atom "ite", .list [.atom "=", b, .atom "0"], .atom "0",
    .list [.atom "ite", .list [.atom ">=", a, .atom "0"],
      .list [.atom "ite", .list [.atom ">", b, .atom "0"], dv a b, neg (dv a (neg b))],
      .list [.atom "ite", .list [.atom ">", b, .atom "0"], neg (dv (neg a) b), dv (neg a) (neg b)]]]

/-- `a == b` is `a = b` for every `BEq α` instance that is lawful (`LawfulBEq α`: the standard
ones of `Int`/`Nat`/`Bool`, `List Nat`'s; `grind` knows `beq_iff_eq` for those). Not for `Int`,
`Nat` and `Bool` regardless of the instance: a user's `BEq Nat` instance need not be lawful
(`⟨fun _ _ => false⟩`). -/
def beqIsEq (α inst : Expr) : MetaM Bool := do
  if α.hasLooseBVars || inst.hasLooseBVars then return false
  try
    let u ← getLevel α
    let some u := u.dec | return false
    return (← synthInstance? (mkApp2 (mkConst ``LawfulBEq [u]) α inst)).isSome
  catch _ => return false

/-- Matchers with more alternatives (or discriminants) than this get no equations. -/
def matchEqnsMaxAlts : Nat := 16

/--
The equations of a `match` (`Match.getEquationsFor`), as proved facts (`addFact`) for the
matcher application `e = m params motive discrs alts`: each equation
`∀ motive alts pvs, overlap → m motive pats alts = altᵢ pvs` instantiated at `e`'s parameters,
motive and alternatives, keeping its pattern variables and overlap premises as binders, and
generalised over the quantifier-bound variables the alternatives mention (`∀ σ op v₁ v₂, …` for
a `match` in the equation of a recursive function). The matcher itself stays uninterpreted (the
alternatives are lifted lambdas); with the equations the solver can evaluate it on constructor
and literal discriminants and split on the cases (`match x with | 0 => 1 | _ => x + n`).
`grind` knows `match` natively, so the replayed instances are plain facts for it.
-/
partial def addMatchEqns (e : Expr) (c : Name) (us : List Level) : TransM Unit := do
  let some info ← getMatcherInfo? c | return
  let args := e.getAppArgs
  if args.size != info.arity || info.numAlts > matchEqnsMaxAlts ||
    info.numDiscrs > 4 then return
  let motivePos := info.getMotivePos
  let altStart := info.getFirstAltPos
  let fixed : Array Nat := (List.range info.numParams).toArray.push motivePos ++
    (List.range info.numAlts).toArray.map (· + altStart)
  let cacheKey := mkAppN (mkConst c us) (fixed.map (args[·]!))
  if (← get).matchEqnsDone.contains cacheKey then return
  modify fun st => { st with matchEqnsDone := st.matchEqnsDone.insert cacheKey }
  let st ← get
  -- the quantifier-bound variables the fixed arguments mention (not proofs)
  let captured := (fixed.foldl (fun s i => collectFVars s args[i]!) {}).fvarIds.filter st.bound.contains
  if captured.any (st.bound[·]? == some "") then return
  let captured := (← getLCtx).sortFVarsByContextOrder captured
  let ys := captured.map mkFVar
  let some eqns ← (try some <$> Match.getEquationsFor c
      catch ex => do trace[smgmt] "no equations for {c}: {ex.toMessageData}"; pure none) | return
  for eqn in eqns.eqnNames do
    let s ← Meta.saveState
    try
      let thm ← mkConstWithFreshMVarLevels eqn
      let thmTy ← inferType thm
      let proof? ← do
        let (mvs, _, body) ← forallMetaTelescopeReducing thmTy
        let some (_, lhs, _) := body.eq? | pure none
        let lhsArgs := lhs.getAppArgs
        if !(lhs.isAppOf c && lhsArgs.size == args.size) then pure none else
        -- the binders at the fixed positions of the left-hand side, and their values
        let mut vals : Std.HashMap Nat Expr := {}
        let mut ok := true
        for i in fixed do
          let some k := mvs.idxOf? lhsArgs[i]! | ok := false; break
          unless ← isDefEq lhsArgs[i]! args[i]! do ok := false; break
          vals := vals.insert k args[i]!
        if !ok then pure none else
        let rec go (ty : Expr) (k : Nat) (appArgs rest : Array Expr) : MetaM Expr := do
          if k == mvs.size then return ← mkLambdaFVars rest (mkAppN thm appArgs)
          let .forallE n d b bi ← whnf ty | throwError "unexpected equation type"
          match vals[k]? with
          | some v => go (b.instantiate1 v) (k + 1) (appArgs.push v) rest
          | none => withLocalDecl n bi d fun y => go (b.instantiate1 y) (k + 1) (appArgs.push y) (rest.push y)
        some <$> go (← instantiateMVars thmTy) 0 #[] #[]
      let some pf := proof? |
        trace[smgmt] "equation {eqn} of {c}: unexpected form"; s.restore; continue
      let pf ← instantiateMVars (← mkLambdaFVars ys pf)
      if pf.hasMVar then
        trace[smgmt] "equation {eqn} of {c}: universe levels not determined"; s.restore; continue
      addFact pf
      let ty ← instantiateMVars (← inferType pf)
      modify fun st => { st with matchEqnTypes := st.matchEqnTypes.insert ty }
    catch ex =>
      trace[smgmt] "equation {eqn} of {c}: {ex.toMessageData}"
      s.restore

/-- `@OfNat.ofNat α n inst` with the instance unfolded (`UInt32.instOfNat n` gives
`UInt32.ofNat n`, `BitVec.instOfNat` gives `BitVec.ofNat w n`, `instOfNatNat n` gives `n`), raw
literals in the result as `OfNat` numerals; `none` if the instance does not unfold or gives an
`OfNat.ofNat` again. -/
def ofNatUnfold? (e : Expr) : MetaM (Option Expr) := do
  unless e.isAppOfArity ``OfNat.ofNat 3 do return none
  let some u ← unfoldProjInst? e | return none
  let u ← instantiateMVars u
  if u.isAppOf ``OfNat.ofNat then return none
  return some <| u.replace fun x => match x with
    | .lit (.natVal k) => some (mkNatLit k)
    | _ => none

/-- `op a b` on two `Nat` literals `a`, `b` (bitwise operations, shifts), if `op` gives a value. -/
def natLitOp (trans : Expr → TransM SExpr) (α β γ a b : Expr) (op : Nat → Nat → Option Nat) :
    TransM (Option SExpr) := do
  unless (← isNatType α) && (← isNatType β) && (← isNatType γ) do return none
  let some x := smtNumeral? (← trans a) | return none
  let some y := smtNumeral? (← trans b) | return none
  if x < 0 || y < 0 then return none
  return (op x.toNat y.toNat).map SExpr.num

mutual

/-- Uninterpreted application `c args` with `args.size = arity`. -/
partial def transConstApp (trans : Expr → TransM SExpr) (e : Expr) (c : Name) (us : List Level)
    (args : Array Expr) : TransM SExpr := do
  let cinfo ← getConstInfo c
  -- constructors of / projections out of types encoded as SMT datatypes
  if let some s ← datatypeApp? trans e cinfo args then return s
  let bis := binderInfos cinfo.type
  -- classify arguments: values (SMT arguments), proofs (erased), and the rest (the key)
  let mut valIdx : Array Nat := #[]
  let mut proofIdx : Array Nat := #[]
  for h : i in [0:args.size] do
    let a := args[i]
    let bi := bis.getD i .default
    let aTy ← inferType a
    let aTyW ← whnfR aTy
    if ← isProp' aTy then
      proofIdx := proofIdx.push i
      continue
    -- implicit/instance arguments and type arguments are part of the key
    -- (also type families: a `match` motive `fun _ => Option Val : Option Val → Type`, which is
    -- not a value — as one it became a function into a sort `Type`)
    let isKey := !bi.isExplicit || (aTyW.isSort && !aTyW.isProp) ||
      (aTyW.isForall && (← forallTelescopeReducing aTyW fun _ r => isTypeUniverse r))
    if isKey then
      unless ← isGround a do
        throwUnsupported e "implicit/type argument depends on a bound variable"
    else
      valIdx := valIdx.push i
  -- a value that the type of a later value or of the result depends on (the `n` of
  -- `f (n : Nat) (i : Fin n)`) is part of the key: the sorts of the symbol depend on it (`f 3 a`
  -- and `f 4 b` were one symbol, declared with the sort of `Fin 3`: an ill-sorted script)
  let deps := sortDeps cinfo.type args.size
  if (valIdx.push args.size).any fun i => (deps.getD i #[]).any valIdx.contains then
    for j in ← valSortDeps c us args valIdx do
      unless ← isGround args[j]! do throwUnsupported e "dependent argument type"
      valIdx := valIdx.filter (· != j)
  let m := valIdx.size
  -- the sorts of the parameters (of the key's binders), not of the arguments: an argument of
  -- another sort (`x : MyInt` for `g : Int → Int`, `def MyInt := Int`) is cast (`castTo`)
  let mut argSorts : Array SExpr := #[]
  let mut paramTys : Array Expr := #[]
  let pTys ← paramTypes (mkConst c us) args
  for i in valIdx do
    let aTy ← instantiateMVars (← inferType args[i]!)
    let pTy ← match pTys[i]? with
      | some p => pure (← instantiateMVars p).cleanupAnnotations
      | none => pure aTy
    unless (← isGround aTy) && (← isGround pTy) do throwUnsupported e "dependent argument type"
    argSorts := argSorts.push (← transSort pTy)
    paramTys := paramTys.push pTy
  -- the key lambda: over the value arguments, and over the proof arguments (so that `a[i]'h`
  -- is the same symbol for every proof `h`, also a quantified one), with the binder types of
  -- `c`'s signature, not of the arguments (`g a` and `g b` for `a : St` and `b : List Int`, with
  -- `abbrev St := List Int`, are one symbol)
  let abs := (List.range args.size).toArray.map fun i => valIdx.contains i || proofIdx.contains i
  let key ← mkAbstractedKey c us args abs
  let proofMask := if proofIdx.isEmpty then #[] else
    ((List.range args.size).toArray.filter (abs[·]!)).map proofIdx.contains
  let retTy ← inferType e
  let fsym ← match (← get).funs[key]? with
    | some f => pure f
    | none => do
      let retSort ← transSort retTy
      let nm ← freshName c.toString
      let f : FunSym := { name := nm, key, arity := m, proofMask }
      modify fun st => { st with
        decls := st.decls.push (.list [.atom "declare-fun", .atom nm, .list argSorts.toList, retSort])
        funs := st.funs.insert key f
        symFuns := st.symFuns.insert nm f }
      if ← isNatType retTy then
        let vars := (List.range m).map axVar
        let app := SExpr.app nm vars
        let ax := if m == 0 then natGuard app else
          .list [.atom "forall", .list ((vars.zip argSorts.toList).map fun (v, s) => .list [v, s]),
            natGuard app]
        modify fun st => { st with auxAsserts := st.auxAsserts.push ax }
      pure f
  let vals ← (valIdx.zip paramTys).toList.mapM fun (i, pTy) => do
    castTo (← trans args[i]!) args[i]! pTy
  return SExpr.app fsym.name vals

/-- Curried application of a function-sorted term. -/
partial def transApply (trans : Expr → TransM SExpr) (f : Expr) (args : Array Expr) :
    TransM SExpr := do
  applyFrom trans (← trans f) f args

/-- Curried application, through the applicators, of the term `f` (translated as `cur`). -/
partial def applyFrom (trans : Expr → TransM SExpr) (cur : SExpr) (f : Expr) (args : Array Expr) :
    TransM SExpr := do
  let mut cur := cur
  let mut fe := f
  for a in args do
    let fTy ← inferType fe
    let s ← transSort fTy
    let some ap := (← get).applies[s.toString]? |
      throwUnsupported (mkAppN f args) "applied term does not have a function sort"
    let a' ← match ← paramType? fe #[] 0 with
      | some d => castTo (← trans a) a d
      | none => trans a
    cur := .list [.atom ap, cur, a']
    fe := mkApp fe a
  return cur

/--
Constructor applications and structure projections of types encoded as SMT datatypes
(`datatypeSort`): the datatype's constructor / selector symbol. `none` = not such an application.
-/
partial def datatypeApp? (trans : Expr → TransM SExpr) (e : Expr) (cinfo : ConstantInfo)
    (args : Array Expr) : TransM (Option SExpr) := do
  match cinfo with
  | .ctorInfo ci =>
    if args.size != ci.numParams + ci.numFields then return none
    let .atom sn ← (try transSort (← inferType e) catch _ => pure (.atom "")) | return none
    let some f := (← get).ctorSyms[(sn, ci.name)]? | return none
    let vals ← (List.range ci.numFields).mapM fun j => do
      let i := ci.numParams + j
      let a ← trans args[i]!
      match ← paramType? e.getAppFn args i with
      | some p => castTo a args[i]! p
      | none => pure a
    return some (SExpr.app f.name vals)
  | _ =>
    -- `I.ctorIdx x`
    if let .str I "ctorIdx" := cinfo.name then
      if let some (.inductInfo iv) := (← getEnv).find? I then
        if args.size == iv.numParams + 1 then
          let x := args[iv.numParams]!
          let ty ← match ← paramType? e.getAppFn args iv.numParams with
            | some t => pure t | none => inferType x
          let .atom sn ← (try transSort ty catch _ => pure (.atom "")) | return none
          let some idx := (← get).ctorIdxSyms[sn]? | return none
          return some (.list [.atom idx, ← castTo (← trans x) x ty])
    let some pinfo ← getProjectionFnInfo? cinfo.name | return none
    if pinfo.fromClass || args.size != pinfo.numParams + 1 then return none
    selectorApp? trans args[pinfo.numParams]! pinfo.i (← paramType? e.getAppFn args pinfo.numParams)

/-- `x.i` for `x` of a structure type encoded as an SMT datatype: the selector. With the type
`expTy` of the projection's parameter, `x` is cast to it (`castTo`; `p : MyPt` for `Pt.a p`, with
`def MyPt := Pt`). -/
partial def selectorApp? (trans : Expr → TransM SExpr) (x : Expr) (i : Nat)
    (expTy : Option Expr := none) : TransM (Option SExpr) := do
  let ty ← match expTy with | some t => pure t | none => inferType x
  let .atom sn ← (try transSort ty catch _ => pure (.atom "")) | return none
  let some sel := (← get).selSyms[(sn, i)]? | return none
  let x' ← match expTy with | some t => castTo (← trans x) x t | none => trans x
  return some (.list [.atom sel, x'])

/--
The value binders of the type of a local function `f : A₁ → … → Aₙ → B` (reducible whnf at
each step; stops at a dependent, type or proof binder): the domains `Aᵢ` and the remaining types
`rems[k] = Aₖ₊₁ → … → B` (so `rems[0]` is the type of `f`, `rems[n] = B`).
-/
partial def fvarTelescope (ty : Expr) : MetaM (Array Expr × Array Expr) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  let mut doms := #[]
  let mut rems := #[ty]
  let mut cur := ty
  repeat
    match ← whnfR cur with
    | .forallE _ d b _ =>
      if b.hasLooseBVars || (← isProp' d) || (← whnfR d).isSort then break
      doms := doms.push d
      rems := rems.push b
      cur := b
    | _ => break
  return (doms, rems)

/--
The symbol `f_k` for a local (not quantifier-bound) function `f` of arity `n`, applied to its
first `k` arguments: `(declare-fun f_k (A₁ … Aₖ) S)` where `S` is the sort of `rems[k]`. For
`k = n` this is a *first-order* encoding of `f` (`f x y` becomes `(f x y)`, not
`(ap (ap f x) y)`); a partial application (`k < n`, including the value `f` itself for `k = 0`)
gets a function sort, and the bridging axiom `∀ xs y, ap (f_k xs) y = f_{k+1} xs y` relates it
to `f_{k+1}`. In Lean both sides of the bridge are the same term `f xs y`, so it needs no proof
and the replay never sees it. The key lambda `fun x₁ … xₖ => f x₁ … xₖ` maps solver terms back.
-/
partial def fvarSym (f : Expr) (doms rems : Array Expr) (k : Nat) : TransM FunSym := do
  let key := mkKeyLambda f (doms.extract 0 k)
  if let some s := (← get).funs[key]? then return s
  let n := doms.size
  let argSorts ← (doms.extract 0 k).mapM transSort
  let retSort ← transSort rems[k]!
  let base := (← f.fvarId!.getDecl).userName.eraseMacroScopes.toString
  let nm ← freshName (if k == n then base else s!"{base}_p{k}")
  let sym : FunSym := { name := nm, key, arity := k }
  let fTy ← normType rems[0]!
  modify fun st => { st with
    decls := st.decls.push (.list [.atom "declare-fun", .atom nm, .list argSorts.toList, retSort])
    funs := st.funs.insert key sym
    symFuns := st.symFuns.insert nm sym
    localFuns := st.localFuns.alter fTy fun
      | some fs => if fs.contains f then some fs else some (fs.push f)
      | none => some #[f] }
  -- if values of `f`'s type occur (e.g. a quantifier over such functions), `f` is one of them
  if k != 0 && (← get).sorts.contains fTy then discard <| fvarSym f doms rems 0
  let vars := (List.range k).map axVar
  let binders := (vars.zip argSorts.toList).map fun (v, s) => SExpr.list [v, s]
  let mkForall (bs : List SExpr) (b : SExpr) : SExpr :=
    if bs.isEmpty then b else .list [.atom "forall", .list bs, b]
  if k == n && (← isNatType rems[n]!) then
    modify fun st => { st with auxAsserts := st.auxAsserts.push (mkForall binders (natGuard (SExpr.app nm vars))) }
  if k < n then
    let next ← fvarSym f doms rems (k + 1)
    let some ap := (← get).applies[retSort.toString]? |
      throwError "smt: no applicator for the function sort {retSort}"
    let y := axVar k
    let yS ← transSort doms[k]!
    let lhs := SExpr.list [.atom ap, SExpr.app nm vars, y]
    let rhs := SExpr.app next.name (vars ++ [y])
    let ax := mkForall (binders ++ [.list [y, yS]])
      (.list [.atom "!", .list [.atom "=", lhs, rhs], .atom ":pattern", .list [lhs],
        .atom ":pattern", .list [rhs]])
    modify fun st => { st with auxAsserts := st.auxAsserts.push ax }
  return sym

/-- For each function sort declared since the last call, the values `f_0` (and bridges) of the
first-order local functions of that type: a quantifier over that sort may need them. -/
partial def flushFunSorts : TransM Unit := do
  while !(← get).pendingFunTys.isEmpty do
    let tys := (← get).pendingFunTys
    modify fun st => { st with pendingFunTys := #[] }
    for ty in tys do
      for f in (← get).localFuns.getD ty #[] do
        let (doms, rems) ← fvarTelescope (← inferType f)
        discard <| fvarSym f doms rems 0

/-- Application `f args` of a local function that is not quantifier-bound: first-order, see
`fvarSym`. `none` if `f`'s type has no value binders. -/
partial def transFVarApp (trans : Expr → TransM SExpr) (f : Expr) (args : Array Expr) :
    TransM (Option SExpr) := do
  let (doms, rems) ← fvarTelescope (← inferType f)
  let n := doms.size
  if n == 0 then return none
  let k := min args.size n
  let sym ← fvarSym f doms rems k
  let vals ← (List.range k).mapM fun i => do castTo (← trans args[i]!) args[i]! doms[i]!
  let head := SExpr.app sym.name vals
  if args.size == k then return some head
  return some (← applyFrom trans head (mkAppN f (args.extract 0 k)) (args.extract k args.size))

partial def transQuant (trans : Expr → TransM SExpr) (isForall : Bool) (n : Name) (ty : Expr)
    (body : Expr) (orig : Expr) : TransM SExpr := do
  let s ← transSort ty
  let isNat ← isNatType ty
  -- (the enclosing bound variables, for `QuantInfo`)
  let lctx ← getLCtx
  let bound := (← get).bound
  let outerIds := lctx.sortFVarsByContextOrder (bound.toArray.map (·.1))
  let outer ← outerIds.filterMapM fun id => do
    let some d := lctx.find? id | return none
    let nm := bound.getD id ""
    let srt ← if nm.isEmpty then pure none else
      try some <$> transSort d.type catch _ => pure none
    return some (id, nm, d.type, srt)
  withLocalDeclD n ty fun x => do
    let vn ← boundVarName n.toString
    modify fun st => { st with bound := st.bound.insert x.fvarId! vn }
    let b ← trans (body.instantiate1 x)
    modify fun st => { st with bound := st.bound.erase x.fvarId! }
    let v := SExpr.atom vn
    let r := if isForall then
        SExpr.list [.atom "forall", .list [.list [v, s]], if isNat then mkImp [natGuard v] b else b]
      else
        .list [.atom "exists", .list [.list [v, s]], if isNat then mkAnd [natGuard v, b] else b]
    let qi : QuantInfo := QuantInfo.mk isForall orig x.fvarId! s outer r
    modify fun st => { st with quants := st.quants.insert vn qi }
    return r

/-- Run `k h` for a local proof `h : p` registered as bound (so terms mentioning it are not
ground): it may occur in proof positions, which the translation erases. -/
partial def withBoundProof {α : Type} (n : Name) (p : Expr) (k : Expr → TransM α) : TransM α :=
  withLocalDeclD n p fun h => do
    modify fun st => { st with bound := st.bound.insert h.fvarId! "" }
    try k h finally modify fun st => { st with bound := st.bound.erase h.fvarId! }

/--
Lambda lifting: the function value `e` (a lambda, or the eta-expansion of a partial application
`orig`) becomes a function symbol `λₖ ys` of a function sort, where `ys` are the quantifier-bound
variables it mentions, with the β-axiom `∀ ys xs, ap (… (ap (λₖ ys) x₁) …) xₙ = body[ys, xs]`.
In Lean both sides are the same term up to β-reduction, so the axiom needs no proof (`grind`
β-reduces the replayed instances). The key lambda `fun ys => orig` maps the symbol back. `none`
if `e` is not such a value (binders over types, proofs or instances; an untranslatable body is
fine: the symbol then has no axiom).
-/
partial def liftLambda (e orig : Expr) : TransM (Option SExpr) := do
  if e.hasMVar || orig.hasMVar then return none
  -- the binders must be (non-dependent) values
  let ok ← lambdaTelescope e fun xs _ => xs.allM fun x => do
    let d ← x.fvarId!.getDecl
    if !d.binderInfo.isExplicit then return false
    if (← isProp' d.type) || (← whnfR d.type).isSort then return false
    return true
  unless ok do return none
  let ty ← inferType orig
  let some s ← (try some <$> transSort ty catch _ => pure none) | return none
  unless (← get).applies.contains s.toString do return none
  let st ← get
  let captured := (collectFVars {} orig).fvarIds.filter st.bound.contains
  if captured.any (st.bound[·]? == some "") then return none
  let captured := (← getLCtx).sortFVarsByContextOrder captured
  let ys := captured.map mkFVar
  let key ← mkLambdaFVars ys orig
  if let some f := st.lamFuns[key]? then
    return some (SExpr.app f.name (← ys.toList.mapM trans))
  let argSorts ← ys.mapM fun y => do transSort (← inferType y)
  let nm ← freshName "lam"
  let f : FunSym := { name := nm, key, arity := ys.size }
  modify fun st => { st with
    decls := st.decls.push (.list [.atom "declare-fun", .atom nm, .list argSorts.toList, s])
    lamFuns := st.lamFuns.insert key f
    symFuns := st.symFuns.insert nm f }
  -- the β-axiom (dropped if the body cannot be translated)
  let saved ← get
  try
    let ax ← lambdaTelescope (← mkLambdaFVars ys e) fun zs body => do
      let mut binders := #[]
      let mut guards := #[]
      for z in zs do
        let vn ← boundVarName (← z.fvarId!.getDecl).userName.eraseMacroScopes.toString
        modify fun st => { st with bound := st.bound.insert z.fvarId! vn }
        binders := binders.push (SExpr.list [.atom vn, ← transSort (← inferType z)])
        if ← isNatType (← inferType z) then guards := guards.push (natGuard (.atom vn))
      try
        let ys' := zs.extract 0 ys.size
        let xs := zs.extract ys.size zs.size
        let head := SExpr.app nm (← ys'.toList.mapM trans)
        let lhs ← applyFrom trans head (mkAppN key ys') xs
        let rhs ← trans body
        return .list [.atom "forall", .list binders.toList,
          .list [.atom "!", mkImp guards.toList (.list [.atom "=", lhs, rhs]), .atom ":pattern", .list [lhs]]]
      finally
        for z in zs do modify fun st => { st with bound := st.bound.erase z.fvarId! }
    modify fun st => { st with auxAsserts := st.auxAsserts.push ax }
  catch ex =>
    set saved
    trace[smgmt] "no β-axiom for {e}: {ex.toMessageData}"
  return some (SExpr.app nm (← ys.toList.mapM trans))

/-- Declarative interpretations (`Smgmt/Theory.lean`): `@[smt_op]` templates and `@[smt_inline]`
equations for applications of `c`. -/
partial def theoryApp? (c : Name) (e : Expr) : TransM (Option SExpr) := do
  let ts ← getTheoryState
  if let some tmpl := ts.opTmpl[c]? then
    let cinfo ← getConstInfo c
    let args := e.getAppArgs
    if args.size == constArity cinfo.type then
      let bis := binderInfos cinfo.type
      let fnTy ← inferType e.getAppFn
      let mut vals := #[]
      let mut argSorts := #[]
      for h : i in [0:args.size] do
        let a := args[i]
        unless (bis.getD i .default).isExplicit do continue
        let aTy ← inferType a
        if (← isProp' aTy) || (← whnfR aTy).isSort then continue
        let sa ← try some <$> transSort aTy catch _ => pure none
        -- an argument whose type is translated as another sort than the parameter's (a lambda
        -- `fun x => x : Int → Int`, a function sort, for `m : Mem`, an SMT array): not the
        -- template's (an ill-sorted script), the default translation (uninterpreted)
        let pTy := (← instantiateForall fnTy (args.extract 0 i)).bindingDomain!
        if aTy != pTy then
          if let some sp ← (try some <$> transSort pTy catch _ => pure none) then
            if sa.any (· != sp) then
              trace[smgmt] "smt_op `{c}`: argument {a} is not of the parameter's sort {sp}, \
                {e} is uninterpreted"
              return none
        vals := vals.push (← trans a)
        argSorts := argSorts.push sa
      let eSort ← try some <$> transSort (← inferType e) catch _ => pure none
      let sort := if tmpl.contains '$' then eSort else none
      -- the template must be well-sorted on these arguments and of the application's sort, as far
      -- as `Smgmt.SortCheck` knows its symbols: an `smt_op "select"` on a function with more value
      -- parameters (`(select m a b)`), or whose application is of a function sort (over-applied,
      -- `rd m a b` with `rd m a : Int → Int`: `(select m a)` under an applicator) gave a solver
      -- error. Such an application is not the template's: the default translation (uninterpreted)
      let fallback (why : String) : TransM (Option SExpr) := do
        trace[smgmt] "smt_op `{c}`: the template `{tmpl}` does not fit {e} ({why}), it is \
          uninterpreted"
        return none
      match templateSort tmpl argSorts sort with
      | .error err => return ← fallback err
      | .ok (some s) =>
        if let some r := eSort then
          if s != r then return ← fallback s!"the template is of sort {s}, the application of {r}"
      | .ok none => pure ()
      match instTemplate tmpl vals sort with
      | .ok s => return some s
      | .error err => return ← fallback err
  for eqn in ts.inlineEqns.getD c #[] do
    let lem ← mkConstWithFreshMVarLevels eqn
    let (_, _, body) ← forallMetaTelescopeReducing (← inferType lem)
    let some (lhs, rhs) := (body.eq?.map fun (_, l, r) => (l, r)) <|> body.iff? | continue
    let s ← Meta.saveState
    if ← isDefEq lhs e then
      let rhs ← instantiateMVars rhs
      if !rhs.hasExprMVar then
        unless (← get).usedInlines.contains eqn do
          modify fun st => { st with usedInlines := st.usedInlines.push eqn }
        return some (← trans rhs)
    s.restore
  return none

/-- Applications of constants of other libraries known by name (`Smgmt/Foreign.lean`): the
application is an atom (an opaque constant if it is ground), and the proved fact
`∀ bvs, e ↔ unfolding` (`Iff.rfl`: definitional, checked here by `isDefEq` and by the kernel in
the replay; `bvs`: the quantifier-bound variables `e` depends on) is added to the problem, so
that the solver gets the unfolding and the replay gets it like any other fact. `none` = not
such an application (or its unfolding is not definitionally equal: another constant of the same
name), and for a non-ground application after adding the fact (the default translation). -/
partial def foreignApp? (c : Name) (e : Expr) : TransM (Option SExpr) := do
  let some d := foreignDef? c | return none
  -- a long ground `distinctN` literal: index facts (`Smgmt/Foreign.lean`)
  if ← isGround e then
    if let some facts ← (try distinctNIndexFacts? e catch _ => pure none) then
      for f in facts do addFact f
      return some (← opaqueConst e)
  let some u ← (try d.unfold? e catch _ => pure none) | return none
  unless ← (try withNewMCtxDepth (isDefEq e u) catch _ => pure false) do
    trace[smgmt] "foreign constant `{c}`: the unfolding of {e} is not definitional"
    return none
  let xs ← boundFVarsOf e
  let isP ← isProp' e
  let ty ← if isP then mkAppM ``Iff #[e, u] else mkEq e u
  let pf ← if isP then mkAppM ``Iff.refl #[e] else mkEqRefl e
  let fact ← mkLambdaFVars xs (← mkExpectedTypeHint pf ty)
  addFact fact
  if ← isGround e then return some (← opaqueConst e)
  return none

/--
Exhaustiveness at a term `e` of an enumeration sort (translated as `r`): the proved fact
`∀ bvs, e = c₁ ∨ … ∨ e = cₙ` (`bvs`: the bound variables of `e`). The fact `∀ x, x = c₁ ∨ …`
(`exhaustivenessFact`) has no trigger for E-matching (cvc5 answered `unknown` on a
protocol VC with it, z3's MBQI proved it); its instances at the
problem's terms are ground facts, or have the term as trigger. Only for applications of
uninterpreted symbols and opaque constants (not for constructors, bound variables, `ite`s).
-/
partial def enumInstance (e : Expr) (r : SExpr) : TransM Unit := do
  let hd := match r with
    | .atom a => a
    | .list (.atom a :: _) => a
    | _ => ""
  if hd.isEmpty || hd == "ite" then return
  if let .fvar id := e then
    if (← get).bound.contains id then return
  let some ty ← (try some <$> inferType e catch _ => pure none) | return
  let some (.atom dt) := (← get).sorts[ty]? | return
  let some (pf, ctors) := (← get).enumExh[dt]? | return
  if ctors.contains hd then return
  try
    let xs ← boundFVarsOf e
    addFact (← mkLambdaFVars xs (mkApp pf e))
  catch ex => trace[smgmt] "no exhaustiveness instance at {e}: {ex.toMessageData}"

/-- `trans` for the theory handlers of the application `e`: a direct argument of `e` is cast to
the sort of its parameter (`castTo`; `x : MyInt` in `@Eq Int x 5`, `x + 1` at `Int`), any other
term is translated as it is. -/
partial def transArgOf (e : Expr) (a : Expr) : TransM SExpr := do
  let r ← trans a
  if !e.isApp then return r
  let args := e.getAppArgs
  let some i := args.findIdx? (· == a) | return r
  if (← inferType a).isProp then return r
  let some p ← paramType? e.getAppFn args i | return r
  castTo r a p

/-- The main translation function. -/
partial def trans (e : Expr) : TransM SExpr := do
  let e ← instantiateMVars e
  let e := e.cleanupAnnotations.headBeta
  let ground ← isGround e
  if ground then
    if let some s := (← get).termCache[e]? then return s
  let r ← transCore e
  flushFunSorts
  unless (← get).enumExh.isEmpty do enumInstance e r
  if ground then
    modify fun st => { st with
      termCache := st.termCache.insert e r
      revCache := if st.revCache.contains r then st.revCache else st.revCache.insert r e }
  return r

partial def transCore (e : Expr) : TransM SExpr := do
  if let .fvar id := e then
    if let some n := (← get).bound[id]? then
      -- (a bound proof — a premise — is only ever an argument in a proof position, erased)
      if n.isEmpty then throwUnsupported e "a proof is used as a value"
      return .atom n
  -- theory handlers: user extensions first, then declarative interpretations, then builtins
  let head := e.getAppFn.constName?
  for h in ← getSmtHandlers head do
    if let some s ← h { trans := transArgOf e, transSort } e then return s
  for h in ← getTermHandlers do
    if let some s ← h (transArgOf e) e then return s
  if let some c := head then
    if let some s ← theoryApp? c e then return s
    if let some s ← foreignApp? c e then return s
  if let some s ← builtinHandler (transArgOf e) e then return s
  match e with
  | .lit (.natVal n) => return SExpr.num n
  -- `let` (e.g. from list literals of > 32 elements): zeta-reduce
  | .letE _ _ v b _ => return ← trans (b.instantiate1 v)
  | .proj _ i x =>
    if let some s ← selectorApp? trans x i then return s
    if ← isGround e then return ← opaqueConst e
    throwUnsupported e
  | .lam .. =>
    -- `fun x => f x` is `f` (eta: Lean identifies them, the solver would see two symbols)
    let e' := e.eta
    if !e'.isLambda then return ← trans e'
    if let some s ← liftLambda e e then return s
  | .forallE n ty body _ =>
    if (← isProp' ty) then
      if body.hasLooseBVars then
        -- `∀ h : p, q h`: `q` can only use `h` in proof positions (erased)
        return ← withBoundProof n ty fun h => do
          return .list [.atom "=>", ← trans ty, ← trans (body.instantiate1 h)]
      return .list [.atom "=>", ← trans ty, ← trans body]
    if (← whnfR (← inferType ty)).isSort && (← isProp' e) then
      if ← isTypeUniverse ty then throwUnsupported e "quantification over types"
      return ← transQuant trans true n ty body e
    if ← isGround e then return ← opaqueConst e
    throwUnsupported e
  | _ => pure ()
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const c us =>
    let cinfo ← getConstInfo c
    let ar := constArity cinfo.type
    -- a `match` on (partially) known discriminants: the alternative it reduces to
    -- (`match (1, x) with | (0, a) => a | _ => 7` is `7`; definitional, so the replay agrees)
    if ← isMatcher c then
      if (← get).reduceMatchers then
        if let .reduced e' ← (try reduceMatcher? e catch _ => pure ReduceMatcherResult.notMatcher) then
          return ← trans e'
      if smt.matchEqns.get (← getOptions) then addMatchEqns e c us
    if args.size > ar then
      if let some e' ← pushOverApplied c args ar then return ← trans e'
    if args.size == ar then
      return ← transConstApp trans e c us args
    else if args.size > ar then
      return ← transApply trans (mkAppN fn args[:ar]) args[ar:]
    else
      -- partial application: a function value (with a β-axiom, if it can be eta-expanded)
      if let some s ← (do
          let e' ← etaExpand e
          if e'.isLambda then liftLambda e' e else pure none) then return s
      if ← isGround e then return ← opaqueConst e
      throwUnsupported e "partial application"
  | .fvar id =>
    -- let-bound local: zeta(-delta) reduce
    if let some v := (← id.getDecl).value? then
      return ← trans (mkAppN v args).headBeta
    -- quantifier-bound function variables are values of a function sort (applicators); other
    -- local functions are encoded first-order (see `fvarSym`)
    unless (← get).bound.contains id do
      if args.isEmpty then
        let (doms, rems) ← fvarTelescope (← inferType fn)
        if !doms.isEmpty then
          return .atom (← fvarSym fn doms rems 0).name
      else if let some s ← transFVarApp trans fn args then return s
    if args.isEmpty then
      if ← isGround e then return ← opaqueConst e
      throwUnsupported e
    return ← transApply trans fn args
  | _ =>
    if ← isGround e then return ← opaqueConst e
    throwUnsupported e

/-- An over-applied `ite`/`dite`/`cond`/`id` whose value is a function (`(if c then f else g) x`):
the application pushed into the branches (`if c then f x else g x`), so the solver never sees
the function values of the branches (cvc5 would have to reason about an `ite` of function
sort under an applicator). Only the translation uses the result; it is equal to the original
(`apply_ite`), which `grind` proves itself in the replay. -/
partial def pushOverApplied (c : Name) (args : Array Expr) (ar : Nat) : TransM (Option Expr) := do
  let xs := args.extract ar args.size
  try
    let used (n : Name) : TransM Unit := modify fun st =>
      if st.usedInlines.contains n then st else { st with usedInlines := st.usedInlines.push n }
    match c, args.extract 0 ar with
    | ``id, #[_, a] => used ``id_eq; return some (mkAppN a xs)
    | ``ite, #[_, cnd, inst, a, b] =>
      let a' := (mkAppN a xs).headBeta
      used ``ite_app
      return some (← mkAppOptM ``ite #[← inferType a', cnd, inst, a', (mkAppN b xs).headBeta])
    | ``cond, #[_, cnd, a, b] =>
      let a' := (mkAppN a xs).headBeta
      used ``cond_app
      return some (← mkAppOptM ``cond #[← inferType a', cnd, a', (mkAppN b xs).headBeta])
    | ``dite, #[_, cnd, inst, .lam n₁ t₁ a bi₁, .lam n₂ t₂ b bi₂] =>
      let xs' := xs.map (·.liftLooseBVars 0 1)
      let a' := (mkAppN a xs').headBeta
      let b' := (mkAppN b xs').headBeta
      let some β ← withLocalDeclD n₁ t₁ fun h => do
          let t ← inferType (a'.instantiate1 h)
          return if t.containsFVar h.fvarId! then none else some t
        | return none
      used ``dite_app
      return some (← mkAppOptM ``dite #[β, cnd, inst, Expr.lam n₁ t₁ a' bi₁, Expr.lam n₂ t₂ b' bi₂])
    | _, _ => return none
  catch _ => return none

/-- `Rat` arithmetic as SMT `Real` arithmetic: `+ - *`, `/` and `⁻¹` (`x / 0 = 0`, as in Lean),
`< ≤`, `min`/`max`, numerals, and the casts from `Nat`/`Int` (`to_real`). The rationals are a
subfield of the reals, so a *ground* refutation over the reals is one over the rationals; with
quantifiers over `Rat`, a refutation could in principle use real-closedness (e.g. a cut without
a supremum), which instantiation-based solvers do not do (and the replay re-checks it anyway).
`grind` replays the arithmetic (ordered field). -/
partial def ratApp? (trans : Expr → TransM SExpr) (e : Expr) : TransM (Option SExpr) := do
  let bin (op : String) (a b : Expr) : TransM (Option SExpr) := do
    return some (.list [.atom op, ← trans a, ← trans b])
  let hom (α β γ : Expr) : MetaM Bool := do
    return (← isRatType α) && (← isRatType β) && (← isRatType γ)
  let zero : SExpr := .atom "0.0"
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[α, β, γ, _, a, b]) => if ← hom α β γ then bin "+" a b else return none
  | (``HSub.hSub, #[α, β, γ, _, a, b]) => if ← hom α β γ then bin "-" a b else return none
  | (``HMul.hMul, #[α, β, γ, _, a, b]) => if ← hom α β γ then bin "*" a b else return none
  | (``HDiv.hDiv, #[α, β, γ, _, a, b]) =>
    unless ← hom α β γ do return none
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "=", b', zero], zero, .list [.atom "/", a', b']])
  | (``Inv.inv, #[α, _, a]) =>
    unless ← isRatType α do return none
    let a' ← trans a
    return some (.list [.atom "ite", .list [.atom "=", a', zero], zero, .list [.atom "/", .atom "1.0", a']])
  | (``Neg.neg, #[α, _, a]) =>
    if ← isRatType α then return some (.list [.atom "-", ← trans a]) else return none
  | (``LT.lt, #[α, _, a, b]) => if ← isRatType α then bin "<" a b else return none
  | (``LE.le, #[α, _, a, b]) => if ← isRatType α then bin "<=" a b else return none
  | (``GT.gt, #[α, _, a, b]) => if ← isRatType α then bin "<" b a else return none
  | (``GE.ge, #[α, _, a, b]) => if ← isRatType α then bin "<=" b a else return none
  | (``Min.min, #[α, _, a, b]) =>
    unless ← isRatType α do return none
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "<=", a', b'], a', b'])
  | (``Max.max, #[α, _, a, b]) =>
    unless ← isRatType α do return none
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "<=", a', b'], b', a'])
  | (``OfNat.ofNat, #[α, n, _]) =>
    unless ← isRatType α do return none
    match (← instantiateMVars n).nat? <|> (← instantiateMVars n).rawNatLit? with
    | some k => return some (.atom s!"{k}.0")
    | none => return none
  | (``Nat.cast, #[α, _, n]) | (``NatCast.natCast, #[α, _, n])
  | (``Int.cast, #[α, _, n]) | (``IntCast.intCast, #[α, _, n]) =>
    if ← isRatType α then return some (.list [.atom "to_real", ← trans n]) else return none
  | _ => return none

/-- `BitVec w` (numeral `w > 0`) as SMT-LIB bitvectors `(_ BitVec w)` (`QF_BV`), with Lean's
semantics: literals (`5#8`, `(5 : BitVec 8)`, modulo `2 ^ w`), `+ - *` and negation (modular),
`&&& ||| ^^^ ~~~`, `/` (`x / 0 = 0` in Lean, all ones in SMT-LIB: guarded) and `%` (`x % 0 = x`
in both), shifts by a numeral, and the unsigned (`<`, `≤`, `BitVec.ult`/`ule`) and signed
(`BitVec.slt`/`sle`) comparisons. Before, `BitVec w` was an abstract sort and its literals
opaque constants, so `(0 : BitVec 1) ≠ 1` was `sat` (`Tests/BitVec.lean`). `grind` replays the
literals, the ring operations and the orders; other operations stay solver-only facts (a
refutation that needs them is not replayed). Other `BitVec` operations are uninterpreted
functions over the bitvector sorts. -/
partial def bvApp? (trans : Expr → TransM SExpr) (e : Expr) : TransM (Option SExpr) := do
  let bin (op : String) (a b : Expr) : TransM (Option SExpr) := do
    return some (.list [.atom op, ← trans a, ← trans b])
  -- `BitVec w` for all three types of a heterogeneous operator
  let hom (α β γ : Expr) : MetaM (Option Nat) := do
    let some w ← bitVecWidth? α | return none
    unless (← bitVecWidth? β) == some w && (← bitVecWidth? γ) == some w do return none
    return some w
  let natLit? (n : Expr) : MetaM (Option Nat) := do
    let n ← instantiateMVars n
    return n.rawNatLit? <|> n.nat?
  -- (rewrite rules of the replay, `usedInlines`)
  let useRules (ls : Array Name) : TransM Unit := modify fun st =>
    { st with usedInlines := ls.foldl (fun acc l => if acc.contains l then acc else acc.push l) st.usedInlines }
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[α, n, _]) =>
    let some w ← bitVecWidth? α | return none
    let some k ← natLit? n | return none
    return some (bvLit w k)
  | (``BitVec.ofNat, #[w, n]) =>
    let some w ← bitVecWidth? (mkApp (mkConst ``BitVec) w) | return none
    if let some k ← natLit? n then return some (bvLit w k)
    -- (`n mod 2 ^ w` in both; also `(OfNat.ofNat n : BitVec w)`, whose instance unfolds to it;
    -- the replay rewrites `(BitVec.ofNat w n).toNat` with `BitVec.toNat_ofNat`, which `grind`
    -- does not know)
    useRules #[``BitVec.toNat_ofNat]
    return some (.list [.list [.atom "_", .atom "int2bv", SExpr.num w], ← trans n])
  -- `(n : BitVec w)`: `BitVec.ofNat w n` (`BitVec.natCast_eq_ofNat`)
  | (``Nat.cast, #[α, _, n]) | (``NatCast.natCast, #[α, _, n]) =>
    let some w ← bitVecWidth? α | return none
    if let some k ← natLit? n then return some (bvLit w k)
    useRules #[``BitVec.natCast_eq_ofNat, ``BitVec.toNat_ofNat]
    return some (.list [.list [.atom "_", .atom "int2bv", SExpr.num w], ← trans n])
  -- `x.toNat` (`x.toNat < 2 ^ w`, and how it commutes with the operations, are the solver's)
  | (``BitVec.toNat, #[w, x]) =>
    unless (← bitVecWidth? (mkApp (mkConst ``BitVec) w)).isSome do return none
    return some (.list [.atom "bv2nat", ← trans x])
  | (``HAdd.hAdd, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvadd" a b else return none
  | (``HSub.hSub, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvsub" a b else return none
  | (``HMul.hMul, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvmul" a b else return none
  | (``HAnd.hAnd, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvand" a b else return none
  | (``HOr.hOr, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvor" a b else return none
  | (``HXor.hXor, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvxor" a b else return none
  | (``HDiv.hDiv, #[α, β, γ, _, a, b]) =>
    let some w ← hom α β γ | return none
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "=", b', bvLit w 0], bvLit w 0, .list [.atom "bvudiv", a', b']])
  | (``HMod.hMod, #[α, β, γ, _, a, b]) => if (← hom α β γ).isSome then bin "bvurem" a b else return none
  | (``Neg.neg, #[α, _, a]) =>
    if (← bitVecWidth? α).isSome then return some (.list [.atom "bvneg", ← trans a]) else return none
  | (``Complement.complement, #[α, _, a]) =>
    if (← bitVecWidth? α).isSome then return some (.list [.atom "bvnot", ← trans a]) else return none
  | (``HShiftLeft.hShiftLeft, #[α, β, γ, _, a, k]) | (``HShiftRight.hShiftRight, #[α, β, γ, _, a, k]) =>
    let some w ← bitVecWidth? α | return none
    unless (← whnfR β).isConstOf ``Nat && (← bitVecWidth? γ) == some w do return none
    let some k ← natLit? k | return none
    -- (an amount `≥ w` gives `0` in both; `min k w < 2 ^ w` is a constant of width `w`)
    let op := if e.isAppOf ``HShiftLeft.hShiftLeft then "bvshl" else "bvlshr"
    return some (.list [.atom op, ← trans a, bvLit w (min k w)])
  | (``LT.lt, #[α, _, a, b]) => if (← bitVecWidth? α).isSome then bin "bvult" a b else return none
  | (``LE.le, #[α, _, a, b]) => if (← bitVecWidth? α).isSome then bin "bvule" a b else return none
  | (``GT.gt, #[α, _, a, b]) => if (← bitVecWidth? α).isSome then bin "bvult" b a else return none
  | (``GE.ge, #[α, _, a, b]) => if (← bitVecWidth? α).isSome then bin "bvule" b a else return none
  | (``BitVec.ult, #[w, a, b]) | (``BitVec.ule, #[w, a, b]) | (``BitVec.slt, #[w, a, b])
  | (``BitVec.sle, #[w, a, b]) =>
    unless (← bitVecWidth? (mkApp (mkConst ``BitVec) w)).isSome do return none
    let op := match e.getAppFn.constName! with
      | ``BitVec.ult => "bvult" | ``BitVec.ule => "bvule" | ``BitVec.slt => "bvslt" | _ => "bvsle"
    bin op a b
  | _ => return none

/-- Natively interpreted constants: logic and `Int`/`Nat` arithmetic. -/
partial def builtinHandler : TermHandler := fun trans e => do
  if let some s ← ratApp? trans e then return some s
  if let some s ← bvApp? trans e then return some s
  let bin (op : String) (a b : Expr) : TransM (Option SExpr) := do
    return some (.list [.atom op, ← trans a, ← trans b])
  match e.getAppFnArgs with
  | (``True, #[]) | (``Bool.true, #[]) => return some (.atom "true")
  | (``False, #[]) | (``Bool.false, #[]) => return some (.atom "false")
  | (``Not, #[p]) | (``not, #[p]) => return some (.list [.atom "not", ← trans p])
  | (``And, #[p, q]) | (``and, #[p, q]) => bin "and" p q
  | (``Or, #[p, q]) | (``or, #[p, q]) => bin "or" p q
  | (``Iff, #[p, q]) => bin "=" p q
  -- (an equality of proofs holds by proof irrelevance, definitionally: the proofs themselves,
  -- e.g. `h : True`, are not translated)
  | (``Eq, #[α, a, b]) => if ← isProp' α then return some (.atom "true") else bin "=" a b
  | (``Ne, #[α, a, b]) =>
    if ← isProp' α then return some (.atom "false")
    return some (.list [.atom "not", .list [.atom "=", ← trans a, ← trans b]])
  | (``HEq, #[α, _, β, _]) =>
    -- (only of proofs of the same proposition, `HEq.rfl` up to proof irrelevance)
    if α == β && (← isProp' α) then return some (.atom "true") else return none
  | (``decide, #[p, _]) => return some (← trans p)
  | (``id, #[_, a]) =>
    unless (← get).usedInlines.contains ``id_eq do
      modify fun st => { st with usedInlines := st.usedInlines.push ``id_eq }
    return some (← trans a)
  | (``ite, #[_, c, _, a, b]) =>
    return some (.list [.atom "ite", ← trans c, ← trans a, ← trans b])
  | (``dite, #[α, c, _, .lam n₁ t₁ a _, .lam n₂ t₂ b _]) =>
    -- a branch may use its hypothesis only in proof positions (erased): `if h : i < n then a[i]'h`
    -- (and its value is at `α`: cast, see `castTo`)
    let branch (n : Name) (t body : Expr) : TransM SExpr := do
      let tr (x : Expr) : TransM SExpr := do castTo (← trans x) x α
      if body.hasLooseBVars then withBoundProof n t fun h => tr (body.instantiate1 h)
      else tr body
    let a' ← branch n₁ t₁ a
    let b' ← branch n₂ t₂ b
    return some (.list [.atom "ite", ← trans c, a', b'])
  | (``cond, #[_, c, a, b]) => return some (.list [.atom "ite", ← trans c, ← trans a, ← trans b])
  | (``BEq.beq, #[α, inst, a, b]) =>
    if ← beqIsEq α inst then bin "=" a b else return none
  | (``bne, #[α, inst, a, b]) =>
    if ← beqIsEq α inst then
      return some (.list [.atom "not", .list [.atom "=", ← trans a, ← trans b]])
    else return none
  | (``Exists, #[ty, .lam n _ body _]) =>
    if ← isTypeUniverse ty then return none
    if ← isProp' ty then
      -- `∃ h : p, q h` (`∃ h : i < l.length, l[i] = a`): `q` can only use `h` in proof positions
      -- (erased), so it is `p ∧ q`
      return some (← withBoundProof n ty fun h => do
        return .list [.atom "and", ← trans ty, ← trans (body.instantiate1 h)])
    return some (← transQuant trans false n ty body e)
  | (``HAdd.hAdd, #[α, β, γ, _, a, b]) => if ← homArith α β γ then bin "+" a b else return none
  | (``HMul.hMul, #[α, β, γ, _, a, b]) => if ← homArith α β γ then bin "*" a b else return none
  | (``HSub.hSub, #[α, β, γ, _, a, b]) =>
    if !(← homArith α β γ) then return none
    if ← isIntType α then bin "-" a b
    else if ← isNatType α then
      let a' ← trans a; let b' ← trans b
      return some (.list [.atom "ite", .list [.atom ">=", a', b'], .list [.atom "-", a', b'], .atom "0"])
    else return none
  | (``HDiv.hDiv, #[α, β, γ, _, a, b]) =>
    if ← homArith α β γ then
      let a' ← trans a; let b' ← trans b
      -- (a non-zero numeral divisor needs no case)
      if (smtNumeral? b').any (· != 0) then return some (.list [.atom "div", a', b'])
      return some (.list [.atom "ite", .list [.atom "=", b', .atom "0"], .atom "0", .list [.atom "div", a', b']])
    else return none
  | (``HMod.hMod, #[α, β, γ, _, a, b]) =>
    if ← homArith α β γ then
      let a' ← trans a; let b' ← trans b
      if (smtNumeral? b').any (· != 0) then return some (.list [.atom "mod", a', b'])
      return some (.list [.atom "ite", .list [.atom "=", b', .atom "0"], a', .list [.atom "mod", a', b']])
    else return none
  | (``Dvd.dvd, #[α, _, a, b]) =>
    -- `a ∣ b ↔ b % a = 0` (`Int.dvd_iff_emod_eq_zero`, `Nat.dvd_iff_mod_eq_zero`; SMT `mod` is
    -- Euclidean like Lean's `%`). Only for a numeral divisor `k ≠ 0`, which `grind` also
    -- interprets natively; otherwise `∣` stays uninterpreted and the solver gets the `@[smt]`
    -- lemmas above, whose instances `grind` can replay.
    unless ← isArithType α do return none
    let a' ← trans a
    let some k := smtNumeral? a' | return none
    if k == 0 then return none
    return some (.list [.atom "=", .list [.atom "mod", ← trans b, a'], .atom "0"])
  | (``Neg.neg, #[α, _, a]) =>
    if ← isIntType α then return some (.list [.atom "-", ← trans a]) else return none
  | (``LT.lt, #[α, _, a, b]) => if ← isArithType α then bin "<" a b else return none
  | (``LE.le, #[α, _, a, b]) => if ← isArithType α then bin "<=" a b else return none
  | (``GT.gt, #[α, _, a, b]) => if ← isArithType α then bin "<" b a else return none
  | (``GE.ge, #[α, _, a, b]) => if ← isArithType α then bin "<=" b a else return none
  | (``Min.min, #[α, _, a, b]) =>
    if ← isArithType α then
      let a' ← trans a; let b' ← trans b
      return some (.list [.atom "ite", .list [.atom "<=", a', b'], a', b'])
    else return none
  | (``Max.max, #[α, _, a, b]) =>
    if ← isArithType α then
      let a' ← trans a; let b' ← trans b
      return some (.list [.atom "ite", .list [.atom "<=", a', b'], b', a'])
    else return none
  | (``Nat.succ, #[n]) => return some (.list [.atom "+", ← trans n, .atom "1"])
  | (``Nat.zero, #[]) => return some (.atom "0")
  | (``Nat.cast, #[α, _, n]) | (``NatCast.natCast, #[α, _, n]) =>
    if ← isIntType α then return some (← trans n) else return none
  | (``Int.ofNat, #[n]) => return some (← trans n)
  | (``Int.toNat, #[i]) =>
    let i' ← trans i
    return some (.list [.atom "ite", .list [.atom ">=", i', .atom "0"], i', .atom "0"])
  -- the other integer divisions, through SMT's Euclidean `div` (`x / 0 = 0`, `x % 0 = x`)
  | (``Int.ediv, #[a, b]) =>
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "=", b', .atom "0"], .atom "0", .list [.atom "div", a', b']])
  | (``Int.emod, #[a, b]) =>
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "ite", .list [.atom "=", b', .atom "0"], a', .list [.atom "mod", a', b']])
  | (``Int.fdiv, #[a, b]) => return some (fdivS (← trans a) (← trans b))
  | (``Int.tdiv, #[a, b]) => return some (tdivS (← trans a) (← trans b))
  | (``Int.fmod, #[a, b]) =>  -- `Int.fmod_def`
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "-", a', .list [.atom "*", b', fdivS a' b']])
  | (``Int.tmod, #[a, b]) =>  -- `Int.tmod_def`
    let a' ← trans a; let b' ← trans b
    return some (.list [.atom "-", a', .list [.atom "*", b', tdivS a' b']])
  | (``Int.sign, #[a]) =>
    let a' ← trans a
    return some (.list [.atom "ite", .list [.atom ">", a', .atom "0"], .atom "1",
      .list [.atom "ite", .list [.atom "<", a', .atom "0"], .list [.atom "-", .atom "1"], .atom "0"]])
  | (``Int.natAbs, #[i]) =>
    let i' ← trans i
    return some (.list [.atom "ite", .list [.atom ">=", i', .atom "0"], i', .list [.atom "-", i']])
  | (``OfNat.ofNat, #[α, n, _]) =>
    let lit? := (← instantiateMVars n).nat? <|> (← instantiateMVars n).rawNatLit?
    if let some k := lit? then
      if ← isArithType α then return some (SExpr.num k)
      -- (a literal of another type: a constant of the encoding, linked to the function its
      -- instance unfolds to if the problem has that function, `addOfNatLinks`)
      if ← isGround e then
        modify fun st => { st with ofNatLits := st.ofNatLits.push e }
      return none
    -- a non-literal value (`UInt32.toNat_ofNat : (OfNat.ofNat n : UInt32).toNat = n % 2 ^ 32`):
    -- the instance, a function of `n`, unfolded (`UInt32.ofNat n`); otherwise the instance
    -- argument depends on the bound `n` and the fact cannot be translated
    let some u ← ofNatUnfold? e | return none
    let saved ← get
    try
      let s ← trans u
      if let some f := u.getAppFn.constName? then
        modify fun st => { st with ofNatFuns := st.ofNatFuns.insert f }
      return some s
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      set saved
      return none
  -- ground arithmetic on literals is evaluated (`2 ^ 3`, `12 &&& 10`, `1 <<< 4`): otherwise these
  -- stay uninterpreted. (`grind` evaluates them too, so the replay needs nothing.)
  | (``HPow.hPow, #[α, β, γ, _, a, b]) =>
    unless (← isArithType α) && (← isNatType β) && (← whnfR γ) == (← whnfR α) do return none
    let some x := smtNumeral? (← trans a) | return none
    if let some k := smtNumeral? (← trans b) then
      -- (bounded: at most ~1000 bits)
      if k < 0 || (x.natAbs.log2 + 1) * k.toNat > 1000 then return none
      return some (SExpr.int (x ^ k.toNat))
    -- `c ^ n` for a literal `c` and a non-literal `n` (e.g. `a <<< n = a * 2 ^ n` quantified over
    -- `n`): uninterpreted, with the table `c ^ k = …` for small `k` (ground facts that `grind`
    -- evaluates by itself), so that instances at literal exponents need no further lemmas
    let .const _ us := e.getAppFn | return none
    let s ← transConstApp trans e ``HPow.hPow us e.getAppArgs
    if x.natAbs < 2 || x.natAbs > 16 then return some s
    let lit (k : Nat) : Expr :=
      mkApp3 (mkConst ``OfNat.ofNat [0]) (mkConst ``Nat) (mkRawNatLit k) (mkApp (mkConst ``instOfNatNat) (mkRawNatLit k))
    let args := e.getAppArgs
    for k in [0:17] do
      let ek := mkAppN e.getAppFn (args.set! 5 (lit k))
      let sk ← transConstApp trans ek ``HPow.hPow us ek.getAppArgs
      let ax := SExpr.list [.atom "=", sk, SExpr.int (x ^ k)]
      if (← get).auxAsserts.contains ax then break
      modify fun st => { st with auxAsserts := st.auxAsserts.push ax }
    return some s
  | (``HAnd.hAnd, #[α, β, γ, _, a, b]) => natLitOp trans α β γ a b fun x y => some (x &&& y)
  | (``HOr.hOr, #[α, β, γ, _, a, b]) => natLitOp trans α β γ a b fun x y => some (x ||| y)
  | (``HXor.hXor, #[α, β, γ, _, a, b]) => natLitOp trans α β γ a b fun x y => some (x ^^^ y)
  | (``HShiftRight.hShiftRight, #[α, β, γ, _, a, b]) =>
    natLitOp trans α β γ a b fun x k => some (x >>> k)
  | (``HShiftLeft.hShiftLeft, #[α, β, γ, _, a, b]) =>
    natLitOp trans α β γ a b fun x k => if k > 1000 then none else some (x <<< k)
  | _ => return none

end

/-- At most this many closed lifted lambdas per function type get extensionality facts. -/
def extMaxPerSort : Nat := 6

/--
Function extensionality for the closed lifted lambdas (and partial applications) of the problem:
for each pair `f`, `g` of the same type `α → β` (`Nonempty α`), the proved ground fact
`funDiff_spec f g : f (funDiff f g) = g (funDiff f g) → f = g` (`addFact`; translated after the
other facts, β-reduced: `k d a = k d b → lam = lam_1`). The solver knows nothing about function
sorts, so without these `f (fun x => k x a) = f (fun x => k x b)` from `a = b` is `unknown`. A
quantified `∀ f g, …` would have no trigger (no ground `funDiff` terms). Returns whether facts were
added.
-/
def addExtFacts : TransM Bool := do
  let st ← get
  let mut byTy : Std.HashMap Expr (Array (String × Expr)) := {}
  for (key, f) in st.lamFuns.toList do
    if f.arity != 0 || key.hasLooseBVars || key.hasMVar then continue
    let ty ← normType (← inferType key)
    let .forallE _ _ cod _ := ty | continue
    if cod.hasLooseBVars then continue
    unless ← isGround key do continue
    byTy := byTy.alter ty fun | some xs => some (xs.push (f.name, key)) | none => some #[(f.name, key)]
  let mut added := false
  for (_, fs) in byTy.toList do
    if fs.size < 2 then continue
    let fs := (fs.qsort (·.1 < ·.1)).extract 0 extMaxPerSort
    for h : i in [0:fs.size] do
      for j in [i+1:fs.size] do
        let pf ← try mkAppM ``funDiff_spec #[fs[i].2, fs[j]!.2] catch _ => continue
        let n := (← get).extraFacts.size
        addFact pf
        if (← get).extraFacts.size > n then added := true
  return added

/-- For each ground literal `lit` of the problem (`ofNatLits`) whose instance unfolds to a
function that an `OfNat.ofNat` with a non-literal value was unfolded to (`ofNatFuns`), the proved
fact `lit = f k` (by `rfl`; `addFact`): a literal is a constant of the encoding, and without the
link a fact about `OfNat.ofNat n` (`UInt32.toNat_ofNat`, translated as one about
`UInt32.ofNat n`) said nothing about it. Returns whether facts were added. -/
def addOfNatLinks : TransM Bool := do
  let st ← get
  if st.ofNatFuns.isEmpty then return false
  let mut added := false
  for lit in st.ofNatLits do
    if (← get).ofNatLinked.contains lit then continue
    let some u ← ofNatUnfold? lit | continue
    let some f := u.getAppFn.constName? | continue
    unless st.ofNatFuns.contains f do continue
    modify fun st => { st with ofNatLinked := st.ofNatLinked.insert lit }
    let pf ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq lit u)
    let n := (← get).extraFacts.size
    addFact pf
    if (← get).extraFacts.size > n then added := true
  return added

/-! ## Facts (hypotheses, lemmas, goal) -/

/-- Split the `∀`-telescope of a fact into value binders and propositional premises.
A premise may be used by later premises and the body (it is a proof, so only in proof positions,
which the translation erases: `∀ j (h : j < a.size), 0 ≤ a[j]'h`), but not by the type of a
later value binder: then the result is `none`. -/
def splitTelescope (xs : Array Expr) (_body : Expr) : MetaM (Option (Array Expr × Array Expr)) := do
  let mut vals := #[]
  let mut props := #[]
  for h : i in [0:xs.size] do
    let x := xs[i]
    let ty ← inferType x
    if ← isProp' ty then
      let later := xs[i+1:].toArray
      for y in later do
        let yTy ← inferType y
        if yTy.containsFVar x.fvarId! && !(← isProp' yTy) then return none
      props := props.push x
    else
      if (← whnfR (← inferType ty)).isSort && (← isTypeUniverse ty) then return none
      vals := vals.push x
  return some (vals, props)

/--
Translate a fact `type` (a closed, monomorphic proposition) as the named assertion
`(! (forall (vals) (=> premises body)) :named name :qid name)`. The leading `∀`-telescope
is pre-nexed into *one* quantifier so that solver instantiations map one-to-one onto the
value binders; see `Reconstruct`.
-/
def transFact (type : Expr) (name : String) : TransM SExpr := do
  let type ← instantiateMVars type
  if (← get).matchEqnTypes.contains type then
    modify fun st => { st with reduceMatchers := false }
    try return ← transFactCore type name
    finally modify fun st => { st with reduceMatchers := true }
  transFactCore type name
where transFactCore (type : Expr) (name : String) : TransM SExpr := do
  forallTelescope type fun xs body => do
    let some (vals, props) ← splitTelescope xs body |
      throwError "smt: unsupported dependent premise in {type}"
    let mut binders : List SExpr := []
    let mut guards : List SExpr := []
    for v in vals do
      let s ← transSort (← inferType v)
      let vn ← boundVarName (← v.fvarId!.getDecl).userName.eraseMacroScopes.toString
      modify fun st => { st with bound := st.bound.insert v.fvarId! vn }
      binders := binders ++ [.list [.atom vn, s]]
      if ← isNatType (← inferType v) then guards := guards ++ [natGuard (.atom vn)]
    -- premises are bound too (terms mentioning them are not ground); they can only occur as
    -- proof arguments, which are erased
    for p in props do modify fun st => { st with bound := st.bound.insert p.fvarId! "" }
    let prem ← props.toList.mapM fun p => do trans (← inferType p)
    let b ← trans body
    for v in vals ++ props do modify fun st => { st with bound := st.bound.erase v.fvarId! }
    let core := mkImp (guards ++ prem) b
    let f := if binders.isEmpty then core else
      .list [.atom "forall", .list binders, .list [.atom "!", core, .atom ":qid", .atom name]]
    return .list [.atom "!", f, .atom ":named", .atom name]

end Smgmt
