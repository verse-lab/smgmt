module
public meta import Std.Data.HashMap

public meta section
/-
S-expressions: the wire format between Lean and the SMT solver (SMT-LIB 2).
-/
namespace Smgmt

inductive SExpr where
  | atom (s : String)
  | list (xs : List SExpr)
  deriving Inhabited, BEq, Hashable, Repr

namespace SExpr

partial def toString : SExpr → String
  | .atom s => s
  | .list xs => "(" ++ " ".intercalate (xs.map toString) ++ ")"

instance : ToString SExpr := ⟨toString⟩

def app (f : String) (args : List SExpr) : SExpr :=
  if args.isEmpty then .atom f else .list (.atom f :: args)

def num (n : Nat) : SExpr := .atom (Nat.repr n)

def int (i : Int) : SExpr :=
  if i < 0 then .list [.atom "-", num i.natAbs] else num i.toNat

/-! ## Parser

A single pass over the UTF-8 bytes with an explicit stack of open lists. (Solver output can be
megabytes: cvc5's instantiations of quantifiers over large terms. A parser over `List Char`
in a state monad took ~1.3 µs per character, i.e. seconds.) Delimiters are ASCII, so atoms are
cut at byte offsets that are character boundaries. -/

private def isWsByte (b : UInt8) : Bool := b == 32 || b == 10 || b == 9 || b == 13

/-- Parse a sequence of s-expressions (e.g. a whole solver response). `;` starts a comment
(between tokens); `|…|` and `"…"` are atoms that may contain delimiters. -/
def parseAll (s : String) : Except String (Array SExpr) := Id.run do
  let bs := s.toUTF8
  let n := bs.size
  let atom (b e : Nat) : SExpr := .atom (String.Pos.Raw.extract s ⟨b⟩ ⟨e⟩)
  let mut stack : Array (Array SExpr) := #[]
  let mut top : Array SExpr := #[]
  let mut i := 0
  while i < n do
    let c := bs[i]!
    if isWsByte c then
      i := i + 1
    else if c == 59 then  -- `;`: comment until the end of the line
      while i < n && bs[i]! != 10 do i := i + 1
    else if c == 40 then  -- `(`
      stack := stack.push top
      top := #[]
      i := i + 1
    else if c == 41 then  -- `)`
      if stack.isEmpty then return .error "unexpected ')'"
      top := stack.back!.push (.list top.toList)
      stack := stack.pop
      i := i + 1
    else if c == 124 || c == 34 then  -- `|…|`, `"…"`
      let b := i
      i := i + 1
      while i < n && bs[i]! != c do i := i + 1
      if i ≥ n then return .error "unterminated quoted symbol"
      i := i + 1
      top := top.push (atom b i)
    else
      let b := i
      while i < n && !(isWsByte bs[i]! || bs[i]! == 40 || bs[i]! == 41) do i := i + 1
      top := top.push (atom b i)
  if !stack.isEmpty then return .error "unterminated list"
  return .ok top

/-! ## `let` expansion -/

/-- Expand SMT-LIB `(let ((x₁ e₁) …) body)` (parallel bindings, lexical scoping). cvc5 prints
shared subterms of instantiation terms as `let`s. -/
partial def expandLets (s : SExpr) (env : Std.HashMap String SExpr := {}) : SExpr :=
  match s with
  | .atom a => env.getD a s
  | .list [.atom "let", .list binds, body] =>
    let env' := binds.foldl (init := env) fun acc b =>
      match b with
      | .list [.atom x, e] => acc.insert x (expandLets e env)
      | _ => acc
    expandLets body env'
  | .list [q@(.atom "forall"), vs@(.list binds), body]
  | .list [q@(.atom "exists"), vs@(.list binds), body] =>
    let env' := binds.foldl (init := env) fun acc b =>
      match b with
      | .list (.atom x :: _) => acc.erase x
      | _ => acc
    .list [q, vs, expandLets body env']
  | .list xs => .list (xs.map (expandLets · env))

/-- Does the term mention a quantifier? -/
partial def hasQuant : SExpr → Bool
  | .atom a => a == "forall" || a == "exists"
  | .list xs => xs.any hasQuant

/-- Does the term contain non-linear arithmetic (a product of two non-numerals, or `div`/`mod`
by a non-numeral)? -/
partial def hasNonlinear : SExpr → Bool
  | .atom _ => false
  | .list (.atom op :: args) =>
    let isNum (s : SExpr) : Bool := match s with
      | .atom a => a.toNat?.isSome
      | .list [.atom "-", .atom a] => a.toNat?.isSome
      | _ => false
    (op == "*" && (args.filter (!isNum ·)).length ≥ 2) ||
    ((op == "div" || op == "mod") && match args with | [_, d] => !isNum d | _ => true) ||
    args.any hasNonlinear
  | .list xs => xs.any hasNonlinear

/--
A solver term printed with cvc5's `--print-skolem-definitions`, with the skolems that stand for
terms of the problem replaced by those terms:
* `(@purify t)` ↦ `t`: cvc5 purifies terms its theory solvers do not take as they are — an `ite`
  of a non-Boolean sort (`f (ite c a b)` is solved as `f k` with `k = ite c a b`), a `div`/`mod`
  —, and reports instances in terms of the skolem `k` (printed as `@purify_3` without the
  option). The skolem is equal to its definition, so the definition is the instance term.
* the definition of `div`/`mod` by a possibly zero divisor, as cvc5 expands it,
  `(ite (= y 0) (@int_div_by_zero x) (div_total x y))`, ↦ `(div x y)` (likewise `mod`, `/`).
* other skolems `(@name args…)` (e.g. `(@quantifiers_skolemize φ 0)`, `(@ground_term …)`) ↦ an
  atom `@name_<hash>`: solver-internal symbols as before (arbitrary elements `@ground_term…`
  stay recognisable, `isArbitraryElem`). The state collects their definitions, atom ↦
  `(@name args…)` with the arguments' skolems replaced likewise: a quantifier skolem
  `(@quantifiers_skolemize (forall ((x₁ σ₁) … (xₙ σₙ)) φ) i)` is the `i`-th of the witnesses of
  `∃ x₁ … xₙ, ¬φ` that cvc5 introduced when the formula `¬∀ x₁ … xₙ, φ` (its rewritten form of a
  subformula of the problem, possibly at instances and other skolems) became true.
* a higher-order application `(@ f a)`, as cvc5 prints the application of an uninterpreted function
  in the terms of an elaborated proof (`(@ (@ g x) y)`), ↦ `(f a)` (`(g x y)`): not a skolem.
-/
partial def unSkolemDefs : SExpr → StateM (Std.HashMap String SExpr) SExpr
  | .atom a => pure (.atom a)
  | .list [.atom "@purify", t] => unSkolemDefs t
  | s@(.list [.atom "@", _, _]) => do
    -- (the spine: head and arguments)
    let rec spine : SExpr → SExpr × List SExpr
      | .list [.atom "@", f, a] => let (h, as) := spine f; (h, as ++ [a])
      | h => (h, [])
    let (h, args) := spine s
    let args ← args.mapM unSkolemDefs
    match h with
    | .atom g => if g.startsWith "@" then return .list (.atom "@" :: (← unSkolemDefs h) :: args)
                 else return .list (.atom g :: args)
    | _ => return .list (.atom "@" :: (← unSkolemDefs h) :: args)
  | s@(.list (.atom h :: args)) => do
    if h.startsWith "@" then
      let a := s!"{h}_{hash s.toString}"
      -- (the definition, its own skolems replaced too: `@quantifiers_skolemize` terms are mapped
      -- back to Lean witnesses, `Smgmt.skolemTerm`)
      unless (← get).contains a do
        let args' ← args.mapM unSkolemDefs
        modify (·.insert a (.list (.atom h :: args')))
      return .atom a
    let total? : Option String := match args with
      | [.list [.atom "=", y, .atom "0"], .list [.atom z, x], .list [.atom t, x', y']] =>
        if x != x' || y != y' then none
        else if z == "@int_div_by_zero" && t == "div_total" then some "div"
        else if z == "@mod_by_zero" && t == "mod_total" then some "mod"
        else if z == "@div_by_zero" && t == "/_total" then some "/"
        else none
      | _ => none
    match h, total?, args with
    | "ite", some op, [_, .list [_, x], .list [_, _, y]] =>
      return .list [.atom op, ← unSkolemDefs x, ← unSkolemDefs y]
    | _, _, _ => return .list (.atom h :: (← args.mapM unSkolemDefs))
  | .list xs => return .list (← xs.mapM unSkolemDefs)

/-- `unSkolemDefs` without the definitions. -/
def unSkolem (s : SExpr) : SExpr := (unSkolemDefs s).run' {}

/-- The number of atoms of the term (a size that does not depend on the length of names). -/
partial def atomCount : SExpr → Nat
  | .atom _ => 1
  | .list xs => xs.foldl (fun n x => n + atomCount x) 0

/-- Does the term mention an atom satisfying `p`? -/
partial def anyAtom (p : String → Bool) : SExpr → Bool
  | .atom a => p a
  | .list xs => xs.any (anyAtom p)

/-! ## Arithmetic normal form

Solvers print arithmetic terms in their own normal form (e.g. `(+ 1 x)` for our `(+ x 1)`). To
map such terms back to the Lean terms they came from, both sides are normalised into a
canonical linear form: `c + Σ kᵢ·tᵢ`, monomials sorted, non-linear products as atoms. -/

/-- A linear combination `const + Σ coeff · atom`. -/
structure Lin where
  const : Int := 0
  terms : List (SExpr × Int) := []
  deriving Inhabited

namespace Lin

def addTerm (l : Lin) (t : SExpr) (k : Int) : Lin :=
  if k == 0 then l else
  match l.terms.find? (·.1 == t) with
  | some (_, k0) =>
    let terms := l.terms.filter (·.1 != t)
    { l with terms := if k0 + k == 0 then terms else (t, k0 + k) :: terms }
  | none => { l with terms := (t, k) :: l.terms }

def add (a b : Lin) : Lin :=
  -- (`toLin` folds a sum into `{}`: without this case, normalising a left-nested sum of `n`
  -- terms costs `n³` — 0.35 s for `x₁ + … + x₂₅₆`, and 22 s for the reverse map of a problem
  -- with all its prefix sums)
  if a.terms.isEmpty then { b with const := a.const + b.const } else
  b.terms.foldl (fun acc (t, k) => acc.addTerm t k) { a with const := a.const + b.const }

def scale (a : Lin) (k : Int) : Lin :=
  if k == 0 then {} else { const := a.const * k, terms := a.terms.map fun (t, c) => (t, c * k) }

def isConst? (a : Lin) : Option Int := if a.terms.isEmpty then some a.const else none

/-- Monomials in a canonical order. -/
def sorted (a : Lin) : List (SExpr × Int) :=
  (a.terms.toArray.qsort (fun x y => x.1.toString < y.1.toString)).toList

end Lin

/-- Integer numeral: `5`, `(- 5)`. -/
def intLit? : SExpr → Option Int
  | .atom a => a.toNat?.map (·)
  | .list [.atom "-", .atom a] => a.toNat?.map (- ·)
  | _ => none

mutual
/-- Linear form of an arithmetic term (children normalised). -/
partial def toLin (s : SExpr) : Lin :=
  if let some k := intLit? s then { const := k } else
  match s with
  | .list (.atom "+" :: args@(_ :: _)) => args.foldl (fun acc a => acc.add (toLin a)) {}
  | .list [.atom "-", a] => (toLin a).scale (-1)
  | .list (.atom "-" :: a :: rest@(_ :: _)) =>
    rest.foldl (fun acc b => acc.add ((toLin b).scale (-1))) (toLin a)
  | .list (.atom "*" :: args@(_ :: _)) => Id.run do
    let ls := args.map toLin
    let mut k : Int := 1
    let mut nonConst : List Lin := []
    for l in ls do
      match l.isConst? with
      | some c => k := k * c
      | none => nonConst := nonConst ++ [l]
    match nonConst with
    | [] => return { const := k }
    | [l] => return l.scale k
    | _ =>
      let fs := (args.map normArith).filter (intLit? · |>.isNone)
      let fs := (fs.toArray.qsort (fun x y => x.toString < y.toString)).toList
      return ({} : Lin).addTerm (.list (.atom "*" :: fs)) k
  | _ => ({} : Lin).addTerm (normArithApp s) 1

/-- Normalise the children of a non-arithmetic node. -/
partial def normArithApp (s : SExpr) : SExpr :=
  match s with
  | .list xs => .list (xs.map normArith)
  | a => a

/-- Canonical form of a term, up to linear arithmetic normalisation. -/
partial def normArith (s : SExpr) : SExpr :=
  match s with
  | .atom _ => s
  | .list (.atom op :: _) =>
    if op == "+" || op == "-" || op == "*" then
      let l := toLin s
      let ms := l.sorted.map fun (t, k) => if k == 1 then t else .list [.atom "*", int k, t]
      match ms, l.const with
      | [], c => int c
      | [m], 0 => m
      | ms, 0 => .list (.atom "+" :: ms)
      | ms, c => .list (.atom "+" :: int c :: ms)
    else normArithApp s
  | _ => normArithApp s
end

end SExpr

/-- SMT-LIB symbol sanitisation: keep simple-symbol characters, replace the rest, and `!`, by `_`.
`!` is reserved for the names of bound variables (`Smgmt.boundVarName`, `Smgmt.axVar`; z3's
internal names, skolems `x!1!5` and model values `U!val!0`, have it too): a sanitised name never
contains it, so no declared symbol or label can capture or clash with a bound variable
(verse-lab/smgmt#2: the local `x!0` was captured by the binder `x!0` of `∃ x`). -/
def sanitizeSymbol (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isAlphanum || c == '_' || c == '.' || c == '-' || c == '+' || c == '*' || c == '<' ||
        c == '>' || c == '=' || c == '/' || c == '?' || c == '$' || c == '%' ||
        c == '&' || c == '^' || c == '~' then
      out := out.push c
    else
      out := out.push '_'
  if out.isEmpty || (out.front).isDigit then out := "s_" ++ out
  return out

end Smgmt
