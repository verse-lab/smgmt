module
public meta import Smgmt.SExpr
public meta import Std.Data.HashSet

public meta section
/-!
# Sort checking of our SMT-LIB scripts

A sanity check of the translation: every term of the script we send must be well-sorted. An
ill-sorted term is a translation bug (cvc5 rejects it as a parse error, "Branches of the ITE must
have comparable type", "Cannot partially apply functions"); a *well-sorted* mistranslation can
make the solver answer `sat` on a true goal, or — through an encoding that is unsound w.r.t. Lean
— a wrong `unsat` that the reconstruction then fails to replay.

The checker knows the core theory, integer/real arithmetic, arrays (`select`, `store`), the core
set operations, and the symbols the script declares (`declare-sort`, `declare-fun`,
`declare-const`, `declare-datatypes`). Terms built from other theory symbols (templates of
`@[smt_op]`, …) have an unknown sort: they are not flagged, but their arguments are still checked.
Used by the tests (`set_option smt.checkSorts true`), by the tactic when that option or the
environment variable `SMT_CHECK_SORTS=1` is set (then an ill-sorted script is an error instead of
being sent), and by the translation of `@[smt_op]` applications (`Smgmt.templateSort`).
-/
namespace Smgmt.SortCheck

open SExpr

structure Env where
  funs : Std.HashMap String (List SExpr × SExpr) := {}
  sorts : Std.HashSet String := {}
  /-- datatype constructors (for testers `(_ is c)`) -/
  ctors : Std.HashSet String := {}

abbrev M := StateT (Array String) (ReaderT Env Id)

def boolS : SExpr := .atom "Bool"
def intS : SExpr := .atom "Int"
def realS : SExpr := .atom "Real"

private def err (msg : String) : M Unit := modify (·.push msg)

private def isNumeral (a : String) : Bool := !a.isEmpty && a.all Char.isDigit
private def isDecimal (a : String) : Bool :=
  match a.splitOn "." with
  | [x, y] => isNumeral x && isNumeral y
  | _ => false

/-- Sort of `t` (`none` = unknown: a theory symbol the checker does not know); records errors. -/
partial def infer (vars : Std.HashMap String SExpr) (t : SExpr) : M (Option SExpr) := do
  let env ← read
  let expect (what : String) (s : Option SExpr) (want : SExpr) : M Unit := do
    if let some s := s then
      if s != want then err s!"{what}: expected {want}, got {s} in {t}"
  match t with
  | .atom a =>
    if a == "true" || a == "false" then return some boolS
    if isNumeral a then return some intS
    if isDecimal a then return some realS
    if let some s := vars[a]? then return some s
    if let some ([], r) := env.funs[a]? then return some r
    if env.funs.contains a then err s!"function symbol {a} used as a constant"; return none
    return none
  | .list [] => err "empty application"; return none
  | .list (.atom "!" :: body :: _) => infer vars body
  | .list [.atom q, .list bs, body] =>
    if q == "forall" || q == "exists" then
      let mut vars := vars
      for b in bs do
        match b with
        | .list [.atom v, s] => vars := vars.insert v s
        | _ => err s!"malformed binder {b}"
      expect s!"body of {q}" (← infer vars body) boolS
      return some boolS
    inferApp vars t q [.list bs, body]
  | .list [.atom "as", _, s] => return some s
  | .list [.atom "_", .atom b, .atom w] =>
    if b.startsWith "bv" then return some (.list [.atom "_", .atom "BitVec", .atom w])
    return none
  | .list (.atom f :: args) => inferApp vars t f args
  | .list [.list [.atom "_", .atom "int2bv", .atom w], a] =>
    expect "int2bv" (← infer vars a) intS
    return some (.list [.atom "_", .atom "BitVec", .atom w])
  | .list (.list [.atom "_", .atom "is", .atom c] :: args) =>
    unless env.ctors.contains c do err s!"tester of an unknown constructor {c}"
    for a in args do discard <| infer vars a
    return some boolS
  | .list (_ :: args) =>
    for a in args do discard <| infer vars a
    return none
where
  inferApp (vars : Std.HashMap String SExpr) (t : SExpr) (f : String) (args : List SExpr) :
      M (Option SExpr) := do
    let env ← read
    let ss ← args.mapM (infer vars)
    let allBool (what : String) : M Unit := do
      for s in ss do
        if let some s := s then
          if s != boolS then err s!"{what}: expected Bool, got {s} in {t}"
    let sameOf (what : String) : M (Option SExpr) := do
      let known := ss.filterMap id
      match known with
      | [] => return none
      | s :: rest =>
        if rest.any (· != s) then err s!"{what}: arguments of different sorts {known} in {t}"
        return some s
    let arith (what : String) : M (Option SExpr) := do
      let s ← sameOf what
      if let some s := s then
        if s != intS && s != realS then err s!"{what}: non-arithmetic sort {s} in {t}"
      return s
    match f with
    | "not" | "and" | "or" | "=>" | "xor" => allBool f; return some boolS
    | "=" | "distinct" =>
      if args.length < 2 then err s!"{f} with fewer than 2 arguments: {t}"
      discard <| sameOf f; return some boolS
    | "ite" =>
      match ss with
      | [c, a, b] =>
        if let some c := c then
          if c != boolS then err s!"ite condition of sort {c} in {t}"
        if let (some a, some b) := (a, b) then
          if a != b then err s!"branches of ite of different sorts {a}, {b} in {t}"; return some a
        return a <|> b
      | _ => err s!"ite with {args.length} arguments: {t}"; return none
    | "+" | "-" | "*" => arith f
    | "<" | "<=" | ">" | ">=" => discard <| arith f; return some boolS
    | "div" | "mod" | "abs" =>
      for s in ss do
        if let some s := s then
          if s != intS then err s!"{f}: expected Int, got {s} in {t}"
      return some intS
    | "/" =>
      for s in ss do
        if let some s := s then
          if s != realS then err s!"/: expected Real, got {s} in {t}"
      return some realS
    | "bvadd" | "bvsub" | "bvmul" | "bvand" | "bvor" | "bvxor" | "bvudiv" | "bvurem" | "bvshl"
    | "bvlshr" | "bvneg" | "bvnot" =>
      let s ← sameOf f
      if let some s := s then
        unless s matches .list [.atom "_", .atom "BitVec", _] do
          err s!"{f}: non-bitvector sort {s} in {t}"
      return s
    | "bvult" | "bvule" | "bvslt" | "bvsle" =>
      let s ← sameOf f
      if let some s := s then
        unless s matches .list [.atom "_", .atom "BitVec", _] do
          err s!"{f}: non-bitvector sort {s} in {t}"
      return some boolS
    | "bv2nat" =>
      if let some (some s) := ss.head? then
        unless s matches .list [.atom "_", .atom "BitVec", _] do
          err s!"bv2nat: non-bitvector sort {s} in {t}"
      return some intS
    | "to_real" => return some realS
    | "to_int" => return some intS
    | "is_int" => return some boolS
    -- arrays (`select`/`store` of `@[smt_op]` templates and handlers)
    | "select" | "store" =>
      let n := if f == "select" then 2 else 3
      if args.length != n then err s!"{f} with {args.length} arguments: {t}"; return none
      let some a := ss.head! | return none
      let .list [.atom "Array", i, v] := a | err s!"{f} on a non-array of sort {a} in {t}"; return none
      if let some s := ss[1]! then
        if s != i then err s!"{f}: index of sort {s}, expected {i} in {t}"
      if f == "store" then
        if let some s := ss[2]! then
          if s != v then err s!"store: value of sort {s}, expected {v} in {t}"
      return some (if f == "select" then v else a)
    -- (finite) sets
    | "set.member" | "set.insert" =>
      if args.length < 2 then err s!"{f} with {args.length} arguments: {t}"; return none
      let some st := ss.getLast! | return if f == "set.member" then some boolS else none
      let .list [.atom "Set", el] := st | err s!"{f} on a non-set of sort {st} in {t}"; return none
      for s in ss.dropLast do
        if let some s := s then
          if s != el then err s!"{f}: element of sort {s}, expected {el} in {t}"
      return some (if f == "set.member" then boolS else st)
    | "set.union" | "set.inter" | "set.minus" | "set.subset" =>
      if args.length != 2 then err s!"{f} with {args.length} arguments: {t}"; return none
      let s ← sameOf f
      if let some s := s then
        unless s matches .list [.atom "Set", _] do err s!"{f}: non-set sort {s} in {t}"
      return if f == "set.subset" then some boolS else s
    | "set.singleton" =>
      if args.length != 1 then err s!"{f} with {args.length} arguments: {t}"; return none
      return ss.head!.map fun s => .list [.atom "Set", s]
    | _ =>
      match env.funs[f]? with
      | some (dom, r) =>
        if dom.length != args.length then
          err s!"{f} of arity {dom.length} applied to {args.length} arguments in {t}"
        else
          for (d, s) in dom.zip ss do
            if let some s := s then
              if s != d then err s!"argument of {f}: expected {d}, got {s} in {t}"
        return some r
      | none =>
        if vars.contains f then err s!"bound variable {f} applied to arguments in {t}"
        return none

/-- The errors of a script (its commands, as sent). Empty = well-sorted (as far as known). -/
def checkCommands (cmds : Array SExpr) : Array String := Id.run do
  -- the signature first (declarations may come after their uses in `auxAsserts`' order)
  let mut env : Env := {}
  for c in cmds do
    match c with
    | .list [.atom "declare-sort", .atom s, _] => env := { env with sorts := env.sorts.insert s }
    | .list [.atom "declare-fun", .atom f, .list dom, r] =>
      env := { env with funs := env.funs.insert f (dom, r) }
    | .list [.atom "declare-const", .atom f, r] =>
      env := { env with funs := env.funs.insert f ([], r) }
    | .list [.atom "declare-datatypes", .list sorts, .list bodies] =>
      for (s, ctors) in sorts.zip bodies do
        let .list (.atom dt :: _) := s | continue
        env := { env with sorts := env.sorts.insert dt }
        let .list cs := ctors | continue
        for ctor in cs do
          match ctor with
          | .atom c => env := { env with funs := env.funs.insert c ([], .atom dt), ctors := env.ctors.insert c }
          | .list (.atom c :: sels) =>
            let mut dom := []
            for sel in sels do
              if let .list [.atom sn, ss] := sel then
                dom := dom ++ [ss]
                env := { env with funs := env.funs.insert sn ([.atom dt], ss) }
            env := { env with funs := env.funs.insert c (dom, .atom dt), ctors := env.ctors.insert c }
          | _ => pure ()
    | _ => pure ()
  let mut errs := #[]
  for c in cmds do
    if let .list [.atom "assert", t] := c then
      let (s, es) := ((infer {} t).run #[]).run env
      errs := errs ++ es
      if let some s := s then
        if s != boolS then errs := errs.push s!"assertion of sort {s}: {t}"
  return errs

end Smgmt.SortCheck
