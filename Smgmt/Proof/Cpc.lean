module
public meta import Lean
public meta import Smgmt.SExpr

public meta section
/-!
# cvc5 proofs in the Cooperating Proof Calculus (CPC)

cvc5 prints a proof (`--produce-proofs --dump-proofs --proof-print-conclusion`, CPC format) as a
list of commands:

* `(declare-const c S)`, `(declare-type …)`: the symbols (ours, from the script);
* `(define @tN () t)`: shared terms;
* `(assume @pN F)`: an input assertion;
* `(step @pN F :rule r :premises (@p…) :args (…))`: `F` follows by rule `r`;
* `(assume-push @pN F)` … `(step-pop @pM G :rule scope …)`: a local assumption and the step
  that discharges it.

Terms are hash-consed into a DAG (`Dag`): proofs share their terms heavily (`@tN`), and every
term is read back into Lean once (`Smgmt/Proof/Read.lean`). Our own script's assertions are
converted the same way (`Dag.ofSExpr`), so that an `assume` is matched to the fact it comes from
by its node (after the reading, see `Replay.lean`).
-/
namespace Smgmt.Proof
open Lean

/-- Debugging: append `msg` to the file `$SMT_PROOF_DEBUG` (if set). -/
def dbgLog (msg : String) : IO Unit := do
  if let some f ← IO.getEnv "SMT_PROOF_DEBUG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"[{← IO.monoMsNow}] {msg}"

/-- A term of a cvc5 proof (or of our script). Children are node ids of the `Dag`. -/
inductive Node where
  /-- a symbol or a literal (`true`, `5`, `3/2`, `#b01`, `x`), also an indexed symbol `(_ bv5 8)`
  (printed) -/
  | atom (s : String)
  /-- an application `(op args…)`; `op` is an atom, or a compound head printed as a string
  (`(_ extract 3 0)`) -/
  | app (op : String) (args : Array Nat)
  /-- a bound variable `(@var "x" S)` / `x` bound by an SMT-LIB binder -/
  | var (name : String) (sort : SExpr)
  /-- `forall` / `exists` / `lambda` over the variable nodes `vars` -/
  | bind (q : String) (vars : Array Nat) (body : Nat)
  deriving BEq, Hashable, Inhabited, Repr

structure Dag where
  nodes : Array Node := #[]
  index : Std.HashMap Node Nat := {}
  deriving Inhabited

namespace Dag

/-- The node id of `n` (hash-consed). -/
def intern (d : Dag) (n : Node) : Dag × Nat :=
  match d.index[n]? with
  | some i => (d, i)
  | none =>
    -- (fields taken apart first, so that `push` does not copy a shared array)
    let { nodes, index } := d
    let sz := nodes.size
    ({ nodes := nodes.push n, index := index.insert n sz }, sz)

def get (d : Dag) (i : Nat) : Node := d.nodes[i]!

/-- Strip `|…|` and `"…"` quotes. -/
def unquote (s : String) : String :=
  if s.length ≥ 2 && ((s.front == '|' && s.back == '|') || (s.front == '"' && s.back == '"')) then
    (s.drop 1).dropEnd 1 |>.toString
  else s

end Dag

/-- State of the conversion of s-expressions into nodes. -/
structure ConvState where
  dag : Dag := {}
  /-- `@tN` definitions -/
  defs : Std.HashMap String Nat := {}

abbrev ConvM := StateT ConvState (Except String)

def intern (n : Node) : ConvM Nat :=
  -- (the DAG is taken out of the state first: a shared array would be copied by `push`)
  modifyGet fun s =>
    let dag := s.dag
    let s := { s with dag := {} }
    let (d, i) := dag.intern n
    (i, { s with dag := d })

/-- Convert an s-expression (a term of the proof or of our script) into a node. `scope`: the
variables bound by SMT-LIB binders around it (name ↦ node). -/
partial def toNode (s : SExpr) (scope : Std.HashMap String Nat := {}) : ConvM Nat := do
  match s with
  | .atom a =>
    if a.startsWith "#" then
      if let some i := (a.drop 1).toNat? then return i
    if let some i := scope[a]? then return i
    if let some i := (← get).defs[a]? then return i
    intern (.atom (Dag.unquote a))
  | .list [.atom "!", t] => toNode t scope
  | .list (.atom "!" :: t :: _) => toNode t scope
  | .list [.atom "@var", .atom n, srt] => intern (.var (Dag.unquote n) srt)
  | .list [.atom q, vs, body] =>
    if q == "forall" || q == "exists" || q == "lambda" then
      -- (a `@tN` naming the variable list)
      let vs ← match vs with
        | .atom a => do
          match (← get).defs[a]? with
          | some i => match (← get).dag.get i with
            | .app "@list" xs => pure (SExpr.list (.atom "@list" :: xs.toList.map fun j => .atom s!"#{j}"))
            | _ => pure vs
          | none => pure vs
        | _ => pure vs
      match vs with
      | .list (.atom "@list" :: xs) =>
        -- CPC: `(forall (@list v₁ …) body)`, the `vᵢ` are `@var`s or `@tN`s
        let vars ← xs.toArray.mapM (toNode · scope)
        let b ← toNode body scope
        intern (.bind q vars b)
      | .list binds =>
        -- SMT-LIB: `(forall ((x S) …) body)`
        let mut scope' := scope
        let mut vars := #[]
        for b in binds do
          let .list [.atom x, srt] := b | throw s!"bad binder {b}"
          let v ← intern (.var (Dag.unquote x) srt)
          vars := vars.push v
          scope' := scope'.insert x v
        let b ← toNode body scope'
        intern (.bind q vars b)
      | _ => throw s!"bad binder list {vs}"
    else app s scope
  | .list (.atom "let" :: _) => toNode s.expandLets scope
  | .list [] => throw "empty application"
  | .list (_ :: _) => app s scope
where
  app (s : SExpr) (scope : Std.HashMap String Nat) : ConvM Nat := do
    let .list (hd :: args) := s | throw "not an application"
    if let .atom "_" := hd then
      -- `(_ f x)`: a (curried) application of a function-valued term (CPC's higher-order
      -- application), flattened into an application of `f`'s head
      let isIndexed := match args with
        | .atom a :: _ =>
          a.startsWith "bv" || ["BitVec", "extract", "zero_extend", "sign_extend", "rotate_left",
            "rotate_right", "repeat", "int2bv", "divisible", "is", "iand", "int_to_bv",
            "char", "re.loop", "re.^", "to_fp", "to_fp_unsigned", "fp.to_ubv", "fp.to_sbv",
            "tuple.select", "update"].contains a
        | _ => false
      if !isIndexed && args.length == 2 then
        let f ← toNode args[0]! scope
        let x ← toNode args[1]! scope
        match (← get).dag.get f with
        | .app g as => return ← intern (.app g (as.push x))
        | .atom g => return ← intern (.app g #[x])
        | _ => pure ()
      -- an indexed constant `(_ bv5 8)` is an atom
      return ← intern (.atom s.toString)
    let op := match hd with
      | .atom a => Dag.unquote a
      | h => h.toString
    let as ← args.toArray.mapM (toNode · scope)
    intern (.app op as)

/-- A command of a CPC proof. -/
inductive Cmd where
  | assume (id : String) (f : Nat)
  /-- `assume-push`: a local assumption, discharged by the next `stepPop` -/
  | assumePush (id : String) (f : Nat)
  /-- `concl`: the conclusion (`none` if cvc5 did not print it) -/
  | step (id : String) (concl : Option Nat) (rule : String) (premises : Array String) (args : Array Nat)
  /-- `step-pop`: the step closing the innermost `assume-push` (rule `scope`) -/
  | stepPop (id : String) (concl : Option Nat) (rule : String) (premises : Array String) (args : Array Nat)
  deriving Inhabited, Repr

def Cmd.id : Cmd → String
  | .assume i _ | .assumePush i _ | .step i .. | .stepPop i .. => i

/-- A parsed proof: its term DAG, the commands in order, the declared symbols and sorts. -/
structure CpcProof where
  dag : Dag
  cmds : Array Cmd
  /-- step id ↦ index in `cmds` -/
  byId : Std.HashMap String Nat
  /-- `declare-const` symbols with their (CPC) sort -/
  consts : Array (String × SExpr) := #[]
  deriving Inhabited

/-- cvc5 may print a subproof again, under the same step ids, e.g. inside two scopes: every
definition gets a unique id, references are to the latest definition. -/
def uniqueIds (out : Array Cmd) : Array Cmd := Id.run do
  let mut cur : Std.HashMap String String := {}
  let mut seen : Std.HashMap String Nat := {}
  let mut out' := #[]
  for c in out do
    let ren (ps : Array String) := ps.map fun p => cur.getD p p
    let fresh (i : String) : String × Std.HashMap String Nat :=
      match seen[i]? with
      | some k => (s!"{i}#{k}", seen.insert i (k + 1))
      | none => (i, seen.insert i 1)
    match c with
    | .assume i f =>
      let (i', s') := fresh i; seen := s'; cur := cur.insert i i'; out' := out'.push (.assume i' f)
    | .assumePush i f =>
      let (i', s') := fresh i; seen := s'; cur := cur.insert i i'; out' := out'.push (.assumePush i' f)
    | .step i cn r ps as =>
      let ps := ren ps
      let (i', s') := fresh i; seen := s'; cur := cur.insert i i'; out' := out'.push (.step i' cn r ps as)
    | .stepPop i cn r ps as =>
      let ps := ren ps
      let (i', s') := fresh i; seen := s'; cur := cur.insert i i'; out' := out'.push (.stepPop i' cn r ps as)
  return out'

/-- The commands that the last one depends on (cvc5 prints every input assertion), with the
`assume-push` of every `step-pop` among them (a scope is replayed whole), and `step-pop` ↦ its
`assume-push`. -/
def reachableCmds (cmds : Array Cmd) : Std.HashSet String × Std.HashMap String String := Id.run do
  let some last := cmds.back? | return ({}, {})
  let mut byId : Std.HashMap String Nat := {}
  for h : i in [0:cmds.size] do byId := byId.insert cmds[i].id i
  let mut stack : Array String := #[]
  let mut pushOf : Std.HashMap String String := {}
  let mut popOf : Std.HashMap String String := {}
  for cmd in cmds do
    match cmd with
    | .assumePush id _ => stack := stack.push id
    | .stepPop id .. =>
      if let some p := stack.back? then
        pushOf := pushOf.insert id p
        popOf := popOf.insert p id
      stack := stack.pop
    | _ => pure ()
  let mut reach : Std.HashSet String := {}
  let mut todo := #[last.id]
  while h : todo.size > 0 do
    let id := todo.back
    todo := todo.pop
    if reach.contains id then continue
    reach := reach.insert id
    if let some q := pushOf[id]? then todo := todo.push q
    if let some q := popOf[id]? then todo := todo.push q
    let some i := byId[id]? | continue
    match cmds[i]! with
    | .step _ _ _ ps _ | .stepPop _ _ _ ps _ => todo := todo ++ ps
    | _ => pure ()
  return (reach, pushOf)

/-- The number of commands a replay of the certificate in cvc5's output `out` would process
(`reachableCmds`), by a scan of its lines (one command per line), without parsing its terms: a
cheap check against `smt.proofMaxSteps` before the replay (or before `auto` commits to it). -/
def certificateSteps (out : String) : Nat := Id.run do
  let mut cmds : Array Cmd := #[]
  for line in out.splitOn "\n" do
    let l := line.trimAscii.toString
    let kind :=
      if l.startsWith "(step-pop " then 3 else if l.startsWith "(step " then 2
      else if l.startsWith "(assume-push " then 1 else if l.startsWith "(assume " then 0 else 4
    if kind == 4 then continue
    let toks := l.splitOn " "
    let some id := toks[1]? | continue
    let id := if id.endsWith ")" then (id.dropEnd 1).toString else id
    let prem : Array String := match l.splitOn ":premises (" with
      | [_, r] => ((r.splitOn ")")[0]!.splitOn " ").toArray.filter (!·.isEmpty)
      | _ => #[]
    cmds := cmds.push <| match kind with
      | 0 => .assume id 0
      | 1 => .assumePush id 0
      | 2 => .step id none "" prem #[]
      | _ => .stepPop id none "" prem #[]
  return (reachableCmds (uniqueIds cmds)).1.size

/-- Parse the step-keyword arguments `:rule r :premises (…) :args (…)`. -/
private def stepAttrs (xs : List SExpr) : ConvM (String × Array String × Array Nat) := do
  let mut rule := ""
  let mut prem := #[]
  let mut args := #[]
  let mut rest := xs
  repeat
    match rest with
    | .atom ":rule" :: .atom r :: tl => rule := r; rest := tl
    | .atom ":premises" :: .list ps :: tl =>
      prem := ps.toArray.filterMap fun | .atom p => some p | _ => none
      rest := tl
    | .atom ":args" :: .list as :: tl =>
      args ← as.toArray.mapM (toNode ·)
      rest := tl
    | _ :: tl => rest := tl
    | [] => break
  return (rule, prem, args)

/-- The printed conclusion of a step, if any (`(step @p3 F :rule …)` or `(step @p3 :rule …)`). -/
private def conclOf (xs : List SExpr) : ConvM (Option Nat × List SExpr) := do
  match xs with
  | .atom a :: _ => if a.startsWith ":" then return (none, xs) else return (some (← toNode (.atom a)), xs.drop 1)
  | f :: rest => return (some (← toNode f), rest)
  | [] => return (none, [])

/-- Convert the commands of a CPC proof (the s-expressions inside the outer parentheses). `dag`:
a DAG to extend (our script's assertions may be converted first). -/
def CpcProof.ofSExprs (cmds : List SExpr) (dag : Dag := {}) : Except String CpcProof := do
  let go : ConvM (Array Cmd × Array (String × SExpr)) := do
    let mut out := #[]
    let mut consts := #[]
    for c in cmds do
      match c with
      | .list [.atom "declare-const", .atom n, srt] => consts := consts.push (Dag.unquote n, srt)
      | .list (.atom "declare-const" :: _) | .list (.atom "declare-type" :: _)
      | .list (.atom "declare-datatypes" :: _) | .list (.atom "declare-datatype" :: _)
      | .list (.atom "declare-parameterized-const" :: _) => pure ()
      | .list [.atom "define", .atom n, .list [], t] =>
        let i ← toNode t
        modify fun s => { s with defs := s.defs.insert n i }
      | .list [.atom "assume", .atom i, f] => out := out.push (.assume i (← toNode f))
      | .list [.atom "assume-push", .atom i, f] => out := out.push (.assumePush i (← toNode f))
      | .list (.atom "step" :: .atom i :: rest) =>
        let (concl, rest) ← conclOf rest
        let (r, p, a) ← stepAttrs rest
        out := out.push (.step i concl r p a)
      | .list (.atom "step-pop" :: .atom i :: rest) =>
        let (concl, rest) ← conclOf rest
        let (r, p, a) ← stepAttrs rest
        out := out.push (.stepPop i concl r p a)
      | other => throw s!"unexpected proof command {other}"
    return (out, consts)
  let ((out, consts), st) ← go.run { dag }
  let out := uniqueIds out
  let mut byId := {}
  for h : i in [0:out.size] do byId := byId.insert out[i].id i
  return { dag := st.dag, cmds := out, byId, consts }

/-- The proof in cvc5's output `out` (`unsat`, then the proof `( … )`, then possibly the unsat
core): the first list whose first element is a proof command. -/
def CpcProof.parse (out : String) (dag : Dag := {}) : Except String CpcProof := do
  let sexps ← SExpr.parseAll out
  for s in sexps do
    if let .list cmds@(.list (.atom kw :: _) :: _) := s then
      if kw == "declare-const" || kw == "define" || kw == "assume" || kw == "step" ||
          kw == "declare-type" || kw == "assume-push" then
        return ← CpcProof.ofSExprs cmds dag
  throw "no proof in the solver output"

/-- Convert our script's assertion `s` (`(assert (! F :named n))`) into a node. -/
def assertNode (dag : Dag) (s : SExpr) : Except String (Dag × Nat) := do
  let f := match s with
    | .list [.atom "assert", f] => f
    | f => f
  let (i, st) ← (toNode f).run { dag }
  return (st.dag, i)

end Smgmt.Proof
