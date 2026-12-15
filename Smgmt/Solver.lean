module
public meta import Lean
public meta import Smgmt.SExpr

public meta section
/-!
# Running an external SMT solver

The solver is an *untrusted oracle*: we only use its answer (`unsat`), its unsat core (which
named assertions were needed) and — for cvc5 — the quantifier instantiations it used.
-/
namespace Smgmt
open Lean

register_option smt.solver : String := {
  defValue := "cvc5"
  descr := "SMT solver used by the `smt` tactic: `cvc5` or `z3`"
}
register_option smt.timeout : Nat := {
  defValue := 10
  descr := "SMT solver time limit in seconds"
}
register_option smt.solverArgs : String := {
  defValue := ""
  descr := "extra command-line options for the solver, separated by spaces, appended to every \
    solver call (e.g. `\"--finite-model-find\"` for cvc5). Options that suppress unsat cores or \
    `--dump-instantiations` output make reconstruction fail."
}

/-- The words of `smt.solverArgs`. -/
def splitSolverArgs (s : String) : Array String :=
  ((s.splitOn " ").map (·.trimAscii.toString)).filter (· != "") |>.toArray

register_option smt.solverMemory : Nat := {
  defValue := 4096
  descr := "memory limit of every solver process in MB (its address space, `prlimit --as`; z3 \
    also gets `-memory:`), 0 for none. Running out of memory counts as `unknown`. A race \
    (`smt.portfolio`, `--finite-model-find`) runs up to three solvers at once."
}

register_option smt.proofInstances : Bool := {
  defValue := true
  descr := "run cvc5 with `--produce-proofs` on quantified problems: it then reports only the \
    quantifier instantiations its refutation uses (`--dump-instantiations`), not every one it \
    tried; if they can all be replayed, the ground check (a second solver call) is skipped"
}

/-- The extra cvc5 options of `smt.proofInstances`. -/
def proofArgs : Array String := #["--produce-proofs"]

register_option smt.dump : String := {
  defValue := ""
  descr := "if non-empty, write the SMT-LIB query to this file"
}

inductive Solver | cvc5 | z3
  deriving Inhabited, BEq, Repr

def Solver.ofString? : String → Option Solver
  | "cvc5" => some .cvc5
  | "z3" => some .z3
  | _ => none

structure SolverResult where
  status : String
  core : Array String := #[]
  /-- quantifier id ↦ instantiation tuples -/
  insts : Array (String × Array (Array SExpr)) := #[]
  raw : String := ""
  /-- the solver ran into its time limit (as measured by the wall clock) -/
  timedOut : Bool := false
  /-- the solver ran out of memory (`smt.solverMemory`) -/
  memOut : Bool := false
  /-- definitions of the skolems in the instances (`SExpr.unSkolemDefs`): atom ↦ `(@name args…)` -/
  skolems : Std.HashMap String SExpr := {}
  /-- instances of quantifiers of the solver's that are not prenex facts of ours: nested
  quantifiers of our formulas (at instances and skolems), as rewritten by the solver
  (`FactBinders.forFacts`; mapped back by `Smgmt.nestedInstanceLemmas`) -/
  nested : Array (SExpr × Array (Array SExpr)) := #[]
  /-- `insts` are those of the solver's proof (cvc5 with `smt.proofInstances`, z3's proof), not
  every instance it tried -/
  fromProof : Bool := false
  /-- the answer of an earlier identical query of this call (`Budget.cached`): a time-out then
  does not mean that this call's budget ran out -/
  reused : Bool := false
  deriving Inhabited

/-- Resolved solver executables: `(command, PATH) ↦ absolute path` (`resolveCmd`). -/
initialize resolvedCmds : IO.Ref (Std.HashMap (String × String) String) ← IO.mkRef {}

/--
The absolute path of the executable `cmd` (searched in `PATH`, as `execvp` would), cached per
`PATH`; `cmd` itself if it contains a `/` or is not found. Spawning a process by a bare name is
slow in Lean (~1 ms per `PATH` entry tried before the one containing it: 10–15 ms per solver call
with the usual `PATH`, as much as cvc5 needs for a small problem).
-/
def resolveCmd (cmd : String) : IO String := do
  if cmd.contains '/' || cmd.isEmpty then return cmd
  let path := (← IO.getEnv "PATH").getD ""
  if let some p := (← resolvedCmds.get)[(cmd, path)]? then return p
  let mut found := cmd
  for dir in path.splitOn ":" do
    if dir.isEmpty then continue
    let p : System.FilePath := System.FilePath.mk dir / cmd
    -- (a regular file; symbolic links are followed. Lean cannot read the permission bits.)
    let ok ← try pure ((← p.metadata).type == .file) catch _ => pure false
    if ok then
      found := p.toString
      break
  resolvedCmds.modify (·.insert (cmd, path) found)
  return found

/--
The launcher of the solver processes: `cmd args` becomes `launcher ++ #[cmd] ++ args`.
* `setpriv --pdeathsig KILL --`: the solver is killed when the thread that started it ends, in
  particular when the Lean process dies (killed by a harness, the editor, the OOM killer), which
  would otherwise leave it running as an orphan until its own time limit. (The solver functions
  below start and reap their processes in the same thread.)
* `prlimit --as=… --core=1 --`: the memory limit `memMB` (MB of address space, if not 0); and no
  core dump when the solver aborts (cvc5 does at `--tlimit` and on `std::bad_alloc`): a core
  limit of 1 byte disables also a piped `core_pattern` such as Ubuntu's apport, which takes ~1s.
Each wrapper is used if it is installed (util-linux); it `exec`s the next, so the solver has the
process id of the spawned child, and `Child.kill` kills it. Costs ~1ms per call.
-/
def launcher (memMB : Nat) : IO (Array String) := do
  let setpriv ← resolveCmd "setpriv"
  let prlimit ← resolveCmd "prlimit"
  let mut l := #[]
  if setpriv.contains '/' then l := l ++ #[setpriv, "--pdeathsig", "KILL", "--"]
  if prlimit.contains '/' then
    l := l ++ #[prlimit] ++ (if memMB > 0 then #[s!"--as={memMB * 1024 * 1024}"] else #[]) ++
      #["--core=1", "--"]
  return l

/-- `cmd args` started through the `launcher`; unchanged if `cmd` was not found in `PATH` (so that
spawning it fails with a clear error). -/
def launch (memMB : Nat) (cmd : String) (args : Array String) : IO (String × Array String) := do
  if !cmd.contains '/' then return (cmd, args)
  let l ← launcher memMB
  if l.isEmpty then return (cmd, args)
  return (l[0]!, l.extract 1 l.size ++ #[cmd] ++ args)

/--
Command line for solver `s` with a time limit of `timeoutMs` milliseconds and a memory limit of
`memMB` MB (`smt.solverMemory`; 0: none), started through the `launcher`.
`quantified`: the problem has quantifiers (cvc5 refuses `--dump-instantiations` otherwise, and
`--enum-inst` is pointless). `extra`: additional solver options. `user`: the user's options
(`smt.solverArgs`), passed after all others.
-/
def solverCmd (s : Solver) (timeoutMs : Nat) (quantified : Bool := true)
    (extra : Array String := #[]) (user : Array String := #[]) (memMB : Nat := 0) :
    IO (String × Array String) := do
  match s with
  | .cvc5 =>
    let cmd ← resolveCmd ((← IO.getEnv "SMT_CVC5_PATH").getD "cvc5")
    let quant := if quantified then
      -- `--dag-thresh=0`: print instantiation terms as trees, not with `let`-bound shared subterms;
      -- `--print-skolem-definitions`: skolems as their definitions, so that instances at
      -- purification skolems (`f (ite c a b)` is solved as `f k`, `k = ite c a b`) can be mapped
      -- back (`SExpr.unSkolem`)
      #["--dump-instantiations", "--enum-inst", "--dag-thresh=0", "--print-skolem-definitions"]
    else #[]
    launch memMB cmd (#["--lang=smt2", "--produce-unsat-cores"] ++ quant ++ extra ++ user ++ #[
      -- `runSolver` kills the process at the time limit. cvc5's own limits are worse: `--tlimit`
      -- fires only ~1s late, and `--tlimit-per` costs ~10ms on every call. So `--tlimit` is
      -- only a backstop here.
      s!"--tlimit={timeoutMs + 1000}"])
  | .z3 =>
    let cmd ← resolveCmd ((← IO.getEnv "SMT_Z3_PATH").getD "z3")
    -- (z3's own memory limit: it stops with `(error "out of memory")` on stderr before the
    -- address space limit makes an allocation fail)
    let mem := if memMB > 0 then #[s!"-memory:{memMB}"] else #[]
    launch memMB cmd (#["-smt2", s!"-t:{timeoutMs}", s!"-T:{(timeoutMs + 999) / 1000 + 1}"] ++ mem ++ user)

/-- Whether a solver message reports that it ran out of memory: z3's `out of memory`, cvc5's (and
the C++ runtime's) `std::bad_alloc`; under the address space limit, a thread that cannot be
created (`Resource temporarily unavailable`) or a shared library that cannot be loaded (the
dynamic loader's `failed to map segment`, exit code 127). -/
def isMemoryError (msg : String) : Bool :=
  ["out of memory", "bad_alloc", "Resource temporarily unavailable", "failed to map segment",
    "Cannot allocate memory"].any (msg.contains ·)

def parseResult (out : String) : Except String SolverResult := do
  let sexps ← SExpr.parseAll out
  let mut res : SolverResult := { status := "unknown", raw := out }
  let mut sawStatus := false
  let mut skolems : Std.HashMap String SExpr := {}
  for s in sexps do
    match s with
    | .atom a =>
      if !sawStatus then res := { res with status := a }; sawStatus := true
    | .list (.atom "instantiations" :: q :: tuples) =>
      -- (a quantifier of the solver's is printed as its formula, which may mention skolems)
      let (qid, sks) := match q with
        | .atom n => (n, skolems)
        | other => let (o, sks) := (other.expandLets.unSkolemDefs).run skolems; (o.toString, sks)
      let tuple (t : SExpr) : StateM (Std.HashMap String SExpr) (Array SExpr) := match t with
        | .list xs => xs.toArray.mapM (·.expandLets.unSkolemDefs)
        | t => return #[← t.expandLets.unSkolemDefs]
      let (ts, sks) := (tuples.toArray.mapM tuple).run sks
      skolems := sks
      res := { res with insts := res.insts.push (qid, ts) }
    | .list (.atom "skolem" :: _ :: rest) =>
      -- (`--print-skolem-definitions`: every skolemisation, also of formulas none of whose
      -- instances mention the skolems; their definitions, `SolverResult.skolems`)
      for r in rest do
        if let .list sks := r then
          skolems := (sks.mapM fun (t : SExpr) => t.expandLets.unSkolemDefs).run skolems |>.2
    | .list (.atom "error" :: _) =>
      if isMemoryError s.toString then
        -- (cvc5's `(error "std::bad_alloc")`, also while printing the core)
        res := { status := "unknown", raw := out, memOut := true }; sawStatus := true
      -- errors after a `sat`/`unknown` answer come from `(get-unsat-core)` and are harmless
      else if !sawStatus then throw s!"solver error: {s}"
    | .list xs =>
      if res.status == "unsat" && xs.all (· matches .atom _) then
        res := { res with core := xs.toArray.filterMap fun | .atom a => some a | _ => none }
  return { res with skolems }

/-- The answer of a solver process with output `out` and error output `err`: `parseResult`, but
`unknown` (`memOut`) if the solver reports that it ran out of memory (`smt.solverMemory`). -/
def interpretOutput (out err : String) : Except String SolverResult :=
  if isMemoryError err then .ok { status := "unknown", raw := out, memOut := true }
  else parseResult out

/-- The error for a solver whose first output is not an answer (`sat`, `unsat`, `unknown`, z3's
`timeout`) or an s-expression (an error): options of `smt.solverArgs` that print to standard
output, such as `--print-success` (`success` before the answer) or `--verbosity`, are not supported.
Checked only when `smt.solverArgs` is given. -/
def unexpectedOutput? (out : String) : Option String := do
  let first ← ((out.splitOn "\n").map (·.trimAscii.toString)).find? (· != "")
  let tok := (first.splitOn " ").head!
  if first.startsWith "(" || ["sat", "unsat", "unknown", "timeout"].contains tok then none
  let short := if first.length > 60 then (first.take 60).toString ++ "…" else first
  return s!"smt: the solver printed `{short}` before its answer: options of `smt.solverArgs` that \
    print to standard output (such as `--print-success` or `--verbosity`) are not supported"

/-- Whether the computation with the cancellation token `tk?` has been cancelled (the token of
`Core.Context`: the language server sets it when the command is to be re-elaborated). -/
def isCancelled (tk? : Option IO.CancelToken) : BaseIO Bool :=
  match tk? with
  | some tk => tk.isSet
  | none => pure false

/-- How a process run by `runWithTimeout` ended. -/
structure ProcOutput where
  out : String
  err : String
  exitCode : UInt32
  /-- killed at the time limit -/
  timedOut : Bool := false
  /-- killed because the computation was cancelled -/
  cancelled : Bool := false

/--
Run `cmd args`, killing it after `timeoutMs` milliseconds or when the token `cancelTk?` is set.
The process is started and reaped in the calling thread (see `launcher`); it is killed also when
this function throws.
-/
def runWithTimeout (cmd : String) (args : Array String) (timeoutMs : Nat)
    (cancelTk? : Option IO.CancelToken := none) : IO ProcOutput := do
  let child ← IO.Process.spawn { cmd, args, stdin := .null, stdout := .piped, stderr := .piped }
  let finished ← IO.mkRef false
  try
    let outT ← IO.asTask child.stdout.readToEnd .dedicated
    let errT ← IO.asTask child.stderr.readToEnd .dedicated
    -- `some cancelled` once the watchdog has killed the process
    let killed ← IO.mkRef (none : Option Bool)
    let deadline := (← IO.monoMsNow) + timeoutMs
    -- watchdog: polls in short steps, so that it ends soon after the solver does
    let watchdog ← IO.asTask (prio := .dedicated) do
      while !(← finished.get) do
        let c ← isCancelled cancelTk?
        if c || (← IO.monoMsNow) ≥ deadline then
          killed.set (some c)
          child.kill
          return
        IO.sleep 1
    let code ← child.wait
    finished.set true
    -- join the watchdog (≤ 1 ms): a dedicated thread still alive when `lean` exits makes it abort
    -- (exit 134), e.g. when `smt.trust` closes the last goal of a file right after the solver ends
    let _ ← IO.wait watchdog
    let out ← IO.ofExcept outT.get
    let err ← IO.ofExcept errT.get
    let k ← killed.get
    return { out, err, exitCode := code, timedOut := k == some false, cancelled := k == some true }
  catch e =>
    finished.set true
    try child.kill catch _ => pure ()
    let _ ← child.wait.toBaseIO
    throw e

/-- Debugging / surveys: with `SMT_DUMP_DIR=<dir>`, every script sent to a solver is written to a
file of its own in `dir`, with the command line as a first comment line. -/
def dumpScript (cmd : String) (args : Array String) (script : String) : IO Unit := do
  if let some dir ← IO.getEnv "SMT_DUMP_DIR" then
    try
      let f := s!"{dir}/{← IO.monoNanosNow}-{← IO.rand 0 1000000}.smt2"
      let argStr := " ".intercalate args.toList
      IO.FS.writeFile f (s!"; {cmd} {argStr}\n" ++ script)
    catch _ => pure ()

/-- Run solver `s` (`solverCmd`) on `script`. `memMB`: the memory limit (`smt.solverMemory`);
`cancelTk?`: the solver is killed when it is set (the answer is then `unknown`). -/
def runSolver (s : Solver) (timeoutMs : Nat) (script : String) (quantified : Bool := true)
    (extra : Array String := #[]) (user : Array String := #[]) (memMB : Nat := 0)
    (cancelTk? : Option IO.CancelToken := none) : IO SolverResult := do
  let (cmd, args) ← solverCmd s timeoutMs quantified extra user memMB
  -- (as `IO.FS.withTempFile`, but a file that cannot be removed afterwards, e.g. one a cleaner
  -- already removed, does not cost the answer)
  let (h, path) ← IO.FS.createTempFile
  try
    h.putStr script
    h.flush
    dumpScript cmd args script
    let t0 ← IO.monoMsNow
    let p ← try
        runWithTimeout cmd (args.push path.toString) timeoutMs cancelTk?
      catch e => throw <| IO.userError s!"smt: could not run `{cmd}` ({e}). Is it installed and on PATH?"
    let elapsed := (← IO.monoMsNow) - t0
    if !user.isEmpty && !p.cancelled then
      if let some msg := unexpectedOutput? p.out then throw <| IO.userError msg
    if p.timedOut || p.cancelled then
      return { status := "unknown", raw := p.out, timedOut := p.timedOut }
    -- (the launcher could not execute the solver)
    if (p.exitCode == 126 || p.exitCode == 127) && p.out.isEmpty && !isMemoryError p.err then
      throw <| IO.userError s!"smt: could not run the solver: {p.err}"
    match interpretOutput p.out p.err with
    | .ok r =>
      return { r with timedOut := r.status != "unsat" && r.status != "sat" && elapsed ≥ timeoutMs }
    | .error e => throw <| IO.userError s!"smt: could not parse solver output ({e}):\n{p.out}\n{p.err}"
  finally
    try IO.FS.removeFile path catch _ => pure ()

/-- `runSolver` with the memory limit `smt.solverMemory`, killed when the elaboration is cancelled
(the cancellation token of `Core.Context`; this then throws the interrupt exception). -/
def runSolverM (s : Solver) (timeoutMs : Nat) (script : String) (quantified : Bool := true)
    (extra : Array String := #[]) (user : Array String := #[]) : CoreM SolverResult := do
  let r ← runSolver s timeoutMs script quantified extra user (smt.solverMemory.get (← getOptions))
    (← read).cancelTk?
  Core.checkInterrupted
  return r

end Smgmt
