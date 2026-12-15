module
public meta import Smgmt.Solver

public meta section
/-!
# Solver configurations in a staggered race

Two uses (`evalSmtMain`):
* cvc5 with finite model finding (`--finite-model-find`, which Veil passes) refutes some problems
  at once and runs into the time limit on others that cvc5's default strategy refutes in
  milliseconds, and vice versa (Veil's full 10 s run, class R3);
* the solver portfolio (`smt.portfolio`): z3 proves some problems at once on which cvc5 gives up
  or times out (MBQI finds the instances of `∀ x, f x < 3`, `∀ x y, f x = f y → x = y` refuting
  injectivity into 3 values; linear `mod` by constants), and vice versa.

`race` starts the first racer; each further racer starts when its delay has passed without a
definite answer (`unsat` or `sat`), or at once when all racers started so far have given up
(`unknown`, an error). The first definite answer wins; the other processes are killed. An answer
of the first racer within the first delay costs nothing extra (the later racers' scripts are not even
rendered).
-/
namespace Smgmt
open Lean

/-- One configuration of a race: a command line (without the script file) and the script. -/
structure RaceCfg where
  cmd : String
  args : Array String
  /-- the script, rendered (and written to a file) only when the racer starts: a racer that
  starts after a delay usually does not start at all -/
  script : Thunk String
  /-- start after this many milliseconds (from the start of the race) without a definite answer -/
  delayMs : Nat := 0
  /-- the command line has options of `smt.solverArgs`: an output that does not begin with an
  answer is an error (`unexpectedOutput?`) -/
  userArgs : Bool := false
  deriving Inhabited

private structure Racer where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  out : Task (Except IO.Error String)
  err : Task (Except IO.Error String)

private def Racer.start (cmd : String) (args : Array String) : IO Racer := do
  let child ← IO.Process.spawn { cmd, args, stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask child.stdout.readToEnd .dedicated
  let err ← IO.asTask child.stderr.readToEnd .dedicated
  return { child, out, err }

/-- The answer of a finished racer; an output that does not parse (a solver error, e.g. z3 on a
construct it does not support) is reported as status `error`; running out of memory as
`unknown` (`interpretOutput`). `userArgs`: `RaceCfg.userArgs`. -/
private def Racer.result (r : Racer) (userArgs : Bool) : IO SolverResult := do
  let code ← r.child.wait
  let out ← IO.ofExcept r.out.get
  let err ← IO.ofExcept r.err.get
  if userArgs then
    if let some msg := unexpectedOutput? out then return { status := "error", raw := msg }
  -- (the launcher could not execute the solver)
  if (code == 126 || code == 127) && out.isEmpty && !isMemoryError err then
    return { status := "error", raw := s!"smt: could not run the solver: {err}" }
  match interpretOutput out err with
  | .ok res => return res
  | .error e => return { status := "error", raw := s!"smt: could not parse solver output ({e}):\n{out}\n{err}" }

private def definite (r : SolverResult) : Bool := r.status == "unsat" || r.status == "sat"

/--
Race the configurations `cfgs` (see the module docstring) with the time limit `timeoutMs` (from
the start of the race). Returns the first definite answer (`unsat`/`sat`) and the index of its
configuration; if none gives one, the answer of the first configuration (`unknown`, or `error`
if it failed) and index 0. A process that does not finish in time is killed (`timedOut`).

All processes still running when the race ends are killed and reaped before it returns: the
losers, at the time limit, when the token `cancelTk?` is set (or the task is cancelled; the
answer is then `unknown`), and when this throws. The processes are started and reaped in the
calling thread (see `launcher`).
-/
def race (cfgs : Array RaceCfg) (timeoutMs : Nat) (cancelTk? : Option IO.CancelToken := none) :
    IO (SolverResult × Nat) := do
  if cfgs.isEmpty then return ({ status := "unknown" }, 0)
  -- the script files written so far (one per distinct script, written when the first racer
  -- that needs it starts)
  let files ← IO.mkRef (#[] : Array (String × System.FilePath))
  -- the racers started whose answers have not been collected yet
  let live ← IO.mkRef (#[] : Array (Nat × Racer))
  try
    let pathOf (c : RaceCfg) : IO System.FilePath := do
      let script := c.script.get
      if let some (_, p) := (← files.get).find? (·.1 == script) then return p
      let (h, path) ← IO.FS.createTempFile
      files.modify (·.push (script, path))
      h.putStr script
      h.flush
      return path
    let t0 ← IO.monoMsNow
    let start (i : Nat) : IO Racer := do
      let c := cfgs[i]!
      let path ← pathOf c
      dumpScript c.cmd c.args c.script.get
      let r ← try Racer.start c.cmd (c.args.push path.toString)
        catch e => throw <| IO.userError s!"smt: could not run `{c.cmd}` ({e}). Is it installed and on PATH?"
      live.modify (·.push (i, r))
      return r
    let mut racers : Array (Option Racer) := Array.replicate cfgs.size none
    let mut results : Array (Option SolverResult) := Array.replicate cfgs.size none
    racers := racers.set! 0 (some (← start 0))
    repeat
      let now ← IO.monoMsNow
      if (← isCancelled cancelTk?) || (← IO.checkCanceled) then
        return ({ status := "unknown" }, 0)
      -- collect finished answers
      for i in [0:cfgs.size] do
        if let some r := racers[i]! then
          if results[i]!.isNone && (← IO.hasFinished r.out) then
            results := results.set! i (some (← r.result cfgs[i]!.userArgs))
            live.modify (·.filter (·.1 != i))
      -- a definite answer wins (the others are killed below)
      let mut winner : Option Nat := none
      for i in [0:cfgs.size] do
        if winner.isNone && (results[i]!.any definite) then winner := some i
      if let some w := winner then
        return (results[w]!.get!, w)
      -- start the next racer after its delay, or at once when all started ones gave up
      let started := (racers.filter (·.isSome)).size
      let allDone := (List.range cfgs.size).all fun i => racers[i]!.isNone || results[i]!.isSome
      if started < cfgs.size && (allDone || now - t0 ≥ cfgs[started]!.delayMs) then
        racers := racers.set! started (some (← start started))
        continue
      if allDone then break
      if now - t0 ≥ timeoutMs then
        return ({ (results[0]!.getD {status := "unknown"}) with status := "unknown", timedOut := true }, 0)
      IO.sleep 1
    let r := results[0]!.getD { status := "unknown" }
    let elapsed := (← IO.monoMsNow) - t0
    return ({ r with timedOut := elapsed ≥ timeoutMs && r.status != "error" }, 0)
  finally
    -- kill the racers still running (all at once), then reap them
    let rs ← live.get
    for (_, r) in rs do
      try r.child.kill catch _ => pure ()
    for (_, r) in rs do
      let _ ← r.child.wait.toBaseIO
      -- (and join their output readers, which end at once: see `runWithTimeout`)
      let _ ← IO.wait r.out
      let _ ← IO.wait r.err
    for (_, p) in ← files.get do
      try IO.FS.removeFile p catch _ => pure ()

/-- `race` killed when the elaboration is cancelled (the cancellation token of `Core.Context`;
this then throws the interrupt exception). -/
def raceM (cfgs : Array RaceCfg) (timeoutMs : Nat) : CoreM (SolverResult × Nat) := do
  let r ← race cfgs timeoutMs (← read).cancelTk?
  Core.checkInterrupted
  return r

end Smgmt
