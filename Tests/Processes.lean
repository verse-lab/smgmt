import Smgmt
/-! Solver processes are resource-safe (`Smgmt/Solver.lean`, `Smgmt/Portfolio.lean`): the loser
of a race and solvers of a cancelled elaboration are killed and reaped before the call returns;
a solver dies with the thread (and so the process) that started it (`launcher`); a solver that
runs out of memory (`smt.solverMemory`) answers `unknown`. -/

open Lean Smgmt

namespace ProcTest

/-- The child processes of this Lean process (`ps` itself excluded). -/
def children : IO (Array String) := do
  let pid ← IO.Process.getPID
  let out ← IO.Process.output { cmd := "ps", args := #["-o", "pid=,stat=,comm=", "--ppid", toString pid] }
  return (out.stdout.splitOn "\n").toArray.filter fun l =>
    !l.trimAscii.isEmpty && !(l.splitOn " " |>.filter (· != "")).getLast?.any (· == "ps")

def assertNoChildren (what : String) : IO Unit := do
  let cs ← children
  unless cs.isEmpty do throw <| IO.userError s!"{what}: processes left: {cs}"

/-- A command that runs for 30 s (through the `launcher`, as the solvers are); the script file is
its `$1`. -/
def sleeper : IO RaceCfg := do
  let (cmd, args) ← launch 4096 (← resolveCmd "sh") #["-c", "exec sleep 30", "sh"]
  return { cmd, args, script := "" }

def tinyUnsat : String := "(set-logic QF_UF)\n(declare-const a Bool)\n(assert (! (and a (not a)) :named h))\n(check-sat)\n(get-unsat-core)\n"

/-- The pigeonhole problem with `n + 1` pigeons and `n` holes: hard for both solvers at `n = 40`. -/
def php (n : Nat) : String := Id.run do
  let mut s := "(set-logic QF_UF)\n"
  for i in [0:n+1] do
    for j in [0:n] do s := s ++ s!"(declare-const p{i}_{j} Bool)\n"
  for i in [0:n+1] do
    s := s ++ "(assert (or" ++ String.join ((List.range n).map fun j => s!" p{i}_{j}") ++ "))\n"
  for j in [0:n] do
    for a in [0:n+1] do
      for b in [a+1:n+1] do s := s ++ s!"(assert (or (not p{a}_{j}) (not p{b}_{j})))\n"
  return s ++ "(check-sat)\n"

end ProcTest

open ProcTest

-- the loser of a race (a process that would run for 30 s) is gone when z3's answer wins
#eval show IO Unit from do
  let (zc, za) ← solverCmd .z3 10000 (memMB := 4096)
  let t0 ← IO.monoMsNow
  let (r, w) ← race #[← sleeper, { cmd := zc, args := za, script := tinyUnsat }] 10000
  unless r.status == "unsat" && w == 1 do throw <| IO.userError s!"race: {r.status} {w}"
  unless (← IO.monoMsNow) - t0 < 5000 do throw <| IO.userError "race: the loser was waited for"
  assertNoChildren "race"

-- a race is killed when its cancellation token is set (the editor re-elaborating the command)
#eval show IO Unit from do
  let tk ← IO.CancelToken.new
  let _ ← IO.asTask (do IO.sleep 300; tk.set)
  let t0 ← IO.monoMsNow
  let (r, _) ← race #[← sleeper, ← sleeper] 20000 (cancelTk? := some tk)
  unless r.status == "unknown" && (← IO.monoMsNow) - t0 < 5000 do
    throw <| IO.userError s!"cancelled race: {r.status} after {(← IO.monoMsNow) - t0}ms"
  assertNoChildren "cancelled race"

-- so is a single solver (`runSolverM`): the interrupt exception is rethrown
#eval show CoreM Unit from do
  let tk ← IO.CancelToken.new
  let _ ← IO.asTask (do IO.sleep 300; tk.set)
  let t0 ← IO.monoMsNow
  let r ← controlAt (EIO Exception) fun runInBase =>
    (runInBase (withTheReader Core.Context (fun c => { c with cancelTk? := some tk })
      (runSolverM .cvc5 20000 (php 40) (quantified := false)))).toBaseIO
  match r with
  | .error ex => unless ex.isInterrupt do throwError "cancelled solver: {ex.toMessageData}"
  | .ok r => throwError "cancelled solver: not interrupted ({r.status})"
  unless (← IO.monoMsNow) - t0 < 5000 do throwError "cancelled solver: not killed"
  assertNoChildren "cancelled solver"

-- a solver dies with its parent (`setpriv --pdeathsig`), as when `lean` is killed: here a shell
-- that starts the `sleeper` in the background and exits
#eval show IO Unit from do
  unless (← resolveCmd "setpriv").contains '/' do return
  let s ← sleeper
  let cmdline := " ".intercalate ((#[s.cmd] ++ s.args.push "x").toList.map fun a => s!"'{a}'")
  let out ← IO.Process.output
    { cmd := "sh", args := #["-c", s!"{cmdline} >/dev/null 2>&1 & echo $!; sleep 0.2"] }
  let pid := out.stdout.trimAscii.toString
  IO.sleep 500
  let ps ← IO.Process.output { cmd := "ps", args := #["-o", "stat=", "-p", pid] }
  -- (gone, or a zombie not reaped yet by its new parent)
  unless ps.stdout.trimAscii.isEmpty || ps.stdout.trimAscii.toString.startsWith "Z" do
    let _ ← IO.Process.output { cmd := "kill", args := #["-9", pid] }
    throw <| IO.userError s!"orphan {pid} still running: {ps.stdout}"

-- out of memory is `unknown` (`memOut`): cvc5 under 30 MB fails at once (`std::bad_alloc`), z3
-- stops at its own limit (`-memory:`)
#eval show IO Unit from do
  unless (← resolveCmd "prlimit").contains '/' do return
  let r ← runSolver .cvc5 10000 tinyUnsat (quantified := false) (memMB := 30)
  unless r.status == "unknown" && r.memOut do throw <| IO.userError s!"cvc5: {r.status} {r.memOut}"
  let r ← runSolver .z3 10000 (php 40) (memMB := 30)
  unless r.status == "unknown" && r.memOut do throw <| IO.userError s!"z3: {r.status} {r.memOut}"
  -- (and the default limit does not get in the way)
  let r ← runSolver .cvc5 10000 tinyUnsat (quantified := false) (memMB := 4096)
  unless r.status == "unsat" do throw <| IO.userError s!"cvc5 (4096 MB): {r.status}"
  assertNoChildren "memory"
