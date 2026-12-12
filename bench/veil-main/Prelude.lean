/-! [veil-main bench prelude] Inserted after the imports of every generated (non-module) copy of a
Veil example by bench/veil-main/run.py.

* `veil_bench_wrap (tacs)` runs `tacs` and appends one JSON line per call to `$VEIL_BENCH_LOG`
  (discharger, success, wall time, error message); with `$VEIL_BENCH_GOALS`, writes each goal as a
  closed statement (for repros); with `$VEIL_BENCH_ONLY` (file of VC names), other VCs get `sorry`.
* `#veil_bench_dump` waits for the induction VCs of the current module and appends one JSON line
  per VC to `$VEIL_BENCH_OUT` (status, Veil's own per-discharger times and errors).
-/
namespace VeilBench
open Lean Elab Command Tactic

def appendLine (path : String) (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn s
  h.flush

def vcOfDischarger (d : String) : String := Id.run do
  let parts := d.splitOn "_"
  if parts.length < 3 then return d
  let style := parts.getLast!
  let base := parts.take (parts.length - 2)
  let base := if style == "TR" && base.getLast? == some "tr" then base.dropLast else base
  return "_".intercalate base

def selected (disch : String) : IO Bool := do
  let some f ← IO.getEnv "VEIL_BENCH_ONLY" | return true
  let names := (← IO.FS.readFile f).splitOn "\n" |>.map (·.trimAscii.toString)
  let parts := disch.splitOn "_"
  let raw := "_".intercalate (parts.take (parts.length - 2))
  return names.contains (vcOfDischarger disch) || names.contains raw

def dumpGoal (disch : String) : TacticM Unit := do
  let some dir ← IO.getEnv "VEIL_BENCH_GOALS" | return
  let g ← getMainGoal
  g.withContext do
    let fvars := (← getLCtx).foldl (fun acc d => if d.isImplementationDetail then acc else acc.push d.toExpr) #[]
    let ty ← instantiateMVars (← Meta.mkForallFVars fvars (← g.getType))
    let fmt ← withOptions (fun o => o |>.set `pp.fullNames true |>.set `pp.funBinderTypes true
        |>.set `pp.proofs true |>.set `pp.letVarTypes true |>.set `pp.coercions false
        |>.set `pp.maxSteps 10000000 |>.set `pp.deepTerms true |>.set `pp.oneline false) do
      Meta.ppExpr ty
    IO.FS.createDirAll dir
    IO.FS.writeFile (System.FilePath.mk dir / s!"{disch}.lean")
      s!"-- goal of Veil discharger {disch}\ntheorem {disch} :\n{fmt.pretty 100}\n := by\n  smgmt\n"

syntax (name := wrap) "veil_bench_wrap " "(" tacticSeq ")" : tactic

@[tactic wrap] def evalWrap : Tactic := fun stx => do
  let tacs := stx[2]
  let disch := toString (Smt.asyncState.getState (← getEnv)).name
  unless ← selected disch do
    evalTactic (← `(tactic| sorry))
    return
  let log? ← IO.getEnv "VEIL_BENCH_LOG"
  try dumpGoal disch catch _ => pure ()
  let nHyps ← (← getMainGoal).withContext do
    return (← getLCtx).foldl (fun n d => if d.isImplementationDetail then n else n + 1) 0
  let t0 ← IO.monoNanosNow
  let record (ok : Bool) (msg : String) : TacticM Unit := do
    let t1 ← IO.monoNanosNow
    if let some p := log? then
      appendLine p <| Json.compress <| Json.mkObj [
        ("discharger", toJson disch), ("ok", toJson ok),
        ("ms", toJson ((t1 - t0).toFloat / 1e6)), ("hyps", toJson nHyps),
        ("msg", toJson (msg.take 3000))]
  tryCatchRuntimeEx (do evalTactic tacs; record true "") fun ex => do
    record false (← ex.toMessageData.toString)
    throw ex

/-- Veil's own `veil_smt`, bypassing the `macro_rules` with which `run.py --wrap` routes
`veil_smt` through `veil_bench_wrap`. -/
syntax (name := stockSmt) "veil_bench_stock_smt" : tactic

@[tactic stockSmt] def evalStockSmt : Tactic := fun _ => do
  Veil.elabVeilSmtTactics (← `(tactic| veil_smt))

private def resultJson (res : Veil.DischargerResult Veil.SmtResult) : Json :=
  match res with
  | .error exs time => Json.mkObj [("status", "error"), ("time", toJson time),
      ("exceptions", Json.arr (exs.map fun e => match e.2 with
        | .str s => toJson (s.take 3000)
        | j => toJson (j.compress.take 3000)))]
  | .proven w _ time => Json.mkObj [("status", "proven"), ("time", toJson time),
      ("sorry", toJson (w.map (·.hasSorry) |>.getD false))]
  | r@(.disproven _ time) | r@(.unknown _ time) =>
      Json.mkObj [("status", toJson r.kindString), ("time", toJson time)]

def vcJson (vc : Veil.VCResult Veil.VCMetadata Veil.SmtResult) : Json :=
  Json.mkObj [
    ("id", toJson vc.id), ("name", toJson vc.name.toString),
    ("status", match vc.status with | some s => toJson s | none => Json.null),
    ("alternativeFor", toJson vc.alternativeFor), ("isDormant", toJson vc.isDormant),
    ("proofHasSorry", toJson vc.proofHasSorry),
    ("totalTime", toJson vc.timing.totalTime),
    ("successfulTime", toJson vc.timing.successfulDischargerTime),
    ("dischargers", Json.arr <| vc.timing.dischargers.map fun d => Json.mkObj [
      ("name", toJson d.name.toString), ("isInteractive", toJson d.isInteractive),
      ("result", match d.status with
        | .finished r => resultJson r
        | .running => Json.mkObj [("status", "running")]
        | .notStarted => Json.mkObj [("status", "notStarted")])])]

elab "#veil_bench_dump" : command => do
  let some path ← IO.getEnv "VEIL_BENCH_OUT" | return
  let filter := Veil.VCMetadata.isInduction
  let t0 ← IO.monoMsNow
  repeat
    let mgr ← Veil.Verifier.readVCManager
    if mgr.isDoneFiltered filter then
      let r ← liftCoreM (mgr.toResults filter (includeTheoremText := false))
      let t1 ← IO.monoMsNow
      for vc in r.vcs do
        appendLine path (Json.compress (vcJson vc))
      appendLine path <| Json.compress <| Json.mkObj [("summary", true),
        ("waitedMs", toJson (t1 - t0)), ("totalVCs", toJson r.totalVCs),
        ("totalSolved", toJson r.totalSolved), ("totalTime", toJson r.totalTime)]
      return
    IO.sleep 100

end VeilBench
