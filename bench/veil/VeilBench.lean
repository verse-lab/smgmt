import Veil
import Smgmt.Core
/-!
# Benchmark helpers for running Veil's examples with different VC dischargers

Copied into the Veil workspace by `bench/veil/setup.sh` (a non-module file, so it can import both
Veil and the snapshot of our library).

* `veil_bench_wrap (tacs)` runs `tacs` (the discharge step: Veil's `veil_smt` = lean-smt, or our
  `smgmt`) and
  appends one JSON line per call to `$VEIL_BENCH_LOG`: discharger name, success, wall time (ms),
  error message. With `$VEIL_BENCH_ONLY` (a file of VC names), the goals of other VCs are closed
  with `sorry` instead (used by the mini benchmark). Generated example files route `veil_smt` (Veil's call of lean-smt, the final step
  of every invariant VC, also after the case splits of the TR-style fallback) through it with
  `macro_rules`.
* `#veil_bench_dump` waits until all induction VCs of the current Veil module are done and
  appends one JSON line per VC to `$VEIL_BENCH_OUT` (status, Veil's own per-discharger times).
-/
open Lean Elab Command Tactic

namespace VeilBench

def appendLine (path : String) (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn s
  h.flush

syntax (name := wrap) "veil_bench_wrap " "(" tacticSeq ")" : tactic

/-- The VC of a discharger name: `<vc>_<n>_WP`, or `<vc>_tr_<n>_TR` for its TR-style alternative. -/
def vcOfDischarger (d : String) : String := Id.run do
  let parts := d.splitOn "_"
  if parts.length < 3 then return d
  let style := parts.getLast!
  let base := parts.take (parts.length - 2)
  let base := if style == "TR" && base.getLast? == some "tr" then base.dropLast else base
  return "_".intercalate base

/-- `$VEIL_BENCH_ONLY`: a file with one VC name per line; goals of other VCs are closed with
`sorry` (and not timed), so only the selected VCs reach the discharger. -/
def selected (disch : String) : IO Bool := do
  let some f ← IO.getEnv "VEIL_BENCH_ONLY" | return true
  let names := (← IO.FS.readFile f).splitOn "\n" |>.map (·.trimAscii.toString)
  -- a TR-style *primary* VC is itself named `…_tr` (its discharger `…_tr_0_TR`)
  let parts := disch.splitOn "_"
  let raw := "_".intercalate (parts.take (parts.length - 2))
  return names.contains (vcOfDischarger disch) || names.contains raw

/-- Veil's own `veil_smt` (lean-smt, as Veil calls it), bypassing the `macro_rules` with which
generated files route `veil_smt` to `veil_bench_wrap`. -/
syntax (name := stockSmt) "veil_bench_stock_smt" : tactic

@[tactic stockSmt] def evalStockSmt : Tactic := fun _ => do
  Veil.elabVeilSmtTactics (← `(tactic| veil_smt))

/-- Induction VC dischargers are named `…_WP` / `…_TR`; the others (`sat trace` / `unsat trace`
queries, which need models) always use Veil's own `veil_smt`. -/
def isInductionDischarger (d : String) : Bool :=
  d.endsWith "_WP" || d.endsWith "_TR"

/-- Thrown (after logging) when the wrapped tactic fails. Generated files route `veil_smt` here
with `macro_rules`; if the expansion threw an ordinary error, `evalTactic` would fall back to the
next elaborator of `veil_smt` -- Veil's own, i.e. lean-smt -- and silently run lean-smt after our
tactic failed. `evalTactic` re-throws internal exceptions other than `unsupportedSyntax`/`abort`
without trying alternatives; `first`, `try` and Veil's discharger still catch it as a failure. -/
initialize benchFailId : InternalExceptionId ← registerInternalExceptionId `veilBenchFail

/-- `$VEIL_BENCH_GOALS`: a directory; each wrapped goal is written there as `<discharger>.lean`,
a closed statement (all hypotheses and local types reverted) for repros. -/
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
      s!"-- goal of Veil discharger {disch}\ntheorem {disch} :\n{fmt.pretty 100}\n := by\n  smt\n"

@[tactic wrap] def evalWrap : Tactic := fun stx => do
  let tacs := stx[2]
  let disch := (Smt.asyncState.getState (← getEnv)).name
  unless isInductionDischarger (toString disch) do
    evalStockSmt stx
    return
  unless ← selected (toString disch) do
    evalTactic (← `(tactic| sorry))
    return
  let log? ← IO.getEnv "VEIL_BENCH_LOG"
  try dumpGoal (toString disch) catch _ => pure ()
  let nHyps := (← getMainGoal).withContext do
    return (← getLCtx).foldl (fun n d => if d.isImplementationDetail then n else n + 1) 0
  let nHyps ← nHyps
  let t0 ← IO.monoNanosNow
  let record (ok : Bool) (msg : String) : TacticM Unit := do
    let t1 ← IO.monoNanosNow
    if let some p := log? then
      appendLine p <| Json.compress <| Json.mkObj [
        ("discharger", toJson (toString disch)), ("ok", toJson ok),
        ("ms", toJson ((t1 - t0).toFloat / 1e6)), ("hyps", toJson nHyps),
        ("msg", toJson (msg.take 3000))]
  -- also catch runtime exceptions (heartbeats, recursion depth): they would fall back as well
  tryCatchRuntimeEx (do evalTactic tacs; record true "") fun ex => do
    if let .internal id _ := ex then
      if id == benchFailId then throw ex
    record false (← ex.toMessageData.toString)
    throw (.internal benchFailId)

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
    ("metadata", toJson vc.metadata),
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

/-- `distinctN []` (for unfolding Veil's enum-distinctness facts, stated with lean-smt's
`distinctN`, into pairwise disequalities: experiment config `ours-distinct`). -/
theorem distinctN_nil' {α : Type u} : distinctN ([] : List α) ↔ True := by
  simp [distinctN, distinctPairs, andN]

/-! Veil's `distinctN [c₁, …, cₙ]` facts (lean-smt's definition) need no handler here any more:
our library recognises lean-smt's `distinctN` by name and gives the solver its definitional
unfolding into pairwise disequalities as a proved fact (`Smgmt/Foreign.lean`). -/

end VeilBench
