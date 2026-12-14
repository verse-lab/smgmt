import Smgmt
/-! Proof route: costs that must grow linearly with the certificate, checked by the replay's
statistics (deterministic counts, not wall-clock time). -/
namespace ProofReconScale
open Lean Elab Command

def usum : List Int → Int
  | [] => 0
  | x :: xs => x + usum xs

/-- The numbers of the trace line `proof replayed: N steps, F by fallback tactics, S locals
scanned by the scopes` of elaborating `cmd`. -/
def replayCounts (cmd : TSyntax `command) : CommandElabM (Nat × Nat) := do
  let msgs ← modifyGet fun s => (s.messages, { s with messages := {} })
  elabCommand cmd
  let out := (← get).messages
  modify fun s => { s with messages := msgs }
  for m in out.toList do
    let str ← m.toString
    if m.severity == .error then throwError "smt failed: {str}"
    for l in str.splitOn "\n" do
      if let [_, r] := l.splitOn "proof replayed: " then
        let ws := r.splitOn " "
        if let (some n, some s) := (ws[0]!.toNat?, (ws[6]?.bind String.toNat?)) then return (n, s)
  throwError "no replay statistics"

/-! The dependency scan of `step-pop` (which locals go into a scope's lambda) looks at each local
once (`Replay.scopeDeps`). It scanned every local after the scope's assumption, per scope; with
cvc5's nested scopes that was quadratic: 35 889 locals for 951 steps (scaling's
`scale_unroll_32`; `scale_unroll_64`: 5.8 s of a 9.1-s replay, before the fix). -/
#eval show CommandElabM Unit from do
  let (n, s) ← replayCounts (← `(command|
    set_option smt.reconstruction "proof" in
    set_option trace.smgmt true in
    example (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : Int) :
        usum [x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16] =
          x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 + x15 + x16 := by
      smt [usum]))
  unless n > 300 && s ≤ 3 * n do throwError "scope scan: {s} locals for {n} steps"

end ProofReconScale
