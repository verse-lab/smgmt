import Smgmt
/-! The script's symbols for locals do not carry macro scopes. Locals that the preprocessing makes
(`cases` on an existential hypothesis) have hygienic names (`w._@….._hyg.397`); a symbol made from
such a name depended on the macro-scope counter, i.e. on what ran before, so the same problem got
different scripts in `auto`'s two routes, and the instance route solved it again instead of
reusing the certificate route's answer (a protocol VC, `(declare-fun w.__._unknown….._hyg.397 () peer)`
vs `…_hyg.402`; smgmt 32da7ea). -/
namespace SmgmtTests.ScriptNames

open Lean Elab Tactic in
/-- `smt` with `smt.dump`; fails if the script mentions a macro scope. -/
elab "smt_no_macro_scopes" : tactic => do
  let (h, path) ← IO.FS.createTempFile
  h.flush
  withOptions (fun o => o.set `smt.dump path.toString) (evalTactic (← `(tactic| smt)))
  let script ← IO.FS.readFile path
  IO.FS.removeFile path
  if (script.splitOn "_hyg").length > 1 then
    throwError "the script mentions macro scopes:\n{script}"

example (U : Type) (P : U → Prop) (Q : Prop) (h : ∃ a b : U, P a ∧ P b ∧ a ≠ b)
    (h' : ∀ x y : U, P x → P y → x ≠ y → Q) : Q := by
  smt_no_macro_scopes

end SmgmtTests.ScriptNames
