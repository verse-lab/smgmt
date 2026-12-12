module
public meta import Smgmt.Tactic

public meta section
/-!
# The keyword `smt`

`import Smgmt` provides the tactic under both names, `smt` and `smgmt`; `import Smgmt.Core` only
under `smgmt`. lean-smt (imported e.g. by Veil) declares a tactic `smt` of its own: in a project
that imports lean-smt, import `Smgmt.Core` and write `smgmt`, so that `smt` stays lean-smt's
(both keywords in scope would make every `smt` call ambiguous).
-/
namespace Smgmt
open Lean Elab Tactic

/-- The SMT tactic of `Smgmt` (the same as `smgmt`): `smt`, `smt [facts]`, `smt only [facts]`. -/
syntax (name := smtTac) "smt" (&" only")? (" [" term,* "]")? : tactic

@[tactic smtTac] def evalSmtKeyword : Tactic := evalSmt

end Smgmt
