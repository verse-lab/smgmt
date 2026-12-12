import Auto
/-!
`auto_bench [h₁, …, hₙ]`: `auto [*, lemmas…] d[defs…]` with the hints sorted automatically.

The benchmark files give one flat list of names (lemmas and definitions alike, like `grind [..]`
or `smt [..]`). lean-auto needs definitions in `d[..]` (their definitional equations) and lemmas
as terms; a definition given as a term is an error ("proposition expected"). So: a name that
resolves to a global definition whose type is not a `Prop` goes to `d[..]`; an inductive predicate
is replaced by its constructors and an inductive data type is dropped (lean-auto handles inductive
types itself; a type is not a valid hint); everything else (theorems, local hypotheses, terms) is
a term hint. `*` (all local hypotheses) is always added:
without it lean-auto only uses the goal and its binders. Duplicates are dropped (lean-auto
rejects duplicated hints).
-/
namespace LeanAutoBench
open Lean Elab Tactic Meta

syntax (name := autoBench) "auto_bench" (" [" term,* "]")? : tactic

@[tactic autoBench] def evalAutoBench : Tactic := fun stx => withMainContext do
  let hs : Array Term := if stx[1].isNone then #[] else (stx[1][1].getSepArgs).map (⟨·⟩)
  let mut terms : Array Term := #[]
  let mut defs : Array Ident := #[]
  let mut seen : Std.HashSet String := {}
  for h in hs do
    let key := toString h.raw.prettyPrint
    if seen.contains key then continue
    seen := seen.insert key
    let mut handled := false
    if h.raw.isIdent && ((← getLCtx).findFromUserName? h.raw.getId).isNone then
      if let some c ← (try some <$> realizeGlobalConstNoOverload h.raw catch _ => pure none) then
        match ← getConstInfo c with
        | .inductInfo iv =>
          handled := true
          let isPred ← forallTelescopeReducing iv.type fun _ b => return b.isProp
          if isPred then
            for ctor in iv.ctors do
              terms := terms.push (mkIdent ctor)
        | ci =>
          if ci.isDefinition && !(← isProp ci.type) then
            handled := true
            defs := defs.push (mkIdent c)
    unless handled do terms := terms.push h
  let elems : Array (TSyntax `Auto.hintelem) ←
    terms.mapM fun t => `(Auto.hintelem| $t:term)
  let star ← `(Auto.hintelem| *)
  let elems := #[star] ++ elems
  let tac ← if defs.isEmpty then `(tactic| auto [$elems,*])
    else `(tactic| auto [$elems,*] d[$defs,*])
  evalTactic tac

end LeanAutoBench
