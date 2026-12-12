import Smgmt
/-! Proof route: the auxiliary theorem of the replayed proof is closed over the locals it uses
and, transitively, those their types mention — with the types' assigned metavariables
instantiated. Veil's VCs have locals whose types mention a type local only through an assigned
metavariable (some protocol VCs: `th.f : ?m → ℤ → ℤ → Bool` with `?m := β`); on 5a68e2f that local was
left out: "(kernel) declaration has free variables", in every phase, then the instance route
(1.0–1.5 s instead of master's 0.2–0.6 s). -/

set_option smt.reconstruction "proof"
set_option smt.proofFallback false

namespace ProofReconClosure

open Lean Elab Tactic Meta in
/-- The binders of the goal `∀ xs, …` introduced as locals whose types have the local `β`
replaced by a metavariable `?m := β` (not instantiated, as `intro` would): they mention `β` only
through `?m`. -/
elab "intro_via_mvar" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let some βd := (← getLCtx).findFromUserName? `β | throwError "no β"
    let β := βd.toExpr
    let m ← mkFreshExprMVar (← inferType β)
    m.mvarId!.assign β
    let mut t := (← g.getType).replace fun e => if e == β then some m else none
    let mut lctx ← getLCtx
    let mut fvs : Array Expr := #[]
    while true do
      let .forallE n d b _ := t | break
      let fid ← mkFreshFVarId
      lctx := lctx.mkLocalDecl fid n (d.instantiateRev fvs)
      fvs := fvs.push (mkFVar fid)
      t := b
    let insts ← getLocalInstances
    let g' ← mkFreshExprMVarAt lctx insts (t.instantiateRev fvs) (kind := .syntheticOpaque)
    g.assign (← withLCtx lctx insts (mkLambdaFVars fvs g'))
    replaceMainGoal [g'.mvarId!]

-- (ground: no binder over `β` in the readings either)
example (β : Type) : ∀ (b : β) (f : β → Int), f b ≥ 0 → f b + 1 > 0 := by
  intro_via_mvar
  smt

example (β : Type) : ∀ (b c : β) (P : β → Prop), b = c → P b → P c := by
  intro_via_mvar
  smt

end ProofReconClosure
