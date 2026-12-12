module
public meta import Lean

public meta section
/-!
# The `@[smt]` attribute

Lemmas tagged `@[smt]` are offered to the SMT solver by default (after a relevance filter and
monomorphisation).  Tagging a *definition* means "use its equation lemmas".
`@[smt always]` exempts a fact from the relevance filter; `@[smt guarded]` makes it relevant only
when the constants it needs occur in the problem: those of its premises and left-hand side for a
rewrite rule `l = r` / `l ↔ r`, all of them otherwise. That is for facts about a predicate,
such as `List.Sublist` or `List.Perm`, which mention common constants: `l₁ <+ l₂ → l₁.length ≤
l₂.length` should not come with every `length`. (Facts about the constructors of a type,
such as an exhaustiveness lemma `l = red ∨ l = yellow ∨ l = green`, need no flag: they are
relevant whenever the type occurs in the problem, see `selectLemmas`.)

`attribute [-smt] foo` erases a lemma; `attribute [local smt] foo` / `scoped` work as usual.
-/
namespace Smgmt
open Lean

initialize smtLemmaExt :
    SimpleScopedEnvExtension (Name × Bool) (NameSet) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n, add) => if add then s.insert n else s.erase n
  }

/-- `@[smt always]`: facts that skip the relevance filter (they are still monomorphised). -/
initialize smtAlwaysExt :
    SimpleScopedEnvExtension (Name × Bool) (NameSet) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n, add) => if add then s.insert n else s.erase n
  }

/-- `@[smt guarded]`: facts that are relevant only when the constants they need occur (`selectLemmas`). -/
initialize smtGuardedExt :
    SimpleScopedEnvExtension (Name × Bool) (NameSet) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n, add) => if add then s.insert n else s.erase n
  }

/-- The facts registered with `@[smt]` in the current file (not persisted): the user's own theory,
which the relevance filter follows for more rounds (`selectLemmas`, `preferred`). -/
initialize smtLocalExt : EnvExtension NameSet ← registerEnvExtension (pure {})

initialize registerBuiltinAttribute {
  name := `smt
  descr := "lemma (or definition, via its equations) used by the `smt` tactic by default; \
    `@[smt always]`: also exempt from the relevance filter; `@[smt guarded]`: relevant only when \
    the constants it needs occur in the problem (premises and left-hand side of a rewrite rule, else \
    all)"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    -- `Attr.simple` syntax: `smt` with an optional identifier argument
    let arg := stx[1]
    let flag ← if arg.isNone then pure none else
      match arg[0].isIdOrAtom? with
      | some "always" => pure (some "always")
      | some "guarded" => pure (some "guarded")
      | _ => throwErrorAt arg
          "smt: unknown argument (expected `@[smt]`, `@[smt always]` or `@[smt guarded]`)"
    smtLemmaExt.add (decl, true) kind
    if flag == some "always" then smtAlwaysExt.add (decl, true) kind
    if flag == some "guarded" then smtGuardedExt.add (decl, true) kind
    modifyEnv fun env => smtLocalExt.modifyState env (·.insert decl)
  erase := fun decl => do
    let s := smtLemmaExt.getState (← getEnv)
    unless s.contains decl do throwError "`{decl}` does not have the [smt] attribute"
    modifyEnv fun env => smtLemmaExt.modifyState env fun s => s.erase decl
    modifyEnv fun env => smtAlwaysExt.modifyState env fun s => s.erase decl
    modifyEnv fun env => smtGuardedExt.modifyState env fun s => s.erase decl
}

def getSmtLemmas : CoreM NameSet := return smtLemmaExt.getState (← getEnv)

def getSmtAlways : CoreM NameSet := return smtAlwaysExt.getState (← getEnv)

def getSmtGuarded : CoreM NameSet := return smtGuardedExt.getState (← getEnv)

/-- The `@[smt]` facts registered in the current file (that are still registered). -/
def getSmtLocal : CoreM NameSet := do
  let env ← getEnv
  let all := smtLemmaExt.getState env
  return (smtLocalExt.getState env).toList.foldl (init := {}) fun s n =>
    if all.contains n then s.insert n else s

/-! ## `@[smt_replay]`

Rewrite rules for proof reconstruction: before `grind` replays the solver's proof, the goal and
hypotheses are rewritten with `simp only [@[smt_replay] lemmas]`. This is the reconstruction
counterpart of a `@[smt_term_handler]` that interprets a constant natively: e.g. a handler that
translates `distinctN [a, b, c]` to SMT `(distinct a b c)` comes with `@[smt_replay]` lemmas
unfolding `distinctN` into disequalities, which `grind` understands. -/

initialize smtReplayExt :
    SimpleScopedEnvExtension (Name × Bool) (NameSet) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (n, add) => if add then s.insert n else s.erase n
  }

initialize registerBuiltinAttribute {
  name := `smt_replay
  descr := "rewrite rule (`simp only`) applied before `grind` in the `smt` tactic's proof \
    reconstruction, for constants that a term handler translates natively"
  add := fun decl stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    smtReplayExt.add (decl, true) kind
  erase := fun decl => do
    let s := smtReplayExt.getState (← getEnv)
    unless s.contains decl do throwError "`{decl}` does not have the [smt_replay] attribute"
    modifyEnv fun env => smtReplayExt.modifyState env fun s => s.erase decl
}

def getSmtReplayLemmas : CoreM NameSet := return smtReplayExt.getState (← getEnv)

end Smgmt
