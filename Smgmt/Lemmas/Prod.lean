module
public import Smgmt.Attr

@[expose] public section
/-!
# Standard `@[smt]` lemmas for `Prod`

`α × β` is an abstract sort for the solver; `Prod.mk`, `Prod.fst`, `Prod.snd` are uninterpreted.
-/

namespace Smgmt.Lemmas.Prod

theorem fst_mk {α β : Type _} (a : α) (b : β) : (a, b).1 = a := rfl
theorem snd_mk {α β : Type _} (a : α) (b : β) : (a, b).2 = b := rfl

end Smgmt.Lemmas.Prod

attribute [smt] Prod.mk.injEq Smgmt.Lemmas.Prod.fst_mk Smgmt.Lemmas.Prod.snd_mk Prod.eta
attribute [smt] Prod.swap_swap Prod.fst_swap Prod.snd_swap Prod.swap_prod_mk
