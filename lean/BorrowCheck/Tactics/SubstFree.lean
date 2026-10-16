module

public import BorrowCheck.BC.Proofs.LftVarInj

/-!
# Substituting optional free lifetimes

The lifetime metavariables of the rules are optional free lifetimes, coerced
into the lifetimes of a type (`doc/BC/01-grammar.typ`, ⚠ Convention). After
`injection` on two such types, the equations between their lifetimes relate
the coercions, which `subst_vars` cannot use. `subst_free` first turns them
into equations between the optional free lifetimes (`LftVar.monadLift_inj`,
`LftVar.map_ofOpt_inj`), then substitutes.
-/

public section

namespace BorrowCheck.Tactics

/-- `subst_vars`, after rewriting the equations between coerced optional free
    lifetimes (or lists of them) into equations between the lifetimes. -/
macro "subst_free" : tactic =>
  `(tactic| ((try simp only [BorrowCheck.BC.LftVar.monadLift_inj,
      BorrowCheck.BC.LftVar.map_ofOpt_inj, BorrowCheck.BC.LftVar.monadLift_eq_some_free,
      BorrowCheck.BC.LftVar.some_free_eq_monadLift, BorrowCheck.BC.LftVar.monadLift_eq_none,
      BorrowCheck.BC.LftVar.none_eq_monadLift] at *); subst_vars))

end BorrowCheck.Tactics

end
