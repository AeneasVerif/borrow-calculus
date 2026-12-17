module

public import BorrowCheck.BL.Spec.SoundSub

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! Tactics for subtyping outside the regular mode (`wf_tac`, `mode_ne`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

/-- Well-formedness of a component, from the well-formedness of the types of the conclusion. -/
macro "wf_tac" : tactic => `(tactic| (try subst_vars) <;> (try simp only [Ty.WellFormed.tuple_iff,
  Ty.WellFormed.mutBorrow_iff, Ty.WellFormed.shrBorrow_iff, Ty.WellFormed.mutLoan_iff, Ty.WellFormed.shrLoan_iff,
  Ty.WellFormed.box_iff, Ty.WellFormed.resLoan_iff, Ty.WellFormed.resBorrow_iff, Ty.WellFormed.bot_iff,
  Ty.WellFormed.ifThenElse_iff, Ty.WellFormed.adt_iff, Ty.WellFormed.cons_iff] at *) <;>
  (try casesm* _ ∧ _, ∃ _, _) <;> solve_by_elim (maxDepth := 10) [List.getElem_mem, Compat.symm])

macro "mode_ne" : tactic =>
  `(tactic| first | assumption | exact share_ne_regular _ | exact adtMode_ne_regular ‹_› _ _ | decide | simp_all)

variable {W A : Type} [Worlds W A] [Kill W A] {D : DeclCtx} {Δ : TyVarCtx}

end BorrowCheck.BL.Sound
