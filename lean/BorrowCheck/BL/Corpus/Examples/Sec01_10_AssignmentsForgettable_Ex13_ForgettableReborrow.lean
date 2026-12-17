import BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0
  bcf_step
  -- p0 = &mut x, with loan and borrow lifetime 'a
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- p1 = &mut *p0, with loan and borrow lifetime 'b: p0 now holds a loan of 'b
  bcf_fresh 'b
  bcf_step with 'b 'b
  -- y = 0
  bcf_step
  -- p0 = &mut y: overwriting &'a mut (u32 | ⌊'b mut u32⌋) requires the loan of
  -- 'b to be dead when 'a ends, that is the constraint 'b ≤ 'a
  bcf_constraint 'b 'a
  bcf_fresh 'c
  bcf_step with 'c 'c
  -- *p1 = 1
  bcf_step
  -- end 'b then 'a (x recovers its value), then 'c before returning
  bcf_end 'b
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_end 'c
  bcf_clean
  bcf_run

/-- The crate's `main` is safe from its first frame, and ends by a `return`: `bc_sound_frag_entry_closed`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)


end BorrowCheck.Examples.Sec01_10_AssignmentsForgettable.Ex13_ForgettableReborrow
