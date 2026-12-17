import BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = (0, 1)
  bcf_step
  -- p1 = &mut x.0, with loan and borrow lifetime 'a: x holds (⌊'a mut u32⌋, u32)
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- p2 = &x: fresh shared borrow, with loan and borrow lifetime 'b; x is shared
  -- although its first field is mutably loaned
  bcf_fresh 'b
  bcf_step with 'b 'b
  -- *p1 = 2
  bcf_step
  -- end 'a: p1 becomes ⊥, and the first field of x is accessible again, also
  -- through p2
  bcf_end 'a
  bcf_clean
  -- b = x.0 == 2; assert_abort!(b); b = (*p2).0 == 2; assert_abort!(b)
  -- (the true branches are empty)
  bcf_step
  bcf_step
  bcf_step
  bcf_step
  bcf_step
  bcf_step
  -- end 'b before returning (x recovers its value)
  bcf_end 'b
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


end BorrowCheck.Examples.Sec01_06_Reorganization.Ex08_BorrowOverMutLoan
