import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0
  bcf_step
  -- r = &x: fresh shared borrow, with loan and borrow lifetime 'a
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- w = Wrapper((move r, 0)): w holds a constructor whose field is (&'a u32, u32)
  bcf_step
  -- x = 0 overwrites the loan of 'a: end 'a first; the borrow in w becomes ⊥
  bcf_end 'a
  bcf_clean
  bcf_step
  -- b = w.0.1 == 0; assert_abort!(b) (the true branch is empty)
  bcf_step
  bcf_step
  bcf_step
  -- r = &x, with loan and borrow lifetime 'b; w.0.0 = move r refills w
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_step
  -- @out = ()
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


end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex24_WrapperResurrect
