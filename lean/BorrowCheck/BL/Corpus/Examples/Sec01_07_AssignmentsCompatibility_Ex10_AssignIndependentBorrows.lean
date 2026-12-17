import BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0; y = 1
  bcf_step
  bcf_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- p = &mut y, with loan and borrow lifetime 'b: the old borrow &'a mut u32 is
  -- forgotten, and is compatible with the new one without any constraint
  bcf_fresh 'b
  bcf_step with 'b 'b
  -- end 'a alone to read x: the borrow of y is independent
  bcf_end 'a
  bcf_clean
  -- b = x == 0; assert_abort!(b)
  bcf_step
  bcf_step
  bcf_step
  -- *p = 2: p is still usable
  bcf_step
  -- end 'b to read y; b = y == 2; assert_abort!(b)
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_step
  bcf_step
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


end BorrowCheck.Examples.Sec01_07_AssignmentsCompatibility.Ex10_AssignIndependentBorrows
