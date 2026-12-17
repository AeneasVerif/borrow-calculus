import BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0; y = 1
  bcf_step
  bcf_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- pp = &mut p, with loan and borrow lifetime 'b
  bcf_fresh 'b
  bcf_step with 'b 'b
  -- *pp = &mut y, with loan and borrow lifetime 'c:
  -- pp holds &'b mut (&'a mut u32 | &'c mut u32)
  bcf_fresh 'c
  bcf_step with 'c 'c
  -- reading x requires ending 'a, hence 'b (p holds a loan of 'b of a borrow of
  -- 'a): we end them together. Ending the borrow pp requires its current value
  -- &'c mut u32 to be a subtype of its promised value &'a mut u32, that is
  -- 'a ≤ 'c: this holds without adding the constraint, because 'a is dead in
  -- the context where the subtyping is checked
  bcf_end 'a 'b
  bcf_clean
  -- b = x == 0; assert_abort!(b) (the true branch is empty)
  bcf_step
  bcf_step
  bcf_step
  -- end 'c (y recovers its value); @out = ()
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


end BorrowCheck.Examples.Sec01_08_Subtyping.Ex12_NestedBorrowSubtyping
