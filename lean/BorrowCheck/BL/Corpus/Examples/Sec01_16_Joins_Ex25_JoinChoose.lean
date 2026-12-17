import BorrowCheck.Examples.Sec01_16_Joins.Ex25_JoinChoose.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex25_JoinChoose


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0; y = 1
  bcf_step
  bcf_step
  -- if b, with the join of the document:
  -- 'c ≤ 'a, 'c ≤ 'b; x ↦ mut_loan 'a u32, y ↦ mut_loan 'b u32, p ↦ &'c mut u32
  bcf_join with 'a 'b 'c where 'c <= 'a, 'c <= 'b
    { x : mut_loan 'a u32, y : mut_loan 'b u32, p : &'c mut u32 }
  · -- p = &mut x, with loan and borrow lifetime 'a; at the join, 'b and 'c are
    -- created, y : u32 becomes mut_loan 'b u32 (Subtype-MutableLoan-Right) and
    -- p : &'a mut u32 becomes &'c mut u32 ('c ≤ 'a)
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
  · -- p = &mut y, with loan and borrow lifetime 'b; symmetrically
    bcf_fresh 'b
    bcf_step with 'b 'b
    bcf_step
  · -- after the join, evaluated once: *p = 2
    bcf_step
    -- end 'a (and 'c ≤ 'a with it: p becomes ⊥); @out = ()
    bcf_end 'a
    bcf_clean
    bcf_step
    -- end 'b before returning (y recovers its value)
    bcf_end 'b
    bcf_clean
    bcf_run

/-- The crate's `main` is safe from its first frame, and ends by a `return`: `bc_sound_frag_entry_closed`. -/
theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [(.bool : BorrowCheck.BC.Literal.Ty)])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := [(.bool : BorrowCheck.BC.Literal.Ty)]) rfl rfl rfl rfl hvs h rfl)


end BorrowCheck.Examples.Sec01_16_Joins.Ex25_JoinChoose
