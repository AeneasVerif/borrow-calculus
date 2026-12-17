import BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · -- drop: the input is dropped at the return
    bcf_run
  · -- x = 0; y = 1
    bcf_step
    bcf_step
    -- p = &x: fresh shared borrow, with loan and borrow lifetime 'a
    bcf_fresh 'a
    bcf_step with 'a 'a
    -- if b, with the join of the document:
    -- 'c ≤ 'a, 'c ≤ 'b; x ↦ shared_loan 'a u32, y ↦ shared_loan 'b ⊥(u32),
    -- p ↦ &'c u32
    bcf_join with 'a 'b 'c where 'c <= 'a, 'c <= 'b
      { x : shared_loan 'a u32, y : shared_loan 'b ⊥(u32), p : &'c u32 }
    · -- p = &y, with loan and borrow lifetime 'b: the borrow of x is forgotten;
      -- at the join, 'c is created, the value u32 in the loan of y becomes
      -- ⊥(u32) (Subtype-SharedLoan, Subtype-Bot) and p : &'b u32 becomes
      -- &'c u32 ('c ≤ 'b)
      bcf_fresh 'b
      bcf_step with 'b 'b
      bcf_step
    · -- u = drop(move y): y holds ⊥(u32); at the join, 'b and 'c are created,
      -- y becomes shared_loan 'b ⊥(u32) (Subtype-SharedLoan-Right) and
      -- p : &'a u32 becomes &'c u32 ('c ≤ 'a)
      bcf_step
      bcf_step
    · -- after the join, evaluated once: @out = ()
      bcf_step
      -- end 'a and 'b before returning
      bcf_end 'a 'b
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


end BorrowCheck.Examples.Sec01_16_Joins.Ex28_JoinSharedLoanBottom
