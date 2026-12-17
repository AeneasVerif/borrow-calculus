import BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0
  bcf_step
  -- p = &mut x, with loan and borrow lifetime 'a
  bcf_fresh 'a
  bcf_step with 'a 'a
  -- if b, with the join: 'a live; x ↦ mut_loan 'a u32, p ↦ &'a mut u32
  bcf_join with 'a { x : mut_loan 'a u32, p : &'a mut u32 }
  · -- x = 1 overwrites the loan of 'a: end 'a first (p becomes ⊥)
    bcf_end 'a
    bcf_clean
    bcf_step
    -- p = &mut x, with loan and borrow lifetime 'b
    bcf_fresh 'b
    bcf_step with 'b 'b
    -- the join: 'a is dead, hence not tracked anymore, and can be created
    -- again (lifetime resurrection); with 'b = 'a, 'b is fused with 'a
    -- (Reorg-CollapseLifetimes)
    bcf_fresh 'a
    bcf_constraint 'a 'b
    bcf_constraint 'b 'a
    bcf_collapse 'b 'a
    bcf_step
  · -- the empty branch: already in the state of the join
    bcf_step
  · -- after the join, evaluated once: *p = 2
    bcf_step
    -- end 'a: x recovers its value; @out = ()
    bcf_end 'a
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


end BorrowCheck.Examples.Sec01_17_LifetimeResurrection.Ex31_EndInOneBranch
