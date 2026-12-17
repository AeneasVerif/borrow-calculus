import BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  -- x = 0; y = 1; z = 2
  bcf_step
  bcf_step
  bcf_step
  -- if b, with the join of the document ("Result"):
  -- 'a1 ≤ 'c0, 'b0 ≤ 'c0, 'd0 ≤ 'a0, 'd0 ≤ 'b0, 'd1 ≤ 'a1, 'd1 ≤ 'b1;
  -- x ↦ mut_loan 'a0 u32, y ↦ mut_loan 'c0 u32, z ↦ mut_loan 'b1 u32,
  -- p0 ↦ &'d0 mut u32, p1 ↦ &'d1 mut u32
  bcf_join with 'a0 'a1 'b0 'b1 'c0 'd0 'd1
      where 'a1 <= 'c0, 'b0 <= 'c0, 'd0 <= 'a0, 'd0 <= 'b0, 'd1 <= 'a1, 'd1 <= 'b1
    { x : mut_loan 'a0 u32, y : mut_loan 'c0 u32, z : mut_loan 'b1 u32,
      p0 : &'d0 mut u32, p1 : &'d1 mut u32 }
  · -- p0 = &mut x, p1 = &mut y, with lifetimes 'a0 and 'a1; at the join, the
    -- loan of y is lengthened ('a1 ≤ 'c0), z : u32 becomes mut_loan 'b1 u32,
    -- and the borrows are shortened ('d0 ≤ 'a0, 'd1 ≤ 'a1)
    bcf_fresh 'a0
    bcf_step with 'a0 'a0
    bcf_fresh 'a1
    bcf_step with 'a1 'a1
    bcf_step
  · -- p0 = &mut y, p1 = &mut z, with lifetimes 'b0 and 'b1; symmetrically
    bcf_fresh 'b0
    bcf_step with 'b0 'b0
    bcf_fresh 'b1
    bcf_step with 'b1 'b1
    bcf_step
  · -- simplification of the document: 'a1 and 'b0 are fused with 'd1 and 'd0
    -- (Reorg-AddConstraint, then Reorg-CollapseLifetimes):
    -- 'd0 ≤ 'a0, 'd0 ≤ 'c0, 'd1 ≤ 'c0, 'd1 ≤ 'b1
    bcf_constraint 'a1 'd1
    bcf_collapse 'a1 'd1
    bcf_constraint 'b0 'd0
    bcf_collapse 'b0 'd0
    bcf_reorg with 'a0 'b1 'c0 'd0 'd1
        where 'd0 <= 'a0, 'd0 <= 'c0, 'd1 <= 'c0, 'd1 <= 'b1
      { x : mut_loan 'a0 u32, y : mut_loan 'c0 u32, z : mut_loan 'b1 u32,
        p0 : &'d0 mut u32, p1 : &'d1 mut u32 }
    -- after the join, evaluated once: reading x only requires ending 'a0
    -- (and 'd0 ≤ 'a0: p0 becomes ⊥); p1 stays usable
    bcf_end 'a0
    bcf_clean
    -- c = x == 0; assert_abort!(c) (and the end of its branch); *p1 = 3
    bcf_step
    bcf_step
    bcf_step
    bcf_step
    -- end 'b1 (and 'd1 ≤ 'b1: p1 becomes ⊥); @out = ()
    bcf_end 'b1
    bcf_clean
    bcf_step
    -- end the remaining lifetimes before returning
    bcf_end 'c0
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


end BorrowCheck.Examples.Sec01_16_Joins.Ex26_JoinOverlapping
