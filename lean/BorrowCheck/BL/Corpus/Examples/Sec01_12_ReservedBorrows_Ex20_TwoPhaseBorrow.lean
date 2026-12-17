import BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · -- f: the input is dropped at the return
    bcf_run
  · -- x = 0
    bcf_step
    -- p0 = &two_phase x: activation lifetime 'a, borrow lifetime 'b, with 'a ≤ 'b;
    -- x holds the reserved loan ⌊'a res (u32 | u32) 'b u32⌋
    bcf_fresh 'a
    bcf_fresh 'b
    bcf_constraint 'a 'b
    bcf_step with 'a 'b
    -- p1 = &x: the shared loan, of lifetime 'c, is created inside the current
    -- value of the reserved loan: x holds ⌊'a res (u32 | ⌊'c u32⌋) 'b u32⌋
    bcf_fresh 'c
    bcf_step with 'c 'c
    -- u = f::<'c>(move p1): p1 becomes ⊥
    bcf_step
    -- end the activation lifetime 'a together with 'c: the dead loan of 'c is a
    -- subtype of u32, so p0 is activated into &'b mut u32 and x holds the mutable
    -- loan ⌊'b mut u32⌋
    bcf_end 'a 'c
    bcf_clean
    -- *p0 = 1
    bcf_step
    -- end 'b: x recovers its value; @out = ()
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


end BorrowCheck.Examples.Sec01_12_ReservedBorrows.Ex20_TwoPhaseBorrow
