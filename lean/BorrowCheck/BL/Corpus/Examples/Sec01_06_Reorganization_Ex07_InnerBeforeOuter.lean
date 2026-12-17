import BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · -- consume_nested_borrow: the input is dropped at the return
    bcf_run
  · -- x = 0
    bcf_step
    -- p = &mut x, with loan and borrow lifetime 'a
    bcf_fresh 'a
    bcf_step with 'a 'a
    -- pp = &mut p, with loan and borrow lifetime 'b
    bcf_fresh 'b
    bcf_step with 'b 'b
    -- end the inner lifetime 'a while 'b is alive: x recovers its value, and
    -- the borrow of x held in p and in the current value of pp becomes ⊥
    bcf_end 'a
    bcf_clean
    -- b = x == 0; assert_abort!(b) (the true branch is empty)
    bcf_step
    bcf_step
    bcf_step
    -- *pp = &mut x, with loan and borrow lifetime 'c: pp holds
    -- &'b mut (&∅ mut u32 | &'c mut u32)
    bcf_fresh 'c
    bcf_step with 'c 'c
    -- the call: &'b mut (&∅ mut u32 | &'c mut u32) is a subtype of the input type
    -- &'b mut &'c mut u32, as the promised type is contravariant and the empty
    -- lifetime is shorter than 'c
    bcf_step
    -- end 'b (p becomes ⊥), then 'c (x recovers its value)
    bcf_end 'b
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


end BorrowCheck.Examples.Sec01_06_Reorganization.Ex07_InnerBeforeOuter
