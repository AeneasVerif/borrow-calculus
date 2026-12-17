import BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag.Proofs
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

namespace BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag


open BorrowCheck.BC.Tactics.Frag


theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · -- f: px = &*x, with lifetime 'c
    bcf_fresh 'c
    bcf_step with 'c 'c
    bcf_step
    -- end 'c; x and px are forgotten at the return
    bcf_end 'c
    bcf_clean
    bcf_run
  · -- b = Box::new(42)
    bcf_step
    -- pb = &*b, with lifetime 'a: b holds Box<shared_loan 'a u32>
    bcf_fresh 'a
    bcf_step with 'a 'a
    -- q = &mut *b, with lifetime 'c: b holds Box<mut_loan 'c (shared_loan 'a u32)>
    bcf_fresh 'c
    bcf_step with 'c 'c
    -- the call: q is moved into f
    bcf_step
    -- c = *pb == 42; assert_abort!(c): pb is still usable
    bcf_step
    bcf_step
    bcf_step
    -- end 'c, then 'a, before returning
    bcf_end 'c
    bcf_clean
    bcf_end 'a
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


end BorrowCheck.Examples.Sec01_15_Polymorphism.Ex22_Retag
