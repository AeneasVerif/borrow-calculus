import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a mutable borrow at a promise that does not settle when it is taken (`Rv-MutableBorrow`; the fragment's
    condition `MutBorrowSettles`, removed in part S, excluded it): `q = &mut r` promising
    `&∅ mut (u32 | ⌊'g mut u32⌋)` while `'g` lives, endable once `'g` is dead (`end 'b 'g`); then `end 'a` and the
    return; through the general entry theorem. -/

crate BorrowCheck.BL.FragProg13.P46 begin
  fn main() -> u32 {
    let x: u32;
    let r: &'a mut u32;
    let q: &'b mut &'a mut u32;
    x = 0u32;
    r = &mut x;
    q = &mut r;
    @out = 1u32;
    return;
  }
end

namespace BorrowCheck.BL.FragProg13.P46

open BorrowCheck.BC
open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_fresh 'g
  refine wpBlock_cons .refl ?_
  refine wpStmt_assign (EvalRvF.mutBorrow (α := ⟨"b"⟩) (β := ⟨"b"⟩)
    (τ_p := .mutBorrow none (.lit (.int .u32)) (.mutLoan (some (.free ⟨"g"⟩)) (.lit (.int .u32)))) rfl
    (.base rfl rfl rfl rfl (.base rfl rfl)) ?hc ?hv ?hβ LftLe.refl (.base rfl rfl rfl (.empty rfl)) rfl)
    (.base rfl rfl rfl rfl (.base rfl rfl)) (.bot rfl) ?hcompat (.base rfl rfl rfl (.empty rfl)) ?hq
  all_goals try bc_solve
  rw [Frag.SeqPost.unit]
  bcf_end 'b 'g
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

/-- `P46` started from its frame is safe, and ends by a `return`. -/
theorem p46_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg13.P46
