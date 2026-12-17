import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a declared function put into a function pointer (`Rv-FnPtr` at a non-generic item) and called through
    it (`Eval-CallPtr` at a closed pointer type); through the general entry theorem. -/

crate BorrowCheck.BL.FragProg9.P41 begin
  fn idf(x: u32) -> u32 {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let g: fn(u32) -> u32;
    g = idf;
    @out = (move g)(7u32);
    return;
  }
end

namespace BorrowCheck.BL.FragProg9.P41

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_run

/-- `P41` started from its frame is safe, and ends by a `return`. -/
theorem p41_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg9.P41
