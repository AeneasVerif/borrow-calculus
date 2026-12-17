import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: two-phase borrows at BC's `Rv-ReservedBorrow`: a reservation of a place holding a reference (`P48`), and a
    reservation whose content is written through the owner before the activation, then through the borrow (`P49`);
    through the general entry theorem. -/

crate BorrowCheck.BL.FragProg17.P48 begin
  fn main() -> u32 {
    let y: u32;
    let x: &'a mut u32;
    let p: &'b mut &'a mut u32;
    y = 3u32;
    x = &mut y;
    p = &two_phase x;
    * *p = 4u32;
    @out = copy y;
    return;
  }
end

namespace BorrowCheck.BL.FragProg17.P48

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_fresh 'c
  bcf_constraint 'b 'c
  bcf_step with 'b 'c
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_end 'c
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

/-- `P48` started from its frame is safe, and ends by a `return`. -/
theorem p48_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg17.P48

crate BorrowCheck.BL.FragProg17.P49 begin
  fn main() -> u32 {
    let x: u32;
    let p: &'a mut u32;
    x = 3u32;
    p = &two_phase x;
    x = 4u32;
    *p = 5u32;
    @out = copy x;
    return;
  }
end

namespace BorrowCheck.BL.FragProg17.P49

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_run

/-- `P49` started from its frame is safe, and ends by a `return`. -/
theorem p49_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg17.P49
