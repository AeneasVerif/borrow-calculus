import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a place holding a `&mut` is shared (`Rv-SharedBorrow-Fresh`) and read through the share
    (`P44`); the same share reborrowed through the stored `&mut` (`Deref-MutableBorrow` at `deref β`, `P45`). -/

crate BorrowCheck.BL.FragProg12.P44 begin
  fn main() -> u32 {
    let a: u32;
    let r: &'a mut u32;
    let s: &'b &'a mut u32;

    a = 1u32;
    r = &mut a;
    s = &r;
    @out = copy *(*s);
    return;
  }
end

namespace BorrowCheck.BL.FragProg12.P44

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

/-- `P44` started from its frame is safe, and ends by a `return`. -/
theorem p44_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg12.P44

crate BorrowCheck.BL.FragProg12.P45 begin
  fn main() -> u32 {
    let a: u32;
    let r: &'a mut u32;
    let s: &'b &'a mut u32;
    let t: &'c u32;

    a = 1u32;
    r = &mut a;
    s = &r;
    t = &*(*s);
    @out = copy *t;
    return;
  }
end

namespace BorrowCheck.BL.FragProg12.P45

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_constraint 'c 'b
  bcf_step with 'b 'c
  bcf_step
  bcf_end 'c
  bcf_clean
  bcf_end 'b
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

/-- `P45` started from its frame is safe, and ends by a `return`. -/
theorem p45_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg12.P45
