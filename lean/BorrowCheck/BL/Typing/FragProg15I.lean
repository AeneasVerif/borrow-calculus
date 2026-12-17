import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a reborrow through a shared reference ending at a type parameter (`Rv-SharedBorrow-Borrow` at `T`, refused
    by the fragment's former condition `FirmTy`): `fn f<T>(x: &'a (T, u32)) -> &'a T { &(*x).0 }`, called from
    `main` at `T := u32`; through the general entry theorem. -/

crate BorrowCheck.BL.FragProg15.P47 begin
  fn f<'a, T: Move + Forget>(x: &'a (T, u32)) -> &'a T {
    let _0: &'a T;
    _0 = &(*x).0;
    @out = move _0;
    return;
  }

  fn main() -> u32 {
    let p: (u32, u32);
    let r: &'b (u32, u32);
    let q: &'b u32;
    p = (1u32, 2u32);
    r = &p;
    q = f::<'b, u32>(move r);
    @out = copy *q;
    return;
  }
end

namespace BorrowCheck.BL.FragProg15.P47

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_step with 'a 'a
    bcf_run
  · bcf_step
    bcf_fresh 'b
    bcf_step with 'b 'b
    bcf_step
    bcf_step
    bcf_end 'b
    bcf_clean
    bcf_run

/-- `P47` started from its frame is safe, and ends by a `return`. -/
theorem p47_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg15.P47
