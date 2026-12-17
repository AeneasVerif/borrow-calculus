import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a pointer made at the caller's type variable (`id::<T>` inside a generic `g`, called through); a pointer made
    at a type variable instantiated with a reference (`skip::<T>` inside `mk`, `T := &'r u32`), returned and called
    after `'r` has ended; through the general entry theorem. -/

crate BorrowCheck.BL.FragProg16.P48 begin
  fn id<T: Move>(x: T) -> T {
    @out = move x;
    return;
  }

  fn g<T: Move>(x: T) -> T {
    let p: fn(T) -> T;
    p = id::<T>;
    @out = (move p)(move x);
    return;
  }

  fn main() -> u32 {
    @out = g::<u32>(7u32);
    return;
  }
end

namespace BorrowCheck.BL.FragProg16.P48

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_run
  · bcf_run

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

end BorrowCheck.BL.FragProg16.P48

crate BorrowCheck.BL.FragProg16.P49 begin
  fn skip<T>(x: u32) -> u32 {
    @out = move x;
    return;
  }

  fn mk<T>(y: u32) -> fn(u32) -> u32 {
    @out = skip::<T>;
    return;
  }

  fn main() -> u32 {
    let a: u32;
    let r: &'r u32;
    let p: fn(u32) -> u32;
    a = 7u32;
    r = &a;
    p = mk::<&'r u32>(1u32);
    @out = (move p)(2u32);
    return;
  }
end

namespace BorrowCheck.BL.FragProg16.P49

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_run
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_end 'r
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

end BorrowCheck.BL.FragProg16.P49
