import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: a pointer to a generic item at a type argument with a lifetime of the caller (`id::<&'r u32>`) and a call
    through it; a pointer whose type argument's lifetime is dead at the call (`skip::<&'r u32>`, `'r` ended before
    the call); type arguments with a lifetime in a layout annotation (`keep::<⊥(&'r u32)>`, `'r` ended before the
    pointer is made, and `id::<⊥(&'r u32)>`); through the general entry theorem. -/

crate BorrowCheck.BL.FragProg14.P44 begin
  fn id<T: Move>(x: T) -> T {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let a: u32;
    let r: &'r u32;
    let p: fn(&'r u32) -> &'r u32;
    let y: &'r u32;
    a = 7u32;
    r = &a;
    p = id::<&'r u32>;
    y = (move p)(move r);
    @out = copy *y;
    return;
  }
end

namespace BorrowCheck.BL.FragProg14.P44

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_step
    bcf_step
    bcf_end 'r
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

end BorrowCheck.BL.FragProg14.P44

crate BorrowCheck.BL.FragProg14.P45 begin
  fn skip<T>(x: u32) -> u32 {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let a: u32;
    let r: &'r u32;
    let p: fn(u32) -> u32;
    a = 7u32;
    r = &a;
    p = skip::<&'r u32>;
    @out = (move p)(1u32);
    return;
  }
end

namespace BorrowCheck.BL.FragProg14.P45

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_end 'r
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

end BorrowCheck.BL.FragProg14.P45

crate BorrowCheck.BL.FragProg14.P46 begin
  fn keep<T: Forget>(x: u32) -> u32 {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let a: u32;
    let r: &'r u32;
    let p: fn(u32) -> u32;
    a = 7u32;
    r = &a;
    p = keep::<⊥(&'r u32)>;
    @out = (move p)(1u32);
    return;
  }
end

namespace BorrowCheck.BL.FragProg14.P46

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_end 'r
    bcf_step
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

end BorrowCheck.BL.FragProg14.P46

crate BorrowCheck.BL.FragProg14.P47 begin
  fn id<T: Move>(x: T) -> T {
    @out = move x;
    return;
  }

  fn main() -> u32 {
    let a: u32;
    let r: &'r u32;
    let p: fn(⊥(&'r u32)) -> ⊥(&'r u32);
    a = 7u32;
    r = &a;
    p = id::<⊥(&'r u32)>;
    @out = copy *r;
    return;
  }
end

namespace BorrowCheck.BL.FragProg14.P47

open BorrowCheck.BC.Tactics
open BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_run
  · bcf_step
    bcf_fresh 'r
    bcf_step with 'r 'r
    bcf_step
    bcf_step
    bcf_end 'r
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

end BorrowCheck.BL.FragProg14.P47
