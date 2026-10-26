/-
  Tests of the display of the goals of the tactics (`BC/Tactics/Display.lean`):
  the contexts `Δ` and `Γ`, the environment (in declaration order) and the block
  (in the concrete syntax) of a `WPBlock` goal.
-/
import BorrowCheck.BC.Tactics.WellFormed

namespace DisplayTests

open BorrowCheck.BC.Tactics

crate D begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn f<'a, 'b, T: Move + Forget>(o: &'a mut Opt<T>, b: bool) where 'b <= 'a {
    let x: u32;

    match *o {
      Opt::None => { nop; }
      Opt::Some => {
        if b { x = 0u32; } else { abort; }
      }
    }
    @out = ();
    return;
  }
end

/--
trace: case ha
hwf✝ : BorrowCheck.BC.FunDecl.WellFormed D.decls D.Fn.f
⊢ WPBlock
      D.decls
      Δ⟨T: Move + Forget⟩
      Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩
      D.Fn.f.env
      {
        match *o {
          Opt::None => { nop; }
          Opt::Some => {
            if b { x = 0u32; } else { abort; }
          }
        }
        @out = ();
        return;
      }
      (FunPost D.decls D.Fn.f Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩)
---
trace: case ha.hbranches.ha.refine_3
⊢ WPBlock
      D.decls
      Δ⟨T: Move + Forget⟩
      Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩
      ⟪
        @out ↦ ⊥(()),
        o ↦ &'a mut (Opt<T> | Opt::None<T>()),
        b ↦ bool,
        x ↦ ⊥(u32)
      ⟫
      { nop; }
      (SeqPost
          D.decls
          Δ⟨T: Move + Forget⟩
          {
            @out = ();
            return;
          }
          (FunPost D.decls D.Fn.f Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩))

case ha.hbranches.hl.ha.refine_3
⊢ WPBlock
      D.decls
      Δ⟨T: Move + Forget⟩
      Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩
      ⟪
        @out ↦ ⊥(()),
        o ↦ &'a mut (Opt<T> | Opt::Some<T>(T)),
        b ↦ bool,
        x ↦ ⊥(u32)
      ⟫
      {
        if b { x = 0u32; } else { abort; }
      }
      (SeqPost
          D.decls
          Δ⟨T: Move + Forget⟩
          {
            @out = ();
            return;
          }
          (FunPost D.decls D.Fn.f Γ⟨live 'a 'b | frozen 'a 'b | 'b ≤ 'a⟩))
-/
#guard_msgs (trace) in
example : D.decls.BorrowChecks := by
  bc_borrow_checks
  trace_state
  bc_step
  trace_state
  · bc_run
  · bc_run

end DisplayTests
