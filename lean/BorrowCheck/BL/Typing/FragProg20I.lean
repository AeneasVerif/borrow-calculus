import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: `match *s` below a shared reference across a reserved loan (`P54`: `p = &two_phase o; s = &o; match *s`), and a
    `match` of a reserved place itself (`P55`: `p = &two_phase o; match o`). BC's derivations, then the fragment's and the
    general entry theorem. -/

crate BorrowCheck.BL.FragProg20.P54 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let p: &'b mut Opt<u32>;
    let s: &'a Opt<u32>;

    o = Opt::<u32>::Some(move x);
    p = &two_phase o;
    s = &o;
    match *s {
      Opt::None => {
        @out = 0u32;
        return;
      }
      Opt::Some => {
        @out = 1u32;
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg20

open BorrowCheck.BC.Tactics

theorem p54_wf : P54.decls.WellFormed := by bc_wf

theorem p54_bc : P54.decls.BorrowChecks := by
  bc_borrow_checks using p54_wf
  bc_step
  bc_fresh 'b
  bc_fresh 'c
  bc_constraint 'b 'c
  bc_step with 'b 'c
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'b
  bc_clean
  bc_end 'c
  bc_clean
  bc_run

end BorrowCheck.BL.FragProg20

namespace BorrowCheck.BL.FragProg20

open BorrowCheck.BC.Tactics.Frag

theorem p54_frag : P54.decls.FragChecks := by
  bcf_frag_checks using p54_wf
  bcf_step
  bcf_fresh 'b
  bcf_fresh 'c
  bcf_constraint 'b 'c
  bcf_step with 'b 'c
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'b
  bcf_clean
  bcf_end 'c
  bcf_clean
  bcf_run

/-- `P54` (`match` across a reserved loan below `&'a`) started from its frame is safe, and ends by a `return`. -/
theorem p54_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P54.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P54.decls (BorrowCheck.PL.Cfg.init P54.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P54.decls (BorrowCheck.PL.Cfg.init P54.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P54.decls p54_wf p54_frag (f := "main")
    (.init (f_d := P54.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg20

crate BorrowCheck.BL.FragProg20.P55 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let p: &'b mut Opt<u32>;

    o = Opt::<u32>::Some(move x);
    p = &two_phase o;
    match o {
      Opt::None => {
        @out = 0u32;
        return;
      }
      Opt::Some => {
        @out = 1u32;
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg20

open BorrowCheck.BC.Tactics

theorem p55_wf : P55.decls.WellFormed := by bc_wf

theorem p55_bc : P55.decls.BorrowChecks := by
  bc_borrow_checks using p55_wf
  bc_step
  bc_fresh 'b
  bc_fresh 'c
  bc_constraint 'b 'c
  bc_step with 'b 'c
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'c
  bc_clean
  bc_run

end BorrowCheck.BL.FragProg20

namespace BorrowCheck.BL.FragProg20

open BorrowCheck.BC.Tactics.Frag

theorem p55_frag : P55.decls.FragChecks := by
  bcf_frag_checks using p55_wf
  bcf_step
  bcf_fresh 'b
  bcf_fresh 'c
  bcf_constraint 'b 'c
  bcf_step with 'b 'c
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_end 'c
  bcf_clean
  bcf_run

/-- `P55` (`match` of a reserved place) started from its frame is safe, and ends by a `return`. -/
theorem p55_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P55.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P55.decls (BorrowCheck.PL.Cfg.init P55.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P55.decls (BorrowCheck.PL.Cfg.init P55.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P55.decls p55_wf p55_frag (f := "main")
    (.init (f_d := P55.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg20
