import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: `match **s` with `s : &'a &'e mut Opt<u32>`, `'a` and `'e` unrelated (`P50`); the same with `'e` ended after
    the match while `'a` lives (`P51`). BC's derivations, then the fragment's and the general entry theorem. -/

crate BorrowCheck.BL.FragProg18.P50 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let m: &'e mut Opt<u32>;
    let s: &'a &'e mut Opt<u32>;

    o = Opt::<u32>::Some(move x);
    m = &mut o;
    s = &m;
    match *(*s) {
      Opt::None => {
        @out = 0u32;
        return;
      }
      Opt::Some => {
        @out = copy (*(*s) as Opt::Some).0;
        return;
      }
    }
  }
end

crate BorrowCheck.BL.FragProg18.P51 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let m: &'e mut Opt<u32>;
    let s: &'a &'e mut Opt<u32>;

    o = Opt::<u32>::Some(move x);
    m = &mut o;
    s = &m;
    match *(*s) {
      Opt::None => {
        @out = 0u32;
        return;
      }
      Opt::Some => {
        @out = copy (*(*s) as Opt::Some).0;
        return;
      }
    }
  }
end

namespace BorrowCheck.BL.FragProg18

open BorrowCheck.BC.Tactics

theorem p50_wf : P50.decls.WellFormed := by bc_wf

theorem p50_bc : P50.decls.BorrowChecks := by
  bc_borrow_checks using p50_wf
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'e
  bc_clean
  bc_run

theorem p51_wf : P51.decls.WellFormed := by bc_wf

theorem p51_bc : P51.decls.BorrowChecks := by
  bc_borrow_checks using p51_wf
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'e
  bc_clean
  bc_end 'a
  bc_clean
  bc_run

end BorrowCheck.BL.FragProg18

namespace BorrowCheck.BL.FragProg18

open BorrowCheck.BC.Tactics.Frag

theorem p50_frag : P50.decls.FragChecks := by
  bcf_frag_checks using p50_wf
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'e
  bcf_clean
  bcf_run

theorem p51_frag : P51.decls.FragChecks := by
  bcf_frag_checks using p51_wf
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_step
  bcf_end 'e
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_run

/-- `P50` started from its frame is safe, and ends by a `return`. -/
theorem p50_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P50.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P50.decls (BorrowCheck.PL.Cfg.init P50.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P50.decls (BorrowCheck.PL.Cfg.init P50.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P50.decls p50_wf p50_frag (f := "main")
    (.init (f_d := P50.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

/-- `P51` started from its frame is safe, and ends by a `return`. -/
theorem p51_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P51.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P51.decls (BorrowCheck.PL.Cfg.init P51.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P51.decls (BorrowCheck.PL.Cfg.init P51.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P51.decls p51_wf p51_frag (f := "main")
    (.init (f_d := P51.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg18
