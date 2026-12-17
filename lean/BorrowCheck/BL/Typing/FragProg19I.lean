import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Spec.SoundForgAdt

/-! L8: `match **s` below a shared reference across an ended mutable loan (`P52`: `m : &'e mut Opt<u32>` reborrowed
    by `q`, `'q` ended, then `s = &m`) and across a shared loan (`P53`: `*m` shared by `a`, then `s = &m`). BC's
    derivations, then the fragment's and the general entry theorem. -/

crate BorrowCheck.BL.FragProg19.P52 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let m: &'e mut Opt<u32>;
    let q: &'q mut Opt<u32>;
    let s: &'a &'e mut Opt<u32>;

    o = Opt::<u32>::Some(move x);
    m = &mut o;
    q = &mut *m;
    s = &m;
    match *(*s) {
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

crate BorrowCheck.BL.FragProg19.P53 begin
  enum Opt<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  fn main(x: u32) -> u32 {
    let o: Opt<u32>;
    let m: &'e mut Opt<u32>;
    let b: &'b Opt<u32>;
    let s: &'a &'e mut Opt<u32>;

    o = Opt::<u32>::Some(move x);
    m = &mut o;
    b = &*m;
    s = &m;
    match *(*s) {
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

namespace BorrowCheck.BL.FragProg19

open BorrowCheck.BC.Tactics

theorem p52_wf : P52.decls.WellFormed := by bc_wf

theorem p53_wf : P53.decls.WellFormed := by bc_wf

theorem p52_bc : P52.decls.BorrowChecks := by
  bc_borrow_checks using p52_wf
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'q
  bc_step with 'q 'q
  bc_end 'q
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'e
  bc_clean
  bc_run

theorem p53_bc : P53.decls.BorrowChecks := by
  bc_borrow_checks using p53_wf
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'b
  bc_clean
  bc_end 'e
  bc_clean
  bc_run

end BorrowCheck.BL.FragProg19

namespace BorrowCheck.BL.FragProg19

open BorrowCheck.BC.Tactics.Frag

theorem p52_frag : P52.decls.FragChecks := by
  bcf_frag_checks using p52_wf
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'q
  bcf_step with 'q 'q
  bcf_end 'q
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'e
  bcf_clean
  bcf_run

theorem p53_frag : P53.decls.FragChecks := by
  bcf_frag_checks using p53_wf
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'b
  bcf_clean
  bcf_end 'e
  bcf_clean
  bcf_run

/-- `P52` (`match` across an ended mutable loan below `&'a &'e mut`) started from its frame is safe, and ends by a `return`. -/
theorem p52_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P52.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P52.decls (BorrowCheck.PL.Cfg.init P52.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P52.decls (BorrowCheck.PL.Cfg.init P52.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P52.decls p52_wf p52_frag (f := "main")
    (.init (f_d := P52.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

/-- `P53` (`match` across a shared loan below `&'a &'e mut`) started from its frame is safe, and ends by a `return`. -/
theorem p53_safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [.int .u32])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars P53.Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe P53.decls (BorrowCheck.PL.Cfg.init P53.Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps P53.decls (BorrowCheck.PL.Cfg.init P53.Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed P53.decls p53_wf p53_frag (f := "main")
    (.init (f_d := P53.Fn.main) (lits := [.int .u32]) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.FragProg19
