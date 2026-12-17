/- T15 item 1: P-ORc as written (`T14Dead.lean`, `ORc`) with the fragment driver `bcf_step` at the `match`, which tries
   Eval-Match-Cons (`wpStmt_matchCons`) first: the scrutinee `(*x).0 : Opt::#0(u32)` is a constructor type, the rule
   applies (Eval-Match-Adt cannot: `adt ≠ cons`), and the rest of BC's script replays. The whole program is in the
   fragment (`frag_borrowChecks'`, closed) and safe (`safe`). The T14 pin came from `bcft_match`, which applies
   `wpStmt_matchAdt'` only. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T15.ORc begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: (Opt, Opt);
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);
    let q: &'a &'b (Opt, Opt);

    y = (Opt::A(1u32), Opt::B);
    n = &mut y.0;
    r = &two_phase y;
    x = &y;
    q = &x;
    match (*x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T15.ORc

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcf_step
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_end 't
    bcf_clean
    bcf_step
    bcf_run

theorem safe {vs : List BorrowCheck.BC.Literal.Val} {S_e : BorrowCheck.PL.State}
    (hvs : List.Forall₂ (fun (c : BorrowCheck.BC.Literal.Val) (l : BorrowCheck.BC.Literal.Ty) => c.HasType (.lit l)) vs
      [])
    (h : BorrowCheck.PL.AllocFrame ⟨∅, []⟩ (BorrowCheck.BL.AdequacyI.entryVars Fn.main vs).reverse S_e) :
    BorrowCheck.PL.Safe decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) ∧
      ∀ r S', BorrowCheck.PL.Steps decls (BorrowCheck.PL.Cfg.init Fn.main.body, S_e) (⟨.fin (.res r), []⟩, S') →
        r = .return :=
  BorrowCheck.BL.AdequacyI.bc_sound_frag_entry_closed decls wellFormed' frag_borrowChecks' (f := "main")
    (.init (f_d := Fn.main) (lits := []) rfl rfl rfl rfl hvs h rfl)

end BorrowCheck.BL.Corpus.Ledger.T15.ORc
