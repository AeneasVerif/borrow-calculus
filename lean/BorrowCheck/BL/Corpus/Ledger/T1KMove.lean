/- T1 K-key + move (the paper's F-2): `…; end 'r; match *p; end 'a; w = move p; end 'e`. BC accepts it: `end 'a` without
   a clean, so that the move goes through Moveable-SharedLoan(∅) (`w` receives `⌊∅ (&'e mut …)⌋`), `'e` alive at the move.
   The fragment only under `KCond` at the `match` (`kCond_false_here`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T1K

crate BorrowCheck.BL.Corpus.Ledger.T1.KMove begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'a &'e mut Opt;
    let w: &'e mut Opt;

    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    w = move p;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.KMove

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'r
  bc_step with 'r 'r
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'r
  bc_step
  all_goals
    bc_end 'a
    bc_step
    bc_step
    bc_end 'e
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match
    (h : KCond decls Fn.main.tyVarCtx Ty.Opt
      [("w", .bot (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.adt "Opt" [] [])))] restK) :
    decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcft_match
  all_goals
    bcf_end 'a
    bcf_step
    bcf_step
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.KMove.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.KMove.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/-- `KCond` at this program's environment is false. -/
theorem kCond_false_here :
    ¬ KCond decls Fn.main.tyVarCtx Ty.Opt
      [("w", .bot (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.adt "Opt" [] [])))] restK :=
  kCond_false _ _ _ _ _ (by simp)

end BorrowCheck.BL.Corpus.Ledger.T1.KMove
