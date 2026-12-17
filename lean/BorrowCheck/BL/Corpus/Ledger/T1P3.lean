/- T1 P3 (core36 §7): `x : ((Opt, u32), u32); p = &mut x.0; q = &x; r = &mut (*p).0; s = &(*p).0; end 'd; end 'c; end 'a;
   match x.0.0` (`x` an input; `p : 'a`, `q : 'b`, `r : 'c`, `s : 'd`). BC accepts it (`s` by Fresh at Base on
   `⌊'c mut Opt⌋`). In the fragment (since N-F, which removed the Fresh premise): the `match` by `MatchOwnOk` (prefix `x`
   at `mut`, `.0`, the dead loan, `.0`), given by hand: the stock search does not find
   it. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.P3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(x: ((Opt, u32), u32)) -> u32 {
    let p: &'a mut (Opt, u32);
    let q: &'b ((Opt, u32), u32);
    let r: &'c mut Opt;
    let s: &'d Opt;

    p = &mut x.0;
    q = &x;
    r = &mut (*p).0;
    s = &(*p).0;
    match x.0.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.P3

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'c
  bc_step with 'c 'c
  bc_fresh 'd
  bc_step with 'd 'd
  bc_end 'd
  bc_end 'c
  bc_end 'a
  bc_step
  all_goals
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'd
  bcf_step with 'd 'd
  bcf_end 'd
  bcf_end 'c
  bcf_end 'a
  bcft_match
  all_goals
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.P3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.P3.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T1.P3
