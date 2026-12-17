/- T2 program 1: `p = &mut y; r = &mut *p; q = &p; *r = v; end 'r; t = copy **q` (`y, v : u32` inputs). BC accepts it:
   `q = &p` by Fresh at Base (`p : ⌊'a (&'e mut (u32 | ⌊'r mut u32⌋))⌋`), no clean after `end 'r`, the read by
   Deref-SharedBorrow, Deref-MutableBorrow, Enter-MutableLoan(∅). The fragment replays it: closed theorem. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.Reader begin
  fn main(y: u32, v: u32) -> u32 {
    let p: &'e mut u32;
    let r: &'r mut u32;
    let q: &'a &'e mut u32;
    let t: u32;

    p = &mut y;
    r = &mut *p;
    q = &p;
    *r = move v;
    t = copy *(*q);
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.Reader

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
  bc_step
  bc_end 'r
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'e
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_end 'r
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'e
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Reader.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Reader.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.Reader
