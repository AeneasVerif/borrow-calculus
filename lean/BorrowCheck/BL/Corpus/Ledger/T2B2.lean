/- T2 program 5, adv B2: `p = &two_phase o; q = &p; o = 2; end 'c; a = copy **q` (`o : u32` an input in place of the
   memo's `o = 1`; `p`'s lifetimes `'c ≤ 'd`, the memo's `'γ` is `'c`). BC accepts it: `q = &p` by Fresh at Base,
   `o = 2` through Enter-ReservedLoan at `mut`, `end 'c` without a clean, then a reorganization to `q : &'a &'d mut u32`
   (Subtype-SharedBorrow over Subtype-ReservedBorrow-Activate), the read through Deref-SharedBorrow,
   Deref-MutableBorrow. The fragment replays it (closed theorem). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

crate BorrowCheck.BL.Corpus.Ledger.T2.B2 begin
  fn main(o: u32) -> u32 {
    let p: &'c mut u32;
    let q: &'a &'c mut u32;
    let a: u32;

    p = &two_phase o;
    q = &p;
    o = 2u32;
    a = copy *(*q);
    @out = copy a;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.B2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bc_fresh 'd
  bc_constraint 'c 'd
  bc_step with 'c 'd
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_end 'c
  bc_reorg with 'a 'd { q : &'a &'d mut u32 }
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'd
  bc_clean
  bc_step
  bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_fresh 'd
  bcf_constraint 'c 'd
  bcf_step with 'c 'd
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_end 'c
  bcf_reorg with 'a 'd { q : &'a &'d mut u32 }
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_end 'd
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B2.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.B2
