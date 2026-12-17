import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Typing.AdequacyEntryI

/-! Ledger L13: a mutable borrow of a place holding a reference at `∅` (`p : &∅ u32` once `'a` ended), without
    `bcf_clean` first (the condition on the place is gone: a fragment place at `mut` is a quiet walk). -/

crate Ledger.L13 begin
  fn main() {
    let x: u32;
    let p: &'a u32;
    let q: &'q mut &'a u32;
    x = 0u32;
    p = &x;
    q = &mut p;
    @out = ();
    return;
  }
end

namespace Ledger.L13

open BorrowCheck.BC.Tactics BorrowCheck.BC.Tactics.Frag

theorem wellFormed' : decls.WellFormed := by bc_wf

theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'a
  bcf_fresh 'q
  bcf_step with 'q 'q
  bcf_end 'q
  bcf_clean
  bcf_run

end Ledger.L13
