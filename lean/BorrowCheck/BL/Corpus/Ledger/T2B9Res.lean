/- T2 program 4c, adv B9 (K/O): `p = &two_phase o; q = &'a o; r = &'b o; end 'a; t = copy *r` (`o : u32` an input; `p`'s
   lifetimes `'c ≤ 'd`). BC accepts it; BC's derivation puts both shared loans INSIDE the reserved loan: `q` by Fresh
   through Enter-ReservedLoan, `r` by Fresh through Enter-ReservedLoan, Enter-SharedLoan('a) at `noDerefShr`
   (`o : ⌊'c res (u32 | ⌊'a (⌊'b u32⌋)⌋)'d u32⌋`). The fragment refuses that route at `r` (`enterShrLoan` asks
   `k ≠ noDerefShr`) but accepts the program (closed theorem `frag_borrowChecks`): its search takes `r` by Fresh AT the
   shared-loan node (`r : &'b ⌊'a u32⌋`, `o : ⌊'c res (u32 | ⌊'b (⌊'a u32⌋)⌋)'d u32⌋`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.B9Res begin
  fn main(o: u32) -> u32 {
    let p: &'c mut u32;
    let q: &'a u32;
    let r: &'b u32;
    let t: u32;

    p = &two_phase o;
    q = &o;
    r = &o;
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.B9Res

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
  bc_fresh 'b
  bc_step with 'b 'b
  bc_end 'a
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'c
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
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_end 'c
  bcf_clean
  bcf_end 'd
  bcf_clean
  bcf_step
  bcf_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.shrBorrowFresh (α := ({ name := "b" } : Lifetime)) (β := ({ name := "b" } : Lifetime)) (π :=
    ⟨4, [.loan, .loan]⟩): bc_solve: cannot prove the equality
    Capa.noDerefShr = Capa.immut
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_fresh 'd
  bcf_constraint 'c 'd
  bcf_step with 'c 'd
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step_by EvalRvF.shrBorrowFresh (α := ({ name := "b" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (π := ⟨4, [.loan, .loan]⟩)

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B9Res.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B9Res.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.B9Res
