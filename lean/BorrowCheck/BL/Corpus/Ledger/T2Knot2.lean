/- T2 program 6, a cycle of two loans with no box: `x, y : N` (`struct N<'g> { r: Option<&'g N<'g>> }`, as in
   `Rows23Acyclic.SelfRef`); `mx = &'m mut x.r; my = &'m mut y.r; sx = &'s x; sy = &'s y; *mx = Some(sy); *my = Some(sx);
   end 'm; abort`. BC accepts it (`sx`, `sy` by Fresh at Base over the live loans `⌊'m mut …⌋`, Ex08's rule); after
   `end 'm`, `x : ⌊'s (N(Option<&'s N<'s>>))⌋` holds `sy` and `y` holds `sx`: each shared loan holds the other's claim.
   With `return` in place of `abort`, BC's script fails at `end 's` (not decided further). The fragment replays it
   (closed theorem `frag_borrowChecks`; at T2 it refused `sx = &x` on the premise Fresh no longer has). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic

crate BorrowCheck.BL.Corpus.Ledger.T2.Knot2 begin
  enum Option<+T: Forget + Call> has Move if T: Move {
    None,
    Some(T),
  }

  struct N<+'g> { r: Option<&'g N<'g>> }

  fn main(c: u32) -> u32 {
    let x: N<'g>;
    let y: N<'g>;
    let mx: &'m mut Option<&'g N<'g>>;
    let my: &'m mut Option<&'g N<'g>>;
    let sx: &'s N<'g>;
    let sy: &'s N<'g>;
    let tx: Option<&'s N<'g>>;
    let ty: Option<&'s N<'g>>;

    x = N(Option::<&'g N<'g>>::None);
    y = N(Option::<&'g N<'g>>::None);
    mx = &mut (x as N).0;
    my = &mut (y as N).0;
    sx = &x;
    sy = &y;
    ty = Option::<&'s N<'g>>::Some(move sy);
    *mx = move ty;
    tx = Option::<&'s N<'g>>::Some(move sx);
    *my = move tx;
    abort;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T2.Knot2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 20000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 's
  bc_step
  bc_step
  bc_reorg with 's { x : N<'s>, y : N<'s> }
  bc_unfold x y
  bc_fresh 'm
  bc_step with 'm 'm
  bc_step with 'm 'm
  bc_step with 's 's
  bc_step with 's 's
  bc_step
  bc_step
  bc_step
  bc_step
  bc_end 'm
  bc_clean
  bc_step

set_option maxHeartbeats 20000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 's
  bcf_step
  bcf_step
  bcf_reorg with 's { x : N<'s>, y : N<'s> }
  bcf_unfold x y
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_step with 'm 'm
  bcf_step with 's 's
  bcf_step with 's 's
  bcf_step
  bcf_step
  bcf_step
  bcf_step
  bcf_end 'm
  bcf_clean
  bcf_step

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Knot2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.Knot2.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2.Knot2
