/- T7 L3, L1 with the `match` replaced by a copy of the scalar field and a second share THROUGH the first into the
   borrow: `…; f = &'f mut t; end 'f; qt = &'c t; x = copy (*qt).1; s2 = &'d *(*qt).0; match *s2 { A => abort,
   B => abort }`. BC accepts it (`borrowChecks`): `qt` Fresh at the base of `t`, given by hand as in L1; the copy
   walks Deref-SharedBorrow, Enter-MutableLoan(∅), Field-Tuple; `s2` by Rv-SharedBorrow-Borrow at `'c` with
   `'d ≤ 'c`, `'d ≤ 'e` added (Enter-MutableLoan(∅), Field-Tuple, Deref-MutableBorrow at `deref 'd`,
   Enter-MutableLoan(∅)), `s2 : &'d Opt`; the `match` narrows `s2`'s copy only. Only `abort` completes it, for L1's
   reason (`T7.L1Ret.f_not_endable`). The fragment: inside, by its own solver (`frag_borrowChecks`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac

crate BorrowCheck.BL.Corpus.Ledger.T7.L3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let t: (&'e mut Opt, u32);
    let f: &'f mut (&'e mut Opt, u32);
    let qt: &'c (&'e mut Opt, u32);
    let x: u32;
    let s2: &'d Opt;

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    t = (move p, 0u32);
    f = &mut t;
    qt = &t;
    x = copy (*qt).1;
    s2 = &*((*qt).0);
    match *s2 {
      Opt::A => {
        @out = 0u32;
        abort;
      },
      Opt::B => {
        @out = 0u32;
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T7.L3

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_end 'm
  bc_step
  bc_fresh 'f
  bc_step with 'f 'f
  bc_end 'f
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bc_step
  bc_fresh 'd
  bc_constraint 'd 'c
  bc_constraint 'd 'e
  bc_step with 'c 'd
  bc_step
  bc_step
  bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_end 'm
  bcf_step
  bcf_fresh 'f
  bcf_step with 'f 'f
  bcf_end 'f
  bcf_fresh 'c
  bcf_step_by EvalRvF.shrBorrowFresh (α := ({ name := "c" } : Lifetime)) (β := ({ name := "c" } : Lifetime))
    (π := ⟨4, []⟩)
  bcf_step
  bcf_fresh 'd
  bcf_constraint 'd 'c
  bcf_constraint 'd 'e
  bcf_step with 'c 'd
  bcft_match
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L3.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T7.L3
