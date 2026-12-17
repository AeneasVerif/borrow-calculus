/- T1 K-key + reshare: `…; end 'r; match *p` and, in the branch `A`, `q3 = &p; t = copy (**q3 as Opt::A).0`. BC accepts it
   with `q3 = &p` by Rv-SharedBorrow-Loan at `'a` (`'b ≤ 'a`, given by `bct_step_by`; the stock `bc_step` takes Fresh at
   Base and nests `⌊'a ⌊'a …⌋⌋`). The fragment: `KCond` at the `match` (false); `q3 = &p` is in it since N-F (by
   `bcf_step_by`); the read through `q3` replays. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T1K

crate BorrowCheck.BL.Corpus.Ledger.T1.KReshare begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'a &'e mut Opt;
    let q3: &'b &'e mut Opt;
    let t: u32;

    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
        q3 = &p;
        t = copy (*(*q3) as Opt::A).0;
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.KReshare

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
  · bc_fresh 'b
    bc_constraint 'b 'a
    bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
      (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"p", []⟩) (P := [])
    bc_step
    bc_step
    bc_end 'b
    bc_clean
    bc_end 'a
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run
  · bc_step
    bc_end 'a
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev preR : List (String × Ty) :=
  [("t", .bot (.lit (.int .u32))),
    ("q3", .bot (.shrBorrow (some (.free { name := "b" })) (.mutBorrow (some (.free { name := "e" }))
      (.adt "Opt" [] []) (.adt "Opt" [] []))))]

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : KCond decls Fn.main.tyVarCtx Ty.Opt preR restK) :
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
  · bcf_fresh 'b
    bcf_constraint 'b 'a
    bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
      (p := ⟨"p", []⟩) (P := [])
    bcf_step
    bcf_step
    bcf_end 'b
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run
  · bcf_step
    bcf_end 'a
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

theorem kCond_false_here : ¬ KCond decls Fn.main.tyVarCtx Ty.Opt preR restK :=
  kCond_false _ _ _ _ _ (by simp)

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.KReshare.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.KReshare.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.KReshare.kCond_false_here' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kCond_false_here

end BorrowCheck.BL.Corpus.Ledger.T1.KReshare
