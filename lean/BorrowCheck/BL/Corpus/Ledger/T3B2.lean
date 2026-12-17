/- T3 B2, the borrow ended while the share on it lives: `p = &'e mut y; q = &'a p; end 'e` with `'a` alive. BC accepts it
   (`B2.borrowChecks`): Endable-SharedLoan recurses into `&'e mut (Opt | Opt)`, whose Endable-MutBorrow premise is
   `Opt ≤ Opt`; nothing ties `'a` to `'e`. The fragment replays it (`B2.frag_borrowChecks`, closed). With a later use of
   `q` (`match **q` after `end 'e`, `B2U`) BC refuses the place: `*q : &∅ mut (Opt | Opt)` and PlaceProj-Deref-MutableBorrow
   asks a borrow lifetime `some α` (`no_place_after_end`); with or without `bc_clean` before the `match` (both pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T3.B2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    q = &p;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e
  bc_clean
  bc_end 'a
  bc_clean
  bc_step
  bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'e
  bcf_clean
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B2.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T3.B2

crate BorrowCheck.BL.Corpus.Ledger.T3.B2U begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    q = &p;
    match *(*q) {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B2U

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

#guard_msgs (drop error) in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e
  bc_step

#guard_msgs (drop error) in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e
  bc_clean
  bc_step

open BorrowCheck.BC in
theorem no_deref_dead_mutBorrow (Γ : LftCtx) (τ_p τ_c τ' : Ty) (P : List Proj) (k : Capa) (ps : PathElems) :
    ¬ Ty.PlaceProj Γ (.mutBorrow none τ_p τ_c) (.deref :: P) k τ' ps := by
  intro h
  cases h <;> simp_all

open BorrowCheck.BC in
theorem no_place_after_end (Γ : LftCtx) (α : Lifetime) (τ_p τ_c τ' : Ty) (k : Capa) (ps : PathElems) :
    ¬ Ty.PlaceProj Γ (.shrBorrow (some α) (.mutBorrow none τ_p τ_c)) [.deref, .deref] k τ' ps := by
  intro h
  cases h with
  | base h => cases h
  | derefShrBorrow hv hps =>
    cases hv; cases hps
    exact no_deref_dead_mutBorrow Γ τ_p τ_c τ' [] k _ (by assumption)
  | _ => simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B2U.no_place_after_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_place_after_end

end BorrowCheck.BL.Corpus.Ledger.T3.B2U
