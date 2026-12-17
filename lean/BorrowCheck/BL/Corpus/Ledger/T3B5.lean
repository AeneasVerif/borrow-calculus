/- T3 B5, K-key inside a reservation: `r = &'r mut o; end 'r; p = &two_phase o; match o; end 'a; end 'b; return`
   (`o : Opt` an input). The smallest program whose owner's `match` reaches a dead claim inside a reserved loan's content:
   with `p = &two_phase o` taken at Base (path `⟨2, []⟩`, forced by `bct_step_by`, promise and future `Opt`),
   `o : ⌊'a res (Opt | ⌊∅ mut Opt⌋) 'b Opt⌋` and the `match` goes by Enter-ReservedLoan('a), Enter-MutableLoan(∅).
   BC accepts it (`borrowChecks_base`), and on BC's default route, which puts the reservation INSIDE the dead claim
   (`o : ⌊∅ mut ⌊'a res (Opt | Opt) 'b Opt⌋⌋`, `borrowChecks`). The fragment replays both routes (closed theorems
   `frag_borrowChecks_base`, `frag_borrowChecks`). The literal substitution `p = &two_phase y; r = &mut *p; …` (`B5K`)
   is refused at `r = &mut *p`: no place rule dereferences a reserved borrow (`no_deref_resBorrow`; while `'a` lives `p`
   is `&'a res …`, and after `end 'a` the borrow `r` would be taken from an activated `&mut`, i.e. plain K-key). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T3.B5 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let r: &'r mut Opt;
    let p: &'a mut Opt;

    r = &mut o;
    p = &two_phase o;
    match o {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B5

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'r
  bc_step with 'r 'r
  bc_end 'r
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_base : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'r
  bc_step with 'r 'r
  bc_end 'r
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bct_step_by BorrowCheck.BC.EvalRv.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := .adt "Opt" [] [])
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_end 'r
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_base : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_end 'r
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := .adt "Opt" [] [])
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B5.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B5.borrowChecks_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_base

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B5.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B5.frag_borrowChecks_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_base

end BorrowCheck.BL.Corpus.Ledger.T3.B5

crate BorrowCheck.BL.Corpus.Ledger.T3.B5K begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'s &'e mut Opt;

    p = &two_phase y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B5K

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_step: no borrow rule applies with these lifetimes:
  EvalRv.mutBorrow✝ (α✝ := ({ name✝ := "r" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "r" } : Lifetime✝)): bc_solve: no rule applies to
    BC.Ty.PlaceProj (Γ⟨live 'a 'e | 'a ≤ 'e⟩.addLive 'r) ("p", &'a res Opt 'e Opt).2
      { var := "p", projs := [(.deref : Proj)] }.projs BC.Capa.mut ?_ ?_
  EvalRv.shrBorrowFresh✝ (α✝ := ({ name✝ := "r" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "r" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&mut { var := "p", projs := [(.deref : Proj)] }) = &?_
  EvalRv.shrBorrowBorrow✝ (α✝ := ({ name✝ := "r" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "r" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&mut { var := "p", projs := [(.deref : Proj)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRv.shrBorrowLoan✝ (α✝ := ({ name✝ := "r" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "r" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&mut { var := "p", projs := [(.deref : Proj)] }) = &?_ ++ ?_
  EvalRv.resBorrow✝ (α✝ := ({ name✝ := "r" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "r" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&mut { var := "p", projs := [(.deref : Proj)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'a
  bc_fresh 'e
  bc_constraint 'a 'e
  bc_step with 'a 'e
  bc_fresh 'r
  bc_step with 'r 'r

open BorrowCheck.BC in
theorem no_deref_resBorrow (Γ : LftCtx) (α β : Option Lifetime) (τ_p τ_f τ' : Ty) (P : List Proj) (k : Capa)
    (ps : PathElems) : ¬ Ty.PlaceProj Γ (.resBorrow α τ_p β τ_f) (.deref :: P) k τ' ps := by
  intro h
  cases h <;> simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B5K.no_deref_resBorrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_deref_resBorrow

end BorrowCheck.BL.Corpus.Ledger.T3.B5K
