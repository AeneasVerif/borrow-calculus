/- T17 group C: the lodger's programs (`lodger-r7.md` §7.13 RES-DEAD, `lodger-r9.md` §8.4–8.8, 8.15), types printed
   after each statement. BC accepts all seven (`borrowChecks`): RES-DEAD with the optional write `*p = (2,3)` on the
   route `end 'p; clean` (activation, under `⌊'a⌋`) before the write (with no activation before it BC refuses the write,
   pinned), `ResDead0` without the write (activation after `end 's`); LATE-HOST on both routes of `r2`. On the paper's
   routes each program leaves the fragment at its first share whose path enters a shared loan: Fresh at `noDerefShr`
   (pinned; `freshCond_false`: no `Ty.PlaceProjF` at `noDerefShr` from that type). On BC's Loan route
   (Rv-SharedBorrow-Loan from the enclosing shared loan, the new lifetime below it) each WHOLE program is inside the
   fragment, closed (`frag_borrowChecks_loan`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac
import BorrowCheck.BL.Corpus.Ledger.T17Tac

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T17

end BorrowCheck.BL.Corpus.Ledger.T17

crate BorrowCheck.BL.Corpus.Ledger.T17.ResDead begin
  fn main() -> u32 {
    let x: (u32, u32);
    let p: &'p mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;

    x = (0u32, 1u32);
    p = &two_phase x;
    q = &x;
    *p = (2u32, 3u32);
    r = &x.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.ResDead

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥((u32, u32)) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : (u32, u32) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'p res ((u32, u32) |
  (u32, u32))'s(u32, u32)⌋ ; p : &'p res (u32, u32)'s(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊'p res ((u32, u32) |
    (u32,
      u32))'s(u32,
      u32)⌋)⌋ ; p : &'p res
  (u32, u32)'s(u32, u32) ; q : &'a ⌊'p res ((u32, u32) | (u32, u32))'s(u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊∅ res ((u32, u32) |
    (u32,
      u32))'s(u32,
      u32)⌋)⌋ ; p : &∅ res
  (u32, u32)'s(u32, u32) ; q : &'a ⌊∅ res ((u32, u32) | (u32, u32))'s(u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊'s mut (u32, u32)⌋)⌋ ; p : &'s mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊'s mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊'s mut (u32, u32)⌋)⌋ ; p : &'s mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊'s mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (u32, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (⌊'b u32⌋, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : &'b u32
---
info: x : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x p q r
  bc_step
  t9_show x p q r
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  t9_show x p q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show x p q r
  bc_end 'p
  t9_show x p q r
  bc_clean
  t9_show x p q r
  bc_step
  t9_show x p q r
  bc_end 's
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a 'b
  bc_clean
  t9_show x p q r
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'p
  bcf_clean
  bcf_step
  bcf_end 's
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'p
  bcf_clean
  bcf_step
  bcf_end 's
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_end 'a 'b
  bcf_clean
  bcf_step
  bcf_run

/--
error: bc_solve: no rule applies to
  BC.Ty.PlaceProj Γ⟨live 'a 's⟩ ("p", &∅ res (u32, u32)'s(u32, u32)).2 { var := "p", projs := [(.deref : Proj)] }.projs
    BC.Capa.mut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bc_end 'p
  bc_step

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ResDead.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ResDead.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.ResDead

crate BorrowCheck.BL.Corpus.Ledger.T17.ResDead0 begin
  fn main() -> u32 {
    let x: (u32, u32);
    let p: &'p mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;

    x = (0u32, 1u32);
    p = &two_phase x;
    q = &x;
    r = &x.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.ResDead0

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥((u32, u32)) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : (u32, u32) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'p res ((u32, u32) |
  (u32, u32))'s(u32, u32)⌋ ; p : &'p res (u32, u32)'s(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊'p res ((u32, u32) |
    (u32,
      u32))'s(u32,
      u32)⌋)⌋ ; p : &'p res
  (u32, u32)'s(u32, u32) ; q : &'a ⌊'p res ((u32, u32) | (u32, u32))'s(u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊∅ res ((u32, u32) |
    (u32,
      u32))∅(u32,
      u32)⌋)⌋ ; p : &∅ res (u32, u32)∅(u32, u32) ; q : &'a ⌊∅ res ((u32, u32) | (u32, u32))∅(u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (u32, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (⌊'b u32⌋, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : &'b u32
---
info: x : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x p q r
  bc_step
  t9_show x p q r
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  t9_show x p q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show x p q r
  bc_end 'p
  bc_end 's
  t9_show x p q r
  bc_clean
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a 'b
  bc_clean
  t9_show x p q r
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'p
  bcf_end 's
  bcf_clean
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'p
  bcf_end 's
  bcf_clean
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_end 'a 'b
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ResDead0.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ResDead0.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.ResDead0

crate BorrowCheck.BL.Corpus.Ledger.T17.O1Carve begin
  fn main() -> u32 {
    let x: (u32, u32);
    let p: &'p mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;

    x = (0u32, 1u32);
    p = &two_phase x;
    q = &x;
    r = &x.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.O1Carve

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥((u32, u32)) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : (u32, u32) ; p : ⊥(&'p mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'p res ((u32, u32) |
  (u32, u32))'s(u32, u32)⌋ ; p : &'p res (u32, u32)'s(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊'p res ((u32, u32) |
    (u32,
      u32))'s(u32,
      u32)⌋)⌋ ; p : &'p res
  (u32, u32)'s(u32, u32) ; q : &'a ⌊'p res ((u32, u32) | (u32, u32))'s(u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊'p res ((u32, u32) |
    (⌊'b u32⌋,
      u32))'s(u32,
      u32)⌋)⌋ ; p : &'p res
  (u32, u32)'s(u32, u32) ; q : &'a ⌊'p res ((u32, u32) | (u32, u32))'s(u32, u32)⌋ ; r : &'b u32
---
info: x : (u32,
  u32) ; p : ⊥(&∅ mut ((u32, u32) |
    (u32, u32))) ; q : ⊥(&∅ ⌊'p res ((u32, u32) | (u32, u32))'s(u32, u32)⌋) ; r : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x p q r
  bc_step
  t9_show x p q r
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  t9_show x p q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a 'b
  bc_clean
  bc_end 'p
  bc_clean
  bc_end 's
  bc_clean
  t9_show x p q r
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'p
  bcf_fresh 's
  bcf_constraint 'p 's
  bcf_step with 'p 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_constraint 'b 'p
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_end 'a 'b
  bcf_clean
  bcf_end 'p
  bcf_clean
  bcf_end 's
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.O1Carve.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.O1Carve.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.O1Carve

crate BorrowCheck.BL.Corpus.Ledger.T17.FHLate begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let r0: &'e (u32, u32);
    let r1: &'a ((u32, u32), u32);
    let r2: &'b u32;
    let r3: &'c u32;
    let t: u32;

    x = ((0u32, 1u32), 2u32);
    r0 = &x.0;
    r1 = &x;
    r2 = &x.0.0;
    r3 = &x.0.1;
    t = copy (*r1).0.1;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.FHLate

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥(((u32, u32),
    u32)) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32) ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : ((u32, u32),
  u32) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32) ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : (⌊'e ((u32, u32))⌋,
  u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32) ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : ⌊'a
  ((⌊'e ((u32, u32))⌋,
    u32))⌋ ; r0 : &'e (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; r2 : ⊥(&'b u32) ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : ⌊'a
  ((⌊'e ((⌊'b u32⌋, u32))⌋,
    u32))⌋ ; r0 : &'e (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; r2 : &'b u32 ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊'b u32⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'b u32 ; r3 : ⊥(&'c u32) ; t : ⊥(u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊'b u32⌋, ⌊'c u32⌋))⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'b u32 ; r3 : &'c u32 ; t : ⊥(u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊'b u32⌋, ⌊'c u32⌋))⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'b u32 ; r3 : &'c u32 ; t : u32
---
info: x : ((u32, u32),
  u32) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊∅ ((u32, u32))⌋, u32)) ; r2 : ⊥(&∅ u32) ; r3 : ⊥(&∅ u32) ; t : u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x r0 r1 r2 r3 t
  bc_step
  t9_show x r0 r1 r2 r3 t
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r1 r2 r3 t
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r1 r2 r3 t
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 r2 r3 t
  bc_end 'e
  t9_show x r0 r1 r2 r3 t
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show x r0 r1 r2 r3 t
  bc_step
  t9_show x r0 r1 r2 r3 t
  bc_end 'a 'b 'c
  bc_clean
  t9_show x r0 r1 r2 r3 t
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 0])
  bcf_end 'e
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 1])
  bcf_step
  bcf_end 'a 'b 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.FHLate.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.FHLate.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.FHLate

crate BorrowCheck.BL.Corpus.Ledger.T17.SChain begin
  fn main() -> u32 {
    let x: (((u32, u32), u32), u32);
    let r0: &'e (u32, u32);
    let r1: &'f ((u32, u32), u32);
    let r2: &'a (((u32, u32), u32), u32);
    let r3: &'b u32;
    let r4: &'c u32;

    x = (((0u32, 1u32), 2u32), 3u32);
    r0 = &x.0.0;
    r1 = &x.0;
    r2 = &x;
    r3 = &x.0.0.0;
    r4 = &x.0.0.1;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.SChain

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥((((u32, u32), u32),
    u32)) ; r0 : ⊥(&'e
    (u32,
      u32)) ; r1 : ⊥(&'f ((u32, u32), u32)) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : (((u32, u32), u32),
  u32) ; r0 : ⊥(&'e
    (u32,
      u32)) ; r1 : ⊥(&'f ((u32, u32), u32)) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : ((⌊'e ((u32, u32))⌋, u32),
  u32) ; r0 : &'e
  (u32, u32) ; r1 : ⊥(&'f ((u32, u32), u32)) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : (⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋,
  u32) ; r0 : &'e
  (u32,
    u32) ; r1 : &'f (⌊'e ((u32, u32))⌋, u32) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &'e
  (u32,
    u32) ; r1 : &'f
  (⌊'e ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋, u32) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32,
    u32) ; r1 : &'f
  (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : ⊥(&'b u32) ; r4 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊∅ ((⌊'b u32⌋, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32,
    u32) ; r1 : &'f
  (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : &'b u32 ; r4 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊∅ ((⌊'b u32⌋, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32,
    u32) ; r1 : &∅
  (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊∅ ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : &'b u32 ; r4 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊∅ ((⌊'b u32⌋, ⌊'c u32⌋))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32,
    u32) ; r1 : &∅ (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊∅ ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : &'b u32 ; r4 : &'c u32
---
info: x : (((u32, u32), u32),
  u32) ; r0 : ⊥(&∅
    (u32,
      u32)) ; r1 : ⊥(&∅
    (⌊∅ ((u32, u32))⌋, u32)) ; r2 : ⊥(&∅ (⌊∅ ((⌊∅ ((u32, u32))⌋, u32))⌋, u32)) ; r3 : ⊥(&∅ u32) ; r4 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x r0 r1 r2 r3 r4
  bc_step
  t9_show x r0 r1 r2 r3 r4
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r1 r2 r3 r4
  bc_fresh 'f
  bc_step with 'f 'f
  t9_show x r0 r1 r2 r3 r4
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r1 r2 r3 r4
  bc_end 'e
  t9_show x r0 r1 r2 r3 r4
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 r2 r3 r4
  bc_end 'f
  t9_show x r0 r1 r2 r3 r4
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show x r0 r1 r2 r3 r4
  bc_end 'a 'b 'c
  bc_clean
  t9_show x r0 r1 r2 r3 r4
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) =
      &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'f
  bcf_step with 'f 'f
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'e
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'f
  bcf_step with 'f 'f
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'e
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 0, .tupleField 0])
  bcf_end 'f
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 0, .tupleField 1])
  bcf_end 'a 'b 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.SChain.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.SChain.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.SChain

crate BorrowCheck.BL.Corpus.Ledger.T17.LoanAbs begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let r0: &'e (u32, u32);
    let r: &'b u32;
    let q: &'a ((u32, u32), u32);
    let r2: &'c u32;

    x = ((0u32, 1u32), 2u32);
    r0 = &x.0;
    r = &x.0.0;
    q = &x;
    r2 = &x.0.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.LoanAbs

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥(((u32, u32), u32)) ; r0 : ⊥(&'e (u32, u32)) ; r : ⊥(&'b u32) ; q : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'c u32)
---
info: x : ((u32, u32), u32) ; r0 : ⊥(&'e (u32, u32)) ; r : ⊥(&'b u32) ; q : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'c u32)
---
info: x : (⌊'e ((u32, u32))⌋, u32) ; r0 : &'e (u32, u32) ; r : ⊥(&'b u32) ; q : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'c u32)
---
info: x : (⌊'e ((⌊'b u32⌋, u32))⌋, u32) ; r0 : &'e (u32, u32) ; r : &'b u32 ; q : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊'e ((⌊'b u32⌋, u32))⌋,
    u32))⌋ ; r0 : &'e (u32, u32) ; r : &'b u32 ; q : &'a (⌊'e ((⌊'b u32⌋, u32))⌋, u32) ; r2 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊'b u32⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r : &'b u32 ; q : &'a (⌊∅ ((⌊'b u32⌋, u32))⌋, u32) ; r2 : ⊥(&'c u32)
---
info: x : ⌊'a
  ((⌊∅ ((⌊'b u32⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r : &'b u32 ; q : &'a (⌊∅ ((⌊'b u32⌋, u32))⌋, u32) ; r2 : &'c u32
---
info: x : ((u32, u32), u32) ; r0 : ⊥(&∅ (u32, u32)) ; r : ⊥(&∅ u32) ; q : ⊥(&∅ (⌊∅ ((⌊∅ u32⌋, u32))⌋, u32)) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x r0 r q r2
  bc_step
  t9_show x r0 r q r2
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r q r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r q r2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r q r2
  bc_end 'e
  t9_show x r0 r q r2
  bc_fresh 'c
  bc_constraint 'c 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", [.tupleField 0, .tupleField 0]⟩) (P := [])
  t9_show x r0 r q r2
  bc_end 'a 'b 'c
  bc_clean
  t9_show x r0 r q r2
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'b
  bcf_step with 'b 'b

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'b
  bcf_constraint 'b 'e
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", [.tupleField 0]⟩) (P := [.tupleField 0])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'e
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 0])
  bcf_end 'a 'b 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.LoanAbs.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.LoanAbs.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T17.LoanAbs

crate BorrowCheck.BL.Corpus.Ledger.T17.LateHost begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let r0: &'e (u32, u32);
    let r1: &'a ((u32, u32), u32);
    let t0: u32;
    let r2: &'h (u32, u32);
    let r3: &'b u32;

    x = ((0u32, 1u32), 2u32);
    r0 = &x.0;
    r1 = &x;
    t0 = copy (*r1).0.0;
    r2 = &x.0;
    r3 = &x.0.0;
    @out = copy t0;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.LateHost

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⊥(((u32, u32),
    u32)) ; r0 : ⊥(&'e
    (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; t0 : ⊥(u32) ; r2 : ⊥(&'h (u32, u32)) ; r3 : ⊥(&'b u32)
---
info: x : ((u32, u32),
  u32) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; t0 : ⊥(u32) ; r2 : ⊥(&'h (u32, u32)) ; r3 : ⊥(&'b u32)
---
info: x : (⌊'e ((u32, u32))⌋,
  u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&'a ((u32, u32), u32)) ; t0 : ⊥(u32) ; r2 : ⊥(&'h (u32, u32)) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'e ((u32, u32))⌋,
    u32))⌋ ; r0 : &'e
  (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; t0 : ⊥(u32) ; r2 : ⊥(&'h (u32, u32)) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'e ((u32, u32))⌋,
    u32))⌋ ; r0 : &'e
  (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : ⊥(&'h (u32, u32)) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'e (⌊'h ((u32, u32))⌋)⌋,
    u32))⌋ ; r0 : &'e (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h (u32, u32) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊∅ (⌊'h ((u32, u32))⌋)⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h (u32, u32) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊∅ (⌊'h ((⌊'b u32⌋, u32))⌋)⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h (u32, u32) ; r3 : &'b u32
---
info: x : ((u32, u32),
  u32) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊∅ ((u32, u32))⌋, u32)) ; t0 : u32 ; r2 : ⊥(&∅ (u32, u32)) ; r3 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show x r0 r1 t0 r2 r3
  bc_step
  t9_show x r0 r1 t0 r2 r3
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r1 t0 r2 r3
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r1 t0 r2 r3
  bc_step
  t9_show x r0 r1 t0 r2 r3
  bc_fresh 'h
  bc_step with 'h 'h
  t9_show x r0 r1 t0 r2 r3
  bc_end 'e
  t9_show x r0 r1 t0 r2 r3
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 t0 r2 r3
  bc_end 'a 'h 'b
  bc_clean
  t9_show x r0 r1 t0 r2 r3
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "h" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "h" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "h" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "h" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "h" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "h" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "h" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "h" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'h (?_)⌋ = (u32, u32)
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "h" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "h" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_fresh 'h
  bcf_step with 'h 'h

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_fresh 'h
  bcf_constraint 'h 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "h" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_end 'e
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0, .tupleField 0])
  bcf_end 'a 'h 'b
  bcf_clean
  bcf_step
  bcf_run

/--
info: x : ⌊'a
  ((⌊'h (⌊'e ((u32, u32))⌋)⌋,
    u32))⌋ ; r0 : &'e
  (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h ⌊'e ((u32, u32))⌋ ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'h (⌊∅ ((u32, u32))⌋)⌋,
    u32))⌋ ; r0 : &∅
  (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h ⌊∅ ((u32, u32))⌋ ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'h (⌊∅ ((⌊'b u32⌋, u32))⌋)⌋,
    u32))⌋ ; r0 : &∅ (u32, u32) ; r1 : &'a (⌊∅ ((u32, u32))⌋, u32) ; t0 : u32 ; r2 : &'h ⌊∅ ((u32, u32))⌋ ; r3 : &'b u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_hostOut : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_fresh 'h
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "h" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "h" } : BorrowCheck.BC.Lifetime)) (π := ⟨5, [.loan, .field 0]⟩)
  t9_show x r0 r1 t0 r2 r3
  bc_end 'e
  t9_show x r0 r1 t0 r2 r3
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 t0 r2 r3
  bc_end 'a 'h 'b
  bc_clean
  bc_step
  bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.LateHost.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.LateHost.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.LateHost.borrowChecks_hostOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_hostOut

end BorrowCheck.BL.Corpus.Ledger.T17.LateHost
