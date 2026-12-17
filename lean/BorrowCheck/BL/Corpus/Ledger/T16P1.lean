/- T16 item 4: P-1's candidate (`lodger-r6-attack.md` P-1): `x = (0,1); p = &two_phase x ('p ≤ 's); (*p).1 = 5`
   (activated: `end 'p; clean` = Subtype-ReservedLoan-Activate), `end 's; q = &'a x; r = &'b x.0`. BC accepts it on
   two routes, x's type printed after each statement: `borrowChecks` keeps the dead loan of `'s` (`x : ⌊∅ mut …⌋`,
   UD′'s shape), `borrowChecks_clean` cleans it first. No reserved-loan layer survives: activation turns
   `⌊∅ res …⌋` into `⌊'s mut …⌋`. The fragment stops at `r = &x.0` on both routes (pinned: Fresh at
   `noDerefShr` does not cross the shared loan `'a`). Unactivated variant `P1U` (no write): ending `'p` and `'s`
   without `clean` leaves `x : ⌊∅ res (…)∅ …⌋`; `q = &x` over it is accepted, `r = &x.0` through it is refused by
   BC (pinned: Enter-ReservedLoan asks the loan's lifetime live); BC accepts `P1U` on the route that activates and
   cleans (`P1U.borrowChecks`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T16.P1 begin
  fn main() -> u32 {
    let x: (u32, u32);
    let p: &'p mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;
    let t: u32;

    x = (0u32, 1u32);
    p = &two_phase x;
    (*p).1 = 5u32;
    q = &x;
    r = &x.0;
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.P1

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
info: x : ⌊∅ res ((u32, u32) |
  (u32, u32))'s(u32, u32)⌋ ; p : &∅ res (u32, u32)'s(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'s mut (u32, u32)⌋ ; p : &'s mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'s mut (u32, u32)⌋ ; p : &'s mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊∅ mut (u32, u32)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (u32, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (⌊'b u32⌋, u32)⌋)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : &'b u32
---
info: x : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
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
  bc_end 'p
  t9_show x p q r
  bc_clean
  t9_show x p q r
  bc_step
  t9_show x p q r
  bc_end 's
  t9_show x p q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a
  bc_clean
  t9_show x p q r
  bc_step
  bc_end 'b
  bc_clean
  t9_show x p q r
  bc_step
  bc_run

/--
info: x : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : &'a (u32, u32) ; r : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : &'a (u32, u32) ; r : &'b u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_clean : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  bc_end 'p
  bc_clean
  bc_step
  bc_end 's
  bc_clean
  t9_show x p q r
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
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
  bcf_end 'p
  bcf_clean
  bcf_step
  bcf_end 's
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_run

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
  bcf_end 'p
  bcf_clean
  bcf_step
  bcf_end 's
  bcf_clean
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.P1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.P1.borrowChecks_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_clean

end BorrowCheck.BL.Corpus.Ledger.T16.P1

crate BorrowCheck.BL.Corpus.Ledger.T16.P1U begin
  fn main() -> u32 {
    let x: (u32, u32);
    let p: &'p mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;
    let t: u32;

    x = (0u32, 1u32);
    p = &two_phase x;
    q = &x;
    r = &x.0;
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.P1U

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'s mut (u32, u32)⌋ ; p : &'s mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊∅ mut (u32, u32)⌋ ; p : &∅ mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : &'a (u32, u32) ; r : &'b u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  bc_end 'p
  bc_clean
  t9_show x p q r
  bc_end 's
  t9_show x p q r
  bc_clean
  t9_show x p q r
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a
  bc_clean
  bc_step
  bc_end 'b
  bc_clean
  bc_step
  bc_run

/--
info: x : ⌊'p res ((u32, u32) |
  (u32, u32))'s(u32, u32)⌋ ; p : &'p res (u32, u32)'s(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊∅ res ((u32, u32) |
  (u32, u32))∅(u32, u32)⌋ ; p : &∅ res (u32, u32)∅(u32, u32) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a
  (⌊∅ res ((u32, u32) |
    (u32,
      u32))∅(u32,
      u32)⌋)⌋ ; p : &∅ res (u32, u32)∅(u32, u32) ; q : &'a ⌊∅ res ((u32, u32) | (u32, u32))∅(u32, u32)⌋ ; r : ⊥(&'b u32)
---
error: bc_step: no borrow rule applies with these lifetimes:
  EvalRv.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRv.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: no rule applies to
    match none with
    | none => False
    | some α => α ∈ (Γ⟨live 'a⟩.addLive 'b).live
  EvalRv.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRv.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: no rule applies to
    match none with
    | none => False
    | some α => α ∈ (Γ⟨live 'a⟩.addLive 'b).live
  EvalRv.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'p
  bc_fresh 's
  bc_constraint 'p 's
  bc_step with 'p 's
  t9_show x p q r
  bc_end 'p
  bc_end 's
  t9_show x p q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show x p q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x p q r
  bc_end 'a
  bc_clean
  t9_show x p q r
  bc_step
  bc_end 'b
  bc_clean
  t9_show x p q r
  bc_step
  bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.P1U.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.P1U
