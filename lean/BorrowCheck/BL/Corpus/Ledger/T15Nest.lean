/- T15 item 3: FH†-NEST `x = (((0,1),2),3); r0 = &'e x.0.0; r1 = &'f x.0; r2 = &'a x; end 'e; r3 = &'b x.0.0.0` and
   P-NEST `x = ((0,1),2); m = &'m mut x.0; end 'm; r0 = &'e x.0; r1 = &'a x; r2 = &'b x.0.0` (`lodger-r4-attack.md`
   F-2), types printed after each statement. BC accepts both (`FHNest.borrowChecks`, `PNest.borrowChecks`). FH†-NEST:
   the walk of `r3` is Enter-SharedLoan('a), F0, Enter-SharedLoan('f), F0, Enter-SharedLoan(∅), F0, Base. P-NEST: BC's
   own route puts `r0`'s loan INSIDE the dead mutable loan (`⌊∅ mut ⌊'e …⌋⌋`); the attack's route, `r0` by Fresh at the
   base `x.0 : ⌊∅ mut …⌋` (`⌊'e ⌊∅ mut …⌋⌋`), is accepted too (`PNest.borrowChecks_base`). The fragment replays each up
   to the last share and stops there (pinned): Fresh at `noDerefShr` does not cross a shared loan. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T15.FHNest begin
  fn main() -> u32 {
    let x: (((u32, u32), u32), u32);
    let r0: &'e (u32, u32);
    let r1: &'f ((u32, u32), u32);
    let r2: &'a (((u32, u32), u32), u32);
    let r3: &'b u32;

    x = (((0u32, 1u32), 2u32), 3u32);
    r0 = &x.0.0;
    r1 = &x.0;
    r2 = &x;
    r3 = &x.0.0.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T15.FHNest

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (((u32, u32), u32),
  u32) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'f ((u32, u32), u32)) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32)
---
info: x : ((⌊'e ((u32, u32))⌋, u32),
  u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&'f ((u32, u32), u32)) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32)
---
info: x : (⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋,
  u32) ; r0 : &'e
  (u32, u32) ; r1 : &'f (⌊'e ((u32, u32))⌋, u32) ; r2 : ⊥(&'a (((u32, u32), u32), u32)) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &'e
  (u32, u32) ; r1 : &'f (⌊'e ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊'e ((u32, u32))⌋, u32))⌋, u32) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32, u32) ; r1 : &'f (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'f ((⌊∅ ((⌊'b u32⌋, u32))⌋, u32))⌋,
    u32))⌋ ; r0 : &∅
  (u32, u32) ; r1 : &'f (⌊∅ ((u32, u32))⌋, u32) ; r2 : &'a (⌊'f ((⌊∅ ((u32, u32))⌋, u32))⌋, u32) ; r3 : &'b u32
---
info: x : (((u32, u32), u32),
  u32) ; r0 : ⊥(&∅
    (u32, u32)) ; r1 : ⊥(&∅ (⌊∅ ((u32, u32))⌋, u32)) ; r2 : ⊥(&∅ (⌊∅ ((⌊∅ ((u32, u32))⌋, u32))⌋, u32)) ; r3 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x r0 r1 r2 r3
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r1 r2 r3
  bc_fresh 'f
  bc_step with 'f 'f
  t9_show x r0 r1 r2 r3
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r1 r2 r3
  bc_end 'e
  t9_show x r0 r1 r2 r3
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 r2 r3
  bc_end 'a 'b 'f
  bc_clean
  t9_show x r0 r1 r2 r3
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
  bcf_end 'a 'b 'f
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T15.FHNest.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T15.FHNest

crate BorrowCheck.BL.Corpus.Ledger.T15.PNest begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let m: &'m mut (u32, u32);
    let r0: &'e (u32, u32);
    let r1: &'a ((u32, u32), u32);
    let r2: &'b u32;

    x = ((0u32, 1u32), 2u32);
    m = &mut x.0;
    r0 = &x.0;
    r1 = &x;
    r2 = &x.0.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T15.PNest

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ((u32, u32),
  u32) ; m : ⊥(&'m mut ((u32, u32) |
    (u32, u32))) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : (⌊'m mut (u32, u32)⌋,
  u32) ; m : &'m mut ((u32, u32) |
  (u32, u32)) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : (⌊∅ mut (u32, u32)⌋,
  u32) ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r0 : ⊥(&'e (u32, u32)) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : (⌊∅ mut ⌊'e ((u32, u32))⌋⌋,
  u32) ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r0 : &'e (u32, u32) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊∅ mut ⌊'e ((u32, u32))⌋⌋,
    u32))⌋ ; m : &∅ mut ((u32, u32) |
  (u32, u32)) ; r0 : &'e (u32, u32) ; r1 : &'a (⌊∅ mut ⌊'e ((u32, u32))⌋⌋, u32) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊∅ mut ⌊'e ((⌊'b u32⌋, u32))⌋⌋,
    u32))⌋ ; m : &∅ mut ((u32, u32) |
  (u32, u32)) ; r0 : &'e (u32, u32) ; r1 : &'a (⌊∅ mut ⌊'e ((u32, u32))⌋⌋, u32) ; r2 : &'b u32
---
info: x : ((u32, u32),
  u32) ; m : ⊥(&∅ mut ((u32, u32) |
    (u32, u32))) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊∅ mut ⌊∅ ((u32, u32))⌋⌋, u32)) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x m r0 r1 r2
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show x m r0 r1 r2
  bc_end 'm
  t9_show x m r0 r1 r2
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x m r0 r1 r2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x m r0 r1 r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x m r0 r1 r2
  bc_end 'a 'b 'e
  bc_clean
  t9_show x m r0 r1 r2
  bc_step
  bc_run

/--
info: x : (⌊'e (⌊∅ mut (u32, u32)⌋)⌋,
  u32) ; m : &∅ mut ((u32, u32) |
  (u32, u32)) ; r0 : &'e ⌊∅ mut (u32, u32)⌋ ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'e (⌊∅ mut (u32, u32)⌋)⌋,
    u32))⌋ ; m : &∅ mut ((u32, u32) |
  (u32, u32)) ; r0 : &'e ⌊∅ mut (u32, u32)⌋ ; r1 : &'a (⌊'e (⌊∅ mut (u32, u32)⌋)⌋, u32) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a
  ((⌊'e (⌊∅ mut (⌊'b u32⌋, u32)⌋)⌋,
    u32))⌋ ; m : &∅ mut ((u32, u32) |
  (u32, u32)) ; r0 : &'e ⌊∅ mut (u32, u32)⌋ ; r1 : &'a (⌊'e (⌊∅ mut (u32, u32)⌋)⌋, u32) ; r2 : &'b u32
---
info: x : ((u32, u32),
  u32) ; m : ⊥(&∅ mut ((u32, u32) |
    (u32, u32))) ; r0 : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r1 : ⊥(&∅ (⌊∅ (⌊∅ mut (u32, u32)⌋)⌋, u32)) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_base : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'm
  bc_step with 'm 'm
  bc_end 'm
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, [.field 0]⟩)
  t9_show x m r0 r1 r2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x m r0 r1 r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x m r0 r1 r2
  bc_end 'a 'b 'e
  bc_clean
  t9_show x m r0 r1 r2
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
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a 'b 'e
  bcf_clean
  bcf_step
  bcf_run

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
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'e
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, [.field 0]⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a 'b 'e
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T15.PNest.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T15.PNest.borrowChecks_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_base

end BorrowCheck.BL.Corpus.Ledger.T15.PNest
