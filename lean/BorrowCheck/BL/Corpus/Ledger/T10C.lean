/- T10 Part C (`lodger-attack.md` §5): T2B9K′ = `T2B9K` with the read first, then `end 'b; end 'e; end 'a`, one clean
   (Σ_B's order); P★r = P★ with `b = copy *q2` between `end 'a` and the clean (a read through the lodger during the
   host's end). BC accepts both (`borrowChecks`); `t9_show` prints BC's types after every end. Fragment: both stop
   where `T2B9K` / `PStar` stop, at the lodger's borrow (pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T10.B9KP begin
  fn main(y: u32) -> u32 {
    let p: &'e mut u32;
    let q: &'a &'e mut u32;
    let s: &'b u32;
    let t: u32;

    p = &mut y;
    q = &p;
    s = &*p;
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.B9KP

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | ⌊'b u32⌋))⌋ ; q : &'a &'e mut (u32 | u32) ; s : &'b u32
---
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | ⌊∅ u32⌋))⌋ ; q : &'a &'e mut (u32 | u32) ; s : &∅ u32
---
info: y : ⌊∅ mut u32⌋ ; p : ⌊'a (&∅ mut (u32 | ⌊∅ u32⌋))⌋ ; q : &'a &∅ mut (u32 | u32) ; s : &∅ u32
---
info: y : ⌊∅ mut u32⌋ ; p : ⌊∅ (&∅ mut (u32 | ⌊∅ u32⌋))⌋ ; q : &∅ &∅ mut (u32 | u32) ; s : &∅ u32
---
info: y : u32 ; p : ⊥(&∅ mut (u32 | ⌊∅ u32⌋)) ; q : ⊥(&∅ &∅ mut (u32 | u32)) ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y p q s
  bc_step
  bc_end 'b
  t9_show y p q s
  bc_end 'e
  t9_show y p q s
  bc_end 'a
  t9_show y p q s
  bc_clean
  t9_show y p q s
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = &'e mut (u32 | u32)
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.B9KP.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T10.B9KP

crate BorrowCheck.BL.Corpus.Ledger.T10.PStarR begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let a: u32;
    let b: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    a = copy (*q1).1;
    b = copy *q2;
    x.1 = 5u32;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.PStarR

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊∅ ((⌊'b u32⌋, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : &'b u32
---
info: x : ⌊∅ ((⌊'b u32⌋, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : &'b u32 ; b : u32
---
info: x : (⌊'b u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32
---
info: x : (⌊∅ u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &∅ u32
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  bc_end 'a
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2 b
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  bc_end 'b
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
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
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.PStarR.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T10.PStarR
