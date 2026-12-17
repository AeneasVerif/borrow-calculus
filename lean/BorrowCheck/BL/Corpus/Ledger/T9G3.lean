/- T9 G3: positions of a lodger (lodger paper §1.4) not yet in the ledger; the lodger in a lodger is `T9G2` LL.
   `Whole`: a second `&x` at an unrelated lifetime; BC walks Enter-SharedLoan('a), Base (`x : ⌊'a ⌊'b …⌋⌋`); the
   fragment accepts it (closed) by Fresh at Base on the loan node (`x : ⌊'b ⌊'a …⌋⌋`, printed).
   `LoanFresh`: `q2 = &x.0` by Rv-SharedBorrow-Loan from `x` (`'b ≤ 'a`, `x` unchanged) and by -Fresh; BC accepts both,
   the fragment the Loan one only. `PStarLoan`: P★ by Loan is refused by BC (`end 'a` kills `'b`, the read fails).
   `UnderDead`: the host shared after its mutable loan ended (`x : ⌊∅ mut ⌊'a …⌋⌋`); `BoxField`: `q2 = &(*x).0` under
   `⌊'a Box …⌋`. Both accepted by BC; the fragment stops at the lodger. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.PStar
import BorrowCheck.BL.Corpus.Ledger.T9Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T9.Whole begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b (u32, u32);
    let a: u32;
    let b: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x;
    a = copy (*q1).0;
    b = copy (*q2).1;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.Whole

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b (u32, u32))
---
info: x : ⌊'a (⌊'b ((u32, u32))⌋)⌋ ; q1 : &'a (u32, u32) ; q2 : &'b (u32, u32)
---
info: x : ⌊∅ (⌊'b ((u32, u32))⌋)⌋ ; q1 : &∅ (u32, u32) ; q2 : &'b (u32, u32)
---
info: x : ⌊'b ((u32, u32))⌋ ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b (u32, u32)
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ (u32, u32))
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  bc_end 'a
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_end 'b
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

/--
info: x : ⌊'b (⌊'a ((u32, u32))⌋)⌋ ; q1 : &'a (u32, u32) ; q2 : &'b ⌊'a ((u32, u32))⌋
---
info: x : ⌊'b ((u32, u32))⌋ ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b (u32, u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  t9f_show x q1 q2
  bcf_step
  bcf_end 'a
  bcf_clean
  t9f_show x q1 q2
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_run

end BorrowCheck.BL.Corpus.Ledger.T9.Whole

crate BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let a: u32;
    let b: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    b = copy *q2;
    a = copy (*q1).1;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&∅ u32)
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_fresh : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  bc_end 'b
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_end 'a
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

/--
info: x : ⌊'a ((«u32», «u32»))⌋ ; q1 : &'a («u32», «u32») ; q2 : &'b «u32»
---
info: x : («u32», «u32») ; q1 : ⊥(&∅ («u32», «u32»)) ; q2 : ⊥(&∅ «u32»)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics BorrowCheck.BC in
theorem borrowChecks_loan : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bct_step_by EvalRv.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  t9_show x q1 q2
  bc_step
  bc_step
  bc_end 'a
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

/--
info: x : ⌊'a ((«u32», «u32»))⌋ ; q1 : &'a («u32», «u32») ; q2 : &'b «u32»
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  t9f_show x q1 q2
  bcf_step
  bcf_step
  bcf_end 'a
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
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh

namespace BorrowCheck.BL.Corpus.Ledger.T9.PStarLoan

/--
info: x : («u32», «u32») ; q1 : ⊥(&∅ («u32», «u32»)) ; q2 : ⊥(&∅ «u32»)
---
error: bc_solve: no rule applies to
  Ty.PlaceProj Γ⟨⟩ ("q2", ⊥(&∅ «u32»)).2 q2*.projs Capa.immut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics BorrowCheck.BC in
example : PStar.decls.BorrowChecks := by
  bc_borrow_checks using PStar.wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'a
  bct_step_by EvalRv.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bc_step
  bc_end 'a
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_step

end BorrowCheck.BL.Corpus.Ledger.T9.PStarLoan

crate BorrowCheck.BL.Corpus.Ledger.T9.UnderDead begin
  fn main() -> u32 {
    let x: (u32, u32);
    let m: &'m mut (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let b: u32;

    x = (0u32, 1u32);
    m = &mut x;
    q1 = &x;
    q2 = &x.0;
    b = copy *q2;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.UnderDead

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊∅ mut (u32, u32)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q1 : ⊥(&'a (u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊∅ mut ⌊'a ((u32, u32))⌋⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b u32)
---
info: x : ⌊∅ mut ⌊'a ((⌊'b u32⌋, u32))⌋⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32
---
info: x : (u32, u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'm
  bc_step with 'm 'm
  bc_end 'm
  t9_show x m q1 q2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x m q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x m q1 q2
  bc_end 'a
  bc_clean
  t9_show x m q1 q2
  bc_step
  bc_end 'b
  bc_clean
  t9_show x m q1 q2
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
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.UnderDead

crate BorrowCheck.BL.Corpus.Ledger.T9.BoxField begin
  fn main() -> u32 {
    let t: (u32, u32);
    let x: Box<(u32, u32)>;
    let q1: &'a Box<(u32, u32)>;
    let q2: &'b u32;
    let b: u32;

    t = (0u32, 1u32);
    x = Box::new(copy t);
    q1 = &x;
    q2 = &(*x).0;
    b = copy *q2;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.BoxField

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a (Box ((u32, u32)))⌋ ; q1 : &'a Box ((u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a (Box ((⌊'b u32⌋, u32)))⌋ ; q1 : &'a Box ((u32, u32)) ; q2 : &'b u32
---
info: x : Box ((⌊'b u32⌋, u32)) ; q1 : ⊥(&∅ Box ((u32, u32))) ; q2 : &'b u32
---
info: x : Box ((u32, u32)) ; q1 : ⊥(&∅ Box ((u32, u32))) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_end 'a
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_end 'b
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = Box ((u32, u32))
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "x", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.BoxField

namespace BorrowCheck.BL.Corpus.Ledger

open T9

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.Whole.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whole.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.Whole.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whole.frag_borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh.borrowChecks_fresh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LoanFresh.borrowChecks_fresh

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh.borrowChecks_loan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LoanFresh.borrowChecks_loan

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.LoanFresh.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LoanFresh.frag_borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.UnderDead.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms UnderDead.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.BoxField.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BoxField.borrowChecks

end BorrowCheck.BL.Corpus.Ledger
