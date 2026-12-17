/- T18 group B, the lodger (`lodger-r11.md` §8.16 P-FAKE-L, §8.18 R-2, §8.19 LOAN-DEREF). BC accepts all three on the
   texts' routes (types printed). P-FAKE-L and R-2 leave the fragment at their Fresh share into a live shared loan
   (`noDerefShr`; `…FreshCond_false`); on BC's Loan route each is inside, whole (`frag_borrowChecks_loan`), and P-FAKE-L
   without the wrap too. LOAN-DEREF leaves the fragment at `r = &x.0.0` (Fresh into the live `⌊'e⌋`); there is no
   whole route inside with the text's `'d ≤ 'b` (on `r`'s Loan route `'b ≤ 'e` dies at `end 'e`). Its `r2` step at
   BC's state `Ωd`: the text's route (Loan from `'b`, `P = [deref]`) is BC's (`r2_bc_loan`) and NOT the fragment's
   (`r2_frag_loanB_false`: the outer walk at `noDerefShr` crosses `⌊'a⌋`); Borrow at `immut` (`r2_frag_borrow`) and
   Loan from `'a` with `P = [0,0,deref]` (`r2_frag_loanA`, with `'d ≤ 'a` added) are the fragment's. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac
import BorrowCheck.BL.Corpus.Ledger.T17Tac
import BorrowCheck.BL.Corpus.Ledger.T18Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T18.PFakeL begin
  fn main() -> u32 {
    let x: (u32, u32);
    let r: &'b u32;
    let r2: &'c (u32, u32);

    x = (0u32, 1u32);
    r = &x.0;
    r2 = &x;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PFakeL

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (u32, u32) ; r : ⊥(&'b u32) ; r2 : ⊥(&'c (u32, u32))
---
info: x : ⌊'a ((u32, u32))⌋ ; r : ⊥(&'b u32) ; r2 : ⊥(&'c (u32, u32))
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; r : &'b u32 ; r2 : ⊥(&'c (u32, u32))
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; r : &'b u32 ; r2 : &'c (⌊'b u32⌋, u32)
---
info: x : (u32, u32) ; r : ⊥(&∅ u32) ; r2 : ⊥(&∅ (⌊∅ u32⌋, u32))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x r r2
  bc_fresh 'a
  t17_wrap x "a"
  t9_show x r r2
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, [.loan, .field 0]⟩)
  t9_show x r r2
  bc_fresh 'c
  bc_constraint 'c 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [])
  t9_show x r r2
  bc_end 'a 'b 'c
  bc_clean
  t9_show x r r2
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
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T17 in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  t17f_wrap x "a"
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
info: x : ⌊'a ((u32, u32))⌋ ; r : &'b u32 ; r2 : ⊥(&'c (u32, u32))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T17 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  t17f_wrap x "a"
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [.tupleField 0])
  t9f_show x r r2
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", []⟩) (P := [])
  bcf_end 'a 'b 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: x : ⌊'c ((⌊'b u32⌋, u32))⌋ ; r : &'b u32 ; r2 : &'c (⌊'b u32⌋, u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks_nowrap : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_step with 'c 'c
  t9f_show x r r2
  bcf_end 'b 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PFakeL.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PFakeL.frag_borrowChecks_loan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PFakeL.frag_borrowChecks_nowrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_nowrap

end BorrowCheck.BL.Corpus.Ledger.T18.PFakeL

crate BorrowCheck.BL.Corpus.Ledger.T18.R2 begin
  fn main() -> u32 {
    let y: u32;
    let p: &'a mut u32;
    let q: &'a &'a mut u32;
    let t: u32;
    let s: &'b u32;

    y = 0u32;
    p = &mut y;
    q = &p;
    t = copy *(*q);
    s = &*p;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.R2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : u32 ; p : ⊥(&'a mut (u32 | u32)) ; q : ⊥(&'a &'a mut (u32 | u32)) ; t : ⊥(u32) ; s : ⊥(&'b u32)
---
info: y : ⌊'a mut u32⌋ ; p : &'a mut (u32 | u32) ; q : ⊥(&'a &'a mut (u32 | u32)) ; t : ⊥(u32) ; s : ⊥(&'b u32)
---
info: y : ⌊'a mut u32⌋ ; p : ⌊'a (&'a mut (u32 | u32))⌋ ; q : &'a &'a mut (u32 | u32) ; t : ⊥(u32) ; s : ⊥(&'b u32)
---
info: y : ⌊'a mut u32⌋ ; p : ⌊'a (&'a mut (u32 | u32))⌋ ; q : &'a &'a mut (u32 | u32) ; t : u32 ; s : ⊥(&'b u32)
---
info: y : ⌊'a mut u32⌋ ; p : ⌊'a (&'a mut (u32 | ⌊'b u32⌋))⌋ ; q : &'a &'a mut (u32 | u32) ; t : u32 ; s : &'b u32
---
info: y : u32 ; p : ⊥(&∅ mut (u32 | u32)) ; q : ⊥(&∅ &∅ mut (u32 | u32)) ; t : u32 ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show y p q t s
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y p q t s
  bc_step with 'a 'a
  t9_show y p q t s
  bc_step
  t9_show y p q t s
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y p q t s
  bc_end 'b
  bc_clean
  bc_end 'a
  bc_clean
  t9_show y p q t s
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
    (&'b ?_) = &'a mut (u32 | u32)
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_fresh 'b
  bcf_step with 'b 'b

/--
info: y : ⌊'a mut u32⌋ ; p : ⌊'a (&'a mut (u32 | u32))⌋ ; q : &'a &'a mut (u32 | u32) ; t : u32 ; s : &'b u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks_loan : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step with 'a 'a
  bcf_step
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (p := ⟨"p", []⟩) (P := [.deref])
  t9f_show y p q t s
  bcf_end 'a 'b
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.R2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.R2.frag_borrowChecks_loan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_loan

end BorrowCheck.BL.Corpus.Ledger.T18.R2

crate BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref begin
  fn main() -> u32 {
    let z: u32;
    let c: &'c u32;
    let x: ((&'c u32, u32), u32);
    let r0: &'e (&'c u32, u32);
    let r: &'b &'c u32;
    let q: &'a ((&'c u32, u32), u32);
    let r2: &'d u32;

    z = 7u32;
    c = &z;
    x = ((copy c, 1u32), 2u32);
    r0 = &x.0;
    r = &x.0.0;
    q = &x;
    r2 = &*x.0.0;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : ((&'c u32, u32),
  u32) ; r0 : ⊥(&'e (&'c u32, u32)) ; r : ⊥(&'b &'c u32) ; q : ⊥(&'a ((&'c u32, u32), u32)) ; r2 : ⊥(&'d u32)
---
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : (⌊'e ((&'c u32, u32))⌋,
  u32) ; r0 : &'e (&'c u32, u32) ; r : ⊥(&'b &'c u32) ; q : ⊥(&'a ((&'c u32, u32), u32)) ; r2 : ⊥(&'d u32)
---
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : (⌊'e ((⌊'b (&'c u32)⌋, u32))⌋,
  u32) ; r0 : &'e (&'c u32, u32) ; r : &'b &'c u32 ; q : ⊥(&'a ((&'c u32, u32), u32)) ; r2 : ⊥(&'d u32)
---
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : ⌊'a
  ((⌊'e ((⌊'b (&'c u32)⌋, u32))⌋,
    u32))⌋ ; r0 : &'e (&'c u32, u32) ; r : &'b &'c u32 ; q : &'a (⌊'e ((⌊'b (&'c u32)⌋, u32))⌋, u32) ; r2 : ⊥(&'d u32)
---
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : ⌊'a
  ((⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (&'c u32, u32) ; r : &'b &'c u32 ; q : &'a (⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋, u32) ; r2 : ⊥(&'d u32)
---
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : ⌊'a
  ((⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (&'c u32, u32) ; r : &'b &'c u32 ; q : &'a (⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋, u32) ; r2 : &'d u32
---
info: z : u32 ; c : ⊥(&∅
    u32) ; x : ((⊥(&∅ u32), u32),
  u32) ; r0 : ⊥(&∅ (&'c u32, u32)) ; r : ⊥(&∅ &'c u32) ; q : ⊥(&∅ (⌊∅ ((⌊∅ (&'c u32)⌋, u32))⌋, u32)) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  t9_show z c x r0 r q r2
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show z c x r0 r q r2
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, [.field 0, .loan, .field 0]⟩)
  t9_show z c x r0 r q r2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show z c x r0 r q r2
  bc_end 'e
  t9_show z c x r0 r q r2
  bc_fresh 'd
  bc_constraint 'd 'b
  bc_constraint 'd 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "d" } : BorrowCheck.BC.Lifetime)) (p := ⟨"x", [.tupleField 0, .tupleField 0]⟩) (P := [.deref])
  t9_show z c x r0 r q r2
  bc_end 'a 'b 'd
  bc_clean
  bc_end 'c
  bc_clean
  t9_show z c x r0 r q r2
  bc_step
  bc_run

/--
info: z : ⌊'c
  u32⌋ ; c : &'c
  u32 ; x : ⌊'a
  ((⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋,
    u32))⌋ ; r0 : &∅ (&'c u32, u32) ; r : &'b &'c u32 ; q : &'a (⌊∅ ((⌊'b (&'c u32)⌋, u32))⌋, u32) ; r2 : &'d u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_borrow : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, [.field 0, .loan, .field 0]⟩)
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e
  bc_fresh 'd
  bc_constraint 'd 'b
  bc_constraint 'd 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowBorrow (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "d" } : BorrowCheck.BC.Lifetime))
  t9_show z c x r0 r q r2
  bc_end 'a 'b 'd
  bc_clean
  bc_end 'c
  bc_clean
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
    ⌊'b (?_)⌋ = &'c u32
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
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'b
  bcf_step with 'b 'b

open BorrowCheck.BC in
abbrev U : Ty := .lit (.int .u32)

open BorrowCheck.BC in
abbrev Xc : Ty := .tuple [.shrLoan none (.tuple [.shrLoan (some (.free { name := "b" }))
  (.shrBorrow (some (.free { name := "c" })) U), U]), U]

open BorrowCheck.BC in
abbrev Ωd : Env := ⟨[
  ("r2", .bot (.shrBorrow (some (.free { name := "d" })) U)),
  ("q", .shrBorrow (some (.free { name := "a" })) Xc),
  ("r", .shrBorrow (some (.free { name := "b" })) (.shrBorrow (some (.free { name := "c" })) U)),
  ("r0", .shrBorrow none (.tuple [.shrBorrow (some (.free { name := "c" })) U, U])),
  ("x", .shrLoan (some (.free { name := "a" })) Xc),
  ("c", .shrBorrow (some (.free { name := "c" })) U),
  ("z", .shrLoan (some (.free { name := "c" })) U),
  ("@out", .bot U)]⟩

open BorrowCheck.BC in
abbrev Γd : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }, { name := "d" }] []
  [{ shorter := { name := "d" }, longer := { name := "b" } }, { shorter := { name := "d" }, longer := { name := "c" } }]
  (by decide) (by decide)

open BorrowCheck.BC in
abbrev Γd' : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }, { name := "d" }] []
  [{ shorter := { name := "d" }, longer := { name := "a" } }, { shorter := { name := "d" }, longer := { name := "b" } },
    { shorter := { name := "d" }, longer := { name := "c" } }] (by decide) (by decide)

open BorrowCheck.BC in
theorem r2_bc_loan : EvalRv decls Fn.main.tyVarCtx Γd Ωd (.shrBorrow ⟨"x", [.tupleField 0, .tupleField 0, .deref]⟩)
    (.shrBorrow (some (.free { name := "d" })) U) Ωd := by
  refine .shrBorrowLoan (α := { name := "b" }) (β := { name := "d" }) (p := ⟨"x", [.tupleField 0, .tupleField 0]⟩)
    (P := [.deref]) (τ_l := .shrBorrow (some (.free { name := "c" })) U) (π := ⟨4, [.loan, .field 0, .loan, .field 0]⟩)
    (π' := [.deref]) rfl ?_ ?_ ?_ ?_ ?_ rfl <;> bc_solve

open BorrowCheck.BC in
theorem r2_frag_borrow : EvalRvF decls Fn.main.tyVarCtx Γd Ωd
    (.shrBorrow ⟨"x", [.tupleField 0, .tupleField 0, .deref]⟩) (.shrBorrow (some (.free { name := "d" })) U) Ωd := by
  refine .shrBorrowBorrow (α := { name := "c" }) (β := { name := "d" }) (p := ⟨"x", [.tupleField 0, .tupleField 0]⟩)
    (P := []) (τ_l := U) (π := ⟨4, [.loan, .field 0, .loan, .field 0, .loan]⟩) (π' := []) rfl ?_ ?_ ?_ ?_ ?_ rfl <;>
    bc_solve

open BorrowCheck.BC in
theorem r2_frag_loanA : EvalRvF decls Fn.main.tyVarCtx Γd' Ωd
    (.shrBorrow ⟨"x", [.tupleField 0, .tupleField 0, .deref]⟩) (.shrBorrow (some (.free { name := "d" })) U) Ωd := by
  refine .shrBorrowLoan (α := { name := "a" }) (β := { name := "d" }) (p := ⟨"x", []⟩)
    (P := [.tupleField 0, .tupleField 0, .deref]) (τ_l := Xc) (π := ⟨4, []⟩)
    (π' := [.field 0, .loan, .field 0, .loan, .deref]) rfl ?_ ?_ ?_ ?_ ?_ rfl <;> bc_solve

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref.borrowChecks_borrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_borrow

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref.r2_bc_loan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r2_bc_loan

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref.r2_frag_borrow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r2_frag_borrow

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref.r2_frag_loanA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms r2_frag_loanA

end BorrowCheck.BL.Corpus.Ledger.T18.LoanDeref
