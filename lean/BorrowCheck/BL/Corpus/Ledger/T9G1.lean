/- T9 G1: P★ (`PStar`) with its two shared loans ended in every order; `t9_show` prints BC's types after each step.
   `G1Outer`: outer first, read through the lodger, lodger last. `G1Lodger`: lodger first, read through `q1`, then the
   owner writes `x.0`. `G1Both`: `end 'a 'b`. `PStarShown`: P★ (write to the other field between the ends).
   `G1Same`: write to the lodged field between the ends, REFUSED (Forgettable-SharedLoan on `⌊'b u32⌋` with `'b` live;
   ending `'b` first makes the later read through `q2 : &∅ u32` fail). `G1OuterRead`: read `(*q1).0` after the lodger.
   Fragment: BC's route (Fresh through Enter-SharedLoan) stops at `q2 = &x.0` (place premise `noDerefShr ≠ noDerefShr`);
   `G1Lodger`, `G1Both`, `G1OuterRead` are inside by Rv-SharedBorrow-Loan from `x` with `'b ≤ 'a` (closed theorems);
   `G1Outer` is not (the read after `end 'a`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.PStar
import BorrowCheck.BL.Corpus.Ledger.T9Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T9.G1Outer begin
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
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Outer

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (u32, u32) ; q1 : ⊥(&'a (u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊∅ ((⌊'b u32⌋, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : &'b u32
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
  t9_show x q1 q2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'a
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'b
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1Outer

crate BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger begin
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
    a = copy (*q1).0;
    x.0 = 5u32;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (u32, u32) ; q1 : ⊥(&'a (u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊∅ u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &∅ u32
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&∅ u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&∅ u32)
---
info: x : ⌊∅ ((u32, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : ⊥(&∅ u32)
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x q1 q2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'b
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'a
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  bc_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger

crate BorrowCheck.BL.Corpus.Ledger.T9.G1Both begin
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
    x.0 = 5u32;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Both

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (u32, u32) ; q1 : ⊥(&'a (u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊∅ ((⌊∅ u32⌋, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : &∅ u32
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x q1 q2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'a 'b
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  bc_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1Both

namespace BorrowCheck.BL.Corpus.Ledger.T9.PStarShown

/--
info: x : (u32, u32) ; q1 : ⊥(&'a (u32, u32)) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((u32, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊∅ ((⌊'b u32⌋, u32))⌋ ; q1 : &∅ (u32, u32) ; q2 : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32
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
theorem borrowChecks : PStar.decls.BorrowChecks := by
  bc_borrow_checks using PStar.wellFormed'
  bc_step
  t9_show x q1 q2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'a
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step
  bc_end 'b
  t9_show x q1 q2
  bc_clean
  t9_show x q1 q2
  bc_run

end BorrowCheck.BL.Corpus.Ledger.T9.PStarShown

crate BorrowCheck.BL.Corpus.Ledger.T9.G1Same begin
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
    x.0 = 5u32;
    b = copy *q2;
    @out = copy b;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Same

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (⌊'b u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32
---
error: bc_solve: cannot prove
  ?_ ∈ ∅
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step
  bc_end 'a
  bc_clean
  t9_show x q1 q2
  bc_step

end BorrowCheck.BL.Corpus.Ledger.T9.G1Same

crate BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let a: u32;
    let b: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    a = copy (*q1).0;
    b = copy *q2;
    @out = copy a;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
---
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32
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
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_end 'a 'b
  bc_clean
  t9_show x q1 q2
  bc_step
  bc_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Same

/--
info: x : (⌊∅ u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &∅ u32
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &∅ u32
---
error: bc_solve: cannot prove the equality
  ("q2", &∅ u32).2 = &?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step
  bc_end 'a
  bc_clean
  bc_end 'b
  t9_show x q1 q2
  bc_step
  t9_show x q1 q2
  bc_step

end BorrowCheck.BL.Corpus.Ledger.T9.G1Same

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Outer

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
error: bc_solve: no rule applies to
  Ty.PlaceProjF decls Γ⟨⟩ ("q2", ⊥(&∅ «u32»)).2 q2*.projs Capa.immut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"x", []⟩) (P := [.tupleField 0])
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_step

end BorrowCheck.BL.Corpus.Ledger.T9.G1Outer

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger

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
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_step
  bcf_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1Both

/--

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
  bcf_step
  bcf_step
  bcf_end 'a 'b
  bcf_clean
  bcf_step
  bcf_step
  bcf_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1Both

namespace BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead

/--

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
  bcf_step
  bcf_step
  bcf_end 'a 'b
  bcf_clean
  bcf_step
  bcf_run

end BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead

namespace BorrowCheck.BL.Corpus.Ledger

open T9

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1Outer.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1Outer.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1Lodger.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1Both.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1Both.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1OuterRead.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.PStarShown.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PStarShown.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1Lodger.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1Lodger.frag_borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1Both.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1Both.frag_borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.G1OuterRead.frag_borrowChecks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms G1OuterRead.frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger
