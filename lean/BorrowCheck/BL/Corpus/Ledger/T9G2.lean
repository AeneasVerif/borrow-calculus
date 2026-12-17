/- T9 G2: the programs of the lodger paper's §6 (O10) as written, the `/* end */` comments placed as `bc_end`; KP0 is KP
   without `s0`; O4 the buried key: `pe = &'e mut y; pd = &'d mut pe; end 'd; q = &'a pe; s = &'b (*pe).0`.
   BC: LL, FH, MV accepted (types printed). KP accepted with `end 'e` while `'b` lives: BC's solver times out on that
   `Endable`, the instance is given by hand (`t9_end_open`; `⌊'d ⌊'b u32⌋⌋ ≤ ⌊'d u32⌋` by Subtype-SharedLoan and
   Subtype-SharedLoan-Subsumed with `'b ≤ 'd`); `y` gets back the promise `(⌊'d u32⌋, u32)`. KP0: `end 'e` while `'b`
   lives is refused (`p_not_endable`), the program is accepted with `'b` ended first. O4: the same refusal through the dead
   loan and the shared loan (`buried_not_endable`); accepted with `'b` ended first. Fragment: each stops at the lodger's
   borrow (pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T9.LL begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let q1: &'a ((u32, u32), u32);
    let q2: &'b (u32, u32);
    let q3: &'c u32;
    let r: u32;

    x = ((0u32, 1u32), 2u32);
    q1 = &x;
    q2 = &x.0;
    q3 = &x.0.0;
    x.1 = 5u32;
    x.0.1 = 7u32;
    r = copy *q3;
    @out = copy r;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.LL

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a (((u32, u32), u32))⌋ ; q1 : &'a ((u32, u32), u32) ; q2 : ⊥(&'b (u32, u32)) ; q3 : ⊥(&'c u32)
---
info: x : ⌊'a ((⌊'b ((u32, u32))⌋, u32))⌋ ; q1 : &'a ((u32, u32), u32) ; q2 : &'b (u32, u32) ; q3 : ⊥(&'c u32)
---
info: x : ⌊'a ((⌊'b ((⌊'c u32⌋, u32))⌋, u32))⌋ ; q1 : &'a ((u32, u32), u32) ; q2 : &'b (u32, u32) ; q3 : &'c u32
---
info: x : (⌊'b ((⌊'c u32⌋, u32))⌋, u32) ; q1 : ⊥(&∅ ((u32, u32), u32)) ; q2 : &'b (u32, u32) ; q3 : &'c u32
---
info: x : (⌊'b ((⌊'c u32⌋, u32))⌋, u32) ; q1 : ⊥(&∅ ((u32, u32), u32)) ; q2 : &'b (u32, u32) ; q3 : &'c u32
---
info: x : ((⌊'c u32⌋, u32), u32) ; q1 : ⊥(&∅ ((u32, u32), u32)) ; q2 : ⊥(&∅ (u32, u32)) ; q3 : &'c u32
---
info: x : ((⌊'c u32⌋, u32), u32) ; q1 : ⊥(&∅ ((u32, u32), u32)) ; q2 : ⊥(&∅ (u32, u32)) ; q3 : &'c u32
---
info: x : ((u32, u32), u32) ; q1 : ⊥(&∅ ((u32, u32), u32)) ; q2 : ⊥(&∅ (u32, u32)) ; q3 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x q1 q2 q3
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x q1 q2 q3
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show x q1 q2 q3
  bc_end 'a
  bc_clean
  t9_show x q1 q2 q3
  bc_step
  t9_show x q1 q2 q3
  bc_end 'b
  bc_clean
  t9_show x q1 q2 q3
  bc_step
  t9_show x q1 q2 q3
  bc_step
  bc_end 'c
  bc_clean
  t9_show x q1 q2 q3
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
    ⌊'b (?_)⌋ = (u32, u32)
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
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.LL

crate BorrowCheck.BL.Corpus.Ledger.T9.FH begin
  fn main() -> u32 {
    let x: ((u32, u32), u32);
    let r0: &'e (u32, u32);
    let r1: &'a ((u32, u32), u32);
    let r2: &'b u32;
    let t: u32;

    x = ((0u32, 1u32), 2u32);
    r0 = &x.0;
    r1 = &x;
    r2 = &x.0.0;
    x.1 = 5u32;
    x.0.1 = 7u32;
    t = copy *r2;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.FH

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (⌊'e ((u32, u32))⌋, u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&'a ((u32, u32), u32)) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'e ((u32, u32))⌋, u32))⌋ ; r0 : &'e (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; r2 : ⊥(&'b u32)
---
info: x : ⌊'a ((⌊'e ((⌊'b u32⌋, u32))⌋, u32))⌋ ; r0 : &'e (u32, u32) ; r1 : &'a (⌊'e ((u32, u32))⌋, u32) ; r2 : &'b u32
---
info: x : (⌊'e ((⌊'b u32⌋, u32))⌋, u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&∅ (⌊'e ((u32, u32))⌋, u32)) ; r2 : &'b u32
---
info: x : (⌊'e ((⌊'b u32⌋, u32))⌋, u32) ; r0 : &'e (u32, u32) ; r1 : ⊥(&∅ (⌊'e ((u32, u32))⌋, u32)) ; r2 : &'b u32
---
info: x : ((⌊'b u32⌋, u32), u32) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊'e ((u32, u32))⌋, u32)) ; r2 : &'b u32
---
info: x : ((⌊'b u32⌋, u32), u32) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊'e ((u32, u32))⌋, u32)) ; r2 : &'b u32
---
info: x : ((u32, u32), u32) ; r0 : ⊥(&∅ (u32, u32)) ; r1 : ⊥(&∅ (⌊'e ((u32, u32))⌋, u32)) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show x r0 r1 r2
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show x r0 r1 r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x r0 r1 r2
  bc_end 'a
  bc_clean
  t9_show x r0 r1 r2
  bc_step
  t9_show x r0 r1 r2
  bc_end 'e
  bc_clean
  t9_show x r0 r1 r2
  bc_step
  t9_show x r0 r1 r2
  bc_step
  bc_end 'b
  bc_clean
  t9_show x r0 r1 r2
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

end BorrowCheck.BL.Corpus.Ledger.T9.FH

crate BorrowCheck.BL.Corpus.Ledger.T9.KP begin
  fn main(y: (u32, u32)) -> u32 {
    let s0: &'d u32;
    let p: &'e mut (u32, u32);
    let q: &'a &'e mut (u32, u32);
    let s: &'b u32;
    let t: u32;

    s0 = &y.0;
    p = &mut y;
    q = &p;
    s = &(*p).0;
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.KP

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (⌊'d u32⌋,
  u32) ; s0 : &'d
  u32 ; p : ⊥(&'e mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32)) ; q : ⊥(&'a &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : ⌊'a
  (&'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32)))⌋ ; q : &'a &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32)) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : ⌊'a
  (&'e mut ((⌊'d u32⌋, u32) |
    (⌊'d (⌊'b u32⌋)⌋, u32)))⌋ ; q : &'a &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32)) ; s : &'b u32
---
info: y : ⌊'e mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : &'e mut ((⌊'d u32⌋, u32) |
  (⌊'d (⌊'b u32⌋)⌋, u32)) ; q : ⊥(&∅ &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))) ; s : &'b u32
---
info: y : ⌊∅ mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : &∅ mut ((⌊'d u32⌋, u32) |
  (⌊'d (⌊'b u32⌋)⌋, u32)) ; q : ⊥(&∅ &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))) ; s : &'b u32
---
info: y : ⌊∅ mut
  (⌊'d u32⌋,
    u32)⌋ ; s0 : &'d
  u32 ; p : &∅ mut ((⌊'d u32⌋, u32) |
  (⌊'d (⌊'b u32⌋)⌋, u32)) ; q : ⊥(&∅ &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))) ; s : &'b u32
---
info: y : ⌊∅ mut
  (⌊∅ u32⌋,
    u32)⌋ ; s0 : &∅
  u32 ; p : &∅ mut ((⌊∅ u32⌋, u32) |
  (⌊∅ (⌊∅ u32⌋)⌋, u32)) ; q : ⊥(&∅ &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))) ; s : &∅ u32
---
info: y : (u32,
  u32) ; s0 : ⊥(&∅
    u32) ; p : ⊥(&∅ mut ((⌊∅ u32⌋, u32) |
    (⌊∅ (⌊∅ u32⌋)⌋, u32))) ; q : ⊥(&∅ &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))) ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'd
  bc_step with 'd 'd
  t9_show y s0 p q s
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show y s0 p q s
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y s0 p q s
  bc_fresh 'b
  bc_constraint 'b 'd
  bc_step with 'b 'b
  t9_show y s0 p q s
  bc_end 'a
  bc_clean
  t9_show y s0 p q s
  t9_end_open 'e
  · intro x τ h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
    · bc_solve
    · bc_solve
    · bc_solve
    · refine BorrowCheck.BC.Ty.Endable.mutBorrow (α := some { name := "e" }) rfl (fun _ => ?_) (by bc_solve)
      refine BorrowCheck.BC.SubtypeM.tuple rfl rfl rfl ?_
      intro i hi
      match i, hi with
      | 0, _ =>
        refine BorrowCheck.BC.SubtypeM.shrLoan (α := some { name := "d" }) (β := some { name := "d" }) rfl rfl (by bc_solve) ?_
        exact BorrowCheck.BC.SubtypeM.shrLoanSubsumed (α := some { name := "b" }) (β := some { name := "d" }) rfl (by decide) (by simp) (by bc_solve) BorrowCheck.BC.SubtypeM.refl
      | 1, _ => exact BorrowCheck.BC.SubtypeM.refl
    · bc_solve
    · bc_solve
    · bc_solve
  t9_show y s0 p q s
  bc_step
  t9_show y s0 p q s
  bc_end 'b 'd
  t9_show y s0 p q s
  bc_clean
  t9_show y s0 p q s
  bc_step
  bc_run


/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = &'e mut ((⌊'d u32⌋, u32) | (⌊'d u32⌋, u32))
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "p", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'd
  bcf_step with 'd 'd
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'd
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.KP

crate BorrowCheck.BL.Corpus.Ledger.T9.KP0 begin
  fn main(y: (u32, u32)) -> u32 {
    let p: &'e mut (u32, u32);
    let q: &'a &'e mut (u32, u32);
    let s: &'b u32;
    let t: u32;

    p = &mut y;
    q = &p;
    s = &(*p).0;
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.KP0

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : ⌊'e mut
  (u32, u32)⌋ ; p : &'e mut ((u32, u32) | (⌊'b u32⌋, u32)) ; q : ⊥(&∅ &'e mut ((u32, u32) | (u32, u32))) ; s : &'b u32
---
info: y : (u32, u32) ; p : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_step with 'b 'b
  bc_end 'a
  bc_clean
  t9_show y p q s
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'e
  bc_clean
  t9_show y p q s
  bc_step
  bc_run

open BorrowCheck.BC in
theorem lodged_not_endable {D : DeclCtx} (hD : D.WellFormed) (Δ : TyVarCtx)
    (hwf : Ty.WellFormed D Δ (.tuple [.shrLoan (some (.free { name := "b" })) (.lit (.int .u32)), .lit (.int .u32)]))
    (Γ : LftCtx) (hb : ¬ LftDead Γ (some { name := "b" })) (he : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable D Δ Γ (.mutBorrow (some (.free { name := "e" })) (.tuple [.lit (.int .u32), .lit (.int .u32)])
      (.tuple [.shrLoan (some (.free { name := "b" })) (.lit (.int .u32)), .lit (.int .u32)])) := by
  intro h
  have hs : Subtype D Δ Γ ∅ (.tuple [.shrLoan (some (.free { name := "b" })) (.lit (.int .u32)), .lit (.int .u32)])
      (.tuple [.lit (.int .u32), .lit (.int .u32)]) := by
    cases h with
    | @mutBorrow _ α' _ _ e hs _ =>
      simp only [Ty.mutBorrow.injEq] at e
      obtain ⟨hα, rfl, rfl⟩ := e
      cases α' with
      | none => simp at hα
      | some c =>
        simp at hα
        subst hα
        exact hs he
    | _ => simp_all
  have h' := hs.toTransFree hD hwf
  clear hs h
  cases h' with
  | tuple e₀ e₁ hlen hcs =>
    simp only [Ty.tuple.injEq] at e₀ e₁
    subst e₀ e₁
    have h0 := hcs 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    cases h0 with
    | shrLoan _ e₁ _ _ => exact absurd e₁ (by simp)
    | shrLoanSubsumed _ _ hβ _ _ => simp at hβ
    | @shrLoanDeadLeft _ _ _ _ α' _ _ e₀ _ hd _ =>
      simp only [Ty.shrLoan.injEq] at e₀
      obtain ⟨hα, -⟩ := e₀
      cases α' with
      | none => simp at hα
      | some c =>
        simp at hα
        subst hα
        exact hb hd
    | _ => simp_all
  | _ => simp_all

open BorrowCheck.BC in
theorem p_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hb : ¬ LftDead Γ (some { name := "b" }))
    (he : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "e" })) (.tuple [.lit (.int .u32), .lit (.int .u32)])
      (.tuple [.shrLoan (some (.free { name := "b" })) (.lit (.int .u32)), .lit (.int .u32)])) :=
  lodged_not_endable wellFormed' Δ (by bc_solve) Γ hb he

end BorrowCheck.BL.Corpus.Ledger.T9.KP0

crate BorrowCheck.BL.Corpus.Ledger.T9.MV begin
  fn main() -> u32 {
    let x: (u32, u32);
    let q1: &'a (u32, u32);
    let q2: &'b u32;
    let m: &'m mut (u32, u32);
    let t: u32;

    x = (0u32, 1u32);
    q1 = &x;
    q2 = &x.0;
    m = &mut x;
    (*m).1 = 5u32;
    t = copy *q2;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.MV

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a ((⌊'b u32⌋, u32))⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32 ; m : ⊥(&'m mut ((u32, u32) | (u32, u32)))
---
info: x : ⌊'m mut
  ⌊'a
    ((⌊'b u32⌋,
      u32))⌋⌋ ; q1 : &'a (u32, u32) ; q2 : &'b u32 ; m : &'m mut (⌊'a ((⌊'b u32⌋, u32))⌋ | ⌊'a ((⌊'b u32⌋, u32))⌋)
---
info: x : ⌊'m mut
  (⌊'b u32⌋, u32)⌋ ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32 ; m : &'m mut (⌊∅ ((⌊'b u32⌋, u32))⌋ | (⌊'b u32⌋, u32))
---
info: x : ⌊'m mut
  (⌊'b u32⌋, u32)⌋ ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32 ; m : &'m mut (⌊∅ ((⌊'b u32⌋, u32))⌋ | (⌊'b u32⌋, u32))
---
info: x : (⌊'b u32⌋, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : &'b u32 ; m : ⊥(&∅ mut (⌊∅ ((⌊'b u32⌋, u32))⌋ | (⌊'b u32⌋, u32)))
---
info: x : (u32, u32) ; q1 : ⊥(&∅ (u32, u32)) ; q2 : ⊥(&∅ u32) ; m : ⊥(&∅ mut (⌊∅ ((⌊'b u32⌋, u32))⌋ | (⌊'b u32⌋, u32)))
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
  t9_show x q1 q2 m
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show x q1 q2 m
  bc_end 'a
  bc_clean
  t9_show x q1 q2 m
  bc_step
  t9_show x q1 q2 m
  bc_step
  bc_end 'm
  bc_clean
  t9_show x q1 q2 m
  bc_end 'b
  bc_clean
  t9_show x q1 q2 m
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
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.MV

crate BorrowCheck.BL.Corpus.Ledger.T9.O4 begin
  fn main(y: (u32, u32)) -> u32 {
    let pe: &'e mut (u32, u32);
    let pd: &'d mut &'e mut (u32, u32);
    let q: &'a &'e mut (u32, u32);
    let s: &'b u32;
    let t: u32;

    pe = &mut y;
    pd = &mut pe;
    q = &pe;
    s = &(*pe).0;
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T9.O4

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : &'e mut ((u32, u32) |
  (u32,
    u32)) ; pd : ⊥(&'d mut (&'e mut ((u32, u32) | (u32, u32)) |
    &'e mut ((u32, u32) | (u32, u32)))) ; q : ⊥(&'a &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊'d mut
  &'e mut ((u32, u32) |
    (u32,
      u32))⌋ ; pd : &'d mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  &'e mut ((u32, u32) |
    (u32,
      u32))⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a &'e mut ((u32, u32) | (u32, u32))) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  ⌊'a
    (&'e mut ((u32, u32) |
      (u32,
        u32)))⌋⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &'a &'e mut ((u32, u32) | (u32, u32)) ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  ⌊'a
    (&'e mut ((u32, u32) |
      (⌊'b u32⌋,
        u32)))⌋⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &'a &'e mut ((u32, u32) | (u32, u32)) ; s : &'b u32
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  ⌊∅
    (&'e mut ((u32, u32) |
      (⌊'b u32⌋,
        u32)))⌋⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &∅ &'e mut ((u32, u32) | (u32, u32)) ; s : &'b u32
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  ⌊∅
    (&'e mut ((u32, u32) |
      (⌊∅ u32⌋,
        u32)))⌋⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &∅ &'e mut ((u32, u32) | (u32, u32)) ; s : &∅ u32
---
info: y : ⌊∅ mut
  (u32,
    u32)⌋ ; pe : ⌊∅ mut
  ⌊∅
    (&∅ mut ((u32, u32) |
      (⌊∅ u32⌋,
        u32)))⌋⌋ ; pd : &∅ mut (&∅ mut ((u32, u32) | (u32, u32)) |
  &∅ mut ((u32, u32) | (u32, u32))) ; q : &∅ &∅ mut ((u32, u32) | (u32, u32)) ; s : &∅ u32
---
info: y : (u32,
  u32) ; pe : ⊥(&∅ mut ((u32, u32) |
    (⌊∅ u32⌋,
      u32))) ; pd : ⊥(&∅ mut (&∅ mut ((u32, u32) | (u32, u32)) |
    &∅ mut ((u32, u32) | (u32, u32)))) ; q : ⊥(&∅ &∅ mut ((u32, u32) | (u32, u32))) ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show y pe pd q s
  bc_fresh 'd
  bc_step with 'd 'd
  t9_show y pe pd q s
  bc_end 'd
  t9_show y pe pd q s
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y pe pd q s
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y pe pd q s
  bc_end 'a
  t9_show y pe pd q s
  bc_step
  bc_end 'b
  t9_show y pe pd q s
  bc_end 'e
  t9_show y pe pd q s
  bc_clean
  t9_show y pe pd q s
  bc_step
  bc_run

open BorrowCheck.BC in
theorem buried_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hb : ¬ LftDead Γ (some { name := "b" }))
    (he : LftDead Γ (some { name := "e" })) (α β : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.mutLoan α (.shrLoan β (.mutBorrow (some (.free { name := "e" }))
      (.tuple [.lit (.int .u32), .lit (.int .u32)])
      (.tuple [.shrLoan (some (.free { name := "b" })) (.lit (.int .u32)), .lit (.int .u32)])))) := by
  intro h
  refine KP0.lodged_not_endable wellFormed' Δ (by bc_solve) Γ hb he ?_
  cases h with
  | mutLoan e h₁ =>
    simp only [Ty.mutLoan.injEq] at e
    obtain ⟨-, rfl⟩ := e
    cases h₁ with
    | shrLoan e h₂ =>
      simp only [Ty.shrLoan.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact h₂
    | _ => simp_all
  | _ => simp_all


/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "pe", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    BC.Capa.noDerefShr = BC.Capa.immut
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = &'e mut ((u32, u32) | (u32, u32))
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "pe", projs := [(.deref : Proj), (.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'd
  bcf_step with 'd 'd
  bcf_end 'd
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b

end BorrowCheck.BL.Corpus.Ledger.T9.O4

namespace BorrowCheck.BL.Corpus.Ledger

open T9

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.LL.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LL.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.FH.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FH.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.KP.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KP.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.KP0.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KP0.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.KP0.lodged_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KP0.lodged_not_endable

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.KP0.p_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KP0.p_not_endable

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.MV.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MV.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.O4.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms O4.borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T9.O4.buried_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms O4.buried_not_endable

end BorrowCheck.BL.Corpus.Ledger
