/- T10 KM (`lodger-attack.md` §5, Σ_A): `pe = &'e mut y; pm = &'m mut pe` (promise `&'e mut (u32 | ⌊'d u32⌋)`, given
   by hand), `q = &'a pm; s = &'b **pm` with `'b ≤ 'd`. BC accepts it (`borrowChecks`): `end 'm` with `'b` alive, `end 'a`,
   the read through `s`, `end 'b`, clean, `end 'd`, `end 'e`, clean; `t9_show` prints BC's types after every end.
   Refused (pinned): `end 'e` right after `end 'a` (premise on `'b`, through the copy `&'e mut (u32 | ⌊'b u32⌋)` left in
   `pm`'s dead borrow); BC's default `bc_clean` right after `end 'a` (premise on `'b` at the kill of `'e`); `end 'e`
   after `end 'b; clean` while `'d` lives (premise on `'d`, through `pe`). Fragment: stops at `s = &**pm` (pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T10.KM begin
  fn main(y: u32) -> u32 {
    let pe: &'e mut u32;
    let pm: &'m mut &'e mut u32;
    let q: &'a &'m mut &'e mut u32;
    let s: &'b u32;
    let t: u32;

    pe = &mut y;
    pm = &mut pe;
    q = &pm;
    s = &*(*pm);
    t = copy *s;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.KM

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : ⌊'e mut
  u32⌋ ; pe : ⌊'m mut &'e mut (u32 | ⌊'d u32⌋)⌋ ; pm : &'m mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | u32))
---
info: y : ⌊'e mut
  u32⌋ ; pe : ⌊'m mut
  &'e mut (u32 | ⌊'d u32⌋)⌋ ; pm : ⌊'a (&'m mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊'b u32⌋)))⌋ ; s : &'b u32
---
info: y : ⌊'e mut
  u32⌋ ; pe : ⌊∅ mut
  &'e mut (u32 | ⌊'d u32⌋)⌋ ; pm : ⌊'a (&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊'b u32⌋)))⌋ ; s : &'b u32
---
info: y : ⌊'e mut
  u32⌋ ; pe : ⌊∅ mut
  &'e mut (u32 | ⌊'d u32⌋)⌋ ; pm : ⌊∅ (&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊'b u32⌋)))⌋ ; s : &'b u32
---
info: y : ⌊'e mut
  u32⌋ ; pe : ⌊∅ mut
  &'e mut (u32 | ⌊'d u32⌋)⌋ ; pm : ⌊∅ (&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊∅ u32⌋)))⌋ ; s : &∅ u32
---
info: y : ⌊'e mut
  u32⌋ ; pe : &'e mut (u32 |
  ⌊'d u32⌋) ; pm : ⊥(&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊∅ u32⌋))) ; s : ⊥(&∅ u32)
---
info: y : ⌊'e mut
  u32⌋ ; pe : &'e mut (u32 |
  ⌊∅ u32⌋) ; pm : ⊥(&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊∅ u32⌋))) ; s : ⊥(&∅ u32)
---
info: y : ⌊∅ mut
  u32⌋ ; pe : &∅ mut (u32 |
  ⌊∅ u32⌋) ; pm : ⊥(&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊∅ u32⌋))) ; s : ⊥(&∅ u32)
---
info: y : u32 ; pe : ⊥(&∅ mut (u32 |
    ⌊∅ u32⌋)) ; pm : ⊥(&∅ mut (&'e mut (u32 | ⌊'d u32⌋) | &'e mut (u32 | ⌊∅ u32⌋))) ; s : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'd
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (τ_p := .mutBorrow (some (.free { name := "e" })) (.lit (.int .u32))
      (.shrLoan (some (.free { name := "d" })) (.lit (.int .u32))))
  t9_show y pe pm
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'd
  bc_step with 'b 'b
  t9_show y pe pm s
  bc_end 'm
  t9_show y pe pm s
  bc_end 'a
  t9_show y pe pm s
  bc_step
  bc_step
  bc_end 'b
  t9_show y pe pm s
  bc_clean
  t9_show y pe pm s
  bc_end 'd
  t9_show y pe pm s
  bc_end 'e
  t9_show y pe pm s
  bc_clean
  t9_show y pe pm s
  bc_run
/--
error: bc_solve: cannot prove
  'b ∉ (killSetB Γ⟨live 'b 'd 'e | 'b ≤ 'd⟩ ['e].toFinset).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'd
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (τ_p := .mutBorrow (some (.free { name := "e" })) (.lit (.int .u32))
      (.shrLoan (some (.free { name := "d" })) (.lit (.int .u32))))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'd
  bc_step with 'b 'b
  bc_end 'm
  bc_end 'a
  bc_end 'e
/--
error: bc_solve: cannot prove
  'b ∉ (Γ⟨live 'b 'd 'e | 'b ≤ 'd⟩.killOpt (some 'e)).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'd
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (τ_p := .mutBorrow (some (.free { name := "e" })) (.lit (.int .u32))
      (.shrLoan (some (.free { name := "d" })) (.lit (.int .u32))))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'd
  bc_step with 'b 'b
  bc_end 'm
  bc_end 'a
  bc_clean
/--
error: bc_solve: cannot prove
  'd ∉ (killSetB Γ⟨live 'd 'e⟩ ['e].toFinset).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'd
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (τ_p := .mutBorrow (some (.free { name := "e" })) (.lit (.int .u32))
      (.shrLoan (some (.free { name := "d" })) (.lit (.int .u32))))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'b
  bc_constraint 'b 'd
  bc_step with 'b 'b
  bc_end 'm
  bc_end 'a
  bc_step
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'e
/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "pm", projs := [(.deref : Proj), (.deref : Proj)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    Capa.noDerefShr = Capa.immut
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&'b ?_) = &'m mut (&'e mut («u32» | ⌊'d «u32»⌋) | &'e mut («u32» | «u32»))
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    Capa.noDerefShr = Capa.immut
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "b" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "b" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "pm", projs := [(.deref : Proj), (.deref : Proj)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'd
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .mutBorrow (some (.free { name := "e" })) (.lit (.int .u32))
      (.shrLoan (some (.free { name := "d" })) (.lit (.int .u32))))
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'd
  bcf_step with 'b 'b

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.KM.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T10.KM
