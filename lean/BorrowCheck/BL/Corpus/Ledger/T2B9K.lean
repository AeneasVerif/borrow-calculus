/- T2 program 4, adv B9 (K): `p = &mut y; q = &'a p; s = &'b *p; end 'a; t = copy *s` (`y : u32` an input). BC accepts it:
   `s` by Rv-SharedBorrow-Fresh through Enter-SharedLoan('a), Deref-MutableBorrow at `noDerefShr`
   (`p : ⌊'a (&'e mut (u32 | ⌊'b u32⌋))⌋`, `q`'s type unchanged); then `end 'a` + clean, the read, `end 'b`, `end 'e`.
   The fragment refuses `s = &*p`: Fresh stops at the place (`enterShrLoan` asks `k ≠ noDerefShr`;
   `shrLoan_root_noDerefShr_stop`); Loan from `p` forces `'b ≤ 'a`, and then the read after `end 'a`
   fails. No conditional theorem: the failing premise on the Fresh route is the instance `noDerefShr ≠ noDerefShr`. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.PStar

crate BorrowCheck.BL.Corpus.Ledger.T2.B9K begin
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

namespace BorrowCheck.BL.Corpus.Ledger.T2.B9K

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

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
  bc_step
  bc_end 'b
  bc_clean
  bc_end 'e
  bc_clean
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
error: bc_solve: no rule applies to
  Ty.PlaceProjF decls Γ⟨live 'e⟩ ("s", ⊥(&∅ «u32»)).2 s*.projs Capa.immut ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BC in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_constraint 'b 'e
  bcf_step_by EvalRvF.shrBorrowLoan (α := ({ name := "a" } : Lifetime)) (β := ({ name := "b" } : Lifetime))
    (p := ⟨"p", []⟩) (P := [.deref])
  bcf_end 'a
  bcf_clean
  bcf_step

end BorrowCheck.BL.Corpus.Ledger.T2.B9K

namespace BorrowCheck.BL.Corpus.Ledger.T2

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B9K.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms B9K.borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T2
