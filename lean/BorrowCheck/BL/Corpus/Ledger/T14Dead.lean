/- T14 item 4, the dead-claim programs. P-ORc (`read-node-r3-attack.md` F1, test T-B19): `y = (Opt::A(1), Opt::B);
   n = &'n mut y.0; r = &two_phase y; x = &'b y` (Fresh at the base, outside the reservation); `q = &'a x; end 'n;
   match (*x).0`. BC accepts it by its own script (the reservation's `Compat` is found by BC's solver; nothing by hand).
   The constant makes `y.0 : Opt::#0(u32)`: the fragment's `match` asks an `adt` and stops there. `ORi`: the same with
   `y : (Opt, Opt)` an input: BC accepts; the fragment stops at the premise it adds at the `match` (pinned).
   R-DEAD-CLAIM (`lodger-r3-attack.md` (v)), in BC's decided order, the share at the base (`q` by Fresh at `x`'s base):
   UD′ `x = (0,1); m = &'m mut x; end 'm; q = &'a x; r = &'b x.0; end 'a; x.1 = 5; t = *r; end 'b`; O4′
   `pe = &'e mut y; pd = &'d mut pe; end 'd; q = &'a pe; s = &'b (*pe).0` (then `end 'a`, `t = *s`, `end 'b`, `end 'e`);
   the Loan-only program `x = (0,1); m = &'m mut x; end 'm; r = &'b x.0; q = &'a x; r2 = &'c x.0` (`r2` by
   Rv-SharedBorrow-Loan at the loan `⌊'b⌋`, `'c ≤ 'b`). BC accepts the three (types printed). The fragment stops at
   `r`, at `s`, and at `r2` respectively (pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T14.ORc begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: (Opt, Opt);
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);
    let q: &'a &'b (Opt, Opt);

    y = (Opt::A(1u32), Opt::B);
    n = &mut y.0;
    r = &two_phase y;
    x = &y;
    q = &x;
    match (*x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T14.ORc

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt::#0(u32),
  Opt::#1()) ; n : ⊥(&'n mut (Opt |
    Opt)) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : (⌊'n mut Opt::#0(u32)⌋,
  Opt::#1()) ; n : &'n mut (Opt::#0(u32) |
  Opt::#0(u32)) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
  (⌊'n mut Opt::#0(u32)⌋,
    Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋,
    Opt::#1())⌋ ; n : &'n mut (Opt::#0(u32) |
  Opt::#0(u32)) ; r : &'r res
  (⌊'n mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊'n mut Opt::#0(u32)⌋, Opt::#1()) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
    (⌊'n mut Opt::#0(u32)⌋,
      Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋,
      Opt::#1())⌋)⌋ ; n : &'n mut (Opt::#0(u32) |
  Opt::#0(u32)) ; r : &'r res
  (⌊'n mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊'n mut Opt::#0(u32)⌋,
    Opt::#1()) ; x : &'b
  ⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
    (⌊'n mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋, Opt::#1())⌋ ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
    (⌊'n mut Opt::#0(u32)⌋,
      Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋,
      Opt::#1())⌋)⌋ ; n : &'n mut (Opt::#0(u32) |
  Opt::#0(u32)) ; r : &'r res
  (⌊'n mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊'n mut Opt::#0(u32)⌋,
    Opt::#1()) ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊'n mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋,
        Opt::#1())⌋)⌋ ; q : &'a
  &'b
    ⌊'r res ((⌊'n mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊'n mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊'n mut Opt::#0(u32)⌋, Opt::#1())⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
    (⌊∅ mut Opt::#0(u32)⌋,
      Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
      Opt::#1())⌋)⌋ ; n : &∅ mut (Opt::#0(u32) |
  Opt::#0(u32)) ; r : &'r res
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1()) ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1())⌋)⌋ ; q : &'a
  &'b
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) | (⌊∅ mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋, Opt::#1())⌋
---
info: y : ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())⌋ ; n : ⊥(&∅ mut (Opt::#0(u32) |
    Opt::#0(u32))) ; r : &'r res
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1()) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1())⌋) ; q : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
        (⌊∅ mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋, Opt::#1())⌋)
---
info: y : ⌊∅ res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())⌋ ; n : ⊥(&∅ mut (Opt::#0(u32) |
    Opt::#0(u32))) ; r : &∅ res
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())'t(⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1()) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1())⌋) ; q : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
        (⌊∅ mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋, Opt::#1())⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())⌋ ; n : ⊥(&∅ mut (Opt::#0(u32) |
    Opt::#0(u32))) ; r : &'t mut ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt::#1())) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1())⌋) ; q : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
        (⌊∅ mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋, Opt::#1())⌋)
---
info: y : (Opt::#0(u32),
  Opt::#1()) ; n : ⊥(&∅ mut (Opt::#0(u32) |
    Opt::#0(u32))) ; r : ⊥(&∅ mut ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
    (⌊∅ mut Opt::#0(u32)⌋,
      Opt::#1()))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1())⌋) ; q : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt::#0(u32)⌋, Opt::#1()) |
        (⌊∅ mut Opt::#0(u32)⌋, Opt::#1()))'t(⌊∅ mut Opt::#0(u32)⌋, Opt::#1())⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show y n r x q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r x q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r x q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show y n r x q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n r x q
  bc_end 'n
  t9_show y n r x q
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    t9_show y n r x q
    bc_end 'r
    t9_show y n r x q
    bc_clean
    t9_show y n r x q
    bc_end 't
    bc_clean
    t9_show y n r x q
    bc_step
    bc_run

/--
error: bc_solve: cannot prove the equality
  BC.Ty.adt ?_ (List.map BC.LftVar.ofOpt ?_) ?_ = Opt::#0(u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.ORc.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.ORc

crate BorrowCheck.BL.Corpus.Ledger.T14.ORi begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);
    let q: &'a &'b (Opt, Opt);

    n = &mut y.0;
    r = &two_phase y;
    x = &y;
    q = &x;
    match (*x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T14.ORi

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  Opt) ; n : ⊥(&'n mut (Opt |
    Opt)) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : (⌊'n mut Opt⌋,
  Opt) ; n : &'n mut (Opt |
  Opt) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt))'t(⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res (⌊'n mut Opt⌋, Opt)'t(⌊'n mut Opt⌋, Opt) ; x : ⊥(&'b (Opt, Opt)) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : &'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊∅ res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &∅ res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊∅ res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &∅ res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n r x q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r x q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r x q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show y n r x q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n r x q
  bc_end 'n
  t9_show y n r x q
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    t9_show y n r x q
    bc_end 'r
    t9_show y n r x q
    bc_clean
    t9_show y n r x q
    bc_end 't
    bc_clean
    t9_show y n r x q
    bc_step
    bc_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.ORi.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.ORi

crate BorrowCheck.BL.Corpus.Ledger.T14.UD begin
  fn main() -> u32 {
    let x: (u32, u32);
    let m: &'m mut (u32, u32);
    let q: &'a (u32, u32);
    let r: &'b u32;
    let t: u32;

    x = (0u32, 1u32);
    m = &mut x;
    q = &x;
    r = &x.0;
    x.1 = 5u32;
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T14.UD

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : (u32, u32) ; m : ⊥(&'m mut ((u32, u32) | (u32, u32))) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'m mut (u32, u32)⌋ ; m : &'m mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊∅ mut (u32, u32)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q : ⊥(&'a (u32, u32)) ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (u32, u32)⌋)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : ⊥(&'b u32)
---
info: x : ⌊'a (⌊∅ mut (⌊'b u32⌋, u32)⌋)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; q : &'a ⌊∅ mut (u32, u32)⌋ ; r : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : &'b u32
---
info: x : (⌊'b u32⌋, u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : &'b u32
---
info: x : (u32, u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; q : ⊥(&∅ ⌊∅ mut (u32, u32)⌋) ; r : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show x m q r
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show x m q r
  bc_end 'm
  t9_show x m q r
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show x m q r
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x m q r
  bc_end 'a
  bc_clean
  t9_show x m q r
  bc_step
  t9_show x m q r
  bc_step
  bc_end 'b
  bc_clean
  t9_show x m q r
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
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_step
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.UD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.UD

crate BorrowCheck.BL.Corpus.Ledger.T14.O4 begin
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

namespace BorrowCheck.BL.Corpus.Ledger.T14.O4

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
    u32)⌋ ; pe : ⌊'a
  (⌊∅ mut
    &'e mut ((u32, u32) |
      (u32,
        u32))⌋)⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &'a ⌊∅ mut &'e mut ((u32, u32) | (u32, u32))⌋ ; s : ⊥(&'b u32)
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊'a
  (⌊∅ mut
    &'e mut ((u32, u32) |
      (⌊'b u32⌋,
        u32))⌋)⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &'a ⌊∅ mut &'e mut ((u32, u32) | (u32, u32))⌋ ; s : &'b u32
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅
  (⌊∅ mut
    &'e mut ((u32, u32) |
      (⌊'b u32⌋,
        u32))⌋)⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &∅ ⌊∅ mut &'e mut ((u32, u32) | (u32, u32))⌋ ; s : &'b u32
---
info: y : ⌊'e mut
  (u32,
    u32)⌋ ; pe : ⌊∅
  (⌊∅ mut
    &'e mut ((u32, u32) |
      (⌊∅ u32⌋,
        u32))⌋)⌋ ; pd : &∅ mut (&'e mut ((u32, u32) | (u32, u32)) |
  &'e mut ((u32, u32) | (u32, u32))) ; q : &∅ ⌊∅ mut &'e mut ((u32, u32) | (u32, u32))⌋ ; s : &∅ u32
---
info: y : ⌊∅ mut
  (u32,
    u32)⌋ ; pe : ⌊∅
  (⌊∅ mut
    &∅ mut ((u32, u32) |
      (⌊∅ u32⌋,
        u32))⌋)⌋ ; pd : &∅ mut (&∅ mut ((u32, u32) | (u32, u32)) |
  &∅ mut ((u32, u32) | (u32, u32))) ; q : &∅ ⌊∅ mut &∅ mut ((u32, u32) | (u32, u32))⌋ ; s : &∅ u32
---
info: y : (u32,
  u32) ; pe : ⊥(&∅ mut ((u32, u32) |
    (⌊∅ u32⌋,
      u32))) ; pd : ⊥(&∅ mut (&∅ mut ((u32, u32) | (u32, u32)) |
    &∅ mut ((u32, u32) | (u32, u32)))) ; q : ⊥(&∅ ⌊∅ mut &∅ mut ((u32, u32) | (u32, u32))⌋) ; s : ⊥(&∅ u32)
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
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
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
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'a
  bcf_step
  bcf_end 'b
  bcf_end 'e
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.O4.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.O4

crate BorrowCheck.BL.Corpus.Ledger.T14.LoanOnly begin
  fn main() -> u32 {
    let x: (u32, u32);
    let m: &'m mut (u32, u32);
    let r: &'b u32;
    let q: &'a (u32, u32);
    let r2: &'c u32;
    let t: u32;

    x = (0u32, 1u32);
    m = &mut x;
    r = &x.0;
    q = &x;
    r2 = &x.0;
    t = copy *r2;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T14.LoanOnly

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊∅ mut (u32, u32)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r : ⊥(&'b u32) ; q : ⊥(&'a (u32, u32)) ; r2 : ⊥(&'c u32)
---
info: x : ⌊∅ mut
  (⌊'b u32⌋, u32)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r : &'b u32 ; q : ⊥(&'a (u32, u32)) ; r2 : ⊥(&'c u32)
---
info: x : ⌊'a
  (⌊∅ mut
    (⌊'b u32⌋,
      u32)⌋)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r : &'b u32 ; q : &'a ⌊∅ mut (⌊'b u32⌋, u32)⌋ ; r2 : ⊥(&'c u32)
---
info: x : ⌊'a
  (⌊∅ mut
    (⌊'b u32⌋,
      u32)⌋)⌋ ; m : &∅ mut ((u32, u32) | (u32, u32)) ; r : &'b u32 ; q : &'a ⌊∅ mut (⌊'b u32⌋, u32)⌋ ; r2 : &'c u32
---
info: x : (u32,
  u32) ; m : ⊥(&∅ mut ((u32, u32) | (u32, u32))) ; r : ⊥(&∅ u32) ; q : ⊥(&∅ ⌊∅ mut (⌊∅ u32⌋, u32)⌋) ; r2 : ⊥(&∅ u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'm
  bc_step with 'm 'm
  bc_end 'm
  t9_show x m r q r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show x m r q r2
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨5, []⟩)
  t9_show x m r q r2
  bc_fresh 'c
  bc_constraint 'c 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := { var := "x", projs := [.tupleField 0] }) (P := [])
  t9_show x m r q r2
  bc_step
  bc_end 'a
  bc_end 'b
  bc_end 'c
  bc_clean
  t9_show x m r q r2
  bc_step
  bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (β :=
    ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := { var := "x", projs := [.tupleField 0] }) (P :=
    []): bc_solve: cannot prove the equality
    ⌊'b (?_)⌋ = u32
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
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨5, []⟩)
  bcf_fresh 'c
  bcf_constraint 'c 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := { var := "x", projs := [.tupleField 0] }) (P := [])
  bcf_step
  bcf_end 'a
  bcf_end 'b
  bcf_end 'c
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T14.LoanOnly.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T14.LoanOnly
