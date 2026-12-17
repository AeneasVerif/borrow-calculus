/- T16 items 1–2 (`core-r2-attack.md` (v)). ORi²: ORi's declarations with `z = &'z x; q = &'a z; match (**z).0`
   (two shared derefs). BC accepts it (`ORi2.borrowChecks`, types printed). The fragment replays it to the `match`
   and stops at the premise it adds to Eval-Match-Adt, `ORi2Cond` (with `h : ORi2Cond` only the branches are left,
   pinned); `ORi2Cond` is false (`ori2Cond_false`). ORi⁰: ORi without `q = &x`. BC accepts it; the whole program is
   in the fragment (`ORi0.frag_borrowChecks'`, closed): the premise holds by `MatchShrOk` (`x` unlent, focused at
   `mut` to `&'b R`; `InnerPath` through the live reserved loan, field 0, the dead loan), which the corpus solver
   does not find (pinned) and which is given by hand. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T16.ORi2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);
    let z: &'z &'b (Opt, Opt);
    let q: &'a &'z &'b (Opt, Opt);

    n = &mut y.0;
    r = &two_phase y;
    x = &y;
    z = &x;
    q = &z;
    match (* *z).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T16.ORi2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  Opt) ; n : ⊥(&'n mut (Opt |
    Opt)) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : (⌊'n mut Opt⌋,
  Opt) ; n : &'n mut (Opt |
  Opt) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt)) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt))'t(⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋, Opt) ; x : ⊥(&'b (Opt, Opt)) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : &'b
  ⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⌊'z
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)⌋ ; z : &'z
  &'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⌊'z
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)⌋ ; z : ⌊'a
  (&'z
    &'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋)⌋ ; q : &'a &'z &'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊'z
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; z : ⌊'a
  (&'z
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)⌋ ; q : &'a &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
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
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#0(u32)⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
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
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt)) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⊥(&∅
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt::#1()⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋) ; q : ⊥(&∅ &'z &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n r x z q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r x z q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r x z q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨5, []⟩)
  t9_show y n r x z q
  bc_fresh 'z
  bc_step with 'z 'z
  t9_show y n r x z q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n r x z q
  bc_end 'n
  t9_show y n r x z q
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'z
    bc_clean
    bc_end 'b
    bc_clean
    t9_show y n r x z q
    bc_end 'r
    bc_clean
    t9_show y n r x z q
    bc_end 't
    bc_clean
    t9_show y n r x z q
    bc_step
    bc_run

end BorrowCheck.BL.Corpus.Ledger.T16.ORi2

crate BorrowCheck.BL.Corpus.Ledger.T16.ORi0 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);

    n = &mut y.0;
    r = &two_phase y;
    x = &y;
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

namespace BorrowCheck.BL.Corpus.Ledger.T16.ORi0

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; n : ⊥(&'n mut (Opt | Opt)) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : (⌊'n mut Opt⌋, Opt) ; n : &'n mut (Opt | Opt) ; r : ⊥(&'r mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt))'t(⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt | Opt) ; r : &'r res (⌊'n mut Opt⌋, Opt)'t(⌊'n mut Opt⌋, Opt) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋, Opt) ; x : &'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; x : &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#0(u32)⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋, Opt)) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#0(u32)⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#0(u32)⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#1()⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'t mut
  (⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'t mut ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋, Opt)) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#1()⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; x : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt::#1()⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T6 BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n r x
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r x
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r x
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y n r x
  bc_end 'n
  t9_show y n r x
  bc_step
  all_goals
    bc_end 'b
    bc_clean
    t9_show y n r x
    bc_end 'r
    bc_clean
    t9_show y n r x
    bc_end 't
    bc_clean
    t9_show y n r x
    bc_step
    bc_run

end BorrowCheck.BL.Corpus.Ledger.T16.ORi0

namespace BorrowCheck.BL.Corpus.Ledger.T16.ORi0

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), .adt "Opt" [] []]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
theorem frag_borrowChecks' : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcft_match
  all_goals
    bcf_end 'b
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_end 't
    bcf_clean
    bcf_step
    bcf_run

end BorrowCheck.BL.Corpus.Ledger.T16.ORi0

namespace BorrowCheck.BL.Corpus.Ledger.T16.ORi2

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), .adt "Opt" [] []]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "z" }))
    (.shrBorrow (some (.free { name := "b" })) R))),
  ("z", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "z" }))
    (.shrBorrow (some (.free { name := "b" })) R))),
  ("x", .shrLoan (some (.free { name := "z" })) (.shrBorrow (some (.free { name := "b" })) R)),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "b" })) R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "r" }, { name := "t" },
  { name := "z" }] [] [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨1, [.loan, .deref, .deref, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev ORi2Cond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"z", [.deref, .deref, .tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"z", [.deref, .deref, .tupleField 0]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : ORi2Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨5, []⟩)
  bcf_fresh 'z
  bcf_step with 'z 'z
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem ori2Cond_false : ¬ ORi2Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [] ∧ P₂ = [.deref, .tupleField 0]) ∨ (P₁ = [.deref] ∧ P₂ = [.tupleField 0]) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all
    rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      cases hok with
      | base he hπ' hpos hlk hτ =>
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
        subst hpos
        simp at hlk
        subst hlk
        cases hτ <;> simp_all
  · simp [Env.shrTail, Env.lookup, afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
      cases hlp

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.ORi2.ori2Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ori2Cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.ORi2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.ORi2

namespace BorrowCheck.BL.Corpus.Ledger.T16.ORi0

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.ORi0.frag_borrowChecks'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks'

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T16.ORi0.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T16.ORi0
