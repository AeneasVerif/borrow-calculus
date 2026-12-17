/- T10 T-B6 (`match-through-ref-attack.md` (iv), F3): B7 with the reference's lifetime shortened under the loan before
   the `match`: `'c ≤ 'b`, `x : ⌊'a (&'b Opt)⌋` retyped `⌊'a (&'c Opt)⌋` by Reorg-Subtype (`t10_short`; the subtyping
   proved by BC's solver), then `match *x`. BC accepts it (`borrowChecks`): after the `match`
   `x : ⌊'a (&'c Opt::#k)⌋` while `q : &'a &'b Opt`. The fragment: the reorganisation passes, the `match` is refused
   (pinned). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T6Tac
set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T10.B6 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let x: &'b Opt;
    let q: &'a &'b Opt;

    x = &y;
    q = &x;
    match *x {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.B6
open BorrowCheck.BC in
def short (Ω : Env) : Env :=
  BorrowCheck.BL.Corpus.Ledger.T6.setTy "x" (.shrLoan (some (.free { name := "a" }))
    (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))) Ω
open Lean Elab Tactic in
elab "t10_short" : tactic => BorrowCheck.BL.Corpus.Ledger.T6.subtypeLeave short
open Lean Elab Tactic in
elab "t10f_short" : tactic => BorrowCheck.BL.Corpus.Ledger.T6.subtypeLeaveF short
open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : ⌊'a (&'b Opt)⌋ ; q : &'a &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : ⌊'a (&'c Opt)⌋ ; q : &'a &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : ⌊'a (&'c Opt::#0(u32))⌋ ; q : &'a &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : ⌊∅ (&'c Opt::#0(u32))⌋ ; q : &∅ &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : &'c Opt::#0(u32) ; q : ⊥(&∅ &'b Opt) ; y : ⌊'b (Opt)⌋
---
info: x : &∅ Opt::#0(u32) ; q : ⊥(&∅ &'b Opt) ; y : ⌊'b (Opt)⌋
---
info: x : ⊥(&∅ Opt::#0(u32)) ; q : ⊥(&∅ &'b Opt) ; y : Opt
---
info: x : ⌊'a (&'c Opt::#1())⌋ ; q : &'a &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : ⌊∅ (&'c Opt::#1())⌋ ; q : &∅ &'b Opt ; y : ⌊'b (Opt)⌋
---
info: x : &'c Opt::#1() ; q : ⊥(&∅ &'b Opt) ; y : ⌊'b (Opt)⌋
---
info: x : &∅ Opt::#1() ; q : ⊥(&∅ &'b Opt) ; y : ⌊'b (Opt)⌋
---
info: x : ⊥(&∅ Opt::#1()) ; q : ⊥(&∅ &'b Opt) ; y : Opt
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'a
  bc_step with 'a 'a
  bc_fresh 'c
  bc_constraint 'c 'b
  t9_show x q y
  t10_short
  · bc_solve
  t9_show x q y
  bc_step
  all_goals
    t9_show x q y
    bc_end 'a
    t9_show x q y
    bc_clean
    t9_show x q y
    bc_end 'c
    t9_show x q y
    bc_end 'b
    bc_clean
    t9_show x q y
    bc_step
    bc_run
/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.B6.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T10.B6
