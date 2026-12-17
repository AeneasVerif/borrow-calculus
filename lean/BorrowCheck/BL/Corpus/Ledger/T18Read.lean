/- T18 group A, readnode-r9's new programs: R-1 (`readnode-r9.md` §6.15, with `t = copy *r` from `lodger-r11.md`
   §5.5), NC-ROOT and NC-KEY (the live claims, §6.15), P-KEY2 and P-KEY2R (case 2 through a `&mut` and through a
   reservation, §6.16). BC accepts all five (types printed); each WHOLE program is inside the fragment, closed
   (`frag_borrowChecks`). P-KEY2's `match` needs a hand `MatchShrOk` witness (`P₁ = [deref]` at `mut` by
   Deref-MutableBorrow); the corpus solver does not find it (pinned). -/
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

crate BorrowCheck.BL.Corpus.Ledger.T18.R1 begin
  fn main() -> u32 {
    let y: u32;
    let p: &'e mut u32;
    let q: &'a &'e mut u32;
    let r: &'c u32;
    let t: u32;

    y = 0u32;
    p = &mut y;
    q = &p;
    r = &*(*q);
    t = copy *r;
    @out = copy t;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.R1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : u32 ; p : ⊥(&'e mut (u32 | u32)) ; q : ⊥(&'a &'e mut (u32 | u32)) ; r : ⊥(&'c u32) ; t : ⊥(u32)
---
info: y : ⌊'e mut u32⌋ ; p : &'e mut (u32 | u32) ; q : ⊥(&'a &'e mut (u32 | u32)) ; r : ⊥(&'c u32) ; t : ⊥(u32)
---
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | u32))⌋ ; q : &'a &'e mut (u32 | u32) ; r : ⊥(&'c u32) ; t : ⊥(u32)
---
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | u32))⌋ ; q : &'a &'e mut (u32 | u32) ; r : &'c u32 ; t : ⊥(u32)
---
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | u32))⌋ ; q : &'a &'e mut (u32 | u32) ; r : &'c u32 ; t : u32
---
info: y : u32 ; p : ⊥(&∅ mut (u32 | u32)) ; q : ⊥(&∅ &∅ mut (u32 | u32)) ; r : ⊥(&∅ u32) ; t : u32
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show y p q r t
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show y p q r t
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y p q r t
  bc_fresh 'c
  bc_constraint 'c 'a
  bc_constraint 'c 'e
  bc_step with 'a 'c
  t9_show y p q r t
  bc_step
  t9_show y p q r t
  bc_end 'a 'c 'e
  bc_clean
  t9_show y p q r t
  bc_step
  bc_run

/--
info: y : ⌊'e mut u32⌋ ; p : ⌊'a (&'e mut (u32 | u32))⌋ ; q : &'a &'e mut (u32 | u32) ; r : &'c u32 ; t : ⊥(u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_constraint 'c 'e
  bcf_step with 'a 'c
  t9f_show y p q r t
  bcf_step
  bcf_end 'a 'c 'e
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.R1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.R1.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.R1

crate BorrowCheck.BL.Corpus.Ledger.T18.NCRoot begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let n: &'n mut Opt;
    let x: &'b Opt;
    let z: &'g Opt;

    n = &mut y;
    x = &y;
    z = &*x;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.NCRoot

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : Opt ; n : ⊥(&'n mut (Opt | Opt)) ; x : ⊥(&'b Opt) ; z : ⊥(&'g Opt)
---
info: y : ⌊'n mut Opt⌋ ; n : &'n mut (Opt | Opt) ; x : ⊥(&'b Opt) ; z : ⊥(&'g Opt)
---
info: y : ⌊'b (⌊'n mut Opt⌋)⌋ ; n : &'n mut (Opt | Opt) ; x : &'b ⌊'n mut Opt⌋ ; z : ⊥(&'g Opt)
---
info: y : ⌊'b (⌊'n mut Opt⌋)⌋ ; n : &'n mut (Opt | Opt) ; x : &'b ⌊'n mut Opt⌋ ; z : &'g ⌊'n mut Opt⌋
---
info: y : Opt ; n : ⊥(&∅ mut (Opt | Opt)) ; x : ⊥(&∅ ⌊'n mut Opt⌋) ; z : ⊥(&∅ ⌊'n mut Opt⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n x z
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n x z
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y n x z
  bc_fresh 'g
  bc_constraint 'g 'b
  bc_step with 'b 'g
  t9_show y n x z
  bc_end 'g 'b
  bc_clean
  bc_end 'n
  bc_clean
  t9_show y n x z
  bc_step
  bc_run

/--
info: y : ⌊'b (⌊'n mut Opt⌋)⌋ ; n : &'n mut (Opt | Opt) ; x : &'b ⌊'n mut Opt⌋ ; z : &'g ⌊'n mut Opt⌋
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'g
  bcf_constraint 'g 'b
  bcf_step with 'b 'g
  t9f_show y n x z
  bcf_end 'g 'b
  bcf_clean
  bcf_end 'n
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.NCRoot.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.NCRoot.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.NCRoot

crate BorrowCheck.BL.Corpus.Ledger.T18.NCKey begin
  fn main() -> u32 {
    let y: u32;
    let p: &'e mut u32;
    let p2: &'f mut u32;
    let q: &'a &'e mut u32;
    let r: &'c u32;

    y = 0u32;
    p = &mut y;
    p2 = &mut *p;
    q = &p;
    r = &*(*q);
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.NCKey

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : u32 ; p : ⊥(&'e mut (u32 | u32)) ; p2 : ⊥(&'f mut (u32 | u32)) ; q : ⊥(&'a &'e mut (u32 | u32)) ; r : ⊥(&'c u32)
---
info: y : ⌊'e mut
  u32⌋ ; p : &'e mut (u32 | u32) ; p2 : ⊥(&'f mut (u32 | u32)) ; q : ⊥(&'a &'e mut (u32 | u32)) ; r : ⊥(&'c u32)
---
info: y : ⌊'e mut
  u32⌋ ; p : &'e mut (u32 | ⌊'f mut u32⌋) ; p2 : &'f mut (u32 | u32) ; q : ⊥(&'a &'e mut (u32 | u32)) ; r : ⊥(&'c u32)
---
info: y : ⌊'e mut
  u32⌋ ; p : ⌊'a
  (&'e mut (u32 | ⌊'f mut u32⌋))⌋ ; p2 : &'f mut (u32 | u32) ; q : &'a &'e mut (u32 | ⌊'f mut u32⌋) ; r : ⊥(&'c u32)
---
info: y : ⌊'e mut
  u32⌋ ; p : ⌊'a
  (&'e mut (u32 |
    ⌊'f mut u32⌋))⌋ ; p2 : &'f mut (u32 | u32) ; q : &'a &'e mut (u32 | ⌊'f mut u32⌋) ; r : &'c ⌊'f mut u32⌋
---
info: y : u32 ; p : ⊥(&∅ mut (u32 |
    u32)) ; p2 : ⊥(&∅ mut (u32 | u32)) ; q : ⊥(&∅ &'e mut (u32 | ⌊'f mut u32⌋)) ; r : ⊥(&∅ ⌊'f mut u32⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  t9_show y p p2 q r
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show y p p2 q r
  bc_fresh 'f
  bc_constraint 'f 'e
  bc_step with 'f 'f
  t9_show y p p2 q r
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y p p2 q r
  bc_fresh 'c
  bc_constraint 'c 'a
  bc_constraint 'c 'e
  bc_step with 'a 'c
  t9_show y p p2 q r
  bc_end 'a 'c
  bc_clean
  bc_end 'f
  bc_clean
  bc_end 'e
  bc_clean
  t9_show y p p2 q r
  bc_step
  bc_run

/--
info: y : ⌊'e mut
  u32⌋ ; p : ⌊'a
  (&'e mut (u32 |
    ⌊'f mut u32⌋))⌋ ; p2 : &'f mut (u32 | u32) ; q : &'a &'e mut (u32 | ⌊'f mut u32⌋) ; r : &'c ⌊'f mut u32⌋
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T9 in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'f
  bcf_constraint 'f 'e
  bcf_step with 'f 'f
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'c
  bcf_constraint 'c 'a
  bcf_constraint 'c 'e
  bcf_step with 'a 'c
  t9f_show y p p2 q r
  bcf_end 'a 'c
  bcf_clean
  bcf_end 'f
  bcf_clean
  bcf_end 'e
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.NCKey.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.NCKey.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.NCKey

crate BorrowCheck.BL.Corpus.Ledger.T18.PKey2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let x: &'b (Opt, Opt);
    let m: &'m mut &'b (Opt, Opt);

    x = &y;
    m = &mut x;
    match (*(*m)).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PKey2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; x : ⊥(&'b (Opt, Opt)) ; m : ⊥(&'m mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; m : ⊥(&'m mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'m mut &'b (Opt, Opt)⌋ ; m : &'m mut (&'b (Opt, Opt) | &'b (Opt, Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'m mut &'b (Opt, Opt)⌋ ; m : &'m mut (&'b (Opt, Opt) | &'b (Opt::#0(u32), Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; m : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt::#0(u32), Opt)))
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt, Opt)) ; m : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt::#0(u32), Opt)))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'m mut &'b (Opt, Opt)⌋ ; m : &'m mut (&'b (Opt, Opt) | &'b (Opt::#1(), Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; m : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt::#1(), Opt)))
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt, Opt)) ; m : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt::#1(), Opt)))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y x m
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y x m
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show y x m
  bc_step
  all_goals
    t9_show y x m
    bc_end 'm
    bc_clean
    t9_show y x m
    bc_end 'b
    bc_clean
    t9_show y x m
    bc_step
    bc_run

#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcft_match
  all_goals
    bcf_end 'm
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKey2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKey2.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.PKey2

crate BorrowCheck.BL.Corpus.Ledger.T18.PKey2R begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let x: &'b (Opt, Opt);
    let r2: &'w mut &'b (Opt, Opt);

    x = &y;
    r2 = &two_phase x;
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

namespace BorrowCheck.BL.Corpus.Ledger.T18.PKey2R

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; x : ⊥(&'b (Opt, Opt)) ; r2 : ⊥(&'w mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; r2 : ⊥(&'w mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : ⌊'b
  ((Opt,
    Opt))⌋ ; x : ⌊'w res (&'b (Opt, Opt) |
  &'b (Opt, Opt))'v&'b (Opt, Opt)⌋ ; r2 : &'w res (&'b (Opt, Opt))'v(&'b (Opt, Opt))
---
info: y : ⌊'b
  ((Opt,
    Opt))⌋ ; x : ⌊'w res (&'b (Opt, Opt) |
  &'b (Opt::#0(u32), Opt))'v&'b (Opt, Opt)⌋ ; r2 : &'w res (&'b (Opt, Opt))'v(&'b (Opt, Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; r2 : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt, Opt)) ; r2 : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : ⌊'b
  ((Opt,
    Opt))⌋ ; x : ⌊'w res (&'b (Opt, Opt) |
  &'b (Opt::#1(), Opt))'v&'b (Opt, Opt)⌋ ; r2 : &'w res (&'b (Opt, Opt))'v(&'b (Opt, Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; r2 : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt, Opt)) ; r2 : ⊥(&∅ mut (&'b (Opt, Opt) | &'b (Opt, Opt)))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y x r2
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y x r2
  bc_fresh 'w
  bc_fresh 'v
  bc_constraint 'w 'v
  bc_step with 'w 'v
  t9_show y x r2
  bc_step
  all_goals
    t9_show y x r2
    bc_end 'w
    bc_clean
    bc_end 'v
    bc_clean
    t9_show y x r2
    bc_end 'b
    bc_clean
    t9_show y x r2
    bc_step
    bc_run

#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'w
  bcf_fresh 'v
  bcf_constraint 'w 'v
  bcf_step with 'w 'v
  bcf_step
  all_goals
    bcf_end 'w
    bcf_clean
    bcf_end 'v
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKey2R.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKey2R.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.PKey2R
