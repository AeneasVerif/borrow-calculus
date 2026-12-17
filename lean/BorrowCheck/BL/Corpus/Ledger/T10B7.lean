/- T10 T-B7 (`match-through-ref-attack.md` (iv)): B7 and B7-K with the reference an INPUT of the callee `f<'b>`, and a
   caller `main` passing `&'c y`. BC accepts both (`In.borrowChecks`, `KIn.borrowChecks`); `t9_show` prints BC's types.
   The refinement is written into the callee's own copy of the input (`x : ⌊'a (&'b Opt::#k)⌋`; B7-K: into `p`'s
   current, `p : ⌊'a (&'e mut (&'b Opt::#0(u32) | &'b Opt::#0(u32)))⌋`); the caller's `r` / `s` keeps `&'c Opt` after the
   call. Control `KInNoMatch`: without the `match`, `end 'e` is refused (`'b` is a parameter of `f`, never ended;
   premise false by `T8.KNoMatch.p_not_endable`). Fragment: each callee stops at the `match` (pinned); each caller is
   inside (`frag_main`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T8K

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T10.In begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn f<'b>(x: &'b Opt) -> u32 {
    let q: &'a &'b Opt;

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

  fn main(y: Opt) -> u32 {
    let r: &'c Opt;
    let z: u32;

    r = &y;
    z = f::<'c>(copy r);
    match *r {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = copy z;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.In

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: x : &'b Opt ; q : ⊥(&'a &'b Opt)
---
info: x : ⌊'a (&'b Opt)⌋ ; q : &'a &'b Opt
---
info: x : ⌊'a (&'b Opt::#0(u32))⌋ ; q : &'a &'b Opt
---
info: x : &'b Opt::#0(u32) ; q : ⊥(&∅ &'b Opt)
---
info: x : ⌊'a (&'b Opt::#1())⌋ ; q : &'a &'b Opt
---
info: x : &'b Opt::#1() ; q : ⊥(&∅ &'b Opt)
---
info: y : ⌊'c (Opt)⌋ ; r : &'c Opt
---
info: y : ⌊'c (Opt)⌋ ; r : &'c Opt ; z : u32
---
info: y : ⌊'c (Opt)⌋ ; r : &'c Opt::#0(u32)
---
info: y : ⌊'c (Opt)⌋ ; r : &'c Opt::#1()
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · t9_show x q
    bc_fresh 'a
    bc_step with 'a 'a
    t9_show x q
    bc_step
    all_goals
      t9_show x q
      bc_end 'a
      bc_clean
      t9_show x q
      bc_step
      bc_run
  · bc_fresh 'c
    bc_step with 'c 'c
    t9_show y r
    bc_step
    t9_show y r z
    bc_step
    all_goals
      t9_show y r
      bc_end 'c
      bc_clean
      bc_step
      bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    all_goals
      bcf_end 'a
      bcf_clean
      bcf_step
      bcf_run
  · bcf_fresh 'c
    bcf_step with 'c 'c
    bcf_step
    bcf_step
    all_goals
      bcf_end 'c
      bcf_clean
      bcf_step
      bcf_run
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_main : ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecksF decls hwf := by
  bcf_function
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_step
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_step
    bcf_run
/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.In.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.In.frag_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_main

end BorrowCheck.BL.Corpus.Ledger.T10.In

crate BorrowCheck.BL.Corpus.Ledger.T10.KIn begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn f<'b>(r: &'b Opt) -> u32 {
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    p = &mut r;
    q = &p;
    match *(*p) {
      Opt::A => {
        match *r {
          Opt::A => {
            @out = 0u32;
            return;
          },
          Opt::B => {
            abort;
          },
        }
      },
      Opt::B => {
        abort;
      },
    }
  }

  fn main(y: Opt) -> u32 {
    let s: &'c Opt;
    let z: u32;

    s = &y;
    z = f::<'c>(copy s);
    @out = copy z;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.KIn

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: r : &'b Opt ; p : ⊥(&'e mut (&'b Opt | &'b Opt)) ; q : ⊥(&'a &'e mut (&'b Opt | &'b Opt))
---
info: r : ⌊'e mut &'b Opt::#0(u32)⌋ ; p : &'e mut (&'b Opt::#0(u32) | &'b Opt) ; q : ⊥(&'a &'e mut (&'b Opt | &'b Opt))
---
info: r : ⌊'e mut
  &'b Opt::#0(u32)⌋ ; p : ⌊'a (&'e mut (&'b Opt::#0(u32) | &'b Opt))⌋ ; q : &'a &'e mut (&'b Opt::#0(u32) | &'b Opt)
---
info: r : ⌊'e mut
  &'b
    Opt::#0(u32)⌋ ; p : ⌊'a
  (&'e mut (&'b Opt::#0(u32) | &'b Opt::#0(u32)))⌋ ; q : &'a &'e mut (&'b Opt::#0(u32) | &'b Opt)
---
info: r : ⌊∅ mut
  &'b
    Opt::#0(u32)⌋ ; p : ⌊'a
  (&∅ mut (&'b Opt::#0(u32) | &'b Opt::#0(u32)))⌋ ; q : &'a &∅ mut (&'b Opt::#0(u32) | &'b Opt)
---
info: r : ⌊∅ mut
  &'b
    Opt::#0(u32)⌋ ; p : ⌊'a
  (&∅ mut (&'b Opt::#0(u32) | &'b Opt::#0(u32)))⌋ ; q : &'a &∅ mut (&'b Opt::#0(u32) | &'b Opt)
---
info: r : &'b
  Opt::#0(u32) ; p : ⊥(&∅ mut (&'b Opt::#0(u32) | &'b Opt::#0(u32))) ; q : ⊥(&∅ &∅ mut (&'b Opt::#0(u32) | &'b Opt))
---
info: y : ⌊'c (Opt)⌋ ; s : &'c Opt
---
info: y : ⌊'c (Opt)⌋ ; s : &'c Opt ; z : u32
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  · t9_show r p q
    bc_fresh 'e
    bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
      (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
      (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
    t9_show r p q
    bc_fresh 'a
    bc_step with 'a 'a
    t9_show r p q
    bc_step
    t9_show r p q
    bc_end 'e
    t9_show r p q
    bc_step
    t9_show r p q
    bc_end 'a
    bc_clean
    t9_show r p q
    bc_run
  · bc_fresh 'c
    bc_step with 'c 'c
    t9_show y s
    bc_step
    t9_show y s z
    bc_end 'c
    bc_clean
    bc_step
    bc_run

set_option pp.mvars false in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  · bcf_fresh 'e
    bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
      (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
    bcf_fresh 'a
    bcf_step with 'a 'a
    bcf_step
    bcf_end 'e
    bcf_step
    bcf_end 'a
    bcf_clean
    bcf_run
  · bcf_fresh 'c
    bcf_step with 'c 'c
    bcf_step
    bcf_end 'c
    bcf_clean
    bcf_step
    bcf_run
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_main : ∀ hwf : Fn.main.WellFormed decls, Fn.main.BorrowChecksF decls hwf := by
  bcf_function
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_end 'c
  bcf_clean
  bcf_step
  bcf_run
/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.KIn.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T10.KIn.frag_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_main

end BorrowCheck.BL.Corpus.Ledger.T10.KIn

crate BorrowCheck.BL.Corpus.Ledger.T10.KInNoMatch begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn f<'b>(r: &'b Opt) -> u32 {
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    p = &mut r;
    q = &p;
    match *r {
      Opt::A => {
        @out = 0u32;
        return;
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T10.KInNoMatch

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove
  'b ∉ (killSetB Γ⟨live 'a 'b 'e | frozen 'b⟩ ['e].toFinset).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e

end BorrowCheck.BL.Corpus.Ledger.T10.KInNoMatch
