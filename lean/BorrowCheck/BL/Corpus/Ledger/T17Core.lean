/- T17 group D: P-R1S (`core-r5.md` §6.4), P-R1S-D (`blocka-r3-attack.md` (2c): P-R1S with `end 'a` before the
   `match`), P-SHR2 (`blocka-r3.md` §5.4), P-B (`blocka-r3-attack.md` (5): the wrap by Subtype-SharedLoan-Right), ORi²ᴿ
   (`readnode-r6.md` §5.3, `r2 : &'w res … 'v …`), P-MID, P-INN (`readnode-r6-attack.md` (v)), S-3
   (`read-node-r4-attack.md` (ii)). BC accepts all eight (types printed). On the papers' routes the fragment stops at
   the `match` in each: the premise it adds to Eval-Match-Adt is false (`…Cond_false`; with it only the branches are
   left, pinned). P-R1S-D with `clean` before the `match` (`frag_borrowChecks_clean`) and P-B without the wrap
   (`frag_borrowChecks_nowrap`) are inside the fragment, closed. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T6Tac
import BorrowCheck.BL.Corpus.Ledger.T9Tac
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T14Tac
import BorrowCheck.BL.Corpus.Ledger.T17Tac

set_option linter.unusedTactic false

crate BorrowCheck.BL.Corpus.Ledger.T17.PR1S begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let r: &'r mut Opt;
    let z: &'c Opt;
    let s: &'a (Opt, Opt);

    r = &two_phase y.1;
    z = &y.0;
    s = &y;
    match y.1 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.PR1S

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; r : ⊥(&'r mut (Opt | Opt)) ; z : ⊥(&'c Opt) ; s : ⊥(&'a (Opt, Opt))
---
info: y : (Opt, ⌊'r res (Opt | Opt)'t Opt⌋) ; r : &'r res Opt 't Opt ; z : ⊥(&'c Opt) ; s : ⊥(&'a (Opt, Opt))
---
info: y : (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋) ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : ⊥(&'a (Opt, Opt))
---
info: y : ⌊'a
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt)'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : ⌊'a
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt::#0(u32))'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt,
  ⌊'r res (Opt |
    Opt::#0(u32))'t Opt⌋) ; r : &'r res Opt 't Opt ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : (Opt, ⌊'t mut Opt⌋) ; r : &'t mut (Opt | Opt) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : (Opt, Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : ⌊'a
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt::#1())'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt,
  ⌊'r res (Opt |
    Opt::#1())'t Opt⌋) ; r : &'r res Opt 't Opt ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : (Opt, ⌊'t mut Opt⌋) ; r : &'t mut (Opt | Opt) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : (Opt, Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y r z s
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y r z s
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show y r z s
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y r z s
  bc_step
  all_goals
    t9_show y r z s
    bc_end 'a 'c
    bc_clean
    t9_show y r z s
    bc_end 'r
    bc_clean
    t9_show y r z s
    bc_end 't
    bc_clean
    t9_show y r z s
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []), .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])])),
  ("z", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("r", .resBorrow (some (.free { name := "r" })) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []), .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨3, [.loan, .field 1, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PR1SCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 1]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 1]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PR1SCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pr1sCond_false : ¬ PR1SCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
  · simp [Env.shrTail, Env.lookup, afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
      cases hlp with
      | field hi h' => cases h'

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PR1S.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PR1S.pr1sCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pr1sCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.PR1S

namespace BorrowCheck.BL.Corpus.Ledger.T17.PR1SD

open BorrowCheck.BL.Corpus.Ledger.T17.PR1S (decls wellFormed' Ty.Opt Fn.main)

/--
info: y : (Opt, Opt) ; r : ⊥(&'r mut (Opt | Opt)) ; z : ⊥(&'c Opt) ; s : ⊥(&'a (Opt, Opt))
---
info: y : (Opt, ⌊'r res (Opt | Opt)'t Opt⌋) ; r : &'r res Opt 't Opt ; z : ⊥(&'c Opt) ; s : ⊥(&'a (Opt, Opt))
---
info: y : (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋) ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : ⊥(&'a (Opt, Opt))
---
info: y : ⌊'a
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt)'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : ⌊∅
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt)'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &∅ (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : ⌊∅
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt::#0(u32))'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &∅ (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt, Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : ⌊∅
  ((⌊'c (Opt)⌋,
    ⌊'r res (Opt |
      Opt::#1())'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &∅ (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt, Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y r z s
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y r z s
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show y r z s
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y r z s
  bc_end 'a
  t9_show y r z s
  bc_step
  all_goals
    t9_show y r z s
    bc_clean
    bc_end 'c
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y r z s
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("s", .shrBorrow none (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []), .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])])),
  ("z", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("r", .resBorrow (some (.free { name := "r" })) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])),
  ("y", .shrLoan none (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []), .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨3, [.loan, .field 1, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PR1SDCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 1]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 1]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PR1SDCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pr1sdCond_false : ¬ PR1SDCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
  · simp [Env.shrTail, Env.lookup, afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
      cases hlp with
      | field hi h' => cases h'

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T17 in
theorem frag_borrowChecks_clean : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'a
  bcf_clean
  bcf_step
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_end 'r
    bcf_clean
    bcf_end 't
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PR1SD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PR1SD.pr1sdCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pr1sdCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PR1SD.frag_borrowChecks_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_clean

end BorrowCheck.BL.Corpus.Ledger.T17.PR1SD

crate BorrowCheck.BL.Corpus.Ledger.T17.PSHR2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let x: (Opt,);
    let s2: &'b Opt;
    let s1: &'a (Opt,);

    x = (move o,);
    s2 = &x.0;
    s1 = &x;
    match x.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.PSHR2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: o : Opt ; x : ⊥((Opt,)) ; s2 : ⊥(&'b Opt) ; s1 : ⊥(&'a (Opt,))
---
info: o : ⊥(Opt) ; x : (Opt,) ; s2 : ⊥(&'b Opt) ; s1 : ⊥(&'a (Opt,))
---
info: o : ⊥(Opt) ; x : (⌊'b (Opt)⌋,) ; s2 : &'b Opt ; s1 : ⊥(&'a (Opt,))
---
info: o : ⊥(Opt) ; x : ⌊'a ((⌊'b (Opt)⌋,))⌋ ; s2 : &'b Opt ; s1 : &'a (⌊'b (Opt)⌋,)
---
info: o : ⊥(Opt) ; x : ⌊'a ((⌊'b (Opt::#0(u32))⌋,))⌋ ; s2 : &'b Opt ; s1 : &'a (⌊'b (Opt)⌋,)
---
info: o : ⊥(Opt) ; x : (Opt::#0(u32),) ; s2 : ⊥(&∅ Opt) ; s1 : ⊥(&∅ (⌊∅ (Opt)⌋,))
---
info: o : ⊥(Opt) ; x : ⌊'a ((⌊'b (Opt::#1())⌋,))⌋ ; s2 : &'b Opt ; s1 : &'a (⌊'b (Opt)⌋,)
---
info: o : ⊥(Opt) ; x : (Opt::#1(),) ; s2 : ⊥(&∅ Opt) ; s1 : ⊥(&∅ (⌊∅ (Opt)⌋,))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show o x s2 s1
  bc_step
  t9_show o x s2 s1
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show o x s2 s1
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  t9_show o x s2 s1
  bc_step
  all_goals
    t9_show o x s2 s1
    bc_end 'a 'b
    bc_clean
    t9_show o x s2 s1
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("s1", .shrBorrow (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])])),
  ("s2", .shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("x", .shrLoan (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])])),
  ("o", .bot (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }] []
  [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨2, [.loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PSHR2Cond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"x", [.tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"x", [.tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PSHR2Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pshr2Cond_false : ¬ PSHR2Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
  · simp [Env.shrTail, Env.lookup, afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      cases hτ <;> simp_all
      cases hlp with
      | field hi h' => cases h'

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PSHR2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PSHR2.pshr2Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pshr2Cond_false

end BorrowCheck.BL.Corpus.Ledger.T17.PSHR2

crate BorrowCheck.BL.Corpus.Ledger.T17.PB begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let r: &'n mut Opt;
    let y: (&'n mut Opt,);

    r = &mut o;
    y = (move r,);
    match *y.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.PB

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: o : Opt ; r : ⊥(&'n mut (Opt | Opt)) ; y : ⊥((&'n mut (Opt | Opt),))
---
info: o : ⌊'n mut Opt⌋ ; r : &'n mut (Opt | Opt) ; y : ⊥((&'n mut (Opt | Opt),))
---
info: o : ⌊'n mut Opt⌋ ; r : ⊥(&'n mut (Opt | Opt)) ; y : (&'n mut (Opt | Opt),)
---
info: o : ⌊'n mut Opt⌋ ; r : ⊥(&'n mut (Opt | Opt)) ; y : ⌊'a ((&'n mut (Opt | Opt),))⌋
---
info: o : ⌊'n mut Opt⌋ ; r : ⊥(&'n mut (Opt | Opt)) ; y : ⌊'a ((&'n mut (Opt | Opt::#0(u32)),))⌋
---
info: o : Opt ; r : ⊥(&'n mut (Opt | Opt)) ; y : (⊥(&∅ mut (Opt | Opt::#0(u32))),)
---
info: o : ⌊'n mut Opt⌋ ; r : ⊥(&'n mut (Opt | Opt)) ; y : ⌊'a ((&'n mut (Opt | Opt::#1()),))⌋
---
info: o : Opt ; r : ⊥(&'n mut (Opt | Opt)) ; y : (⊥(&∅ mut (Opt | Opt::#1())),)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show o r y
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show o r y
  bc_step
  t9_show o r y
  bc_fresh 'a
  t17_wrap y "a"
  t9_show o r y
  bc_step
  all_goals
    t9_show o r y
    bc_end 'a
    bc_clean
    bc_end 'n
    bc_clean
    t9_show o r y
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("y", .shrLoan (some (.free { name := "a" })) (.tuple [(.mutBorrow (some (.free { name := "n" })) (.adt "Opt" [] []) (.adt "Opt" [] []))])),
  ("r", .bot (.mutBorrow (some (.free { name := "n" })) (.adt "Opt" [] []) (.adt "Opt" [] []))),
  ("o", .mutLoan (some (.free { name := "n" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "n" }] []
  [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨0, [.loan, .field 0, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PBCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PBCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_step
  bcf_fresh 'a
  t17f_wrap y "a"
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pbCond_false : ¬ PBCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [.tupleField 0] ∧ P₂ = []) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
    rcases hP with ⟨rfl, rfl⟩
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
      cases hlp with
      | field hi h' => cases h'

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T17 in
theorem frag_borrowChecks_nowrap : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_step
  bcf_fresh 'a
  bcf_step
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'n
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PB.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PB.pbCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pbCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PB.frag_borrowChecks_nowrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_nowrap

end BorrowCheck.BL.Corpus.Ledger.T17.PB

crate BorrowCheck.BL.Corpus.Ledger.T17.ORi2R begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let n: &'n mut Opt;
    let r: &'r mut (Opt, Opt);
    let x: &'b (Opt, Opt);
    let r2: &'w mut &'b (Opt, Opt);
    let z: &'z &'b (Opt, Opt);
    let q: &'a &'z &'b (Opt, Opt);

    n = &mut y.0;
    r = &two_phase y;
    x = &y;
    r2 = &two_phase x;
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

namespace BorrowCheck.BL.Corpus.Ledger.T17.ORi2R

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  Opt) ; n : ⊥(&'n mut (Opt |
    Opt)) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt,
      Opt))) ; x : ⊥(&'b
    (Opt,
      Opt)) ; r2 : ⊥(&'w mut (&'b (Opt, Opt) |
    &'b (Opt, Opt))) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : (⌊'n mut Opt⌋,
  Opt) ; n : &'n mut (Opt |
  Opt) ; r : ⊥(&'r mut ((Opt, Opt) |
    (Opt,
      Opt))) ; x : ⊥(&'b
    (Opt,
      Opt)) ; r2 : ⊥(&'w mut (&'b (Opt, Opt) |
    &'b (Opt, Opt))) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'r res ((⌊'n mut Opt⌋, Opt) |
  (⌊'n mut Opt⌋,
    Opt))'t(⌊'n mut Opt⌋,
    Opt)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⊥(&'b
    (Opt,
      Opt)) ; r2 : ⊥(&'w mut (&'b (Opt, Opt) |
    &'b (Opt, Opt))) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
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
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋ ; r2 : ⊥(&'w mut (&'b (Opt, Opt) |
    &'b (Opt, Opt))) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊'r res ((⌊'n mut Opt⌋, Opt) |
    (⌊'n mut Opt⌋,
      Opt))'t(⌊'n mut Opt⌋,
      Opt)⌋)⌋ ; n : &'n mut (Opt |
  Opt) ; r : &'r res
  (⌊'n mut Opt⌋,
    Opt)'t(⌊'n mut Opt⌋,
    Opt) ; x : ⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
  &'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)'v&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋) ; z : ⊥(&'z &'b (Opt, Opt)) ; q : ⊥(&'a &'z &'b (Opt, Opt))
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
  (⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋⌋)⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋) ; z : &'z
  ⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋⌋ ; q : ⊥(&'a &'z &'b (Opt, Opt))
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
  (⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊'n mut Opt⌋, Opt) |
        (⌊'n mut Opt⌋,
          Opt))'t(⌊'n mut Opt⌋,
          Opt)⌋⌋)⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊'n mut Opt⌋, Opt) |
      (⌊'n mut Opt⌋,
        Opt))'t(⌊'n mut Opt⌋,
        Opt)⌋) ; z : ⌊'a
  (&'z
    ⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊'n mut Opt⌋, Opt) |
          (⌊'n mut Opt⌋,
            Opt))'t(⌊'n mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊'n mut Opt⌋, Opt) |
          (⌊'n mut Opt⌋,
            Opt))'t(⌊'n mut Opt⌋,
            Opt)⌋⌋)⌋ ; q : &'a
  &'z
    ⌊'w res (&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊'n mut Opt⌋, Opt) |
          (⌊'n mut Opt⌋,
            Opt))'t(⌊'n mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊'n mut Opt⌋, Opt) | (⌊'n mut Opt⌋, Opt))'t(⌊'n mut Opt⌋, Opt)⌋⌋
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
  (⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋⌋)⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⌊'a
  (&'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋⌋)⌋ ; q : &'a
  &'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋⌋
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
  (⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋⌋)⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⌊'a
  (&'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt::#0(u32)⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋⌋)⌋ ; q : &'a
  &'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋⌋
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; r2 : ⊥(&∅ mut (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; z : ⊥(&∅
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt::#0(u32)⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋⌋) ; q : ⊥(&∅
    &∅
      ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
        &'b
          ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
            (⌊∅ mut Opt⌋,
              Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋⌋)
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
  (⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)'v&'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋⌋)⌋ ; r2 : &'w res
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)'v(&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; z : ⌊'a
  (&'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt::#1()⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋⌋)⌋ ; q : &'a
  &'z
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋⌋
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; r2 : ⊥(&∅ mut (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
    &'b
      ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
        (⌊∅ mut Opt⌋,
          Opt))'t(⌊∅ mut Opt⌋,
          Opt)⌋)) ; z : ⊥(&∅
    ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
      &'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt::#1()⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋)'v&'b
        ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
          (⌊∅ mut Opt⌋,
            Opt))'t(⌊∅ mut Opt⌋,
            Opt)⌋⌋) ; q : ⊥(&∅
    &∅
      ⌊'w res (&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ |
        &'b
          ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
            (⌊∅ mut Opt⌋,
              Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)'v&'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n r x r2 z q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n r x r2 z q
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show y n r x r2 z q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨6, []⟩)
  t9_show y n r x r2 z q
  bc_fresh 'w
  bc_fresh 'v
  bc_constraint 'w 'v
  bc_step with 'w 'v
  t9_show y n r x r2 z q
  bc_fresh 'z
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "z" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "z" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show y n r x r2 z q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n r x r2 z q
  bc_end 'n
  t9_show y n r x r2 z q
  bc_step
  all_goals
    t9_show y n r x r2 z q
    bc_end 'a 'z
    bc_clean
    bc_end 'w
    bc_clean
    bc_end 'v
    bc_clean
    bc_end 'b
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y n r x r2 z q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Tup : Ty := (.tuple [.mutLoan none (.adt "Opt" [] []), .adt "Opt" [] []])

open BorrowCheck.BC in
abbrev R : Ty := (.resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup)

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "z" })) (.resLoan (some (.free { name := "w" })) (.shrBorrow (some (.free { name := "b" })) R) (.shrBorrow (some (.free { name := "b" })) R) (some (.free { name := "v" })) (.shrBorrow (some (.free { name := "b" })) R)))),
  ("z", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "z" })) (.resLoan (some (.free { name := "w" })) (.shrBorrow (some (.free { name := "b" })) R) (.shrBorrow (some (.free { name := "b" })) R) (some (.free { name := "v" })) (.shrBorrow (some (.free { name := "b" })) R)))),
  ("r2", .resBorrow (some (.free { name := "w" })) (.shrBorrow (some (.free { name := "b" })) R) (some (.free { name := "v" })) (.shrBorrow (some (.free { name := "b" })) R)),
  ("x", .shrLoan (some (.free { name := "z" })) (.resLoan (some (.free { name := "w" })) (.shrBorrow (some (.free { name := "b" })) R) (.shrBorrow (some (.free { name := "b" })) R) (some (.free { name := "v" })) (.shrBorrow (some (.free { name := "b" })) R))),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "b" })) R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "r" }, { name := "t" }, { name := "v" }, { name := "w" }, { name := "z" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }, { shorter := { name := "w" }, longer := { name := "v" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨1, [.loan, .deref, .loan, .deref, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev ORi2RCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"z", [.deref, .deref, .tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"z", [.deref, .deref, .tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : ORi2RCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨6, []⟩)
  bcf_fresh 'w
  bcf_fresh 'v
  bcf_constraint 'w 'v
  bcf_step with 'w 'v
  bcf_fresh 'z
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "z" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "z" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem ori2rCond_false : ¬ ORi2RCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [] ∧ P₂ = [.deref, .tupleField 0]) ∨ (P₁ = [.deref] ∧ P₂ = [.tupleField 0]) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORi2R.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORi2R.ori2rCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ori2rCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.ORi2R

crate BorrowCheck.BL.Corpus.Ledger.T17.PMID begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let c: &'c Opt;
    let y: (&'c Opt, u32);
    let w: &'e &'c Opt;
    let q: &'a (&'c Opt, u32);

    c = &z;
    y = (copy c, 0u32);
    w = &y.0;
    q = &y;
    match *y.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.PMID

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : Opt ; c : ⊥(&'c Opt) ; y : ⊥((&'c Opt, u32)) ; w : ⊥(&'e &'c Opt) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⊥((&'c Opt, u32)) ; w : ⊥(&'e &'c Opt) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : (&'c Opt, u32) ; w : ⊥(&'e &'c Opt) ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : (⌊'e (&'c Opt)⌋, u32) ; w : &'e &'c Opt ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : (⌊∅ (&'c Opt)⌋, u32) ; w : &∅ &'c Opt ; q : ⊥(&'a (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'a ((⌊∅ (&'c Opt)⌋, u32))⌋ ; w : &∅ &'c Opt ; q : &'a (⌊∅ (&'c Opt)⌋, u32)
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'a ((⌊∅ (&'c Opt::#0(u32))⌋, u32))⌋ ; w : &∅ &'c Opt ; q : &'a (⌊∅ (&'c Opt)⌋, u32)
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt::#0(u32)), u32) ; w : ⊥(&∅ &'c Opt) ; q : ⊥(&∅ (⌊∅ (&'c Opt)⌋, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'a ((⌊∅ (&'c Opt::#1())⌋, u32))⌋ ; w : &∅ &'c Opt ; q : &'a (⌊∅ (&'c Opt)⌋, u32)
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt::#1()), u32) ; w : ⊥(&∅ &'c Opt) ; q : ⊥(&∅ (⌊∅ (&'c Opt)⌋, u32))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show z c y w q
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show z c y w q
  bc_step
  t9_show z c y w q
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show z c y w q
  bc_end 'e
  t9_show z c y w q
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  t9_show z c y w q
  bc_step
  all_goals
    t9_show z c y w q
    bc_end 'a
    bc_clean
    bc_end 'c
    bc_clean
    t9_show z c y w q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.tuple [.shrLoan none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])), (.lit (.int .u32))])),
  ("w", .shrBorrow none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))),
  ("y", .shrLoan (some (.free { name := "a" })) (.tuple [.shrLoan none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])), (.lit (.int .u32))])),
  ("c", (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }] []
  [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨2, [.loan, .field 0, .loan, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PMIDCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PMIDCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_end 'e
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pmidCond_false : ¬ PMIDCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [.tupleField 0] ∧ P₂ = []) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
    rcases hP with ⟨rfl, rfl⟩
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
      cases hlp with
      | field hi h' => cases h'

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PMID.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PMID.pmidCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pmidCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.PMID

crate BorrowCheck.BL.Corpus.Ledger.T17.PINN begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let c: &'c Opt;
    let y: (&'c Opt, u32);
    let w: &'e &'c Opt;
    let x: &'b (&'c Opt, u32);
    let q: &'a &'b (&'c Opt, u32);

    c = &z;
    y = (copy c, 0u32);
    w = &y.0;
    x = &y;
    q = &x;
    match *(*x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.PINN

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : Opt ; c : ⊥(&'c
    Opt) ; y : ⊥((&'c Opt, u32)) ; w : ⊥(&'e &'c Opt) ; x : ⊥(&'b (&'c Opt, u32)) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⊥((&'c Opt, u32)) ; w : ⊥(&'e &'c Opt) ; x : ⊥(&'b (&'c Opt, u32)) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (&'c Opt, u32) ; w : ⊥(&'e &'c Opt) ; x : ⊥(&'b (&'c Opt, u32)) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (⌊'e (&'c Opt)⌋, u32) ; w : &'e &'c Opt ; x : ⊥(&'b (&'c Opt, u32)) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : (⌊∅ (&'c Opt)⌋, u32) ; w : &∅ &'c Opt ; x : ⊥(&'b (&'c Opt, u32)) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'b ((⌊∅ (&'c Opt)⌋, u32))⌋ ; w : &∅ &'c Opt ; x : &'b (⌊∅ (&'c Opt)⌋, u32) ; q : ⊥(&'a &'b (&'c Opt, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'b
  ((⌊∅ (&'c Opt)⌋, u32))⌋ ; w : &∅ &'c Opt ; x : ⌊'a (&'b (⌊∅ (&'c Opt)⌋, u32))⌋ ; q : &'a &'b (⌊∅ (&'c Opt)⌋, u32)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'b
  ((⌊∅ (&'c Opt)⌋,
    u32))⌋ ; w : &∅ &'c Opt ; x : ⌊'a (&'b (⌊∅ (&'c Opt::#0(u32))⌋, u32))⌋ ; q : &'a &'b (⌊∅ (&'c Opt)⌋, u32)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; w : ⊥(&∅ &'c Opt) ; x : ⊥(&∅ (⌊∅ (&'c Opt::#0(u32))⌋, u32)) ; q : ⊥(&∅ &∅ (⌊∅ (&'c Opt)⌋, u32))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'b
  ((⌊∅ (&'c Opt)⌋,
    u32))⌋ ; w : &∅ &'c Opt ; x : ⌊'a (&'b (⌊∅ (&'c Opt::#1())⌋, u32))⌋ ; q : &'a &'b (⌊∅ (&'c Opt)⌋, u32)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; w : ⊥(&∅ &'c Opt) ; x : ⊥(&∅ (⌊∅ (&'c Opt::#1())⌋, u32)) ; q : ⊥(&∅ &∅ (⌊∅ (&'c Opt)⌋, u32))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show z c y w x q
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show z c y w x q
  bc_step
  t9_show z c y w x q
  bc_fresh 'e
  bc_step with 'e 'e
  t9_show z c y w x q
  bc_end 'e
  t9_show z c y w x q
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  t9_show z c y w x q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show z c y w x q
  bc_step
  all_goals
    t9_show z c y w x q
    bc_end 'a 'b
    bc_clean
    bc_end 'c
    bc_clean
    t9_show z c y w x q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.tuple [.shrLoan none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])), (.lit (.int .u32))]))),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.tuple [.shrLoan none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])), (.lit (.int .u32))]))),
  ("w", .shrBorrow none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))),
  ("y", .shrLoan (some (.free { name := "b" })) (.tuple [.shrLoan none (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])), (.lit (.int .u32))])),
  ("c", (.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []))),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }] []
  [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨1, [.loan, .deref, .field 0, .loan, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PINNCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"x", [.deref, .tupleField 0, .deref]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"x", [.deref, .tupleField 0, .deref]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : PINNCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_end 'e
  bcf_fresh 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pinnCond_false : ¬ PINNCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [] ∧ P₂ = [.tupleField 0, .deref]) ∨ (P₁ = [.deref, .tupleField 0] ∧ P₂ = []) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PINN.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PINN.pinnCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pinnCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.PINN

crate BorrowCheck.BL.Corpus.Ledger.T17.S3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, u32)) -> u32 {
    let n: &'n mut Opt;
    let z: &'c (Opt, u32);
    let x: &'b &'c (Opt, u32);
    let q: &'a &'b &'c (Opt, u32);

    n = &mut y.0;
    z = &y;
    x = &z;
    q = &x;
    match (* *x).0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T17.S3

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  u32) ; n : ⊥(&'n mut (Opt | Opt)) ; z : ⊥(&'c (Opt, u32)) ; x : ⊥(&'b &'c (Opt, u32)) ; q : ⊥(&'a &'b &'c (Opt, u32))
---
info: y : (⌊'n mut Opt⌋,
  u32) ; n : &'n mut (Opt | Opt) ; z : ⊥(&'c (Opt, u32)) ; x : ⊥(&'b &'c (Opt, u32)) ; q : ⊥(&'a &'b &'c (Opt, u32))
---
info: y : ⌊'c
  ((⌊'n mut Opt⌋,
    u32))⌋ ; n : &'n mut (Opt |
  Opt) ; z : &'c (⌊'n mut Opt⌋, u32) ; x : ⊥(&'b &'c (Opt, u32)) ; q : ⊥(&'a &'b &'c (Opt, u32))
---
info: y : ⌊'c
  ((⌊'n mut Opt⌋,
    u32))⌋ ; n : &'n mut (Opt |
  Opt) ; z : ⌊'b (&'c (⌊'n mut Opt⌋, u32))⌋ ; x : &'b &'c (⌊'n mut Opt⌋, u32) ; q : ⊥(&'a &'b &'c (Opt, u32))
---
info: y : ⌊'c
  ((⌊'n mut Opt⌋,
    u32))⌋ ; n : &'n mut (Opt |
  Opt) ; z : ⌊'b
  (&'c (⌊'n mut Opt⌋, u32))⌋ ; x : ⌊'a (&'b &'c (⌊'n mut Opt⌋, u32))⌋ ; q : &'a &'b &'c (⌊'n mut Opt⌋, u32)
---
info: y : ⌊'c
  ((⌊∅ mut Opt⌋,
    u32))⌋ ; n : &∅ mut (Opt |
  Opt) ; z : ⌊'b (&'c (⌊∅ mut Opt⌋, u32))⌋ ; x : ⌊'a (&'b &'c (⌊∅ mut Opt⌋, u32))⌋ ; q : &'a &'b &'c (⌊∅ mut Opt⌋, u32)
---
info: y : ⌊'c
  ((⌊∅ mut Opt⌋,
    u32))⌋ ; n : &∅ mut (Opt |
  Opt) ; z : ⌊'b
  (&'c (⌊∅ mut Opt⌋, u32))⌋ ; x : ⌊'a (&'b &'c (⌊∅ mut Opt::#0(u32)⌋, u32))⌋ ; q : &'a &'b &'c (⌊∅ mut Opt⌋, u32)
---
info: y : (Opt,
  u32) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; z : ⊥(&∅ (⌊∅ mut Opt⌋, u32)) ; x : ⊥(&∅ &∅ (⌊∅ mut Opt::#0(u32)⌋, u32)) ; q : ⊥(&∅ &∅ &∅ (⌊∅ mut Opt⌋, u32))
---
info: y : ⌊'c
  ((⌊∅ mut Opt⌋,
    u32))⌋ ; n : &∅ mut (Opt |
  Opt) ; z : ⌊'b
  (&'c (⌊∅ mut Opt⌋, u32))⌋ ; x : ⌊'a (&'b &'c (⌊∅ mut Opt::#1()⌋, u32))⌋ ; q : &'a &'b &'c (⌊∅ mut Opt⌋, u32)
---
info: y : (Opt,
  u32) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; z : ⊥(&∅ (⌊∅ mut Opt⌋, u32)) ; x : ⊥(&∅ &∅ (⌊∅ mut Opt::#1()⌋, u32)) ; q : ⊥(&∅ &∅ &∅ (⌊∅ mut Opt⌋, u32))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y n z x q
  bc_fresh 'n
  bc_step with 'n 'n
  t9_show y n z x q
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  t9_show y n z x q
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y n z x q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y n z x q
  bc_end 'n
  t9_show y n z x q
  bc_step
  all_goals
    t9_show y n z x q
    bc_end 'a 'b 'c
    bc_clean
    t9_show y n z x q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.shrBorrow (some (.free { name := "c" })) (.tuple [.mutLoan none (.adt "Opt" [] []), (.lit (.int .u32))])))),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.shrBorrow (some (.free { name := "c" })) (.tuple [.mutLoan none (.adt "Opt" [] []), (.lit (.int .u32))])))),
  ("z", .shrLoan (some (.free { name := "b" })) (.shrBorrow (some (.free { name := "c" })) (.tuple [.mutLoan none (.adt "Opt" [] []), (.lit (.int .u32))]))),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "c" })) (.tuple [.mutLoan none (.adt "Opt" [] []), (.lit (.int .u32))])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }] []
  [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨1, [.loan, .deref, .deref, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev S3Cond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"x", [.deref, .deref, .tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"x", [.deref, .deref, .tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : S3Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'c
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'n
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem s3Cond_false : ¬ S3Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : (P₁ = [] ∧ P₂ = [.deref, .tupleField 0]) ∨ (P₁ = [.deref] ∧ P₂ = [.tupleField 0]) := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.S3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.S3.s3Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms s3Cond_false

end BorrowCheck.BL.Corpus.Ledger.T17.S3
