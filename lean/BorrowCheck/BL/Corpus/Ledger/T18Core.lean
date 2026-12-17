/- T18 group A, core: P-STALE (`readnode-r9.md` §6.6), ORi-2M (§6.12), P-PROM (§6.13), P-R1S′ (`core-r7.md` §6.4),
   P-KREF and its box variant (`core-r7.md` §6.6). BC accepts all six (types printed). P-PROM (the strip of the dead
   shared loan by Subtype-SharedLoan-Dead-Left, `t18_strip`, as the text) and the box variant are inside the fragment,
   whole, closed; P-PROM's two `match`es need hand witnesses (`MatchOwnOk`, then `MatchShrOk`). The others stop:
   P-STALE at `z = &y.0` (Fresh into the live `⌊'b⌋`, `staleFreshCond_false`) and, on BC's Loan route, at the `match`
   (`staleCond_false`); ORi-2M at its first `match` (`ori2mCond_false`); P-R1S′ and P-KREF at the `match`
   (`pr1spCond_false`, `pkrefCond_false`). -/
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

crate BorrowCheck.BL.Corpus.Ledger.T18.PStale begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let x: &'b (Opt, Opt);
    let z: &'c Opt;
    let q: &'a &'b (Opt, Opt);

    x = &y;
    z = &y.0;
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

namespace BorrowCheck.BL.Corpus.Ledger.T18.PStale

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt, Opt) ; x : ⊥(&'b (Opt, Opt)) ; z : ⊥(&'c Opt) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; z : ⊥(&'c Opt) ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b ((⌊'c (Opt)⌋, Opt))⌋ ; x : &'b (Opt, Opt) ; z : &'c Opt ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b ((⌊'c (Opt)⌋, Opt))⌋ ; x : ⌊'a (&'b (Opt, Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
---
info: y : ⌊'b ((⌊'c (Opt)⌋, Opt))⌋ ; x : ⌊'a (&'b (Opt::#0(u32), Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt::#0(u32), Opt)) ; z : ⊥(&∅ Opt) ; q : ⊥(&∅ &'b (Opt, Opt))
---
info: y : ⌊'b ((⌊'c (Opt)⌋, Opt))⌋ ; x : ⌊'a (&'b (Opt::#1(), Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
---
info: y : (Opt, Opt) ; x : ⊥(&∅ (Opt::#1(), Opt)) ; z : ⊥(&∅ Opt) ; q : ⊥(&∅ &'b (Opt, Opt))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y x z q
  bc_fresh 'b
  bc_step with 'b 'b
  t9_show y x z q
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, [.loan, .field 0]⟩)
  t9_show y x z q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y x z q
  bc_step
  all_goals
    t9_show y x z q
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_end 'c
    bc_clean
    t9_show y x z q
    bc_step
    bc_run

/--
info: y : ⌊'b ((Opt, Opt))⌋ ; x : &'b (Opt, Opt) ; z : &'c Opt ; q : ⊥(&'a &'b (Opt, Opt))
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'a (&'b (Opt, Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'a (&'b (Opt::#0(u32), Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
---
info: y : ⌊'b ((Opt, Opt))⌋ ; x : ⌊'a (&'b (Opt::#1(), Opt))⌋ ; z : &'c Opt ; q : &'a &'b (Opt, Opt)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_loan : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'c
  bc_constraint 'c 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"y", []⟩) (P := [.tupleField 0])
  t9_show y x z q
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y x z q
  bc_step
  all_goals
    t9_show y x z q
    bc_end 'a
    bc_clean
    bc_end 'b 'c
    bc_clean
    bc_step
    bc_run

/--
error: bcf_step: no borrow rule applies with these lifetimes:
  EvalRvF.mutBorrow✝ (α✝ := ({ name✝ := "c" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "c" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "y", projs := [(.field✝ 0 : Proj✝)] }) = &mut ?_
  EvalRvF.shrBorrowFresh✝ (α✝ := ({ name✝ := "c" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "c" } : Lifetime✝)): bc_solve: cannot prove
    BC.Capa.noDerefShr ≠ BC.Capa.noDerefShr
  EvalRvF.shrBorrowBorrow✝ (α✝ := ({ name✝ := "c" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "c" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "y", projs := [(.field✝ 0 : Proj✝)] }) = &?_ ++ (.deref : Proj) :: ?_
  EvalRvF.shrBorrowLoan✝ (α✝ := ({ name✝ := "c" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "c" } : Lifetime✝)): bc_solve: cannot prove the equality
    ⌊'c (?_)⌋ = Opt
  EvalRvF.resBorrow✝ (α✝ := ({ name✝ := "c" } : Lifetime✝)) (β✝ :=
    ({ name✝ := "c" } : Lifetime✝)): bc_solve: cannot prove the equality
    (&{ var := "y", projs := [(.field✝ 0 : Proj✝)] }) = &res ?_
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
example : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_step with 'c 'c

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" }))
    (.tuple [.adt "Opt" [] [], .adt "Opt" [] []]))),
  ("z", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" }))
    (.tuple [.adt "Opt" [] [], .adt "Opt" [] []]))),
  ("y", .shrLoan (some (.free { name := "b" })) (.tuple [.adt "Opt" [] [], .adt "Opt" [] []])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }] []
  [{ shorter := { name := "c" }, longer := { name := "b" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨2, [.loan, .deref, .field 0]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev StaleCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : StaleCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'c
  bcf_constraint 'c 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowLoan (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (p := ⟨"y", []⟩) (P := [.tupleField 0])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem staleCond_false : ¬ StaleCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · obtain ⟨rfl, rfl⟩ : P₁ = [] ∧ P₂ = [.tupleField 0] := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PStale.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PStale.borrowChecks_loan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_loan

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PStale.staleCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms staleCond_false

end BorrowCheck.BL.Corpus.Ledger.T18.PStale

crate BorrowCheck.BL.Corpus.Ledger.T18.ORi2M begin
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
        match (*x).1 {
          Opt::A => {
          },
          Opt::B => {
          },
        }
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.ORi2M

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#0(u32)))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : (Opt,
  Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#0(u32)))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : (Opt,
  Opt) ; x : ⊥(&∅
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt::#1()))'t(⌊∅ mut Opt⌋,
        Opt)⌋) ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; x : ⌊'a
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋,
        Opt)⌋)⌋ ; q : &'a &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'n
  bc_step with 'n 'n
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  bc_fresh 'b
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'n
  t9_show y x q
  bc_step
  · t9_show y x q
    bc_step
    all_goals
      t9_show y x q
      bc_end 'a
      bc_clean
      bc_end 'b
      bc_clean
      bc_end 'r
      bc_clean
      bc_end 't
      bc_clean
      t9_show y x q
      bc_step
      bc_run
  · t9_show y x q
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), .adt "Opt" [] []]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) R)),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) R)),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "b" })) R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨1, [.loan, .deref, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev ORi2MCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : ORi2MCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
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

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem ori2mCond_false : ¬ ORi2MCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · obtain ⟨rfl, rfl⟩ : P₁ = [] ∧ P₂ = [.tupleField 0] := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T18.ORi2M.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.ORi2M.ori2mCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ori2mCond_false

end BorrowCheck.BL.Corpus.Ledger.T18.ORi2M

crate BorrowCheck.BL.Corpus.Ledger.T18.PProm begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: (Opt, Opt)) -> u32 {
    let m: &'m mut Opt;
    let q: &'a (Opt, Opt);
    let n: &'n mut (Opt, Opt);
    let x: &'b (Opt, Opt);

    m = &mut y.1;
    q = &y;
    match y.1 {
      Opt::A => {
        n = &mut y;
        x = &y;
        match (*x).0 {
          Opt::A => {
          },
          Opt::B => {
          },
        }
      },
      Opt::B => {
        n = &mut y;
        x = &y;
        match (*x).0 {
          Opt::A => {
          },
          Opt::B => {
          },
        }
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PProm

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: y : (Opt,
  Opt) ; m : ⊥(&'m mut (Opt |
    Opt)) ; q : ⊥(&'a (Opt, Opt)) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : (Opt,
  ⌊'m mut
    Opt⌋) ; m : &'m mut (Opt |
  Opt) ; q : ⊥(&'a (Opt, Opt)) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : (Opt,
  ⌊∅ mut
    Opt⌋) ; m : &∅ mut (Opt |
  Opt) ; q : ⊥(&'a (Opt, Opt)) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'a
  ((Opt,
    ⌊∅ mut
      Opt⌋))⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &'a (Opt, ⌊∅ mut Opt⌋) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'a
  ((Opt,
    ⌊∅ mut
      Opt::#0(u32)⌋))⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &'a (Opt, ⌊∅ mut Opt⌋) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : (Opt,
  ⌊∅ mut
    Opt::#0(u32)⌋) ; m : &∅ mut (Opt |
  Opt) ; q : &∅ (Opt, ⌊∅ mut Opt⌋) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'n mut
  (Opt,
    ⌊∅ mut
      Opt::#0(u32)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt, ⌊∅ mut Opt⌋) ; n : &'n mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) | (Opt, ⌊∅ mut Opt::#0(u32)⌋)) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊∅ mut
  (Opt,
    ⌊∅ mut
      Opt::#0(u32)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt, ⌊∅ mut Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) | (Opt, ⌊∅ mut Opt::#0(u32)⌋)) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#0(u32)⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) |
  (Opt, ⌊∅ mut Opt::#0(u32)⌋)) ; x : &'b ⌊∅ mut (Opt, ⌊∅ mut Opt::#0(u32)⌋)⌋
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#0(u32)⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) |
  (Opt, ⌊∅ mut Opt::#0(u32)⌋)) ; x : &'b ⌊∅ mut (Opt::#0(u32), ⌊∅ mut Opt::#0(u32)⌋)⌋
---
info: y : (Opt,
  Opt::#0(u32)) ; m : ⊥(&∅ mut (Opt |
    Opt)) ; q : ⊥(&∅
    (Opt,
      ⌊∅ mut
        Opt⌋)) ; n : ⊥(&∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) |
    (Opt, ⌊∅ mut Opt::#0(u32)⌋))) ; x : ⊥(&∅ ⌊∅ mut (Opt::#0(u32), ⌊∅ mut Opt::#0(u32)⌋)⌋)
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#0(u32)⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) |
  (Opt, ⌊∅ mut Opt::#0(u32)⌋)) ; x : &'b ⌊∅ mut (Opt::#1(), ⌊∅ mut Opt::#0(u32)⌋)⌋
---
info: y : (Opt,
  Opt::#0(u32)) ; m : ⊥(&∅ mut (Opt |
    Opt)) ; q : ⊥(&∅
    (Opt,
      ⌊∅ mut
        Opt⌋)) ; n : ⊥(&∅ mut ((Opt, ⌊∅ mut Opt::#0(u32)⌋) |
    (Opt, ⌊∅ mut Opt::#0(u32)⌋))) ; x : ⊥(&∅ ⌊∅ mut (Opt::#1(), ⌊∅ mut Opt::#0(u32)⌋)⌋)
---
info: y : ⌊'a
  ((Opt,
    ⌊∅ mut
      Opt::#1()⌋))⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &'a (Opt, ⌊∅ mut Opt⌋) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : (Opt,
  ⌊∅ mut
    Opt::#1()⌋) ; m : &∅ mut (Opt |
  Opt) ; q : &∅ (Opt, ⌊∅ mut Opt⌋) ; n : ⊥(&'n mut ((Opt, Opt) | (Opt, Opt))) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'n mut
  (Opt,
    ⌊∅ mut
      Opt::#1()⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt, ⌊∅ mut Opt⌋) ; n : &'n mut ((Opt, ⌊∅ mut Opt::#1()⌋) | (Opt, ⌊∅ mut Opt::#1()⌋)) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊∅ mut
  (Opt,
    ⌊∅ mut
      Opt::#1()⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt, ⌊∅ mut Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) | (Opt, ⌊∅ mut Opt::#1()⌋)) ; x : ⊥(&'b (Opt, Opt))
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#1()⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) |
  (Opt, ⌊∅ mut Opt::#1()⌋)) ; x : &'b ⌊∅ mut (Opt, ⌊∅ mut Opt::#1()⌋)⌋
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#1()⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) |
  (Opt, ⌊∅ mut Opt::#1()⌋)) ; x : &'b ⌊∅ mut (Opt::#0(u32), ⌊∅ mut Opt::#1()⌋)⌋
---
info: y : (Opt,
  Opt::#1()) ; m : ⊥(&∅ mut (Opt |
    Opt)) ; q : ⊥(&∅
    (Opt,
      ⌊∅ mut
        Opt⌋)) ; n : ⊥(&∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) |
    (Opt, ⌊∅ mut Opt::#1()⌋))) ; x : ⊥(&∅ ⌊∅ mut (Opt::#0(u32), ⌊∅ mut Opt::#1()⌋)⌋)
---
info: y : ⌊'b
  (⌊∅ mut
    (Opt,
      ⌊∅ mut
        Opt::#1()⌋)⌋)⌋ ; m : &∅ mut (Opt |
  Opt) ; q : &∅
  (Opt,
    ⌊∅ mut
      Opt⌋) ; n : &∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) |
  (Opt, ⌊∅ mut Opt::#1()⌋)) ; x : &'b ⌊∅ mut (Opt::#1(), ⌊∅ mut Opt::#1()⌋)⌋
---
info: y : (Opt,
  Opt::#1()) ; m : ⊥(&∅ mut (Opt |
    Opt)) ; q : ⊥(&∅
    (Opt,
      ⌊∅ mut
        Opt⌋)) ; n : ⊥(&∅ mut ((Opt, ⌊∅ mut Opt::#1()⌋) |
    (Opt, ⌊∅ mut Opt::#1()⌋))) ; x : ⊥(&∅ ⌊∅ mut (Opt::#1(), ⌊∅ mut Opt::#1()⌋)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T18 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show y m q n x
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show y m q n x
  bc_end 'm
  t9_show y m q n x
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show y m q n x
  bc_step
  all_goals
    t9_show y m q n x
    bc_end 'a
    t18_strip y
    t9_show y m q n x
    bc_fresh 'n
    bc_step with 'n 'n
    t9_show y m q n x
    bc_end 'n
    t9_show y m q n x
    bc_fresh 'b
    bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
      (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
    t9_show y m q n x
    bc_step
    all_goals
      t9_show y m q n x
      bc_end 'b
      bc_clean
      t9_show y m q n x
      bc_step
      bc_run

#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T18 in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  all_goals
    bcf_end 'a
    t18f_strip y
    bcf_fresh 'n
    bcf_step with 'n 'n
    bcf_end 'n
    bcf_fresh 'b
    bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
      (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨4, []⟩)
    bcft_match
  all_goals
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PProm.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PProm.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.PProm

crate BorrowCheck.BL.Corpus.Ledger.T18.PR1Sp begin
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
    match y.0 {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PR1Sp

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
  ((⌊'c (Opt::#0(u32))⌋,
    ⌊'r res (Opt |
      Opt)'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt::#0(u32), Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
---
info: y : ⌊'a
  ((⌊'c (Opt::#1())⌋,
    ⌊'r res (Opt |
      Opt)'t Opt⌋))⌋ ; r : &'r res Opt 't Opt ; z : &'c Opt ; s : &'a (⌊'c (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋)
---
info: y : (Opt::#1(), Opt) ; r : ⊥(&∅ mut (Opt | Opt)) ; z : ⊥(&∅ Opt) ; s : ⊥(&∅ (⌊∅ (Opt)⌋, ⌊'r res (Opt | Opt)'t Opt⌋))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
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
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y r z s
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []),
    .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" }))
      (.adt "Opt" [] [])])),
  ("z", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("r", .resBorrow (some (.free { name := "r" })) (.adt "Opt" [] []) (some (.free { name := "t" })) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "a" })) (.tuple [.shrLoan (some (.free { name := "c" })) (.adt "Opt" [] []),
    .resLoan (some (.free { name := "r" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "t" }))
      (.adt "Opt" [] [])])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨3, [.loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PR1SpCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : PR1SpCond) : decls.FragChecks := by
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
theorem pr1spCond_false : ¬ PR1SpCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PR1Sp.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PR1Sp.pr1spCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pr1spCond_false

end BorrowCheck.BL.Corpus.Ledger.T18.PR1Sp

crate BorrowCheck.BL.Corpus.Ledger.T18.PKref begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let m: &'m mut Opt;
    let s: &'a &'m mut Opt;

    m = &mut o;
    s = &m;
    match *m {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PKref

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: o : Opt ; m : ⊥(&'m mut (Opt | Opt)) ; s : ⊥(&'a &'m mut (Opt | Opt))
---
info: o : ⌊'m mut Opt⌋ ; m : &'m mut (Opt | Opt) ; s : ⊥(&'a &'m mut (Opt | Opt))
---
info: o : ⌊'m mut Opt⌋ ; m : ⌊'a (&'m mut (Opt | Opt))⌋ ; s : &'a &'m mut (Opt | Opt)
---
info: o : ⌊'m mut Opt⌋ ; m : ⌊'a (&'m mut (Opt | Opt::#0(u32)))⌋ ; s : &'a &'m mut (Opt | Opt)
---
info: o : Opt ; m : ⊥(&∅ mut (Opt | Opt::#0(u32))) ; s : ⊥(&∅ &'m mut (Opt | Opt))
---
info: o : ⌊'m mut Opt⌋ ; m : ⌊'a (&'m mut (Opt | Opt::#1()))⌋ ; s : &'a &'m mut (Opt | Opt)
---
info: o : Opt ; m : ⊥(&∅ mut (Opt | Opt::#1())) ; s : ⊥(&∅ &'m mut (Opt | Opt))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show o m s
  bc_fresh 'm
  bc_step with 'm 'm
  t9_show o m s
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show o m s
  bc_step
  all_goals
    t9_show o m s
    bc_end 'a
    bc_clean
    bc_end 'm
    bc_clean
    t9_show o m s
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γm : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "m" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ωm : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "m" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("m", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "m" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("o", .mutLoan (some (.free { name := "m" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PKrefCond : Prop :=
  Env.NoShrAt Ωm ⟨1, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γm Ωm ⟨"m", [.deref]⟩ ⟨1, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γm Ωm ⟨"m", [.deref]⟩ ⟨1, [.loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : PKrefCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem pkrefCond_false : ¬ PKrefCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · rcases P₁ with _ | ⟨x, P₁⟩
    · cases hok with
      | base he hπ' hpos hlk hτ =>
        simp at he; obtain ⟨rfl, rfl⟩ := he
        simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
        subst hpos
        simp at hlk
        subst hlk
        cases hτ <;> simp_all
    · simp at hp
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
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKref.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKref.pkrefCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pkrefCond_false

end BorrowCheck.BL.Corpus.Ledger.T18.PKref

crate BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let b: Box<Opt>;
    let s: &'a Box<Opt>;

    b = Box::new(move o);
    s = &b;
    match *b {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: o : Opt ; b : ⊥(Box (Opt)) ; s : ⊥(&'a Box (Opt))
---
info: o : ⊥(Opt) ; b : Box (Opt) ; s : ⊥(&'a Box (Opt))
---
info: o : ⊥(Opt) ; b : ⌊'a (Box (Opt))⌋ ; s : &'a Box (Opt)
---
info: o : ⊥(Opt) ; b : ⌊'a (Box (Opt::#0(u32)))⌋ ; s : &'a Box (Opt)
---
info: o : ⊥(Opt) ; b : Box (Opt::#0(u32)) ; s : ⊥(&∅ Box (Opt))
---
info: o : ⊥(Opt) ; b : ⌊'a (Box (Opt::#1()))⌋ ; s : &'a Box (Opt)
---
info: o : ⊥(Opt) ; b : Box (Opt::#1()) ; s : ⊥(&∅ Box (Opt))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show o b s
  bc_step
  t9_show o b s
  bc_fresh 'a
  bc_step with 'a 'a
  t9_show o b s
  bc_step
  all_goals
    t9_show o b s
    bc_end 'a
    bc_clean
    t9_show o b s
    bc_step
    bc_run

#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_step
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T18.PKrefBox
