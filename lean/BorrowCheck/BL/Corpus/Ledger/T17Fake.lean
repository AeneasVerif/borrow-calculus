/- T17 group A: P-FAKE, P-FAKE-R (`readnode-r6-attack.md` F-A; `core-r5.md` §6.5). The live shared loan is added by a
   Reorg-Subtype (Subtype-SharedLoan-Right, `t17_wrap y "c"`) before the `match`. BC accepts both (types printed). On
   that route the fragment stops at the `match`: the premise it adds to Eval-Match-Adt is false (`fakeCond_false`,
   `fakeRCond_false`; with it only the branches are left, pinned). The same source programs without the wrap are
   inside the fragment, closed (`frag_borrowChecks_nowrap`). -/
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

crate BorrowCheck.BL.Corpus.Ledger.T17.PFake begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let c: &'c Opt;
    let y: (&'c Opt, u32);

    c = &z;
    y = (copy c, 0u32);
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

namespace BorrowCheck.BL.Corpus.Ledger.T17.PFake

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : Opt ; c : ⊥(&'c Opt) ; y : ⊥((&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⊥((&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : (&'c Opt, u32)
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c ((&'c Opt, u32))⌋
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c ((&'c Opt::#0(u32), u32))⌋
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt::#0(u32)), u32)
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c ((&'c Opt::#1(), u32))⌋
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt::#1()), u32)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show z c y
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show z c y
  bc_step
  t9_show z c y
  t17_wrap y "c"
  t9_show z c y
  bc_step
  all_goals
    t9_show z c y
    bc_end 'c
    bc_clean
    t9_show z c y
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_nowrap : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_step
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("y", .shrLoan (some (.free { name := "c" }))
    (.tuple [.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []), .lit (.int .u32)])),
  ("c", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "c" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨0, [.loan, .field 0, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev FakeCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : FakeCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  t17f_wrap y "c"
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem fakeCond_false : ¬ FakeCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : P₁ = [.tupleField 0] ∧ P₂ = [] := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all
    obtain ⟨rfl, rfl⟩ := hP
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFake.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFake.fakeCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fakeCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFake.frag_borrowChecks_nowrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_nowrap

end BorrowCheck.BL.Corpus.Ledger.T17.PFake

crate BorrowCheck.BL.Corpus.Ledger.T17.PFakeR begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(z: Opt) -> u32 {
    let c: &'c Opt;
    let y: (&'c Opt, u32);
    let r: &'r mut (&'c Opt, u32);

    c = &z;
    y = (copy c, 0u32);
    r = &two_phase y;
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

namespace BorrowCheck.BL.Corpus.Ledger.T17.PFakeR

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
info: z : Opt ; c : ⊥(&'c Opt) ; y : ⊥((&'c Opt, u32)) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⊥((&'c Opt, u32)) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : (&'c Opt, u32) ; r : ⊥(&'r mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((&'c Opt, u32) | (&'c Opt, u32))'t(&'c Opt, u32)⌋ ; r : &'r res (&'c Opt, u32)'t(&'c Opt, u32)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'c
  (⌊'r res ((&'c Opt, u32) | (&'c Opt, u32))'t(&'c Opt, u32)⌋)⌋ ; r : &'r res (&'c Opt, u32)'t(&'c Opt, u32)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'c
  (⌊'r res ((&'c Opt, u32) | (&'c Opt::#0(u32), u32))'t(&'c Opt, u32)⌋)⌋ ; r : &'r res (&'c Opt, u32)'t(&'c Opt, u32)
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c (⌊'t mut (&'c Opt, u32)⌋)⌋ ; r : &'t mut ((&'c Opt, u32) | (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c ((&'c Opt, u32))⌋ ; r : ⊥(&∅ mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt), u32) ; r : ⊥(&∅ mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'c
  (⌊'r res ((&'c Opt, u32) | (&'c Opt::#1(), u32))'t(&'c Opt, u32)⌋)⌋ ; r : &'r res (&'c Opt, u32)'t(&'c Opt, u32)
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c (⌊'t mut (&'c Opt, u32)⌋)⌋ ; r : &'t mut ((&'c Opt, u32) | (&'c Opt, u32))
---
info: z : ⌊'c (Opt)⌋ ; c : &'c Opt ; y : ⌊'c ((&'c Opt, u32))⌋ ; r : ⊥(&∅ mut ((&'c Opt, u32) | (&'c Opt, u32)))
---
info: z : Opt ; c : ⊥(&∅ Opt) ; y : (⊥(&∅ Opt), u32) ; r : ⊥(&∅ mut ((&'c Opt, u32) | (&'c Opt, u32)))
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 BorrowCheck.BL.Corpus.Ledger.T17 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  t9_show z c y r
  bc_fresh 'c
  bc_step with 'c 'c
  t9_show z c y r
  bc_step
  t9_show z c y r
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  t9_show z c y r
  t17_wrap y "c"
  t9_show z c y r
  bc_step
  all_goals
    t9_show z c y r
    bc_end 'r
    bc_clean
    t9_show z c y r
    bc_end 't
    bc_clean
    t9_show z c y r
    bc_end 'c
    bc_clean
    t9_show z c y r
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_nowrap : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_step
  all_goals
    bcf_end 'r
    bcf_clean
    bcf_end 't
    bcf_clean
    bcf_end 'c
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] []), .lit (.int .u32)]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("y", .shrLoan (some (.free { name := "c" })) R),
  ("c", .shrBorrow (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π1 : Path := ⟨1, [.loan, .loan, .field 0, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev FakeRCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"y", [.tupleField 0, .deref]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 BorrowCheck.BL.Corpus.Ledger.T17 in
example (h : FakeRCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  t17f_wrap y "c"
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem fakeRCond_false : ¬ FakeRCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · have hP : P₁ = [.tupleField 0] ∧ P₂ = [] := by
      rcases P₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp_all
    obtain ⟨rfl, rfl⟩ := hP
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFakeR.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFakeR.fakeRCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fakeRCond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PFakeR.frag_borrowChecks_nowrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_nowrap

end BorrowCheck.BL.Corpus.Ledger.T17.PFakeR
