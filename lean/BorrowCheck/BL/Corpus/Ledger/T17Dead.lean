import BorrowCheck.BL.Corpus.Ledger.T16Undec
import BorrowCheck.BL.Corpus.Ledger.T14Dead
import BorrowCheck.BL.Corpus.Ledger.T17Tac

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T17.PORpD

open BorrowCheck.BL.Corpus.Ledger.T16.PORp (decls wellFormed' Ty.Opt Fn.main)

/--
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊∅
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊∅
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt::#0(u32)⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#0(u32)⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊∅
  (⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt::#1()⌋,
      u32))'t(⌊∅ mut &'c Opt⌋,
      u32)⌋)⌋ ; n : &∅ mut (&'c Opt |
  &'c
    Opt) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : &∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#1()⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_fresh 'n
  bc_step with 'n 'n
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bc_end 'n
  bc_end 'a
  t9_show z c y n r q
  bc_step
  all_goals
    t9_show z c y n r q
    bc_clean
    t9_show z c y n r q
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    bc_end 'c
    bc_clean
    t9_show z c y n r q
    bc_step
    bc_run

/--
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#0(u32)⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : ⌊'c
  (Opt)⌋ ; c : &'c
  Opt ; y : ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) |
  (⌊∅ mut &'c Opt::#1()⌋,
    u32))'t(⌊∅ mut &'c Opt⌋,
    u32)⌋ ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : &'r res
  (⌊∅ mut &'c Opt⌋,
    u32)'t(⌊∅ mut &'c Opt⌋,
    u32) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
---
info: z : Opt ; c : ⊥(&∅
    Opt) ; y : (⊥(&∅ Opt),
  u32) ; n : ⊥(&∅ mut (&'c Opt |
    &'c
      Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut &'c Opt⌋, u32) |
    (⌊∅ mut &'c Opt⌋,
      u32))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut &'c Opt⌋, u32) | (⌊∅ mut &'c Opt⌋, u32))'t(⌊∅ mut &'c Opt⌋, u32)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_clean : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  bc_fresh 'n
  bc_step with 'n 'n
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bc_end 'n
  bc_end 'a
  bc_clean
  t9_show z c y n r q
  bc_step
  all_goals
    t9_show z c y n r q
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    bc_end 'c
    bc_clean
    t9_show z c y n r q
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_clean : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcf_end 'a
  bcf_clean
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
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow none BorrowCheck.BL.Corpus.Ledger.T16.PORp.R),
  ("r", .resBorrow (some (.free { name := "r" })) BorrowCheck.BL.Corpus.Ledger.T16.PORp.Tup (some (.free { name := "t" })) BorrowCheck.BL.Corpus.Ledger.T16.PORp.Tup),
  ("n", .mutBorrow none BorrowCheck.BL.Corpus.Ledger.T16.PORp.C BorrowCheck.BL.Corpus.Ledger.T16.PORp.C),
  ("y", .shrLoan none BorrowCheck.BL.Corpus.Ledger.T16.PORp.R),
  ("c", BorrowCheck.BL.Corpus.Ledger.T16.PORp.C),
  ("z", .shrLoan (some (.free { name := "c" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "c" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨3, [.loan, .loan, .field 0, .loan, .deref]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev PORpDCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 0, .deref]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : PORpDCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcf_end 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem porpDCond_false : ¬ PORpDCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · obtain ⟨rfl, rfl⟩ : P₁ = [.tupleField 0] ∧ P₂ = [] := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PORpD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PORpD.borrowChecks_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PORpD.frag_borrowChecks_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.PORpD.porpDCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms porpDCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.PORpD

namespace BorrowCheck.BL.Corpus.Ledger.T17.ORiD

open BorrowCheck.BL.Corpus.Ledger.T14.ORi (decls wellFormed' Ty.Opt Fn.main)

/--
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊∅
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt⌋,
        Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)⌋ ; q : &∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊∅
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#0(u32)⌋,
        Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)⌋ ; q : &∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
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
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : ⌊∅
  (&'b
    ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
      (⌊∅ mut Opt::#1()⌋,
        Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)⌋ ; q : &∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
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
  bc_end 'a
  t9_show y n r x q
  bc_step
  all_goals
    t9_show y n r x q
    bc_clean
    bc_end 'b
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y n r x q
    bc_step
    bc_run

/--
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : &'b
  ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : &'b
  ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#0(u32)⌋,
      Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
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
info: y : ⌊'b
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋,
    Opt) ; x : &'b
  ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#1()⌋,
      Opt))'t(⌊∅ mut Opt⌋, Opt)⌋ ; q : ⊥(&∅ &'b ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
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
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_clean : decls.BorrowChecks := by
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
  bc_end 'a
  bc_clean
  t9_show y n r x q
  bc_step
  all_goals
    t9_show y n r x q
    bc_end 'b
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y n r x q
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Tup : Ty := .tuple [.mutLoan none (.adt "Opt" [] []), .adt "Opt" [] []]

open BorrowCheck.BC in
abbrev R : Ty := .resLoan (some (.free { name := "r" })) Tup Tup (some (.free { name := "t" })) Tup

set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_clean : decls.FragChecks := by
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
  bcf_end 'a
  bcf_clean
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

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow none (.shrBorrow (some (.free { name := "b" })) R)),
  ("x", .shrLoan none (.shrBorrow (some (.free { name := "b" })) R)),
  ("r", .resBorrow (some (.free { name := "r" })) Tup (some (.free { name := "t" })) Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "b" })) R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "b" }, { name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨1, [.loan, .deref, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev ORiDCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"x", [.deref, .tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"x", [.deref, .tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : ORiDCond) : decls.FragChecks := by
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
  bcf_end 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem oriDCond_false : ¬ ORiDCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORiD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORiD.borrowChecks_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORiD.frag_borrowChecks_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.ORiD.oriDCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oriDCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.ORiD

namespace BorrowCheck.BL.Corpus.Ledger.T17.POroD

open BorrowCheck.BL.Corpus.Ledger.T16.PORo (decls wellFormed' Ty.Opt Fn.main)

/--
info: y : ⌊∅
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋, Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : ⌊∅
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#0(u32)⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋, Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊∅
  (⌊'r res ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt::#1()⌋,
      Opt))'t(⌊∅ mut Opt⌋,
      Opt)⌋)⌋ ; n : &∅ mut (Opt |
  Opt) ; r : &'r res
  (⌊∅ mut Opt⌋, Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : &∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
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
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bc_end 'n
  bc_end 'a
  t9_show y n r q
  bc_step
  all_goals
    t9_show y n r q
    bc_clean
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y n r q
    bc_step
    bc_run

/--
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt::#0(u32)⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : ⌊'r res ((⌊∅ mut Opt⌋, Opt) |
  (⌊∅ mut Opt::#1()⌋,
    Opt))'t(⌊∅ mut Opt⌋,
    Opt)⌋ ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : &'r res
  (⌊∅ mut Opt⌋,
    Opt)'t(⌊∅ mut Opt⌋, Opt) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
---
info: y : (Opt,
  Opt) ; n : ⊥(&∅ mut (Opt |
    Opt)) ; r : ⊥(&∅ mut ((⌊∅ mut Opt⌋, Opt) |
    (⌊∅ mut Opt⌋, Opt))) ; q : ⊥(&∅ ⌊'r res ((⌊∅ mut Opt⌋, Opt) | (⌊∅ mut Opt⌋, Opt))'t(⌊∅ mut Opt⌋, Opt)⌋)
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T9 in
theorem borrowChecks_clean : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'n
  bc_step with 'n 'n
  bc_fresh 'r
  bc_fresh 't
  bc_constraint 'r 't
  bc_step with 'r 't
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bc_end 'n
  bc_end 'a
  bc_clean
  t9_show y n r q
  bc_step
  all_goals
    t9_show y n r q
    bc_end 'r
    bc_clean
    bc_end 't
    bc_clean
    t9_show y n r q
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_clean : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcf_end 'a
  bcf_clean
  bcf_step
  all_goals
    bcf_end 'r
    bcf_clean
    bcf_end 't
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("q", .shrBorrow none BorrowCheck.BL.Corpus.Ledger.T16.PORo.R),
  ("r", .resBorrow (some (.free { name := "r" })) BorrowCheck.BL.Corpus.Ledger.T16.PORo.Tup (some (.free { name := "t" })) BorrowCheck.BL.Corpus.Ledger.T16.PORo.Tup),
  ("n", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan none BorrowCheck.BL.Corpus.Ledger.T16.PORo.R),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "r" }, { name := "t" }] []
  [{ shorter := { name := "r" }, longer := { name := "t" } }] (by decide) (by decide)

open BorrowCheck.BC in
abbrev π2 : Path := ⟨3, [.loan, .loan, .field 0, .loan]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev POroDCond : Prop :=
  Env.NoShrAt Ω2 π2 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"y", [.tupleField 0]⟩ π2 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"y", [.tupleField 0]⟩ π2 Ty.Opt (.adt "Opt" [] [])

/--
error: t14_pin: the goals above are open
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
set_option pp.mvars false in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T14 in
example (h : POroDCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'n
  bcf_step with 'n 'n
  bcf_fresh 'r
  bcf_fresh 't
  bcf_constraint 'r 't
  bcf_step with 'r 't
  bcf_fresh 'a
  bcf_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨3, []⟩)
  bcf_end 'n
  bcf_end 'a
  bcft_match
  t14_pin

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem poroDCond_false : ¬ POroDCond := by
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
      cases hlp

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.POroD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.POroD.borrowChecks_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.POroD.frag_borrowChecks_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_clean

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T17.POroD.poroDCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms poroDCond_false

end BorrowCheck.BL.Corpus.Ledger.T17.POroD
