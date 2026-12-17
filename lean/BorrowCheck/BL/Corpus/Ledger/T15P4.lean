/- T15 item 4: at the `match o` of P4′ (`P4a`) and P4″ (`P4b`) of `T14P4.lean` the premise the fragment adds to
   Eval-Match-Adt (`NoShrAt ∨ MatchShrOk ∨ MatchOwnOk`) is `P4Cond`: with `h : P4Cond` the replay closes it and only
   the branches are left (pinned). `P4Cond` is false (`p4Cond_false`): `o`'s path crosses the shared loan `'b`;
   there is no `deref`; after the loan comes a reserved loan, which `LoanPath` does not cross. -/
import BorrowCheck.BL.Corpus.Ledger.T14P4

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T15.P4a

open BorrowCheck.BL.Corpus.Ledger.T14.P4a

open BorrowCheck.BC in
abbrev τr : Ty := .resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "b" })) τr),
  ("p", .resBorrow (some (.free { name := "a" })) (.adt "Opt" [] []) (some (.free { name := "b" })) τf),
  ("o", .shrLoan (some (.free { name := "b" })) τr),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "y" }] []
  [{ shorter := { name := "a" }, longer := { name := "b" } }] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev P4Cond : Prop :=
  Env.NoShrAt Ω1 ⟨2, [.loan, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem p4Cond_false : ¬ P4Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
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

/-- error: t14_pin: the goals above are open -/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
example (h : P4Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'y
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  t6f_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T15.P4a.p4Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p4Cond_false

end BorrowCheck.BL.Corpus.Ledger.T15.P4a

namespace BorrowCheck.BL.Corpus.Ledger.T15.P4b

open BorrowCheck.BL.Corpus.Ledger.T14.P4b

open BorrowCheck.BC in
abbrev τr : Ty := .resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" })) τf

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("s", .shrBorrow (some (.free { name := "b" })) τr),
  ("p", .resBorrow (some (.free { name := "a" })) (.adt "Opt" [] []) (some (.free { name := "b" })) τf),
  ("o", .shrLoan (some (.free { name := "b" })) τr),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "y" }] []
  [{ shorter := { name := "a" }, longer := { name := "b" } }] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev P4Cond : Prop :=
  Env.NoShrAt Ω1 ⟨2, [.loan, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem p4Cond_false : ¬ P4Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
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

/-- error: t14_pin: the goals above are open -/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag BorrowCheck.BL.Corpus.Ledger.T6 in
example (h : P4Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'y
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step_by BorrowCheck.BC.EvalRvF.resBorrow (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) (τ_p := .adt "Opt" [] []) (τ_f := τf)
    rfl ?_ ?_ ?_ ?_ compat_τf
  t6f_step_by BorrowCheck.BC.EvalRvF.shrBorrowFresh (α := ({ name := "b" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "b" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩) using compat_s
  bcft_match
  t14_pin

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T15.P4b.p4Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p4Cond_false

end BorrowCheck.BL.Corpus.Ledger.T15.P4b
