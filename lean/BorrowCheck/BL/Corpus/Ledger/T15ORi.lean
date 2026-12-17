/- T15 item 2: ORi (`T14Dead.lean`, P-ORc with `y : (Opt, Opt)` an input). The scrutinee `(*x).0 : Opt` is an `adt`:
   Eval-Match-Cons does not apply, and `bcf_step` (which tries it first) falls back to Eval-Match-Adt and stops at
   the premise the fragment adds there, `ORiCond`: with `h : ORiCond` the replay closes it and only the branches are
   left (pinned). `ORiCond` is false (`oriCond_false`): `x`'s path crosses the shared loan `'a`; `MatchShrOk` asks
   `x` at `mut` to be a shared borrow, but `x` is lent (Enter-SharedLoan refuses `mut`); `MatchOwnOk` asks a
   `LoanPath` from the lent `&'b …`, which has no `deref` step. -/
import BorrowCheck.BL.Corpus.Ledger.T14Dead

set_option linter.unusedTactic false

namespace BorrowCheck.BL.Corpus.Ledger.T15.ORi

open BorrowCheck.BL.Corpus.Ledger.T14.ORi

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
abbrev ORiCond : Prop :=
  Env.NoShrAt Ω1 π1 ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"x", [.deref, .tupleField 0]⟩ π1 Ty.Opt
      (.adt "Opt" [] [])

/-- error: t14_pin: the goals above are open -/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
example (h : ORiCond) : decls.FragChecks := by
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
theorem oriCond_false : ¬ ORiCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T15.ORi.oriCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oriCond_false

end BorrowCheck.BL.Corpus.Ledger.T15.ORi
