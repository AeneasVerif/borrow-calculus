/- T2 program 2 (adv B7): `x = &'b y; q = &'a x; match *x` (`y : Opt` an input). BC accepts it: `q = &x` by Fresh at
   Base, the `match` by Enter-SharedLoan('a), Deref-SharedBorrow. The fragment refuses the `match` only:
   `frag_borrowChecks_of_match` under `B7Cond` (false, `b7Cond_false`: `MatchOwnOk` reaches the shared loan of `x` at
   Base, then `LoanPath` has no step through `&'b`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.B7 begin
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

namespace BorrowCheck.BL.Corpus.Ledger.T2.B7

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γ7 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ω7 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))),
  ("y", .shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *x`. -/
abbrev B7Cond : Prop :=
  Env.NoShrAt Ω7 ⟨1, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ7 Ω7 ⟨"x", [.deref]⟩ ⟨1, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ7 Ω7 ⟨"x", [.deref]⟩ ⟨1, [.loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B7Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b7Cond_false : ¬ B7Cond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      rcases P₁ with _ | ⟨x, P₁⟩
      · cases hτ <;> simp_all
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
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B7.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B7.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B7.b7Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b7Cond_false

end BorrowCheck.BL.Corpus.Ledger.T2.B7
