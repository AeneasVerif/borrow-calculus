/- T4 B5: T1's K-key (`y : Opt` an input, both promises `Opt`) with Reorg-AddConstraint `'e ≤ 'a` before the `match`,
   then `end 'a` alone, which ends `'e` as well. BC accepts it (`borrowChecks`). The fragment only under `B5Cond` at the
   `match` (false, the K-key reason with the constraint in the context). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T1K

crate BorrowCheck.BL.Corpus.Ledger.T4.B5 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end


namespace BorrowCheck.BL.Corpus.Ledger.T4.B5

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'r
  bc_step with 'r 'r
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'r
  bc_constraint 'e 'a
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γ5 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] []
  [{ shorter := { name := "e" }, longer := { name := "a" } }] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.Corpus.Ledger.T1 in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`, after `'e ≤ 'a`. -/
abbrev B5Cond : Prop :=
  BorrowCheck.BL.RulesI.Env.NoShrAt (Ωk [] restK) ⟨2, [.loan, .deref, .loan]⟩ ∨
    BorrowCheck.BL.RulesI.MatchShrOk (Env.PlaceProjF decls) decls Γ5 (Ωk [] restK) ⟨"p", [.deref]⟩
      ⟨2, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    BorrowCheck.BL.RulesI.MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ5 (Ωk [] restK) ⟨"p", [.deref]⟩
      ⟨2, [.loan, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B5Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcf_constraint 'e 'a
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI BorrowCheck.BL.Corpus.Ledger.T1 in
theorem b5Cond_false : ¬ B5Cond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B5.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B5.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B5.b5Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b5Cond_false

end BorrowCheck.BL.Corpus.Ledger.T4.B5
