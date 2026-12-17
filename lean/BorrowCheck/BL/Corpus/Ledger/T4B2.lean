/- T4 B2: B1 with `z = move y` between `end 'e` and `end 'a` in branch A. BC accepts it (`borrowChecks`): the move
   goes through `y`'s dead loan with `'a` alive, no clean. The fragment only under `B2Cond` at the `match` (false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac

crate BorrowCheck.BL.Corpus.Ledger.T4.B2 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut Opt;
    let z: Opt;

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
        z = move y;
        @out = 0u32;
        return;
      },
      Opt::B => {
        abort;
      },
    }
  }
end


namespace BorrowCheck.BL.Corpus.Ledger.T4.B2

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  bc_end 'e
  bc_step
  bc_end 'a
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC in
abbrev Γ2 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τe2 : Ty := .mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))

open BorrowCheck.BC in
abbrev Ω2 : Env := ⟨[
  ("z", .bot (.adt "Opt" [] [])),
  ("q", .shrBorrow (some (.free { name := "a" })) τe2),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) τe2),
  ("y", .mutLoan (some (.free { name := "e" })) tyA),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`. -/
abbrev B2Cond : Prop :=
  Env.NoShrAt Ω2 ⟨3, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ2 Ω2 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ2 Ω2 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B2Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'm
  bcft_match
  bcf_end 'e
  bcf_step
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b2Cond_false : ¬ B2Cond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B2.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B2.b2Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b2Cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B2.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T4.B2
