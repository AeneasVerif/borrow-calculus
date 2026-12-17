/- T1 R-D: `p = &two_phase o; q = &o; match o` (`o : Opt` an input, `'a ≤ 'b`). BC accepts it on two routes. BC's default
   (`borrowChecks_inner`): `q` by Fresh through Enter-ReservedLoan('a), the shared loan INSIDE the reserved loan; this route
   is in the fragment (`frag_borrowChecks_inner`, closed). The paper's route (`borrowChecks`): `q` by Fresh at Base (path
   `⟨2, []⟩`), the shared loan outside, the `match` by Enter-SharedLoan('c), Enter-ReservedLoan('a); in the fragment only
   under `RDCond` at the `match` (false); `q` is in the fragment since N-F. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.RD begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(o: Opt) -> u32 {
    let p: &'a mut Opt;
    let q: &'c Opt;

    p = &two_phase o;
    q = &o;
    match o {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.RD

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_inner : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_fresh 'c
  bc_step with 'c 'c
  bc_step
  all_goals
    bc_end 'a 'c
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'a
  bc_fresh 'b
  bc_constraint 'a 'b
  bc_step with 'a 'b
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  bc_step
  all_goals
    bc_end 'c
    bc_clean
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_inner : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_fresh 'c
  bcf_step with 'c 'c
  bcf_step
  all_goals
    bcf_end 'a 'c
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC in
abbrev τres : Ty :=
  .resLoan (some (.free { name := "a" })) (.adt "Opt" [] []) (.adt "Opt" [] []) (some (.free { name := "b" }))
    (.adt "Opt" [] [])

open BorrowCheck.BC in
abbrev Ωd : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "c" })) τres),
  ("p", .resBorrow (some (.free { name := "a" })) (.adt "Opt" [] []) (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("o", .shrLoan (some (.free { name := "c" })) τres),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γd : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }] []
  [{ shorter := { name := "a" }, longer := { name := "b" } }] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match o` on the paper's route. -/
abbrev RDCond : Prop :=
  Env.NoShrAt Ωd ⟨2, [.loan, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γd Ωd ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γd Ωd ⟨"o", []⟩ ⟨2, [.loan, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : RDCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'a
  bcf_fresh 'b
  bcf_constraint 'a 'b
  bcf_step with 'a 'b
  bcf_fresh 'c
  bcf_step_by EvalRvF.shrBorrowFresh (α := ({ name := "c" } : Lifetime)) (β := ({ name := "c" } : Lifetime))
    (π := ⟨2, []⟩)
  bcft_match
  all_goals
    bcf_end 'c
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem rdCond_false : ¬ RDCond := by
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

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RD.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RD.borrowChecks_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_inner

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RD.frag_borrowChecks_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_inner

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RD.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RD.rdCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rdCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.RD
