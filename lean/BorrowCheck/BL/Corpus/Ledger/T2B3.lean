/- T2 program 3 (adv B3): K-key with a second reader `q2 = &'b **q` taken after `end 'r`, before `match *p`, and
   `match *q2` in branch A (`y : Opt` an input). BC accepts it: `q2` by Rv-SharedBorrow-Borrow at `'a` (`'b ≤ 'a`,
   `'b ≤ 'e` added), through Deref-MutableBorrow at `deref 'b` and Enter-MutableLoan(∅); no clean before the `match`.
   The fragment accepts `q2` and `match *q2`; it refuses `match *p` only: `frag_borrowChecks_of_match` under `B3Cond`
   (false, `b3Cond_false`, the K-key reason). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T2.B3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'a &'e mut Opt;
    let q2: &'b Opt;

    p = &mut y;
    r = &mut *p;
    q = &p;
    q2 = &*(*q);
    match *p {
      Opt::A => {
        match *q2 {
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

namespace BorrowCheck.BL.Corpus.Ledger.T2.B3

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
  bc_fresh 'b
  bc_constraint 'b 'a
  bc_constraint 'b 'e
  bc_step with 'a 'b
  bc_step
  · bc_step
    all_goals
      bc_end 'b
      bc_clean
      bc_end 'e
      bc_clean
      bc_end 'a
      bc_clean
      bc_step
      bc_run
  · bc_end 'b
    bc_clean
    bc_end 'e
    bc_clean
    bc_end 'a
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γ3 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "e" }] []
  [{ shorter := { name := "b" }, longer := { name := "a" } }, { shorter := { name := "b" }, longer := { name := "e" } }]
  (by decide) (by decide)

open BorrowCheck.BC in
abbrev τe3 (τ : Ty) : Ty := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) τ

open BorrowCheck.BC in
abbrev Ω3 : Env := ⟨[
  ("q2", .shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("q", .shrBorrow (some (.free { name := "a" })) (τe3 (.mutLoan none (.adt "Opt" [] [])))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) (τe3 (.mutLoan none (.adt "Opt" [] [])))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`. -/
abbrev B3Cond : Prop :=
  Env.NoShrAt Ω3 ⟨3, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ3 Ω3 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ3 Ω3 ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B3Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcf_fresh 'b
  bcf_constraint 'b 'a
  bcf_constraint 'b 'e
  bcf_step with 'a 'b
  bcft_match
  · bcf_step
    all_goals
      bcf_end 'b
      bcf_clean
      bcf_end 'e
      bcf_clean
      bcf_end 'a
      bcf_clean
      bcf_step
      bcf_run
  · bcf_end 'b
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b3Cond_false : ¬ B3Cond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B3.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T2.B3.b3Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b3Cond_false

end BorrowCheck.BL.Corpus.Ledger.T2.B3
