/- T1 R-LEND: `p = &mut y; r = &mut *p; qi = &*p; q = &p; end 'r; match *p`. BC accepts it: `qi` by Rv-SharedBorrow-Fresh
   at Base on `⌊'r mut Opt⌋` (through Deref-MutableBorrow at `noDerefShr`); the `match` through Enter-SharedLoan('a),
   Deref-MutableBorrow, Enter-SharedLoan('i), Enter-MutableLoan(∅). The fragment: `qi` is in it since N-F; one premise
   instance, `LendCond` at the `match`, false. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.RLend begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let qi: &'i Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    r = &mut *p;
    qi = &*p;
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

namespace BorrowCheck.BL.Corpus.Ledger.T1.RLend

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
  bc_fresh 'i
  bc_step with 'i 'i
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'r
  bc_step
  all_goals
    bc_end 'i
    bc_clean
    bc_end 'a
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev τi : Ty := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
  (.shrLoan (some (.free { name := "i" })) (.mutLoan none (.adt "Opt" [] [])))

open BorrowCheck.BC in
abbrev Ωl : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) τi),
  ("qi", .shrBorrow (some (.free { name := "i" })) (.mutLoan none (.adt "Opt" [] []))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) τi),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC in
abbrev Γl : LftCtx :=
  Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }, { name := "i" }] [] [] (by decide) (by decide)

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`. -/
abbrev LendCond : Prop :=
  Env.NoShrAt Ωl ⟨3, [.loan, .deref, .loan, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γl Ωl ⟨"p", [.deref]⟩ ⟨3, [.loan, .deref, .loan, .loan]⟩
      (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γl Ωl ⟨"p", [.deref]⟩
      ⟨3, [.loan, .deref, .loan, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : LendCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'i
  bcf_step with 'i 'i
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcft_match
  all_goals
    bcf_end 'i
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem lendCond_false : ¬ LendCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RLend.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RLend.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.RLend.lendCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lendCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.RLend
