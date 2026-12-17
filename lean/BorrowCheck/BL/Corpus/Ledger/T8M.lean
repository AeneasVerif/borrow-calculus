/- T8 R2, B7-M: `m = &'m mut y; x = &'b y; q = &'a x; match *x` (`'m` ended before the `match`). BC accepts it: `x = &y`
   by Fresh at the base of `y` over the live loan (`y : ⌊'b ⌊'m mut Opt⌋⌋`); the `match` walks Enter-SharedLoan('a),
   Deref-SharedBorrow('b), Enter-MutableLoan(∅) and writes `Opt::k` into `x`'s copy only. The fragment only under
   `MCond` (false, `mCond_false`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T8.M begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let m: &'m mut Opt;
    let x: &'b Opt;
    let q: &'a &'b Opt;

    m = &mut y;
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

namespace BorrowCheck.BL.Corpus.Ledger.T8.M

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'm
  bc_step with 'm 'm
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev ΓM : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev ΩM : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.mutLoan none (.adt "Opt" [] [])))),
  ("x", .shrLoan (some (.free { name := "a" })) (.shrBorrow (some (.free { name := "b" })) (.mutLoan none (.adt "Opt" [] [])))),
  ("m", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("y", .shrLoan (some (.free { name := "b" })) (.mutLoan none (.adt "Opt" [] []))),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *x`. -/
abbrev MCond : Prop :=
  Env.NoShrAt ΩM ⟨1, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls ΓM ΩM ⟨"x", [.deref]⟩ ⟨1, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx ΓM ΩM ⟨"x", [.deref]⟩ ⟨1, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : MCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'm
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem mCond_false : ¬ MCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T8.M.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.M.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.M.mCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mCond_false

end BorrowCheck.BL.Corpus.Ledger.T8.M
