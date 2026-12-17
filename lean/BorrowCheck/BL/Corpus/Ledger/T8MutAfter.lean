/- T8 R3, a `&mut` after the `&`: `w = &'c mut y; x = &'b w; q = &'a x; match **x`. BC accepts it: walk
   Enter-SharedLoan('a), Deref-SharedBorrow('b), Deref-MutableBorrow('c); scrutinee `Opt`; written into `x`'s copy of the
   current (`x : ⌊'a (&'b &'c mut (Opt | Opt::k))⌋`); `w`, `q`, `y` unchanged. The fragment only under `Cond` (false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T8.MutAfter begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let w: &'c mut Opt;
    let x: &'b &'c mut Opt;
    let q: &'a &'b &'c mut Opt;

    w = &mut y;
    x = &w;
    q = &x;
    match *(*x) {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T8.MutAfter

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'c
  bc_step with 'c 'c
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
    bc_end 'c
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev sB (l : String) (τ : Ty) : Ty := .shrBorrow (some (.free { name := l })) τ
open BorrowCheck.BC in
abbrev sL (l : String) (τ : Ty) : Ty := .shrLoan (some (.free { name := l })) τ
open BorrowCheck.BC in
abbrev mB (l : String) (τ_p τ_c : Ty) : Ty := .mutBorrow (some (.free { name := l })) τ_p τ_c
open BorrowCheck.BC in
abbrev mL (l : String) (τ : Ty) : Ty := .mutLoan (some (.free { name := l })) τ
open BorrowCheck.BC in
abbrev opt : Ty := .adt "Opt" [] []

open BorrowCheck.BC in
abbrev Γ0 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "c" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ω0 : Env := ⟨[
  ("q", sB "a" (sB "b" (mB "c" opt opt))),
  ("x", sL "a" (sB "b" (mB "c" opt opt))),
  ("w", sL "b" (mB "c" opt opt)),
  ("y", mL "c" opt),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at the `match`. -/
abbrev Cond : Prop :=
  Env.NoShrAt Ω0 ⟨1, [.loan, .deref, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ0 Ω0 ⟨"x", [.deref, .deref]⟩ ⟨1, [.loan, .deref, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ0 Ω0 ⟨"x", [.deref, .deref]⟩ ⟨1, [.loan, .deref, .deref]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'c
  bcf_step with 'c 'c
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
    bcf_end 'c
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem cond_false : ¬ Cond := by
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
      · rcases P₁ with _ | ⟨y, P₁⟩
        · simp at hp
          obtain ⟨rfl, -⟩ := hp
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
info: 'BorrowCheck.BL.Corpus.Ledger.T8.MutAfter.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.MutAfter.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.MutAfter.cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cond_false

end BorrowCheck.BL.Corpus.Ledger.T8.MutAfter
