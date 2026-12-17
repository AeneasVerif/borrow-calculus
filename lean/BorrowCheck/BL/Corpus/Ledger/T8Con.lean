/- T8 R3, B7-T (constructor): `r = &'b y; x = W::C(move r); q = &'a x; match *((x as W::C).0)`. BC accepts it: walk
   Enter-SharedLoan('a), Field-Cons, Deref-SharedBorrow('b); written into `x`'s copy (`x : ⌊'a (W::C(&'b Opt::k))⌋`). The
   fragment only under `Cond` (false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T8.Con begin
  enum Opt has Move {
    A(u32),
    B,
  }

  enum W<+'g> has Move {
    C(&'g Opt),
    D,
  }

  fn main(y: Opt) -> u32 {
    let r: &'b Opt;
    let x: W<'b>;
    let q: &'a W<'b>;

    r = &y;
    x = W::C(move r);
    q = &x;
    match *((x as W::C).0) {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T8.Con

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_step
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
abbrev Γ0 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ω0 : Env := ⟨[
  ("q", sB "a" (.cons "W" 0 [] [sB "b" opt])),
  ("x", sL "a" (.cons "W" 0 [] [sB "b" opt])),
  ("r", .bot (sB "b" opt)),
  ("y", sL "b" opt),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at the `match`. -/
abbrev Cond : Prop :=
  Env.NoShrAt Ω0 ⟨1, [.loan, .field 0, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ0 Ω0 ⟨"x", [.consField "W" 0 0, .deref]⟩ ⟨1, [.loan, .field 0, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ0 Ω0 ⟨"x", [.consField "W" 0 0, .deref]⟩ ⟨1, [.loan, .field 0, .deref]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_step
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
        
      · rcases P₁ with _ | ⟨y, P₁⟩ <;> simp at hp
        all_goals
          obtain ⟨rfl, -⟩ := hp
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
      all_goals
        rename_i hl
        simp at hl
        cases hl

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.Con.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.Con.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.Con.cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cond_false

end BorrowCheck.BL.Corpus.Ledger.T8.Con
