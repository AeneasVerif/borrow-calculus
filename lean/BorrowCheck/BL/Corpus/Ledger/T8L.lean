/- T8 R3, B7-L: `x = &'b y; m = &'m mut x; end 'm; q = &'a x; match *x`. BC accepts it on BC's own route, the share
   inside the ended loan (`borrowChecks`: `x : ⌊∅ mut ⌊'a (&'b Opt)⌋⌋`, walk Enter-MutableLoan(∅), Enter-SharedLoan('a),
   Deref-SharedBorrow), and on the paper's route, Fresh at the base given by hand (`borrowChecks_base`:
   `x : ⌊'a ⌊∅ mut &'b Opt⌋⌋`, walk Enter-SharedLoan('a), Enter-MutableLoan(∅), Deref-SharedBorrow). Both write `Opt::k`
   into `x`'s copy. The fragment only under `Cond` / `CondB` (both false). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T8.L begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let x: &'b Opt;
    let m: &'m mut &'b Opt;
    let q: &'a &'b Opt;

    x = &y;
    m = &mut x;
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

namespace BorrowCheck.BL.Corpus.Ledger.T8.L

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'm
  bc_step with 'm 'm
  bc_end 'm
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
  ("q", sB "a" (sB "b" opt)),
  ("m", .mutBorrow none (sB "b" opt) (sB "b" opt)),
  ("x", .mutLoan none (sL "a" (sB "b" opt))),
  ("y", sL "b" opt),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at the `match`. -/
abbrev Cond : Prop :=
  Env.NoShrAt Ω0 ⟨2, [.loan, .loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ0 Ω0 ⟨"x", [.deref]⟩ ⟨2, [.loan, .loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ0 Ω0 ⟨"x", [.deref]⟩ ⟨2, [.loan, .loan, .deref]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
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
        all_goals
          rename_i h2 h1 h0
          obtain ⟨-, rfl⟩ := h2
          cases h1 <;> simp_all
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
      all_goals
        rename_i h3 h2 τ ss h1 hl
        obtain ⟨-, rfl⟩ := h3
        cases h1 <;> simp_all
      all_goals
        first
        | (simp at ss; done)
        | (obtain ⟨-, rfl⟩ := ss; cases hlp)

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks_base : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'm
  bc_step with 'm 'm
  bc_end 'm
  bc_fresh 'a
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "a" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "a" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  bc_step
  all_goals
    bc_end 'a
    bc_clean
    bc_end 'b
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev ΩB : Env := ⟨[
  ("q", sB "a" (.mutLoan none (sB "b" opt))),
  ("m", .mutBorrow none (sB "b" opt) (sB "b" opt)),
  ("x", sL "a" (.mutLoan none (sB "b" opt))),
  ("y", sL "b" opt),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds at the `match` on the base route. -/
abbrev CondB : Prop :=
  Env.NoShrAt ΩB ⟨2, [.loan, .loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ0 ΩB ⟨"x", [.deref]⟩ ⟨2, [.loan, .loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ0 ΩB ⟨"x", [.deref]⟩ ⟨2, [.loan, .loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_base_of_match (h : CondB) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'm
  bcf_step with 'm 'm
  bcf_end 'm
  bcf_fresh 'a
  bcf_step_by EvalRvF.shrBorrowFresh (α := ({ name := "a" } : Lifetime)) (β := ({ name := "a" } : Lifetime))
    (π := ⟨2, []⟩)
  bcft_match
  all_goals
    bcf_end 'a
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem condB_false : ¬ CondB := by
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
      generalize ht : Ty.mutLoan none (sB "b" opt) = t at hlp
      cases hlp
      rename_i hl
      have h2 := (Ty.mutLoan.inj ht).2
      subst h2
      cases hl

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.borrowChecks_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks_base

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.frag_borrowChecks_base_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_base_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.L.condB_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms condB_false

end BorrowCheck.BL.Corpus.Ledger.T8.L
