/- T3 B4, K-key with the clean done by an explicit Reorg-Subtype under the share: after `end 'r`,
   `p : ⌊'a (&'e mut (Opt | ⌊∅ mut Opt⌋))⌋ ≤ ⌊'a (&'e mut (Opt | Opt))⌋` (`t3_clean_p`, BC's solver finds it:
   Subtype-MutableLoan-Dead-Left, no index), then `match *p; end 'e; end 'a; y = Opt::B(); return`. (The same program
   with BC's usual `bc_clean` is T1's: `T1.K`.) BC accepts it to the `return` (`borrowChecks`). The fragment takes the
   step verbatim and refuses the `match` (now (A)'s shape): `frag_borrowChecks_of_match` under `B4Cond` (false at
   every `Γ`, `b4Cond_false`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T3Tac

crate BorrowCheck.BL.Corpus.Ledger.T3.B4 begin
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
    y = Opt::B();
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B4

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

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
  t3_clean_p
  bc_step
  all_goals
    bc_end 'e
    bc_clean
    bc_end 'a
    bc_clean
    bc_step
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω4 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] [])))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev B4Cond (Γ : LftCtx) : Prop :=
  Env.NoShrAt Ω4 ⟨2, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ Ω4 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ Ω4 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b4Cond_false (Γ : LftCtx) : ¬ B4Cond Γ := by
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

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : ∀ Γ, B4Cond Γ) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  t3f_clean_p
  bcft_match
  all_goals
    bcf_end 'e
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B4.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B4.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B4.b4Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b4Cond_false

end BorrowCheck.BL.Corpus.Ledger.T3.B4
