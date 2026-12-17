/- T3 B3, a subtyping step under the share that needs the shared index: `p = &'e mut y; s = &'b *p; q = &'a p` (`'b ≤ 'e`,
   `'b ≤ 'a`), then Reorg-Subtype `p : ⌊'a (&'e mut (Opt | ⌊'b Opt⌋))⌋ ≤ ⌊'a (&'e mut (Opt | Opt))⌋` by Subtype-SharedLoan
   (index `{'a}`), Subtype-MutableBorrow (content at `filterLe 'e {'a} ∋ 'b`), Subtype-SharedLoan-Subsumed (drops the
   LIVE loan `'b` while `s : &'b Opt` lives), then `match *p`. BC accepts it (`borrowChecks`; the derivation by hand: BC's
   solver tries the dead-loan route and fails on `'b ∉ live`). In (A) and K-key no such step exists: every rule that reads
   the index (Subsumed, Forgettable-SharedLoan) needs a shared loan in the source below the share, and their contents
   (`Opt`, `⌊∅ mut Opt⌋`) have none; `s` is the smallest addition. The fragment takes the step verbatim (its
   Reorg-Subtype is BC's) and refuses the `match` (now (A)'s shape): `frag_borrowChecks_of_match` under `B3Cond`
   (false at every `Γ`, `b3Cond_false`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T3Tac


crate BorrowCheck.BL.Corpus.Ledger.T3.B3 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let s: &'b Opt;
    let q: &'a &'e mut Opt;

    p = &mut y;
    s = &*p;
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

namespace BorrowCheck.BL.Corpus.Ledger.T3.B3


open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'b
  bc_constraint 'b 'e
  bc_step with 'b 'b
  bc_fresh 'a
  bc_constraint 'b 'a
  bc_step with 'a 'a
  t3_subtype_p
  · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ .nil))))
    refine BorrowCheck.BC.SubtypeM.shrLoan (α := some { name := "a" }) (β := some { name := "a" })
      (τ := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])))
      (τ' := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.adt "Opt" [] []))
      rfl rfl BorrowCheck.BC.LftLe.refl ?_
    refine BorrowCheck.BC.SubtypeM.mutBorrow (α := some { name := "e" }) (β := some { name := "e" })
      (τ_p := .adt "Opt" [] []) (τ'_p := .adt "Opt" [] [])
      (τ_c := .shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])) (τ'_c := .adt "Opt" [] [])
      rfl rfl BorrowCheck.BC.LftLe.refl .refl ?_
    refine BorrowCheck.BC.SubtypeM.shrLoanSubsumed (α := some { name := "b" }) (β := some { name := "b" })
      (τ := .adt "Opt" [] []) rfl (by decide) ?_ BorrowCheck.BC.LftLe.refl .refl
    simp only [BorrowCheck.BC.LftSet.filterLe, Finset.mem_image, Option.some.injEq, Finset.mem_filter]
    refine ⟨{ name := "b" }, ⟨by bc_decide, ?_, { name := "a" }, by simp, ?_⟩, rfl⟩
    · rw [BorrowCheck.BC.Tactics.lftLe_iff_lftLeB]; bc_decide
    · rw [BorrowCheck.BC.Tactics.lftLe_iff_lftLeB]; bc_decide
  bc_step
  all_goals
    bc_end 'b
    bc_clean
    bc_end 'a
    bc_clean
    bc_end 'e
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Ω3 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])))),
  ("s", .shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.adt "Opt" [] []))),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
abbrev B3Cond (Γ : LftCtx) : Prop :=
  Env.NoShrAt Ω3 ⟨2, [.loan, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ Ω3 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ Ω3 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref]⟩ Ty.Opt
      (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b3Cond_false (Γ : LftCtx) : ¬ B3Cond Γ := by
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
theorem frag_borrowChecks_of_match (h : ∀ Γ, B3Cond Γ) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'b
  bcf_constraint 'b 'e
  bcf_step with 'b 'b
  bcf_fresh 'a
  bcf_constraint 'b 'a
  bcf_step with 'a 'a
  t3f_subtype_p
  · refine .cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, ?_⟩ (.cons ⟨rfl, .refl⟩ (.cons ⟨rfl, .refl⟩ .nil))))
    refine BorrowCheck.BC.SubtypeM.shrLoan (α := some { name := "a" }) (β := some { name := "a" })
      (τ := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])))
      (τ' := .mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.adt "Opt" [] []))
      rfl rfl BorrowCheck.BC.LftLe.refl ?_
    refine BorrowCheck.BC.SubtypeM.mutBorrow (α := some { name := "e" }) (β := some { name := "e" })
      (τ_p := .adt "Opt" [] []) (τ'_p := .adt "Opt" [] [])
      (τ_c := .shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])) (τ'_c := .adt "Opt" [] [])
      rfl rfl BorrowCheck.BC.LftLe.refl .refl ?_
    refine BorrowCheck.BC.SubtypeM.shrLoanSubsumed (α := some { name := "b" }) (β := some { name := "b" })
      (τ := .adt "Opt" [] []) rfl (by decide) ?_ BorrowCheck.BC.LftLe.refl .refl
    simp only [BorrowCheck.BC.LftSet.filterLe, Finset.mem_image, Option.some.injEq, Finset.mem_filter]
    refine ⟨{ name := "b" }, ⟨by bc_decide, ?_, { name := "a" }, by simp, ?_⟩, rfl⟩
    · rw [BorrowCheck.BC.Tactics.lftLe_iff_lftLeB]; bc_decide
    · rw [BorrowCheck.BC.Tactics.lftLe_iff_lftLeB]; bc_decide
  bcft_match
  all_goals
    bcf_end 'b
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B3.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B3.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B3.b3Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b3Cond_false

end BorrowCheck.BL.Corpus.Ledger.T3.B3
