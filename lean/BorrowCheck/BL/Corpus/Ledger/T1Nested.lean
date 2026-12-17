/- T1 the nested share (the paper's §5.3 text): `p = &mut y; r = &mut *p; q = &p; b = &mut p; end 'r; match **b; end 'e`
   (`b = &mut p` by Rv-MutableBorrow at Base on `p : ⌊'a …⌋`; `'e` ended while `'b` and `'a` are alive). BC accepts it;
   the fragment only under `NestedCond` at the `match` (false: `LoanPath` has no step through `&mut`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.Nested begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'a &'e mut Opt;
    let b: &'b mut &'e mut Opt;

    p = &mut y;
    r = &mut *p;
    q = &p;
    b = &mut p;
    match *(*b) {
      Opt::A => {
      },
      Opt::B => {
      },
    }
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T1.Nested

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
  bc_fresh 'b
  bc_step with 'b 'b
  bc_end 'r
  bc_step
  all_goals
    bc_end 'e
    bc_clean
    bc_end 'b
    bc_clean
    bc_end 'a
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γn : LftCtx :=
  Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev τs : Ty := .shrLoan (some (.free { name := "a" }))
  (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.mutLoan none (.adt "Opt" [] [])))

open BorrowCheck.BC in
abbrev Ωn : Env := ⟨[
  ("b", .mutBorrow (some (.free { name := "b" })) τs τs),
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] [])))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .mutLoan (some (.free { name := "b" })) τs),
  ("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match **b`. -/
abbrev NestedCond : Prop :=
  Env.NoShrAt Ωn ⟨0, [.deref, .loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γn Ωn ⟨"b", [.deref, .deref]⟩ ⟨0, [.deref, .loan, .deref, .loan]⟩
      (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γn Ωn ⟨"b", [.deref, .deref]⟩
      ⟨0, [.deref, .loan, .deref, .loan]⟩ Ty.Opt (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : NestedCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_end 'r
  bcft_match
  all_goals
    bcf_end 'e
    bcf_clean
    bcf_end 'b
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem nestedCond_false : ¬ NestedCond := by
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ rfl
  · cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      simp [Env.pos, Env.lookup, List.findIdx?_cons] at hpos hlk
      subst hpos
      simp at hlk
      subst hlk
      rcases P₁ with _ | ⟨x, _ | ⟨x', P₁⟩⟩
      · cases hτ <;> simp_all
      · simp at hp; obtain ⟨rfl, rfl⟩ := hp
        cases hτ <;> simp_all
        rename_i h₄ _
        cases h₄ <;> simp_all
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
      rename_i h₄ _
      cases h₄ <;> simp_all
      cases hlp; simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.Nested.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.Nested.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.Nested.nestedCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nestedCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.Nested
