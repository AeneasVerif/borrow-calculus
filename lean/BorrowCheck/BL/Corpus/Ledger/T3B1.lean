/- T3 B1, K-key with the share's lifetime equal to the borrow's: `p = &'e mut y; r = &mut *p; q = &'e p; end 'r;
   match *p; end 'e`. BC accepts it (`B1.borrowChecks`), and the variant with `q = &'a p`, `'a ≤ 'e`, `'e ≤ 'a` added and
   `'a` collapsed into `'e` before the `match` (`B1C.borrowChecks`): the `match` by Enter-SharedLoan('e),
   Deref-MutableBorrow, Enter-MutableLoan(∅); `end 'e` ends the share and the borrow at once. The fragment refuses the
   `match` only, in both: `frag_borrowChecks_of_match` under `B1Cond` (false at every `Γ`, `b1Cond_false`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T3.B1 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let p: &'e mut Opt;
    let r: &'r mut Opt;
    let q: &'e &'e mut Opt;

    p = &mut y;
    r = &mut *p;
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

namespace BorrowCheck.BL.Corpus.Ledger.T3.B1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'e
  bc_step with 'e 'e
  bc_fresh 'r
  bc_step with 'r 'r
  bc_step with 'e 'e
  bc_end 'r
  bc_step
  all_goals
    bc_end 'e
    bc_clean
    bc_step
    bc_run

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ω1 (pre rest : List (String × Ty)) : Env := ⟨pre ++ ([
  ("q", .shrBorrow (some (.free { name := "e" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] [])))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "e" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] []))))] ++ rest)⟩

open BorrowCheck.BC in
abbrev rest1 : List (String × Ty) :=
  [("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])), ("@out", .bot (.lit (.int .u32)))]

abbrev B1CondG (Γ : BorrowCheck.BC.LftCtx) (D : BorrowCheck.BC.DeclCtx) (Δ : BorrowCheck.BC.TyVarCtx)
    (T_d : BorrowCheck.BC.TypeDecl) (pre rest : List (String × BorrowCheck.BC.Ty)) : Prop :=
  BorrowCheck.BL.RulesI.Env.NoShrAt (Ω1 pre rest) ⟨pre.length + 2, [.loan, .deref, .loan]⟩ ∨
    BorrowCheck.BL.RulesI.MatchShrOk (BorrowCheck.BC.Env.PlaceProjF D) D Γ (Ω1 pre rest) ⟨"p", [.deref]⟩
      ⟨pre.length + 2, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    BorrowCheck.BL.RulesI.MatchOwnOk (BorrowCheck.BC.Env.PlaceProjF D) D Δ Γ (Ω1 pre rest) ⟨"p", [.deref]⟩
      ⟨pre.length + 2, [.loan, .deref, .loan]⟩ T_d (.adt "Opt" [] [])

abbrev B1Cond := B1CondG Γ1

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b1Cond_false (Γ : LftCtx) (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl) (pre rest : List (String × Ty))
    (hpre : ∀ b ∈ pre, b.fst ≠ "p") : ¬ B1CondG Γ D Δ T_d pre rest := by
  have hfind : List.findIdx? (fun x => x.fst == "p") (Ω1 pre rest).bindings = some (pre.length + 2) := by
    rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr (by simpa using hpre)]
    simp [List.findIdx?_cons, Nat.add_comm]
  have hlook : (Ω1 pre rest).lookup (pre.length + 2) = some (.shrLoan (some (.free { name := "e" }))
      (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] []) (.mutLoan none (.adt "Opt" [] [])))) := by
    simp [Env.lookup]
  rintro (h | ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, hok, _⟩ | ⟨π₁, a, τ_l, ss, hπ, hok, hlp⟩)
  · exact h _ hlook
  · rcases P₁ with _ | ⟨x, P₁⟩
    · cases hok with
      | base he hπ' hpos hlk hτ =>
        simp at he; obtain ⟨rfl, rfl⟩ := he
        rw [Env.pos, hfind] at hpos; cases hpos
        rw [hlook] at hlk; cases hlk
        clear hfind hlook hpre
        cases hτ <;> simp_all
    · simp at hp
  · simp only [Env.shrTail, hlook] at hπ hok hlp
    simp [afterShr, projCount] at hπ hok hlp
    cases hok with
    | base he hπ' hpos hlk hτ =>
      simp at he; obtain ⟨rfl, rfl⟩ := he
      rw [Env.pos, hfind] at hpos; cases hpos
      rw [hlook] at hlk; cases hlk
      clear hfind hlook hpre
      cases hτ <;> simp_all
      cases hlp

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B1Cond decls Fn.main.tyVarCtx Ty.Opt [] rest1) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_step with 'e 'e
  bcf_end 'r
  bcft_match
  all_goals
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B1.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B1.b1Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b1Cond_false

end BorrowCheck.BL.Corpus.Ledger.T3.B1

crate BorrowCheck.BL.Corpus.Ledger.T3.B1C begin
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
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T3.B1C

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
  bc_constraint 'a 'e
  bc_constraint 'e 'a
  bc_collapse 'a 'e
  bc_step
  all_goals
    bc_end 'e
    bc_clean
    bc_step
    bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match
    (h : ∀ Γ, BorrowCheck.BL.Corpus.Ledger.T3.B1.B1CondG Γ decls Fn.main.tyVarCtx Ty.Opt []
      BorrowCheck.BL.Corpus.Ledger.T3.B1.rest1) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcf_constraint 'a 'e
  bcf_constraint 'e 'a
  bcf_collapse 'a 'e
  bcft_match
  all_goals
    bcf_end 'e
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B1C.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T3.B1C.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

end BorrowCheck.BL.Corpus.Ledger.T3.B1C
