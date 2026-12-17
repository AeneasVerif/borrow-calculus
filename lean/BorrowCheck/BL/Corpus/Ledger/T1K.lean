/- T1 K-key: `p = &mut y; r = &mut *p; q = &p; end 'r; match *p; end 'e; end 'a`. BC accepts it (`borrowChecks`):
   `end 'r` without a clean before the `match`, so that `*p` is reached by Enter-SharedLoan('a), Deref-MutableBorrow,
   Enter-MutableLoan(∅); `end 'e` and `end 'a` one at a time. The fragment refuses the `match` only:
   `frag_borrowChecks_of_match` under `KCond` (false, `kCond_false`), shared with K-key′, K-key + move, K-key + reshare. -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac

crate BorrowCheck.BL.Corpus.Ledger.T1.K begin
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

namespace BorrowCheck.BL.Corpus.Ledger.T1.K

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
  bc_step
  all_goals
    bc_end 'e
    bc_clean
    bc_end 'a
    bc_clean
    bc_step
    bc_run

end BorrowCheck.BL.Corpus.Ledger.T1.K

namespace BorrowCheck.BL.Corpus.Ledger.T1

open BorrowCheck.BC in
abbrev Γk : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev Ωk (pre rest : List (String × Ty)) : Env := ⟨pre ++ ([
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] [])))),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (.adt "Opt" [] [])
    (.mutLoan none (.adt "Opt" [] []))))] ++ rest)⟩

open BorrowCheck.BC in
abbrev restK : List (String × Ty) :=
  [("y", .mutLoan (some (.free { name := "e" })) (.adt "Opt" [] [])), ("@out", .bot (.lit (.int .u32)))]

/-- The premise the fragment adds to Eval-Match-Adt at `match *p` in the K-key state. -/
abbrev KCond (D : BorrowCheck.BC.DeclCtx) (Δ : BorrowCheck.BC.TyVarCtx) (T_d : BorrowCheck.BC.TypeDecl)
    (pre rest : List (String × BorrowCheck.BC.Ty)) : Prop :=
  BorrowCheck.BL.RulesI.Env.NoShrAt (Ωk pre rest) ⟨pre.length + 2, [.loan, .deref, .loan]⟩ ∨
    BorrowCheck.BL.RulesI.MatchShrOk (BorrowCheck.BC.Env.PlaceProjF D) D Γk (Ωk pre rest) ⟨"p", [.deref]⟩
      ⟨pre.length + 2, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    BorrowCheck.BL.RulesI.MatchOwnOk (BorrowCheck.BC.Env.PlaceProjF D) D Δ Γk (Ωk pre rest) ⟨"p", [.deref]⟩
      ⟨pre.length + 2, [.loan, .deref, .loan]⟩ T_d (.adt "Opt" [] [])

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem kCond_false (D : DeclCtx) (Δ : TyVarCtx) (T_d : TypeDecl) (pre rest : List (String × Ty))
    (hpre : ∀ b ∈ pre, b.fst ≠ "p") : ¬ KCond D Δ T_d pre rest := by
  have hfind : List.findIdx? (fun x => x.fst == "p") (Ωk pre rest).bindings = some (pre.length + 2) := by
    rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr (by simpa using hpre)]
    simp [List.findIdx?_cons, Nat.add_comm]
  have hlook : (Ωk pre rest).lookup (pre.length + 2) = some (.shrLoan (some (.free { name := "a" }))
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

end BorrowCheck.BL.Corpus.Ledger.T1

namespace BorrowCheck.BL.Corpus.Ledger.T1.K

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : KCond decls Fn.main.tyVarCtx Ty.Opt [] restK) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'e
  bcf_step with 'e 'e
  bcf_fresh 'r
  bcf_step with 'r 'r
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'r
  bcft_match
  all_goals
    bcf_end 'e
    bcf_clean
    bcf_end 'a
    bcf_clean
    bcf_step
    bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.K.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.K.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T1.kCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BorrowCheck.BL.Corpus.Ledger.T1.kCond_false

end BorrowCheck.BL.Corpus.Ledger.T1.K
