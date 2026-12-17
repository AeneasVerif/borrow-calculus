/- T4 B1, the insolvent K-key: `y = Opt::A(0); p = &'e mut y` (promise `Opt::A(u32)`); `p`'s current re-typed to `Opt`
   (Reorg-Subtype, Subtype-MutableBorrow); `r = &'m mut *p` (promise `Opt`); `q = &'a p`; `end 'm`;
   `match *p { A => { end 'e; end 'a; return }, B => abort }`. BC accepts it (`borrowChecks`): in branch A the match
   writes `Opt::A(u32)` into `p`'s current. The fragment only under `B1Cond` at the `match` (false, `b1Cond_false`).
   Controls, both refused at `end 'e` (`p_not_endable`): without the `match` (`B1NoMatch`, `Opt ≰ Opt::A(u32)`) and
   with the return in branch B (`B1EndB`, `Opt::B ≰ Opt::A(u32)`). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BL.Corpus.Ledger.T4Tac
import BorrowCheck.BC.Proofs.TransFree

crate BorrowCheck.BL.Corpus.Ledger.T4.B1 begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut Opt;

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
        @out = 0u32;
        return;
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T4.B1

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  bc_end 'e
  bc_end 'a
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC in
abbrev Γ1 : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev τe1 : Ty := .mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))

open BorrowCheck.BC in
abbrev Ω1 : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) τe1),
  ("r", .mutBorrow none (.adt "Opt" [] []) (.adt "Opt" [] [])),
  ("p", .shrLoan (some (.free { name := "a" })) τe1),
  ("y", .mutLoan (some (.free { name := "e" })) tyA),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match *p`. -/
abbrev B1Cond : Prop :=
  Env.NoShrAt Ω1 ⟨2, [.loan, .deref, .loan]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls Γ1 Ω1 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref, .loan]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx Γ1 Ω1 ⟨"p", [.deref]⟩ ⟨2, [.loan, .deref, .loan]⟩ Ty.Opt
      (.adt "Opt" [] [])

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : B1Cond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_step
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bcft_widen p
  bcf_fresh 'm
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "m" } : Lifetime)) (β := ({ name := "m" } : Lifetime))
    (τ_p := .adt "Opt" [] [])
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'm
  bcft_match
  bcf_end 'e
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem b1Cond_false : ¬ B1Cond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B1.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B1.b1Cond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms b1Cond_false

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T4.B1.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T4.B1

crate BorrowCheck.BL.Corpus.Ledger.T4.B1NoMatch begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut Opt;

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    q = &p;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T4.B1NoMatch

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'a 'e⟩ ['e].toFinset) ?_ Opt =
    BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_end 'e

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.mutLoan none (.adt "Opt" [] [])) := by
  refine .mutLoan (α := none) rfl ?_
  exact .adt (αs := []) (T_d := Ty.Opt) rfl rfl rfl rfl (by simp)

open BorrowCheck.BC in
theorem X_not_le_A_tf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ SubtypeTF decls Δ Γ Α (.adt "Opt" [] []) tyA := by
  intro h
  cases h <;> simp_all [DeclCtx.HasTypeDecl]
  obtain ⟨-, rfl⟩ := ‹"Opt" = _ ∧ Ty.Opt = _›
  exact absurd ‹Ty.Opt.constructors.length = 1› (by decide)

open BorrowCheck.BC in
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ Subtype decls Δ Γ Α (.mutLoan none (.adt "Opt" [] [])) tyA := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' <;> simp_all
  rename_i hs he ht
  obtain ⟨-, rfl⟩ := he
  subst ht
  exact X_not_le_A_tf Δ Γ Α hs

open BorrowCheck.BC in
/-- The type of `p` at `end 'e` is not endable once `'e` is dead: its current is not below its promise `Opt::A(u32)`. -/
theorem p_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] [])))) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.adt "Opt" [] []))) := by
    cases h <;> simp_all
  cases h₁ with
  | @mutBorrow _ α' _ _ e hs _ =>
    simp only [Ty.mutBorrow.injEq] at e
    obtain ⟨hα, rfl, rfl⟩ := e
    cases α' with
    | none => simp at hα
    | some c' =>
      simp at hα
      subst hα
      exact X_not_le_A Δ Γ ∅ (hs hd)
  | _ => simp_all

end BorrowCheck.BL.Corpus.Ledger.T4.B1NoMatch

crate BorrowCheck.BL.Corpus.Ledger.T4.B1EndB begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main() -> u32 {
    let y: Opt;
    let p: &'e mut Opt;
    let r: &'m mut Opt;
    let q: &'a &'e mut Opt;

    y = Opt::A(0u32);
    p = &mut y;
    r = &mut *p;
    q = &p;
    match *p {
      Opt::A => {
        abort;
      },
      Opt::B => {
        @out = 0u32;
        return;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T4.B1EndB

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'a 'e⟩ ['e].toFinset) ?_ Opt::#1() =
    BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_step
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime)) (τ_p := .cons "Opt" 0 [] [.lit (.int .u32)])
  bct_widen p
  bc_fresh 'm
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "m" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "m" } : BorrowCheck.BC.Lifetime)) (τ_p := .adt "Opt" [] [])
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'm
  bc_step
  bc_end 'e

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.mutLoan none (.cons "Opt" 1 [] [])) := by
  refine .mutLoan (α := none) rfl ?_
  exact .cons (T_d := Ty.Opt) rfl (by simp) (by bc_solve) rfl (by decide) (by rfl) rfl (by simp) (by simp)

open BorrowCheck.BC in
theorem X_not_le_A_tf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ SubtypeTF decls Δ Γ Α (.cons "Opt" 1 [] []) tyA := by
  intro h
  cases h <;> simp_all [DeclCtx.HasTypeDecl]; omega

open BorrowCheck.BC in
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ Subtype decls Δ Γ Α (.mutLoan none (.cons "Opt" 1 [] [])) tyA := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' <;> simp_all
  rename_i hs he ht
  obtain ⟨-, rfl⟩ := he
  subst ht
  exact X_not_le_A_tf Δ Γ Α hs

open BorrowCheck.BC in
/-- The type of `p` at `end 'e` is not endable once `'e` is dead: its current is not below its promise `Opt::A(u32)`. -/
theorem p_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.cons "Opt" 1 [] [])))) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "e" })) tyA (.mutLoan none (.cons "Opt" 1 [] []))) := by
    cases h <;> simp_all
  cases h₁ with
  | @mutBorrow _ α' _ _ e hs _ =>
    simp only [Ty.mutBorrow.injEq] at e
    obtain ⟨hα, rfl, rfl⟩ := e
    cases α' with
    | none => simp at hα
    | some c' =>
      simp at hα
      subst hα
      exact X_not_le_A Δ Γ ∅ (hs hd)
  | _ => simp_all

end BorrowCheck.BL.Corpus.Ledger.T4.B1EndB
