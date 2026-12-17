/- T8 R1, B7-K: `r = &'b y; p = &'e mut r` (promise `&'b Opt::A(u32)`); `q = &'a p`; `match **p`, in branch A `end 'e`
   while `'a` and `'b` live, then `match *r` (keeps `'b` live). BC accepts it (`borrowChecks`): the `match` writes
   `&'b Opt::A(u32)` into the current of `p`'s `&mut`, under `p`'s own shared loan. The fragment only under `KCond`
   (false, `kCond_false`). Controls, refused at `end 'e` while `'b` lives (`p_not_endable`): without the `match`
   (`KNoMatch`) and with the completion in branch B (`KEndB`). Without the later use of `'b`, no `match` is needed:
   `KFree` ends `'b` first (accepted). -/
import BorrowCheck.BC.Syntax.Elab
import BorrowCheck.BC.Tactics.WellFormed
import BorrowCheck.BC.Tactics.Driver
import BorrowCheck.BL.Typing.FragTac.Tactic
import BorrowCheck.BL.Corpus.Ledger.T1Tac
import BorrowCheck.BC.Proofs.TransFree
import BorrowCheck.BL.Corpus.Ledger.T8Shape

crate BorrowCheck.BL.Corpus.Ledger.T8.K begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let r: &'b Opt;
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    r = &y;
    p = &mut r;
    q = &p;
    match *(*p) {
      Opt::A => {
        match *r {
          Opt::A => {
            @out = 0u32;
            return;
          },
          Opt::B => {
            abort;
          },
        }
      },
      Opt::B => {
        abort;
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T8.K

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_end 'e
  bc_step
  bc_end 'a
  bc_end 'b
  bc_clean
  bc_step
  bc_run

open BorrowCheck.BC in
abbrev ΓK : LftCtx := Tactics.LftCtx.ofLists [{ name := "a" }, { name := "b" }, { name := "e" }] [] [] (by decide) (by decide)

open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
abbrev refB (τ : Ty) : Ty := .shrBorrow (some (.free { name := "b" })) τ

open BorrowCheck.BC in
abbrev ΩK : Env := ⟨[
  ("q", .shrBorrow (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (refB tyA) (refB (.adt "Opt" [] [])))),
  ("p", .shrLoan (some (.free { name := "a" })) (.mutBorrow (some (.free { name := "e" })) (refB tyA) (refB (.adt "Opt" [] [])))),
  ("r", .mutLoan (some (.free { name := "e" })) (refB tyA)),
  ("y", .shrLoan (some (.free { name := "b" })) (.adt "Opt" [] [])),
  ("@out", .bot (.lit (.int .u32)))]⟩

open BorrowCheck.BC BorrowCheck.BL.RulesI in
/-- The premise the fragment adds to Eval-Match-Adt at `match **p`. -/
abbrev KCond : Prop :=
  Env.NoShrAt ΩK ⟨1, [.loan, .deref, .deref]⟩ ∨
    MatchShrOk (Env.PlaceProjF decls) decls ΓK ΩK ⟨"p", [.deref, .deref]⟩ ⟨1, [.loan, .deref, .deref]⟩ (.adt "Opt" [] []) ∨
    MatchOwnOk (Env.PlaceProjF decls) decls Fn.main.tyVarCtx ΓK ΩK ⟨"p", [.deref, .deref]⟩ ⟨1, [.loan, .deref, .deref]⟩
      Ty.Opt (.adt "Opt" [] [])

set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks_of_match (h : KCond) : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcft_match
  bcf_end 'e
  bcf_step
  bcf_end 'a
  bcf_end 'b
  bcf_clean
  bcf_step
  bcf_run

open BorrowCheck.BC BorrowCheck.BL.RulesI in
theorem kCond_false : ¬ KCond := by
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
info: 'BorrowCheck.BL.Corpus.Ledger.T8.K.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.K.frag_borrowChecks_of_match' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks_of_match

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.K.kCond_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kCond_false

end BorrowCheck.BL.Corpus.Ledger.T8.K

crate BorrowCheck.BL.Corpus.Ledger.T8.KNoMatch begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let r: &'b Opt;
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    r = &y;
    p = &mut r;
    q = &p;
    match *r {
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

namespace BorrowCheck.BL.Corpus.Ledger.T8.KNoMatch

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove
  'b ∉ (killSetB Γ⟨live 'a 'b 'e⟩ ['e].toFinset).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'e


open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
theorem opt_two (T_d : TypeDecl) (h : decls.HasTypeDecl "Opt" T_d) : T_d.constructors.length ≠ 1 := by
  simp [DeclCtx.HasTypeDecl] at h; subst h; decide

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] [])) :=
  by
  refine .shrBorrow (α := some { name := "b" }) rfl ?_
  exact .adt (αs := []) (T_d := Ty.Opt) rfl rfl rfl rfl (by simp)

open BorrowCheck.BC in
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (hb : ¬ LftDead Γ (some { name := "b" })) :
    ¬ Subtype decls Δ Γ ∅ (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))
      (.shrBorrow (some (.free { name := "b" })) tyA) := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' with
  | shrBorrow e0 e1 _ hss =>
    simp only [Ty.shrBorrow.injEq] at e0 e1
    obtain ⟨-, rfl⟩ := e0
    obtain ⟨-, rfl⟩ := e1
    exact T8.not_le_of_isCons "Opt" 0 opt_two (by simp [T8.IsCons]) (by simp [T8.IsCons]) hss
  | @shrBorrowDeadRight _ _ _ _ α' _ e1 hd _ _ =>
    simp only [Ty.shrBorrow.injEq] at e1
    obtain ⟨hα, -⟩ := e1
    cases α' with
    | none => simp at hα
    | some c => simp at hα; subst hα; exact hb hd
  | _ => simp_all

open BorrowCheck.BC in
/-- `p`'s type at `end 'e` while `'b` lives is not endable: the current `&'b .adt "Opt" [] []` is not below the promise. -/
theorem p_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" }))
    (hb : ¬ LftDead Γ (some { name := "b" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.mutBorrow (some (.free { name := "e" }))
      (.shrBorrow (some (.free { name := "b" })) tyA) (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] [])))) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "e" }))
      (.shrBorrow (some (.free { name := "b" })) tyA) (.shrBorrow (some (.free { name := "b" })) (.adt "Opt" [] []))) := by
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
      exact X_not_le_A Δ Γ hb (hs hd)
  | _ => simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.KNoMatch.p_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p_not_endable

end BorrowCheck.BL.Corpus.Ledger.T8.KNoMatch

crate BorrowCheck.BL.Corpus.Ledger.T8.KEndB begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let r: &'b Opt;
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    r = &y;
    p = &mut r;
    q = &p;
    match *(*p) {
      Opt::A => {
        abort;
      },
      Opt::B => {
        match *r {
          Opt::A => {
            @out = 0u32;
            return;
          },
          Opt::B => {
            abort;
          },
        }
      },
    }
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T8.KEndB

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

/--
error: bc_solve: cannot prove
  'b ∉ (killSetB Γ⟨live 'a 'b 'e⟩ ['e].toFinset).live
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
example : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_step
  bc_end 'e


open BorrowCheck.BC in
abbrev tyA : Ty := .cons "Opt" 0 [] [.lit (.int .u32)]

open BorrowCheck.BC in
theorem opt_two (T_d : TypeDecl) (h : decls.HasTypeDecl "Opt" T_d) : T_d.constructors.length ≠ 1 := by
  simp [DeclCtx.HasTypeDecl] at h; subst h; decide

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.shrBorrow (some (.free { name := "b" })) (.cons "Opt" 1 [] [])) :=
  by
  refine .shrBorrow (α := some { name := "b" }) rfl ?_
  exact .cons (T_d := Ty.Opt) rfl (by simp) (by bc_solve) rfl (by decide) (by rfl) rfl (by simp) (by simp)

open BorrowCheck.BC in
theorem X_not_le_A (Δ : TyVarCtx) (Γ : LftCtx) (hb : ¬ LftDead Γ (some { name := "b" })) :
    ¬ Subtype decls Δ Γ ∅ (.shrBorrow (some (.free { name := "b" })) (.cons "Opt" 1 [] []))
      (.shrBorrow (some (.free { name := "b" })) tyA) := by
  intro h
  have h' := h.toTransFree wellFormed' (X_wf Δ)
  clear h
  cases h' with
  | shrBorrow e0 e1 _ hss =>
    simp only [Ty.shrBorrow.injEq] at e0 e1
    obtain ⟨-, rfl⟩ := e0
    obtain ⟨-, rfl⟩ := e1
    exact T8.not_le_of_isCons "Opt" 0 opt_two (by simp [T8.IsCons]) (by simp [T8.IsCons]) hss
  | @shrBorrowDeadRight _ _ _ _ α' _ e1 hd _ _ =>
    simp only [Ty.shrBorrow.injEq] at e1
    obtain ⟨hα, -⟩ := e1
    cases α' with
    | none => simp at hα
    | some c => simp at hα; subst hα; exact hb hd
  | _ => simp_all

open BorrowCheck.BC in
/-- `p`'s type at `end 'e` while `'b` lives is not endable: the current `&'b .cons "Opt" 1 [] []` is not below the promise. -/
theorem p_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" }))
    (hb : ¬ LftDead Γ (some { name := "b" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.mutBorrow (some (.free { name := "e" }))
      (.shrBorrow (some (.free { name := "b" })) tyA) (.shrBorrow (some (.free { name := "b" })) (.cons "Opt" 1 [] [])))) := by
  intro h
  have h₁ : Ty.Endable decls Δ Γ (.mutBorrow (some (.free { name := "e" }))
      (.shrBorrow (some (.free { name := "b" })) tyA) (.shrBorrow (some (.free { name := "b" })) (.cons "Opt" 1 [] []))) := by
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
      exact X_not_le_A Δ Γ hb (hs hd)
  | _ => simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.KEndB.p_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p_not_endable

end BorrowCheck.BL.Corpus.Ledger.T8.KEndB

crate BorrowCheck.BL.Corpus.Ledger.T8.KFree begin
  enum Opt has Move {
    A(u32),
    B,
  }

  fn main(y: Opt) -> u32 {
    let r: &'b Opt;
    let p: &'e mut &'b Opt;
    let q: &'a &'e mut &'b Opt;

    r = &y;
    p = &mut r;
    q = &p;
    @out = 0u32;
    return;
  }
end

namespace BorrowCheck.BL.Corpus.Ledger.T8.KFree

open BorrowCheck.BC.Tactics in
theorem wellFormed' : decls.WellFormed := by bc_wf

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics in
theorem borrowChecks : decls.BorrowChecks := by
  bc_borrow_checks using wellFormed'
  bc_fresh 'b
  bc_step with 'b 'b
  bc_fresh 'e
  bct_step_by BorrowCheck.BC.EvalRv.mutBorrow (α := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "e" } : BorrowCheck.BC.Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bc_fresh 'a
  bc_step with 'a 'a
  bc_end 'b
  bc_end 'e
  bc_end 'a
  bc_clean
  bc_step
  bc_run

set_option maxHeartbeats 4000000 in
open BorrowCheck.BC BorrowCheck.BC.Tactics.Frag in
theorem frag_borrowChecks : decls.FragChecks := by
  bcf_frag_checks using wellFormed'
  bcf_fresh 'b
  bcf_step with 'b 'b
  bcf_fresh 'e
  bcf_step_by EvalRvF.mutBorrow (α := ({ name := "e" } : Lifetime)) (β := ({ name := "e" } : Lifetime))
    (τ_p := .shrBorrow (some (.free { name := "b" })) (.cons "Opt" 0 [] [.lit (.int .u32)]))
  bcf_fresh 'a
  bcf_step with 'a 'a
  bcf_end 'b
  bcf_end 'e
  bcf_end 'a
  bcf_clean
  bcf_step
  bcf_run

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.KFree.borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borrowChecks

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T8.KFree.frag_borrowChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frag_borrowChecks

end BorrowCheck.BL.Corpus.Ledger.T8.KFree
