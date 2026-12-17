/- T7 L4, the control: L1's program (`T7.L1`) with `end 'e` BEFORE the `match`. Not T6 S3's program: there the
   `match *p` precedes `end 'e` and narrows `p`'s own current; here the borrow is insolvent when `'e` ends. BC refuses
   `end 'e` on both routes for `qt`: the ended `f` and `t`'s own copy both hold `&'e mut (Opt::A(u32) | ⌊∅ mut Opt⌋)`,
   whose current is not below its promise (`f_not_endable`, `t_not_endable`, `t_inner_not_endable`). -/
import BorrowCheck.BL.Corpus.Ledger.T7L1

namespace BorrowCheck.BL.Corpus.Ledger.T7.L4

open BorrowCheck.BL.Corpus.Ledger.T7.L1 (decls wellFormed' tyA τe τT)

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'c 'e⟩ ['e].toFinset) ?_ Opt = BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T4 in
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
  bc_end 'm
  bc_step
  bc_fresh 'f
  bc_step with 'f 'f
  bc_end 'f
  bc_fresh 'c
  bct_step_by BorrowCheck.BC.EvalRv.shrBorrowFresh (α := ({ name := "c" } : BorrowCheck.BC.Lifetime))
    (β := ({ name := "c" } : BorrowCheck.BC.Lifetime)) (π := ⟨2, []⟩)
  bc_end 'e

/--
error: bc_solve: cannot prove the equality
  BC.Ty.replaceDead (killSetB Γ⟨live 'c 'e⟩ ['e].toFinset) ?_ Opt = BC.Ty.fnPtr ?_ ?_ ?_ ?_
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
set_option maxHeartbeats 4000000 in
open BorrowCheck.BC.Tactics BorrowCheck.BL.Corpus.Ledger.T4 in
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
  bc_end 'm
  bc_step
  bc_fresh 'f
  bc_step with 'f 'f
  bc_end 'f
  bc_fresh 'c
  bc_step with 'c 'c
  bc_end 'e

open BorrowCheck.BC in
theorem X_wf (Δ : TyVarCtx) : Ty.WellFormed decls Δ (.mutLoan none (.adt "Opt" [] [])) := by
  refine .mutLoan (α := none) rfl ?_
  exact .adt (αs := []) (T_d := L1.Ty.Opt) rfl rfl rfl rfl (by simp)

open BorrowCheck.BC in
theorem X_not_le_A_tf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) : ¬ SubtypeTF decls Δ Γ Α (.adt "Opt" [] []) tyA := by
  intro h
  cases h <;> simp_all [DeclCtx.HasTypeDecl]
  obtain ⟨-, rfl⟩ := ‹"Opt" = _ ∧ L1.Ty.Opt = _›
  exact absurd ‹L1.Ty.Opt.constructors.length = 1› (by decide)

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
theorem τe_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable decls Δ Γ τe := by
  intro h
  cases h with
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

open BorrowCheck.BC in
theorem τT_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable decls Δ Γ τT := by
  intro h
  cases h with
  | tuple e hs =>
    simp only [Ty.tuple.injEq] at e
    subst e
    exact τe_not_endable Δ Γ hd (hs 0 (by simp))
  | _ => simp_all

open BorrowCheck.BC in
/-- The ended `&'f mut t` (on both routes). -/
theorem f_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) :
    ¬ Ty.Endable decls Δ Γ (.mutBorrow none τT τT) := by
  intro h
  cases h with
  | @mutBorrow _ _ _ _ e _ hc =>
    simp only [Ty.mutBorrow.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact τT_not_endable Δ Γ hd hc
  | _ => simp_all

open BorrowCheck.BC in
/-- `t` with `qt` at the base: `⌊α ⌊∅ mut τT⌋⌋`. -/
theorem t_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" })) (α : Option LftVar) :
    ¬ Ty.Endable decls Δ Γ (.shrLoan α (.mutLoan none τT)) := by
  intro h
  cases h with
  | shrLoan e hc =>
    simp only [Ty.shrLoan.injEq] at e
    obtain ⟨-, rfl⟩ := e
    cases hc with
    | mutLoan e hc' =>
      simp only [Ty.mutLoan.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact τT_not_endable Δ Γ hd hc'
    | _ => simp_all
  | _ => simp_all

open BorrowCheck.BC in
/-- `t` with `qt` inside the ended loan: `⌊∅ mut ⌊α τT⌋⌋`. -/
theorem t_inner_not_endable (Δ : TyVarCtx) (Γ : LftCtx) (hd : LftDead Γ (some { name := "e" }))
    (α : Option LftVar) : ¬ Ty.Endable decls Δ Γ (.mutLoan none (.shrLoan α τT)) := by
  intro h
  cases h with
  | mutLoan e hc =>
    simp only [Ty.mutLoan.injEq] at e
    obtain ⟨-, rfl⟩ := e
    cases hc with
    | shrLoan e hc' =>
      simp only [Ty.shrLoan.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact τT_not_endable Δ Γ hd hc'
    | _ => simp_all
  | _ => simp_all

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L4.f_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms f_not_endable

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L4.t_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t_not_endable

/--
info: 'BorrowCheck.BL.Corpus.Ledger.T7.L4.t_inner_not_endable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms t_inner_not_endable

end BorrowCheck.BL.Corpus.Ledger.T7.L4
