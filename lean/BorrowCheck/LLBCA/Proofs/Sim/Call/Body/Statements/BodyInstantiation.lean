module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyValidity

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem substFunDecl_subst {σ : BC.Subst} {f_d : BC.FunDecl}
    {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hlen : f_d.typeVars.length ≤ τs.length)
    (hscope : τ.typeVars ⊆ f_d.typeVars.toFinset) :
    (τ.substFunDecl f_d αs τs).subst σ =
      τ.substFunDecl f_d (αs.map σ.applyLft) (τs.map (BC.Value.subst σ)) := by
  have hlen' : f_d.binders.typeVars.length ≤ τs.length := by
    simpa only [BC.FunDecl.binders, List.length_map] using hlen
  have hs : τ.typeVars ⊆ f_d.binders.boundTypeVars := by
    simpa [BC.TypeDecl.boundTypeVars, BC.FunDecl.binders, Function.comp_def] using hscope
  simpa only [BC.Value.substFunDecl, List.map_map, Function.comp_def, Option.map_some,
    List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap, BC.LftVar.rename,
    BC.Subst.applyLft] using
    substDecl_subst (σ := σ) (αs := αs.map some) hlen' hs

theorem substFunDecl_subst_of_wellFormed {D : BC.DeclCtx} {σ : BC.Subst}
    {f_d : BC.FunDecl} {αs : List Lifetime} {τs : List BC.Value} {τ : BC.Value}
    (hlen : f_d.typeVars.length ≤ τs.length) (hw : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substFunDecl f_d αs τs).subst σ =
      τ.substFunDecl f_d (αs.map σ.applyLft) (τs.map (BC.Value.subst σ)) :=
  substFunDecl_subst hlen (fun a ha =>
    List.mem_toFinset.mpr (wellFormed_typeVars hw a ha))

theorem lftSubst_map (σ : BC.Subst) (f_d : BC.FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst (αs.map σ.applyLft) α = (f_d.lftSubst αs α).map σ.applyLft := by
  simp only [BC.FunDecl.lftSubst]
  cases hf : f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i => exact List.getElem?_map

/-! ### Opening function-pointer binders under a substitution -/

/-- A substitution whose types are closed is unchanged under a binder. -/
theorem _root_.BorrowCheck.BC.Subst.shift_eq_of_LC {σ : BC.Subst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) : σ.shift = σ := by
  rcases σ with ⟨l, t⟩
  simp only [BC.Subst.shift, BC.Subst.mk.injEq, true_and]
  funext a
  exact BC.Value.shiftLft_of_LC (t a) [] 0 (hσ a) (Nat.zero_le _)

/-- Opening a binder commutes with a substitution whose types are closed. -/
theorem _root_.BorrowCheck.BC.Value.subst_openLft {σ : BC.Subst}
    (hσ : ∀ a, (σ.ty a).ClosedIn []) (βs : List (Option Lifetime)) (τ : BC.Value) :
    ∀ k, (τ.openLft k βs).subst σ = (τ.subst σ).openLft k (βs.map (·.map σ.lft)) := by
  have hsh := BC.Subst.shift_eq_of_LC hσ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ k,
      (τ.openLft k βs).subst σ = (τ.subst σ).openLft k (βs.map (·.map σ.lft)))
    (motive_2 := fun τs => ∀ k,
      (τs.map (BC.Value.openLft k βs)).map (BC.Value.subst σ) =
        (τs.map (BC.Value.subst σ)).map (BC.Value.openLft k (βs.map (·.map σ.lft))))
    (t := τ)
  case lit | symbolic => intros; simp only [BC.Value.openLft, BC.Value.subst]
  case var =>
    intro a k
    simp only [BC.Value.openLft, BC.Value.subst]
    exact (BC.Value.openLft_of_LC _ _ [] k (hσ a) (Nat.zero_le _)).symm
  case tuple =>
    intro τs ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k]
  case mutBorrow =>
    intro α p q ihp ihq k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihq k, BC.LftVar.openLft_rename]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, BC.LftVar.openLft_rename]
  case box | bot =>
    intros
    rename_i ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihf k, BC.LftVar.openLft_rename]
  case resLoan =>
    intro α p q β f ihp ihq ihf k
    simp only [BC.Value.openLft, BC.Value.subst, ihp k, ihq k, ihf k,
      BC.LftVar.openLft_rename]
  case adt =>
    intro T αs τs ih k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, List.map_map, Function.comp_def,
      BC.LftVar.openLft_rename]
  case cons =>
    intro T n τs υs ih ihυ k
    simp only [BC.Value.openLft, BC.Value.subst, ih k, ihυ k]
  case fnPtr =>
    intro n C τs τ ihs ih k
    simp only [BC.Value.openLft, BC.Value.subst, hsh, ihs (k + 1), ih (k + 1),
      BC.LftVarConstraint.openLft_rename]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [BC.Value.openLft, BC.Value.subst, ih₀ k, ih₁ k]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs k
    simp only [List.map_cons, ih k, ihs k]

end BorrowCheck.LLBCA.Call

end
