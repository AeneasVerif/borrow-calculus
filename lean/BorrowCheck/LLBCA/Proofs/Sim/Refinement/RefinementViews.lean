module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem toBC_set_eq {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (heq : new.toBC = old.toBC) :
    (vs.set i new).map Value.toBC = vs.map Value.toBC := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simp only [List.getElem_map, List.getElem_set_self,
      (List.getElem?_eq_some_iff.mp hget).2, heq]
  · simp [Ne.symm hji]

/-- Replacing a physical subvalue by an equal BC image preserves the complete
    image, including under opaque retained nodes and hidden loans. -/
theorem Write.toBC_congr {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : new.toBC = old.toBC) : target.toBC = source.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      simp only [Value.toBC, hb]
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true => simp only [Value.toBC, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, hb]
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC, toBC_set_eq hget hb]
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]
      | true => simp only [Value.toBC, toBC_set_eq hget hb]
  | @fieldVariants source new target inner inner' T n τs vs V i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC, toBC_set_eq hget hb]

private theorem initLfts_set_eq :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old → new.initLfts = old.initLfts →
      Values.initLfts (vs.set i new) = Values.initLfts vs
  | [], _, _, _, hget, _ => by simp at hget
  | v :: vs, 0, old, new, hget, heq => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [List.set_cons_zero, Values.initLfts, heq]
  | v :: vs, i + 1, old, new, hget, heq => by
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set_cons_succ, Values.initLfts, initLfts_set_eq hget heq]

/-- Replacing a physical subvalue by one with the same initial lifetimes preserves
    the initial lifetimes of the complete value. -/
theorem Write.initLfts_congr {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : new.initLfts = old.initLfts) : target.initLfts = source.initLfts := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih | deadShrBorrow hv hP hout hinner ih | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.initLfts]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      simp only [Value.initLfts, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases res <;> simp only [Value.initLfts, hb]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.initLfts, initLfts_set_eq hget hb]
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false => simp only [Value.initLfts]
      | true => simp only [Value.initLfts, initLfts_set_eq hget hb]
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.initLfts, initLfts_set_eq hget hb]

private theorem CompatType.borrow_views {D : BC.DeclCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' σ : BC.Ty}
    {α : Option Lifetime}
    (hcurrent : BC.Compat D τ' τ)
    (h : CompatType D (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    CompatType D (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  simp only [CompatType, Value.toBC] at h ⊢
  exact BC.Compat.trans (.shrBorrow rfl rfl hcurrent) h

private theorem SharedSubtypeVT.borrow_views_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {σ : BC.Ty}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ v σ) :
    ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' : BC.Ty}
      {α : Option Lifetime},
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      τ'₀.WellFormed D Δ.toBC →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.Compat D τ' τ →
      SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  induction h with
  | shrBorrow hv hσ hge hs =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
      exact .shrBorrow rfl hσ hge (BC.SharedSubtype.trans hD hwf hsub hs)
  | @mutLoanRight Γ v σ β σ' hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .mutLoanRight hσ (ih heq hwf (hsub.kill_mono β) hcurrent)
  | shrLoanRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .shrLoanRight hσ (ih heq hwf hsub hcurrent)
  | resLoanDeadRight hσ hd hpc hcf h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resLoanDeadRight hσ hd hpc hcf (ih heq hwf hsub hcurrent)
  | resBorrowRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resBorrowRight hσ (ih heq hwf hsub hcurrent)
  | bot hσ hc =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .bot hσ (hc.borrow_views hcurrent)
  | mutBorrowDeadRight hσ hd hc =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .mutBorrowDeadRight hσ hd (hc.borrow_views hcurrent)
  | shrBorrowDeadRight hσ hd hc =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .shrBorrowDeadRight hσ hd (hc.borrow_views hcurrent)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | deadMutBorrowEnter hv | deadShrBorrowEnter hv
  | adt hv | folded hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv | variants hv | consVariants hv | variantsAdt hv
  | variantsCons hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq

/-- Decreasing a shared borrow's initial view preserves every old shared
    typing, including derivations that enter killed lifetime contexts. -/
theorem SharedSubtypeVT.initial_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ'₀ τ σ : BC.Ty} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf : τ'₀.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ'₀ α τ) σ :=
  h.borrow_views_aux hD rfl hwf hsub (.refl)

/-- Current-view refinement leaves the initial view available to shared typing;
    compatibility-only typing rules transport through the refined BC image. -/
theorem SharedSubtypeVT.current_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' σ : BC.Ty} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf₀ : τ₀.WellFormed D Δ.toBC)
    (hwf' : τ'.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (h : SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ (.shrBorrow ℓ α₀ τ₀ α τ') σ :=
  h.borrow_views_aux hD rfl hwf₀ (.refl) (hsub.toCompat hD hwf')

end BorrowCheck.LLBCA

end
