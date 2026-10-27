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
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | ghost hv hP hout hinner ih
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some αs => simp only [Value.toBC]
      | true => simp only [Value.toBC, toBC_set_eq hget hb]

private theorem CompatType.borrow_views {D : BC.DeclCtx}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' σ : BC.Value}
    {α : Option Lifetime}
    (hcurrent : BC.Compat D τ' τ)
    (h : CompatType D (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    CompatType D (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  simp only [CompatType, Value.toBC] at h ⊢
  exact BC.Compat.trans (.shrBorrow rfl rfl hcurrent) h

private theorem SharedSubtypeVT.borrow_views_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {σ : BC.Value} (h : SharedSubtypeVT D Δ Γ m v σ) :
    ∀ {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      m.IsShared →
      v = .shrBorrow ℓ α₀ τ₀ α τ →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.Compat D τ' τ →
      SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ τ'₀ α τ') σ := by
  induction h with
  | shrBorrow hv hσ hge hs =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      rw [hv] at heq
      cases heq
      have hshare : ∀ {m : BC.ExtSubtypeMode} (β : Option Lifetime), m.IsShared →
          (m.share β).IsShared := by
        intro m β hm
        simp only [BC.ExtSubtypeMode.share, hm.ne_fnptr, if_false]
        exact Or.inr ⟨β, rfl⟩
      rename_i _ _ _ _ _ a₀ _ _ _ _ _
      exact .shrBorrow rfl hσ hge (BC.ExtSubtype.trans_ext
        (.shrBorrow (β := some a₀) rfl rfl (BC.LftLe.refl rfl)
          ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
          (by rw [BC.ExtLftCtx.seal_ext]; exact BC.SharedSubtype.toExt (hshare (some a₀) hm) hsub))
        hs)
  | @mutLoanRight Γ m v σ β σ' hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      exact .mutLoanRight hσ (ih (Or.inl rfl) heq
        (by rw [LftCtx.kill_toLftCtx]; exact hsub.kill_mono β) hcurrent)
  | shrLoanRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      exact .shrLoanRight hσ (ih hm heq hsub hcurrent)
  | mutLoanRightExists hσ hmρ h hs ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      exact .mutLoanRightExists hσ hmρ (ih hm heq hsub hcurrent) hs
  | resLoanDeadRight hσ hd hpc hcf h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      exact .resLoanDeadRight hσ hd hpc hcf (ih hm heq hsub hcurrent)
  | resBorrowRight hσ h ih =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      exact .resBorrowRight hσ (ih hm heq hsub hcurrent)
  | bot hσ hc =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      rw [heq] at hc
      exact .bot hσ (hc.borrow_views hcurrent)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | fnPtr hv
  | mutBorrowExists hv | cyclicMutBorrowExists hv | deadMutBorrowExists hv
  | mutLoanExists hv | virtualMutLoanExists hv | fakeMutLoanExists hv
  | resBorrowExists hv | cyclicResBorrowExists hv | resLoanExists hv
  | cyclicResLoanExists hv | adtView hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      rw [hv] at heq
      cases heq
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | ghost hv
  | activatedResBorrowSkip hv =>
      intro ℓ α₀ τ₀ τ'₀ τ τ' α hm heq hsub hcurrent
      rw [hv] at heq
      cases heq

/-- Decreasing a shared borrow's initial view preserves every old shared
    typing, including derivations that enter killed lifetime contexts. -/
theorem SharedSubtypeVT.initial_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ'₀ τ σ : BC.Value} {α : Option Lifetime} (hm : m.IsShared)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (h : SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ τ'₀ α τ) σ :=
  h.borrow_views_aux hm rfl hsub (.refl rfl)

/-- Current-view refinement leaves the initial view available to shared typing;
    compatibility-only typing rules transport through the refined BC image. -/
theorem SharedSubtypeVT.current_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' σ : BC.Value} {α : Option Lifetime} (hm : m.IsShared)
    (hD : D.WellFormed) (hwf' : τ'.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (h : SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ m (.shrBorrow ℓ α₀ τ₀ α τ') σ :=
  h.borrow_views_aux hm rfl (.refl rfl) (hsub.toCompat hD hwf')

end BorrowCheck.LLBCA

end
