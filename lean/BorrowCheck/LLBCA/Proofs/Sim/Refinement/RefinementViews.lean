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
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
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
  | @fieldAdt source new target inner inner' T n cons αs τs vs i P Q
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
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' σ : BC.Value}
    {α : Option Lifetime}
    (hcurrent : BC.Compat D τ' τ)
    (h : CompatType D (.shrBorrow ℓ P α₀ τ₀ α τ) σ) :
    CompatType D (.shrBorrow ℓ P α₀ τ'₀ α τ') σ := by
  simp only [CompatType, Value.toBC] at h ⊢
  exact BC.Compat.trans (.shrBorrow rfl rfl hcurrent) h

private theorem SharedSubtypeVT.borrow_views_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {S : SymbolFacts} {v : Value} {σ : BC.Value}
    (hD : D.WellFormed) (h : SharedSubtypeVT D Δ Γ S v σ) :
    ∀ {ℓ : LoanId} {P : Projs} {α₀ : Lifetime} {τ₀ τ'₀ τ τ' : BC.Value}
      {α : Option Lifetime},
      v = .shrBorrow ℓ P α₀ τ₀ α τ →
      τ'₀.WellFormed D Δ.toBC →
      BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀ →
      BC.Compat D τ' τ →
      SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ τ'₀ α τ') σ := by
  induction h with
  | shrBorrow hv hσ hge hs hw =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
      exact .shrBorrow rfl hσ hge
        (BC.SharedSubtype.transRule (ResolvedSharedSubtype.of_sharedSubtype hD _ hsub hwf) hs) hw
  | @mutLoanRight Γ S v σ β σ' hσ h ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .mutLoanRight hσ (ih heq hwf (hsub.kill_mono β) hcurrent)
  | shrLoanRight hσ h ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .shrLoanRight hσ (ih heq hwf hsub hcurrent)
  | resLoanDeadRight hσ hd hpc hcf h ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resLoanDeadRight hσ hd hpc hcf (ih heq hwf hsub hcurrent)
  | resBorrowDeadRight hσ h ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .resBorrowDeadRight hσ (ih heq hwf hsub hcurrent)
  | bot hσ hc =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .bot hσ (hc.borrow_views hcurrent)
  | mutBorrowDeadRight hσ hd hc =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .mutBorrowDeadRight hσ hd (hc.borrow_views hcurrent)
  | shrBorrowDeadRight hσ hd hc =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [heq] at hc
      exact .shrBorrowDeadRight hσ hd (hc.borrow_views hcurrent)
  | lit hv | var hv | tuple hv | mutBorrow hv | cyclicMutBorrow hv
  | deadMutBorrow hv | deadMutBorrowSkip hv | deadShrBorrow hv
  | deadShrBorrowSkip hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | box hv | botBot hv | botEnter hv | adt hv | cons hv | shrLoanLeft hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq
  | ifThenElseKnownIntroTrue hσ hg h hc hw ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .ifThenElseKnownIntroTrue hσ hg (ih heq hwf hsub hcurrent) hc hw
  | ifThenElseKnownIntroFalse hσ hg h hc hw ih =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      exact .ifThenElseKnownIntroFalse hσ hg (ih heq hwf hsub hcurrent) hc hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv =>
      intro ℓ P α₀ τ₀ τ'₀ τ τ' α heq hwf hsub hcurrent
      rw [hv] at heq
      cases heq

/-- Decreasing a shared borrow's initial view preserves every old shared
    typing, including derivations that enter killed lifetime contexts. -/
theorem SharedSubtypeVT.initial_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ'₀ τ σ : BC.Value} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf : τ'₀.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ'₀ τ₀)
    (h : SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ τ'₀ α τ) σ :=
  h.borrow_views_aux hD rfl hwf hsub (.refl rfl)

/-- Current-view refinement leaves the initial view available to shared typing;
    compatibility-only typing rules transport through the refined BC image. -/
theorem SharedSubtypeVT.current_view {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ τ' σ : BC.Value} {α : Option Lifetime}
    (hD : D.WellFormed) (hwf₀ : τ₀.WellFormed D Δ.toBC)
    (hwf' : τ'.WellFormed D Δ.toBC)
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ' τ)
    (h : SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ τ₀ α τ) σ) :
    SharedSubtypeVT D Δ Γ S (.shrBorrow ℓ P α₀ τ₀ α τ') σ :=
  h.borrow_views_aux hD rfl hwf₀ (.refl rfl) (hsub.toCompat hD hwf')

end BorrowCheck.LLBCA

end
