module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlaceAgreement

@[expose] public section

namespace BorrowCheck.LLBCA

/- As `placeEval_adt_agree_aux`, for set-of-variants endpoints: induct on the first finite
   derivation, keeping its set-of-variants shape as an equation in the motive. This excludes stopping at a transparent wrapper, while the
   environment uniqueness fields identify the recursive states of both jumps. -/
private theorem placeEval_variants_agree_aux
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {pre : Path} {v : Value} {P : BC.Projs} {k₁ : Capa} {w₁ : Value} {π₁ : Path}
    (h₁ : PlaceEval Γ' Ω pre v P k₁ w₁ π₁) :
    ∀ {T₁ : String} {n₁ : Nat} {τs₁ : List BC.Ty} {vs₁ : List Value}
      {V₁ : List (Option (List BC.Ty))},
      w₁ = .variants T₁ n₁ τs₁ vs₁ V₁ →
      ∀ {k₂ : Capa} {T₂ : String} {n₂ : Nat} {τs₂ : List BC.Ty} {vs₂ : List Value}
        {V₂ : List (Option (List BC.Ty))} {π₂ : Path},
        PlaceEval Γ' Ω pre v P k₂ (.variants T₂ n₂ τs₂ vs₂ V₂) π₂ →
        w₁ = .variants T₂ n₂ τs₂ vs₂ V₂ ∧ π₁ = π₂ := by
  induction h₁ with
  | base hP hv =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => exact ⟨hv.symm, rfl⟩
      | derefBox hv hP hrec => cases hv
      | derefMutBorrow hv hP hk hrec => cases hv
      | derefPinnedMutBorrow hv hP hk hrec => cases hv
      | derefMutBorrowDerefCapa hv hP hk hle hrec => cases hv
      | enterSharedLoan hv hk hrec => cases hv
      | enterVirtualMutLoan hv hk hrec => cases hv
      | enterFakeMutLoan hv hrec => cases hv
      | cyclicMutLoan hv hr hrec => cases hv
      | enterVirtualBottom hv hrec => cases hv
      | fieldTuple hv hi hP hrec => cases hv
      | fieldAdt hv hi hP hrec => cases hP
      | fieldVariants hv hi hP hrec => cases hP
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefBox hv hP hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | derefBox hv hP hrec =>
          cases hv
          cases hP
          exact ih rfl hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefMutBorrow hv hP hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | derefPinnedMutBorrow hv hP hk hrec => cases hv
      | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec =>
          cases hv
          cases hP
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefPinnedMutBorrow hv hP hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | derefPinnedMutBorrow hv hP hk hrec =>
          cases hv
          cases hP
          exact ih rfl hrec
      | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec => cases hv
      | derefBox hv hP hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefMutBorrowDerefCapa hv hP hk hle hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | derefPinnedMutBorrow hv hP hk hrec => cases hv
      | derefMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec =>
          cases hv
          cases hP
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | derefShrBorrow hv hloan hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | derefShrBorrow hv hloan₂ hk hrec =>
          cases hv
          have hpath := hwf.loanUnique hloan hloan₂ rfl rfl
          cases hpath
          have hvalue := EnvRead.det hloan hloan₂
          cases hvalue
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterSharedLoan hv hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterSharedLoan hv hk hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterVirtualMutLoan hv hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterVirtualMutLoan hv hk hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterFakeMutLoan hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterFakeMutLoan hv hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | cyclicMutLoan hv hborrow hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | cyclicMutLoan hv hborrow₂ hrec =>
          cases hv
          have hpath := hwf.borrowUnique hborrow hborrow₂ rfl rfl
          cases hpath
          have hvalue := EnvRead.det hborrow hborrow₂
          cases hvalue
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterVirtualBottom hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterVirtualBottom hv hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterDeadMutBorrow hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterDeadMutBorrow hv hrec =>
          cases hv
          exact ih rfl hrec
      | enterVirtualBottom hv hrec => cases hv
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterDeadShrBorrow hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterDeadShrBorrow hv hrec =>
          cases hv
          exact ih rfl hrec
      | enterVirtualBottom hv hrec => cases hv
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec
      | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | derefShrBorrow hv hr hk hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | fieldTuple hv hi hP hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldTuple hv hi hP hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | fieldTuple hv hi₂ hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi₂)
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldAdt hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldAdt hv hi hP hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | fieldAdt hv hi₂ hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi₂)
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec => cases hv
      | fieldVariants hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | fieldVariants hv hi hP hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | fieldVariants hv hi₂ hP hrec =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi₂)
          exact ih rfl hrec
      | derefBox hv hP hrec
      | derefMutBorrow hv hP hk hrec | derefPinnedMutBorrow hv hP hk hrec
      | derefMutBorrowDerefCapa hv hP hk hle hrec
      | enterSharedLoan hv hk hrec
      | enterVirtualMutLoan hv hk hrec
      | enterFakeMutLoan hv hrec
      | cyclicMutLoan hv hr hrec
      | enterVirtualBottom hv hrec
      | fieldTuple hv hi hP hrec => cases hv
      | fieldAdt hv hi hP hrec => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterReservedLoan hv hk hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterReservedLoan hv hk hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
      | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
      | cyclicMutLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
      | cyclicResBorrow hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv
  | enterActivatedResLoan hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterActivatedResLoan hv hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
      | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
      | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResBorrow hv
      | cyclicResBorrow hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv
  | enterActivatedResBorrow hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hv
      | enterActivatedResBorrow hv hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
      | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
      | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
      | cyclicResBorrow hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv
  | cyclicResBorrow hv hP hk hloan hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | ifThenElse hv hrec => cases hv
      | base hP hv => cases hP
      | cyclicResBorrow hv hP hk hloan₂ hrec =>
          cases hv
          cases hP
          have hpath := hwf.loanUnique hloan hloan₂ rfl rfl
          cases hpath
          have hvalue := EnvRead.det hloan hloan₂
          cases hvalue
          exact ih rfl hrec
      | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
      | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
      | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

  | ifThenElse hv hrec ih =>
      intro T₁ n₁ τs₁ vs₁ V₁ hadt k₂ T₂ n₂ τs₂ vs₂ V₂ π₂ h₂
      subst_vars
      cases h₂ with
      | enterDeadMutBorrow hv | enterDeadShrBorrow hv => cases hv
      | base hP hv => cases hv
      | ifThenElse hv hrec =>
          cases hv
          exact ih rfl hrec
      | derefBox hv | derefMutBorrow hv | derefPinnedMutBorrow hv | derefMutBorrowDerefCapa hv
      | derefShrBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
      | cyclicMutLoan hv | enterReservedLoan hv | enterActivatedResLoan hv
      | enterActivatedResBorrow hv | cyclicResBorrow hv | enterVirtualBottom hv
      | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

/-- Two evaluations of the same projections from the same prefix and value
    agree on their set-of-variants endpoints and paths (as `PlaceEval.adt_agree`). -/
theorem PlaceEval.variants_agree
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {pre : Path} {v : Value} {P : BC.Projs} {k₁ k₂ : Capa} {π₁ π₂ : Path}
    {T₁ T₂ : String} {n₁ n₂ : Nat} {τs₁ τs₂ : List BC.Ty} {vs₁ vs₂ : List Value}
    {V₁ V₂ : List (Option (List BC.Ty))}
    (h₁ : PlaceEval Γ' Ω pre v P k₁ (.variants T₁ n₁ τs₁ vs₁ V₁) π₁)
    (h₂ : PlaceEval Γ' Ω pre v P k₂ (.variants T₂ n₂ τs₂ vs₂ V₂) π₂) :
    Value.variants T₁ n₁ τs₁ vs₁ V₁ = .variants T₂ n₂ τs₂ vs₂ V₂ ∧ π₁ = π₂ :=
  placeEval_variants_agree_aux hwf h₁ rfl h₂

/-- Set-of-variants results and endpoint paths of the same place agree. -/
theorem Place.variants_agree
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {p : BC.Place} {k₁ k₂ : Capa} {π₁ π₂ : Path}
    {T₁ T₂ : String} {n₁ n₂ : Nat} {τs₁ τs₂ : List BC.Ty} {vs₁ vs₂ : List Value}
    {V₁ V₂ : List (Option (List BC.Ty))}
    (h₁ : Place Γ Ω p k₁ (.variants T₁ n₁ τs₁ vs₁ V₁) π₁)
    (h₂ : Place Γ Ω p k₂ (.variants T₂ n₂ τs₂ vs₂ V₂) π₂) :
    Value.variants T₁ n₁ τs₁ vs₁ V₁ = .variants T₂ n₂ τs₂ vs₂ V₂ ∧ π₁ = π₂ := by
  cases h₁ with
  | base hpos₁ hlookup₁ heval₁ =>
      cases h₂ with
      | base hpos₂ hlookup₂ heval₂ =>
          cases Option.some.inj (hpos₁.symm.trans hpos₂)
          cases Option.some.inj (hlookup₁.symm.trans hlookup₂)
          exact heval₁.variants_agree hwf heval₂

end BorrowCheck.LLBCA

end
