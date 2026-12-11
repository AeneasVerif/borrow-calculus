module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation


@[expose] public section

namespace BorrowCheck.LLBCA

theorem PlaceEval.empty_immut
    {Γ : BC.LftCtx} {Ω : Env} {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = []) :
    PlaceEval Γ Ω pre v [] .immut out π := by
  induction hp with
  | ifThenElse hv hp ih => exact .ifThenElse hv (ih hP)
  | enterReservedLoan hv hk hp ih => exact .enterReservedLoan hv (.inr (.inl rfl)) (ih hP)
  | enterActivatedResLoan hv hp ih => exact .enterActivatedResLoan hv (ih hP)
  | enterActivatedResBorrow hv hp ih => exact .enterActivatedResBorrow hv (ih hP)
  | cyclicResBorrow hv hQ hk hl hp ih => cases hP; cases hQ
  | base hQ hv => exact .base rfl hv
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | derefPinnedMutBorrow hv hQ hk hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih | fieldVariants hv hi hQ hp ih =>
      cases hP
      cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
  | enterSharedLoan hv hk hp ih => exact .enterSharedLoan hv (by simp) (ih hP)
  | enterVirtualMutLoan hv hk hp ih => exact .enterVirtualMutLoan hv (.inl rfl) (ih hP)
  | enterFakeMutLoan hv hp ih => exact .enterFakeMutLoan hv (ih hP)
  | cyclicMutLoan hv hb hp ih => exact .cyclicMutLoan hv hb (ih hP)
  | enterVirtualBottom hv hp ih => exact .enterVirtualBottom hv (ih hP)
  | enterDeadShrBorrow hv hp ih => exact .enterDeadShrBorrow hv (ih hP)
  | enterDeadMutBorrow hv hp ih => exact .enterDeadMutBorrow hv (ih hP)

/-- Two finite evaluations of the same projections may stop at different
    transparent wrappers, but one endpoint is a zero-projection continuation
    of the other. No unrestricted endpoint equality is asserted. -/
theorem PlaceEval.prefix_compare
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Ω : Env} {allow : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    {pre : Path} {v : Value} {P : Projs} {k : Capa} {out : Value} {π : Path}
    (hp : PlaceEval Γ' Ω pre v P k out π) :
    ∀ {k' : Capa} {out' : Value} {π' : Path},
      PlaceEval Γ' Ω pre v P k' out' π' →
      PlaceEval Γ' Ω π out [] .immut out' π' ∨
      PlaceEval Γ' Ω π' out' [] .immut out π := by
  induction hp with
  | ifThenElse hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | base hP hv =>
          subst_vars
          exact .inr (.ifThenElse rfl (hp.empty_immut rfl))
      | ifThenElse hv hrec => cases hv; exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
      | enterDeadShrBorrow hv | enterDeadMutBorrow hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
      | cyclicResBorrow hv => cases hv
  | enterReservedLoan hv hk hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterReservedLoan rfl (.inr (.inl rfl)) (hp.empty_immut rfl))
      | enterReservedLoan hv hk hrec => cases hv; exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
      | enterDeadShrBorrow hv | enterDeadMutBorrow hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterActivatedResLoan hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterActivatedResLoan rfl (hp.empty_immut rfl))
      | enterActivatedResLoan hv hrec => cases hv; exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
      | enterDeadShrBorrow hv | enterDeadMutBorrow hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterReservedLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterActivatedResBorrow hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterActivatedResBorrow rfl (hp.empty_immut rfl))
      | enterActivatedResBorrow hv hrec => cases hv; exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
      | enterDeadShrBorrow hv | enterDeadMutBorrow hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterReservedLoan hv | enterActivatedResLoan hv | cyclicResBorrow hv => cases hv
  | cyclicResBorrow hv hP hk hloan hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | base hP hv => cases hP
      | cyclicResBorrow hv hP hk hloan' hrec =>
          cases hv
          cases hP
          cases hwf.loanUnique hloan hloan' rfl rfl
          cases hloan.det hloan'
          exact ih hrec
      | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv | derefShrBorrow hv
      | derefPinnedMutBorrow hv
      | enterSharedLoan hv | enterVirtualMutLoan hv
      | enterFakeMutLoan hv | cyclicMutLoan hv | enterVirtualBottom hv
      | enterDeadShrBorrow hv | enterDeadMutBorrow hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv => cases hv
  | base hP hv =>
      intro k' out' π' hp'
      subst_vars
      exact .inl (hp'.empty_immut rfl)
  | derefBox hv hP hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | derefBox hv hP hp =>
          cases hv
          cases hP
          exact ih hp
      | derefMutBorrow hv hP hk hp | derefMutBorrowDerefCapa hv hP hk hle hp
      | derefShrBorrow hv hl hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | enterSharedLoan hv hk hp
      | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp
      | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | derefMutBorrow hv hP hk hp ih | derefMutBorrowDerefCapa hv hP hk hle hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | derefMutBorrow hv hP hk hp | derefMutBorrowDerefCapa hv hP hk hle hp =>
          cases hv
          cases hP
          exact ih hp
      | derefBox hv hP hp | derefShrBorrow hv hl hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | derefPinnedMutBorrow hv hP hk hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | derefPinnedMutBorrow hv hP hk hp =>
          cases hv
          cases hP
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | derefShrBorrow hv hloan hk hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | derefShrBorrow hv hloan' hk hp =>
          cases hv
          cases hwf.slUnique hloan hloan'
          cases hloan.det hloan'
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterSharedLoan hv hk hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterSharedLoan rfl (by simp) (hp.empty_immut rfl))
      | enterSharedLoan hv hk hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterVirtualMutLoan hv hk hp | enterFakeMutLoan hv hp
      | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterVirtualMutLoan hv hk hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterVirtualMutLoan rfl (.inl rfl) (hp.empty_immut rfl))
      | enterVirtualMutLoan hv hk hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterFakeMutLoan hv hp
      | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterFakeMutLoan hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterFakeMutLoan rfl (hp.empty_immut rfl))
      | enterFakeMutLoan hv hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | cyclicMutLoan hv hborrow hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.cyclicMutLoan rfl hborrow (hp.empty_immut rfl))
      | cyclicMutLoan hv hborrow' hp =>
          cases hv
          cases hwf.cmbUnique hborrow hborrow'
          cases hborrow.det hborrow'
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterVirtualBottom hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterVirtualBottom rfl (hp.empty_immut rfl))
      | enterVirtualBottom hv hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterDeadShrBorrow hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterDeadShrBorrow rfl (hp.empty_immut rfl))
      | enterDeadShrBorrow hv hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
      | enterVirtualBottom hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | enterDeadMutBorrow hv hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv =>
          subst_vars
          exact .inr (.enterDeadMutBorrow rfl (hp.empty_immut rfl))
      | enterDeadMutBorrow hv hp => cases hv; exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp | derefShrBorrow hv hl hk hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp
      | enterVirtualBottom hv hp | enterDeadShrBorrow hv hp
      | fieldTuple hv hi hP hp | fieldAdt hv hi hP hp | fieldVariants hv hi hP hp => cases hv
  | fieldTuple hv hi hP hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | fieldTuple hv hi' hP hp =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldAdt hv hi hP hp => cases hv
      | fieldVariants hv hi hP hp => cases hv
  | fieldAdt hv hi hP hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | fieldAdt hv hi' hP hp =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp
      | fieldVariants hv hi hP hp => cases hv
  | fieldVariants hv hi hP hp ih =>
      intro k' out' π' hp'
      subst_vars
      cases hp' with
      | ifThenElse hv => cases hv
      | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
          | cyclicResBorrow hv => cases hv
      | base hP hv => cases hP
      | fieldVariants hv hi' hP hp =>
          cases hv
          cases hP
          cases Option.some.inj (hi.symm.trans hi')
          exact ih hp
      | derefBox hv hP hp | derefMutBorrow hv hP hk hp
      | derefPinnedMutBorrow hv hP hk hp
      | derefMutBorrowDerefCapa hv hP hk hle hp
      | enterSharedLoan hv hk hp | enterVirtualMutLoan hv hk hp
      | enterFakeMutLoan hv hp | cyclicMutLoan hv hb hp | enterVirtualBottom hv hp
      | enterDeadShrBorrow hv hp | enterDeadMutBorrow hv hp
      | fieldTuple hv hi hP hp
      | fieldAdt hv hi hP hp => cases hv

end BorrowCheck.LLBCA

end
