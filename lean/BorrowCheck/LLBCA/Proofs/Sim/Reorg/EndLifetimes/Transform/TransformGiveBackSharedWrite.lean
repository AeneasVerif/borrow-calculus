module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.SharedReservedShell
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.SharedTransform.box_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.box source) τ →
      SharedSubtypeVT D Δ Γ' (.box target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (Value.box source) σ →
      CompatType D (Value.box target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.box source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.box target).toBC.shape =
          (Value.box source).toBC.shape := by
      simpa [Value.toBC, BC.Ty.shape] using
        congrArg BC.Shape.box h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | box hsource hτ hinner =>
      injection hsource
      subst_vars
      exact .box rfl rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat =>
      exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat =>
      exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.box_sharedView hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.SharedTransform.var_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target) (name : String)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ Α true)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.var name source) τ →
      SharedSubtypeVT D Δ Γ' (.var name target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (Value.var name source) σ →
      CompatType D (Value.var name target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.var name source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.var name target).toBC.shape =
          (Value.var name source).toBC.shape := by
      simp [Value.toBC, BC.Ty.shape]
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hsource hτ hcontains =>
      injection hsource
      subst_vars
      exact .var rfl rfl hcontains
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat =>
      exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat =>
      exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.var_sharedView hD name htargetWf hsourceWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.var {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target) (name : String)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.var name source) (.var name target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by simp [Value.toBC, BC.Ty.shape]
  sharedView := h.var_sharedView hD name htargetWf hsourceWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.var name target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.var_sharedView hD name htargetWf hsourceWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

theorem Value.SharedTransform.box {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.box source) (.box target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    simpa [Value.toBC, BC.Ty.shape] using
      congrArg BC.Shape.box h.shape
  sharedView := h.box_sharedView hD hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.box target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.box_sharedView hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .derefBox rfl rfl hinner', hpres⟩
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.fakeMutLoan α source) τ →
      SharedSubtypeVT D Δ Γ' (.fakeMutLoan α target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (Value.fakeMutLoan α source) σ →
      CompatType D (Value.fakeMutLoan α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.fakeMutLoan α source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.fakeMutLoan α target).toBC.shape =
          (Value.fakeMutLoan α source).toBC.shape := by
      simpa [Value.toBC, BC.Ty.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ'
          hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | fakeMutLoan hsource hτ hle hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoan rfl rfl hle
        (h.sharedView hΓΓ' hinner)
  | fakeMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoanSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat =>
      exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat =>
      exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.fakeMutLoan α source) (.fakeMutLoan α target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    simp [Value.toBC, BC.Ty.shape, h.shape]
  sharedView := h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterFakeMutLoan hsource hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .enterFakeMutLoan rfl hinner', hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

/-- A cyclic mutable borrow is a dead mutable borrow that still retains its
    value, and BC sees only `τ_p`/`τ_c`: the retained value plays no part in
    `SharedSubtype-CyclicMutableBorrow`, so a shared view of the source is
    literally a shared view of the target. -/
private theorem Value.SharedTransform.cyclicMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) τ →
      SharedSubtypeVT D Δ Γ' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) σ →
      CompatType D (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | cyclicMutBorrow hsource hτ hle hp hc =>
      injection hsource
      subst_vars
      exact .cyclicMutBorrow rfl rfl hle hp hc
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
    (hsourceWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    simp [Value.toBC, BC.Ty.shape]
  sharedView := h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    -- Place evaluation deliberately has no rule entering a cyclic mutable
    -- borrow: the borrow has ended, so only `PlaceProj-Base` applies.
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target, π,
          .base hP rfl, fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.cyclicMutBorrow_sharedView ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.virtualMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ'
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D (.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ'
          hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | virtualMutLoan hsource hle hmem hshared =>
      injection hsource
      subst_vars
      exact .virtualMutLoan rfl hle hmem hshared
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .virtualMutLoanSkip rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    simp [Value.toBC, BC.Ty.shape]
  sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hsource hallow hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterVirtualMutLoan rfl hallow hinner', hpres⟩
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.bot_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (τ_b : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.bot (some source) τ_b) τ →
      SharedSubtypeVT D Δ Γ' (.bot (some target) τ_b) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.bot (some source) τ_b) σ →
      CompatType D (.bot (some target) τ_b) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.bot_sharedView τ_b hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.bot_sharedView τ_b hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | botBot hsource hτ hc =>
      injection hsource
      subst_vars
      exact .botBot rfl rfl hc
  | botEnter hsource hinner =>
      rename_i source' τ'
      injection hsource with hsome hτ
      injection hsome with hsourceInner
      subst source'
      subst τ'
      exact .botEnter rfl (h.sharedView hΓΓ' hinner)
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.bot_sharedView τ_b
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.bot_sharedView τ_b hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.bot {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (τ : BC.Ty)
    (hsourceWf : (Value.bot (some source) τ).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.bot (some target) τ).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.bot (some source) τ) (.bot (some target) τ) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    have hshape := h.shape
    simp [Value.toBC, BC.Ty.shape] at hshape ⊢
  sharedView := h.bot_sharedView τ
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.bot_sharedView τ
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualBottom hsource hinner =>
        rename_i source' τ'
        injection hsource with hsome hτ
        injection hsome with hsourceInner
        subst source'
        subst τ'
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterVirtualBottom rfl hinner', hpres⟩
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source)) τ →
      SharedSubtypeVT D Δ Γ' (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source)) σ →
      CompatType D (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target)) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner =>
      cases hsource
      exact .deadMutBorrowEnter rfl (h.sharedView hΓΓ' hinner)
  | deadShrBorrowEnter hsource hinner => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc =>
      cases hsource
      exact .deadMutBorrow rfl hτ hle hp hc
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.deadMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
    (hsourceWf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source)).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target)).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some source))
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target)) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by simp only [Value.toBC]
  sharedView := h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some target), π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.deadMutBorrow_sharedView α τ_p_0 τ_p τ_c_0 τ_c
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner =>
        cases hsource
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterDeadMutBorrow rfl hinner', hpres⟩
    | enterDeadShrBorrow hsource hinner => cases hsource
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadShrBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime) (τ₀ τ_s : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.deadShrBorrow α τ₀ τ_s (some source)) τ →
      SharedSubtypeVT D Δ Γ' (.deadShrBorrow α τ₀ τ_s (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.deadShrBorrow α τ₀ τ_s (some source)) σ →
      CompatType D (.deadShrBorrow α τ₀ τ_s (some target)) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.deadShrBorrow_sharedView α τ₀ τ_s hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.deadShrBorrow_sharedView α τ₀ τ_s hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner =>
      cases hsource
      exact .deadShrBorrowEnter rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadShrBorrow_sharedView α τ₀ τ_s
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadShrBorrow_sharedView α τ₀ τ_s hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared =>
      cases hsource
      exact .deadShrBorrow rfl hτ hle hshared
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.deadShrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime) (τ₀ τ_s : BC.Ty)
    (hsourceWf : (Value.deadShrBorrow α τ₀ τ_s (some source)).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.deadShrBorrow α τ₀ τ_s (some target)).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.deadShrBorrow α τ₀ τ_s (some source)) (.deadShrBorrow α τ₀ τ_s (some target)) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by simp only [Value.toBC]
  sharedView := h.deadShrBorrow_sharedView α τ₀ τ_s
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow α τ₀ τ_s (some target), π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.deadShrBorrow_sharedView α τ₀ τ_s
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner =>
        cases hsource
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterDeadShrBorrow rfl hinner', hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.mutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) τ →
      SharedSubtypeVT D Δ Γ' (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) σ →
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).toBC.shape =
          σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).toBC.shape =
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).toBC.shape := by
      simpa [Value.toBC, BC.Ty.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf
          htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | mutBorrow hsource hτ hle hp hinner =>
      injection hsource
      subst_vars
      exact .mutBorrow rfl rfl hle hp (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p source)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by simpa [Value.toBC, BC.Ty.shape] using h.shape
  sharedView := h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefMutBorrow hsource hP hallow hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .derefMutBorrow rfl rfl hallow hinner', hpres⟩
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        injection hsource
        injection hk
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .derefMutBorrowDerefCapa rfl rfl rfl hle hinner',
          hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.pinnedMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p τ_c : BC.Ty) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source) τ →
      SharedSubtypeVT D Δ Γ' (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source) σ →
      CompatType D (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | pinnedMutBorrow hsource hτ hle hp hinner =>
      injection hsource
      subst_vars
      exact .pinnedMutBorrow rfl rfl hle hp (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ (h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | lit hsource | tuple hsource | mutBorrow hsource | deadMutBorrow hsource
  | shrBorrow hsource | deadShrBorrow hsource | mutLoan hsource | virtualMutLoan hsource
  | cyclicMutBorrow hsource | folded hsource | cyclicMutLoan hsource | fakeMutLoan hsource
  | virtualMutLoanSkip hsource | fakeMutLoanSkip hsource | shrLoan hsource | box hsource
  | botBot hsource | botEnter hsource | deadMutBorrowEnter hsource | deadShrBorrowEnter hsource
  | shrLoanLeft hsource => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.pinnedMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p τ_c : BC.Ty)
    (hsourceWf :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c source)
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by simp only [Value.toBC]
  sharedView := h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.pinnedMutBorrow_sharedView ℓ α₀ τ_p_0 τ_p τ_c
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefPinnedMutBorrow hsource hP hallow hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .derefPinnedMutBorrow rfl rfl hallow hinner', hpres⟩
    | derefMutBorrow hsource | derefMutBorrowDerefCapa hsource | derefBox hsource
    | derefShrBorrow hsource | enterSharedLoan hsource | enterVirtualMutLoan hsource
    | cyclicMutLoan hsource | enterFakeMutLoan hsource | enterVirtualBottom hsource
    | enterDeadMutBorrow hsource | enterDeadShrBorrow hsource
    | fieldTuple hsource | fieldAdt hsource | fieldVariants hsource => cases hsource
}

private theorem Value.SharedTransform.shrLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.shrLoan vis ℓ α source) τ →
      SharedSubtypeVT D Δ Γ' (.shrLoan vis ℓ α target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.shrLoan vis ℓ α source) σ →
      CompatType D (.shrLoan vis ℓ α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.shrLoan vis ℓ α source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.shrLoan vis ℓ α target).toBC.shape =
          (Value.shrLoan vis ℓ α source).toBC.shape := by
      -- `Value.toBC` does not reduce at a shared loan until `vis` is a literal.
      cases vis with
      | false => simpa only [Value.toBC] using h.shape
      | true => simpa [Value.toBC, BC.Ty.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ'
          hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | shrLoan hsource hτ hinner =>
      injection hsource
      subst_vars
      exact .shrLoan rfl rfl (h.sharedView hΓΓ' hinner)
  | shrLoanLeft hsource hinner =>
      injection hsource
      subst_vars
      exact .shrLoanLeft rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.shrLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.shrLoan vis ℓ α source) (.shrLoan vis ℓ α target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := h.hiddenLive
  shape := by
    cases vis with
    | false => simpa only [Value.toBC] using h.shape
    | true => simpa [Value.toBC, BC.Ty.shape] using h.shape
  sharedView := h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.shrLoan vis ℓ α target, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (h.hiddenLive) hHL,
            fun hview => h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterSharedLoan hsource hk hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterSharedLoan rfl hk hinner', hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.tuple_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source) :
    (Value.tuple (vs.set i target)).toBC.shape =
      (Value.tuple vs).toBC.shape := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  simp only [Value.toBC, BC.Ty.shape, List.map_map,
    List.map_set]
  rw [h.shape]
  have hiMap :
      i < (List.map (BC.Ty.shape ∘ Value.toBC) vs).length := by
    simpa using hi
  have hshapeAt :
      (List.map (BC.Ty.shape ∘ Value.toBC) vs)[i]'hiMap =
        source.toBC.shape := by
    simp only [List.getElem_map, Function.comp_apply]
    rw [hget]
  rw [← hshapeAt]
  exact congrArg BC.Shape.tuple
    (List.set_getElem_self _ _ hiMap)

private theorem Value.SharedTransform.tuple_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' (.tuple (vs.set i target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htupleShape := h.tuple_shape hlookup
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ'
          hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | tuple hsource hτ hlen hcomponents =>
      injection hsource with hvalues
      subst hvalues
      exact .tuple rfl hτ (by simpa) (fun j hj => by
        have hjSource : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hcomponent := hcomponents i hi
          rw [hget] at hcomponent
          simpa [List.getElem_set, hi] using
            h.sharedView hΓΓ' hcomponent
        · simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using
            hcomponents j hjSource)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.tuple_sharedView hlookup hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.SharedTransform.tuple {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.tuple vs) (.tuple (vs.set i target)) := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [hi]
  refine {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := ⟨Α, htargetWf⟩
    hiddenLive := Values.hiddenLive_set hlookup h.hiddenLive
    shape := h.tuple_shape hlookup
    sharedView := h.tuple_sharedView hlookup hD hsourceWf htargetWf
    placeDeref := ?_
  }
  intro Ω π π_out P δ out hlive hpe
  cases hpe with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | base hP hout =>
      subst out
      exact ⟨.tuple (vs.set i target), π, .base hP rfl,
        fun _ hHL => ⟨⟨Α, htargetWf⟩, (Values.hiddenLive_set hlookup h.hiddenLive) hHL,
          fun hview =>
            h.tuple_sharedView hlookup hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
  | @fieldTuple _ _ _ component _ values j _ Q _
      hroot hcomponentLookup hP hinner =>
      injection hroot with hvalues
      subst values
      subst P
      by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .fieldTuple rfl htargetLookup rfl hinner', hpres⟩
      · obtain ⟨hj, hcomponent⟩ :=
          List.getElem?_eq_some_iff.mp hcomponentLookup
        have htargetComponent :
            (vs.set i target)[j]? = some component := by
          apply List.getElem?_eq_some_iff.mpr
          refine ⟨by simpa using hj, ?_⟩
          simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using hcomponent
        exact ⟨out, π_out,
          .fieldTuple rfl htargetComponent rfl hinner,
          Value.PlaceKept.refl _⟩
  | fieldAdt =>
      simp only [reduceCtorEq] at *
  | fieldVariants =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefPinnedMutBorrow hsource => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hallow hinner =>
      cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource
  | enterDeadMutBorrow hsource hinner => cases hsource
  | enterDeadShrBorrow hsource hinner => cases hsource

private theorem Value.SharedTransform.adt_shape {target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat} :
    (Value.adt T n? cons αs τs (vs.set i target) ηs ζ φ).toBC.shape =
      (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨lfts, θ₀⟩ := hdr
          simp [Value.toBC, BC.Ty.shape]
  | true => simp [Value.toBC, BC.Ty.shape]

private theorem Value.SharedTransform.adt_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs ζ φ).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.adt T n? cons αs τs vs ηs ζ φ) τ →
      SharedSubtypeVT D Δ Γ'
        (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hadtShape :
      (Value.adt T n? cons αs τs (vs.set i target) ηs ζ φ).toBC.shape =
        (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape :=
    Value.SharedTransform.adt_shape
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.adt T n? cons αs τs vs ηs ζ φ) σ →
      CompatType D (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hadtShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | adt hsource hτv hd hα hlenτ hcompat hm hη hfield hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      /- `SharedSubtype-Adt` constrains the field values, so the replaced
         field has to be transported like the `SharedSubtype-Cons` case below. -/
      refine .adt rfl hτv hd hα hlenτ hcompat hm hη hfield (by simpa using hlen)
        (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | cons hsource hτv hlenτ hcompat hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      refine .cons rfl hτv hlenτ hcompat (by simpa using hlen) (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | consVariants hsource hτv hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      refine .consVariants rfl hτv hd hlenτ hcompat hV' hlk (by simpa using hlen)
        (fun j hj => ?_) hσ hlenm hcm
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | variants hsource | variantsAdt hsource | variantsCons hsource => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.adt_sharedView hlookup hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource hne hs =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      exact .folded rfl hne hs
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Γ' τ _ _ => sizeOf τ

private theorem Value.SharedTransform.adt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs ζ φ).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.adt T n? cons αs τs vs ηs ζ φ)
      (.adt T n? cons αs τs (vs.set i target) ηs ζ φ) := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [hi]
  refine {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := ⟨Α, htargetWf⟩
    hiddenLive := fun hl => List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp hl).1, Values.hiddenLive_set hlookup h.hiddenLive (List.forall_mem_append.mp hl).2⟩
    shape := Value.SharedTransform.adt_shape
    sharedView := h.adt_sharedView hlookup hD hsourceWf htargetWf
    placeDeref := ?_
  }
  intro Ω π π_out P δ out hlive hpe
  cases hpe with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | base hP hout =>
      subst out
      exact ⟨.adt T n? cons αs τs (vs.set i target) (ηs : List BC.Lifetime) (ζ : Option BC.Lifetime) (φ : Bool), π,
        .base hP rfl,
        fun _ hHL => ⟨⟨Α, htargetWf⟩, (fun hl => List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp hl).1, Values.hiddenLive_set hlookup h.hiddenLive (List.forall_mem_append.mp hl).2⟩) hHL,
          fun hview =>
            h.adt_sharedView hlookup hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ _ _ j _ Q _
      hroot hcomponentLookup hP hinner =>
      injection hroot with e1 e2 e3 e4 e5 e6
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
      subst P
      by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .fieldAdt rfl htargetLookup rfl hinner', hpres⟩
      · obtain ⟨hj, hcomponent⟩ :=
          List.getElem?_eq_some_iff.mp hcomponentLookup
        have htargetComponent :
            (vs.set i target)[j]? = some component := by
          apply List.getElem?_eq_some_iff.mpr
          refine ⟨by simpa using hj, ?_⟩
          simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using hcomponent
        exact ⟨out, π_out,
          .fieldAdt rfl htargetComponent rfl hinner,
          Value.PlaceKept.refl _⟩
  | fieldTuple | fieldVariants =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefPinnedMutBorrow hsource => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hallow hinner =>
      cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource
  | enterDeadMutBorrow hsource hinner => cases hsource
  | enterDeadShrBorrow hsource hinner => cases hsource

private theorem Value.SharedTransform.variants_shape {target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat} :
    (Value.variants T n? τs (vs.set i target) V).toBC.shape =
      (Value.variants T n? τs vs V).toBC.shape := by
  simp [Value.toBC, BC.Ty.shape]

private theorem Value.SharedTransform.variants_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.variants T n? τs vs V).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.variants T n? τs
        (vs.set i target) V).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.variants T n? τs vs V) τ →
      SharedSubtypeVT D Δ Γ'
        (.variants T n? τs (vs.set i target) V) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hadtShape :
      (Value.variants T n? τs (vs.set i target) V).toBC.shape =
        (Value.variants T n? τs vs V).toBC.shape :=
    Value.SharedTransform.variants_shape
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.variants T n? τs vs V) σ →
      CompatType D (.variants T n? τs (vs.set i target) V) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.variants T n? τs vs V).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hadtShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.variants_sharedView hlookup hD hsourceWf htargetWf
          hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl (h.variants_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | variants hsource hτv hd hlenτ hcompat hV' hlk hlen hcomponents hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variants rfl hτv hd hlenτ hcompat hV' hlk (by simpa using hlen)
        (fun j hj => ?_) hσ hlenm hcm
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | variantsAdt hsource hτv hd hα hlenτ hcompat hm hex hσ hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variantsAdt rfl hτv hd hα hlenτ hcompat hm hex hσ (by simpa using hlen)
        (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | variantsCons hsource hτv hlenτ hcompat hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      refine .variantsCons rfl hτv hlenτ hcompat (by simpa using hlen) (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | adt hsource | cons hsource | consVariants hsource => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.variants_sharedView hlookup hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.variants_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Γ' τ _ _ => sizeOf τ

private theorem Value.SharedTransform.variants {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf :
      (Value.variants T n? τs vs V).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.variants T n? τs (vs.set i target) V).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.variants T n? τs vs V)
      (.variants T n? τs (vs.set i target) V) := by
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [(List.getElem?_eq_some_iff.mp hlookup).1]
  refine {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := ⟨Α, htargetWf⟩
    hiddenLive := Values.hiddenLive_set hlookup h.hiddenLive
    shape := Value.SharedTransform.variants_shape
    sharedView := h.variants_sharedView hlookup hD hsourceWf htargetWf
    placeDeref := ?_
  }
  intro Ω π π_out P δ out hlive hpe
  cases hpe with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
      | cyclicResBorrow hv => cases hv
  | base hP hout =>
      subst out
      exact ⟨.variants T n? τs (vs.set i target) V, π,
        .base hP rfl,
        fun _ hHL => ⟨⟨Α, htargetWf⟩, (Values.hiddenLive_set hlookup h.hiddenLive) hHL,
          fun hview =>
            h.variants_sharedView hlookup hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
  | @fieldVariants _ _ _ component _ _ _ _ values _ j _ Q _
      hroot hcomponentLookup hP hinner =>
      injection hroot with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      subst P
      by_cases hji : j = i
      · subst j
        have hcomponent :
            component = source :=
          Option.some.inj (hcomponentLookup.symm.trans hlookup)
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .fieldVariants rfl htargetLookup rfl hinner', hpres⟩
      · obtain ⟨hj, hcomponent⟩ :=
          List.getElem?_eq_some_iff.mp hcomponentLookup
        have htargetComponent :
            (vs.set i target)[j]? = some component := by
          apply List.getElem?_eq_some_iff.mpr
          refine ⟨by simpa using hj, ?_⟩
          simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using hcomponent
        exact ⟨out, π_out,
          .fieldVariants rfl htargetComponent rfl hinner,
          Value.PlaceKept.refl _⟩
  | fieldTuple | fieldAdt =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefPinnedMutBorrow hsource => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hallow hinner =>
      cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource
  | enterDeadMutBorrow hsource hinner => cases hsource
  | enterDeadShrBorrow hsource hinner => cases hsource

private theorem Value.SharedTransform.tuples_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i]) :
    (Value.tuple vs').toBC.shape =
      (Value.tuple vs).toBC.shape := by
  simp only [Value.toBC, BC.Ty.shape, List.map_map,
    BC.Shape.tuple.injEq]
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i hiTarget hiSource
    have hi : i < vs.length := by simpa using hiSource
    simpa only [List.getElem_map, Function.comp_apply] using
      (hcomponents i hi).shape

private theorem Value.SharedTransform.tuples_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' (.tuple vs') τ := by
  intro Γ' τ hΓΓ' hview
  have htupleShape :=
    Value.SharedTransform.tuples_shape hlen hcomponents
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple vs') σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | tuple hsource hτ hτlen hviews =>
      injection hsource with hvalues
      subst hvalues
      exact .tuple rfl hτ (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource))
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf
          hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt | variants | consVariants | variantsAdt | variantsCons =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.tuples {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.tuple vs) (.tuple vs') := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive)
  shape := Value.SharedTransform.tuples_shape hlen hcomponents
  sharedView :=
    Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.tuple vs', π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive)) hHL,
            fun hview =>
              Value.SharedTransform.tuples_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldTuple _ _ _ component _ values i _ Q _
        hroot hlookup hP hinner =>
        injection hroot with hvalues
        subst values
        subst P
        obtain ⟨hiSource, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        have hiTarget : i < vs'.length := by omega
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          (hcomponents i hiSource).placeDeref hlive hinner
        exact ⟨out', π',
          .fieldTuple rfl
            (List.getElem?_eq_getElem hiTarget) rfl hinner',
          hpres⟩
    | fieldAdt =>
        simp only [reduceCtorEq] at *
    | fieldVariants =>
        simp only [reduceCtorEq] at *
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
}

private theorem Value.SharedTransform.adts_shape
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} :
    (Value.adt T n? cons αs τs vs' ηs ζ φ).toBC.shape =
      (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨lfts, θ₀⟩ := hdr
          simp [Value.toBC, BC.Ty.shape]
  | true => simp [Value.toBC, BC.Ty.shape]

private theorem Value.SharedTransform.adts_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs' ηs ζ φ).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.adt T n? cons αs τs vs ηs ζ φ) τ →
      SharedSubtypeVT D Δ Γ' (.adt T n? cons αs τs vs' ηs ζ φ) τ := by
  intro Γ' τ hΓΓ' hview
  have htupleShape :
      (Value.adt T n? cons αs τs vs' ηs ζ φ).toBC.shape =
        (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape :=
    Value.SharedTransform.adts_shape
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.adt T n? cons αs τs vs ηs ζ φ) σ →
      CompatType D (.adt T n? cons αs τs vs' ηs ζ φ) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs ηs ζ φ).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | adt hsource hτv hd hα hlenτ hcompat hm hη hfield hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      /- `SharedSubtype-Adt` constrains the field values, so each field is
         transported exactly as in the `SharedSubtype-Cons` case below. -/
      exact .adt rfl hτv hd hα hlenτ hcompat hm hη hfield (by omega)
        (fun i hiTarget => by
          have hiSource : i < vs.length := by omega
          exact (hcomponents i hiSource).sharedView hΓΓ'
            (hviews i hiSource))
  | cons hsource hτv hlenτ hcompat hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      exact .cons rfl hτv hlenτ hcompat (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource))
  | consVariants hsource hτv hd hlenτ hcompat hV' hlk hτlen hviews hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      exact .consVariants rfl hτv hd hlenτ hcompat hV' hlk (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource)) hσ hlenm hcm
  | variants hsource | variantsAdt hsource | variantsCons hsource => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf
          hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource hne hs =>
      injection hsource with e1 e2 e3 e4 e5 e6 e7 e8 e9
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst e9
      exact .folded rfl hne hs
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | tuple hsource hτ hτlen hviews => cases hsource
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.adts {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs ζ φ).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs' ηs ζ φ).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.adt T n? cons αs τs vs ηs ζ φ) (.adt T n? cons αs τs vs' ηs ζ φ) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := fun hl => List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp hl).1, Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive) (List.forall_mem_append.mp hl).2⟩
  shape := Value.SharedTransform.adts_shape
  sharedView :=
    Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.adt T n? cons αs τs vs' ηs ζ φ, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩, (fun hl => List.forall_mem_append.mpr ⟨(List.forall_mem_append.mp hl).1, Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive) (List.forall_mem_append.mp hl).2⟩) hHL,
            fun hview =>
              Value.SharedTransform.adts_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ _ _ i _ Q _
        hroot hlookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5 e6
        subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
        subst P
        obtain ⟨hiSource, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        have hiTarget : i < vs'.length := by omega
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          (hcomponents i hiSource).placeDeref hlive hinner
        exact ⟨out', π',
          .fieldAdt rfl
            (List.getElem?_eq_getElem hiTarget) rfl hinner',
          hpres⟩
    | fieldTuple | fieldVariants =>
        simp only [reduceCtorEq] at *
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
}

private theorem Value.SharedTransform.variantsAll_shape
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs vs' : List Value} :
    (Value.variants T n? τs vs' V).toBC.shape =
      (Value.variants T n? τs vs V).toBC.shape := by
  simp [Value.toBC, BC.Ty.shape]

private theorem Value.SharedTransform.variantsAll_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.variants T n? τs vs V).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.variants T n? τs vs' V).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.variants T n? τs vs V) τ →
      SharedSubtypeVT D Δ Γ' (.variants T n? τs vs' V) τ := by
  intro Γ' τ hΓΓ' hview
  have htupleShape :
      (Value.variants T n? τs vs' V).toBC.shape =
        (Value.variants T n? τs vs V).toBC.shape :=
    Value.SharedTransform.variantsAll_shape
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (.variants T n? τs vs V) σ →
      CompatType D (.variants T n? τs vs' V) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.variants T n? τs vs V).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.SharedTransform.variantsAll_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ'
            hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.SharedTransform.variantsAll_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ'
            hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | variants hsource hτv hd hlenτ hcompat hV' hlk hτlen hviews hσ hlenm hcm =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      exact .variants rfl hτv hd hlenτ hcompat hV' hlk (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource)) hσ hlenm hcm
  | variantsAdt hsource hτv hd hα hlenτ hcompat hm hex hσ hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      exact .variantsAdt rfl hτv hd hα hlenτ hcompat hm hex hσ (by omega)
        (fun i hiTarget => by
          have hiSource : i < vs.length := by omega
          exact (hcomponents i hiSource).sharedView hΓΓ'
            (hviews i hiSource))
  | variantsCons hsource hτv hlenτ hcompat hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5
      subst e1; subst e2; subst e3; subst e4; subst e5
      exact .variantsCons rfl hτv hlenτ hcompat (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource))
  | adt hsource | cons hsource | consVariants hsource => cases hsource
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdR hcompat => exact .mutBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdR hcompat => exact .shrBorrowDeadRight hτ hdR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.variantsAll_sharedView hlen hcomponents hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.SharedTransform.variantsAll_sharedView hlen hcomponents hD hsourceWf htargetWf
          hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | deadMutBorrowEnter hsource hinner => cases hsource
  | deadShrBorrowEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | tuple hsource hτ hτlen hviews => cases hsource
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.variantsAll {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hsourceWf :
      (Value.variants T n? τs vs V).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.variants T n? τs vs' V).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.variants T n? τs vs V) (.variants T n? τs vs' V) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  hiddenLive := Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive)
  shape := Value.SharedTransform.variantsAll_shape
  sharedView :=
    Value.SharedTransform.variantsAll_sharedView hlen hcomponents hD hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
        | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.variants T n? τs vs' V, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, htargetWf⟩,
            (Values.hiddenLive_of_components hlen (fun i hi => (hcomponents i hi).hiddenLive)) hHL,
            fun hview =>
              Value.SharedTransform.variantsAll_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldVariants _ _ _ component _ _ _ _ values _ i _ Q _
        hroot hlookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5
        subst e1; subst e2; subst e3; subst e4; subst e5
        subst P
        obtain ⟨hiSource, hget⟩ :=
          List.getElem?_eq_some_iff.mp hlookup
        have hiTarget : i < vs'.length := by omega
        subst component
        obtain ⟨out', π', hinner', hpres⟩ :=
          (hcomponents i hiSource).placeDeref hlive hinner
        exact ⟨out', π',
          .fieldVariants rfl
            (List.getElem?_eq_getElem hiTarget) rfl hinner',
          hpres⟩
    | fieldTuple | fieldAdt =>
        simp only [reduceCtorEq] at *
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
}

private theorem Value.SharedTransform.ifThenElse_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (s : SymbolicId) (b : Bool)
    (other₀ other : BC.Ty) :
    (Value.ifThenElse s b target other₀ other).toBC.shape =
      (Value.ifThenElse s b source other₀ other).toBC.shape := by
  cases b with
  | false => simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Ty.shape]
  | true => simpa only [Value.toBC, if_true, BC.Ty.shape] using h.shape

private theorem Value.SharedTransform.ifThenElse_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ source target)
    (s : SymbolicId) (b : Bool) (other₀ other : BC.Ty)
    (hs : (Value.ifThenElse s b source other₀ other).WellFormed D Δ Γ Α true)
    (ht : (Value.ifThenElse s b target other₀ other).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty}, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.ifThenElse s b source other₀ other) τ →
      SharedSubtypeVT D Δ Γ' (.ifThenElse s b target other₀ other) τ := by
  intro Γ' τ hΓ hview
  have compat : ∀ {σ}, CompatType D (.ifThenElse s b source other₀ other) σ →
      CompatType D (.ifThenElse s b target other₀ other) σ := by
    intro σ hc
    exact BC.Compat.ofShapeRec ht.toBC (hc.wellFormedL_target hD hs)
      (ht.weak hD).toBC_closed ((BC.Compat.closed_iff hD hc).mp (hs.weak hD).toBC_closed)
      ((h.ifThenElse_shape s b other₀ other).trans hc.toShape)
  cases hview with
  | ifThenElseTrue hv hτ hi hpin =>
      cases hv
      exact .ifThenElseTrue rfl hτ (h.sharedView hΓ hi) hpin
  | ifThenElseFalse hv hτ hpin hi =>
      cases hv
      exact .ifThenElseFalse rfl hτ hpin (h.sharedView hΓ hi)
  | bot hτ hc => exact .bot hτ (compat hc)
  | mutBorrowDeadRight hτ hdR hc => exact .mutBorrowDeadRight hτ hdR (compat hc)
  | shrBorrowDeadRight hτ hdR hc => exact .shrBorrowDeadRight hτ hdR (compat hc)
  | mutLoanRight hτ hi =>
      exact .mutLoanRight hτ (h.ifThenElse_sharedView hD s b other₀ other hs ht
        (hΓ.trans (BC.Ctx.Le.kill_self Γ' _)) hi)
  | shrLoanRight hτ hi =>
      exact .shrLoanRight hτ (h.ifThenElse_sharedView hD s b other₀ other hs ht hΓ hi)
  | resLoanDeadRight hτ hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt hτ
      simp only [hτ, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst hτ
      exact .resLoanDeadRight rfl hd hp hf
        (h.ifThenElse_sharedView hD s b other₀ other hs ht hΓ hi)
  | resBorrowRight hτ hi =>
      have hsmall := resBorrowRight_rank_ofOpt hτ
      simp only [hτ, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst hτ
      exact .resBorrowRight rfl
        (h.ifThenElse_sharedView hD s b other₀ other hs ht hΓ hi)
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | pinnedMutBorrow hv | folded hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | box hv | botBot hv | botEnter hv
  | deadMutBorrowEnter hv | deadShrBorrowEnter hv | shrLoanLeft hv
  | adt hv | cons hv | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | symbolicElim hv | symbolicSubtype hv | fnPtr hv | variants hv
  | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

/-- Conditional congruence preserves the header/alternative and introduces no place step. -/
theorem Value.SharedTransform.ifThenElse {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ source target)
    (s : SymbolicId) (b : Bool) (other₀ other : BC.Ty)
    (hs : (Value.ifThenElse s b source other₀ other).WellFormed D Δ Γ Α true)
    (ht : (Value.ifThenElse s b target other₀ other).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.ifThenElse s b source other₀ other) (.ifThenElse s b target other₀ other) := {
  sourceWf := ⟨Α, hs⟩
  targetWf := ⟨Α, ht⟩
  hiddenLive := h.hiddenLive
  shape := h.ifThenElse_shape s b other₀ other
  sharedView := h.ifThenElse_sharedView hD s b other₀ other hs ht
  placeDeref := by
    intro Ω π π_out P δ out hlive hp
    cases hp with
    | ifThenElse hv hi =>
        cases hv
        obtain ⟨out', π', hi', hpres⟩ := h.placeDeref hlive hi
        exact ⟨out', π', .ifThenElse rfl hi', hpres⟩
    | base hP hout =>
        subst out
        exact ⟨.ifThenElse s b target other₀ other, π, .base hP rfl,
          fun _ hHL => ⟨⟨Α, ht⟩, (h.hiddenLive) hHL, h.ifThenElse_sharedView hD s b other₀ other hs ht (BC.Ctx.Le.refl Γ)⟩⟩
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefPinnedMutBorrow hv | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | cyclicMutLoan hv | enterVirtualBottom hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv
}

theorem Value.sharedTransform_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ Α true)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hlocal : Value.SharedTransform D Δ Γ old new) :
    Value.SharedTransform D Δ Γ source target := by
  revert hsourceWf htargetWf hread hlocal
  induction hwrite generalizing old Α with
  | @ifThenElse source new target inner out s b other₀ other P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source; subst target; subst P
      exact (ih hsourceWf.1 htargetWf.1 (hread.after_child rfl) hlocal).ifThenElse
        hD s b other₀ other hsourceWf htargetWf
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hi hlocal).reservedShell
        (.loan res ℓ a₀ α p vis b₀ β f ts) hD hsourceWf htargetWf
  | @cyclicResLoan source new target current out vis ℓ A b₀ β f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hi hlocal).reservedShell
        (.cyclicLoan vis ℓ A b₀ β f ts) hD hsourceWf htargetWf
  | @activatedResLoan source new target current out α β p c f P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.1 htargetWf.2.2.1 hi hlocal).reservedShell
        (.activatedLoan α p c β f) hD hsourceWf htargetWf
  | @activatedResBorrow source new target current out α β p f P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.1 htargetWf.2.1 hi hlocal).reservedShell
        (.activatedBorrow α p β f) hD hsourceWf htargetWf
  | @base value replacement out projs hP hout =>
      intro hsourceWf htargetWf hread hlocal
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      exact hlocal
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hsourceWrapWf := hsourceWf
      have htargetWrapWf := htargetWf
      obtain ⟨_, _, hsourceInnerWf, _, _⟩ := hsourceWf
      obtain ⟨_, _, htargetInnerWf, _, _⟩ := htargetWf
      exact (ih hsourceInnerWf htargetInnerWf
        hreadInner hlocal).var hD name hsourceWrapWf htargetWrapWf
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf htargetWf hreadInner hlocal).box hD
        hsourceWf htargetWf
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1
        hreadInner hlocal).mutBorrow hD ℓ α₀ α τ_p_0 τ_p
          hsourceWf htargetWf
  | @pinnedMutBorrow source new target v_cur v'_cur ℓ α₀ β_c τ_p_0 τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1
        hreadInner hlocal).pinnedMutBorrow ℓ α₀ τ_p_0 τ_p τ_c
          hsourceWf htargetWf
  | @cyclicMutBorrow source new target v_c v'_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1
        hreadInner hlocal).cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c
          hsourceWf htargetWf
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.1 htargetWf.1
        hreadInner hlocal).virtualMutLoan α₀ α τ_f τs
          hsourceWf htargetWf
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf htargetWf hreadInner hlocal).fakeMutLoan hD
        α hsourceWf htargetWf
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.1 htargetWf.2.2.1
        hreadInner hlocal).bot τ hsourceWf htargetWf
  | @deadMutBorrow source new target inner out α τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.2.2.2.2.2.2 htargetWf.2.2.2.2.2.2.2.2.2
        hreadInner hlocal).deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c hsourceWf htargetWf
  | @deadShrBorrow source new target inner out α τ₀ τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.2.2.2 htargetWf.2.2.2.2.2.2
        hreadInner hlocal).deadShrBorrow α τ₀ τ hsourceWf htargetWf
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2 htargetWf.2 hreadInner hlocal).shrLoan hD
        vis ℓ α hsourceWf htargetWf
  | @fieldTuple _ _ _ component componentTarget values index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldTuple _ _ readComponent readValues readIndex
          _ readP hroot' hlookup' hP' hreadInner =>
          injection hroot'
          subst_vars
          injection hP' with hindex hrest
          injection hindex with hindex'
          subst hindex'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hsourceComponentWf :=
            Values.WellFormed.get hsourceWf index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ Α true := by
            have hwf := Values.WellFormed.get htargetWf index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).tuple hD hlookup hsourceWf htargetWf
      | _ => simp_all

  | @fieldAdt _ _ _ component componentTarget T n? cons αs τs
      values _ _ _ index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ _ readComponent _ _ _ _ _ readValues _ _ _ readIndex
          _ readP hroot' hlookup' hP' hreadInner =>
          injection hroot'
          subst_vars
          injection hP' with hindex hrest
          injection hindex with hindex'
          subst hindex'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hsourceComponentWf :=
            Values.WellFormed.get hsourceWf.adt_values index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ Α true := by
            have hwf := Values.WellFormed.get htargetWf.adt_values index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).adt hD hlookup hsourceWf htargetWf
      | _ => simp_all
  | @fieldVariants _ _ _ component componentTarget T n? τs values V index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldVariants _ _ readComponent _ _ _ readValues _ readIndex _ readP hroot' hlookup' hP'
          hreadInner =>
          injection hroot'
          subst_vars
          injection hP' with hindex hrest
          injection hindex with hindex'
          subst hindex'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst readComponent
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hsourceComponentWf :=
            Values.WellFormed.get hsourceWf.2.2 index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ Α true := by
            have hwf := Values.WellFormed.get htargetWf.2.2 index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).variants hD hlookup hsourceWf htargetWf
      | _ => simp_all
end BorrowCheck.LLBCA

end
