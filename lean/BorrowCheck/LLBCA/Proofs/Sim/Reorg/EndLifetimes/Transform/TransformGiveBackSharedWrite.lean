module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.SharedReservedShell

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.SharedTransform.box_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.box source) τ →
      SharedSubtypeVT D Δ Γ' S (.box target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.box source) σ →
      CompatType D (Value.box target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.box source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.box target).toBC.shape =
          (Value.box source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using
        congrArg BC.Shape.box h.shape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | box hsource hτ hinner =>
      injection hsource
      subst_vars
      exact .box rfl rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.box_sharedView hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.box_sharedView hD hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.SharedTransform.var_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target) (name : String)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ S Α true)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.var name source) τ →
      SharedSubtypeVT D Δ Γ' S (.var name target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.var name source) σ →
      CompatType D (Value.var name target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.var name source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.var name target).toBC.shape =
          (Value.var name source).toBC.shape := by
      simp [Value.toBC, BC.Value.shape]
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hsource hτ hcontains =>
      injection hsource
      subst_vars
      exact .var rfl rfl hcontains
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.var_sharedView hD name htargetWf hsourceWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.var_sharedView hD name htargetWf hsourceWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.var {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target) (name : String)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.var name source) (.var name target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simp [Value.toBC, BC.Value.shape]
  sharedView := h.var_sharedView hD name htargetWf hsourceWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.var name target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.var_sharedView hD name htargetWf hsourceWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

theorem Value.SharedTransform.box {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S (.box source) (.box target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simpa [Value.toBC, BC.Value.shape] using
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
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.box_sharedView hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .derefBox rfl rfl hinner', hpres⟩
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.fakeMutLoan α source) τ →
      SharedSubtypeVT D Δ Γ' S (.fakeMutLoan α target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.fakeMutLoan α source) σ →
      CompatType D (Value.fakeMutLoan α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.fakeMutLoan α source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.fakeMutLoan α target).toBC.shape =
          (Value.fakeMutLoan α source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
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
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.fakeMutLoan_sharedView hD α hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.fakeMutLoan α source) (.fakeMutLoan α target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape, h.shape]
  sharedView := h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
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
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (htargetWf :
      (Value.deadMutBorrow α τ_p τ_c (some target)).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.deadMutBorrow α τ_p τ_c (some source)) τ →
      SharedSubtypeVT D Δ Γ' S
        (.deadMutBorrow α τ_p τ_c (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.deadMutBorrow α τ_p τ_c (some source)) σ →
      CompatType D (.deadMutBorrow α τ_p τ_c (some target)) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | deadMutBorrow hsource hτ hle hp hc hw =>
      injection hsource
      subst_vars
      exact .deadMutBorrow rfl rfl hle hp hc hw
  | deadMutBorrowSkip hsource hinner =>
      rename_i α' τ'_p τ'_c source'
      injection hsource with hα hτp hτc hsome
      injection hsome with hsourceInner
      subst α'
      subst τ'_p
      subst τ'_c
      subst source'
      exact .deadMutBorrowSkip rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.deadMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.deadMutBorrow α τ_p τ_c (some source)).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadMutBorrow α τ_p τ_c (some target)).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.deadMutBorrow α τ_p τ_c (some source))
      (.deadMutBorrow α τ_p τ_c (some target)) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := h.deadMutBorrow_sharedView α τ_p τ_c htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow α τ_p τ_c (some target), π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.deadMutBorrow_sharedView α τ_p τ_c htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterDeadMutBorrow hsource hallow hinner =>
        rename_i α' τ'_p τ'_c source'
        injection hsource with hα hτp hτc hsome
        injection hsome with hsourceInner
        subst α'
        subst τ'_p
        subst τ'_c
        subst source'
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterDeadMutBorrow rfl hallow hinner', hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

/-- A cyclic mutable borrow is a dead mutable borrow that still retains its
    value, and BC sees only `τ_p`/`τ_c`: the retained value plays no part in
    `SharedSubtype-CyclicMutableBorrow`, so a shared view of the source is
    literally a shared view of the target. -/
private theorem Value.SharedTransform.cyclicMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p τ_c : BC.Value)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.cyclicMutBorrow ℓ β τ_p τ_c source) τ →
      SharedSubtypeVT D Δ Γ' S (.cyclicMutBorrow ℓ β τ_p τ_c target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.cyclicMutBorrow ℓ β τ_p τ_c source) σ →
      CompatType D (.cyclicMutBorrow ℓ β τ_p τ_c target) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | cyclicMutBorrow hsource hτ hle hp hc hw =>
      injection hsource
      subst_vars
      exact .cyclicMutBorrow rfl rfl hle hp hc hw
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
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
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (ℓ : LoanId) (β : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c source).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ β τ_p τ_c target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.cyclicMutBorrow ℓ β τ_p τ_c source)
      (.cyclicMutBorrow ℓ β τ_p τ_c target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    -- Place evaluation deliberately has no rule entering a cyclic mutable
    -- borrow: the borrow has ended, so only `PlaceProj-Base` applies.
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.cyclicMutBorrow ℓ β τ_p τ_c target, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.cyclicMutBorrow_sharedView ℓ β τ_p τ_c htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadShrBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime) (τ_b : BC.Value)
    (htargetWf :
      (Value.deadShrBorrow α τ_b (some target)).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.deadShrBorrow α τ_b (some source)) τ →
      SharedSubtypeVT D Δ Γ' S (.deadShrBorrow α τ_b (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.deadShrBorrow α τ_b (some source)) σ →
      CompatType D (.deadShrBorrow α τ_b (some target)) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.deadShrBorrow_sharedView α τ_b htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.deadShrBorrow_sharedView α τ_b htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.deadShrBorrow_sharedView α τ_b htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.deadShrBorrow_sharedView α τ_b htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | deadShrBorrow hsource hτ hle hshared hw =>
      injection hsource
      subst_vars
      exact .deadShrBorrow rfl rfl hle hshared hw
  | deadShrBorrowSkip hsource hinner =>
      rename_i α' τ' source'
      injection hsource with hα hτ hsome
      injection hsome with hsourceInner
      subst α'
      subst τ'
      subst source'
      exact .deadShrBorrowSkip rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadShrBorrow_sharedView α τ_b htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadShrBorrow_sharedView α τ_b htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.deadShrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α : Option Lifetime) (τ_b : BC.Value)
    (hsourceWf :
      (Value.deadShrBorrow α τ_b (some source)).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadShrBorrow α τ_b (some target)).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.deadShrBorrow α τ_b (some source))
      (.deadShrBorrow α τ_b (some target)) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := h.deadShrBorrow_sharedView α τ_b htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow α τ_b (some target), π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.deadShrBorrow_sharedView α τ_b htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterDeadShrBorrow hsource hallow hinner =>
        rename_i α' τ' source'
        injection hsource with hα hτ hsome
        injection hsome with hsourceInner
        subst α'
        subst τ'
        subst source'
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterDeadShrBorrow rfl hallow hinner', hpres⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.virtualMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' S
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D (.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | virtualMutLoan hsource hle hmem hshared hw =>
      injection hsource
      subst_vars
      exact .virtualMutLoan rfl hle hmem hshared hw
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .virtualMutLoanSkip rfl (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.virtualMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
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
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.bot_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target) (τ_b : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.bot (some source) τ_b) τ →
      SharedSubtypeVT D Δ Γ' S (.bot (some target) τ_b) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.bot (some source) τ_b) σ →
      CompatType D (.bot (some target) τ_b) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.bot_sharedView τ_b hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.bot_sharedView τ_b hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.bot_sharedView τ_b hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.bot_sharedView τ_b hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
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
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.bot_sharedView τ_b
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.bot_sharedView τ_b hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.bot {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target) (τ : BC.Value)
    (hsourceWf : (Value.bot (some source) τ).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.bot (some target) τ).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.bot (some source) τ) (.bot (some target) τ) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    have hshape := h.shape
    simp [Value.toBC, BC.Value.shape] at hshape ⊢
  sharedView := h.bot_sharedView τ
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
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
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.mutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p source).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.mutBorrow ℓ α₀ α τ_p source) τ →
      SharedSubtypeVT D Δ Γ' S (.mutBorrow ℓ α₀ α τ_p target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.mutBorrow ℓ α₀ α τ_p source) σ →
      CompatType D (.mutBorrow ℓ α₀ α τ_p target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p source).toBC.shape =
          σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.mutBorrow ℓ α₀ α τ_p target).toBC.shape =
          (Value.mutBorrow ℓ α₀ α τ_p source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | mutBorrow hsource hτ hle hp hinner =>
      injection hsource
      subst_vars
      exact .mutBorrow rfl rfl hle hp (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.mutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p source).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.mutBorrow ℓ α₀ α τ_p source)
      (.mutBorrow ℓ α₀ α τ_p target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => h.mutBorrow_sharedView hD ℓ α₀ α τ_p hsourceWf htargetWf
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
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.shrLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.shrLoan vis ℓ α source) τ →
      SharedSubtypeVT D Δ Γ' S (.shrLoan vis ℓ α target) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.shrLoan vis ℓ α source) σ →
      CompatType D (.shrLoan vis ℓ α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.shrLoan vis ℓ α source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.shrLoan vis ℓ α target).toBC.shape =
          (Value.shrLoan vis ℓ α source).toBC.shape := by
      -- `Value.toBC` does not reduce at a shared loan until `vis` is a literal.
      cases vis with
      | false => simpa only [Value.toBC] using h.shape
      | true => simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hwrapShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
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
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.shrLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.shrLoan vis ℓ α source) (.shrLoan vis ℓ α target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    cases vis with
    | false => simpa only [Value.toBC] using h.shape
    | true => simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.shrLoan vis ℓ α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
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
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.tuple_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ S source target)
    (hlookup : vs[i]? = some source) :
    (Value.tuple (vs.set i target)).toBC.shape =
      (Value.tuple vs).toBC.shape := by
  obtain ⟨hi, hget⟩ :=
    List.getElem?_eq_some_iff.mp hlookup
  simp only [Value.toBC, BC.Value.shape, List.map_map,
    List.map_set]
  rw [h.shape]
  have hiMap :
      i < (List.map (BC.Value.shape ∘ Value.toBC) vs).length := by
    simpa using hi
  have hshapeAt :
      (List.map (BC.Value.shape ∘ Value.toBC) vs)[i]'hiMap =
        source.toBC.shape := by
    simp only [List.getElem_map, Function.comp_apply]
    rw [hget]
  rw [← hshapeAt]
  exact congrArg BC.Shape.tuple
    (List.set_getElem_self _ _ hiMap)

private theorem Value.SharedTransform.tuple_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ S source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.tuple (vs.set i target)).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' S (.tuple (vs.set i target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htupleShape := h.tuple_shape hlookup
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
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
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.tuple_sharedView hlookup hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.tuple_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
private theorem Value.SharedTransform.tuple {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.tuple (vs.set i target)).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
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
        fun _ => ⟨⟨Α, htargetWf⟩,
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
          fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
  | fieldAdt =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hPk hallow hinner =>
      cases hsource
  | enterDeadMutBorrow hsource hallow hinner => cases hsource
  | enterDeadShrBorrow hsource hallow hinner => cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource

private theorem Value.SharedTransform.adt_shape {target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {i : Nat} :
    (Value.adt T n? cons αs τs (vs.set i target)).toBC.shape =
      (Value.adt T n? cons αs τs vs).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Value.shape]
      | some lfts => simp [Value.toBC, BC.Value.shape]
  | true => simp [Value.toBC, BC.Value.shape]

private theorem Value.SharedTransform.adt_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ S source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target)).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.adt T n? cons αs τs vs) τ →
      SharedSubtypeVT D Δ Γ' S
        (.adt T n? cons αs τs (vs.set i target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hadtShape :
      (Value.adt T n? cons αs τs (vs.set i target)).toBC.shape =
        (Value.adt T n? cons αs τs vs).toBC.shape :=
    Value.SharedTransform.adt_shape
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.adt T n? cons αs τs vs) σ →
      CompatType D (.adt T n? cons αs τs (vs.set i target)) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hadtShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroTrue rfl hg (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ hg hinner hcmp hw =>
      subst hτ
      exact .ifThenElseKnownIntroFalse rfl hg (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | adt hsource hτv hd hα hlenτ hcompat hm hfield hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
      /- `SharedSubtype-Adt` constrains the field values, so the replaced
         field has to be transported like the `SharedSubtype-Cons` case below. -/
      refine .adt rfl hτv hd hα hlenτ hcompat hm hfield (by simpa using hlen)
        (fun j hj hj' => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi) (by simpa using hj')
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource) hj'
  | cons hsource hτv hlenτ hcompat hlen hcomponents =>
      injection hsource with e1 e2 e3 e4 e5 e6
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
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
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.adt_sharedView hlookup hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.adt_sharedView hlookup hD hsourceWf htargetWf hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Γ' τ _ _ => sizeOf τ

private theorem Value.SharedTransform.adt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target)).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.adt T n? cons αs τs vs)
      (.adt T n? cons αs τs (vs.set i target)) := by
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
      exact ⟨.adt T n? cons αs τs (vs.set i target), π,
        .base hP rfl,
        fun _ => ⟨⟨Α, htargetWf⟩,
          fun hview =>
            h.adt_sharedView hlookup hD hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values j _ Q _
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
          fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
  | fieldTuple =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hPk hallow hinner =>
      cases hsource
  | enterDeadMutBorrow hsource hallow hinner => cases hsource
  | enterDeadShrBorrow hsource hallow hinner => cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource

private theorem Value.SharedTransform.tuples_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ S vs[i] vs'[i]) :
    (Value.tuple vs').toBC.shape =
      (Value.tuple vs).toBC.shape := by
  simp only [Value.toBC, BC.Value.shape, List.map_map,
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
      Value.SharedTransform D Δ Γ S vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' S (.tuple vs') τ := by
  intro Γ' τ hΓΓ' hview
  have htupleShape :=
    Value.SharedTransform.tuples_shape hlen hcomponents
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple vs') σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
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
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.SharedTransform.tuples_sharedView hlen hcomponents hD hsourceWf htargetWf
          hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | adt =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.tuples {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ S vs[i] vs'[i])
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ S Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S (.tuple vs) (.tuple vs') := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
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
          fun _ => ⟨⟨Α, htargetWf⟩,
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
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
}

private theorem Value.SharedTransform.adts_shape
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs vs' : List Value} :
    (Value.adt T n? cons αs τs vs').toBC.shape =
      (Value.adt T n? cons αs τs vs).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Value.shape]
      | some lfts => simp [Value.toBC, BC.Value.shape]
  | true => simp [Value.toBC, BC.Value.shape]

private theorem Value.SharedTransform.adts_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ S vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs').WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.adt T n? cons αs τs vs) τ →
      SharedSubtypeVT D Δ Γ' S (.adt T n? cons αs τs vs') τ := by
  intro Γ' τ hΓΓ' hview
  have htupleShape :
      (Value.adt T n? cons αs τs vs').toBC.shape =
        (Value.adt T n? cons αs τs vs).toBC.shape :=
    Value.SharedTransform.adts_shape
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.adt T n? cons αs τs vs) σ →
      CompatType D (.adt T n? cons αs τs vs') σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (htupleShape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hi)
  | ifThenElseKnownIntroTrue hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf hΓΓ' hinner) hcmp hw
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv | activatedResBorrowSkip hv =>
      cases hv
  | var hv hτ hcontains => cases hv
  | adt hsource hτv hd hα hlenτ hcompat hm hfield hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5 e6
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
      /- `SharedSubtype-Adt` constrains the field values, so each field is
         transported exactly as in the `SharedSubtype-Cons` case below. -/
      exact .adt rfl hτv hd hα hlenτ hcompat hm hfield (by omega)
        (fun i hiTarget hiField => by
          have hiSource : i < vs.length := by omega
          exact (hcomponents i hiSource).sharedView hΓΓ'
            (hviews i hiSource hiField))
  | cons hsource hτv hlenτ hcompat hτlen hviews =>
      injection hsource with e1 e2 e3 e4 e5 e6
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6
      exact .cons rfl hτv hlenτ hcompat (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΓ'
          (hviews i hiSource))
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.SharedTransform.adts_sharedView hlen hcomponents hD hsourceWf htargetWf
          hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hcycT hcycLe hcycP hcycS => cases hsource
  | cyclicMutLoan hsource hcycMem hcycShared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
  | tuple hsource hτ hτlen hviews => cases hsource
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.SharedTransform.adts {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ S vs[i] vs'[i])
    (hsourceWf :
      (Value.adt T n? cons αs τs vs).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs').WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S (.adt T n? cons αs τs vs) (.adt T n? cons αs τs vs') := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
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
        exact ⟨.adt T n? cons αs τs vs', π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hview =>
              Value.SharedTransform.adts_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldAdt _ _ _ component _ _ _ _ _ _ values i _ Q _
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
    | fieldTuple =>
        simp only [reduceCtorEq] at *
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
}

private theorem Value.SharedTransform.ifThenElse_shape {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ S source target) (s : SymbolId) (b : Bool)
    (other : BC.Value) :
    (Value.ifThenElse s b target other).toBC.shape =
      (Value.ifThenElse s b source other).toBC.shape := by
  cases b with
  | false => simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.shape]
  | true => simpa only [Value.toBC, if_true, BC.Value.shape] using h.shape

private theorem Value.SharedTransform.ifThenElse_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ S source target)
    (s : SymbolId) (b : Bool) (other : BC.Value)
    (hs : (Value.ifThenElse s b source other).WellFormed D Δ Γ S Α true)
    (ht : (Value.ifThenElse s b target other).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value}, BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.ifThenElse s b source other) τ →
      SharedSubtypeVT D Δ Γ' S (.ifThenElse s b target other) τ := by
  intro Γ' τ hΓ hview
  have compat : ∀ {σ}, CompatType D (.ifThenElse s b source other) σ →
      CompatType D (.ifThenElse s b target other) σ := by
    intro σ hc
    exact BC.Compat.ofShape ht.toBC (hc.wellFormed_target hD hs)
      ((h.ifThenElse_shape s b other).trans hc.toShape)
  cases hview with
  | ifThenElseTrue hv hτ hi ho hw =>
      cases hv
      exact .ifThenElseTrue rfl hτ (h.sharedView hΓ hi) ho hw
  | ifThenElseFalse hv hτ ho hi hw =>
      cases hv
      exact .ifThenElseFalse rfl hτ ho (h.sharedView hΓ hi) hw
  | ifThenElseElim hv hi ho =>
      cases hv
      exact .ifThenElseElim rfl (h.sharedView hΓ hi) ho
  | ifThenElseKnownElim hv hg hi =>
      cases hv
      exact .ifThenElseKnownElim rfl hg (h.sharedView hΓ hi)
  | bot hτ hc => exact .bot hτ (compat hc)
  | mutBorrowDeadRight hτ hd hc => exact .mutBorrowDeadRight hτ hd (compat hc)
  | shrBorrowDeadRight hτ hd hc => exact .shrBorrowDeadRight hτ hd (compat hc)
  | mutLoanRight hτ hi =>
      exact .mutLoanRight hτ (h.ifThenElse_sharedView hD s b other hs ht
        (hΓ.trans (BC.Ctx.Le.kill_self Γ' _)) hi)
  | shrLoanRight hτ hi =>
      exact .shrLoanRight hτ (h.ifThenElse_sharedView hD s b other hs ht hΓ hi)
  | resLoanDeadRight hτ hd hp hf hi =>
      have hsmall := resLoanRight_rank hτ
      simp only [hτ, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst hτ
      exact .resLoanDeadRight rfl hd hp hf
        (h.ifThenElse_sharedView hD s b other hs ht hΓ hi)
  | resBorrowDeadRight hτ hi =>
      have hsmall := resBorrowRight_rank hτ
      simp only [hτ, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst hτ
      exact .resBorrowDeadRight rfl
        (h.ifThenElse_sharedView hD s b other hs ht hΓ hi)
  | ifThenElseKnownIntroTrue hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroTrue rfl hg
        (h.ifThenElse_sharedView hD s b other hs ht hΓ hinner) hcmp hw
  | ifThenElseKnownIntroFalse hτ' hg hinner hcmp hw =>
      subst hτ'
      exact .ifThenElseKnownIntroFalse rfl hg
        (h.ifThenElse_sharedView hD s b other hs ht hΓ hinner) hcmp hw
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | cyclicMutBorrow hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv
  | fakeMutLoan hv | deadMutBorrowSkip hv | deadShrBorrowSkip hv | virtualMutLoanSkip hv
  | fakeMutLoanSkip hv | shrLoan hv | box hv | botBot hv | botEnter hv | shrLoanLeft hv
  | adt hv | cons hv | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | symbolicElim hv | symbolicSubtype hv => cases hv
termination_by Γ' τ _ _ => sizeOf τ

/-- Conditional congruence preserves the header/alternative and introduces no place step. -/
theorem Value.SharedTransform.ifThenElse {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ S source target)
    (s : SymbolId) (b : Bool) (other : BC.Value)
    (hs : (Value.ifThenElse s b source other).WellFormed D Δ Γ S Α true)
    (ht : (Value.ifThenElse s b target other).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S (.ifThenElse s b source other) (.ifThenElse s b target other) := {
  sourceWf := ⟨Α, hs⟩
  targetWf := ⟨Α, ht⟩
  shape := h.ifThenElse_shape s b other
  sharedView := h.ifThenElse_sharedView hD s b other hs ht
  placeDeref := by
    intro Ω π π_out P δ out hlive hp
    cases hp with
    | ifThenElse hv hi =>
        cases hv
        obtain ⟨out', π', hi', hpres⟩ := h.placeDeref hlive hi
        exact ⟨out', π', .ifThenElse rfl hi', hpres⟩
    | base hP hout =>
        subst out
        exact ⟨.ifThenElse s b target other, π, .base hP rfl,
          fun hw => ⟨⟨Α, ht⟩, h.ifThenElse_sharedView hD s b other hs ht (BC.Ctx.Le.refl Γ)⟩⟩
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv | enterDeadMutBorrow hv | enterDeadShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv => cases hv
}

theorem Value.sharedTransform_write {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet}
    {source target old new : Value} {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ S Α true)
    (htargetWf : target.WellFormed D Δ Γ S Α true)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hlocal : Value.SharedTransform D Δ Γ S old new) :
    Value.SharedTransform D Δ Γ S source target := by
  revert hsourceWf htargetWf hread hlocal
  induction hwrite generalizing old Α with
  | @ifThenElse source new target inner out s b other P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source; subst target; subst P
      exact (ih hsourceWf.1 htargetWf.1 (hread.after_child rfl) hlocal).ifThenElse
        hD s b other hsourceWf htargetWf
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hi hlocal).reservedShell
        (.loan res ℓ a₀ α p vis b₀ β f ts) hD hsourceWf htargetWf
  | @cyclicResLoan source new target current out vis ℓ b₀ β f ts P Q hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.2.1 htargetWf.2.2.2.1 hi hlocal).reservedShell
        (.cyclicLoan vis ℓ b₀ β f ts) hD hsourceWf htargetWf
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
  | @derefMutBorrow source new target ℓ α₀ α τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.1 htargetWf.2.2.1
        hreadInner hlocal).mutBorrow hD ℓ α₀ α τ_p
          hsourceWf htargetWf
  | @deadMutBorrow source new target inner out α τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2.2.2.2.1 htargetWf.2.2.2.2.1
        hreadInner hlocal).deadMutBorrow α τ_p τ_c
          hsourceWf htargetWf
  | @cyclicMutBorrow source new target v_c v'_c ℓ β τ_p τ_c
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
        hreadInner hlocal).cyclicMutBorrow ℓ β τ_p τ_c
          hsourceWf htargetWf
  | @deadShrBorrow source new target inner out α τ_b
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
        hreadInner hlocal).deadShrBorrow α τ_b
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
              componentTarget.WellFormed D Δ Γ S Α true := by
            have hwf := Values.WellFormed.get htargetWf index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).tuple hD hlookup hsourceWf htargetWf
      | _ => simp_all

  | @fieldAdt _ _ _ component componentTarget T n? cons αs τs
      values index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ _ readComponent _ _ _ _ _ readValues readIndex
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
            Values.WellFormed.get hsourceWf.2.1 index hi
          rw [hget] at hsourceComponentWf
          have htargetComponentWf :
              componentTarget.WellFormed D Δ Γ S Α true := by
            have hwf := Values.WellFormed.get htargetWf.2.1 index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).adt hD hlookup hsourceWf htargetWf
      | _ => simp_all
end BorrowCheck.LLBCA

end
