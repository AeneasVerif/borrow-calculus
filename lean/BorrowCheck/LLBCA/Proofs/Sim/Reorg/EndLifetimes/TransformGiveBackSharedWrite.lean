import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBackShared

namespace BorrowCheck.LLBCA

private theorem Value.SharedTransform.box_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.box source) τ →
      SharedSubtypeVT Δ (.box target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.box source) σ →
      CompatType (Value.box target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.box source).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape
        ((congrArg BC.Shape.box h.shape).trans hsourceShape)⟩
  cases hview with
  | box hsource hτ hinner =>
      injection hsource
      subst_vars
      exact .box rfl rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.box_sharedView
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.box_sharedView hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.box
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (hsourceWf : (Value.box source).WellFormed Γ)
    (htargetWf : (Value.box target).WellFormed Γ) :
    Value.SharedTransform Γ (.box source) (.box target) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := congrArg BC.Shape.box h.shape
  sharedView := h.box_sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.box target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.box_sharedView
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.fakeMutLoan_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.fakeMutLoan α source) τ →
      SharedSubtypeVT Δ (.fakeMutLoan α target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.fakeMutLoan α source) σ →
      CompatType (Value.fakeMutLoan α target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.fakeMutLoan α source).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    have hwrapShape :
        (Value.fakeMutLoan α target).toBC.shape =
          (Value.fakeMutLoan α source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
  cases hview with
  | fakeMutLoan hsource hτ hle hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoan rfl rfl hle
        (h.sharedView hΓΔ hinner)
  | fakeMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .fakeMutLoanSkip rfl
        (h.sharedView hΓΔ hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.fakeMutLoan_sharedView α
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.fakeMutLoan_sharedView α hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.fakeMutLoan
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed Γ)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed Γ) :
    Value.SharedTransform Γ
      (.fakeMutLoan α source) (.fakeMutLoan α target) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by
    simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.fakeMutLoan_sharedView α
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.fakeMutLoan_sharedView α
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
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadMutBorrow_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ
        (.deadMutBorrow α τ_p τ_c (some source)) τ →
      SharedSubtypeVT Δ
        (.deadMutBorrow α τ_p τ_c (some target)) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.deadMutBorrow α τ_p τ_c (some source)) σ →
      CompatType (.deadMutBorrow α τ_p τ_c (some target)) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hc' :
        BC.Compat
          (Value.deadMutBorrow α τ_p τ_c (some source)).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total _, by
      simpa [Value.toBC] using hc'⟩
  cases hview with
  | deadMutBorrow hsource hτ hle hp hc =>
      injection hsource
      subst_vars
      exact .deadMutBorrow rfl rfl hle hp hc
  | deadMutBorrowSkip hsource hinner =>
      rename_i α' τ'_p τ'_c source'
      injection hsource with hα hτp hτc hsome
      injection hsome with hsourceInner
      subst α'
      subst τ'_p
      subst τ'_c
      subst source'
      exact .deadMutBorrowSkip rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.deadMutBorrow_sharedView α τ_p τ_c hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.deadMutBorrow
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.deadMutBorrow α τ_p τ_c (some source)).WellFormed Γ)
    (htargetWf :
      (Value.deadMutBorrow α τ_p τ_c (some target)).WellFormed Γ) :
    Value.SharedTransform Γ
      (.deadMutBorrow α τ_p τ_c (some source))
      (.deadMutBorrow α τ_p τ_c (some target)) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := rfl
  sharedView := h.deadMutBorrow_sharedView α τ_p τ_c
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow α τ_p τ_c (some target), π,
          .base hP rfl, fun hwf => ⟨htargetWf,
            fun hview => h.deadMutBorrow_sharedView α τ_p τ_c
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.deadShrBorrow_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime) (τ_b : BC.Value) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.deadShrBorrow α τ_b (some source)) τ →
      SharedSubtypeVT Δ (.deadShrBorrow α τ_b (some target)) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.deadShrBorrow α τ_b (some source)) σ →
      CompatType (.deadShrBorrow α τ_b (some target)) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hc' :
        BC.Compat
          (Value.deadShrBorrow α τ_b (some source)).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total _, by simpa [Value.toBC] using hc'⟩
  cases hview with
  | deadShrBorrow hsource hτ hle hshared =>
      injection hsource
      subst_vars
      exact .deadShrBorrow rfl rfl hle hshared
  | deadShrBorrowSkip hsource hinner =>
      rename_i α' τ' source'
      injection hsource with hα hτ hsome
      injection hsome with hsourceInner
      subst α'
      subst τ'
      subst source'
      exact .deadShrBorrowSkip rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadShrBorrow_sharedView α τ_b
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.deadShrBorrow_sharedView α τ_b hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.deadShrBorrow
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α : Option Lifetime) (τ_b : BC.Value)
    (hsourceWf :
      (Value.deadShrBorrow α τ_b (some source)).WellFormed Γ)
    (htargetWf :
      (Value.deadShrBorrow α τ_b (some target)).WellFormed Γ) :
    Value.SharedTransform Γ
      (.deadShrBorrow α τ_b (some source))
      (.deadShrBorrow α τ_b (some target)) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := rfl
  sharedView := h.deadShrBorrow_sharedView α τ_b
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow α τ_b (some target), π,
          .base hP rfl, fun hwf => ⟨htargetWf,
            fun hview => h.deadShrBorrow_sharedView α τ_b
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.virtualMutLoan_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT Δ
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType (.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hc' :
        BC.Compat
          (Value.virtualMutLoan α₀ α source τ_f τs).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total _, by simpa [Value.toBC] using hc'⟩
  cases hview with
  | virtualMutLoan hsource hle hmem hshared =>
      injection hsource
      subst_vars
      exact .virtualMutLoan rfl hle hmem hshared
  | virtualMutLoanSkip hsource hinner =>
      injection hsource
      subst_vars
      exact .virtualMutLoanSkip rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.virtualMutLoan_sharedView α₀ α τ_f τs
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.virtualMutLoan_sharedView α₀ α τ_f τs hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.virtualMutLoan
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed Γ)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed Γ) :
    Value.SharedTransform Γ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := rfl
  sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun hwf => ⟨htargetWf,
            fun hview => h.virtualMutLoan_sharedView α₀ α τ_f τs
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterVirtualMutLoan hsource hallow hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π',
          .enterVirtualMutLoan rfl hallow hinner', hpres⟩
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
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.bot_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target) (τ_b : BC.Value) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.bot (some source) τ_b) τ →
      SharedSubtypeVT Δ (.bot (some target) τ_b) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.bot (some source) τ_b) σ →
      CompatType (.bot (some target) τ_b) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hc' : BC.Compat (Value.bot (some source) τ_b).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total _, by simpa [Value.toBC] using hc'⟩
  cases hview with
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
      exact .botEnter rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.bot_sharedView τ_b
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.bot_sharedView τ_b hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.bot
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target) (τ : BC.Value)
    (hsourceWf : (Value.bot (some source) τ).WellFormed Γ)
    (htargetWf : (Value.bot (some target) τ).WellFormed Γ) :
    Value.SharedTransform Γ
      (.bot (some source) τ) (.bot (some target) τ) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := rfl
  sharedView := h.bot_sharedView τ
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.mutBorrow_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Value) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.mutBorrow ℓ α₀ α τ_p source) τ →
      SharedSubtypeVT Δ (.mutBorrow ℓ α₀ α τ_p target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.mutBorrow ℓ α₀ α τ_p source) σ →
      CompatType (.mutBorrow ℓ α₀ α τ_p target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p source).toBC.shape =
          σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    have hwrapShape :
        (Value.mutBorrow ℓ α₀ α τ_p target).toBC.shape =
          (Value.mutBorrow ℓ α₀ α τ_p source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
  cases hview with
  | mutBorrow hsource hτ hle hp hinner =>
      injection hsource
      subst_vars
      exact .mutBorrow rfl rfl hle hp (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.mutBorrow_sharedView ℓ α₀ α τ_p
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.mutBorrow_sharedView ℓ α₀ α τ_p hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.mutBorrow
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p source).WellFormed Γ)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p target).WellFormed Γ) :
    Value.SharedTransform Γ
      (.mutBorrow ℓ α₀ α τ_p source)
      (.mutBorrow ℓ α₀ α τ_p target) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.mutBorrow_sharedView ℓ α₀ α τ_p
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.mutBorrow_sharedView ℓ α₀ α τ_p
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.shrLoan_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (ℓ : LoanId) (α : Option Lifetime) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.shrLoan ℓ α source) τ →
      SharedSubtypeVT Δ (.shrLoan ℓ α target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.shrLoan ℓ α source) σ →
      CompatType (.shrLoan ℓ α target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.shrLoan ℓ α source).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    have hwrapShape :
        (Value.shrLoan ℓ α target).toBC.shape =
          (Value.shrLoan ℓ α source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
  cases hview with
  | shrLoan hsource hτ hle hinner =>
      injection hsource
      subst_vars
      exact .shrLoan rfl rfl hle (h.sharedView hΓΔ hinner)
  | shrLoanLeft hsource hinner =>
      injection hsource
      subst_vars
      exact .shrLoanLeft rfl (h.sharedView hΓΔ hinner)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.shrLoan_sharedView ℓ α
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.shrLoan_sharedView ℓ α hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead (hcompatTarget hcompat)
  | lit hsource hτ => cases hsource
  | pair hsource hτ hleft hright => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadMutBorrowSkip hsource hinner => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrowSkip hsource hinner => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.shrLoan
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Γ source target)
    (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan ℓ α source).WellFormed Γ)
    (htargetWf : (Value.shrLoan ℓ α target).WellFormed Γ) :
    Value.SharedTransform Γ
      (.shrLoan ℓ α source) (.shrLoan ℓ α target) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.shrLoan_sharedView ℓ α
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.shrLoan ℓ α target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.shrLoan_sharedView ℓ α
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldFst hsource hP hinner => cases hsource
    | fieldSnd hsource hP hinner => cases hsource
}

private theorem Value.SharedTransform.pairLeft_sharedView
    {Γ : BC.LftCtx} {source target right : Value}
    (h : Value.SharedTransform Γ source target) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.pair source right) τ →
      SharedSubtypeVT Δ (.pair target right) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.pair source right) σ →
      CompatType (.pair target right) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.pair source right).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    have hwrapShape :
        (Value.pair target right).toBC.shape =
          (Value.pair source right).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
  cases hview with
  | pair hsource hτ hleft hright =>
      injection hsource
      subst_vars
      exact .pair rfl rfl (h.sharedView hΓΔ hleft) hright
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pairLeft_sharedView
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.pairLeft_sharedView hΓΔ hinner)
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
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.pairLeft
    {Γ : BC.LftCtx} {source target right : Value}
    (h : Value.SharedTransform Γ source target)
    (hsourceWf : (Value.pair source right).WellFormed Γ)
    (htargetWf : (Value.pair target right).WellFormed Γ) :
    Value.SharedTransform Γ
      (.pair source right) (.pair target right) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.pairLeft_sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.pair target right, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.pairLeft_sharedView
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | fieldFst hsource hP hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .fieldFst rfl rfl hinner', hpres⟩
    | fieldSnd hsource hP hinner =>
        injection hsource
        subst_vars
        exact ⟨out, π_out, .fieldSnd rfl rfl hinner,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
}

private theorem Value.SharedTransform.pairRight_sharedView
    {Γ : BC.LftCtx} {left source target : Value}
    (h : Value.SharedTransform Γ source target) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.pair left source) τ →
      SharedSubtypeVT Δ (.pair left target) τ := by
  intro Δ τ hΓΔ hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.pair left source) σ →
      CompatType (.pair left target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.pair left source).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    have hwrapShape :
        (Value.pair left target).toBC.shape =
          (Value.pair left source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
  cases hview with
  | pair hsource hτ hleft hright =>
      injection hsource
      subst_vars
      exact .pair rfl rfl hleft (h.sharedView hΓΔ hright)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.pairRight_sharedView
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.pairRight_sharedView hΓΔ hinner)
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
  | fakeMutLoan hsource hτ hle hinner => cases hsource
  | virtualMutLoanSkip hsource hinner => cases hsource
  | fakeMutLoanSkip hsource hinner => cases hsource
  | shrLoan hsource hτ hle hinner => cases hsource
  | box hsource hτ hinner => cases hsource
  | botBot hsource hτ hc => cases hsource
  | botEnter hsource hinner => cases hsource
  | shrLoanLeft hsource hinner => cases hsource
termination_by Δ τ _ _ => sizeOf τ

theorem Value.SharedTransform.pairRight
    {Γ : BC.LftCtx} {left source target : Value}
    (h : Value.SharedTransform Γ source target)
    (hsourceWf : (Value.pair left source).WellFormed Γ)
    (htargetWf : (Value.pair left target).WellFormed Γ) :
    Value.SharedTransform Γ
      (.pair left source) (.pair left target) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.pairRight_sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.pair left target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview => h.pairRight_sharedView
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | fieldFst hsource hP hinner =>
        injection hsource
        subst_vars
        exact ⟨out, π_out, .fieldFst rfl rfl hinner,
          fun hwf => ⟨hwf, fun hview => hview⟩⟩
    | fieldSnd hsource hP hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .fieldSnd rfl rfl hinner', hpres⟩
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
}

theorem Value.sharedTransform_write
    {Γ : BC.LftCtx}
    {source target old new : Value} {P : BC.PathElems}
    (hsourceWf : source.WellFormed Γ)
    (htargetWf : target.WellFormed Γ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hlocal : Value.SharedTransform Γ old new) :
    Value.SharedTransform Γ source target := by
  revert hsourceWf htargetWf hread hlocal
  induction hwrite generalizing old with
  | @base value replacement out projs hP hout =>
      intro hsourceWf htargetWf hread hlocal
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      exact hlocal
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
      exact (ih hsourceWf htargetWf hreadInner hlocal).box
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
      exact (ih hsourceWf.2.2 htargetWf.2.2
        hreadInner hlocal).mutBorrow ℓ α₀ α τ_p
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
      exact (ih hsourceWf.2.2.2.2 htargetWf.2.2.2.2
        hreadInner hlocal).deadMutBorrow α τ_p τ_c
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
      exact (ih hsourceWf.2.2.2 htargetWf.2.2.2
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
      exact (ih hsourceWf htargetWf hreadInner hlocal).fakeMutLoan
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
      exact (ih hsourceWf.2.2 htargetWf.2.2
        hreadInner hlocal).bot τ hsourceWf htargetWf
  | @shrLoan source new target inner out ℓ α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf htargetWf hreadInner hlocal).shrLoan
        ℓ α hsourceWf htargetWf
  | @fieldFst source new target left out right
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.1 htargetWf.1
        hreadInner hlocal).pairLeft hsourceWf htargetWf
  | @fieldSnd source new target left right out
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact (ih hsourceWf.2 htargetWf.2
        hreadInner hlocal).pairRight hsourceWf htargetWf

end BorrowCheck.LLBCA
