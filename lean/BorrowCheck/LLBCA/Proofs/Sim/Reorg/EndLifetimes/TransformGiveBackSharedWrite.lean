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
    have hwrapShape :
        (Value.box target).toBC.shape =
          (Value.box source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using
        congrArg BC.Shape.box h.shape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hwrapShape.trans hsourceShape)⟩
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
  shape := by
    simpa [Value.toBC, BC.Value.shape] using
      congrArg BC.Shape.box h.shape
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
    simp [Value.toBC, BC.Value.shape, h.shape]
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
  shape := by
    simp [Value.toBC, BC.Value.shape]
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
  shape := by
    simp [Value.toBC, BC.Value.shape]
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  shape := by
    simp [Value.toBC, BC.Value.shape]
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
  shape := by
    have hshape := h.shape
    simp [Value.toBC, BC.Value.shape] at hshape ⊢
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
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
  | tuple hsource hτ hlen hcomponents => cases hsource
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.tuple_shape
    {Γ : BC.LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform Γ source target)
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

private theorem Value.SharedTransform.tuple_sharedView
    {Γ : BC.LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform Γ source target)
    (hlookup : vs[i]? = some source) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.tuple vs) τ →
      SharedSubtypeVT Δ (.tuple (vs.set i target)) τ := by
  intro Δ τ hΓΔ hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htupleShape := h.tuple_shape hlookup
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.tuple vs) σ →
      CompatType (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (htupleShape.trans hsourceShape)⟩
  cases hview with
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
            h.sharedView hΓΔ hcomponent
        · simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using
            hcomponents j hjSource)
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.tuple_sharedView hlookup
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (h.tuple_sharedView hlookup hΓΔ hinner)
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

theorem Value.SharedTransform.tuple
    {Γ : BC.LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform Γ source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf : (Value.tuple vs).WellFormed Γ)
    (htargetWf :
      (Value.tuple (vs.set i target)).WellFormed Γ) :
    Value.SharedTransform Γ
      (.tuple vs) (.tuple (vs.set i target)) := by
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htargetLookup :
      (vs.set i target)[i]? = some target := by
    simp [hi]
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    shape := h.tuple_shape hlookup
    sharedView := h.tuple_sharedView hlookup
    placeDeref := ?_
  }
  intro Ω π π_out P δ out hlive hpe
  cases hpe with
  | base hP hout =>
      subst out
      exact ⟨.tuple (vs.set i target), π, .base hP rfl,
        fun _ => ⟨htargetWf,
          fun hview =>
            h.tuple_sharedView hlookup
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

private theorem Value.SharedTransform.tuples_shape
    {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform Γ vs[i] vs'[i]) :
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

private theorem Value.SharedTransform.tuples_sharedView
    {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform Γ vs[i] vs'[i]) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Δ (.tuple vs) τ →
      SharedSubtypeVT Δ (.tuple vs') τ := by
  intro Δ τ hΓΔ hview
  have htupleShape :=
    Value.SharedTransform.tuples_shape hlen hcomponents
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (.tuple vs) σ →
      CompatType (.tuple vs') σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (htupleShape.trans hsourceShape)⟩
  cases hview with
  | tuple hsource hτ hτlen hviews =>
      injection hsource with hvalues
      subst hvalues
      exact .tuple rfl hτ (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hΓΔ
          (hviews i hiSource))
  | bot hτ hcompat => exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.SharedTransform.tuples_sharedView hlen hcomponents
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (Value.SharedTransform.tuples_sharedView hlen hcomponents
          hΓΔ hinner)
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

theorem Value.SharedTransform.tuples
    {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform Γ vs[i] vs'[i])
    (hsourceWf : (Value.tuple vs).WellFormed Γ)
    (htargetWf : (Value.tuple vs').WellFormed Γ) :
    Value.SharedTransform Γ (.tuple vs) (.tuple vs') := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := Value.SharedTransform.tuples_shape hlen hcomponents
  sharedView :=
    Value.SharedTransform.tuples_sharedView hlen hcomponents
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.tuple vs', π, .base hP rfl,
          fun _ => ⟨htargetWf,
            fun hview =>
              Value.SharedTransform.tuples_sharedView
                hlen hcomponents (BC.Ctx.Le.refl Γ) hview⟩⟩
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
              componentTarget.WellFormed Γ := by
            have hwf := Values.WellFormed.get htargetWf index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).tuple hlookup hsourceWf htargetWf
      | _ => simp_all

end BorrowCheck.LLBCA
