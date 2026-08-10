import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBack
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SubtypeStepsPreservation

namespace BorrowCheck.LLBCA

variable {Ξ : TyVarCtx}

structure Value.SharedTransform
    (Ξ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  sourceWf : source.WellFormed Ξ Γ
  targetWf : target.WellFormed Ξ Γ
  shape : target.toBC.shape = source.toBC.shape
  sharedView : ∀ {Δ : BC.LftCtx} {τ : BC.Value},
    BC.Ctx.Le Γ Δ →
    SharedSubtypeVT Ξ Δ source τ →
    SharedSubtypeVT Ξ Δ target τ
  placeDeref : ∀ {Ω : Env} {π π_out : BC.Path}
    {P : Projs} {δ : Lifetime} {out : Value},
    BC.LftLive Γ δ →
    PlaceEval Γ Ω π source P (.deref δ) out π_out →
    ∃ out' π',
      PlaceEval Γ Ω π target P (.deref δ) out' π' ∧
      (out.WellFormed Ξ Γ →
        out'.WellFormed Ξ Γ ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT Ξ Γ out τ →
          SharedSubtypeVT Ξ Γ out' τ)

theorem Value.EndTransform.toSharedTransform
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform Ξ Γ Λ source target) :
    Value.SharedTransform Ξ Γ source target := {
  sourceWf := h.sourceWf
  targetWf := h.targetWf
  shape := h.subtypeBack.toCompat.toShape
  sharedView := h.sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact h.placeEval hpe (Or.inr ⟨δ, rfl⟩)
}

theorem Value.SharedTransform.refl
    {Γ : BC.LftCtx} {v : Value}
    (hwf : v.WellFormed Ξ Γ) :
    Value.SharedTransform Ξ Γ v v := {
  sourceWf := hwf
  targetWf := hwf
  shape := rfl
  sharedView := fun hΓ hview => hview
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact ⟨out, π_out, hpe,
      fun hwf => ⟨hwf, fun hview => hview⟩⟩
}

theorem Value.SharedTransform.trans
    {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SharedTransform Ξ Γ v₀ v₁)
    (h₁₂ : Value.SharedTransform Ξ Γ v₁ v₂) :
    Value.SharedTransform Ξ Γ v₀ v₂ := {
  sourceWf := h₀₁.sourceWf
  targetWf := h₁₂.targetWf
  shape := h₁₂.shape.trans h₀₁.shape
  sharedView := fun hΓ hview =>
    h₁₂.sharedView hΓ (h₀₁.sharedView hΓ hview)
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    obtain ⟨mid, π_mid, hpe₁, hpres₁⟩ :=
      h₀₁.placeDeref hlive hpe
    obtain ⟨out', π', hpe₂, hpres₂⟩ :=
      h₁₂.placeDeref hlive hpe₁
    exact ⟨out', π', hpe₂, fun hwf => by
      obtain ⟨hwfMid, hview₁⟩ := hpres₁ hwf
      obtain ⟨hwfOut, hview₂⟩ := hpres₂ hwfMid
      exact ⟨hwfOut, fun hview => hview₂ (hview₁ hview)⟩⟩
}

theorem Value.SharedTransform.compatType
    {Γ : BC.LftCtx} {source target : Value}
    (h : Value.SharedTransform Ξ Γ source target)
    {τ : BC.Value} (hcompat : CompatType source τ) :
    CompatType target τ := by
  obtain ⟨σ, hto, hc⟩ := hcompat
  have hsourceShape : source.toBC.shape = τ.shape :=
    (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
  exact ⟨target.toBC, ToBC.total target,
    BC.Compat.ofShape (h.shape.trans hsourceShape)⟩

theorem SubtypeSteps.toSharedTransform
    {Γ : BC.LftCtx} {source target : Value}
    (hsteps : SubtypeSteps Ξ Γ source target)
    (hsourceWf : source.WellFormed Ξ Γ) :
    Value.SharedTransform Ξ Γ source target := by
  have hshape : target.toBC.shape = source.toBC.shape := by
    clear hsourceWf
    induction hsteps with
    | refl => rfl
    | step hsub => exact hsub.toBC_shape.symm
    | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
        exact ih₁₂.trans ih₀₁
  exact {
    sourceWf := hsourceWf
    targetWf := hsteps.wellFormed hsourceWf
    shape := hshape
    sharedView := by
      intro Δ τ hΓΔ hview
      exact hsteps.sharedSubtype_of_le hΓΔ
        (BC.Ctx.Le.refl Γ) hΓΔ hsourceWf hview
    placeDeref := by
      intro Ω π π_out P δ out hlive hpe
      obtain ⟨out', π', hpe', hstepsOut⟩ :=
        hsteps.placeEval_sameEnv hpe (Or.inr ⟨δ, rfl⟩) π
      exact ⟨out', π', hpe',
        fun hwf => ⟨hstepsOut.wellFormed hwf,
          fun hview => hstepsOut.sharedSubtype hwf hview⟩⟩
  }

private theorem Value.returnMutBorrow_sharedView
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {current : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : ToBC current τ_c)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p current).WellFormed Ξ Γ)
    (htargetWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed Ξ Γ) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Ξ Δ
        (.mutBorrow ℓ α₀ α τ_p current) τ →
      SharedSubtypeVT Ξ Δ
        (.deadMutBorrow none τ_p τ_c none) τ := by
  intro Δ τ hΓΔ hview
  have hshape :
      (Value.deadMutBorrow none τ_p τ_c none).toBC.shape =
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC.shape := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    simp [BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType
        (Value.mutBorrow ℓ α₀ α τ_p current) σ →
      CompatType
        (Value.deadMutBorrow none τ_p τ_c none) σ := by
    intro σ hcompat
    obtain ⟨σ_v, htoSource, hc⟩ := hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC.shape =
          σ.shape :=
      (congrArg BC.Value.shape htoSource.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hshape.trans hsourceShape)⟩
  cases hview with
  | var hv hτ hcontains => cases hv
  | mutBorrow hsource hτ hle hpromise hinner =>
      injection hsource
      subst_vars
      have hdead : BC.LftDead Δ _ :=
        .leDead (hΓΔ.lftDead hfixed) hle
      exact .mutBorrowDeadRight rfl hdead
        (hcompatTarget
          (SharedSubtypeVT.toCompat
            (Γ := Δ) (Γwf := Γ) hsourceWf
            (.mutBorrow rfl rfl hle hpromise hinner)))
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnMutBorrow_sharedView
          hΓ hfixed hto hsourceWf htargetWf
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (Value.returnMutBorrow_sharedView
          hΓ hfixed hto hsourceWf htargetWf hΓΔ hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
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
theorem Value.SharedTransform.returnMutBorrow
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {current : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : ToBC current τ_c)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p current).WellFormed Ξ Γ)
    (htargetWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed Ξ Γ) :
    Value.SharedTransform Ξ Γ
      (.mutBorrow ℓ α₀ α τ_p current)
      (.deadMutBorrow none τ_p τ_c none) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    simp [BC.Value.shape]
  sharedView :=
    Value.returnMutBorrow_sharedView
      hΓ hfixed hto hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow none τ_p τ_c none,
          π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview =>
              Value.returnMutBorrow_sharedView
                hΓ hfixed hto hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefMutBorrow hsource hP hallow hinner =>
        rcases hallow with hmut | himmut | hnoShr
        · cases hmut
        · cases himmut
        · cases hnoShr
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        injection hsource
        injection hk
        subst_vars
        exact (hΓ.not_live_of_dead
          (.leDead hfixed hle) hlive).elim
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

private theorem Value.returnMutLoan_sharedView
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hcurrentWf : source.WellFormed Ξ Γ)
    (htargetWf : target.WellFormed Ξ Γ)
    (hseq :
      subtypedValSequence Ξ Γ Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs)) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Ξ Δ (.mutLoan ℓ α₀ α τ_f τs) τ →
      SharedSubtypeVT Ξ Δ (.fakeMutLoan β target) τ := by
  intro Δ τ hΓΔ hview
  have hshape :
      (Value.fakeMutLoan β target).toBC.shape =
        (Value.mutLoan ℓ α₀ α τ_f τs).toBC.shape := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    simp [BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.mutLoan ℓ α₀ α τ_f τs) σ →
      CompatType (Value.fakeMutLoan β target) σ := by
    intro σ hcompat
    obtain ⟨σ_v, htoSource, hc⟩ := hcompat
    have hsourceShape :
        (Value.mutLoan ℓ α₀ α τ_f τs).toBC.shape =
          σ.shape :=
      (congrArg BC.Value.shape htoSource.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hshape.trans hsourceShape)⟩
  cases hview with
  | var hv hτ hcontains => cases hv
  | mutLoan hsource hle hmem hshared =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
        subtypedValSequence.exists_chain hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view
          hlen hfirst hlast hsubs htos
          (fun i hi hwf hview =>
            hview.subtype_of_le hΓΔ (BC.Ctx.Le.refl Γ)
              hΓΔ hwf (hsubs i hi))
          (BC.Ctx.Le.refl Γ) hcurrentWf hmem
          (fun hwf htoView => by
            have hexact := hwf.shared_toBC
            rw [htoView.toBC_eq] at hexact
            exact SharedSubtypeVT.trans hwf
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.trans hΓΔ
                  (BC.Ctx.Le.kill_self Δ _))))
              hshared)
      exact .fakeMutLoanSkip rfl hsharedInner
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnMutLoan_sharedView
          hΓ hcurrentWf htargetWf hseq hto
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (Value.returnMutLoan_sharedView
          hΓ hcurrentWf htargetWf hseq hto hΓΔ hinner)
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

theorem Value.SharedTransform.returnMutLoan
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hsourceLoanWf :
      (Value.mutLoan ℓ α₀ α τ_f τs).WellFormed Ξ Γ)
    (hcurrentWf : source.WellFormed Ξ Γ)
    (htargetWf : target.WellFormed Ξ Γ)
    (hseq :
      subtypedValSequence Ξ Γ Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs)) :
    Value.SharedTransform Ξ Γ
      (.mutLoan ℓ α₀ α τ_f τs)
      (.fakeMutLoan β target) := {
  sourceWf := hsourceLoanWf
  targetWf := htargetWf
  shape := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    simp [BC.Value.shape]
  sharedView :=
    Value.returnMutLoan_sharedView
      hΓ hcurrentWf htargetWf hseq hto
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan β target, π, .base hP rfl,
          fun hwf => ⟨htargetWf,
            fun hview =>
              Value.returnMutLoan_sharedView
                hΓ hcurrentWf htargetWf hseq hto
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
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
}

private theorem Value.killShrBorrow_sharedView
    {Γ : BC.LftCtx} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).WellFormed Ξ Γ)
    (htargetWf :
      (Value.deadShrBorrow none τ_b none).WellFormed Ξ Γ) :
    ∀ {Δ : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Δ →
      SharedSubtypeVT Ξ Δ
        (.shrBorrow ℓ P α₀ τ₀ α τ_b) τ →
      SharedSubtypeVT Ξ Δ
        (.deadShrBorrow none τ_b none) τ := by
  intro Δ τ hΓΔ hview
  have hshape :
      (Value.deadShrBorrow none τ_b none).toBC.shape =
        (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).toBC.shape := by
    simp [Value.toBC, BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType (Value.shrBorrow ℓ P α₀ τ₀ α τ_b) σ →
      CompatType (Value.deadShrBorrow none τ_b none) σ := by
    intro σ hcompat
    obtain ⟨σ_v, hto, hc⟩ := hcompat
    have hsourceShape :
        (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).toBC.shape =
          σ.shape :=
      (congrArg BC.Value.shape hto.toBC_eq).trans hc.toShape
    exact ⟨_, ToBC.total _,
      BC.Compat.ofShape (hshape.trans hsourceShape)⟩
  cases hview with
  | var hv hτ hcontains => cases hv
  | shrBorrow hsource hτ hle hshared =>
      injection hsource
      subst_vars
      have hdead : BC.LftDead Δ _ :=
        .leDead (hΓΔ.lftDead hfixed) hle
      exact .shrBorrowDeadRight rfl hdead
        (hcompatTarget
          (SharedSubtypeVT.toCompat
            (Γ := Δ) (Γwf := Γ) hsourceWf
            (.shrBorrow rfl rfl hle hshared)))
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.killShrBorrow_sharedView
          hΓ hfixed hsourceWf htargetWf
          (hΓΔ.trans (BC.Ctx.Le.kill_self Δ _)) hinner)
  | shrLoanDeadRight hτ hdead hinner =>
      exact .shrLoanDeadRight hτ hdead
        (Value.killShrBorrow_sharedView
          hΓ hfixed hsourceWf htargetWf hΓΔ hinner)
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
theorem Value.SharedTransform.killShrBorrow
    {Γ : BC.LftCtx} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).WellFormed Ξ Γ)
    (htargetWf :
      (Value.deadShrBorrow none τ_b none).WellFormed Ξ Γ) :
    Value.SharedTransform Ξ Γ
      (.shrBorrow ℓ P α₀ τ₀ α τ_b)
      (.deadShrBorrow none τ_b none) := {
  sourceWf := hsourceWf
  targetWf := htargetWf
  shape := by simp [Value.toBC, BC.Value.shape]
  sharedView :=
    Value.killShrBorrow_sharedView
      hΓ hfixed hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P' δ out hlive hpe
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow none τ_b none,
          π, .base hP rfl, fun hwf => ⟨htargetWf,
            fun hview => Value.killShrBorrow_sharedView
              hΓ hfixed hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        injection hsource
        subst_vars
        rcases hallow with himmut | ⟨γ, hk, hle⟩
        · cases himmut
        · injection hk
          subst_vars
          exact (hΓ.not_live_of_dead
            (.leDead hfixed hle) hlive).elim
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
}

end BorrowCheck.LLBCA
