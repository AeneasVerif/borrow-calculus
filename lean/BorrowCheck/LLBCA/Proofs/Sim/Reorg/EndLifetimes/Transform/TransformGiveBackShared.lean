module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation

@[expose] public section

namespace BorrowCheck.LLBCA

structure Value.SharedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (S : SymbolFacts) (source target : Value) : Prop where
  sourceWf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ S Α true
  targetWf : ∃ Α : BC.LftSet, target.WellFormed D Δ Γ S Α true
  shape : target.toBC.shape = source.toBC.shape
  sharedView : ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' S source τ →
    SharedSubtypeVT D Δ Γ' S target τ
  placeDeref : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {δ : Lifetime} {out : Value},
    BC.LftLive Γ δ →
    PlaceEval Γ Ω π source P (.deref δ) out π_out →
    ∃ out' π',
      PlaceEval Γ Ω π target P (.deref δ) out' π' ∧
      (∀ {Α : BC.LftSet}, out.WellFormed D Δ Γ S Α true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ S Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ S out τ →
          SharedSubtypeVT D Δ Γ S out' τ)
theorem Value.EndTransform.toSharedTransform {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ S Α Λ source target) :
    Value.SharedTransform D Δ Γ S source target := {
  sourceWf := ⟨Α, h.sourceWf⟩
  targetWf := ⟨Α, h.targetWf⟩
  shape := (h.subtypeBack.toCompat hD h.targetWf.toBC).toShape
  sharedView := h.sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact h.placeEval hpe (Or.inr ⟨δ, rfl⟩)
}

theorem Value.SharedTransform.refl {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    (hwf : v.WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S v v := {
  sourceWf := ⟨Α, hwf⟩
  targetWf := ⟨Α, hwf⟩
  shape := rfl
  sharedView := fun hΓ hview => hview
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact ⟨out, π_out, hpe,
      fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
}

theorem Value.SharedTransform.trans {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SharedTransform D Δ Γ S v₀ v₁)
    (h₁₂ : Value.SharedTransform D Δ Γ S v₁ v₂) :
    Value.SharedTransform D Δ Γ S v₀ v₂ := {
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
      obtain ⟨⟨Α_mid, hwfMid⟩, hview₁⟩ := hpres₁ hwf
      obtain ⟨hwfOut, hview₂⟩ := hpres₂ hwfMid
      exact ⟨hwfOut, fun hview => hview₂ (hview₁ hview)⟩⟩
}

theorem Value.SharedTransform.compatType {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {source target : Value} (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ S source target)
    {τ : BC.Value} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  obtain ⟨Α_s, hsourceWf⟩ := h.sourceWf
  obtain ⟨Α_t, htargetWf⟩ := h.targetWf
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    CompatType.wellFormed_target hD hsourceWf hcompat
  have hsourceShape : source.toBC.shape = τ.shape :=
    hcompat.toShape
  exact BC.Compat.ofShape htargetWf.toBC hwfτ
    (h.shape.trans hsourceShape)

theorem SubtypeSteps.toSharedTransform {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (hsteps : SubtypeSteps D Δ Γ S source target)
    (hsourceWf : source.WellFormed D Δ Γ S Α true)
    (hguard : Value.GuardsKnown S source) :
    Value.SharedTransform D Δ Γ S source target := by
  have hshape : target.toBC.shape = source.toBC.shape := by
    have hcompat : source.WeakWellFormed D Δ →
        target.WeakWellFormed D Δ ∧ BC.Compat D source.toBC target.toBC := by
      clear hsourceWf hguard
      induction hsteps with
      | refl => intro hw; exact ⟨hw, .refl rfl⟩
      | step hsub => exact hsub.weak_compat hD
      | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
          intro hw
          obtain ⟨hm, hc₀⟩ := ih₀₁ hw
          obtain ⟨ht, hc₁⟩ := ih₁₂ hm
          exact ⟨ht, hc₀.trans hc₁⟩
    exact (hcompat (hsourceWf.weak hD)).2.toShape.symm
  exact {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := hsteps.wellFormed hD ⟨Α, hsourceWf⟩
    shape := hshape
    sharedView := by
      intro Δ τ hΓΔ hview
      exact hsteps.sharedSubtype_of_le hD hΓΔ
        (BC.Ctx.Le.refl Γ) hΓΔ ⟨Α, hsourceWf⟩ hguard hview
    placeDeref := by
      intro Ω π π_out P δ out hlive hpe
      obtain ⟨out', π', hpe', hstepsOut, horigin⟩ :=
        hsteps.placeEval_sameEnv_guarded hpe (Or.inr ⟨δ, rfl⟩) π
      exact ⟨out', π', hpe',
        fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
          fun hview => hstepsOut.sharedSubtype_of_origin hD ⟨_, hwf⟩ hguard horigin hview⟩⟩
  }

private theorem Value.returnMutBorrow_sharedView {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {current : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : current.toBC = τ_c)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p current).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.mutBorrow ℓ α₀ α τ_p current) τ →
      SharedSubtypeVT D Δ Γ' S
        (.deadMutBorrow none τ_p τ_c none) τ := by
  intro Γ' τ hΓΓ' hview
  have hshape :
      (Value.deadMutBorrow none τ_p τ_c none).toBC.shape =
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC.shape := by
    simp only [Value.toBC]
    rw [hto]
    simp [BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.mutBorrow ℓ α₀ α τ_p current) σ →
      CompatType D
        (Value.deadMutBorrow none τ_p τ_c none) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p current).toBC.shape =
          σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | ifThenElseKnownIntroTrue ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.returnMutBorrow_sharedView hD hfixed hto hsourceWf htargetWf hΓΓ' hi) hc hw
  | ifThenElseKnownIntroFalse ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.returnMutBorrow_sharedView hD hfixed hto hsourceWf htargetWf hΓΓ' hi) hc hw
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.returnMutBorrow_sharedView hD hfixed hto hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.returnMutBorrow_sharedView hD hfixed hto hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | var hv hτ hcontains => cases hv
  | mutBorrow hsource hτ hle hpromise hinner =>
      injection hsource
      subst_vars
      have hdead : BC.LftDead Γ' _ :=
        .leDead (hΓΓ'.lftDead hfixed) hle
      exact .mutBorrowDeadRight rfl hdead
        (hcompatTarget
          (SharedSubtypeVT.toCompat
            (Γ := Γ') (Γwf := Γ) hD hsourceWf
            (.mutBorrow rfl rfl hle hpromise hinner)))
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnMutBorrow_sharedView
          hD hfixed hto hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.returnMutBorrow_sharedView
          hD hfixed hto hsourceWf htargetWf hΓΓ' hinner)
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
  | cyclicMutBorrow hsource hτ hle hp hc => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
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

theorem Value.SharedTransform.returnMutBorrow {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {current : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : current.toBC = τ_c)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p current).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p τ_c none).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.mutBorrow ℓ α₀ α τ_p current)
      (.deadMutBorrow none τ_p τ_c none) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp only [Value.toBC]
    rw [hto]
    simp [BC.Value.shape]
  sharedView :=
    Value.returnMutBorrow_sharedView
      hD hfixed hto hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow none τ_p τ_c none,
          π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview =>
              Value.returnMutBorrow_sharedView
                hD hfixed hto hsourceWf htargetWf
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
        exact (LftCtxWellFormed.not_live_of_dead
          (.leDead hfixed hle) hlive).elim
    | derefBox hsource hP hinner => cases hsource
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        cases hsource
    | enterDeadMutBorrow hsource hallow hinner => cases hsource
    | enterDeadShrBorrow hsource hallow hinner => cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.returnMutLoan_sharedView {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hcurrentWf : source.WellFormed D Δ Γ S Α true)
    (htargetWf : target.WellFormed D Δ Γ S Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ S source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hguard : Value.GuardsKnown S source) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S (.mutLoan vis ℓ α₀ α τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' S
        (if vis_l then Value.fakeMutLoan β target else target) τ := by
  intro Γ' τ hΓΓ' hview
  /- BC's shape function erases a mutable-loan wrapper, so the value given back
     and the source loan have the same shape whether the source is visible (BC
     image `mut_loan α (latestFuture τ_f τ_s)`) or hidden (BC image
     `latestFuture τ_f τ_s`, by `toBC`'s hidden-ML case), and whether
     `ReorgEnd-MutableBorrow-Kill` gives back a fake mutable loan or the bare
     restored value. -/
  have hshapeTarget :
      target.toBC.shape =
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        rw [hto]
        simp [BC.Value.shape]
    | false =>
        simp only [Value.toBC]
        rw [hto]
  have hshapeGiven :
      (if vis_l then Value.fakeMutLoan β target else target).toBC.shape =
        target.toBC.shape := by
    cases vis_l with
    | true => simp [Value.toBC, BC.Value.shape]
    | false => rfl
  have hshape := hshapeGiven.trans hshapeTarget
  have hwfSourceBC :
      BC.Value.WellFormed D Δ.toBC
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact BC.Value.WellFormed.mutLoan_iff.mpr
          (hto ▸ htargetWf.toBC)
    | false =>
        simp only [Value.toBC]
        exact hto ▸ htargetWf.toBC
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.mutLoan vis ℓ α₀ α τ_f τs) σ →
      CompatType D
        (if vis_l then Value.fakeMutLoan β target else target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ := by
      exact (BC.Compat.wellFormed_iff hD hcompat).mp hwfSourceBC
    have hsourceShape :
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape =
          σ.shape :=
      hcompat.toShape
    cases vis_l with
    | true =>
        exact BC.Compat.ofShape
            (by
              simp only [ite_true, Value.toBC]
              exact BC.Value.WellFormed.mutLoan_iff.mpr htargetWf.toBC)
            hwfσ (hshape.trans hsourceShape)
    | false =>
        exact BC.Compat.ofShape htargetWf.toBC hwfσ
          (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | ifThenElseKnownIntroTrue ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.returnMutLoan_sharedView hD hcurrentWf htargetWf hseq hto hguard hΓΓ' hi) hc hw
  | ifThenElseKnownIntroFalse ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.returnMutLoan_sharedView hD hcurrentWf htargetWf hseq hto hguard hΓΓ' hi) hc hw
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.returnMutLoan_sharedView hD hcurrentWf htargetWf hseq hto hguard hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.returnMutLoan_sharedView hD hcurrentWf htargetWf hseq hto hguard hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | var hv hτ hcontains => cases hv
  | mutLoan hsource hle hmem hshared hwt =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
        subtypedValSequence.exists_chain hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view hD
          hlen hfirst hlast hsubs htos
          (fun i hi hwf hgi hview =>
            hview.subtype_of_le hD hΓΓ' (BC.Ctx.Le.refl Γ)
              hΓΓ' hwf hgi (hsubs i hi))
          (BC.Ctx.Le.refl Γ) hcurrentWf hguard hmem
          (fun hwf hgw htoView => by
            have hexact := hwf.shared_toBC hD
            rw [htoView] at hexact
            exact SharedSubtypeVT.trans_resolved hD hwf hgw
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.trans hΓΓ'
                  (BC.Ctx.Le.kill_self Γ' _))))
              hshared hwt)
      cases vis_l with
      | true => exact .fakeMutLoanSkip rfl hsharedInner
      | false => exact hsharedInner
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnMutLoan_sharedView
          hD hcurrentWf htargetWf hseq hto hguard
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.returnMutLoan_sharedView
          hD hcurrentWf htargetWf hseq hto hguard hΓΓ' hinner)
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
  | cyclicMutBorrow hsource hτ hle hp hc => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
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
theorem Value.SharedTransform.returnMutLoan {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceLoanWf :
      (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ S Α true)
    (hcurrentWf : source.WellFormed D Δ Γ S Α true)
    (htargetWf : target.WellFormed D Δ Γ S Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ S source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hguard : Value.GuardsKnown S source) :
    Value.SharedTransform D Δ Γ S
      (.mutLoan vis ℓ α₀ α τ_f τs)
      (if vis_l then Value.fakeMutLoan β target else target) := {
  sourceWf := ⟨Α, hsourceLoanWf⟩
  targetWf := by
    cases vis_l with
    | true => exact ⟨Α, htargetWf⟩
    | false => exact ⟨Α, htargetWf⟩
  shape := by
    /- BC's shape function erases a mutable-loan wrapper, so this holds for a
       visible and for a hidden source loan alike, and whether
       `ReorgEnd-MutableBorrow-Kill` gives back a fake mutable loan or the bare
       restored value. -/
    have hshapeTarget :
        target.toBC.shape =
          (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          rw [hto]
          simp [BC.Value.shape]
      | false =>
          simp only [Value.toBC]
          rw [hto]
    cases vis_l with
    | true =>
        show (Value.fakeMutLoan β target).toBC.shape = _
        rw [show (Value.fakeMutLoan β target).toBC.shape =
          target.toBC.shape from by simp [Value.toBC, BC.Value.shape]]
        exact hshapeTarget
    | false => exact hshapeTarget
  sharedView :=
    Value.returnMutLoan_sharedView
      hD hcurrentWf htargetWf hseq hto hguard
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        refine ⟨if vis_l then Value.fakeMutLoan β target else target, π,
          .base hP rfl,
          fun hwf => ⟨?_,
            fun hview =>
              Value.returnMutLoan_sharedView
                hD hcurrentWf htargetWf hseq hto hguard
                (BC.Ctx.Le.refl Γ) hview⟩⟩
        cases vis_l with
        | true => exact ⟨Α, htargetWf⟩
        | false => exact ⟨Α, htargetWf⟩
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
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.killShrBorrow_sharedView {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ_b none).WellFormed D Δ Γ S Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' S
        (.shrBorrow ℓ P α₀ τ₀ α τ_b) τ →
      SharedSubtypeVT D Δ Γ' S
        (.deadShrBorrow none τ_b none) τ := by
  intro Γ' τ hΓΓ' hview
  have hshape :
      (Value.deadShrBorrow none τ_b none).toBC.shape =
        (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).toBC.shape := by
    simp [Value.toBC, BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.shrBorrow ℓ P α₀ τ₀ α τ_b) σ →
      CompatType D (Value.deadShrBorrow none τ_b none) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormed D Δ.toBC σ :=
      CompatType.wellFormed_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).toBC.shape =
          σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShape htargetWf.toBC hwfσ
      (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ifThenElseElim hv | ifThenElseKnownElim hv => cases hv
  | ifThenElseKnownIntroTrue ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroTrue rfl hg
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi) hc hw
  | ifThenElseKnownIntroFalse ht hg hi hc hw =>
      subst ht
      exact .ifThenElseKnownIntroFalse rfl hg
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi) hc hw
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank ht
      simp only [ht, BC.Value.resLoan.sizeOf_spec, BC.Value.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi)
  | resBorrowDeadRight ht hi =>
      have hsmall := resBorrowRight_rank ht
      simp only [ht, BC.Value.resBorrow.sizeOf_spec, BC.Value.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowDeadRight rfl
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv => cases hv
  | var hv hτ hcontains => cases hv
  | shrBorrow hsource hτ hle hshared hwt =>
      injection hsource
      subst_vars
      have hdead : BC.LftDead Γ' _ :=
        .leDead (hΓΓ'.lftDead hfixed) hle
      exact .shrBorrowDeadRight rfl hdead
        (hcompatTarget
          (SharedSubtypeVT.toCompat
            (Γ := Γ') (Γwf := Γ) hD hsourceWf
            (.shrBorrow rfl rfl hle hshared hwt)))
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.killShrBorrow_sharedView
          hD hfixed hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.killShrBorrow_sharedView
          hD hfixed hsourceWf htargetWf hΓΓ' hinner)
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
  | cyclicMutBorrow hsource hτ hle hp hc => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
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

theorem Value.SharedTransform.killShrBorrow {Δ : TyVarCtx} {S : SymbolFacts}
    {Γ : BC.LftCtx} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ P α₀ τ₀ α τ_b).WellFormed D Δ Γ S Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ_b none).WellFormed D Δ Γ S Α true) :
    Value.SharedTransform D Δ Γ S
      (.shrBorrow ℓ P α₀ τ₀ α τ_b)
      (.deadShrBorrow none τ_b none) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simp [Value.toBC, BC.Value.shape]
  sharedView :=
    Value.killShrBorrow_sharedView
      hD hfixed hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P' δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow none τ_b none,
          π, .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hview => Value.killShrBorrow_sharedView
              hD hfixed hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefShrBorrow hsource hloan hPk hallow hinner =>
        injection hsource
        subst_vars
        rcases hallow with himmut | ⟨γ, hk, hle⟩
        · cases himmut
        · injection hk
          subst_vars
          exact (LftCtxWellFormed.not_live_of_dead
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
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

end BorrowCheck.LLBCA

end
