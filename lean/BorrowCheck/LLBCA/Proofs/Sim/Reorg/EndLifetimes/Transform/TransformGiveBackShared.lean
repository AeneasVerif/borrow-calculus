module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

structure Value.SharedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  sourceWf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ Α true
  targetWf : ∃ Α : BC.LftSet, target.WellFormed D Δ Γ Α true
  shape : target.toBC.shape = source.toBC.shape
  hiddenLive : source.HiddenLive Γ → target.HiddenLive Γ
  sharedView : ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' target τ
  placeDeref : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {δ : Lifetime} {out : Value},
    BC.LftLive Γ δ →
    PlaceEval Γ Ω π source P (.deref δ) out π_out →
    ∃ out' π',
      PlaceEval Γ Ω π target P (.deref δ) out' π' ∧
      Value.PlaceKept D Δ Γ out out'
theorem Value.EndTransform.toSharedTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target) :
    Value.SharedTransform D Δ Γ source target := {
  sourceWf := ⟨Α, h.sourceWf⟩
  targetWf := ⟨Α, h.targetWf⟩
  shape := (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed).toShape
  hiddenLive := h.hiddenLive
  sharedView := h.sharedView
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact h.placeEval hpe (Or.inr ⟨δ, rfl⟩)
}

theorem Value.SharedTransform.refl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ v v := {
  sourceWf := ⟨Α, hwf⟩
  targetWf := ⟨Α, hwf⟩
  shape := rfl
  hiddenLive := id
  sharedView := fun hΓ hview => hview
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact ⟨out, π_out, hpe,
      Value.PlaceKept.refl _⟩
}

theorem Value.SharedTransform.trans {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SharedTransform D Δ Γ v₀ v₁)
    (h₁₂ : Value.SharedTransform D Δ Γ v₁ v₂) :
    Value.SharedTransform D Δ Γ v₀ v₂ := {
  sourceWf := h₀₁.sourceWf
  targetWf := h₁₂.targetWf
  shape := h₁₂.shape.trans h₀₁.shape
  hiddenLive := fun hl => h₁₂.hiddenLive (h₀₁.hiddenLive hl)
  sharedView := fun hΓ hview =>
    h₁₂.sharedView hΓ (h₀₁.sharedView hΓ hview)
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    obtain ⟨mid, π_mid, hpe₁, hpres₁⟩ :=
      h₀₁.placeDeref hlive hpe
    obtain ⟨out', π', hpe₂, hpres₂⟩ :=
      h₁₂.placeDeref hlive hpe₁
    exact ⟨out', π', hpe₂, hpres₁.trans hpres₂⟩
}

theorem Value.SharedTransform.compatType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {source target : Value} (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    {τ : BC.Ty} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  obtain ⟨Α_s, hsourceWf⟩ := h.sourceWf
  obtain ⟨Α_t, htargetWf⟩ := h.targetWf
  have hwfτ : BC.Ty.WellFormedL D Δ.toBC τ :=
    hcompat.wellFormedL_target hD hsourceWf
  have hsourceShape : source.toBC.shape = τ.shape :=
    hcompat.toShape
  exact BC.Compat.ofShapeRec htargetWf.toBC hwfτ (htargetWf.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
    (h.shape.trans hsourceShape)

theorem SubtypeSteps.toSharedTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hsourceWf : source.WellFormed D Δ Γ Α true) (hHL : source.HiddenLive Γ) :
    Value.SharedTransform D Δ Γ source target := by
  have hshape : target.toBC.shape = source.toBC.shape := by
    have hcompat : source.WeakWellFormed D Δ →
        target.WeakWellFormed D Δ ∧ BC.Compat D source.toBC target.toBC := by
      clear hsourceWf hHL
      induction hsteps with
      | refl => intro hw; exact ⟨hw, .refl⟩
      | step hsub => exact hsub.weak_compat hD
      | trans h₀₁ h₁₂ ih₀₁ ih₁₂ =>
          intro hw
          obtain ⟨hm, hc₀⟩ := ih₀₁ hw
          obtain ⟨ht, hc₁⟩ := ih₁₂ hm
          exact ⟨ht, hc₀.trans hc₁⟩
    exact (hcompat (hsourceWf.weak hD)).2.toShape.symm
  exact {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := hsteps.wellFormed_of_hiddenLive hD ⟨Α, hsourceWf⟩ hHL
    shape := hshape
    hiddenLive := fun hl η hη => hl η (hsteps.hidden_subset η hη)
    sharedView := by
      intro Δ τ hΓΔ hview
      exact hsteps.sharedSubtype_of_le hD hΓΔ
        (BC.Ctx.Le.refl Γ) hΓΔ ⟨Α, hsourceWf⟩ hHL hview
    placeDeref := by
      intro Ω π π_out P δ out hlive hpe
      obtain ⟨out', π', hpe', hstepsOut⟩ :=
        hsteps.placeEval_sameEnv hpe (Or.inr ⟨δ, rfl⟩) π
      exact ⟨out', π', hpe',
        hstepsOut.placeKept hD⟩
  }

private theorem Value.returnBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {current b : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b)
    (hshape : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC.shape = b.toBC.shape)
    (hcore : (current.sharedCore D) = τ_c_0)
    (hsourceWf : b.WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' b τ →
      SharedSubtypeVT D Δ Γ'
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D b σ →
      CompatType D
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    have hsourceShape :
        b.toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | consVariants hv | variantsAdt hv | variantsCons hv =>
      cases hb with | mutBorrow | pinned => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.returnBorrow_sharedView hD hfixed hb hshape hcore hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.returnBorrow_sharedView hD hfixed hb hshape hcore hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv =>
      cases hb with | mutBorrow | pinned => cases hv
  | var hv hτ hcontains =>
      cases hb with | mutBorrow | pinned => cases hv
  | mutBorrow hsource hτ hle hpromise hinner =>
      /- The ended borrow pins the shared core of the borrowed value as its
         initial current view, and every shared view of the value is bounded
         by its shared core. -/
      cases hb with
      | pinned => cases hsource
      | mutBorrow => ?_
      cases hsource
      subst hτ
      have hcoreLe := hinner.toSharedCore_le hD hsourceWf.2.2.2.1 hΓΓ'
      rw [hcore] at hcoreLe
      exact .deadMutBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hpromise
        hcoreLe
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdeadR hcompat =>
      exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdeadR hcompat =>
      exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnBorrow_sharedView
          hD hfixed hb hshape hcore hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.returnBorrow_sharedView
          hD hfixed hb hshape hcore hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ =>
      cases hb with | mutBorrow | pinned => cases hsource
  | tuple hsource hτ hlen hcomponents =>
      cases hb with | mutBorrow | pinned => cases hsource
  | deadMutBorrow hsource hτ hle hp hc =>
      cases hb with | mutBorrow | pinned => cases hsource
  | shrBorrow hsource hτ hle hshared =>
      cases hb with | mutBorrow | pinned => cases hsource
  | deadShrBorrow hsource hτ hle hshared =>
      cases hb with | mutBorrow | pinned => cases hsource
  | mutLoan hsource hle hmem hshared =>
      cases hb with | mutBorrow | pinned => cases hsource
  | cyclicMutBorrow hsource hτ hle hp hc =>
      cases hb with | mutBorrow | pinned => cases hsource
  | pinnedMutBorrow hsource hτ hle hpromise hinner =>
      cases hb with
      | mutBorrow => cases hsource
      | pinned => ?_
      cases hsource
      subst hτ
      have hcoreLe := hinner.toSharedCore_le hD hsourceWf.2.2.2.1 hΓΓ'
      rw [hcore] at hcoreLe
      exact .deadMutBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hpromise
        hcoreLe
  | folded hsource =>
      cases hb with | mutBorrow | pinned => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc =>
      cases hb with | mutBorrow | pinned => cases hsource
  | virtualMutLoan hsource hle hmem hshared =>
      cases hb with | mutBorrow | pinned => cases hsource
  | fakeMutLoan hsource hτ hle hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | virtualMutLoanSkip hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | fakeMutLoanSkip hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | shrLoan hsource hτ hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | box hsource hτ hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | botBot hsource hτ hc =>
      cases hb with | mutBorrow | pinned => cases hsource
  | botEnter hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | deadMutBorrowEnter hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | deadShrBorrowEnter hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | shrLoanLeft hsource hinner =>
      cases hb with | mutBorrow | pinned => cases hsource
  | adt | variants =>
      cases hb with | mutBorrow | pinned => simp only [reduceCtorEq] at *
  | cons =>
      cases hb with | mutBorrow | pinned => simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.returnBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {current b : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hb : Value.GiveBackBorrow ℓ α₀ τ_p_0 τ_p current b)
    (hshape : (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC.shape = b.toBC.shape)
    (hcore : (current.sharedCore D) = τ_c_0)
    (hsourceWf : b.WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ b
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := hshape
  hiddenLive := fun _ η hη => by simp [Value.hidden] at hη
  sharedView :=
    Value.returnBorrow_sharedView
      hD hfixed hb hshape hcore hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi =>
        cases hb with | mutBorrow | pinned => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | cyclicResBorrow hv =>
        cases hb with | mutBorrow | pinned => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none,
          π, .base hP rfl,
          fun hwf hHL => ⟨⟨Α, htargetWf⟩, by intro η hη; simp [Value.hidden] at hη,
            fun hview =>
              Value.returnBorrow_sharedView
                hD hfixed hb hshape hcore hsourceWf htargetWf
                (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefMutBorrow hsource hP hallow hinner =>
        cases hb with
        | pinned => cases hsource
        | mutBorrow => ?_
        cases hsource
        rcases hallow with hmut | himmut | hnoShr
        · cases hmut
        · cases himmut
        · cases hnoShr
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hb with
        | pinned => cases hsource
        | mutBorrow => ?_
        cases hsource
        injection hk
        subst_vars
        exact (LftCtxWellFormed.not_live_of_dead
          (.leDead hfixed hle) hlive).elim
    | derefBox hsource hP hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | derefPinnedMutBorrow hsource hP hk hinner =>
        cases hb with
        | mutBorrow => cases hsource
        | pinned => ?_
        cases hsource
        rcases hk with hk | ⟨γ, hk, hle⟩
        · cases hk
        · injection hk
          subst_vars
          exact (LftCtxWellFormed.not_live_of_dead
            (.leDead hfixed hle) hlive).elim
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterSharedLoan hsource hk hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterVirtualMutLoan hsource hallow hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterFakeMutLoan hsource hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | cyclicMutLoan hsource hborrow hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterVirtualBottom hsource hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterDeadMutBorrow hsource hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | enterDeadShrBorrow hsource hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | fieldTuple hsource hlookup hP hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | fieldAdt hsource hlookup hP hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
    | fieldVariants hsource hlookup hP hinner =>
        cases hb with | mutBorrow | pinned => cases hsource
}

theorem Value.SharedTransform.returnMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {current : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : current.toBC = τ_c)
    (hcore : (current.sharedCore D) = τ_c_0)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) :=
  Value.SharedTransform.returnBorrow hD hfixed (.mutBorrow α)
    (by simp only [Value.toBC]; rw [hto]; simp [BC.Ty.shape]) hcore hsourceWf htargetWf

private theorem Value.returnMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hcurrentWf : source.WellFormed D Δ Γ Α true)
    (hcurHL : source.HiddenLive Γ)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' (.mutLoan vis ℓ α₀ α τ_f τs) τ →
      SharedSubtypeVT D Δ Γ'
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
        simp [BC.Ty.shape]
    | false =>
        simp only [Value.toBC]
        rw [hto]
  have hshapeGiven :
      (if vis_l then Value.fakeMutLoan β target else target).toBC.shape =
        target.toBC.shape := by
    cases vis_l with
    | true => simp [Value.toBC, BC.Ty.shape]
    | false => rfl
  have hshape := hshapeGiven.trans hshapeTarget
  have hwfSourceBC :
      BC.Ty.WellFormedL D Δ.toBC
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact BC.Ty.WellFormedL.mutLoan_iff.mpr
          (hto ▸ htargetWf.toBC)
    | false =>
        simp only [Value.toBC]
        exact hto ▸ htargetWf.toBC
  have hclSourceBC : (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.Closed := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        have := hto ▸ htargetWf.toBC_closed
        lcv_close
    | false =>
        simp only [Value.toBC]
        exact hto ▸ htargetWf.toBC_closed
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (Value.mutLoan vis ℓ α₀ α τ_f τs) σ →
      CompatType D
        (if vis_l then Value.fakeMutLoan β target else target) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      (hcompat.wellFormedL_iff hD hclSourceBC).mp hwfSourceBC
    have hsourceShape :
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape =
          σ.shape :=
      hcompat.toShape
    have hclSourceBC : (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.Closed := by
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact ⟨trivial, hto ▸ (htargetWf.weak hD).toBC_closed⟩
      | false =>
          simp only [Value.toBC]
          exact hto ▸ (htargetWf.weak hD).toBC_closed
    have hclσ : σ.Closed := (BC.Compat.closed_iff hD hcompat).mp hclSourceBC
    cases vis_l with
    | true =>
        exact BC.Compat.ofShapeRec
            (by
              simp only [ite_true, Value.toBC]
              exact BC.Ty.WellFormedL.mutLoan_iff.mpr htargetWf.toBC)
            hwfσ
            (by
              simp only [ite_true, Value.toBC]
              exact ⟨by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.LC_ofOpt],
                (htargetWf.weak hD).toBC_closed⟩)
            hclσ (hshape.trans hsourceShape)
    | false =>
        exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed hclσ
          (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.returnMutLoan_sharedView hD hcurrentWf hcurHL htargetWf hseq hto hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.returnMutLoan_sharedView hD hcurrentWf hcurHL htargetWf hseq hto hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | mutLoan hsource hle hmem hshared =>
      injection hsource
      subst_vars
      obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
        subtypedValSequence.exists_chain hseq
      have hsharedInner :=
        SharedSubtypeVT.chain_from_stored_view hD
          hcurHL
          hlen hfirst hlast hsubs htos
          (fun i hi hHLi hwf hview =>
            hview.subtype_of_le (hHL := hHLi) hD hΓΓ' (BC.Ctx.Le.refl Γ)
              hΓΓ' hwf (hsubs i hi))
          (BC.Ctx.Le.refl Γ) hcurrentWf hmem
          (fun hwf htoView => by
            have hexact := hwf.shared_toBC hD
            rw [htoView] at hexact
            exact SharedSubtypeVT.trans hD hwf
              (.mutLoanRight rfl
                (hexact.mono (BC.Ctx.Le.trans hΓΓ'
                  (BC.Ctx.Le.kill_self Γ' _))))
              hshared)
      cases vis_l with
      | true => exact .fakeMutLoanSkip rfl hsharedInner
      | false => exact hsharedInner
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdeadR hcompat =>
      exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdeadR hcompat =>
      exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.returnMutLoan_sharedView
          hD hcurrentWf hcurHL htargetWf hseq hto
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.returnMutLoan_sharedView
          hD hcurrentWf hcurHL htargetWf hseq hto hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | shrBorrow hsource hτ hle hshared => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | cyclicMutBorrow hsource hτ hle hp hc => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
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
  | adt | variants =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.returnMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hsourceLoanWf :
      (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α true)
    (hcurrentWf : source.WellFormed D Δ Γ Α true)
    (hcurHL : source.HiddenLive Γ)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ Γ Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    Value.SharedTransform D Δ Γ
      (.mutLoan vis ℓ α₀ α τ_f τs)
      (if vis_l then Value.fakeMutLoan β target else target) := {
  sourceWf := ⟨Α, hsourceLoanWf⟩
  targetWf := by
    cases vis_l with
    | true => exact ⟨Α, htargetWf⟩
    | false => exact ⟨Α, htargetWf⟩
  hiddenLive := fun _ => by
    cases vis_l with
    | true => exact fun η hη => hcurHL η (hseq.subtypeSteps.hidden_subset η hη)
    | false => exact fun η hη => hcurHL η (hseq.subtypeSteps.hidden_subset η hη)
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
          simp [BC.Ty.shape]
      | false =>
          simp only [Value.toBC]
          rw [hto]
    cases vis_l with
    | true =>
        show (Value.fakeMutLoan β target).toBC.shape = _
        rw [show (Value.fakeMutLoan β target).toBC.shape =
          target.toBC.shape from by simp [Value.toBC, BC.Ty.shape]]
        exact hshapeTarget
    | false => exact hshapeTarget
  sharedView :=
    Value.returnMutLoan_sharedView
      hD hcurrentWf hcurHL htargetWf hseq hto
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
          fun hwf hHL => ⟨?_, ?_,
            fun hview =>
              Value.returnMutLoan_sharedView
                hD hcurrentWf hcurHL htargetWf hseq hto
                (BC.Ctx.Le.refl Γ) hview⟩⟩
        · cases vis_l with
          | true => exact ⟨Α, htargetWf⟩
          | false => exact ⟨Α, htargetWf⟩
        · cases vis_l with
          | true => exact fun η hη => hcurHL η (hseq.subtypeSteps.hidden_subset η hη)
          | false => exact fun η hη => hcurHL η (hseq.subtypeSteps.hidden_subset η hη)
    | derefBox hsource hP hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

private theorem Value.killShrBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ_b : BC.Ty}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ α₀ τ₀ α τ_b).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ₀ τ_b none).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.shrBorrow ℓ α₀ τ₀ α τ_b) τ →
      SharedSubtypeVT D Δ Γ'
        (.deadShrBorrow none τ₀ τ_b none) τ := by
  intro Γ' τ hΓΓ' hview
  have hshape :
      (Value.deadShrBorrow none τ₀ τ_b none).toBC.shape =
        (Value.shrBorrow ℓ α₀ τ₀ α τ_b).toBC.shape := by
    simp [Value.toBC, BC.Ty.shape]
  have hcompatTarget : ∀ {σ : BC.Ty},
      CompatType D (Value.shrBorrow ℓ α₀ τ₀ α τ_b) σ →
      CompatType D (Value.deadShrBorrow none τ₀ τ_b none) σ := by
    intro σ hcompat
    have hwfσ : BC.Ty.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    have hsourceShape :
        (Value.shrBorrow ℓ α₀ τ₀ α τ_b).toBC.shape =
          σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  cases hview with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | consVariants hv | variantsAdt hv | variantsCons hv => cases hv
  | resLoanDeadRight ht hd hp hf hi =>
      have hsmall := resLoanRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resLoan.sizeOf_spec, BC.Ty.mutLoan.sizeOf_spec] at hsmall
      subst ht
      exact .resLoanDeadRight rfl hd hp hf
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi)
  | resBorrowRight ht hi =>
      have hsmall := resBorrowRight_rank_ofOpt ht
      simp only [ht, BC.Ty.resBorrow.sizeOf_spec, BC.Ty.mutBorrow.sizeOf_spec] at hsmall
      subst ht
      exact .resBorrowRight rfl
        (Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hΓΓ' hi)
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | fnPtr hv => cases hv
  | var hv hτ hcontains => cases hv
  | shrBorrow hsource hτ hle hshared =>
      /- The ended borrow keeps the stored initial view `τ₀` as its pin. -/
      cases hsource
      subst hτ
      exact .deadShrBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hshared
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutBorrowDeadRight hτ hdeadR hcompat =>
      exact .mutBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdeadR hcompat =>
      exact .shrBorrowDeadRight hτ hdeadR (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (Value.killShrBorrow_sharedView
          hD hfixed hsourceWf htargetWf
          (hΓΓ'.trans (BC.Ctx.Le.kill_self Γ' _)) hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (Value.killShrBorrow_sharedView
          hD hfixed hsourceWf htargetWf hΓΓ' hinner)
  | lit hsource hτ => cases hsource
  | tuple hsource hτ hlen hcomponents => cases hsource
  | mutBorrow hsource hτ hle hp hinner => cases hsource
  | deadMutBorrow hsource hτ hle hp hc => cases hsource
  | deadShrBorrow hsource hτ hle hshared => cases hsource
  | mutLoan hsource hle hmem hshared => cases hsource
  | cyclicMutBorrow hsource hτ hle hp hc => cases hsource
  | pinnedMutBorrow hsource => cases hsource
  | folded hsource => cases hsource
  | cyclicMutLoan hsource hmemCyc hsharedCyc => cases hsource
  | virtualMutLoan hsource hle hmem hshared => cases hsource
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
  | adt | variants =>
      simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
termination_by Γ' τ _ _ => sizeOf τ

theorem Value.SharedTransform.killShrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ_b : BC.Ty}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ α₀ τ₀ α τ_b).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ₀ τ_b none).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α τ_b)
      (.deadShrBorrow none τ₀ τ_b none) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simp [Value.toBC, BC.Ty.shape]
  hiddenLive := fun _ η hη => by simp [Value.hidden] at hη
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
        exact ⟨.deadShrBorrow none τ₀ τ_b none,
          π, .base hP rfl, fun hwf hHL => ⟨⟨Α, htargetWf⟩, by intro η hη; simp [Value.hidden] at hη,
            fun hview => Value.killShrBorrow_sharedView
              hD hfixed hsourceWf htargetWf
              (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefShrBorrow hsource hloan hallow hinner =>
        injection hsource
        subst_vars
        rcases hallow with himmut | ⟨γ, hk, hle⟩
        · cases himmut
        · injection hk
          subst_vars
          exact (LftCtxWellFormed.not_live_of_dead
            (.leDead hfixed hle) hlive).elim
    | derefBox hsource hP hinner => cases hsource
    | derefPinnedMutBorrow hsource => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | enterDeadMutBorrow hsource hinner => cases hsource
    | enterDeadShrBorrow hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
    | fieldVariants hsource hlookup hP hinner => cases hsource
}

end BorrowCheck.LLBCA

end
