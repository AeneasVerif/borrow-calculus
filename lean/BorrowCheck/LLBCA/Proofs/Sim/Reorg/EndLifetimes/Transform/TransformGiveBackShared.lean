module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBack
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SubtypeStepsPreservation
public import BorrowCheck.LLBCA.Proofs.Typing.SharedCore

@[expose] public section

namespace BorrowCheck.LLBCA

structure Value.SharedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  sourceWf : ∃ Α : BC.LftSet, source.WellFormed D Δ Γ Α true
  targetWf : ∃ Α : BC.LftSet, target.WellFormed D Δ Γ Α true
  shape : target.toBC.shape = source.toBC.shape
  /-- The view transport needs the hidden constraints recorded below the mode for the *target*
      (`Value.SatBelowMode`), which the views up to saturation provide. -/
  sharedView : ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
    BC.Ctx.Le Γ Γ' →
    Value.SatBelowModeB Γ' U m target →
    SharedSubtypeVTB D Δ U Γ' m source τ →
    SharedSubtypeVTB D Δ U Γ' m target τ
  /-- Lean-only: the hidden constraints recorded for the source are recorded for the target or
      entailed, in every weakening of the context. -/
  shcRev : Value.ShcRev Γ source target
  /-- Lean-only: the segments of the logical reads with live path conditions are kept
      (`Value.SegLive`), for the positional bounds `Value.BoundAtLoan`. -/
  segLive : Value.SegLive Γ source target

theorem Value.EndTransform.toSharedTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target) :
    Value.SharedTransform D Δ Γ source target := {
  sourceWf := ⟨Α, h.sourceWf⟩
  targetWf := ⟨Α, h.targetWf⟩
  shape := (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed).toShape
  sharedView := fun hm hΓ hsat hview =>
    h.sharedView hm hΓ (h.shcRev.satBelowModeB hΓ hsat) hview
  shcRev := h.shcRev
  segLive := h.segLive
}

/-- The hidden constraints justified below the mode inside the target of a shared transform
    give those of its source, in every weakening of the context. -/
theorem Value.SharedTransform.satBelow_rev {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ') (hs : Value.SatBelow Γ' H m target) :
    Value.SatBelow Γ' H m source :=
  h.shcRev.satBelow hle hs

theorem Value.SharedTransform.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ v v := {
  sourceWf := ⟨Α, hwf⟩
  targetWf := ⟨Α, hwf⟩
  shape := rfl
  sharedView := fun _ _ _ hview => hview
  shcRev := Value.ShcRev.refl v
  segLive := .refl
}

/-- The bounded views up to saturation of a shared loan's content, in a mode below visible
    bounds, are transported by a shared transform. -/
theorem Value.SharedTransform.upToSat {Δ : TyVarCtx} {Γ : LftCtx}
    {U : List (Option Lifetime)} {v v' : Value} {α₀ : Lifetime} {τ : BC.Value}
    (h : Value.SharedTransform D Δ Γ v v') (hαU : ∀ u ∈ U, BC.LftLe Γ (some α₀) u)
    (hvis : Value.BoundsVisible Γ U)
    (hv : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ) :
    SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v' τ :=
  hv.transport hαU hvis (fun hle hs => h.shcRev.satBelow hle hs)
    (fun hle hs => h.shcRev.satBelowBound hle hs)
    (fun hm hle _ hsat' hview => h.sharedView hm hle hsat' hview)

theorem Value.SharedTransform.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SharedTransform D Δ Γ v₀ v₁)
    (h₁₂ : Value.SharedTransform D Δ Γ v₁ v₂) :
    Value.SharedTransform D Δ Γ v₀ v₂ := {
  sourceWf := h₀₁.sourceWf
  targetWf := h₁₂.targetWf
  shape := h₁₂.shape.trans h₀₁.shape
  sharedView := fun hm hΓ hsat hview =>
    h₁₂.sharedView hm hΓ hsat
      (h₀₁.sharedView hm hΓ (h₁₂.shcRev.satBelowModeB hΓ hsat) hview)
  shcRev := h₀₁.shcRev.trans h₁₂.shcRev
  segLive := h₀₁.segLive.trans h₁₂.segLive
}

theorem Value.SharedTransform.compatType {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value} (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    {τ : BC.Value} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  obtain ⟨Α_s, hsourceWf⟩ := h.sourceWf
  obtain ⟨Α_t, htargetWf⟩ := h.targetWf
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ :=
    hcompat.wellFormedL_target hD hsourceWf
  have hsourceShape : source.toBC.shape = τ.shape :=
    hcompat.toShape
  exact BC.Compat.ofShapeRec htargetWf.toBC hwfτ (htargetWf.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
    (h.shape.trans hsourceShape)

theorem SubtypeSteps.toSharedTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (hsteps : SubtypeSteps D Δ Γ source target)
    (hsourceWf : source.WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ source target := by
  have hshape : target.toBC.shape = source.toBC.shape := by
    have hcompat : source.WeakWellFormed D Δ →
        target.WeakWellFormed D Δ ∧ BC.Compat D source.toBC target.toBC := by
      clear hsourceWf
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
    sharedView := fun hm hΓΓ' hsat hview =>
      hsteps.sharedSubtypeB_of_le hD hm hΓΓ' (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hΓΓ'
        ⟨Α, hsourceWf⟩ (hsteps.shcRev.satBelowModeB hΓΓ' hsat) hview
    shcRev := hsteps.shcRev
    segLive := hsteps.segLive
  }

/-- The promise of an ended (dead or cyclic) borrow stays compatible with the promise of
    its existential view: the pinned chain climbing from `&∅ mut (τ_(p,0) | τ_(c,0))`
    relates compatible types. -/
theorem mutBorrowExists_pin_compat {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {ρ γ β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ''_p τ''_c τ'_p τ'_c : BC.Value}
    (hD : D.WellFormed)
    (hpP0 : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ_p τ_p_0)
    (hwfP : BC.Value.WellFormed D Δ.toBC τ_p)
    (hcPC : BC.Compat D τ_p τ_c)
    (hcC0 : Pin D Δ (.ext Γ) ∅ .sharedStrict τ_c_0 τ_c)
    (hwfC0 : BC.Value.WellFormed D Δ.toBC τ_c_0)
    (hcompat : BC.Compat D τ_p_0 τ''_p) (hγdead : BC.LftDead Γ' γ)
    (hcoreLe : Pin D Δ (.ext Γ') ∅
      (BC.ExtSubtypeMode.cross Γ' (.sharedExists ρ) γ) τ_c_0 τ''_c)
    (hsub : BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ (.sharedExists ρ)
      (.mutBorrow γ τ''_p τ''_c) (.mutBorrow β τ'_p τ'_c)) :
    BC.Compat D τ_p_0 τ'_p := by
  have hwfP0 : BC.Value.WellFormed D Δ.toBC τ_p_0 := hpP0.wf_fwd hD hwfP
  have hcPP0 : BC.Compat D τ_p τ_p_0 := hpP0.wf_compat hD hwfP
  have hlift := Chain.mutBorrowExists_lift hD hwfC0 hcompat hγdead hcoreLe
  have hwfM : BC.Value.WellFormed D Δ.toBC (.mutBorrow none τ_p_0 τ_c_0) :=
    BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hcPP0.symm.trans (hcPC.trans
      (hcC0.wf_compat hD hwfC0).symm), hwfP0, hwfC0, by simp [BC.LftVar.ClosedIn]⟩
  have hpin := pinned_trans hD (hlift.wf_fwd hD hwfM) hlift hsub
  have hcC0C : BC.Compat D τ_c_0 τ_c := hcC0.wf_compat hD hwfC0
  have hcP0C0 : BC.Compat D τ_p_0 τ_c_0 :=
    hcPP0.symm.trans (hcPC.trans hcC0C.symm)
  have hwfL : (BC.Value.mutBorrow none τ_p_0 τ_c_0).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hcP0C0, hwfP0.toL, hwfC0.toL⟩
  have hcl : (BC.Value.mutBorrow none τ_p_0 τ_c_0).Closed := by
    have h₁ := hwfP0.closed
    have h₂ := hwfC0.closed
    simp only [BC.Value.Closed, BC.Value.ClosedIn] at h₁ h₂ ⊢
    exact ⟨trivial, h₁, h₂⟩
  have hc := hpin.toCompatRec hD hwfL hcl
  have hwfT := (hc.wellFormedL_iff hD hcl).mp hwfL
  have hclT := (BC.Compat.closed_iff hD hc).mp hcl
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and] at hclT
  have hsh := hc.toShape
  simp only [BC.Value.shape] at hsh
  injection hsh with hsp _
  exact BC.Compat.ofShapeRec hwfP0.toL (BC.Value.WellFormedL.mutBorrow_iff.mp hwfT).2.1
    hwfP0.closed hclT.1 hsp

private theorem Value.returnMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {current : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : current.toBC = τ_c)
    (hcore : (current.sharedCore D) = τ_c_0)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).WellFormed D Δ Γ Α true) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVTB D Δ U Γ' m
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) τ := by
  intro U Γ' m τ hm hΓΓ' hview
  have hshape :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).toBC.shape =
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC.shape := by
    simp only [Value.toBC]
    rw [hto]
    simp [BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current) σ →
      CompatType D
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).toBC.shape =
          σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  generalize hsrc : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _)) hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ' hsrc)
  | mutBorrow hv hτ hle hpromise hinner =>
      /- The ended borrow pins the shared core of the borrowed value as its
         initial current view, and every shared view of the value is bounded
         by its shared core. -/
      subst hv
      injection hsrc
      subst_vars
      exact .deadMutBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hpromise
        (hinner.toVT.toSharedCore_le hm.strict_isShared hD hsourceWf.2.2.2.1 hΓΓ')
  | mutBorrowExists hv hτ hmρ hγ hβ hcompat hinner hsub =>
      have hτw := ((SharedSubtypeVTB.mutBorrowExists hv hτ hmρ hγ hβ hcompat hinner hsub).toVT.wellFormed
        hD (hsrc ▸ hsourceWf)).toWF ((SharedSubtypeVTB.mutBorrowExists hv hτ hmρ hγ hβ hcompat
          hinner hsub).toVT.closed hD (hsrc ▸ hsourceWf))
      subst hv
      injection hsrc
      subst_vars
      have hcoreLe :=
        hinner.toVT.toSharedCore_le (hm.cross_isShared _ _) hD hsourceWf.2.2.2.1 hΓΓ'
      have hγdead := (hΓΓ'.lftDead hfixed).leDead hγ
      exact .deadMutBorrowExists rfl rfl rfl
        (.deadLe ((hΓΓ'.lftDead hfixed).leDead hβ))
        (mutBorrowExists_pin_compat hD hsourceWf.2.2.1 hsourceWf.2.2.2.2 htargetWf.1
          htargetWf.2.2.2.2.2.1 htargetWf.2.2.2.2.2.2 hcompat hγdead hcoreLe hsub)
        (PinB.snoc hD (hsub.wf_bwd hD hτw)
          (Chain.mutBorrowExists_liftB hD htargetWf.2.2.2.2.2.2 hcompat hγdead hcoreLe) hsub)
  | lit hv | var hv   | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

theorem Value.SharedTransform.returnMutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {current : Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hto : current.toBC = τ_c)
    (hcore : (current.sharedCore D) = τ_c_0)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p current).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₃).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₃) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp only [Value.toBC]
    rw [hto]
    simp [BC.Value.shape]
  sharedView := fun hm hΓ _ hview =>
    Value.returnMutBorrow_sharedView hD hfixed hto hcore hsourceWf htargetWf hm hΓ hview
  shcRev := Value.ShcRev.of_deadMutBorrow hfixed
  segLive := .of_deadMutBorrow hfixed
}

private theorem Value.returnMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hcurrentWf : source.WellFormed D Δ Γ Α true)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ (.ext Γ) Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      Value.SatBelowModeB Γ' U m (if vis_l then Value.fakeMutLoan β target else target) →
      SharedSubtypeVTB D Δ U Γ' m (.mutLoan vis ℓ α₀ α τ_f τs) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (if vis_l then Value.fakeMutLoan β target else target) τ := by
  intro U Γ' m τ hm hΓΓ' hsat hview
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
      BC.Value.WellFormedL D Δ.toBC
        (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact BC.Value.WellFormedL.mutLoan_iff.mpr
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
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.mutLoan vis ℓ α₀ α τ_f τs) σ →
      CompatType D
        (if vis_l then Value.fakeMutLoan β target else target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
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
              exact BC.Value.WellFormedL.mutLoan_iff.mpr htargetWf.toBC)
            hwfσ
            (by
              simp only [ite_true, Value.toBC]
              exact ⟨by simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.LC_ofOpt],
                (htargetWf.weak hD).toBC_closed⟩)
            hclσ (hshape.trans hsourceShape)
    | false =>
        exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed hclσ
          (hshape.trans hsourceShape)
  /- The stored-view rules: the view of a future value `τ_view` climbs the
     subtyping chain from the loan's content to the value given back. -/
  have hstored : ∀ {Γ'' : LftCtx} {m'' : BC.ExtSubtypeMode} {τ'' : BC.Value}
      {β'' : Option Lifetime} {τ_view : BC.Value} {U'' : List (Option Lifetime)}, m''.IsShared →
      BC.Ctx.Le Γ Γ'' →
      Value.SatBelowModeB Γ'' U'' m'' (if vis_l then Value.fakeMutLoan β target else target) →
      τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ'') ∅ m'' (.mutLoan β'' τ_view) τ'' →
      SharedSubtypeVTB D Δ U'' Γ'' m''
        (if vis_l then Value.fakeMutLoan β target else target) τ'' := by
    intro Γ'' m'' τ'' β'' τ_view U'' hm'' hΓΓ'' hsat'' hmem hbc
    have hsatT : Value.SatBelowModeB Γ'' U'' m'' target := by
      cases vis_l with
      | true =>
          exact Value.SatBelowModeB.child
            (fun _ => Value.sharedHiddenConstraints_fakeMutLoan _) hsat''
      | false => exact hsat''
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
      subtypedValSequence.exists_chain hseq
    have hsatChain := Value.SatBelowModeB.chain_rev hlen hlast hsubs hsatT
    have hrev := hseq.subtypeSteps.shcRev
    have hsharedInner :=
      SharedSubtypeVTB.chain_from_stored_view_retarget_hid hD
        hlen hfirst hlast hsubs htos
        (fun i hi hwf hshared =>
          hshared.subtype_of_le hD hm'' hΓΓ'' (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
            hΓΓ'' hwf (hsatChain i (Nat.le_of_lt hi)) (hsubs i hi))
        (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) (fun _ hβ => Or.inr hβ) hcurrentWf hmem
        (fun hwf hto hsub =>
          SharedSubtypeVTB.anchor_mutLoanRight hD hm'' hwf
            ((hrev.satBelowMode hΓΓ'' hsatT.1).sub (fun _ => hsub _)) hto
            (LftCtx.kill_toLftCtx Γ'' _ ▸ BC.Ctx.Le.trans hΓΓ'' (BC.Ctx.Le.kill_self _ _)) hbc)
    cases vis_l with
    | true => exact .fakeMutLoanSkip rfl hsharedInner
    | false => exact hsharedInner
  generalize hsrc : Value.mutLoan vis ℓ α₀ α τ_f τs = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsat hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsat hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _))
        Value.SatBelowModeB.sharedStrict hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsat hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsat hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ'
        (hsat.lower hmρ hU) hsrc)
  | mutLoan hv hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' hsat hmem hbc
  | mutLoanExists hv hmρ hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' hsat hmem hbc
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

theorem Value.SharedTransform.returnMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId}
    {source target : Value} {vis vis_l : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hsourceLoanWf :
      (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α true)
    (hcurrentWf : source.WellFormed D Δ Γ Α true)
    (htargetWf : target.WellFormed D Δ Γ Α true)
    (hseq :
      subtypedValSequence D Δ (.ext Γ) Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs) :
    Value.SharedTransform D Δ Γ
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
  sharedView := fun hm hΓ hsat hview =>
    Value.returnMutLoan_sharedView hD hcurrentWf htargetWf hseq hto hm hΓ hsat hview
  shcRev := Value.ShcRev.of_empty (fun _ _ => Value.sharedHiddenConstraints_mutLoan _ _ _ _ _ _)
  segLive := .of_mutLoan
}

private theorem Value.killShrBorrow_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ α₀ τ₀ α τ_b).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ₀ τ_b).WellFormed D Δ Γ Α true) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVTB D Δ U Γ' m
        (.shrBorrow ℓ α₀ τ₀ α τ_b) τ →
      SharedSubtypeVTB D Δ U Γ' m
        (.deadShrBorrow none τ₀ τ_b) τ := by
  intro U Γ' m τ hm hΓΓ' hview
  have hshape :
      (Value.deadShrBorrow none τ₀ τ_b).toBC.shape =
        (Value.shrBorrow ℓ α₀ τ₀ α τ_b).toBC.shape := by
    simp [Value.toBC, BC.Value.shape]
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.shrBorrow ℓ α₀ τ₀ α τ_b) σ →
      CompatType D (Value.deadShrBorrow none τ₀ τ_b) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      hcompat.wellFormedL_target hD hsourceWf
    have hsourceShape :
        (Value.shrBorrow ℓ α₀ τ₀ α τ_b).toBC.shape =
          σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  generalize hsrc : Value.shrBorrow ℓ α₀ τ₀ α τ_b = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _)) hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ' hsrc)
  | shrBorrow hv hτ hle hshared =>
      /- The ended borrow keeps the stored initial view `τ₀` as its pin, seen
         through the dead lifetime `∅ ≥ α₀`. -/
      subst hv
      injection hsrc
      subst_vars
      have hdead := hΓΓ'.lftDead hfixed
      exact .deadShrBorrow rfl rfl (.deadLe (hdead.leDead hle))
        (BC.ExtSubtype.trans_ext
          (.shrBorrow rfl rfl (.deadLe hdead)
            ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
            (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _))
          hshared)
  | lit hv | var hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv
  | deadMutBorrowExists hv  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv
  | resBorrow hv | resBorrowExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | resLoan hv | resLoanExists hv
  | cyclicResLoan hv | cyclicResLoanExists hv | activatedResLoan hv | activatedResLoanSkip hv
  | box hv | tuple hv | fnPtr hv | botBot hv | botEnter hv | shrLoanLeft hv | adt hv
  | adtView hv | cons hv | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv
  | ifThenElseFalse hv | ghost hv =>
      subst hv
      cases hsrc

theorem Value.SharedTransform.killShrBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ_b : BC.Value}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hsourceWf :
      (Value.shrBorrow ℓ α₀ τ₀ α τ_b).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadShrBorrow none τ₀ τ_b).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α τ_b)
      (.deadShrBorrow none τ₀ τ_b) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simp [Value.toBC, BC.Value.shape]
  sharedView := fun hm hΓ _ hview =>
    Value.killShrBorrow_sharedView hD hfixed hsourceWf htargetWf hm hΓ hview
  shcRev := Value.ShcRev.of_empty (fun _ _ => Value.sharedHiddenConstraints_shrBorrow _ _ _ _ _)
  segLive := .of_shrBorrow
}

end BorrowCheck.LLBCA

end
