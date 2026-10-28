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
  sharedView : ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' m source τ →
    SharedSubtypeVT D Δ Γ' m target τ
  placeDeref : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {δ : Lifetime} {out : Value},
    BC.LftLive Γ δ →
    PlaceEval Γ Ω π source P (.deref δ) out π_out →
    ∃ out' π',
      PlaceEval Γ Ω π target P (.deref δ) out' π' ∧
      (∀ {Α : BC.LftSet}, out.WellFormed D Δ Γ Α true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
        ∀ {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
          SharedSubtypeVT D Δ Γ m out τ →
          SharedSubtypeVT D Δ Γ m out' τ)
theorem Value.EndTransform.toSharedTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target) :
    Value.SharedTransform D Δ Γ source target := {
  sourceWf := ⟨Α, h.sourceWf⟩
  targetWf := ⟨Α, h.targetWf⟩
  shape := (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed).toShape
  sharedView := fun hm hΓ hview => h.sharedView hm hΓ
    (by
      /- TODO(exadt-w3): `Value.SatBelowMode Γ' ∅ m source` (and, below, for the
         place-evaluation results): the view transports of `Value.EndTransform` need the hidden
         constraints recorded below the mode (`SharedSubtypeVT.subtype`), and
         `Value.SharedTransform` does not carry them (its consumers, the shared-loan targets of
         the environment-level transforms, would need `Env.LoanViewsSat`). -/
      exact sorry) hview
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    obtain ⟨out', π', hpe', hpres⟩ := h.placeEval hpe (Or.inr ⟨δ, rfl⟩)
    exact ⟨out', π', hpe', fun hwf =>
      ⟨(hpres hwf).1, fun hm hview => (hpres hwf).2 hm (by exact sorry) hview⟩⟩
}

/-- The hidden constraints justified below the mode inside the target of a shared transform
    give those of its source, in every weakening of the context. -/
theorem Value.SharedTransform.satBelow_rev {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ') (hs : Value.SatBelow Γ' H m target) :
    Value.SatBelow Γ' H m source := by
  /- TODO(exadt-w3): reverse transport of the hidden constraints justified below the mode
     (`Value.SatBelow`) along a `Value.SharedTransform` (give-back writes, virtual-to-fake,
     reserved-loan transports), needed to transport the views up to saturation of the shared
     loans whose contents they change: as for `Value.EndTransform.satBelow_rev`, to be carried as
     a field and proved per transform (the give-back writes below the loan a value whose
     constraints the target justifies; subtyping keeps the recorded constraints exactly). -/
  exact sorry

theorem Value.SharedTransform.refl {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ v v := {
  sourceWf := ⟨Α, hwf⟩
  targetWf := ⟨Α, hwf⟩
  shape := rfl
  sharedView := fun _ _ hview => hview
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    exact ⟨out, π_out, hpe,
      fun hwf => ⟨⟨_, hwf⟩, fun _ hview => hview⟩⟩
}

theorem Value.SharedTransform.trans {Δ : TyVarCtx}
    {Γ : LftCtx} {v₀ v₁ v₂ : Value}
    (h₀₁ : Value.SharedTransform D Δ Γ v₀ v₁)
    (h₁₂ : Value.SharedTransform D Δ Γ v₁ v₂) :
    Value.SharedTransform D Δ Γ v₀ v₂ := {
  sourceWf := h₀₁.sourceWf
  targetWf := h₁₂.targetWf
  shape := h₁₂.shape.trans h₀₁.shape
  sharedView := fun hm hΓ hview =>
    h₁₂.sharedView hm hΓ (h₀₁.sharedView hm hΓ hview)
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    obtain ⟨mid, π_mid, hpe₁, hpres₁⟩ :=
      h₀₁.placeDeref hlive hpe
    obtain ⟨out', π', hpe₂, hpres₂⟩ :=
      h₁₂.placeDeref hlive hpe₁
    exact ⟨out', π', hpe₂, fun hwf => by
      obtain ⟨⟨Α_mid, hwfMid⟩, hview₁⟩ := hpres₁ hwf
      obtain ⟨hwfOut, hview₂⟩ := hpres₂ hwfMid
      exact ⟨hwfOut, fun hm hview => hview₂ hm (hview₁ hm hview)⟩⟩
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
    sharedView := by
      intro Γ' m τ hm hΓΓ' hview
      exact hsteps.sharedSubtype_of_le hD hm hΓΓ'
        (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hΓΓ' ⟨Α, hsourceWf⟩
        (by
          /- TODO(exadt-w3): `Value.SatBelowMode Γ' ∅ m source` at the view context, in an
             arbitrary mode `m` (hypothesis of `SubtypeSteps.sharedSubtype_of_le`): to be carried
             by the view-transport field `Value.SharedTransform.sharedView`. -/
          exact sorry)
        hview
    placeDeref := by
      intro Ω π π_out P δ out hlive hpe
      obtain ⟨out', π', hpe', hstepsOut⟩ :=
        hsteps.placeEval_sameEnv hpe (Or.inr ⟨δ, rfl⟩) π
      exact ⟨out', π', hpe',
        fun hwf => ⟨hstepsOut.wellFormed hD ⟨_, hwf⟩,
          fun hm hview => hstepsOut.sharedSubtype hD hm ⟨_, hwf⟩ hview⟩⟩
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
  have hpin := pinned_trans (Chain.mutBorrowExists_lift hcompat hγdead hcoreLe) hsub
  have hwfP0 : BC.Value.WellFormed D Δ.toBC τ_p_0 := hpP0.wf_fwd hD hwfP
  have hcPP0 : BC.Compat D τ_p τ_p_0 := hpP0.wf_compat hD hwfP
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
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) τ →
      SharedSubtypeVT D Δ Γ' m
        (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) τ := by
  intro Γ' m τ hm hΓΓ' hview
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
  | mutBorrow hv hτ hle hpromise hinner =>
      /- The ended borrow pins the shared core of the borrowed value as its
         initial current view, and every shared view of the value is bounded
         by its shared core. -/
      subst hv
      injection hsrc
      subst_vars
      exact .deadMutBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hpromise
        (hinner.toSharedCore_le hm.strict_isShared hD hsourceWf.2.2.2.1 hΓΓ')
  | mutBorrowExists hv hτ hmρ hγ hβ hcompat hinner hsub =>
      subst hv
      injection hsrc
      subst_vars
      have hcoreLe :=
        hinner.toSharedCore_le (hm.cross_isShared _ _) hD hsourceWf.2.2.2.1 hΓΓ'
      have hγdead := (hΓΓ'.lftDead hfixed).leDead hγ
      exact .deadMutBorrowExists rfl rfl rfl
        (.deadLe ((hΓΓ'.lftDead hfixed).leDead hβ))
        (mutBorrowExists_pin_compat hD hsourceWf.2.2.1 hsourceWf.2.2.2.2 htargetWf.1
          htargetWf.2.2.2.2.2.1 htargetWf.2.2.2.2.2.2 hcompat hγdead hcoreLe hsub)
        (pinned_trans (Chain.mutBorrowExists_lift hcompat hγdead hcoreLe) hsub)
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
  sharedView :=
    Value.returnMutBorrow_sharedView
      hD hfixed hto hcore hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | enterGhost hv => cases hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c _,
          π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              Value.returnMutBorrow_sharedView
                hD hfixed hto hcore hsourceWf htargetWf hm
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | cyclicMutLoan hsource hborrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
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
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.mutLoan vis ℓ α₀ α τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' m
        (if vis_l then Value.fakeMutLoan β target else target) τ := by
  intro Γ' m τ hm hΓΓ' hview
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
      {β'' : Option Lifetime} {τ_view : BC.Value}, m''.IsShared →
      BC.Ctx.Le Γ Γ'' → τ_view ∈ τ_f :: τs →
      BC.ExtSubtype D Δ.toBC (.ext Γ'') ∅ m'' (.mutLoan β'' τ_view) τ'' →
      SharedSubtypeVT D Δ Γ'' m''
        (if vis_l then Value.fakeMutLoan β target else target) τ'' := by
    intro Γ'' m'' τ'' β'' τ_view hm'' hΓΓ'' hmem hbc
    obtain ⟨vl, hlen, hfirst, hlast, hsubs, htos⟩ :=
      subtypedValSequence.exists_chain hseq
    have hsharedInner :=
      SharedSubtypeVT.chain_from_stored_view hD
        hlen hfirst hlast hsubs htos
        (fun i hi hwf hshared =>
          hshared.subtype_of_le hD hm'' hΓΓ'' (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ)
            hΓΓ'' hwf
            (by
              /- TODO(exadt-w3): `Value.SatBelowMode Γ'' ∅ m'' w` for the values `w` of the chain
                 from the content of the ended mutable borrow (hypothesis of
                 `SharedSubtypeVT.subtype_of_le`; it follows along the chain from the first value,
                 `Value.SatBelowMode.chain`). The view transport of the give-back only knows the
                 mutable loan, which holds nothing: the borrow's content is moved below the loan's
                 position (ReorgEnd-MutableBorrow-Kill), and its recorded constraints in the loan's
                 mode are not entailed until they are added (Reorg-AddHiddenConstraint). -/
              exact sorry)
            (hsubs i hi))
        (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hcurrentWf hmem
        (fun hwf hto => by
          have hexact := hwf.shared_toBC Γ BC.ExtSubtypeMode.isShared_sharedStrict hD
            Value.sharedHiddenConstraints_sharedStrict_hyp
          rw [hto] at hexact
          exact SharedSubtypeVT.trans hm'' hD hwf (Γs := Γ)
            (Value.sharedHiddenConstraints_hyp_cases hm'' (fun ρ hρ => by
              /- TODO(exadt-w3): S-ADT. The retained value `w` is seen in `shared-exists(ρ)` through
                 `&mut_loan β τ_view` (its own conversion); `SharedSubtypeVT.trans` (case
                 ExtSubtype-MutableLoan-Dead-Left) needs the recorded constraints
                 `shared_hidden_constraints(Γ, shared-exists(ρ), w)` (`ρ ≤ η` for the hidden `η` of its
                 folded ADT values) in the view context, which this proof does not carry. -/
              sorry))
            (.mutLoanRight rfl
              (hexact.mono_of_wf hD hwf (LftCtx.kill_toLftCtx Γ'' _ ▸
                BC.Ctx.Le.trans hΓΓ'' (BC.Ctx.Le.kill_self _ _))))
            hbc)
    cases vis_l with
    | true => exact .fakeMutLoanSkip rfl hsharedInner
    | false => exact hsharedInner
  generalize hsrc : Value.mutLoan vis ℓ α₀ α τ_f τs = w at hview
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
  | mutLoan hv hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' hmem hbc
  | mutLoanExists hv hmρ hle hmem hbc =>
      subst hv
      injection hsrc
      subst_vars
      exact hstored hm hΓΓ' hmem hbc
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
  sharedView :=
    Value.returnMutLoan_sharedView
      hD hcurrentWf htargetWf hseq hto
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | enterGhost hv => cases hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        refine ⟨if vis_l then Value.fakeMutLoan β target else target, π,
          .base hP rfl,
          fun hwf => ⟨?_,
            fun hm hview =>
              Value.returnMutLoan_sharedView
                hD hcurrentWf htargetWf hseq hto hm
                (BC.Ctx.Le.refl Γ) hview⟩⟩
        cases vis_l with
        | true => exact ⟨Α, htargetWf⟩
        | false => exact ⟨Α, htargetWf⟩
    | derefBox hsource hP hinner => cases hsource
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
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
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
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m
        (.shrBorrow ℓ α₀ τ₀ α τ_b) τ →
      SharedSubtypeVT D Δ Γ' m
        (.deadShrBorrow none τ₀ τ_b) τ := by
  intro Γ' m τ hm hΓΓ' hview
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
  sharedView :=
    Value.killShrBorrow_sharedView
      hD hfixed hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P' δ out hlive hpe
    cases hpe with
    | ifThenElse hv hi => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | enterGhost hv => cases hv
    | cyclicResBorrow hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.deadShrBorrow none τ₀ τ_b,
          π, .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => Value.killShrBorrow_sharedView
              hD hfixed hsourceWf htargetWf hm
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
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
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
