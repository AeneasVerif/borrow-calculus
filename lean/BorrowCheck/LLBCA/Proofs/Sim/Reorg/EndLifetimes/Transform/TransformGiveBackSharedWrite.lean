module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.SharedReservedShell

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Value.SharedTransform.box_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.box source) τ →
      SharedSubtypeVT D Δ Γ' m (.box target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.box source) σ →
      CompatType D (Value.box target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.box source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.box target).toBC.shape =
          (Value.box source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using
        congrArg BC.Shape.box h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.box source = w at hview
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
  | box he hτ hi ih =>
      subst he
      cases hsrc
      exact .box rfl hτ (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | tuple he | fnPtr he
  | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
private theorem Value.SharedTransform.var_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (name : String)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ Α true)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.var name source) τ →
      SharedSubtypeVT D Δ Γ' m (.var name target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.var name source) σ →
      CompatType D (Value.var name target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.var name source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.var name target).toBC.shape =
          (Value.var name source).toBC.shape := by
      simp [Value.toBC, BC.Value.shape]
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.var name source = w at hview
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
  | var he hτ hc =>
      subst he
      cases hsrc
      exact .var rfl hτ hc
  | lit he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he | cyclicMutBorrowExists he
  | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he | deadShrBorrow he | mutLoan he
  | mutLoanExists he | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he
  | fakeMutLoan he | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he
  | shrLoan he | resBorrow he | resBorrowExists he | cyclicResBorrow he
  | cyclicResBorrowExists he | activatedResBorrow he | activatedResBorrowSkip he | resLoan he
  | resLoanExists he | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he
  | activatedResLoanSkip he | box he | tuple he | fnPtr he | botBot he | botEnter he
  | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.var {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (name : String)
    (hsourceWf : (Value.var name source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.var name target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.var name source) (.var name target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simp [Value.toBC, BC.Value.shape]
  sharedView := Value.SharedTransform.var_sharedView hD name htargetWf hsourceWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.var name target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => Value.SharedTransform.var_sharedView hD name htargetWf hsourceWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

theorem Value.SharedTransform.box {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.box source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.box target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.box source) (.box target) := {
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.box target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.box_sharedView hD hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .derefBox rfl rfl hinner', hpres⟩
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.ghost_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value} {ηs : List Lifetime}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.ghost source ηs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.ghost target ηs).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.ghost source ηs) τ →
      SharedSubtypeVT D Δ Γ' m (.ghost target ηs) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.ghost source ηs) σ →
      CompatType D (Value.ghost target ηs) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.ghost source ηs).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.ghost target ηs).toBC.shape =
          (Value.ghost source ηs).toBC.shape := by
      simpa only [Value.toBC] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.ghost source ηs = w at hview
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
  | ghost he hi ih =>
      subst he
      cases hsrc
      exact .ghost rfl (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | tuple he | fnPtr he
  | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | box he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.ghost {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value} {ηs : List Lifetime}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hsourceWf : (Value.ghost source ηs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.ghost target ηs).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.ghost source ηs) (.ghost target ηs) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simpa only [Value.toBC] using h.shape
  sharedView := h.ghost_sharedView hD hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hsource hinner =>
        injection hsource
        subst_vars
        obtain ⟨out', π', hinner', hpres⟩ :=
          h.placeDeref hlive hinner
        exact ⟨out', π', .enterGhost rfl hinner', hpres⟩
    | base hP hout =>
        subst out
        exact ⟨.ghost target ηs, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.ghost_sharedView hD hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.fakeMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.fakeMutLoan α source) τ →
      SharedSubtypeVT D Δ Γ' m (.fakeMutLoan α target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.fakeMutLoan α source) σ →
      CompatType D (Value.fakeMutLoan α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.fakeMutLoan α source).toBC.shape = σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.fakeMutLoan α target).toBC.shape =
          (Value.fakeMutLoan α source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.fakeMutLoan α source = w at hview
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
  | fakeMutLoan he hτ hle hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoan rfl hτ hle (h.sharedView hm.strict_isShared hΓΓ' hi)
  | fakeMutLoanExists he hτ hmρ hle hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoanExists rfl hτ hmρ hle
        (h.sharedView BC.ExtSubtypeMode.isShared_sharedStrict hΓΓ' hi)
  | fakeMutLoanSkip he hi ih =>
      subst he
      cases hsrc
      exact .fakeMutLoanSkip rfl (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | virtualMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.fakeMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (α : Option Lifetime)
    (hsourceWf : (Value.fakeMutLoan α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.fakeMutLoan α target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.fakeMutLoan α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.fakeMutLoan_sharedView hD α hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

/-- A cyclic mutable borrow is a dead mutable borrow that still retains its
    value, and BC sees only `τ_p`/`τ_c`: the retained value plays no part in
    `SharedSubtype-CyclicMutableBorrow`, so a shared view of the source is
    literally a shared view of the target. -/
private theorem Value.SharedTransform.cyclicMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value}
    (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) τ →
      SharedSubtypeVT D Δ Γ' m (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source) σ →
      CompatType D (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  generalize hsrc : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source = w at hview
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
  | cyclicMutBorrow he hτ hle hp hc =>
      subst he
      cases hsrc
      exact .cyclicMutBorrow rfl hτ hle hp hc
  | cyclicMutBorrowExists he hτ hmρ hle hcomp hc =>
      subst he
      cases hsrc
      exact .cyclicMutBorrowExists rfl hτ hmρ hle hcomp hc
  | lit he | var he | mutBorrow he | mutBorrowExists he | deadMutBorrow he
  | deadMutBorrowExists he | shrBorrow he | deadShrBorrow he | mutLoan he | mutLoanExists he
  | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

theorem Value.SharedTransform.cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (ℓ : LoanId) (Α_c : BC.LftSet) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
    (hsourceWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c source)
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := Value.SharedTransform.cyclicMutBorrow_sharedView (Γ := Γ) ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    -- Place evaluation deliberately has no rule entering a cyclic mutable
    -- borrow: the borrow has ended, so only `PlaceProj-Base` applies.
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c target, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => Value.SharedTransform.cyclicMutBorrow_sharedView (Γ := Γ) ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | derefBox hsource hP hinner => cases hsource
    | derefMutBorrow hsource hP hallow hinner => cases hsource
    | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
        cases hsource
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.virtualMutLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m
        (.virtualMutLoan α₀ α source τ_f τs) τ →
      SharedSubtypeVT D Δ Γ' m
        (.virtualMutLoan α₀ α target τ_f τs) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.virtualMutLoan α₀ α source τ_f τs) σ →
      CompatType D (.virtualMutLoan α₀ α target τ_f τs) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  generalize hsrc : Value.virtualMutLoan α₀ α source τ_f τs = w at hview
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
  | virtualMutLoan he hle hmem hs =>
      subst he
      cases hsrc
      exact .virtualMutLoan rfl hle hmem hs
  | virtualMutLoanExists he hmρ hle hmem hs =>
      subst he
      cases hsrc
      exact .virtualMutLoanExists rfl hmρ hle hmem hs
  | virtualMutLoanSkip he hi ih =>
      subst he
      cases hsrc
      exact .virtualMutLoanSkip rfl (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he
  | symbolicElim he | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.virtualMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target)
    (α₀ α : Lifetime) (τ_f : BC.Value) (τs : List BC.Value)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.virtualMutLoan α₀ α target τ_f τs).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.virtualMutLoan α₀ α target τ_f τs) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by
    simp [Value.toBC, BC.Value.shape]
  sharedView := h.virtualMutLoan_sharedView α₀ α τ_f τs
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.virtualMutLoan α₀ α target τ_f τs, π,
          .base hP rfl, fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.virtualMutLoan_sharedView α₀ α τ_f τs
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.bot_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (τ_b : BC.Value) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.bot (some source) τ_b) τ →
      SharedSubtypeVT D Δ Γ' m (.bot (some target) τ_b) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.bot (some source) τ_b) σ →
      CompatType D (.bot (some target) τ_b) σ := by
    intro σ hcompat
    simpa only [CompatType, Value.toBC] using hcompat
  generalize hsrc : Value.bot (some source) τ_b = w at hview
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
  | botBot he hτ hc =>
      subst he
      cases hsrc
      exact .botBot rfl hτ hc
  | botEnter he hi ih =>
      subst he
      cases hsrc
      exact .botEnter rfl (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.bot {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (τ : BC.Value)
    (hsourceWf : (Value.bot (some source) τ).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.bot (some target) τ).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.bot (some target) τ, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.bot_sharedView τ
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.mutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) τ →
      SharedSubtypeVT D Δ Γ' m (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p source) σ →
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).toBC.shape =
          σ.shape :=
      hcompat.toShape
    have hwrapShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).toBC.shape =
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).toBC.shape := by
      simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source = w at hview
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
  | mutBorrow he hτ hle hp hi ih =>
      subst he
      cases hsrc
      exact .mutBorrow rfl hτ hle hp (h.sharedView hm.strict_isShared hΓΓ' hi)
  | mutBorrowExists he hτ hmρ hγ hβ hcomp hi hsub ih =>
      subst he
      cases hsrc
      exact .mutBorrowExists rfl hτ hmρ hγ hβ hcomp
        (h.sharedView (hm.cross_isShared _ _) hΓΓ' hi) hsub
  | lit he | var he | cyclicMutBorrow he | cyclicMutBorrowExists he | deadMutBorrow he
  | deadMutBorrowExists he | shrBorrow he | deadShrBorrow he | mutLoan he | mutLoanExists he
  | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.mutBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value)
    (hsourceWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p source).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p source)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p target) := {
  sourceWf := ⟨Α, hsourceWf⟩
  targetWf := ⟨Α, htargetWf⟩
  shape := by simpa [Value.toBC, BC.Value.shape] using h.shape
  sharedView := h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf
  placeDeref := by
    intro Ω π π_out P δ out hlive hpe
    cases hpe with
    | ifThenElse hv => cases hv
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.mutBorrow ℓ α₀ α τ_p_0 τ_p target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.mutBorrow_sharedView hD ℓ α₀ α τ_p_0 τ_p hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.shrLoan_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.shrLoan vis ℓ α source) τ →
      SharedSubtypeVT D Δ Γ' m (.shrLoan vis ℓ α target) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.shrLoan vis ℓ α source) σ →
      CompatType D (.shrLoan vis ℓ α target) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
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
      | true => simpa [Value.toBC, BC.Value.shape] using h.shape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hwrapShape.trans hsourceShape)
  generalize hsrc : Value.shrLoan vis ℓ α source = w at hview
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
  | shrLoan he hτ hi ih =>
      subst he
      cases hsrc
      exact .shrLoan rfl hτ (h.sharedView hm hΓΓ' hi)
  | shrLoanLeft he hi ih =>
      subst he
      cases hsrc
      exact .shrLoanLeft rfl (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.shrLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime)
    (hsourceWf : (Value.shrLoan vis ℓ α source).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.shrLoan vis ℓ α target).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.shrLoan vis ℓ α target, π, .base hP rfl,
          fun hwf => ⟨⟨Α, htargetWf⟩,
            fun hm hview => h.shrLoan_sharedView hD vis ℓ α hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
    | fieldTuple hsource hlookup hP hinner => cases hsource
    | fieldAdt hsource hlookup hP hinner => cases hsource
}

private theorem Value.SharedTransform.tuple_shape {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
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
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    {vs : List Value} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple (vs.set i target)).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' m (.tuple (vs.set i target)) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have htupleShape := h.tuple_shape hlookup
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple (vs.set i target)) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  generalize hsrc : Value.tuple vs = w at hview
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
  | tuple he hτ hlen hcomponents ih =>
      subst he
      cases hsrc
      exact .tuple rfl hτ (by simpa) (fun j hj => by
        have hjSource : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hcomponent := hcomponents i hi
          rw [hget] at hcomponent
          simpa [List.getElem_set, hi] using
            h.sharedView hm hΓΓ' hcomponent
        · simpa [List.getElem_set_ne
            (fun heq => hji heq.symm)] using
            hcomponents j hjSource)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | fnPtr he
  | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
private theorem Value.SharedTransform.tuple {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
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
    shape := h.tuple_shape hlookup
    sharedView := h.tuple_sharedView hlookup hD hsourceWf htargetWf
    placeDeref := ?_
  }
  intro Ω π π_out P δ out hlive hpe
  cases hpe with
  | ifThenElse hv => cases hv
  | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv | cyclicResBorrow hv => cases hv
  | enterGhost hv => cases hv
  | base hP hout =>
      subst out
      exact ⟨.tuple (vs.set i target), π, .base hP rfl,
        fun _ => ⟨⟨Α, htargetWf⟩,
          fun hm hview =>
            h.tuple_sharedView hlookup hD hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
          fun hwf => ⟨⟨_, hwf⟩, fun _ hview => hview⟩⟩
  | fieldAdt =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hallow hinner =>
      cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource

private theorem Value.SharedTransform.adt_shape {target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat} :
    (Value.adt T n? cons αs τs (vs.set i target) ηs).toBC.shape =
      (Value.adt T n? cons αs τs vs ηs).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Value.shape]
      | some lfts => simp [Value.toBC, BC.Value.shape]
  | true => simp [Value.toBC, BC.Value.shape]

private theorem Value.SharedTransform.adt_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.adt T n? cons αs τs vs ηs) τ →
      SharedSubtypeVT D Δ Γ' m
        (.adt T n? cons αs τs (vs.set i target) ηs) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hi : i < vs.length :=
    (List.getElem?_eq_some_iff.mp hlookup).1
  have hget : vs[i] = source :=
    (List.getElem?_eq_some_iff.mp hlookup).2
  have hadtShape :
      (Value.adt T n? cons αs τs (vs.set i target) ηs).toBC.shape =
        (Value.adt T n? cons αs τs vs ηs).toBC.shape :=
    Value.SharedTransform.adt_shape
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.adt T n? cons αs τs vs ηs) σ →
      CompatType D (.adt T n? cons αs τs (vs.set i target) ηs) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs ηs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hadtShape.trans hsourceShape)
  generalize hsrc : Value.adt T n? cons αs τs vs ηs = w at hview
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
  | adt he hτv hd hα hlenτ hcompat hn hηlen hηρ hfield hlen hcomponents ih =>
      subst he
      cases hsrc
      refine .adt rfl hτv hd hα hlenτ hcompat hn hηlen
        hηρ hfield (by simpa using hlen)
        (fun j hj hj' => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi) (by simpa using hj')
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hm hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource) hj'
  | adtView he hτv hmρ hd hα hlenτ hcompat hn hfield hlen hcomponents ih =>
      subst he
      cases hsrc
      refine .adtView rfl hτv hmρ hd hα hlenτ hcompat hn hfield (by simpa using hlen)
        (fun j hj hj' => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi) (by simpa using hj')
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hm hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource) hj'
  | cons he hτv hlenτ hcompat hlen hcomponents ih =>
      subst he
      cases hsrc
      refine .cons rfl hτv hlenτ hcompat (by simpa using hlen) (fun j hj => ?_)
      have hjSource : j < vs.length := by simpa using hj
      by_cases hji : j = i
      · subst j
        have hcomponent := hcomponents i (by simpa using hi)
        rw [hget] at hcomponent
        simpa [List.getElem_set, hi] using
          h.sharedView hm hΓΓ' hcomponent
      · simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
          hcomponents j (by simpa using hjSource)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | shrLoanLeft he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

private theorem Value.SharedTransform.adt {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {i : Nat}
    (hD : D.WellFormed)
    (h : Value.SharedTransform D Δ Γ source target)
    (hlookup : vs[i]? = some source)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs
        (vs.set i target) ηs).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ
      (.adt T n? cons αs τs vs ηs)
      (.adt T n? cons αs τs (vs.set i target) ηs) := by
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
  | enterGhost hv => cases hv
  | base hP hout =>
      subst out
      exact ⟨.adt T n? cons αs τs (vs.set i target) ηs, π,
        .base hP rfl,
        fun _ => ⟨⟨Α, htargetWf⟩,
          fun hm hview =>
            h.adt_sharedView hlookup hD hsourceWf htargetWf
              hm (BC.Ctx.Le.refl Γ) hview⟩⟩
  | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ j _ Q _
      hroot hcomponentLookup hP hinner =>
      injection hroot with e1 e2 e3 e4 e5 e6 e7
      subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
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
          fun hwf => ⟨⟨_, hwf⟩, fun _ hview => hview⟩⟩
  | fieldTuple =>
      simp only [reduceCtorEq] at *
  | derefBox hsource hP hinner => cases hsource
  | derefMutBorrow hsource hP hallow hinner => cases hsource
  | derefMutBorrowDerefCapa hsource hP hk hle hinner =>
      cases hsource
  | derefShrBorrow hsource hloan hallow hinner =>
      cases hsource
  | enterSharedLoan hsource hk hinner => cases hsource
  | enterVirtualMutLoan hsource hallow hinner => cases hsource
  | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
  | enterFakeMutLoan hsource hinner => cases hsource
  | enterVirtualBottom hsource hinner => cases hsource

private theorem Value.SharedTransform.tuples_shape {Δ : TyVarCtx}
    {Γ : LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i]) :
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
    {Γ : LftCtx} {Α : BC.LftSet} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.tuple vs) τ →
      SharedSubtypeVT D Δ Γ' m (.tuple vs') τ := by
  intro Γ' m τ hm hΓΓ' hview
  have htupleShape :=
    Value.SharedTransform.tuples_shape hlen hcomponents
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.tuple vs) σ →
      CompatType D (.tuple vs') σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.tuple vs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  generalize hsrc : Value.tuple vs = w at hview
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
  | tuple he hτ hτlen hviews ih =>
      subst he
      cases hsrc
      exact .tuple rfl hτ (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hm hΓΓ'
          (hviews i hiSource))
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | fnPtr he
  | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he
  | symbolicSubtype he | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.tuples {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {vs vs' : List Value}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hsourceWf : (Value.tuple vs).WellFormed D Δ Γ Α true)
    (htargetWf : (Value.tuple vs').WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.tuple vs) (.tuple vs') := {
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.tuple vs', π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              Value.SharedTransform.tuples_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                hm (BC.Ctx.Le.refl Γ) hview⟩⟩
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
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
    (Value.adt T n? cons αs τs vs' ηs).toBC.shape =
      (Value.adt T n? cons αs τs vs ηs).toBC.shape := by
  /- Both conversion cases record annotation shapes, never field values. -/
  cases cons with
  | false =>
      cases αs with
      | none => simp [Value.toBC, BC.Value.shape]
      | some lfts => simp [Value.toBC, BC.Value.shape]
  | true => simp [Value.toBC, BC.Value.shape]

private theorem Value.SharedTransform.adts_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs vs' : List Value} {ηs : List Lifetime}
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs' ηs).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.adt T n? cons αs τs vs ηs) τ →
      SharedSubtypeVT D Δ Γ' m (.adt T n? cons αs τs vs' ηs) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have htupleShape :
      (Value.adt T n? cons αs τs vs' ηs).toBC.shape =
        (Value.adt T n? cons αs τs vs ηs).toBC.shape :=
    Value.SharedTransform.adts_shape
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (.adt T n? cons αs τs vs ηs) σ →
      CompatType D (.adt T n? cons αs τs vs' ηs) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.adt T n? cons αs τs vs ηs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (htupleShape.trans hsourceShape)
  generalize hsrc : Value.adt T n? cons αs τs vs ηs = w at hview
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
  | adt he hτv hd hα hlenτ hcompat hn hηlen hηρ hfield hτlen hviews ih =>
      subst he
      cases hsrc
      exact .adt rfl hτv hd hα hlenτ hcompat hn hηlen
        hηρ hfield (by omega)
        (fun i hiTarget hiField => by
          have hiSource : i < vs.length := by omega
          exact (hcomponents i hiSource).sharedView hm hΓΓ'
            (hviews i hiSource hiField))
  | adtView he hτv hmρ hd hα hlenτ hcompat hn hfield hτlen hviews ih =>
      subst he
      cases hsrc
      exact .adtView rfl hτv hmρ hd hα hlenτ hcompat hn hfield (by omega)
        (fun i hiTarget hiField => by
          have hiSource : i < vs.length := by omega
          exact (hcomponents i hiSource).sharedView hm hΓΓ'
            (hviews i hiSource hiField))
  | cons he hτv hlenτ hcompat hτlen hviews ih =>
      subst he
      cases hsrc
      exact .cons rfl hτv hlenτ hcompat (by omega) (fun i hiTarget => by
        have hiSource : i < vs.length := by omega
        exact (hcomponents i hiSource).sharedView hm hΓΓ'
          (hviews i hiSource))
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | shrLoanLeft he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc
theorem Value.SharedTransform.adts {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet}
    {T : String} {n? : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs vs' : List Value} {ηs : List Lifetime}
    (hD : D.WellFormed)
    (hlen : vs.length = vs'.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      Value.SharedTransform D Δ Γ vs[i] vs'[i])
    (hsourceWf :
      (Value.adt T n? cons αs τs vs ηs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.adt T n? cons αs τs vs' ηs).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.adt T n? cons αs τs vs ηs) (.adt T n? cons αs τs vs' ηs) := {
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
    | enterGhost hv => cases hv
    | base hP hout =>
        subst out
        exact ⟨.adt T n? cons αs τs vs' ηs, π, .base hP rfl,
          fun _ => ⟨⟨Α, htargetWf⟩,
            fun hm hview =>
              Value.SharedTransform.adts_sharedView
                hlen hcomponents hD hsourceWf htargetWf
                hm (BC.Ctx.Le.refl Γ) hview⟩⟩
    | @fieldAdt _ _ _ component _ _ _ _ _ _ values _ i _ Q _
        hroot hlookup hP hinner =>
        injection hroot with e1 e2 e3 e4 e5 e6 e7
        subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7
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
    | derefShrBorrow hsource hloan hallow hinner =>
        cases hsource
    | enterSharedLoan hsource hk hinner => cases hsource
    | enterVirtualMutLoan hsource hallow hinner => cases hsource
    | cyclicMutLoan hsource hcycBorrow hinner => cases hsource
    | enterFakeMutLoan hsource hinner => cases hsource
    | enterVirtualBottom hsource hinner => cases hsource
}

private theorem Value.SharedTransform.ifThenElse_shape {Δ : TyVarCtx}
    {Γ : LftCtx} {source target : Value}
    (h : Value.SharedTransform D Δ Γ source target) (s : SymbolId) (b : Bool)
    (other₀ other : BC.Value) :
    (Value.ifThenElse s b target other₀ other).toBC.shape =
      (Value.ifThenElse s b source other₀ other).toBC.shape := by
  cases b with
  | false => simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.shape]
  | true => simpa only [Value.toBC, if_true, BC.Value.shape] using h.shape

private theorem Value.SharedTransform.ifThenElse_sharedView {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ source target)
    (s : SymbolId) (b : Bool) (other₀ other : BC.Value)
    (hs : (Value.ifThenElse s b source other₀ other).WellFormed D Δ Γ Α true)
    (ht : (Value.ifThenElse s b target other₀ other).WellFormed D Δ Γ Α true) :
    ∀ {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared → BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ' m (.ifThenElse s b source other₀ other) τ →
      SharedSubtypeVT D Δ Γ' m (.ifThenElse s b target other₀ other) τ := by
  intro Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ}, CompatType D (.ifThenElse s b source other₀ other) σ →
      CompatType D (.ifThenElse s b target other₀ other) σ := by
    intro σ hc
    exact BC.Compat.ofShapeRec ht.toBC (hc.wellFormedL_target hD hs)
      (ht.weak hD).toBC_closed ((BC.Compat.closed_iff hD hc).mp (hs.weak hD).toBC_closed)
      ((h.ifThenElse_shape s b other₀ other).trans hc.toShape)
  generalize hsrc : Value.ifThenElse s b source other₀ other = w at hview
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
  | ifThenElseTrue he hτ hi hpin ih =>
      subst he
      cases hsrc
      exact .ifThenElseTrue rfl hτ (h.sharedView hm hΓΓ' hi) hpin
  | ifThenElseFalse he hτ hpin hi ih =>
      subst he
      cases hsrc
      exact .ifThenElseFalse rfl hτ hpin (h.sharedView hm hΓΓ' hi)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | mutLoan he | mutLoanExists he | virtualMutLoan he
  | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he | fakeMutLoanExists he
  | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he | resBorrow he | resBorrowExists he
  | cyclicResBorrow he | cyclicResBorrowExists he | activatedResBorrow he
  | activatedResBorrowSkip he | resLoan he | resLoanExists he | cyclicResLoan he
  | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he | box he | tuple he
  | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he | adtView he | cons he
  | symbolicElim he | symbolicSubtype he | ghost he =>
      subst he
      cases hsrc

/-- Conditional congruence preserves the header/alternative and introduces no place step. -/
theorem Value.SharedTransform.ifThenElse {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target : Value}
    (hD : D.WellFormed) (h : Value.SharedTransform D Δ Γ source target)
    (s : SymbolId) (b : Bool) (other₀ other : BC.Value)
    (hs : (Value.ifThenElse s b source other₀ other).WellFormed D Δ Γ Α true)
    (ht : (Value.ifThenElse s b target other₀ other).WellFormed D Δ Γ Α true) :
    Value.SharedTransform D Δ Γ (.ifThenElse s b source other₀ other) (.ifThenElse s b target other₀ other) := {
  sourceWf := ⟨Α, hs⟩
  targetWf := ⟨Α, ht⟩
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
          fun hw => ⟨⟨Α, ht⟩, fun hm => h.ifThenElse_sharedView hD s b other₀ other hs ht hm (BC.Ctx.Le.refl Γ)⟩⟩
    | enterReservedLoan hv | enterActivatedResLoan hv | enterActivatedResBorrow hv
    | enterGhost hv => cases hv
    | cyclicResBorrow hv | derefBox hv | derefMutBorrow hv | derefMutBorrowDerefCapa hv
    | derefShrBorrow hv
    | enterSharedLoan hv | enterVirtualMutLoan hv | enterFakeMutLoan hv
    | cyclicMutLoan hv | enterVirtualBottom hv | fieldTuple hv | fieldAdt hv => cases hv
}

theorem Value.sharedTransform_write {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet}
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
  | @activatedResLoan source new target current out α β p c f P Q ηs hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst source
      subst target
      subst P
      have hi := hread.after_child rfl
      exact (ih hsourceWf.2.2.1 htargetWf.2.2.1 hi hlocal).reservedShell
        (.activatedLoan α p c β f ηs) hD hsourceWf htargetWf
  | ghost hs hp ht hw ih =>
      intro hsourceWf htargetWf hread hlocal
      subst_vars
      exact (ih hsourceWf htargetWf (hread.after_child rfl) hlocal).ghost hD hsourceWf htargetWf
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
      hsource hP htarget hinner =>
      intro hsourceWf htargetWf _ _
      subst source
      subst target
      exact Value.SharedTransform.var hD name hsourceWf htargetWf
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
  | @cyclicMutBorrow source new target v_c v'_c ℓ A β τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner =>
      intro hsourceWf htargetWf _ _
      subst source
      subst target
      exact Value.SharedTransform.cyclicMutBorrow ℓ A β τ_p_0 τ_p τ_c_0 τ_c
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
              componentTarget.WellFormed D Δ Γ Α true := by
            have hwf := Values.WellFormed.get htargetWf index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).tuple hD hlookup hsourceWf htargetWf
      | _ => simp_all

  | @fieldAdt _ _ _ component componentTarget T n? cons αs τs
      values ηs index _ _
      hroot hlookup hP hout hinner ih =>
      intro hsourceWf htargetWf hread hlocal
      subst hroot
      subst hout
      cases hread with
      | @fieldAdt _ _ readComponent _ _ _ _ _ readValues _ readIndex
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
              componentTarget.WellFormed D Δ Γ Α true := by
            have hwf := Values.WellFormed.get htargetWf.2.1 index (by
              simpa using hi)
            simpa [List.getElem_set, hi] using hwf
          exact (ih hsourceComponentWf htargetComponentWf
            hreadInner hlocal).adt hD hlookup hsourceWf htargetWf
      | _ => simp_all
end BorrowCheck.LLBCA

end
