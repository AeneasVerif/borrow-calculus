module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturnShared
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

@[expose] public section

namespace BorrowCheck.LLBCA

open private ReturnObservation ReturnObservation.At Value.returnObservations
  Value.returnObservations_read SubtypeSteps.returnObservations EnvWrite.returnObservation_origin
  ReturnObservation.symbolic_at ReturnObservation.conditional_at
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SymbolicOrigins

/-- A value without ADT value below its wrappers records no hidden constraint. -/
theorem Value.sharedHiddenConstraints_reservedFutureView (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (vis : Bool) (β : Option Lifetime) (v : Value) :
    Value.sharedHiddenConstraints Γ m (v.reservedFutureView vis β) =
      Value.sharedHiddenConstraints Γ m v := by
  unfold Value.reservedFutureView
  split
  case isFalse => rfl
  case isTrue =>
    cases m with
    | regular => simp only [Value.sharedHiddenConstraints]
    | fnptr => simp only [Value.sharedHiddenConstraints]
    | sharedStrict => simp only [Value.sharedHiddenConstraints]
    | sharedExists ρ =>
        cases ρ with
        | none => simp only [Value.sharedHiddenConstraints]
        | some ρ => simp only [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_activationMutLoan (Γ : LftCtx) (m : BC.ExtSubtypeMode)
    (vis : Bool) (ℓ : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value)
    (τs : List BC.Value) :
    Value.sharedHiddenConstraints Γ m (.activationMutLoan vis ℓ β₀ β τ_f τs) = ∅ := by
  unfold Value.activationMutLoan
  rw [Value.sharedHiddenConstraints_reservedFutureView]
  cases m with
  | regular => simp only [Value.sharedHiddenConstraints]
  | fnptr => simp only [Value.sharedHiddenConstraints]
  | sharedStrict => simp only [Value.sharedHiddenConstraints]
  | sharedExists ρ =>
      cases ρ with
      | none => simp only [Value.sharedHiddenConstraints]
      | some ρ => simp only [Value.sharedHiddenConstraints]

theorem Value.sharedHiddenConstraints_activationCyclicResLoan (Γ : LftCtx)
    (m : BC.ExtSubtypeMode) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Value) (τs : List BC.Value) (v_c : Value) :
    Value.sharedHiddenConstraints Γ m (.activationCyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) = ∅ := by
  unfold Value.activationCyclicResLoan
  rw [Value.sharedHiddenConstraints_reservedFutureView]
  cases m with
  | regular => simp only [Value.sharedHiddenConstraints]
  | fnptr => simp only [Value.sharedHiddenConstraints]
  | sharedStrict => simp only [Value.sharedHiddenConstraints]
  | sharedExists ρ =>
      cases ρ with
      | none => simp only [Value.sharedHiddenConstraints]
      | some ρ => simp only [Value.sharedHiddenConstraints]

/-- A bounded view of a value is one of its reserved-future view. -/
theorem SharedSubtypeVTB.reservedFutureView {U : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value}
    {vis : Bool} {β : Option Lifetime} (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    SharedSubtypeVTB D Δ U Γ m (v.reservedFutureView vis β) τ := by
  unfold Value.reservedFutureView
  split
  · exact .fakeMutLoanSkip rfl h
  · exact h

/-- Composing a fresh bounded view (without SharedSubtype-Lower node outside dead modes, bounded
    by `∅ :: U`) with a BC step, then dropping the bound `∅`. -/
private theorem SharedSubtypeVTB.trans_fresh {U : List (Option Lifetime)} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet} {m : BC.ExtSubtypeMode} {ad : Bool}
    {v : Value} {τ τ' : BC.Value} (hm : m.IsShared) (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf ad) (hsat : Value.SatBelowMode Γ ∅ m v)
    (h : SharedSubtypeVTB D Δ (none :: U) Γ m v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    SharedSubtypeVTB D Δ U Γ m v τ' :=
  (SharedSubtypeVTB.trans_or hm hD hwf hsat (Value.SatBelowModes.of_none List.mem_cons_self)
    (fun _ _ => Or.inr List.mem_cons_self) h h').mapBounds U
    (fun _ hρ u hu => hρ u (List.mem_cons_of_mem _ hu))

private theorem SharedSubtypeVTB.activate_loan_view {U : List (Option Lifetime)}
    {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId} {m : BC.ExtSubtypeMode}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {current target v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed D Δ Γ₀ Α true)
    (hn : target.WellFormed D Δ Γ₀ Α true)
    (hto : target.toBC = (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC)
    (hdead : BC.LftDead Γ₀ (some α₀))
    (hshcT : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m target = ∅)
    (hviews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {b t},
      m.IsShared → BC.Ctx.Le Γ₀ Γ' →
      (BC.LftLe Γ' (some β₀) b ∨ ∃ ρ, m = .sharedExists ρ ∧ BC.LftLe Γ' ρ b) →
      t ∈ f :: ts → SharedSubtypeVTB D Δ U' Γ' m target (.mutLoan b t))
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    m.IsShared → v = .resLoan res ℓ α₀ α p current vis β₀ β f ts → BC.Ctx.Le Γ₀ Γ →
      SharedSubtypeVTB D Δ U Γ m target τ := by
  have hc : BC.Compat D target.toBC
      (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC := .refl hto
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ghost hv =>
      intro hmI he hΓ
      cases hv
      cases he
  | resLoan hv hα hβ hpc hcur hm hs =>
      intro hmI he hΓ
      cases hv
      cases he
      have hv := SharedSubtypeVTB.resLoan
        (v := .resLoan res ℓ α₀ α p current vis β₀ β f ts) rfl hα hβ hpc hcur hm
        (BC.ExtSubtype.refl_ext _)
      have hwt := BC.Value.WellFormed.resLoan_iff.mp (hv.toVT.wellFormedWF hD hw)
      have hd := BC.LftDead.leDead (hΓ.lftDead hdead) hα
      exact SharedSubtypeVTB.trans_fresh hmI hD hn
        (Value.SatBelowMode.of_empty (fun _ => hshcT _ _))
        (.resLoanDeadRight rfl hd hwt.1 (hwt.1.symm.trans hwt.2.1)
          (hviews hmI hΓ (Or.inl hβ) hm)) hs
  | resLoanExists hv hρ hμ hμU hα hβ hpc hcur hm hs =>
      intro hmI he hΓ
      cases hv
      cases he
      have hv := SharedSubtypeVTB.resLoanExists
        (v := .resLoan res ℓ α₀ α p current vis β₀ β f ts) rfl hρ hμ hμU hα hβ hpc hcur hm
        (BC.ExtSubtype.refl_ext _)
      have hwt := BC.Value.WellFormed.resLoan_iff.mp (hv.toVT.wellFormedWF hD hw)
      have hd := BC.LftDead.leDead (hΓ.lftDead hdead) hα
      exact SharedSubtypeVTB.trans_fresh hmI hD hn
        (Value.SatBelowMode.of_empty (fun _ => hshcT _ _))
        (.resLoanDeadRight rfl hd hwt.1 (hwt.1.symm.trans hwt.2.1)
          (hviews hmI hΓ (Or.inr ⟨_, hρ, hβ⟩) hm)) hs
  | mutLoanRight ht hs ih =>
      intro hmI he hΓ
      exact .mutLoanRight ht (ih BC.ExtSubtypeMode.isShared_sharedStrict he
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _)))
  | mutLoanRightExists ht hρ hinner hsub ih =>
      intro hmI he hΓ
      exact .mutLoanRightExists ht hρ (ih hmI he hΓ) hsub
  | resBorrowRightExists ht hρ hinner hsub ih =>
      intro hmI he hΓ
      exact .resBorrowRightExists ht hρ (ih hmI he hΓ) hsub
  | lower hρ hle hU hinner ih =>
      intro hmI he hΓ
      exact .lower hρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) he hΓ)
  | shrLoanRight ht hs ih =>
      intro hmI he hΓ
      exact .shrLoanRight ht (ih hmI he hΓ)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro hmI he hΓ
      exact .resLoanDeadRight ht hd hpc hcf (ih hmI he hΓ)
  | resBorrowRight ht hs ih =>
      intro hmI he hΓ
      exact .resBorrowRight ht (ih hmI he hΓ)
  | bot ht hcomp =>
      intro hmI he hΓ
      cases he
      exact .bot ht (hc.trans hcomp)
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resBorrow hv | resBorrowExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResBorrow hv
  | cyclicResBorrowExists hv | activatedResLoan hv | activatedResLoanSkip hv | cyclicResLoan hv
  | cyclicResLoanExists hv | shrLoan hv | box hv | botBot hv | botEnter hv | adt hv
  | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv =>
      intro hmI he hΓ
      cases hv
      cases he

theorem Value.SharedTransform.activate_resLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    {current target : Value}
    (hD : D.WellFormed)
    (hw : (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).WellFormed D Δ Γ Α true)
    (hn : target.WellFormed D Δ Γ Α true)
    (hto : target.toBC = (Value.resLoan res ℓ α₀ α p current vis β₀ β f ts).toBC)
    (hdead : BC.LftDead Γ (some α₀))
    (hshcT : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m target = ∅)
    (hviews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {b t},
      m.IsShared → BC.Ctx.Le Γ Γ' →
      (BC.LftLe Γ' (some β₀) b ∨ ∃ ρ, m = .sharedExists ρ ∧ BC.LftLe Γ' ρ b) →
      t ∈ f :: ts → SharedSubtypeVTB D Δ U' Γ' m target (.mutLoan b t)) :
    Value.SharedTransform D Δ Γ (.resLoan res ℓ α₀ α p current vis β₀ β f ts) target where
  sourceWf := ⟨Α, hw⟩
  targetWf := ⟨Α, hn⟩
  shape := congrArg BC.Value.shape hto
  sharedView := fun hm hΓ _ hs => hs.activate_loan_view hD hw hn hto hdead hshcT @hviews hm rfl hΓ
  shcRev := Value.ShcRev.of_deadResLoan hdead
  segLive := .of_deadResLoan hdead
private theorem Value.activate_resBorrow_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {m : BC.ExtSubtypeMode} {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    {inner : Value} (hD : D.WellFormed)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ Α true)
    (hv : SharedSubtypeVT D Δ Γ m inner (.mutBorrow (some β₀) f (latestFuture p ts))) :
    BC.Compat D
      (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner else inner).toBC
      (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).toBC := by
  cases res_b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC]
      exact (hv.toCompat hD hn).trans (.mutBorrow (α := some _) rfl rfl (.refl rfl) (.refl rfl))
  | true => exact .refl (by simp only [↓reduceIte, Value.toBC]; rfl)

private theorem SharedSubtypeVTB.activate_borrow_view {U : List (Option Lifetime)}
    {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value} {inner v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ₀ Α true)
    (hpin : BC.ExtSubtype D Δ.toBC (.ext Γ₀) ∅ .sharedStrict f f₀)
    (hviews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {b t f'},
      m.IsShared → BC.Ctx.Le Γ₀ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p :: ts → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m.strict f' f₀ →
      SharedSubtypeVTB D Δ U' Γ' m inner (.mutBorrow b f' t))
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    m.IsShared → v = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f → BC.Ctx.Le Γ₀ Γ →
      Value.SatBelowModeB Γ U m
        (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) →
      SharedSubtypeVTB D Δ U Γ m
        (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) τ := by
  have hc := Value.activate_resBorrow_compat (ℓ := ℓ) (α₀ := α₀) (f₀ := f₀) hD hn
    (hviews (U' := []) BC.ExtSubtypeMode.isShared_sharedStrict (.refl Γ₀) (.refl rfl)
      (latestFuture_mem p ts) hpin).toVT
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv | ghost hv =>
      intro hmI he hΓ _
      cases hv
      cases he
  | resBorrow hv hα hβ hm hcf hs =>
      intro hmI he hΓ hsat
      cases hv
      cases he
      refine SharedSubtypeVTB.trans_fresh hmI hD hn hsat.1 ?_ hs
      cases res_b with
      | false => exact .resBorrowRight rfl (hviews hmI hΓ hβ hm hcf)
      | true => exact .activatedResBorrow rfl rfl (hviews hmI hΓ hβ hm hcf)
  | @resBorrowExists U Γ m _ ρ _ _ _ _ τ'_f τ_view _ _ _ _ _ _ α' _ β' hv hρ hα hβ hm hcf
      hs =>
      intro hmI he hΓ hsat
      cases hv
      cases he
      subst hρ
      -- The inner view at the pinned future `f₀` (reflexive pin), lifted to the reserved
      -- borrow type, then widened to the view's future `τ'_f` by
      -- ExtSubtype-Shared-ReservedBorrow-Exists (compatible futures).
      have hinner := hviews (U' := none :: U) hmI hΓ hβ hm (BC.ExtSubtype.refl_ext f₀)
      have hview : SharedSubtypeVTB D Δ (none :: U) Γ (.sharedExists ρ)
          (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner)
          (.resBorrow α' τ_view β' f₀) := by
        cases res_b with
        | false => exact .resBorrowRight rfl hinner
        | true => exact .activatedResBorrow rfl rfl hinner
      have hwiden : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ (.sharedExists ρ)
          (.resBorrow α' τ_view β' f₀) (.resBorrow α' τ_view β' τ'_f) :=
        .sharedResBorrowExists rfl rfl rfl hα (.refl rfl)
          ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
            BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
            BC.ExtLftCtx.notForbidden_ext _ _⟩
          (.refl rfl) hcf
      exact SharedSubtypeVTB.trans_fresh hmI hD hn hsat.1 hview
        (BC.ExtSubtype.trans_ext hwiden hs)
  | mutLoanRight ht hs ih =>
      intro hmI he hΓ _
      exact .mutLoanRight ht (ih BC.ExtSubtypeMode.isShared_sharedStrict he
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _))
        Value.SatBelowModeB.sharedStrict)
  | mutLoanRightExists ht hρ hinner hsub ih =>
      intro hmI he hΓ hsat
      exact .mutLoanRightExists ht hρ (ih hmI he hΓ hsat) hsub
  | resBorrowRightExists ht hρ hinner hsub ih =>
      intro hmI he hΓ hsat
      exact .resBorrowRightExists ht hρ (ih hmI he hΓ hsat) hsub
  | lower hρ hle hU hinner ih =>
      intro hmI he hΓ hsat
      exact .lower hρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) he hΓ
        (hsat.lower hρ hU))
  | shrLoanRight ht hs ih =>
      intro hmI he hΓ hsat
      exact .shrLoanRight ht (ih hmI he hΓ hsat)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro hmI he hΓ hsat
      exact .resLoanDeadRight ht hd hpc hcf (ih hmI he hΓ hsat)
  | resBorrowRight ht hs ih =>
      intro hmI he hΓ hsat
      exact .resBorrowRight ht (ih hmI he hΓ hsat)
  | bot ht hcomp =>
      intro hmI he hΓ _
      cases he
      exact .bot ht (hc.trans hcomp)
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv
  | deadShrBorrow hv | mutLoan hv | mutLoanExists hv | virtualMutLoan hv
  | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | resLoan hv | resLoanExists hv
  | activatedResBorrow hv | activatedResBorrowSkip hv | cyclicResBorrow hv
  | cyclicResBorrowExists hv | activatedResLoan hv | activatedResLoanSkip hv | cyclicResLoan hv
  | cyclicResLoanExists hv | shrLoan hv | box hv | botBot hv | botEnter hv | adt hv
  | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv =>
      intro hmI he hΓ _
      cases hv
      cases he

theorem Value.SharedTransform.activate_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hD : D.WellFormed)
    (hw : (Value.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f).WellFormed D Δ Γ Α true)
    (hn : (if res_b then Value.activatedResBorrow (some α) (latestFuture p ts) β f inner
      else inner).WellFormed D Δ Γ Α true)
    (hviews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {b t f'},
      m.IsShared → BC.Ctx.Le Γ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p :: ts → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m.strict f' f₀ →
      SharedSubtypeVTB D Δ U' Γ' m inner (.mutBorrow b f' t)) :
    Value.SharedTransform D Δ Γ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
      (if res_b then .activatedResBorrow (some α) (latestFuture p ts) β f inner else inner) := by
  have hpin : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict f f₀ :=
    BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict hw.2.2.2.2.2.2.1
  exact {
    sourceWf := ⟨Α, hw⟩
    targetWf := ⟨Α, hn⟩
    shape := (Value.activate_resBorrow_compat (ℓ := ℓ) (α₀ := α₀) (f₀ := f₀) hD hn
      (hviews (U' := []) BC.ExtSubtypeMode.isShared_sharedStrict (.refl Γ) (.refl rfl)
        (latestFuture_mem p ts) hpin).toVT).toShape
    sharedView := fun hm hΓ hsat hs => hs.activate_borrow_view hD hn hpin @hviews hm rfl hΓ hsat
    shcRev := Value.ShcRev.of_empty
      (fun _ _ => Value.sharedHiddenConstraints_resBorrow _ _ _ _ _ _ _ _ _ _)
    segLive := .of_resBorrow }

private theorem EnvRead.activation_rb_not_prefix {Ω : Env} {π_b π : Path} {v : Value}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (hb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f))
    (hr : EnvRead Ω π v) (hne : v ≠ .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) :
    ¬ Path.IsPrefix π_b π := by
  intro hp
  exact hne (hb.leaf_prefix_eq hr hp (by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2

section Disjoint

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
  {π_l π_b : Path} {res res_b vis : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
  {β_l α_l β_b : Option Lifetime} {p_l f_l p_b f_b_0 f_b : BC.Value} {ts_l ts_b : List BC.Value}
  {current returned : Value}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hloan : EnvRead Ω π_l (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
  (hborrow : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)
  (hwLoan : EnvWrite Ω π_l
    (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
  (hwBorrow : EnvWrite Ω₁ π_b
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
  (hbindings₁ : ∀ b ∈ Ω₁.bindings, b.2.WellFormed D Δ Γ ∅ true)
  (hbindings₂ : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
  (hlocalLoan : Value.SharedTransform D Δ Γ
    (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l)
    (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
      (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList))
  (hlocalBorrow : Value.SharedTransform D Δ Γ
    (.resBorrow res_b ℓ α₀ α_b p_b ts_b β₀ β_b f_b_0 f_b)
    (if res_b then
      .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
        (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
    else .mutBorrow ℓ β₀ β_b f_b_0 f_b returned))

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
private theorem activation_sharedLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan visible k a inner)) (hu : UsableSharedLifetime Γ a) :
    ∃ π' visible' b inner', EnvRead Ω₂ π' (.shrLoan visible' k b inner') ∧
      BC.LftLe Γ a b ∧ Value.SharedTransform D Δ Γ inner inner' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hloan hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    obtain ⟨R, visible', b, inner', ht, hbranch, hle, hsteps⟩ := hlinks.sharedLoanTargets.read hi hu
    obtain ⟨Α, hwi⟩ := hwf.wellFormed_read (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
    exact ⟨π_b ++ (if res_b then .loan :: .deref :: R else .deref :: R), visible', b, inner',
      Env.activateReserved_returned_read hwBorrow ht,
      hle, hsteps.toSharedTransform hwf.declsWf hwi⟩
  · obtain ⟨middle, hm, hrel₀⟩ := hwLoan.sharedLoanTarget_outside hwf.declsWf hwf.bindingsWf
      hloan hlocalLoan (fun hl hv => hwLoan.return_targetRoot_wf hbindings₁ hl hv hwf.declsWf) hr hp
    have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
    have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
    obtain ⟨last, ht, hrel⟩ := hwBorrow.sharedLoanTarget_outside hwf.declsWf hbindings₁
      hb₁ hlocalBorrow (fun hl hv => hwBorrow.return_targetRoot_wf hbindings₂ hl hv hwf.declsWf) hm hn
    exact ⟨π, visible, a, last, ht, .refl rfl, hrel₀.trans hrel⟩

include hloan hlinks hwLoan hwBorrow in
private theorem activation_sharedBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime}
    {initial t : BC.Value} {b : Option Lifetime}
    (hr : EnvRead Ω₂ π (.shrBorrow k a₀ initial b t)) :
    ∃ π₀ a t₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial a t₀) := by
  rcases hwBorrow.read_cases hr with ⟨hd, hs⟩ | ⟨P, hπ, hs⟩ |
    ⟨P, hπ, hn, old, hs, hw⟩
  · rcases hwLoan.read_cases hs with ⟨hd, ho⟩ | ⟨P, hπ, ho⟩ |
      ⟨P, hπ, hn, old, ho, hw⟩
    · exact ⟨π, b, t, ho⟩
    · obtain ⟨R, hP, hi⟩ := Read.reservedLoanGhostActivation_payload
        (inner := .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) f_l ts_l)
        ho (by intro he; cases he) (by intro he; cases he) (by intro he; cases he)
      cases hi with
      | ifThenElse hv => cases hv
      | base hp hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | bot hv | fieldTuple hv | fieldAdt hv | ghost hv => cases hv
    · exact (hw.shrBorrow_not_ancestor hn).elim
  · have hinner : ∃ R, Read (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) R
        (.shrBorrow k a₀ initial b t) := by
      cases res_b with
      | false => exact ⟨P, hs⟩
      | true =>
          rcases hs.single_child (Value.single_child_of_equations (e := .loan)
              (inner := .mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
              (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
            ⟨he, hv⟩ | ⟨R, he, hi⟩
          · cases hv
          · exact ⟨R, hi⟩
    obtain ⟨R, hi⟩ := hinner
    rcases hi.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨he, hv⟩ | ⟨S, he, hr⟩
    · cases hv
    · obtain ⟨S₀, a, t₀, ho, ht, hle, hsub⟩ := hlinks.sharedBorrowOrigins.read hr
      exact ⟨π_l ++ (.loan :: S₀), a, t₀, hloan.append (.resLoan rfl rfl ho)⟩
  · exact (hw.shrBorrow_not_ancestor hn).elim

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ hlocalLoan hlocalBorrow in
/-- The positional bounds after activating a reserved borrow. The cyclic contents inside the
    activated loan's content move with it along the subtyping sequence (`hanchors`), the others
    along the two local transforms; `hloanUnique'` is the loan uniqueness of `Ω₂`. -/
theorem Env.activateReserved_sbToSl (hnosb : Ω.NoHardShrBorrow Γ)
    (hanchors : Value.AnchorTargets Γ (Value.SegLive Γ) current returned)
    (hloanUnique' : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω₂ π v → EnvRead Ω₂ π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π) :
    ∀ {π_b' k a₀ initial b t},
      EnvRead Ω₂ π_b' (.shrBorrow k a₀ initial b t) →
      ∃ π_l' visible β loan,
        EnvRead Ω₂ π_l' (.shrLoan visible k β loan) ∧ BC.LftLe Γ (some a₀) β ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ (some a₀) u) ∧
          Value.BoundAtLoan Ω₂ U (.shrLoan visible k β loan) ∧
          SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some a₀)) loan initial := by
  have hb₁ := (hwLoan.read_disjoint hdisj).mpr hborrow
  apply Env.sbToSl_of_live_targets_seg
    (activation_sharedLoan_target hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow)
    (activation_sharedBorrow_origin hloan hlinks hwLoan hwBorrow)
  · intro π k Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    by_cases hp : Path.IsPrefix π_l π
    · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hloan hb hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by intro he; cases he)
      obtain ⟨Q', Α', β', a₁, a₂, a₃, a₄, c', ht, hc⟩ := hanchors.cyclicMutBorrow hi
      exact ⟨_, Α', β', a₁, a₂, a₃, a₄, c', Env.activateReserved_returned_read hwBorrow ht, hc⟩
    · obtain ⟨c₁, hm, hrel₀⟩ := hwLoan.cyclicMutBorrowTarget_outside hwf.declsWf hwf.bindingsWf
        hloan hlocalLoan
        (fun hl hv => hwLoan.return_targetRoot_wf hbindings₁ hl hv hwf.declsWf) hb hp
      have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
      obtain ⟨c₂, ht, hrel⟩ := hwBorrow.cyclicMutBorrowTarget_outside hwf.declsWf hbindings₁
        hb₁ hlocalBorrow
        (fun hl hv => hwBorrow.return_targetRoot_wf hbindings₂ hl hv hwf.declsWf) hm hn
      exact ⟨π, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c₂, ht, (hrel₀.trans hrel).segLive⟩
  · intro π vis' k Α b₀ b τ_f τs c hl _
    by_cases hp : Path.IsPrefix π_l π
    · obtain ⟨Q, hπ, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hloan hl hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (by intro he; cases he)
      obtain ⟨Q', vis'', Α', b', τ'_f, τs', c', ht, hc⟩ := hanchors.cyclicResLoan hi
      exact ⟨_, vis'', Α', b', τ'_f, τs', c', Env.activateReserved_returned_read hwBorrow ht, hc⟩
    · obtain ⟨c₁, hm, hrel₀⟩ := hwLoan.cyclicResLoanTarget_outside hwf.declsWf hwf.bindingsWf
        hloan hlocalLoan
        (fun hl hv => hwLoan.return_targetRoot_wf hbindings₁ hl hv hwf.declsWf) hl hp
      have hn := hb₁.activation_rb_not_prefix hm (by intro he; cases he)
      obtain ⟨c₂, ht, hrel⟩ := hwBorrow.cyclicResLoanTarget_outside hwf.declsWf hbindings₁
        hb₁ hlocalBorrow
        (fun hl hv => hwBorrow.return_targetRoot_wf hbindings₂ hl hv hwf.declsWf) hm hn
      exact ⟨π, vis', Α, b, τ_f, τs, c₂, ht, (hrel₀.trans hrel).segLive⟩
  · intro π π' vis vis' k a a' v v' hl hl'
    exact hloanUnique' hl hl' rfl rfl
  · exact hwf
  · intro π π' k a₀ initial a a' t t' hs ht
    exact hnosb hs

include hwf hloan hborrow hdisj hlinks hwLoan hwBorrow hbindings₁ hbindings₂ in
theorem Env.activateReserved_wellFormed
    (hdead : BC.LftDead Γ (some α₀))
    (hcurrent : HasType D Δ Γ ∅ current p_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f_l)
    (hseq : subtypedValSequence D Δ (.ext Γ) (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b))
      Ω.loanSet current (p_b :: ts_b) returned)
    (hwReturned : returned.WellFormed D Δ Γ
      (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b)) true)
    (hto : returned.toBC = latestFuture p_b ts_b)
    (hnosb : Ω.NoHardShrBorrow Γ)
    (hcontents : Ω₂.CyclicContents D Δ Γ) : Env.WellFormed D Δ Γ Ω₂ true := by
  have hD := hwf.declsWf
  have hwL := Env.wellFormed_read_at hwf.bindingsWf hloan hwf.declsWf
  have hwB := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  have hwCurrent := hwL.2.2.2.1
  have hnL := Value.resLoan_activated_wf hD hwL hdead
  have hnB := Value.resBorrow_activated_wf hwB hwReturned hto
  have hloanImage :
      (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
        (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).toBC =
        (Value.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l).toBC := by
    cases res with
    | false =>
        cases vis with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
        | true => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, Value.activationMutLoan_toBC]
    | true => simp only [↓reduceIte, Value.toBC]
  have hloanViews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {b t},
      m.IsShared → BC.Ctx.Le Γ Γ' →
      (BC.LftLe Γ' (some β₀) b ∨ ∃ ρ, m = .sharedExists ρ ∧ BC.LftLe Γ' ρ b) →
      t ∈ f_l :: ts_l →
      SharedSubtypeVTB D Δ U' Γ' m
        (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) (.mutLoan b t) := by
    intro U' Γ' m b t hmI hΓ hle hm
    have hbase : SharedSubtypeVTB D Δ U' Γ' m (.activationMutLoan vis ℓ β₀ β_l f_l ts_l)
        (.mutLoan b t) := by
      unfold Value.activationMutLoan
      rcases hle with hle | ⟨ρ, hρ, hle⟩
      · exact (SharedSubtypeVTB.mutLoan rfl hle hm (BC.ExtSubtype.refl_ext _)).reservedFutureView
      · exact (SharedSubtypeVTB.mutLoanExists rfl hρ hle hm
          (BC.ExtSubtype.refl_ext _)).reservedFutureView
    cases res with
    | false => exact .ghost rfl hbase
    | true => exact .activatedResLoanSkip rfl hbase
  have hshcL : ∀ (Γ' : LftCtx) (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ' m
        (if res then Value.activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
          (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList
        else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) = ∅ := by
    intro Γ' m
    cases res with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Value.sharedHiddenConstraints_ghost,
          Value.sharedHiddenConstraints_activationMutLoan]
    | true =>
        simp only [↓reduceIte, Value.sharedHiddenConstraints_activatedResLoan,
          Value.sharedHiddenConstraints_activationMutLoan]
  have hlocalLoan :=
    Value.SharedTransform.activate_resLoan hD hwL hnL hloanImage hdead hshcL @hloanViews
  have hreturnedViews : ∀ t ∈ p_b :: ts_b, SharedSubtypeVT D Δ Γ .sharedStrict returned t := by
    intro t hm
    have hsm := BC.ExtSubtypeMode.isShared_sharedStrict
    have hnone := List.mem_singleton_self (none : Option Lifetime)
    have hv₁ := SharedSubtypeVTB.trans_hasType hnone hsm hD hwCurrent
      Value.SatBelowMode.sharedStrict
      (hwCurrent.shared_toBCB hnone hsm hD Value.SatBelowMode.sharedStrict) hcurrent
    have hv := SharedSubtypeVTB.trans_none hnone hsm hD hwCurrent
      Value.SatBelowMode.sharedStrict hv₁
      (BC.ExtSubtype.regular_to_shared hsm (hwB.2.2.2.2.1.mem_subtype hm))
    exact (hseq.subtypeSteps.sharedSubtypeB_none hnone hD hsm ⟨_, hwCurrent.to_allowDead⟩
      Value.SatBelowMode.sharedStrict hv).toVT
  have hborrowViews : ∀ {U' : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode}
      {b t f'}, m.IsShared →
      BC.Ctx.Le Γ Γ' → BC.LftGe Γ' (some β₀) b →
      t ∈ p_b :: ts_b → BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m.strict f' f_b_0 →
      SharedSubtypeVTB D Δ U' Γ' m (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned)
        (.mutBorrow b f' t) := by
    intro U' Γ' m b t f' hmI hΓ hge hm hc
    refine .mutBorrow rfl rfl hge hc ?_
    rw [hmI.strict_eq]
    exact ((hreturnedViews t hm).mono_of_wf hD hwReturned hΓ).toVTB_strict rfl _
  have hlocalBorrow := Value.SharedTransform.activate_resBorrow hD hwB hnB @hborrowViews
  have hreserved :=
    Env.activateReserved_reservedPairs hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf hcontents
  have hshared : current.SharedLoanUnique := by
    intro P Q visible visible' k a a' value value' hp hq
    have he := hwf.loanUnique (hloan.append (.resLoan rfl rfl hp))
      (hloan.append (.resLoan rfl rfl hq)) rfl rfl
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hmidOrigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₁ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwLoan (fun hr ha => ⟨_, _, hr, ha⟩)
    intro a ha
    cases res with
    | false | true =>
        cases vis with
        | false | true =>
            cases β_l with
            | none | some β =>
                simp [Value.activationMutLoan, Value.reservedFutureView, Value.returnObservations] at ha
  have horigin : ∀ {ρ v} {a : ReturnObservation}, EnvRead Ω₂ ρ v → a.At v →
      ∃ σ w, EnvRead Ω σ w ∧ a.At w := by
    apply EnvWrite.returnObservation_origin hwBorrow hmidOrigin
    intro a ha
    have ha' : a ∈ returned.returnObservations := by
      cases res_b with
      | false =>
          simpa only [Bool.false_eq_true, if_false, Value.returnObservations] using ha
      | true => simpa only [if_true, Value.returnObservations] using ha
    obtain ⟨P, w, hr, hm⟩ := Value.returnObservations_read
      (SubtypeSteps.returnObservations hseq.subtypeSteps ha')
    exact ⟨π_l ++ (.loan :: P), w, hloan.append (.resLoan rfl rfl hr), hm⟩
  have hsymOrigin {ρ s transparent lv}
      (hr : EnvRead Ω₂ ρ (.lit (some (s, transparent)) lv)) :
      ∃ ρ₀ transparent₀ lv₀,
        EnvRead Ω ρ₀ (.lit (some (s, transparent₀)) lv₀) ∧ lv₀.lit = lv.lit := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin hr
      (show (ReturnObservation.symbolic s lv.lit).At
        (.lit (some (s, transparent)) lv) from ⟨rfl, rfl⟩)
    obtain ⟨transparent₀, lv₀, rfl, he⟩ := ReturnObservation.symbolic_at ha
    exact ⟨ρ₀, transparent₀, lv₀, hs, he.symm⟩
  have hcondOrigin {ρ s b child pin other} (hr : EnvRead Ω₂ ρ (.ifThenElse s b child pin other)) :
      ∃ ρ₀ child₀ pin₀ other₀, EnvRead Ω ρ₀ (.ifThenElse s b child₀ pin₀ other₀) := by
    obtain ⟨ρ₀, w, hs, ha⟩ := horigin hr
      (show (ReturnObservation.conditional s b).At (.ifThenElse s b child pin other) from ⟨rfl, rfl⟩)
    obtain ⟨child₀, pin₀, other₀, rfl⟩ := ReturnObservation.conditional_at ha
    exact ⟨ρ₀, child₀, pin₀, other₀, hs⟩
  exact {
    declsWf := hD
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings₂
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, transparent, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', transparent', lv', hs', he'⟩ := hsymOrigin hr'
      exact he.symm.trans ((hwf.symbolicAgreement hs hs').trans he')
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, transparent, lv, hs, he⟩ := hsymOrigin hr
      obtain ⟨ρ', child, pin, other, hs'⟩ := hcondOrigin hr'
      exact he.symm.trans (hwf.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child, pin, other, hs⟩ := hcondOrigin hr
      obtain ⟨ρ', child', pin', other', hs'⟩ := hcondOrigin hr'
      exact hwf.conditionalAgreement hs hs'
    mlToMb := Env.activateReserved_mlToMb hloan hborrow hdisj hlinks hwLoan hwBorrow hwf hfuture
    mbToMl := Env.activateReserved_mbToMl hloan hborrow hdisj hlinks hwLoan hwBorrow hwf hfuture
    cmlToCmb := Env.activateReserved_cmlToCmb hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf
      hbindings₂
    cmbToCml := Env.activateReserved_cmbToCml hloan hborrow hdisj hlinks hto hwLoan hwBorrow hwf
      hbindings₂
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    cmbContent := hcontents.1
    crlContent := hcontents.2
    loanUnique := Env.activateReserved_loanUnique hloan hdisj hlinks hwLoan hwBorrow hwf
      (hseq.sharedLoanUnique hshared)
    borrowUnique := Env.activateReserved_borrowUnique hloan hborrow hdisj hlinks hwLoan hwBorrow hwf
    sbToSl := Env.activateReserved_sbToSl hwf hloan hborrow hdisj hlinks hwLoan hwBorrow
      hbindings₁ hbindings₂ hlocalLoan hlocalBorrow hnosb hseq.anchorSegLive
      (Env.activateReserved_loanUnique hloan hdisj hlinks hwLoan hwBorrow hwf
        (hseq.sharedLoanUnique hshared)) }

end Disjoint

end BorrowCheck.LLBCA

end
