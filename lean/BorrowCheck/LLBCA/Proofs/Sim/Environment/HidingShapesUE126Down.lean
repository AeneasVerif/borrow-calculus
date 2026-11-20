module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Rider
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRealizedVGE269

@[expose] public section

/-! # VGE goes down; the rider at F‴ₕ's contexts (round m126D)

Proof-only (`reports/bc3-wD-m126.md`, task A). Since round m126D the constructor `unfold` of
`Value.VGE_m123D` carries "the unfolded view is below the folded one at `∅`" (the realization
supplies it). Then:

* **every VGE lowers the view at `∅`** in its context (`Value.VGE_m123D.viewDown`): hides by
  Subtype-SharedLoan-Right, stored views by `BC.SnapErasure.le` (an erasure is below its source at
  every index), in-place unfolds by their premise, congruences at covariant positions;
* hence **every VGE of a well-formed value meets the rider at F‴ₕ's contexts**
  (`Value.VGE_m123D.riderK_m126D`): the content of a live mutable borrow goes down at `∅` in the
  state's context, then in the killed one (`BC.Subtype.kill_mono`);
* **the content lift of ACT-LIFT holds with no hypothesis** (`Value.actLiftContentKept_m126D`).

The every-context rider of round m121D stays false for unfolds (`Tests/M126DRiderCrateScratch.lean`
shows it false even in the state's context for m123D's unconstrained constructor). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Stored views go down -/

theorem StoredErase_m123D.le_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ₀ : BC.Ty} {τs τs' : List BC.Ty} (h : StoredErase_m123D D Γ τ₀ τs τs')
    (hw : (latestFuture τ₀ τs).WellFormed D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ ∅ (latestFuture τ₀ τs') (latestFuture τ₀ τs) := by
  rcases h with rfl | ⟨τ', X, rfl, hE⟩
  · exact .refl
  · rw [latestFuture_append_m123D]
    exact hE.le hD hw Γ ∅

theorem TyErase_m123D.le_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} (h : TyErase_m123D D Γ τ τ') (hw : τ.WellFormed D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ ∅ τ' τ := by
  obtain ⟨X, hE⟩ := h
  exact hE.le hD hw Γ ∅

theorem Subtype.empty_mono_m126D {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {A : BC.LftSet}
    {τ τ' : BC.Ty} (h : BC.Subtype D Δ Γ ∅ τ τ') : BC.Subtype D Δ Γ A τ τ' :=
  h.mono_alpha (Finset.empty_subset A)

/-! ## Every VGE goes down -/

/-- **Every VGE lowers the view at `∅`, in its context** (round m126D, proved; needs the
    constructor `unfold`'s premise of round m126D). -/
theorem Value.VGE_m123D.viewDown (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v.toBC.WellFormed D Δ.toBC → BC.Subtype D Δ.toBC Γ ∅ v'.toBC v.toBC := by
  induction h with
  | refl => exact fun _ => .refl
  | @hide A ℓ δ w w' _ _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .trans (ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1) (BC.Subtype.shrIntro_m117C ∅ δ _)
  | @shrLoan A vis ℓ δ w w' _ _ ih =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .shrLoan rfl rfl .refl (Subtype.empty_mono_m126D
            (ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1))
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact ih hw
  | box _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .box rfl rfl (ih (BC.Ty.WellFormed.box_iff.mp hw))
  | fakeMutLoan _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutLoan rfl rfl .refl (ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
  | @tuple A vs vs' hlen _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      have hws := BC.Ty.WellFormed.tuple_iff.mp hw
      refine .tuple rfl rfl (by simp [hlen]) fun i hi => ?_
      have hi' : i < vs.length := by simp at hi; omega
      simp only [List.getElem_map]
      exact ih i hi' (hws _ (List.mem_map.mpr ⟨vs[i], List.getElem_mem hi', rfl⟩))
  | mutBorrow _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (ih (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | @mutLoan A vis ℓ α₀ α τ_f τs τs' hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan (α := some α) (β := some α) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | @cyclicMutLoan A vis ℓ Α_c α τ_f τs τs' hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | @virtualMutLoan A α₀ α w τ_f τs τs' hse _ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutLoan (α := some α) (β := some α) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
  | deadMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | cyclicMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | pinnedMutBorrow hτ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | @resBorrow A res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs τs' hse _ _ =>
      intro hw
      cases res with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .resBorrow (α := some α) (α' := some α) (β := β) (β' := β) rfl rfl .refl .refl (Subtype.empty_mono_m126D
            (hse.le_m126D hD (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1)) .refl
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
            (hse.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | cyclicResBorrow hse _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .mutBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hse.le_m126D hD (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1))
  | activatedResBorrow hτ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      exact .resBorrow rfl rfl .refl .refl (Subtype.empty_mono_m126D
        (hτ.le_m126D hD (BC.Ty.WellFormed.resBorrow_iff.mp hw).2.1)) .refl
  | @resLoan A res ℓ α₀ β₀ α β τ_p τ_f w w' vis τs τs' _ hse _ _ _ _ _ ih =>
      intro hw
      cases res with
      | true =>
          simp only [Value.toBC] at hw ⊢
          obtain ⟨-, -, -, hwc, hwf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
          exact .resLoan rfl rfl .refl .refl .refl (Subtype.empty_mono_m126D (ih hwc))
            (hse.le_m126D hD hwf)
      | false =>
          cases vis with
          | true =>
              simp only [Value.toBC] at hw ⊢
              exact .mutLoan rfl rfl .refl
                (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
          | false =>
              simp only [Value.toBC] at hw ⊢
              exact hse.le_m126D hD hw
  | @cyclicResLoan A vis ℓ Α_c β₀ β τ_f τs τs' w hse _ _ =>
      intro hw
      cases vis with
      | true =>
          simp only [Value.toBC] at hw ⊢
          exact .mutLoan (α := some β) (β := some β) rfl rfl .refl (hse.le_m126D hD (BC.Ty.WellFormed.mutLoan_iff.mp hw).1)
      | false =>
          simp only [Value.toBC] at hw ⊢
          exact hse.le_m126D hD hw
  | activatedResLoan hc hf _ _ _ =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      obtain ⟨-, -, -, hwc, hwf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      exact .resLoan rfl rfl .refl .refl .refl (Subtype.empty_mono_m126D (hc.le_m126D hD hwc))
        (hf.le_m126D hD hwf)
  | @ifThenElse A s b w w' τ_i_0 τ τ' _ hτ _ ih =>
      intro hw
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hw ⊢
          obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElse rfl rfl (ih hw₀) (hτ.le_m126D hD hw₁)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hw ⊢
          obtain ⟨-, hw₀, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
          exact .ifThenElse rfl rfl (hτ.le_m126D hD hw₀) (ih hw₁)
  | @cons A T n τs vs vs' ζ φ hlen _ ih =>
      intro hw
      simp only [Value.toBC] at hw ⊢
      obtain ⟨-, -, hws⟩ := BC.Ty.WellFormed.cons_iff.mp hw
      refine .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) (by simp [hlen]) fun k hk => ?_
      have hk' : k < vs.length := by simp at hk; omega
      simp only [List.getElem_map]
      exact ih k hk' (hws _ (List.mem_map.mpr ⟨vs[k], List.getElem_mem hk', rfl⟩))
  | unfold _ _ _ hdown _ => exact fun _ => hdown

/-! ## The rider at F‴ₕ's contexts, for every VGE -/

/-- **Every VGE of a well-formed value meets the rider at the killed hidden contexts** (round
    m126D, proved): positions, headers, variable nodes and hiding folds as in
    `Value.vgeRider_of_contentDown_m123D`; the content of a live mutable borrow goes down at `∅`
    in the VGE's context (`Value.VGE_m123D.viewDown`), hence in that context with the borrow's
    current lifetime killed (`BC.Subtype.kill_mono`). -/
theorem Value.VGE_m123D.riderK_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (hwf : v.WellFormed D Δ Γ A) : Value.MbFoldBackLeK_m126D D Δ Γ v v' := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    obtain ⟨Αx, hxwf⟩ := hwf.read hrx hD
    have hxw := (hxwf.weak hD).toBCWF
    simp only [Value.toBC] at hxw
    have hdown := hvw.viewDown hD (BC.Ty.WellFormed.mutBorrow_iff.mp hxw).2.2.1
    refine ⟨R, w, hrx, fun τ hτ => .trans (BC.Subtype.kill_mono (some a) hdown) hτ,
      fun ch hin => ?_⟩
    obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := hin
    have hne : ηs ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    obtain ⟨A₁, y, hry, hvy⟩ := Value.VGE_m123D.read_fwd Q_f h hrf
    rw [Value.VGE_m123D.inv_hiding hne hvy] at hry
    exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hry, hη⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    exact ⟨R, by rw [← Value.VGE_m123D.inv_var hvx]; exact hrx⟩

/-- **The guided realization with the rider at F‴ₕ's contexts** (round m126D, proved): the
    restricted replacement of `Value.VGERealRider_m123D`, now a theorem. -/
theorem Value.vgeGuidedK_m126D (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v : Value} {t : BC.Ty} (hwf : v.WellFormed D Δ Γ A) (hHL : v.HiddenLive Γ)
    (hsub : BC.Subtype D Δ.toBC Γ A v.toBC t) :
    ∃ v', Value.VGE_m123D D Δ Γ A v v' ∧ BC.Subtype D Δ.toBC Γ ∅ v'.toBC t ∧
      Value.MbFoldBackLeK_m126D D Δ Γ v v' := by
  obtain ⟨v', hv, hle⟩ := Value.vgeGuided_m123D hD hwf hHL hsub
  exact ⟨v', hv, hle, hv.riderK_m126D hD hwf⟩

/-- **The content lift of ACT-LIFT, with no hypothesis** (round m126D, proved): round m123D's
    `Value.actLiftContentKept_m123D` with its rider hypothesis discharged at F‴ₕ's contexts. -/
theorem Value.actLiftContentKept_m126D {Δ : TyVarCtx} : Value.ActLiftContentKept_m121D D Δ := by
  intro Γ Α' A Λ v_c e hD _ hwf hval hsub hre hHL hAD
  obtain ⟨v', hv, hle, hrider⟩ := Value.vgeGuidedK_m126D hD hwf hHL (hsub.retarget_alpha hre)
  have hsix := hv.sixLe
  exact ⟨v', v'.toBC, hv.subtype Λ, rfl, hv.wf hD hwf hHL, hv.valid hval, hle,
    fun hf => hv.forgettable hD hwf hval hHL hAD hf,
    ⟨hv.resKept, fun {Γa} => hv.anchors Γa, hsix.openMb.le, hsix.rlTrue.le, hrider⟩,
    hv.actRealized0_m269A⟩

end BorrowCheck.LLBCA

end
