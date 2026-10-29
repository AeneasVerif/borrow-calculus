module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapExt

@[expose] public section

/-! # Typing judgements along a layout map

The BC and LLBCα judgements stored by the simulation invariant, along `L_φ` in a fixed
lifetime context. Extended subtyping is not transported along `L_φ` in general (an ill-formed
constructor application under a `⊥` breaks it, `reports/exadt-par-w2.md`, Session 24); every
stored judgement is instead re-derived by adding layout steps (`ExtSubtype.of_layout`) in a
context binding nothing: by ExtSubtype-Trans for the sealed facts, at the ends of the chains
and pins, and by HasType-Tail for the positional typing, which keeps its type. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

/-- **A layout step**: `τ` and `L_φ(τ)` are related both ways by extended subtyping in a
    context binding nothing, for a well-formed `τ` whose lifetimes are not forbidden. -/
theorem BCValue.extSubtype_layoutMap (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (Α : BC.LftSet) (m : BC.ExtSubtypeMode)
    (φ : Lifetime → Lifetime) {τ : BC.Value} (hw : τ.WellFormed D Δ) (hnf : Γ.NoForbidden τ) :
    BC.ExtSubtype D Δ Γ Α m τ (BCL φ τ) ∧ BC.ExtSubtype D Δ Γ Α m (BCL φ τ) τ := by
  have hw' := BCValue.wellFormed_layoutMap hD φ hw
  have hc := BC.Value.WellFormed.closed τ hw
  exact BC.ExtSubtype.of_layout hD (BCValue.layoutEquivalent_layoutMap hD τ φ hw.toL hc) hc
    (BC.Value.WellFormed.closed _ hw') hw.toL hw'.toL Α m hX hnf
    (by unfold BC.ExtLftCtx.NoForbidden; rw [BCValue.lifetimes_layoutMap]; exact hnf)

/-! ### Chains, pins and subtyping sequences along `L_φ` -/

/-- A context extended by bindable lifetimes which are not consumed binds no consumed
    lifetime. -/
theorem BC.ExtLftCtx.disj_withExists_union {Γ : BC.ExtLftCtx}
    (hX : Γ.exists ∩ Γ.consumed = ∅) {X : Finset Lifetime} (hXc : X ∩ Γ.consumed = ∅) :
    (Γ.withExists (Γ.exists ∪ X)).exists ∩ (Γ.withExists (Γ.exists ∪ X)).consumed = ∅ := by
  simp only [BC.ExtLftCtx.withExists, Finset.union_inter_distrib_right, hX, hXc,
    Finset.empty_union]

/-- The types along an extended subtyping chain from a closed structurally well-formed type
    are closed and structurally well formed. -/
theorem Chain.wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {τs : Fin (n + 1) → BC.Value} {P : Fin n → BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode}
    (hsteps : ∀ i, BC.ExtSubtype D Δ.toBC (P i) Α m (τs i.castSucc) (τs i.succ))
    (hw : (τs 0).WellFormedL D Δ.toBC) (hc : (τs 0).Closed) :
    ∀ i, (τs i).WellFormedL D Δ.toBC ∧ (τs i).Closed := by
  have key : ∀ k (hk : k < n + 1), (τs ⟨k, hk⟩).WellFormedL D Δ.toBC ∧ (τs ⟨k, hk⟩).Closed := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hw, hc⟩
    | succ k ih =>
        intro hk
        obtain ⟨hwk, hck⟩ := ih (by omega)
        have hstep := hsteps ⟨k, by omega⟩
        exact ⟨(hstep.wellFormedL_iff hD hck).mp hwk, (hstep.closed_iff hD).mp hck⟩
  exact fun i => key i.1 i.2

/-- **A chain along `L_φ`**, from a closed structurally well-formed type, in a context whose
    bindable lifetimes are not consumed, the chain binding no consumed lifetime. -/
theorem Chain.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (φ : Lifetime → Lifetime) (h : Chain D Δ Γ Y Α m τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) (hX : Γ.exists ∩ Γ.consumed = ∅)
    (hY : ∀ γ, Y.count γ ≠ 0 → γ ∉ Γ.consumed) :
    Chain D Δ Γ Y Α m (BCL φ τ) (BCL φ τ') := by
  obtain ⟨n, τs, Xs, h0, hlast, hcount, hsteps⟩ := h
  subst h0 hlast
  have hwc := Chain.wellFormedL_closed hD hsteps hw hc
  refine ⟨n, fun i => BCL φ (τs i), Xs, rfl, rfl, hcount, fun i => ?_⟩
  have hXc : Xs i ∩ Γ.consumed = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
    obtain ⟨hγX, hγC⟩ := Finset.mem_inter.mp hγ
    have hpos : 0 < (Finset.univ.filter (fun j => γ ∈ Xs j)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγX⟩⟩
    exact hY γ (by have := hcount γ; omega) hγC
  exact BC.ExtSubtype.layoutMapRec hD φ (hsteps i) (hwc _).1 (hwc _).2
    (BC.ExtLftCtx.disj_withExists_union hX hXc)

/-- The end of a chain from a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Chain.end_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : Chain D Δ Γ Y Α m τ τ') (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    τ'.WellFormedL D Δ.toBC ∧ τ'.Closed := by
  obtain ⟨n, τs, Xs, h0, hlast, -, hsteps⟩ := h
  subst h0 hlast
  exact Chain.wellFormedL_closed hD hsteps hw hc _

/-- The end of a pin from a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Pin.end_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : Pin D Δ Γ Α m τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) : τ'.WellFormedL D Δ.toBC ∧ τ'.Closed := by
  induction h with
  | refl => exact ⟨hw, hc⟩
  | tail _ hst ih =>
      obtain ⟨X, hst⟩ := hst
      exact ⟨(hst.wellFormedL_iff hD ih.2).mp ih.1, (hst.closed_iff hD).mp ih.2⟩

/-- **A pin along `L_φ`**, from a closed structurally well-formed type, in a context consuming
    nothing. -/
theorem Pin.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (φ : Lifetime → Lifetime)
    (h : Pin D Δ Γ Α m τ τ') (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (hC : Γ.consumed = ∅) :
    Pin D Δ Γ Α m (BCL φ τ) (BCL φ τ') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
      obtain ⟨X, hstep⟩ := hbc
      have hwb := Pin.end_wellFormedL_closed hD hab hw hc
      exact Relation.ReflTransGen.tail ih ⟨X, BC.ExtSubtype.layoutMapRec hD φ hstep hwb.1 hwb.2
        (by simp only [BC.ExtLftCtx.withExists, hC, Finset.inter_empty])⟩

/-- **A subtyping sequence along `L_φ`**, from a closed structurally well-formed type. -/
theorem subtypeSequence.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} (φ : Lifetime → Lifetime) :
    ∀ {τ : BC.Value} {τs : List BC.Value}, subtypeSequence D Δ Γ Α τ τs →
      τ.WellFormedL D Δ.toBC → τ.Closed →
      subtypeSequence D Δ Γ Α (BCL φ τ) (τs.map (BCL φ))
  | _, [], _, _, _ => trivial
  | _, _ :: _, ⟨hstep, hrest⟩, hw, hc =>
      ⟨BC.ExtSubtype.layoutMapRec hD φ hstep hw hc (BC.ExtLftCtx.disj_seal Γ),
        subtypeSequence.layoutMap hD φ hrest ((hstep.wellFormedL_iff hD hc).mp hw)
          ((hstep.closed_iff hD).mp hc)⟩

/-! ### LLBCα forgettability along `L_φ` -/

private theorem bc_wfc {Δ : BC.TyVarCtx} {τ : BC.Value} (h : τ.WellFormed D Δ) :
    τ.WellFormedL D Δ ∧ τ.Closed :=
  ⟨h.toL, BC.Value.WellFormed.closed τ h⟩

private theorem lftVar_ofOpt_closed (α : Option Lifetime) :
    BC.LftVar.ClosedIn [] (α >>= fun a => pure (BC.LftVar.free a)) := by
  cases α with
  | none => simp [BC.LftVar.ClosedIn]
  | some a => simp [BC.LftVar.ClosedIn]

private theorem latestFuture_wf {Δ : BC.TyVarCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture τ_f τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with h | h
  · rw [h]
    exact hf
  · exact hs _ h

private theorem mutLoan_wfc {Δ : BC.TyVarCtx} (α : Option Lifetime) {τ : BC.Value}
    (h : τ.WellFormed D Δ) :
    (BC.Value.mutLoan α τ).WellFormedL D Δ ∧ (BC.Value.mutLoan α τ).Closed := by
  refine ⟨BC.Value.WellFormedL.mutLoan_iff.mpr h.toL, ?_⟩
  simp only [BC.Value.Closed, BC.Value.ClosedIn]
  exact ⟨lftVar_ofOpt_closed α, BC.Value.WellFormed.closed τ h⟩

private theorem mutBorrow_wfc {Δ : BC.TyVarCtx} (α : Option Lifetime) {τ_p τ_c : BC.Value}
    (hp : τ_p.WellFormed D Δ) (hc : τ_c.WellFormed D Δ) (hpc : BC.Compat D τ_p τ_c) :
    (BC.Value.mutBorrow α τ_p τ_c).WellFormedL D Δ ∧ (BC.Value.mutBorrow α τ_p τ_c).Closed := by
  refine ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hpc, hp.toL, hc.toL⟩, ?_⟩
  simp only [BC.Value.Closed, BC.Value.ClosedIn]
  exact ⟨lftVar_ofOpt_closed α, BC.Value.WellFormed.closed _ hp,
    BC.Value.WellFormed.closed _ hc⟩

private theorem resBorrow_wfc {Δ : BC.TyVarCtx} (α β : Option Lifetime) {τ_p τ_f : BC.Value}
    (hp : τ_p.WellFormed D Δ) (hf : τ_f.WellFormed D Δ) (hpf : BC.Compat D τ_p τ_f) :
    (BC.Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ∧
      (BC.Value.resBorrow α τ_p β τ_f).Closed := by
  refine ⟨BC.Value.WellFormedL.resBorrow_iff.mpr ⟨hpf, hp.toL, hf.toL⟩, ?_⟩
  simp only [BC.Value.Closed, BC.Value.ClosedIn]
  exact ⟨lftVar_ofOpt_closed α, BC.Value.WellFormed.closed _ hp, lftVar_ofOpt_closed β,
    BC.Value.WellFormed.closed _ hf⟩

/-- **`chain_forget` along `L_φ`**, from a closed structurally well-formed type, in a context
    whose bindable lifetimes are not consumed. -/
theorem chainForget.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} (φ : Lifetime → Lifetime) (h : chainForget D Δ Γ μ Α U inside τ)
    (hwc : τ.WellFormedL D Δ.toBC ∧ τ.Closed) (hX : Γ.exists ∩ Γ.consumed = ∅) :
    chainForget D Δ Γ μ Α U inside (BCL φ τ) := by
  obtain ⟨Y₁, X, τ', hle, hdisj, hchain, hforget⟩ := h
  have hY : ∀ γ, (Y₁ : LftMultiset).count γ ≠ 0 → γ ∉ Γ.consumed := by
    intro γ hγ hγC
    have hmem : γ ∈ (Y₁ + X.val).toFinset := by
      rw [Multiset.mem_toFinset]
      exact Multiset.mem_add.mpr (Or.inl (Multiset.count_ne_zero.mp hγ))
    exact Finset.notMem_empty γ (hdisj ▸ Finset.mem_inter.mpr ⟨hmem, hγC⟩)
  have hXc : X ∩ Γ.consumed = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
    obtain ⟨hγX, hγC⟩ := Finset.mem_inter.mp hγ
    have hmem : γ ∈ (Y₁ + X.val).toFinset := by
      rw [Multiset.mem_toFinset]
      exact Multiset.mem_add.mpr (Or.inr hγX)
    exact Finset.notMem_empty γ (hdisj ▸ Finset.mem_inter.mpr ⟨hmem, hγC⟩)
  obtain ⟨hw', hc'⟩ := hchain.end_wellFormedL_closed hD hwc.1 hwc.2
  exact ⟨Y₁, X, BCL φ τ', hle, hdisj, hchain.layoutMap hD φ hwc.1 hwc.2 hX hY,
    BC.ExtForgettable.layoutMapRec hD φ hforget hw' hc'
      (BC.ExtLftCtx.disj_withExists_union hX hXc)⟩

/-- **LLBCα forgettability along `L_φ`**, for a well-formed value, in a context whose bindable
    lifetimes are not consumed. -/
theorem ForgettableU.layoutMap {Γ₀ : LftCtx} (φ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} {v : Value} (h : ForgettableU D Δ Γ μ Α Y U inside v) :
    D.WellFormed → ∀ {Α₀ : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ₀ Α₀ ad →
      Γ.exists ∩ Γ.consumed = ∅ → ForgettableU D Δ Γ μ Α Y U inside (v.layoutMap φ) := by
  induction h with
  | @var Γ μ Α Y U inside v v_inner name hv htv =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .var rfl htv
  | @lit Γ μ Α Y U inside v q lv hv =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .lit rfl
  | @deadMutBorrow Γ μ Α Y U inside v β τ_p_0 τ_p τ_c_0 τ_c ηs hv hβ =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .deadMutBorrow rfl hβ
  | @mutLoan Γ μ Α Y U inside v vis ℓ β₀ β τ_f τ_seq hv hcf =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_f, hwf_s⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf
        (mutLoan_wfc (some β) (latestFuture_wf hwf_f hwf_s)) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      exact .mutLoan rfl h'
  | @cyclicMutLoan Γ μ Α Y U inside v vis ℓ Α_c β τ_f τ_seq hv hcf =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_f, hwf_s⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf
        (mutLoan_wfc β (latestFuture_wf hwf_f hwf_s)) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      exact .cyclicMutLoan rfl h'
  | @cyclicMutBorrow Γ μ Α Y U inside v v_c ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c Y₁ hv hY₁ hY₁c
      hchain hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, -, hwf_τc, -⟩ := hwf
      have hYc : ∀ γ, (Y₁ : LftMultiset).count γ ≠ 0 → γ ∉ Γ.consumed := fun γ hγ hγC =>
        Finset.notMem_empty γ (hY₁c ▸ Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hγ), hγC⟩)
      simp only [Value.layoutMap]
      exact .cyclicMutBorrow rfl hY₁ hY₁c
        (hchain.layoutMap hD φ (bc_wfc hwf_τc).1 (bc_wfc hwf_τc).2 hX hYc)
        (ih hD hwf_c hX)
  | @virtualMutLoan Γ μ Α Y U inside v v_inner β₀ β τ_f τ_seq hv hcf hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨hwf_v, -, -, -, -, hwf_f, hwf_s⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf
        (mutLoan_wfc (some β) (latestFuture_wf hwf_f hwf_s)) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      exact .virtualMutLoan rfl h' (ih hD hwf_v hX)
  | @fakeMutLoan Γ μ Α Y U inside v v_inner β hv hor hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .fakeMutLoan rfl hor (ih hD hwf hX)
  | @shrLoan Γ μ Α Y U inside v v_inner vis ℓ β hv hcond hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .shrLoan rfl hcond (ih hD hwf.2 hX)
  | @shrBorrow Γ μ Α Y U inside v ℓ β₀ τ₀ β τ hv =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .shrBorrow rfl
  | @deadShrBorrow Γ μ Α Y U inside v β τ₀ τ hv =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .deadShrBorrow rfl
  | @resBorrow Γ μ Α Y U inside res v ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hv h₁ h₂ =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, -, -, hcomp, -, hwf_p, hwf_f, hwf_s⟩ := hwf
      have hlat := latestFuture_wf hwf_p hwf_s
      simp only [Value.layoutMap]
      refine .resBorrow rfl (fun hres => ?_) (fun hres => ?_)
      · have h' := chainForget.layoutMap hD φ (h₁ hres)
          (resBorrow_wfc (some α) β hlat hwf_f hcomp) hX
        simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
        exact h'
      · have h' := chainForget.layoutMap hD φ (h₂ hres)
          (mutBorrow_wfc β hwf_f hlat hcomp.symm) hX
        simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
        exact h'
  | @activatedResBorrow Γ μ Α Y U inside v v_b α β τ_p τ_f hv hcf hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨hwf_rb, hwf_b, -⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf (bc_wfc hwf_rb) hX
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .activatedResBorrow rfl h' (ih hD hwf_b hX)
  | @cyclicResBorrow Γ μ Α Y U inside v ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs hv hcf =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hcomp, -, -, hwf_f, hwf_p, hwf_s⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf
        (mutBorrow_wfc β hwf_f (latestFuture_wf hwf_p hwf_s) hcomp) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      exact .cyclicResBorrow rfl h'
  | @resLoan Γ μ Α Y U inside v v_c res vis ℓ α₀ β₀ α β τ_p τ_f τs Y₁ hv hY₁ hY₁c hchain
      hnf hf hcf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, -, -, -, -, -, -, hwf_f, hwf_s⟩ := hwf
      have hYc : ∀ γ, (Y₁ : LftMultiset).count γ ≠ 0 → γ ∉ (Γ.kill α).consumed :=
        fun γ hγ hγC => Finset.notMem_empty γ (hY₁c ▸ Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hγ), hγC⟩)
      have hwc := Value.WellFormed.toBC_wf hD hwf_c
      have hch := hchain.layoutMap hD φ (bc_wfc hwc).1 (bc_wfc hwc).2
        (BC.ExtLftCtx.disj_kill hX α) hYc
      rw [← Value.toBC_layoutMap] at hch
      have h' := chainForget.layoutMap hD φ hcf
        (mutLoan_wfc β (latestFuture_wf hwf_f hwf_s)) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      refine .resLoan rfl hY₁ hY₁c hch ?_ (ih hD hwf_c hX) h'
      unfold BC.ExtLftCtx.NoForbidden at hnf ⊢
      rw [Value.toBC_layoutMap, BCValue.lifetimes_layoutMap]
      exact hnf
  | @activatedResLoan Γ μ Α Y U inside v v_l α β τ_p τ_c τ_f ηs hv hα hcf hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwf_rl, hwf_l, -⟩ := hwf
      obtain ⟨-, hwL⟩ := BC.Value.WellFormed.iff_closed_L.mp hwf_rl
      have hcl := BC.Value.WellFormed.closed _ hwf_rl
      rw [BC.Value.WellFormedL.resLoan_iff] at hwL
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
      have hwf_f : τ_f.WellFormed D Δ.toBC :=
        BC.Value.WellFormed.iff_closed_L.mpr ⟨hcl.2.2.2.2, hwL.2.2.2.2⟩
      have h' := chainForget.layoutMap hD φ hcf (mutLoan_wfc β hwf_f) hX
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .activatedResLoan rfl hα h' (ih hD hwf_l hX)
  | @ghost Γ μ Α Y U inside v v₀ ηs hv hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .ghost rfl (ih hD hwf hX)
  | @cyclicResLoan Γ μ Α Y U inside v v_c vis ℓ Α_c β₀ β τ_f τs hv hcf =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, -, -, hwf_f, hwf_s⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf
        (mutLoan_wfc (some β) (latestFuture_wf hwf_f hwf_s)) hX
      simp only [BCValue.layoutMap, ← latestFuture_layoutMap] at h'
      simp only [Value.layoutMap]
      exact .cyclicResLoan rfl h'
  | @box Γ μ Α Y U inside v v_inner hv hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .box rfl (ih hD hwf hX)
  | @bot Γ μ Α Y U inside v v_inner τ hv =>
      intro _ _ _ _ _
      subst hv
      cases v_inner with
      | none =>
          simp only [Value.layoutMap]
          exact .bot rfl
      | some w =>
          simp only [Value.layoutMap]
          exact .bot rfl
  | @fnPtr Γ μ Α Y U inside v f τs τ_fn τ_fn_0 hv =>
      intro _ _ _ _ _
      subst hv
      simp only [Value.layoutMap]
      exact .fnPtr rfl
  | @tuple Γ μ Α Y U inside v vs Ys Us hv hlenY hY hhid hlenU hU hUY hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      refine .tuple rfl (by simpa using hlenY) hY (fun i hi hi' => ?_) (by simpa using hlenU) hU
        hUY (fun i hi hi' hi'' => ?_)
      · simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact hhid i (by simpa using hi) hi'
      · have hi₀ : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact ih i hi₀ hi' hi'' hD (hwf.get i hi₀) hX
  | @mutBorrow Γ μ Α Y U inside v v_c ℓ β₀ β τ_p_0 τ_p Y₁ hv hY₁ hY₁c hchain hnf hf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, -⟩ := hwf
      have hYc : ∀ γ, (Y₁ : LftMultiset).count γ ≠ 0 → γ ∉ (Γ.kill β).consumed :=
        fun γ hγ hγC => Finset.notMem_empty γ (hY₁c ▸ Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hγ), hγC⟩)
      have hwc := Value.WellFormed.toBC_wf hD hwf_c
      have hch := hchain.layoutMap hD φ (bc_wfc hwc).1 (bc_wfc hwc).2
        (BC.ExtLftCtx.disj_kill hX β) hYc
      rw [← Value.toBC_layoutMap] at hch
      simp only [Value.layoutMap]
      refine .mutBorrow rfl hY₁ hY₁c hch ?_ (ih hD hwf_c hX)
      unfold BC.ExtLftCtx.NoForbidden at hnf ⊢
      rw [Value.toBC_layoutMap, BCValue.lifetimes_layoutMap]
      exact hnf
  | @adt Γ μ Α Y U inside v T T_d n cons αs? τs vs ηs Γ' Ys Us hv hd hcons hlenτ hn hlenvs
      hcf hΓ' hlenY hlenU htrue hfalse hUY hf ih =>
      intro hD _ _ hwf hX
      subst hv hΓ'
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwf_vs, hwf_τs⟩ := hwf
      simp only [Value.layoutMap]
      refine .adt rfl hd hcons ?_ hn (by simpa using hlenvs) (fun hc => ?_) rfl
        (by simpa using hlenY) (by simpa using hlenU) (fun hc => ?_) (fun hc k hk hk' => ?_)
        hUY (fun k hk hk' hk'' => ?_)
      · cases cons with
        | false => simpa using hlenτ
        | true => simpa using hlenτ
      · subst hc
        obtain ⟨αs, hαs, hlenα, hcf'⟩ := hcf rfl
        refine ⟨αs, hαs, hlenα, ?_⟩
        have hwfc : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC ∧
            (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed := by
          refine ⟨BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hlenα, hlenτ⟩,
            fun τ hτ => (hwf_τs τ hτ).toL⟩, ?_⟩
          simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff]
          refine ⟨fun a ha => ?_, fun τ hτ => BC.Value.WellFormed.closed τ (hwf_τs τ hτ)⟩
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
          cases b with
          | none => simp [BC.LftVar.ofOpt, BC.LftVar.ClosedIn]
          | some c => simp [BC.LftVar.ofOpt, BC.LftVar.ClosedIn]
        have h' := chainForget.layoutMap hD φ hcf' hwfc hX
        simp only [BCValue.layoutMap] at h'
        simpa using h'
      · obtain ⟨h₁, h₂, h₃⟩ := htrue hc
        refine ⟨h₁, h₂, fun k hk hk' => ?_⟩
        simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact h₃ k (by simpa using hk) hk'
      · simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact hfalse hc k (by simpa using hk) hk'
      · have hk₀ : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        refine ih k hk₀ hk' hk'' hD (hwf_vs.get k hk₀) ?_
        have hX' := BC.ExtLftCtx.disj_extendC hX (BC.LftOptConstraint.leEach μ ηs)
        cases cons with
        | false =>
            simp only [BC.ExtLftCtx.withConsumed, Bool.false_eq_true, ↓reduceIte,
              Finset.inter_empty]
        | true =>
            simpa only [BC.ExtLftCtx.withConsumed, ↓reduceIte] using hX'
  | @ifThenElse Γ μ Α Y U inside source v s b τ_i_0 τ hv hf hcf ih =>
      intro hD _ _ hwf hX
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨hwf_v, hwf_τ, -⟩ := hwf
      have h' := chainForget.layoutMap hD φ hcf (bc_wfc hwf_τ) hX
      simp only [Value.layoutMap]
      exact .ifThenElse rfl (ih hD hwf_v hX) h'

/-- The well-formedness conjuncts of the simulation invariant along `L_φ`. -/
theorem Env.WellFormed.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormed D Δ Γ Ω) :
    Env.WellFormed D Δ Γ (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): every BC and LLBCα judgement stored by `Env.WellFormed` along `L_φ`, `Γ`
  -- fixed (`Value.WellFormed`, `HasType`, `SharedSubtypeVT.UpToSat`, `relatedMutb`, the
  -- sealed `ExtSubtype` facts of the reserved and cyclic pairs, `Compat`). The pairing,
  -- unicity and symbolic conjuncts transfer through `EnvRead.layoutMap(_inv)` and the
  -- inversion lemmas `Value.layoutMap_eq_*`. Sealed `ext(Γ)` facts: `τ` and `L_φ(τ)` are
  -- layout-equivalent for closed well-formed `τ` (as `Value.layoutEquivalent_mapOptLifetimes`,
  -- with `BCValue.layoutMap_openLft` / `BCValue.layoutMap_congr` for function pointers), so
  -- ExtSubtype-Trans with `ExtSubtype.of_layout` re-derives them; the LLBCα judgements need a
  -- congruence induction (the chains of HasType-Tail bind lifetimes, so not every BC premise
  -- is sealed). Avoid the proof cases of the rules under change (shared variance premise of
  -- ExtSubtype-Shared-Adt-Struct-View / Eval-Match-Adt, SharedSubtype-Lower,
  -- InstExists-Reveal).
  sorry

theorem Env.WellFormedAndLive.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.layoutMap φ) :=
  { toWellFormed := h.toWellFormed.layoutMap φ hφ
    allLive := Env.AllValidLifetimes.layoutMap φ h.toWellFormed h.allLive }

/-- The anonymous bindings stay droppable along `L_φ`. The bindings are well formed (the
    forgettability of a value is transported along its stored types, which `L_φ` renames). -/
theorem Env.AnonDroppable.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hwf : Env.WellFormed D Δ Γ Ω)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ (Ω.layoutMap φ) := by
  intro b v hmem hb
  rw [Env.bindings_layoutMap] at hmem
  obtain ⟨⟨b₀, v₀⟩, hmem₀, he⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hf := h hmem₀ hb
  unfold Forgettable₀ Forgettable at hf ⊢
  rw [Value.hiddenOf_layoutMap]
  exact ForgettableU.layoutMap φ hf hwf.declsWf (hwf.bindingsWf _ hmem₀)
    (by simp [BC.ExtLftCtx.ext])

/-- **The simulation invariant ignores the lifetimes of the layout annotations**: renaming them
    (`L_φ`) in a fixed lifetime context keeps it. Layout annotations are not validated, are
    compared with each other only by equality (both renamed by `L_φ`), and with non-layout
    types only up to compatibility (`Compat`, which only depends on the shapes), except in
    ExtSubtype-Shared-Adt-Struct-View (`adt(T, α⃗, τ⃗) ≤ cons(T, 0, τ⃗, τ⃗_f)`). `φ` has finite
    support, so that fresh lifetimes of a derivation (ExtSubtype-FnPtr) can be re-picked outside
    it. -/
theorem Env.SimInvariant.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) :=
  hinv.layoutMap_of_core φ
    ⟨Env.WellFormedAndLive.layoutMap φ hφ hinv.core.wellFormedAndLive,
      Env.AnonDroppable.layoutMap φ hinv.core.wellFormedAndLive.toWellFormed
        hinv.core.anonDroppable,
      Env.OuterFramesFrozen.layoutMap φ
        (fun p hp => (hinv.core.wellFormedAndLive.bindingsWf p
          (Env.mem_bindings_of_mem_outFrames hp)).unfoldedArgsFree
            hinv.core.wellFormedAndLive.declsWf)
        hinv.core.outerFrozen⟩

end BorrowCheck.LLBCA

end
