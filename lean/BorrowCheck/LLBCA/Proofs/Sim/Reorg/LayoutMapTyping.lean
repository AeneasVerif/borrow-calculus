module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapShared

@[expose] public section

/-! # Typing judgements along a layout map

The BC and LLBCα judgements stored by the simulation invariant, along `L_φ` in a fixed
lifetime context. Extended subtyping and forgettability are transported between the images of
closed structurally well-formed types (`ExtSubtype.layoutMapRec`, LayoutMapExt.lean; ill-formed
endpoints are a counterexample, `reports/exadt-par-w2.md`, Session 24); chains and pins are
transported step by step (extended subtyping preserves closedness and structural
well-formedness), LLBCα forgettability and positional typing by congruence inductions along the
well-formedness of the value, which provides the well-formedness of every stored type. -/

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

/-- **A pin along `L_φ`** over `ext(Γ₀)`, from a closed structurally well-formed type: the
    aliases are first renamed away from the images, then each step is mapped. -/
theorem Pin.layoutMap (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (φ : Lifetime → Lifetime)
    (h : Pin D Δ (.ext Γ₀) ∅ m τ τ') (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    Pin D Δ (.ext Γ₀) ∅ m (BCL φ τ) (BCL φ τ') := by
  obtain ⟨fs, κs, hA, hS, hc'⟩ :=
    Pin.rename_away h ((BCL φ τ).allLifetimes ∪ (BCL φ τ').allLifetimes)
  refine Pin.intro ⟨hA.1, hA.2.1, fun f hf hm => ?_, hA.2.2.2⟩ ?_
  · have h1 := hA.2.2.1 f hf
    have h2 := hS f hf
    simp only [Finset.mem_union, not_or] at h1 h2 hm
    rcases hm with (hm | hm) | hm
    · exact h1.1.1 hm
    · exact h2.1 hm
    · exact h2.2 hm
  · have key : ∀ c, Relation.ReflTransGen
        (Pin.Step D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅ m) τ c →
        (c.WellFormedL D Δ.toBC ∧ c.Closed) ∧ Relation.ReflTransGen
          (Pin.Step D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅ m) (BCL φ τ) (BCL φ c) := by
      intro c hcc
      induction hcc with
      | refl => exact ⟨⟨hw, hc⟩, .refl⟩
      | tail _ hbc ih =>
        obtain ⟨X, m', hm', hstep⟩ := hbc
        exact ⟨⟨(hstep.wellFormedL_iff hD ih.1.2).mp ih.1.1, (hstep.closed_iff hD).mp ih.1.2⟩,
          ih.2.tail ⟨X, m', hm', BC.ExtSubtype.layoutMapRec hD φ hstep ih.1.1 ih.1.2
            (by simp [BC.ExtLftCtx.withExists, Pin.aliasCtx_consumed, BC.ExtLftCtx.ext])⟩⟩
    exact (key τ' hc').2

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
      refine .cyclicMutBorrow rfl hY₁ hY₁c
        (hchain.layoutMap hD φ (bc_wfc hwf_τc).1 (bc_wfc hwf_τc).2 hX hYc) ?_
      rw [Value.hiddenOf_layoutMap]
      exact ih hD hwf_c hX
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
  | @adt Γ μ Α Y U inside v T T_d n cons αs? τs vs ηs γs Γ' Ys Us hv hd hcons hlenτ hn hlenvs
      hcf hnil hγ hγcs hΓ' hlenY hlenU htrue hfalse hUY hf ih =>
      intro hD _ _ hwf hX
      subst hv hΓ'
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwf_vs, hwf_τs⟩ := hwf
      simp only [Value.layoutMap]
      refine .adt rfl hd hcons ?_ hn (by simpa using hlenvs) (fun hc => ?_) hnil hγ hγcs rfl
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
        have hX' := BC.ExtLftCtx.disj_extendC hX
          (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)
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

/-! ### Positional typing along `L_φ` -/

theorem Value.own_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).own = v.own := by
  cases v with
  | adt T n cons αs? τs vs ηs =>
      cases cons with
      | false => simp only [Value.layoutMap, Value.own]
      | true => simp only [Value.layoutMap, Value.own]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c =>
      simp only [Value.layoutMap, Value.own, Value.hiddenOf_layoutMap]
  | bot inner τ =>
      cases inner with
      | none => simp only [Value.layoutMap, Value.own]
      | some w => simp only [Value.layoutMap, Value.own]
  | _ => simp only [Value.layoutMap, Value.own]

/-- The start of a chain to a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Chain.start_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : Chain D Δ Γ Y Α m τ τ') (hw : τ'.WellFormedL D Δ.toBC) (hc : τ'.Closed) :
    τ.WellFormedL D Δ.toBC ∧ τ.Closed := by
  obtain ⟨n, τs, Xs, h0, hlast, -, hsteps⟩ := h
  subst h0 hlast
  have key : ∀ k (hk : k ≤ n), (τs ⟨n - k, by omega⟩).WellFormedL D Δ.toBC ∧
      (τs ⟨n - k, by omega⟩).Closed := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨hw, hc⟩
    | succ k ih =>
        intro hk
        obtain ⟨hwk, hck⟩ := ih (by omega)
        have hstep := hsteps ⟨n - (k + 1), by omega⟩
        have e₁ : (⟨n - (k + 1), by omega⟩ : Fin n).castSucc =
            (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) := rfl
        have e₂ : (⟨n - (k + 1), by omega⟩ : Fin n).succ = (⟨n - k, by omega⟩ : Fin (n + 1)) :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [e₁, e₂] at hstep
        have hcs := (hstep.closed_iff hD).mpr hck
        exact ⟨(hstep.wellFormedL_iff hD hcs).mpr hwk, hcs⟩
  have := key n le_rfl
  simp only [Nat.sub_self] at this
  exact this

/-- `L_φ` keeps the list held by a dead mutable borrow or an activated reserved loan. -/
private theorem Value.Bindable.layoutMap (φ : Lifetime → Lifetime) {v : Value}
    {ηs : List Lifetime} (h : v.Bindable ηs) : (v.layoutMap φ).Bindable ηs := by
  cases h with
  | deadMutBorrow hv =>
    subst hv
    exact .deadMutBorrow (by simp only [Value.layoutMap]; rfl)
  | activatedResLoan hv =>
    subst hv
    exact .activatedResLoan (by simp only [Value.layoutMap]; rfl)

/-- **Positional typing along `L_φ`**: a well-formed value typed at a closed structurally
    well-formed type, in a context binding nothing, has its image typed at the image of the
    type. HasType-Fold: each field, typed at the image of its field type, steps to the field
    type of the mapped type arguments, which is layout equivalent to it
    (`TypeDecl.fieldTypes_layoutEquivalent_of_args`, `ExtSubtype.of_layout`). -/
theorem HasTypeY.layoutMap {Γ₀ : LftCtx} (φ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    D.WellFormed → ∀ {Α₀ : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ₀ Α₀ ad →
      τ.WellFormedL D Δ.toBC → τ.Closed → Γ.exists = ∅ →
      HasTypeY D Δ Γ Α Y U (v.layoutMap φ) (BCL φ τ) := by
  induction h with
  | @exact Γ Α Y U v target ht hhid hnf =>
      intro _ _ _ _ _ _ _
      subst ht
      refine .exact (Value.toBC_layoutMap φ v).symm ?_ ?_
      · rw [Value.hiddenOf_layoutMap, Value.own_layoutMap]
        exact hhid
      · unfold BC.ExtLftCtx.NoForbidden at hnf ⊢
        rw [Value.toBC_layoutMap, BCValue.lifetimes_layoutMap]
        exact hnf
  | @tail Γ Α Y U Y₁ U₁ Y₂ v τ τ' h hchain hY hU hUY hbind hYc hnf ih =>
      intro hD _ _ hwf hw hc hE
      obtain ⟨hwτ, hcτ⟩ := hchain.start_wellFormedL_closed hD hw hc
      have hYc' : ∀ γ, (Y₂ : LftMultiset).count γ ≠ 0 → γ ∉ Γ.consumed := fun γ hγ hγC =>
        Finset.notMem_empty γ (hYc ▸ Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hγ), hγC⟩)
      refine .tail (ih hD hwf hwτ hcτ hE)
        (hchain.layoutMap hD φ hwτ hcτ (by rw [hE]; exact Finset.empty_inter _) hYc')
        hY hU hUY (fun hne => ?_) hYc ?_
      · obtain ⟨ηs, hb, hle⟩ := hbind hne
        exact ⟨ηs, hb.layoutMap φ, hle⟩
      unfold BC.ExtLftCtx.NoForbidden at hnf ⊢
      rw [BCValue.lifetimes_layoutMap]
      exact hnf
  | @tuple Γ Α Y U source target vs τs Ys Us hs ht hlen hlenY hYs hhid hlenU hUs hUY hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      simp only [BC.Value.WellFormedL.tuple_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      refine .tuple rfl rfl (by simpa using hlen) (by simpa using hlenY) hYs
        (fun i hi hi' => ?_) (by simpa using hlenU) hUs hUY (fun i hi hi' hi'' hi''' => ?_)
      · simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact hhid i (by simpa using hi) hi'
      · have hi₀ : i < vs.length := by simpa using hi
        have hi₁ : i < τs.length := by simpa using hi'
        simp only [List.getElem_map]
        exact ih i hi₀ hi₁ hi'' hi''' hD (hwf.get i hi₀) (hw _ (List.getElem_mem hi₁))
          (hc _ (List.getElem_mem hi₁)) hE
  | @cons Γ Α Y U source target T n αs? τs υs ηs τs' Ys Us hs ht hlen hlenY hYs hhid hlenU
      hUs hUY hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwf_υs, -⟩ := hwf
      simp only [BC.Value.WellFormedL.cons_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [Value.layoutMap, BCValue.layoutMap, ↓reduceIte]
      refine .cons rfl rfl (by simpa using hlen) (by simpa using hlenY) hYs
        (fun k hk hk' => ?_) (by simpa using hlenU) hUs hUY (fun k hk hk' hk'' hk''' => ?_)
      · simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact hhid k (by simpa using hk) hk'
      · have hk₀ : k < υs.length := by simpa using hk
        have hk₁ : k < τs'.length := by simpa using hk'
        simp only [List.getElem_map]
        exact ih k hk₀ hk₁ hk'' hk''' hD (hwf_υs.get k hk₀) (hw.2.2 _ (List.getElem_mem hk₁))
          (hc.2 _ (List.getElem_mem hk₁)) hE
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs hdisjU hall ih =>
      intro hD _ _ hwf hw hc hE
      subst hsrc htgt hσ
      have hwT := hw
      obtain ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwτ'⟩ := BC.Value.WellFormedL.adt_iff.mp hw
      obtain rfl := hd.unique hd'
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwf_υs, -⟩ := hwf
      have hcτ' : ∀ τ ∈ τs', τ.Closed := hc.2
      have hwτ'm : ∀ τ ∈ τs'.map (BCL φ), τ.WellFormedL D Δ.toBC := by
        intro τ hτ
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact BC.wfL_lm' φ hD (hwτ' σ hσ) (hcτ' σ hσ)
      have hcτ'm : ∀ τ ∈ τs'.map (BCL φ), τ.Closed := by
        intro τ hτ
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact BCValue.closed_layoutMap φ (hcτ' σ hσ)
      have hwT₁ : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) (τs'.map (BCL φ))).WellFormedL
          D Δ.toBC :=
        BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, hlenα', by simpa using hlenτ'⟩, hwτ'm⟩
      simp only [Value.layoutMap, BCValue.layoutMap, ↓reduceIte]
      refine .fold rfl rfl hd hn hlenα (by simpa using hlenτ) (fun j hj => ?_) hlenη hnodup hcs
        hnfα (fun j hj => ?_) ?_ rfl (by simpa using hlenυ) (by simpa using hlenY) hsum
        (fun k hk hk' => ?_) (by simpa using hlenU) hsumU hUs hdisjU
        (fun k hk hk' hk'' hk''' => ?_)
      · have hj' : j < τs'.length := by simpa [hlenτ] using hj
        have hwj := hwτ' _ (List.getElem_mem hj')
        have hcj := hcτ' _ (List.getElem_mem hj')
        simp only [List.getElem_map]
        exact ((hcompat j (by simpa using hj)).substLifetimes φ).trans
          ((BC.Compat.self_substLifetimes φ hD hwj hcj).symm.trans
            (BC.Compat.self_layoutMap φ hD hwj hcj))
      · simp only [List.getElem_map]
        exact (hnfτ j (by simpa using hj)).layoutMap φ
      · have hu : ∀ l : List BC.Value, tyLftsUnion (l.map (BCL φ)) = tyLftsUnion l := by
          intro l
          induction l with
          | nil => rfl
          | cons σ σs ihσ =>
            simp only [tyLftsUnion, List.map_cons, List.foldr_cons] at ihσ ⊢
            rw [BCValue.lifetimes_layoutMap, ihσ]
        rw [hu]
        exact hηd
      · simp only [List.getElem_map, Value.hiddenOf_layoutMap]
        exact hfund k (by simpa using hk) hk'
      · have hk₀ : k < υs.length := by simpa using hk
        have hkf : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
          simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk' ⊢
          exact hk'
        have hwk := BC.TypeDecl.fieldTypes_wellFormedL (n := n) (γs := ηs.map some) hD hd hwT k
          hkf (BC.Values.LC_iff.mpr hc.2)
        have hck := BC.TypeDecl.fieldTypes_getElem_closed hD hd (BC.Values.LC_iff.mpr hc.2) k hkf
        have hwk₁ := BC.TypeDecl.fieldTypes_wellFormedL (n := n) (γs := ηs.map some) hD hd hwT₁ k
          hk' (BC.Values.LC_iff.mpr hcτ'm)
        have hck₁ := BC.TypeDecl.fieldTypes_getElem_closed hD hd (BC.Values.LC_iff.mpr hcτ'm) k
          hk'
        have hres := ih k hk₀ hkf hk'' hk''' hD (hwf_υs.get k hk₀) hwk hck hE
        have hnfk := (hall k hk₀ hkf hk'' hk''').noForbidden_target
        have hl : BC.Value.LayoutEquivalent D (BCL φ (T_d.fieldTypes n αs' τs' (ηs.map some))[k])
            (T_d.fieldTypes n αs' (τs'.map (BCL φ)) (ηs.map some))[k] :=
          (BCValue.layoutEquivalent_layoutMap hD _ φ hwk hck).symm.trans
            (TypeDecl.fieldTypes_layoutEquivalent_of_args hD hd n αs' (ηs.map some) hlenτ'
              (by simpa using hlenτ') hwτ' hcτ' hwτ'm hcτ'm (fun i hi hi' => by
                simp only [List.getElem_map]
                exact BCValue.layoutEquivalent_layoutMap hD _ φ (hwτ' _ (List.getElem_mem hi))
                  (hcτ' _ (List.getElem_mem hi))) k hkf hk')
        have hnfb : (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)).NoForbidden
            (T_d.fieldTypes n αs' (τs'.map (BCL φ)) (ηs.map some))[k] :=
          hnfk.of_subset fun _ hx => BC.TypeDecl.fieldTypes_lifetimes_mono rfl
            (fun _ _ _ => Or.inl rfl)
            ⟨by simp, fun j _ _ => by
              simp only [List.getElem_map, BCValue.lifetimes_layoutMap]
              exact subset_rfl⟩
            k hk' hkf hx
        have hstep := (BC.ExtSubtype.of_layout hD hl (BCValue.closed_layoutMap φ hck) hck₁
          (BC.wfL_lm' φ hD hwk hck) hwk₁
          (Γ := Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us k).toFinset)) Α .regular hE
          (hnfk.layoutMap φ) hnfb).1
        simp only [List.getElem_map]
        exact .tail (Y₂ := 0) hres (Chain.of_ext hstep) (by simp) (by simp) (hUs k hk''' hk'')
          (by simp) (by simp) hnfb
  | @cyclicMutBorrow Γ Α Y U Y₂ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hs ht
      hge hnf hsub hnfp hnfp' hY₂ hY₂U hcs hdisj hch hnfc_c hnfc _ ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, -, hwf_τc, -⟩ := hwf
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      have hYc' : ∀ γ, (Y₂ : LftMultiset).count γ ≠ 0 → γ ∉ Γ.consumed := fun γ hγ hγC =>
        Finset.notMem_empty γ (hcs ▸ Finset.mem_inter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_ne_zero.mp hγ), hγC⟩)
      simp only [Value.layoutMap, BCValue.layoutMap]
      refine .cyclicMutBorrow rfl rfl hge hnf
        (BC.ExtSubtype.layoutMapRec hD φ hsub hw.2.1 hc.2.1 (BC.ExtLftCtx.disj_seal Γ))
        (hnfp.layoutMap φ) (hnfp'.layoutMap φ) (by rw [Value.hiddenOf_layoutMap]; exact hY₂)
        hY₂U hcs ?_
        (hch.layoutMap hD φ hwf_τc.toL (BC.Value.WellFormed.closed _ hwf_τc)
          (by rw [hE]; exact Finset.empty_inter _) hYc')
        (hnfc_c.layoutMap φ) (hnfc.layoutMap φ) ?_
      · rw [BCValue.lifetimes_layoutMap, BCValue.lifetimes_layoutMap]
        exact hdisj
      · rw [Value.hiddenOf_layoutMap]
        exact ih hD hwf_c hw.2.2 hc.2.2 rfl
  | @mutBorrow Γ Α Y U Y_c U_c source target ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c hs ht hge hnf
      hsub hnfp hnfp' hYc hUc hUY hdisj hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, hwf_p⟩ := hwf
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      refine .mutBorrow rfl rfl hge hnf
        (BC.ExtSubtype.layoutMapRec hD φ hsub hw.2.1 hc.2.1 (BC.ExtLftCtx.disj_seal Γ))
        (hnfp.layoutMap φ) (hnfp'.layoutMap φ) hYc hUc hUY ?_
        (ih hD hwf_c hw.2.2 hc.2.2 hE)
      rw [BCValue.lifetimes_layoutMap, BCValue.lifetimes_layoutMap]
      exact hdisj
  | @resLoan Γ Α Y U Y_c U_c source target ℓ α₀ β₀ α α' β β' vis τ_p τ'_p τ'_c τ_f τ'_f τ_s
      v_c hs ht hge hle hnf hsubp hsubf hnfp hnfp' hnfl hnff hYc hUc hUY hdisj hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwf_c, -, -, -, -, -, -, hwf_f, hwf_s⟩ := hwf
      have hlat := latestFuture_wf hwf_f hwf_s
      simp only [BC.Value.WellFormedL.resLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      have hsubf' := BC.ExtSubtype.layoutMapRec hD φ hsubf (bc_wfc hlat).1 (bc_wfc hlat).2
        (BC.ExtLftCtx.disj_seal Γ)
      rw [← latestFuture_layoutMap] at hsubf'
      refine .resLoan rfl rfl hge hle hnf
        (BC.ExtSubtype.layoutMapRec hD φ hsubp hw.2.2.1 hc.2.1 (BC.ExtLftCtx.disj_seal Γ))
        hsubf' (hnfp.layoutMap φ) (hnfp'.layoutMap φ)
        (by rw [latestFuture_layoutMap]; exact hnfl.layoutMap φ) (hnff.layoutMap φ)
        hYc hUc hUY ?_ (ih hD hwf_c hw.2.2.2.1 hc.2.2.1 hE)
      rw [latestFuture_layoutMap, BCValue.lifetimes_layoutMap, BCValue.lifetimes_layoutMap,
        BCValue.lifetimes_layoutMap, BCValue.lifetimes_layoutMap]
      exact hdisj
  | @shrLoanHidden Γ Α Y U source v τ ℓ α hs hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .shrLoanHidden rfl (ih hD hwf.2 hw hc hE)
  | @ghost Γ Α Y U source v τ ηs hs hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs
      simp only [Value.WellFormed] at hwf
      simp only [Value.layoutMap]
      exact .ghost rfl (ih hD hwf hw hc hE)
  | @box Γ Α Y U source v target τ hs ht hf ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      simp only [BC.Value.WellFormedL.box_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      exact .box rfl rfl (ih hD hwf hw hc hE)
  | @bot Γ Α Y U Y₁ v target τ_b τ' X ht hle hYh hdisj hchain hforget hcomp hforgU hct hnf =>
      intro hD _ _ hwf hw hc hE
      subst ht
      simp only [BC.Value.WellFormedL.bot_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      have hX : Γ.exists ∩ Γ.consumed = ∅ := by rw [hE]; exact Finset.empty_inter _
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
      have hwv := Value.WellFormed.toBC_wf hD hwf
      obtain ⟨hwv', hcv'⟩ := bc_wfc hwv
      obtain ⟨hw', hc'⟩ := hchain.end_wellFormedL_closed hD hwv' hcv'
      have hch := hchain.layoutMap hD φ hwv' hcv' hX hY
      rw [← Value.toBC_layoutMap] at hch
      simp only [BCValue.layoutMap]
      have hf' := ForgettableU.layoutMap φ hforgU hD hwf (by simp [BC.ExtLftCtx.ext])
      rw [← Value.hiddenOf_layoutMap φ v] at hf'
      refine .bot rfl hle (by rw [Value.hiddenOf_layoutMap]; exact hYh) hdisj hch
        (BC.ExtForgettable.layoutMapRec hD φ hforget hw' hc'
          (BC.ExtLftCtx.disj_withExists_union hX hXc))
        ((BC.Compat.self_layoutMap φ hD hw' hc').symm.trans
          (hcomp.trans (BC.Compat.self_substLifetimes φ hD hw hc)))
        hf' ?_ ?_
      · unfold CompatType at hct ⊢
        rw [Value.toBC_layoutMap]
        exact (BC.Compat.self_layoutMap φ hD hwv' hcv').symm.trans
          (hct.trans (BC.Compat.self_substLifetimes φ hD hw hc))
      · unfold BC.ExtLftCtx.NoForbidden at hnf ⊢
        rw [Value.toBC_layoutMap, BCValue.lifetimes_layoutMap]
        exact hnf
  | @ifThenElseTrue Γ Α Y U Y_v U_v source v target τ_i_0 τ τ' s hs ht hY hU hUY hdisj hnf hf
      ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      refine .ifThenElseTrue rfl rfl hY hU hUY ?_ (hnf.layoutMap φ)
        (ih hD hwf.1 hw.2.1 hc.1 hE)
      rw [BCValue.lifetimes_layoutMap]
      exact hdisj
  | @ifThenElseFalse Γ Α Y U Y_v U_v source v target τ_i_0 τ τ' s hs ht hY hU hUY hdisj hnf hf
      ih =>
      intro hD _ _ hwf hw hc hE
      subst hs ht
      simp only [Value.WellFormed] at hwf
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      simp only [Value.layoutMap, BCValue.layoutMap]
      refine .ifThenElseFalse rfl rfl hY hU hUY ?_ (hnf.layoutMap φ)
        (ih hD hwf.1 hw.2.2 hc.2 hE)
      rw [BCValue.lifetimes_layoutMap]
      exact hdisj

/-- A typing in `ext(Γ)` is kept at every layout-equivalent closed structurally well-formed
    type, by one more chain step binding nothing (`ExtSubtype.of_layout`). -/
theorem HasTypeY.retype_layout (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {w : Value} {σ σ' : BC.Value}
    (h : HasTypeY D Δ (.ext Γ) Α Y U w σ) (hUY : U ≤ Y) (hl : BC.Value.LayoutEquivalent D σ σ')
    (hw : σ.WellFormedL D Δ.toBC) (hc : σ.Closed) (hw' : σ'.WellFormedL D Δ.toBC)
    (hc' : σ'.Closed) :
    HasTypeY D Δ (.ext Γ) Α Y U w σ' := by
  have hnf : ∀ τ : BC.Value, ((BC.ExtLftCtx.ext Γ).withExists
      ((BC.ExtLftCtx.ext Γ).exists ∪ ∅)).NoForbidden τ := fun τ => by
    simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext,
      BC.ExtLftCtx.withExists]
  have hstep := (BC.ExtSubtype.of_layout hD hl hc hc' hw hw' Α .regular
    (by simp [BC.ExtLftCtx.ext, BC.ExtLftCtx.withExists]) (hnf σ) (hnf σ')).1
  have hchain : Chain D Δ (.ext Γ) ((0 : Multiset Lifetime) : LftMultiset) Α .regular σ σ' := by
    refine ⟨1, ![σ, σ'], fun _ => ∅, rfl, rfl, fun γ => by simp, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact hstep
  refine .tail h hchain (by simp) (by simp) hUY (by simp) (by simp) ?_
  simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]

/-- **Typing along `L_φ`**, at the image of a closed well-formed type. -/
theorem HasType.layoutMap (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ)
    {Γ₀ : LftCtx} {Α₀ : BC.LftSet} {ad : Bool} (hwf : v.WellFormed D Δ Γ₀ Α₀ ad)
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) :
    HasType D Δ Γ Α (v.layoutMap φ) (BCL φ τ) := by
  unfold HasType at h ⊢
  rw [Value.hiddenOf_layoutMap]
  exact HasTypeY.layoutMap φ h hD hwf hw hc rfl

/-- **Typing along `L_φ`**, at every closed structurally well-formed type layout-equivalent to
    the image of the type. -/
theorem HasType.layoutMap_retype (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} {τ τ' : BC.Value} (h : HasType D Δ Γ Α v τ)
    {Γ₀ : LftCtx} {Α₀ : BC.LftSet} {ad : Bool} (hwf : v.WellFormed D Δ Γ₀ Α₀ ad)
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (hl : BC.Value.LayoutEquivalent D τ τ') (hw' : τ'.WellFormedL D Δ.toBC)
    (hc' : τ'.Closed) :
    HasType D Δ Γ Α (v.layoutMap φ) τ' :=
  HasTypeY.retype_layout hD (HasType.layoutMap hD φ h hwf hw hc) le_rfl
    ((BCValue.layoutEquivalent_layoutMap hD τ φ hw hc).symm.trans hl)
    (BC.wfL_lm' φ hD hw hc) (BCValue.closed_layoutMap φ hc) hw' hc'

/-- Compatibility of the images of compatible closed structurally well-formed types. -/
theorem BCValue.compat_layoutMap (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {Δ : BC.TyVarCtx} {τ τ' : BC.Value} (h : BC.Compat D τ τ')
    (hw : τ.WellFormedL D Δ) (hc : τ.Closed) (hw' : τ'.WellFormedL D Δ) (hc' : τ'.Closed) :
    BC.Compat D (BCL φ τ) (BCL φ τ') :=
  (BC.Compat.self_layoutMap φ hD hw hc).symm.trans
    (h.trans (BC.Compat.self_layoutMap φ hD hw' hc'))

/-! ### Value well-formedness along `L_φ` -/

/-- `L_φ` only changes the layout annotations, which the erasure forgets. -/
theorem BCValue.eraseLayout_layoutMap (φ : Lifetime → Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).eraseLayout = τ.eraseLayout := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => simp only [BCValue.layoutMap]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, ihp, ihc]
  | shrBorrow α τ ih => simp only [BCValue.layoutMap, BC.Value.eraseLayout, ih]
  | mutLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.eraseLayout, ih]
  | shrLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.eraseLayout, ih]
  | box τ ih => simp only [BCValue.layoutMap, BC.Value.eraseLayout, ih]
  | bot τ _ => simp only [BCValue.layoutMap, BC.Value.eraseLayout]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, ihp, ihf]
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ihυ)
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, List.map_map, ih]
      exact congrArg (fun x => BC.Value.fnPtr n C x τ.eraseLayout) (List.map_congr_left ihs)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValue.layoutMap, BC.Value.eraseLayout, ih₀, ih₁]

/-- Deep frozenness ignores the layout annotations, hence is kept by `L_φ`. -/
theorem BCValueAllFrozenDeep.layoutMap (φ : Lifetime → Lifetime) {Γ : BC.LftCtx}
    {τ : BC.Value} (h : BCValueAllFrozenDeep Γ τ) : BCValueAllFrozenDeep Γ (BCL φ τ) := by
  refine (BCValueAllFrozenDeep.eraseLayout_iff _).mp ?_
  rw [BCValue.eraseLayout_layoutMap]
  exact (BCValueAllFrozenDeep.eraseLayout_iff τ).mpr h

/-- **Frozenness along `L_φ`**: the inspected lifetimes are not layout annotations. -/
theorem Value.Frozen.layoutMap (φ : Lifetime → Lifetime) {Γ : BC.LftCtx} :
    ∀ v : Value, v.Frozen Γ → (v.layoutMap φ).Frozen Γ := by
  have hb := fun τ (h : BCValueAllFrozenDeep Γ τ) => BCValueAllFrozenDeep.layoutMap φ h
  have hbl : ∀ τs : List BC.Value, (∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) →
      ∀ τ ∈ τs.map (BCL φ), BCValueAllFrozenDeep Γ τ := by
    intro τs h τ hτ
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact hb τ₀ (h τ₀ hτ₀)
  have key : ∀ n (v : Value), sizeOf v < n → v.Frozen Γ → (v.layoutMap φ).Frozen Γ := by
    intro n
    induction n with
    | zero => intro v hsize; omega
    | succ n ih =>
        intro v hsize h
        have hch : ∀ {e : PathElem} {c : Value}, v.childAt e = some c →
            c.Frozen Γ → (c.layoutMap φ).Frozen Γ := fun hc hv =>
          ih _ (by have := Value.sizeOf_childAt hc; omega) hv
        have hvals : ∀ vs : List Value, (∀ w ∈ vs, ∃ e, v.childAt e = some w) →
            Values.Frozen Γ vs → Values.Frozen Γ (vs.map (Value.layoutMap φ)) := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hmem hall
              obtain ⟨e, he⟩ := hmem w List.mem_cons_self
              exact ⟨hch he hall.1,
                ihTail (fun u hu => hmem u (List.mem_cons_of_mem _ hu)) hall.2⟩
        have hfield : ∀ vs : List Value, (∀ i, v.childAt (.field i) = vs[i]?) →
            ∀ w ∈ vs, ∃ e, v.childAt e = some w := by
          intro vs hv w hw
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
          exact ⟨.field i, (hv i).trans hi⟩
        cases v with
        | lit => simpa only [Value.layoutMap] using h
        | var x w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact hch (e := .var) rfl h
        | tuple vs =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact hvals vs (hfield vs fun _ => rfl) h
        | mutLoan =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hbl _ h.2.2.2⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hch (e := .deref) rfl h.2.2.2.2⟩
        | deadMutBorrow =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hb _ h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2⟩
        | cyclicMutLoan =>
            simp only [Value.Frozen] at h
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hb _ h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1,
              hch (e := .cycle) rfl h.2.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hbl _ h.2.2.2.2⟩
        | fakeMutLoan α w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hch (e := .loan) rfl h.2⟩
        | shrLoan vis ℓ α w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hch (e := .loan) rfl h.2⟩
        | shrBorrow =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hb _ h.2.1, h.2.2.1, hb _ h.2.2.2⟩
        | deadShrBorrow =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, hb _ h.2.1, hb _ h.2.2⟩
        | resBorrow =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hb _ h.2.2.2.2.1, hb _ h.2.2.2.2.2.1,
              hb _ h.2.2.2.2.2.2.1, hbl _ h.2.2.2.2.2.2.2⟩
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2⟩
        | cyclicResBorrow =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hb _ h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1,
              hbl _ h.2.2.2.2.2⟩
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hch (e := .loan) rfl h.2.2.2.2.1,
              hb _ h.2.2.2.2.2.1, hb _ h.2.2.2.2.2.2.1, hbl _ h.2.2.2.2.2.2.2⟩
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hb _ h.2.2.2.2.1,
              hb _ h.2.2.2.2.2⟩
        | ghost w ηs =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact hch (e := .loan) rfl h
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨h.1, h.2.1, hch (e := .loan) rfl h.2.2.1, hb _ h.2.2.2.1, hbl _ h.2.2.2.2⟩
        | box w =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact hch (e := .deref) rfl h
        | adt T k cons αs? τs vs ηs =>
            have hvs := hvals vs (hfield vs fun _ => rfl)
            cases cons with
            | true =>
                simp only [Value.layoutMap, Value.Frozen, ↓reduceIte] at h ⊢
                exact ⟨hvs h.1, fun hc => absurd hc (by simp)⟩
            | false =>
                simp only [Value.layoutMap, Bool.false_eq_true, if_false, Value.Frozen] at h ⊢
                obtain ⟨αs, hαs, hα, hτ⟩ := h.2 trivial
                exact ⟨hvs h.1, fun _ => ⟨αs, hαs, hα, hbl _ hτ⟩⟩
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.layoutMap, Value.Frozen]
            | some w =>
                simp only [Value.layoutMap, Value.Frozen] at h ⊢
                exact hch (e := .bot) rfl h
        | fnPtr =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨hbl _ h.1, hb _ h.2.1, hb _ h.2.2⟩
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.layoutMap, Value.Frozen] at h ⊢
            exact ⟨hch (e := .ifThenElse) rfl h.1, hb _ h.2.1, hb _ h.2.2⟩
  intro v h
  exact key _ v (Nat.lt_succ_self _) h

/-- The frozen-value condition of a type variable's value along `L_φ`. -/
theorem Value.FrozenValue.layoutMap (φ : Lifetime → Lifetime) {Γ : LftCtx} {v : Value}
    (h : v.FrozenValue Γ) : (v.layoutMap φ).FrozenValue Γ :=
  Value.Frozen.layoutMap φ v h

/-! ### The function-pointer clause along `L_φ` -/

/-- `L_φ` does not change the symbols. -/
theorem BCValue.symbols_layoutMap (φ : Lifetime → Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).symbols = τ.symbols := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot => simp only [BCValue.layoutMap, BC.Value.symbols]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.symbols]
      exact BC.Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.symbols]
      exact BC.Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.symbols]
      exact BC.Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [BCValue.layoutMap, BC.Value.symbols, ihp, ihc]
  | shrBorrow α τ ih => simp only [BCValue.layoutMap, BC.Value.symbols, ih]
  | mutLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.symbols, ih]
  | shrLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.symbols, ih]
  | box τ ih => simp only [BCValue.layoutMap, BC.Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.layoutMap, BC.Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [BCValue.layoutMap, BC.Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.layoutMap, BC.Value.symbols, ih]
      rw [BC.Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [BCValue.layoutMap, BC.Value.symbols, ih₀, ih₁]

/-- `L_φ` commutes with a lifetime map outside the layout annotations (in particular with
    the ending of the dead lifetimes). -/
theorem BCValue.mapOptLifetimesNoLayout_layoutMap (φ : Lifetime → Lifetime)
    (g : Option Lifetime → Option Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).mapOptLifetimesNoLayout g = BCL φ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic | bot =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, List.map_map]
      exact congrArg _ (List.map_congr_left ihυ)
  | mutBorrow α p c ihp ihc =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ihp, ihc]
  | shrBorrow α τ ih => simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ih]
  | mutLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ih]
  | shrLoan α τ ih => simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ih]
  | box τ ih => simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, List.map_map, ih]
      exact congrArg (fun x => BC.Value.fnPtr n _ x _) (List.map_congr_left ihs)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValue.layoutMap, BC.Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- The erasure of an instantiation only depends on the erasures of the type arguments. -/
theorem BCValue.eraseLayout_substDecl_congr (T_d : BC.TypeDecl) :
    ∀ (τ : BC.Value) (αs : List (Option BC.LftVar)) (τs τs' : List BC.Value),
      τs.map BC.Value.eraseLayout = τs'.map BC.Value.eraseLayout →
      (τ.substDecl T_d αs τs).eraseLayout = (τ.substDecl T_d αs τs').eraseLayout := by
  intro τ
  induction τ using BC.Value.induct with
  | lit | symbolic =>
      intro αs τs τs' _
      simp only [BC.Value.substDecl]
  | var a =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.TypeDecl.tyArg]
      cases T_d.typeVars.findIdx? (fun b => b.name = a) with
      | none => rfl
      | some j =>
          simp only
          rw [← Option.getD_map (f := BC.Value.eraseLayout), ← Option.getD_map (f := BC.Value.eraseLayout),
            ← List.getElem?_map, ← List.getElem?_map, h]
  | bot τ _ =>
      intro αs τs τs' _
      simp only [BC.Value.substDecl, BC.Value.eraseLayout]
  | tuple τs₀ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left fun x hx => ih x hx αs τs τs' h)
  | adt T βs τs₀ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left fun x hx => ih x hx αs τs τs' h)
  | cons T n τs₀ υs _ ihυ =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, List.map_map]
      exact congrArg _ (List.map_congr_left fun x hx => ihυ x hx αs τs τs' h)
  | mutBorrow α p c ihp ihc =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h]
  | shrBorrow α τ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ih αs τs τs' h]
  | mutLoan α τ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ih αs τs τs' h]
  | shrLoan α τ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ih αs τs τs' h]
  | box τ ih =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ih αs τs τs' h]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ihp αs τs τs' h, ihc αs τs τs' h,
        ihf αs τs τs' h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ihp αs τs τs' h, ihf αs τs τs' h]
  | fnPtr n C υs τ ihs ih =>
      intro αs τs τs' h
      have h' : (τs.map (BC.Value.shiftLft 0)).map BC.Value.eraseLayout =
          (τs'.map (BC.Value.shiftLft 0)).map BC.Value.eraseLayout := by
        simp only [List.map_map, Function.comp_def, BC.Value.eraseLayout_shiftLft]
        have := congrArg (List.map (BC.Value.shiftLft 0)) h
        simpa only [List.map_map, Function.comp_def] using this
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, List.map_map, ih _ _ _ h']
      exact congrArg (fun x => BC.Value.fnPtr n _ x _)
        (List.map_congr_left fun x hx => ihs x hx _ _ _ h')
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs τs' h
      simp only [BC.Value.substDecl, BC.Value.eraseLayout, ih₀ αs τs τs' h, ih₁ αs τs τs' h]

/-- The erasure of an instantiated signature only depends on the erasures of the type
    arguments. -/
theorem BC.FunDecl.sig_eraseLayout_congr (f_d : BC.FunDecl) (βs : List Lifetime)
    (κs : List (Option Lifetime)) {τs τs' : List BC.Value}
    (h : τs.map BC.Value.eraseLayout = τs'.map BC.Value.eraseLayout) :
    (f_d.sig βs κs τs).eraseLayout = (f_d.sig βs κs τs').eraseLayout := by
  simp only [BC.FunDecl.sig, BC.Value.eraseLayout, BC.Value.closeBody, List.map_map,
    Function.comp_def, BC.Value.eraseLayout_closeLft]
  rw [BCValue.eraseLayout_substDecl_congr _ f_d.output _ τs τs' h]
  exact congrArg (fun x => BC.Value.fnPtr _ _ x _) (List.map_congr_left fun p _ => by
    rw [BCValue.eraseLayout_substDecl_congr _ p.2 _ τs τs' h])

/-- Instantiated signatures at pointwise layout-equivalent well-formed type arguments are
    layout equivalent. -/
theorem BC.FunDecl.sig_layoutEquivalent (hD : D.WellFormed) {f : String} {f_d : BC.FunDecl}
    (hf : D.HasFunDecl f f_d) {Δ : BC.TyVarCtx} {βs : List Lifetime} (hnd : βs.Nodup)
    (κs : List (Option Lifetime)) {τs τs' : List BC.Value}
    (hlτ : τs.length = f_d.typeVars.length) (hlτ' : τs'.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ) (hwτ' : ∀ τ ∈ τs', τ.WellFormed D Δ)
    (hl : ∀ i (hi : i < τs.length) (hi' : i < τs'.length),
      BC.Value.LayoutEquivalent D τs[i] τs'[i]) :
    BC.Value.LayoutEquivalent D (f_d.sig βs κs τs) (f_d.sig βs κs τs') := by
  have hwf := hD.2 f f_d hf
  have hdecl : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.WellFormedLayout D f_d.binders.boundTyVarCtx := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    exact BC.Value.WellFormedLayout.names_mono (Δ := f_d.tyVarCtx)
      (fun _ h => by rwa [BC.FunDecl.binders_boundTyVarCtx_names]) τ hτwf.toLayout
  have hlen : τs.length = τs'.length := hlτ.trans hlτ'.symm
  have hok : BC.SubstWfOk D f_d.binders Δ τs τs' :=
    { decls := hD
      len := by simpa [BC.FunDecl.binders] using hlτ.symm
      len' := by simpa [BC.FunDecl.binders] using hlτ'.symm
      args := fun v hv => (hwτ v hv).toL
      args' := fun v hv => (hwτ' v hv).toL
      shape := List.ext_getElem (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact (hl i (by simpa using hi) (by simpa using hi')).shape_eq
      closed := fun v hv => (hwτ v hv).closed
      closed' := fun v hv => (hwτ' v hv).closed }
  have hcl : ∀ (τs₀ : List BC.Value), τs₀.length = f_d.typeVars.length →
      (∀ τ ∈ τs₀, τ.WellFormed D Δ) → ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
        (τ.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs₀).Closed := by
    intro τs₀ hl₀ hw₀ τ hτ
    exact BC.Value.WellFormedLayout.closed _ (BC.Value.WellFormedLayout.substDecl hD
      (fun _ hα => BC.LftVar.closed_of_mem_map_ofOpt hα)
      (by simpa [BC.FunDecl.binders] using hl₀.symm) (fun v hv => (hw₀ v hv).toLayout)
      (hdecl τ hτ))
  have hsub : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      BC.Value.LayoutEquivalent D (τ.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs)
        (τ.substDecl f_d.binders (κs.map BC.LftVar.ofOpt) τs') := fun τ hτ =>
    BC.Value.substDecl_layoutEquivalent hok (fun i hi hi' => hl i hi hi') (hdecl τ hτ).toL
      (BC.Value.WellFormedLayout.closed _ (hdecl τ hτ))
  have hfr : ∀ a ∈ βs, a ∉ (f_d.sig βs κs τs).allLifetimes ∪
      (f_d.sig βs κs τs').allLifetimes := fun a ha hm => by
    rcases Finset.mem_union.mp hm with hm | hm
    · exact BC.FunDecl.not_mem_allLifetimes_sig f_d βs κs τs (Or.inl ha) hm
    · exact BC.FunDecl.not_mem_allLifetimes_sig f_d βs κs τs' (Or.inl ha) hm
  have hin : ∀ p ∈ f_d.inputs, p.2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    fun p hp => List.mem_append_left _ (List.mem_map_of_mem hp)
  have hout : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  unfold BC.FunDecl.sig at hfr ⊢
  refine BC.Value.LayoutEquivalent.fnPtr_fresh (by simp) βs rfl hnd hfr (fun i hi => ?_) ?_
  · simp only [List.getElem_map]
    have hp := hin _ (List.getElem_mem (by simpa using hi))
    rw [BC.Value.openBody_closeBody βs (hcl τs hlτ hwτ _ hp),
      BC.Value.openBody_closeBody βs (hcl τs' hlτ' hwτ' _ hp)]
    exact hsub _ hp
  · rw [BC.Value.openBody_closeBody βs (hcl τs hlτ hwτ _ hout),
      BC.Value.openBody_closeBody βs (hcl τs' hlτ' hwτ' _ hout)]
    exact hsub _ hout

/-- Renaming the bound lifetimes of an instantiated signature by a permutation fixing the
    type arguments and the free lifetimes of the signature. -/
theorem BC.FunDecl.sig_rename {f_d : BC.FunDecl} {βs βs₂ : List Lifetime}
    {ρ : Equiv.Perm Lifetime} (hmap : βs.map ρ = βs₂) (κs : List (Option Lifetime))
    {τs : List BC.Value} (hτs : ∀ τ ∈ τs, τ.substLifetimes ρ = τ)
    (hfix : ∀ x ∈ (f_d.sig βs κs τs).allLifetimes, ρ x = x) :
    f_d.sig βs κs τs = f_d.sig βs₂ (κs.map (Option.map ρ)) τs := by
  conv_lhs => rw [← BC.Value.substLifetimes_eq_self hfix]
  rw [BC.FunDecl.sig_substLifetimes ρ.injective, hmap, List.map_congr_left hτs, List.map_id']

/-- **The function-pointer clause of value well-formedness along `L_φ`.** The opened
    lifetimes `β⃗` of the signature are re-picked outside the lifetimes of the renamed type
    arguments; the signature, the type arguments and their `replace_dead` instances are related
    to their images by layout equivalence (`BC.Value.LayoutEquivalent`), which gives subtyping
    both ways, forgettability and moveability. -/
theorem Value.WellFormed.fnPtr_layoutMap (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α ad) :
    ((Value.fnPtr f τs τ_fn τ_fn_0).layoutMap φ).WellFormed D Δ Γ Α ad := by
  simp only [Value.WellFormed, Value.layoutMap] at h ⊢
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hγ, hpin, hw₀, hshape⟩ := h
  subst heq
  have hwl : ∀ {τ : BC.Value}, τ.WellFormed D Δ.toBC → (BCL φ τ).WellFormed D Δ.toBC :=
    fun h => BCValue.wellFormed_layoutMap hD φ h
  have hle : ∀ {τ : BC.Value}, τ.WellFormed D Δ.toBC → BC.Value.LayoutEquivalent D τ (BCL φ τ) :=
    fun h => BCValue.layoutEquivalent_layoutMap hD _ φ h.toL h.closed
  have hmapGet : ∀ (τs₀ : List BC.Value) (j : Nat) (τ_j : BC.Value),
      (τs₀.map (BCL φ))[j]? = some τ_j → ∃ τ₀, τs₀[j]? = some τ₀ ∧ τ_j = BCL φ τ₀ := by
    intro τs₀ j τ_j hj
    rw [List.getElem?_map] at hj
    cases hτ₀ : τs₀[j]? with
    | none => simp [hτ₀] at hj
    | some τ₀ =>
        simp only [hτ₀, Option.map_some, Option.some.injEq] at hj
        exact ⟨τ₀, rfl, hj.symm⟩
  have hS' : (if ad = true then (τs.map (BCL φ)).map (BC.Value.endDeadLifetimes Γ.toLftCtx)
      else τs.map (BCL φ)) =
      (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs).map (BCL φ) := by
    cases ad with
    | false => rfl
    | true =>
        simp only [if_true, List.map_map]
        exact List.map_congr_left fun τ _ => BCValue.mapOptLifetimesNoLayout_layoutMap φ _ τ
  have hwS : ∀ τ ∈ (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs),
      τ.WellFormed D Δ.toBC := by
    intro τ hτ
    cases ad with
    | false => exact hwfs τ hτ
    | true =>
        simp only [if_true] at hτ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
        exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs u hu)
  have hSsub : ∀ τ ∈ (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs),
      ∀ x ∈ τ.allLifetimes, x ∈ BC.Values.allLifetimes τs := by
    intro τ hτ x hx
    cases ad with
    | false => exact BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)
    | true =>
        simp only [if_true] at hτ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
        by_contra hn
        exact not_mem_allLifetimes_endDead (fun h' => hn
          (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨u, hu, h'⟩))) hx
  have hwτs' : ∀ τ ∈ τs.map (BCL φ), BC.Value.WellFormed D Δ.toBC τ := by
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact hwl (hwfs u hu)
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  -- the signature: re-pick the opened lifetimes outside the renamed type arguments
  obtain ⟨βs, κs, hfrβ, hlenκ, hsub, hvalsig⟩ := hsigP
  obtain ⟨βs₂, ρ, hfr₂, hmap, hfixX, -, hfixo⟩ := BC.Fresh.exists_swap
    (Y := Γ.lifetimes ∪ BC.Values.allLifetimes (τs.map (BCL φ)) ∪
      (f_d.sig βs κs τs).allLifetimes ∪
      (f_d.sig βs (if ad = true then κs.map Γ.endLft else κs)
        (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs)).allLifetimes)
    hfrβ
  have hfixτ : ∀ x ∈ BC.Values.allLifetimes τs, ρ x = x :=
    fun x hx => hfixX x (Finset.mem_union_right _ hx)
  have hρτ : ∀ τ ∈ τs, τ.substLifetimes ρ = τ := fun τ hτ =>
    BC.Value.substLifetimes_eq_self fun x hx =>
      hfixτ x (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))
  have hρS : ∀ τ ∈ (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs),
      τ.substLifetimes ρ = τ := fun τ hτ =>
    BC.Value.substLifetimes_eq_self fun x hx => hfixτ x (hSsub τ hτ x hx)
  have hfixsig : ∀ (κs₀ : List (Option Lifetime)) (τs₀ : List BC.Value),
      (∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, x ∉ βs₂) →
      ∀ x ∈ (f_d.sig βs κs₀ τs₀).allLifetimes, ρ x = x := fun κs₀ τs₀ h x hx =>
    hfixo x (fun hβ => BC.FunDecl.not_mem_allLifetimes_sig f_d βs κs₀ τs₀ (Or.inl hβ) hx)
      (h x hx)
  have hsigeq₁ : f_d.sig βs κs τs = f_d.sig βs₂ (κs.map (Option.map ρ)) τs :=
    BC.FunDecl.sig_rename hmap κs hρτ (hfixsig κs τs fun x hx hx₂ => hfr₂.not_mem hx₂
      (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
  have hsigeq₂ : f_d.sig βs (if ad = true then κs.map Γ.endLft else κs)
        (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs) =
      f_d.sig βs₂ ((if ad = true then κs.map Γ.endLft else κs).map (Option.map ρ))
        (if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs) :=
    BC.FunDecl.sig_rename hmap _ hρS (hfixsig _ _ fun x hx hx₂ => hfr₂.not_mem hx₂
      (Finset.mem_union_right _ hx))
  have hlive : ∀ x, ρ x ∈ Γ.live ↔ x ∈ Γ.live := by
    intro x
    by_cases hx : x ∈ Γ.live
    · rw [hfixX x (Finset.mem_union_left _ (LftCtx.mem_lifetimes_iff_live.mpr hx))]
    · refine ⟨fun h => ?_, fun h => absurd h hx⟩
      have h₁ := hfixX (ρ x) (Finset.mem_union_left _ (LftCtx.mem_lifetimes_iff_live.mpr h))
      exact absurd (ρ.injective h₁ ▸ h) hx
  have hendρ : ∀ κ : Option Lifetime, (Γ.endLft κ).map ρ = Γ.endLft (κ.map ρ) := by
    intro κ
    rcases κ with _ | x
    · simp only [BC.LftCtx.endLft, if_pos BC.LftDead.empty, Option.map_none]
    · by_cases hd : x ∈ Γ.live
      · have hd₁ : ¬ BC.LftDead Γ.toLftCtx (some x) := fun h => by
          cases h with
          | mem h => exact h hd
        have hd₂ : ¬ BC.LftDead Γ.toLftCtx (some (ρ x)) := fun h => by
          cases h with
          | mem h => exact h ((hlive x).mpr hd)
        simp only [BC.LftCtx.endLft, Option.map_some, if_neg hd₁, if_neg hd₂]
      · simp only [BC.LftCtx.endLft, Option.map_some, if_pos (BC.LftDead.mem hd),
          if_pos (BC.LftDead.mem fun h => hd ((hlive x).mp h)), Option.map_none]
  have hκm : (if ad = true then κs.map Γ.endLft else κs).map (Option.map ρ) =
      if ad = true then (κs.map (Option.map ρ)).map Γ.endLft else κs.map (Option.map ρ) := by
    cases ad with
    | false => rfl
    | true =>
        simp only [if_true, List.map_map]
        exact List.map_congr_left fun κ _ => hendρ κ
  have hlτ' : (τs.map (BCL φ)).length = f_d.typeVars.length := by simpa using hlτ
  have hLEsig : BC.Value.LayoutEquivalent D (f_d.sig βs₂ (κs.map (Option.map ρ)) τs)
      (f_d.sig βs₂ (κs.map (Option.map ρ)) (τs.map (BCL φ))) :=
    BC.FunDecl.sig_layoutEquivalent hD hf hfr₂.2.1 _ hlτ hlτ' hwfs hwτs' fun i hi _ => by
      simp only [List.getElem_map]
      exact hle (hwfs _ (List.getElem_mem hi))
  have hws₁ := BC.FunDecl.sig_wellFormed hD hf βs₂ (κs.map (Option.map ρ)) hlτ hwfs
  have hws₂ := BC.FunDecl.sig_wellFormed hD hf βs₂ (κs.map (Option.map ρ)) hlτ' hwτs'
  have hst₁ := (hLEsig.subtypeRecCS hD .shared Δ.toBC Γ.toLftCtx ∅ hws₁.closed hws₂.closed
    hws₁.toL hws₂.toL).2
  have hw₀' := hwl hw₀
  have hst₃ := ((hle hw₀).subtypeRecCS hD .shared Δ.toBC Γ.toLftCtx ∅ hw₀.closed hw₀'.closed
    hw₀.toL hw₀'.toL).1
  have hsig' : BC.SharedSubtype D Δ.toBC Γ.toLftCtx
      (f_d.sig βs₂ (κs.map (Option.map ρ)) (τs.map (BCL φ)))
      (BCL φ (.fnPtr n C₀ τs_fn τ')) :=
    .transRule hst₁ (.transRule (hsigeq₁ ▸ hsub) hst₃)
  have hval' : (f_d.sig βs₂ (if ad = true then (κs.map (Option.map ρ)).map Γ.endLft
      else κs.map (Option.map ρ))
      ((if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs).map
        (BCL φ))).AllValidLifetimes Γ.toLftCtx := by
    rw [← hκm, ← BC.Value.allValid_eraseLayout_iff, BC.FunDecl.sig_eraseLayout_congr f_d βs₂ _
      (τs' := if ad = true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs)
      (by simp only [List.map_map, Function.comp_def, BCValue.eraseLayout_layoutMap]),
      BC.Value.allValid_eraseLayout_iff, ← hsigeq₂]
    exact hvalsig
  rw [hS']
  refine ⟨f_d, hf, hlτ', n, C₀, τs_fn.map (BCL φ), BCL φ τ', by rw [BCValue.layoutMap],
    ⟨βs₂, κs.map (Option.map ρ), hfr₂.mono fun x hx => ?_, by simpa using hlenκ, hsig', hval'⟩,
    hwl hwτ, hwτs', ?_, ?_, ?_, ?_, ?_, ?_, hw₀', ?_⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  · -- symbols
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    rw [BCValue.symbols_layoutMap]
    exact hsym u hu
  · -- validity of the instantiation of the mode
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact BCValue.AllValidLifetimes.layoutMap u _ φ (hvalid u hu)
  · -- move clauses
    intro j τ_j hj hm
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    exact ((hle (hwfs τ₀ (List.mem_of_getElem? hτ₀))).isMoveable Δ.toBC).mp (hmove j τ₀ hτ₀ hm)
  · -- forget clauses
    intro j τ_j hj hc
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet τs j τ_j hj
    have hτ₀mem : τ₀ ∈ τs := List.mem_of_getElem? hτ₀
    have hwτ₀ := hwfs τ₀ hτ₀mem
    obtain ⟨βs', hfr', hF⟩ := hforget j τ₀ hτ₀ hc
    obtain ⟨βs'', hfr'', hF''⟩ := BC.Forgettable.extend_rechoose
      (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ BC.Values.allLifetimes τs)
      ((BCL φ (BC.Value.fnPtr n C₀ τs_fn τ')).allLifetimes ∪
        BC.Values.allLifetimes (τs.map (BCL φ)))
      (fun x hx => Finset.mem_union_right _
        (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ₀, hτ₀mem, hx⟩)))
      (fun x hx => Finset.mem_union_left _ (hCv x hx)) (by rwa [← Finset.union_assoc]) hF
    refine ⟨βs'', hfr''.mono fun x hx => ?_, BC.Forgettable.of_subtype hD (hwl hwτ₀)
      ((hle hwτ₀).subtypeRecCS hD .regular Δ.toBC _ ∅ hwτ₀.closed (hwl hwτ₀).closed hwτ₀.toL
        (hwl hwτ₀).toL).2 hF''⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  · -- the `γ`-instances
    intro γ hγ' j τ_j hj
    obtain ⟨τ₀, hτ₀, rfl⟩ := hmapGet _ j τ_j hj
    have hτ₀mem := List.mem_of_getElem? hτ₀
    have hwτ₀ := hwS τ₀ hτ₀mem
    obtain ⟨βs₀', τ'₀, hfr₀', hinst₀, -, hmv₀, hfg₀⟩ := hγ γ hγ' j τ₀ hτ₀
    obtain ⟨βs₀, hfr₀, hinst, hfg⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC)
      (Γ := Γ.toLftCtx) (γ := γ)
      (X := (BC.Value.fnPtr n C₀ τs_fn τ').allLifetimes ∪ τ'₀.allLifetimes)
      ((BCL φ (BC.Value.fnPtr n C₀ τs_fn τ')).allLifetimes ∪ (BCL φ τ₀).allLifetimes)
      (P := f_d.forgetClause j = true)
      (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
      (by rwa [← Finset.union_assoc]) hinst₀ hfg₀
    subst hinst
    have hLEr := (hle hwτ₀).mapOptLifetimes hD
      ((Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).substDead γ)
      hwτ₀.closed (hwl hwτ₀).closed hwτ₀.toL (hwl hwτ₀).toL
    have hwr := BC.Value.WellFormed.mapOpt hD hwτ₀
      ((Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).substDead γ)
    have hwr' := BC.Value.WellFormed.mapOpt hD (hwl hwτ₀)
      ((Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)).substDead γ)
    refine ⟨βs₀, _, hfr₀.mono fun x hx => ?_, rfl, hwr', fun hm => (hLEr.isMoveable Δ.toBC).mp
      (hmv₀ hm), fun hc => BC.Forgettable.of_subtype hD hwr'
        (hLEr.subtypeRecCS hD .regular Δ.toBC _ ∅ hwr.closed hwr'.closed hwr.toL hwr'.toL).2
        (hfg hc)⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ hx)
    · by_cases hxγ : x = γ
      · subst hxγ
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        by_contra hn
        refine BC.Value.not_mem_allLifetimes_mapOpt (fun o ho => ?_) _ hn hx
        unfold BC.LftCtx.substDead at ho
        by_cases hd : BC.LftDead (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) o
        · rw [if_pos hd] at ho
          exact absurd (Option.some.inj ho).symm hxγ
        · rwa [if_neg hd] at ho
  · -- the pinned initial visible type
    exact BC.ExtSubtype.layoutMapRec hD φ hpin hw₀.toL hw₀.closed (by simp [BC.ExtLftCtx.ext])
  · obtain ⟨n', C', τs'', τ''', rfl⟩ := hshape
    exact ⟨n', C', _, _, by rw [BCValue.layoutMap]⟩

private theorem values_wf_map {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {ad : Bool}
    (f : Value → Value) :
    ∀ vs : List Value, Values.WellFormed D Δ Γ Α vs ad →
      (∀ v ∈ vs, v.WellFormed D Δ Γ Α ad → (f v).WellFormed D Δ Γ Α ad) →
      Values.WellFormed D Δ Γ Α (vs.map f) ad
  | [], _, _ => trivial
  | v :: vs, h, hf =>
      ⟨hf v List.mem_cons_self h.1,
        values_wf_map f vs h.2 fun w hw => hf w (List.mem_cons_of_mem _ hw)⟩

/-- **Value well-formedness along `L_φ`.** -/
theorem Value.WellFormed.layoutMap (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {v : Value} {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ Α ad →
      (v.layoutMap φ).WellFormed D Δ Γ Α ad := by
  have hext : ∀ X : Finset Lifetime, (BC.ExtLftCtx.ext Γ).withExists X = ⟨Γ, X, ∅⟩ :=
    fun _ => rfl
  have hdisj : (BC.ExtLftCtx.ext Γ).exists ∩ (BC.ExtLftCtx.ext Γ).consumed = ∅ := by
    simp [BC.ExtLftCtx.ext]
  have hwfl : ∀ {τ : BC.Value}, τ.WellFormed D Δ.toBC → (BCL φ τ).WellFormed D Δ.toBC :=
    fun h => BCValue.wellFormed_layoutMap hD φ h
  have hsub : ∀ {Α' : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value},
      BC.ExtSubtype D Δ.toBC (.ext Γ) Α' m τ τ' → τ.WellFormed D Δ.toBC →
      BC.ExtSubtype D Δ.toBC (.ext Γ) Α' m (BCL φ τ) (BCL φ τ') :=
    fun h hw => BC.ExtSubtype.layoutMapRec hD φ h hw.toL (BC.Value.WellFormed.closed _ hw) hdisj
  have hcomp : ∀ {τ τ' : BC.Value}, BC.Compat D τ τ' → τ.WellFormed D Δ.toBC →
      τ'.WellFormed D Δ.toBC → BC.Compat D (BCL φ τ) (BCL φ τ') :=
    fun h hw hw' => BCValue.compat_layoutMap hD φ h hw.toL (BC.Value.WellFormed.closed _ hw)
      hw'.toL (BC.Value.WellFormed.closed _ hw')
  have hpin : ∀ {τ τ' : BC.Value}, Pin D Δ (.ext Γ) ∅ .sharedStrict τ τ' →
      τ.WellFormed D Δ.toBC → Pin D Δ (.ext Γ) ∅ .sharedStrict (BCL φ τ) (BCL φ τ') :=
    fun h hw => Pin.layoutMap hD φ h hw.toL (BC.Value.WellFormed.closed _ hw)
  have hseq : ∀ {Α' : BC.LftSet} {τ : BC.Value} {τs : List BC.Value},
      subtypeSequence D Δ (.ext Γ) Α' τ τs → τ.WellFormed D Δ.toBC →
      subtypeSequence D Δ (.ext Γ) Α' (BCL φ τ) (τs.map (BCL φ)) :=
    fun h hw => subtypeSequence.layoutMap hD φ h hw.toL (BC.Value.WellFormed.closed _ hw)
  have hall : ∀ {τs : List BC.Value}, (∀ τ ∈ τs, τ.WellFormed D Δ.toBC) →
      ∀ τ ∈ τs.map (BCL φ), τ.WellFormed D Δ.toBC := by
    intro τs h τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact hwfl (h u hu)
  have hforget : ∀ {Α' Α₀ : BC.LftSet} {ad : Bool} {inside : Bool} {w : Value},
      Forgettable₀ D Δ (.ext Γ) Α' inside w → w.WellFormed D Δ Γ Α₀ ad →
      Forgettable₀ D Δ (.ext Γ) Α' inside (w.layoutMap φ) := by
    intro Α' Α₀ ad inside w h hw
    unfold Forgettable₀ Forgettable at h ⊢
    rw [Value.hiddenOf_layoutMap]
    exact ForgettableU.layoutMap φ h hD hw hdisj
  have hctype : ∀ {Α₀ : BC.LftSet} {ad : Bool} {w : Value} {τ : BC.Value},
      CompatType D w τ → w.WellFormed D Δ Γ Α₀ ad → τ.WellFormed D Δ.toBC →
      CompatType D (w.layoutMap φ) (BCL φ τ) := by
    intro Α₀ ad w τ h hw hτ
    unfold CompatType at h ⊢
    rw [Value.toBC_layoutMap]
    exact hcomp h (Value.WellFormed.toBC_wf hD hw) hτ
  have hht : ∀ {Γ' : LftCtx} {Α' Α₀ : BC.LftSet} {ad : Bool} {w : Value} {τ : BC.Value},
      HasType D Δ Γ' Α' w τ → w.WellFormed D Δ Γ Α₀ ad → τ.WellFormed D Δ.toBC →
      HasType D Δ Γ' Α' (w.layoutMap φ) (BCL φ τ) :=
    fun h hw hτ => HasType.layoutMap hD φ h hw hτ.toL (BC.Value.WellFormed.closed _ hτ)
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ Α ad →
      sizeOf v < n → (v.layoutMap φ).WellFormed D Δ Γ Α ad := by
    intro n
    induction n with
    | zero =>
        intro v Α ad _ hsize
        omega
    | succ n ih =>
        intro v Α ad hwf hsize
        cases v with
        | lit q lv =>
            simp only [Value.layoutMap]
            exact hwf
        | var name w =>
            obtain ⟨τ, hlook, hwf_w, hty, hfz, hwτ, hfg⟩ := hwf
            have hw' := ih hwf_w (by simp only [Value.var.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            refine ⟨τ, hlook, hw', ?_, Value.FrozenValue.layoutMap φ hfz, hwτ,
              fun hf => hforget (hfg hf) hwf_w⟩
            exact HasType.layoutMap_retype hD φ hty hwf_w hwτ.toL
              (BC.Value.WellFormed.closed _ hwτ) (BC.Value.LayoutEquivalent.refl rfl) hwτ.toL
              (BC.Value.WellFormed.closed _ hwτ)
        | tuple vs =>
            simp only [Value.layoutMap]
            refine values_wf_map (Value.layoutMap φ) vs hwf fun w hw hwfw => ih hwfw ?_
            have := List.sizeOf_lt_of_mem hw
            simp only [Value.tuple.sizeOf_spec] at hsize
            omega
        | mutLoan vis ℓ α₀ α τ_f τs =>
            obtain ⟨hle, hvis, hseq', hwf_f, hwf_s⟩ := hwf
            simp only [Value.layoutMap]
            exact ⟨hle, hvis, hseq hseq' hwf_f, hwfl hwf_f, hall hwf_s⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            obtain ⟨hle, hct, hs, hwf_w, hwf_p⟩ := hwf
            have hw' := ih hwf_w (by simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hle, hctype hct hwf_w hwf_p, hsub hs hwf_p, hw', hwfl hwf_p⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs =>
            obtain ⟨hpc, hdead, hwf_p, hwf_c, hs, hp, hwf_c0⟩ := hwf
            simp only [Value.layoutMap]
            exact ⟨hcomp hpc hwf_p hwf_c, hdead, hwfl hwf_p, hwfl hwf_c, hsub hs hwf_p,
              hpin hp hwf_c0, hwfl hwf_c0⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            obtain ⟨hvis, hcov, hseq', hwf_f, hwf_s⟩ := hwf
            simp only [Value.layoutMap]
            exact ⟨hvis, hcov, hseq hseq' hwf_f, hwfl hwf_f, hall hwf_s⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            obtain ⟨hpc, hdead, hty, hwf_w, hwf_p, hwf_c, hs, hp, hwf_c0⟩ := hwf
            have hw' := ih hwf_w
              (by simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hcomp hpc hwf_p hwf_c, hdead, hht hty hwf_w hwf_c, hw', hwfl hwf_p,
              hwfl hwf_c, hsub hs hwf_p, hpin hp hwf_c0, hwfl hwf_c0⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            obtain ⟨hwf_w, hle, hty, hseq', hfg, hwf_f, hwf_s⟩ := hwf
            have hw' := ih hwf_w
              (by simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hw', hle, hht hty hwf_w hwf_f, hseq hseq' hwf_f, hforget hfg hwf_w,
              hwfl hwf_f, hall hwf_s⟩
        | fakeMutLoan α w =>
            have hw' := ih (v := w) hwf
              (by simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact hw'
        | shrLoan vis ℓ α w =>
            obtain ⟨hvis, hwf_w⟩ := hwf
            have hw' := ih hwf_w (by simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hvis, hw'⟩
        | shrBorrow ℓ α₀ τ₀ α τ =>
            obtain ⟨hs, hle, hwf₀, hwf_τ⟩ := hwf
            have hwsb : (BC.Value.shrBorrow (some α₀) τ₀).WellFormed D Δ.toBC :=
              BC.Value.WellFormed.iff_closed_L.mpr
                ⟨by simp only [BC.Value.Closed, BC.Value.ClosedIn]
                    exact ⟨lftVar_ofOpt_closed (some α₀), BC.Value.WellFormed.closed _ hwf₀⟩,
                  BC.Value.WellFormedL.shrBorrow_iff.mpr hwf₀.toL⟩
            have hs' := hsub hs hwsb
            simp only [BCValue.layoutMap] at hs'
            simp only [Value.layoutMap]
            exact ⟨hs', hle, hwfl hwf₀, hwfl hwf_τ⟩
        | deadShrBorrow α τ₀ τ =>
            obtain ⟨hs, hdead, hwf_τ, hwf₀⟩ := hwf
            have hwsb : (BC.Value.shrBorrow α τ₀).WellFormed D Δ.toBC :=
              BC.Value.WellFormed.iff_closed_L.mpr
                ⟨by simp only [BC.Value.Closed, BC.Value.ClosedIn]
                    exact ⟨lftVar_ofOpt_closed α, BC.Value.WellFormed.closed _ hwf₀⟩,
                  BC.Value.WellFormedL.shrBorrow_iff.mpr hwf₀.toL⟩
            have hs' := hsub hs hwsb
            simp only [BCValue.layoutMap] at hs'
            simp only [Value.layoutMap]
            exact ⟨hs', hdead, hwfl hwf_τ, hwfl hwf₀⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            obtain ⟨h₁, h₂, h₃, hres, hseq', hc, hs, hwf_p, hwf_f, hwf_s⟩ := hwf
            have hlat := latestFuture_wf hwf_p hwf_s
            have hc' := hcomp hc hlat hwf_f
            rw [← latestFuture_layoutMap] at hc'
            simp only [Value.layoutMap]
            exact ⟨h₁, h₂, h₃, hres, hseq hseq' hwf_p, hc', hsub hs hwf_f, hwfl hwf_p,
              hwfl hwf_f, hall hwf_s⟩
        | activatedResBorrow α τ_p β τ_f w =>
            obtain ⟨hwrb, hwf_w, hty⟩ := hwf
            have hw' := ih hwf_w
              (by simp only [Value.activatedResBorrow.sizeOf_spec] at hsize; omega)
            obtain ⟨hcl, hwL⟩ := BC.Value.WellFormed.iff_closed_L.mp hwrb
            rw [BC.Value.WellFormedL.resBorrow_iff] at hwL
            simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
            have hwmb : (BC.Value.mutBorrow β τ_f τ_p).WellFormed D Δ.toBC :=
              BC.Value.WellFormed.iff_closed_L.mpr
                ⟨by simp only [BC.Value.Closed, BC.Value.ClosedIn]
                    exact ⟨lftVar_ofOpt_closed β, hcl.2.2.2, hcl.2.1⟩,
                  BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwL.1.symm, hwL.2.2, hwL.2.1⟩⟩
            have hwrb' := hwfl hwrb
            have hty' := hht hty hwf_w hwmb
            simp only [BCValue.layoutMap] at hwrb' hty'
            simp only [Value.layoutMap]
            exact ⟨hwrb', hw', hty'⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            obtain ⟨h₁, hcov, hc, hs, hseq', hwf_f, hwf_p, hwf_s⟩ := hwf
            have hlat := latestFuture_wf hwf_p hwf_s
            have hc' := hcomp hc hwf_f hlat
            rw [← latestFuture_layoutMap] at hc'
            simp only [Value.layoutMap]
            exact ⟨h₁, hcov, hc', hsub hs hwf_f, hseq hseq' hwf_p, hwfl hwf_f, hwfl hwf_p,
              hall hwf_s⟩
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            obtain ⟨h₁, h₂, h₃, hwf_w, hct, hpf, hseq', hres, hvis, hwf_p, hwf_f, hwf_s⟩ := hwf
            have hw' := ih hwf_w (by simp only [Value.resLoan.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            refine ⟨h₁, h₂, h₃, hw', hctype hct hwf_w hwf_p, hcomp hpf hwf_p hwf_f,
              hseq hseq' hwf_f, fun hr => ?_, hvis, hwfl hwf_p, hwfl hwf_f, hall hwf_s⟩
            obtain ⟨hdead, hty, hfg⟩ := hres hr
            exact ⟨hdead, hht hty hwf_w hwf_p, hforget hfg hwf_w⟩
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            obtain ⟨hdead, hwrl, hwf_w, hty⟩ := hwf
            have hw' := ih hwf_w
              (by simp only [Value.activatedResLoan.sizeOf_spec] at hsize; omega)
            obtain ⟨hcl, hwL⟩ := BC.Value.WellFormed.iff_closed_L.mp hwrl
            rw [BC.Value.WellFormedL.resLoan_iff] at hwL
            simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcl
            have hwml : (BC.Value.mutLoan β τ_f).WellFormed D Δ.toBC :=
              BC.Value.WellFormed.iff_closed_L.mpr
                ⟨by simp only [BC.Value.Closed, BC.Value.ClosedIn]
                    exact ⟨lftVar_ofOpt_closed β, hcl.2.2.2.2⟩,
                  BC.Value.WellFormedL.mutLoan_iff.mpr hwL.2.2.2.2⟩
            have hwrl' := hwfl hwrl
            have hty' := hht hty hwf_w hwml
            simp only [BCValue.layoutMap] at hwrl' hty'
            simp only [Value.layoutMap]
            exact ⟨hdead, hwrl', hw', hty'⟩
        | ghost w ηs =>
            have hw' := ih (v := w) hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact hw'
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
            obtain ⟨hle, hvis, hseq', hwf_w, hfg, hwf_f, hwf_s⟩ := hwf
            have hw' := ih hwf_w
              (by simp only [Value.cyclicResLoan.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hle, hvis, hseq hseq' hwf_f, hw', hforget hfg hwf_w, hwfl hwf_f, hall hwf_s⟩
        | box w =>
            have hw' := ih (v := w) hwf (by simp only [Value.box.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact hw'
        | adt T n cons αs? τs vs ηs =>
            obtain ⟨⟨T_d, hd, hcons, hαlen, hlenτ, hn, hηs, hfields⟩, hwf_vs, hwf_τs⟩ := hwf
            have hvs' := values_wf_map (Value.layoutMap φ) vs hwf_vs fun w hw hwfw => ih hwfw (by
              have := List.sizeOf_lt_of_mem hw
              simp only [Value.adt.sizeOf_spec] at hsize
              omega)
            obtain ⟨hlenvs, hct, hfalse⟩ := hfields _ rfl
            have hαs : (αs?.getD (List.replicate T_d.lifetimes.length none)).length =
                T_d.lifetimes.length := by
              cases hα : αs? with
              | none => simp
              | some αs => simpa using hαlen αs hα
            have hadt : (BC.Value.adt T ((αs?.getD (List.replicate T_d.lifetimes.length
                none)).map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
              BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hαs.symm, hlenτ.symm⟩,
                fun τ hτ => (hwf_τs τ hτ).toL⟩
            have hcτ : BC.Values.ClosedIn [] τs :=
              BC.Values.LC_iff.mpr fun τ hτ => BC.Value.WellFormed.closed τ (hwf_τs τ hτ)
            -- the fields stay compatible with the field types at renamed type arguments
            have hfc : ∀ g : BC.Value → BC.Value,
                (∀ τ, τ.WellFormed D Δ.toBC → BC.Compat D τ (g τ)) →
                (∀ τ, τ.WellFormed D Δ.toBC → (g τ).WellFormed D Δ.toBC) →
                ∀ k (hk : k < (vs.map (Value.layoutMap φ)).length)
                  (hk' : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length
                    none)) (τs.map g) (ηs.map some)).length),
                  CompatType D (vs.map (Value.layoutMap φ))[k]
                    (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none))
                      (τs.map g) (ηs.map some))[k] := by
              intro g hg hgw k hk hk'
              have hk₀ : k < vs.length := by simpa using hk
              have hkf : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length
                  none)) τs (ηs.map some)).length := by
                simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
              have hwk := Value.WellFormed.toBC_wf hD (hwf_vs.get k hk₀)
              unfold CompatType
              simp only [List.getElem_map]
              rw [Value.toBC_layoutMap]
              refine (BC.Compat.self_layoutMap φ hD hwk.toL
                (BC.Value.WellFormed.closed _ hwk)).symm.trans ((hct k hk₀ hkf).trans ?_)
              exact BC.TypeDecl.fieldTypes_compat_of_args hD hd hlenτ.symm (by simp)
                (fun v hv => (hwf_τs v hv).toLayout)
                (fun v hv => by
                  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                  exact (hgw u (hwf_τs u hu)).toLayout)
                (fun j hj => by
                  simp only [List.getElem_map]
                  exact hg _ (hwf_τs _ (List.getElem_mem hj))) k hkf hk'
            cases cons with
            | false =>
                simp only [Value.layoutMap, Bool.false_eq_true, ↓reduceIte]
                refine ⟨⟨T_d, hd, hcons, hαlen, by simpa using hlenτ, hn, hηs, ?_⟩, hvs',
                  hall hwf_τs⟩
                intro _ τf hτf
                subst hτf
                refine ⟨by simpa [BC.TypeDecl.fieldTypes] using hlenvs,
                  hfc (BCL φ) (fun τ hτ => BC.Compat.self_layoutMap φ hD hτ.toL
                    (BC.Value.WellFormed.closed _ hτ)) (fun τ hτ => hwfl hτ), fun _ => ?_⟩
                obtain ⟨hαs', hηlen, hty⟩ := hfalse rfl
                refine ⟨hαs', hηlen, fun k hk hk' => ?_⟩
                have hk₀ : k < vs.length := by simpa using hk
                have hkf : k < (T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length
                    none)) τs (ηs.map some)).length := by
                  simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
                have hwF := BC.TypeDecl.fieldTypes_wellFormedL hD hd hadt k hkf hcτ
                have hcF := BC.TypeDecl.fieldTypes_getElem_closed hD hd hcτ k hkf
                have hok : BC.SubstWfOk D T_d Δ.toBC τs (τs.map (BCL φ)) := by
                  refine ⟨hD, hlenτ.symm, by simpa using hlenτ.symm,
                    fun v hv => (hwf_τs v hv).toL, fun v hv => ?_, ?_,
                    fun v hv => BC.Value.WellFormed.closed v (hwf_τs v hv), fun v hv => ?_⟩
                  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                    exact (hwfl (hwf_τs u hu)).toL
                  · rw [List.map_map]
                    refine List.map_congr_left fun v hv => ?_
                    exact (BCValue.layoutEquivalent_layoutMap hD v φ (hwf_τs v hv).toL
                      (BC.Value.WellFormed.closed v (hwf_τs v hv))).shape_eq
                  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                    exact BC.Value.WellFormed.closed _ (hwfl (hwf_τs u hu))
                have hl := BC.TypeDecl.fieldTypes_layoutEquivalent
                  (αs := αs?.getD (List.replicate T_d.lifetimes.length none))
                  (γs := ηs.map some) hok (fun i hi _ => by
                    simp only [List.getElem_map]
                    exact BCValue.layoutEquivalent_layoutMap hD _ φ
                      (hwf_τs _ (List.getElem_mem hi)).toL
                      (BC.Value.WellFormed.closed _ (hwf_τs _ (List.getElem_mem hi)))) hd hn k hkf
                have hcτ' : BC.Values.ClosedIn [] (τs.map (BCL φ)) :=
                  BC.Values.LC_iff.mpr fun v hv => by
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                    exact BC.Value.WellFormed.closed _ (hwfl (hwf_τs u hu))
                have hadt' : (BC.Value.adt T ((αs?.getD (List.replicate T_d.lifetimes.length
                    none)).map BC.LftVar.ofOpt) (τs.map (BCL φ))).WellFormedL D Δ.toBC :=
                  BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simpa using hαs.symm,
                    by simpa using hlenτ.symm⟩, fun τ hτ => by
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
                      exact (hwfl (hwf_τs u hu)).toL⟩
                simp only [List.getElem_map]
                exact HasType.layoutMap_retype hD φ (hty k hk₀ hkf) (hwf_vs.get k hk₀) hwF hcF
                  hl (BC.TypeDecl.fieldTypes_wellFormedL hD hd hadt' k hk' hcτ')
                  (BC.TypeDecl.fieldTypes_getElem_closed hD hd hcτ' k hk')
            | true =>
                simp only [Value.layoutMap, ↓reduceIte]
                refine ⟨⟨T_d, hd, hcons, hαlen, by simpa using hlenτ, hn, hηs, ?_⟩, hvs',
                  fun τ hτ => ?_⟩
                · intro _ τf hτf
                  subst hτf
                  refine ⟨by simpa [BC.TypeDecl.fieldTypes] using hlenvs,
                    hfc (BC.Value.substLifetimes φ) (fun τ hτ =>
                      BC.Compat.self_substLifetimes φ hD hτ.toL
                        (BC.Value.WellFormed.closed _ hτ))
                      (fun τ hτ => BC.Value.WellFormed.substLifetimes φ hτ),
                    fun hc => absurd hc (by simp)⟩
                · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
                  exact BC.Value.WellFormed.substLifetimes φ (hwf_τs u hu)
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.layoutMap]
                exact BC.Value.WellFormed.substLifetimes φ hwf
            | some w =>
                obtain ⟨hfg, hct, hwf_w, hwf_τ⟩ := hwf
                have hw' := ih hwf_w (by simp only [Value.bot.sizeOf_spec] at hsize; simp at hsize; omega)
                simp only [Value.layoutMap]
                refine ⟨hforget hfg hwf_w, ?_, hw', BC.Value.WellFormed.substLifetimes φ hwf_τ⟩
                unfold CompatType at hct ⊢
                rw [Value.toBC_layoutMap]
                have hwv := Value.WellFormed.toBC_wf hD hwf_w
                exact (BC.Compat.self_layoutMap φ hD hwv.toL
                  (BC.Value.WellFormed.closed _ hwv)).symm.trans (hct.trans
                    (BC.Compat.self_substLifetimes φ hD hwf_τ.toL
                      (BC.Value.WellFormed.closed _ hwf_τ)))
        | fnPtr f τs τ_fn τ_fn_0 => exact Value.WellFormed.fnPtr_layoutMap hD φ hwf
        | ifThenElse s b w τ_i_0 τ =>
            obtain ⟨hwf_w, hwf_τ, hct, hp, hwf_0⟩ := hwf
            have hw' := ih hwf_w (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
            simp only [Value.layoutMap]
            exact ⟨hw', hwfl hwf_τ, hctype hct hwf_w hwf_τ, hpin hp hwf_0, hwfl hwf_0⟩
  intro v Α ad hwf
  exact key _ hwf (Nat.lt_succ_self _)

/-! ### Environment well-formedness along `L_φ` -/

private theorem inv_mutLoan {φ : Lifetime → Lifetime} {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.layoutMap φ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f' τs', v = .mutLoan vis ℓ α₀ α τ_f' τs' ∧ τ_f = BCL φ τ_f' ∧
      τs = τs'.map (BCL φ) := by
  cases v with
  | mutLoan vis' ℓ' α₀' α' τ_f' τs' =>
      simp only [Value.layoutMap, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_f', τs', rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_mutBorrow {φ : Lifetime → Lifetime} {v : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : v.layoutMap φ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ τ_p_0' τ_p' v_c', v = .mutBorrow ℓ α₀ α τ_p_0' τ_p' v_c' ∧ τ_p_0 = BCL φ τ_p_0' ∧
      τ_p = BCL φ τ_p' ∧ v_c = v_c'.layoutMap φ := by
  cases v with
  | mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v_c' =>
      simp only [Value.layoutMap, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p_0', τ_p', v_c', rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_resBorrow {φ : Lifetime → Lifetime} {v : Value} {res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    ∃ τ_p' τs' τ_f_0' τ_f', v = .resBorrow res ℓ α₀ α τ_p' τs' β₀ β τ_f_0' τ_f' ∧
      τ_p = BCL φ τ_p' ∧ τs = τs'.map (BCL φ) ∧ τ_f_0 = BCL φ τ_f_0' ∧ τ_f = BCL φ τ_f' := by
  cases v with
  | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
      simp only [Value.layoutMap, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p', τs', τ_f_0', τ_f', rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_resLoan {φ : Lifetime → Lifetime} {v : Value} {res : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.layoutMap φ = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ τ_p' v_c' τ_f' τs', v = .resLoan res ℓ α₀ α τ_p' v_c' vis β₀ β τ_f' τs' ∧
      τ_p = BCL φ τ_p' ∧ v_c = v_c'.layoutMap φ ∧ τ_f = BCL φ τ_f' ∧
      τs = τs'.map (BCL φ) := by
  cases v with
  | resLoan res' ℓ' α₀' α' τ_p' v_c' vis' β₀' β' τ_f' τs' =>
      simp only [Value.layoutMap, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ_p', v_c', τ_f', τs', rfl, rfl, rfl, rfl, rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_lit {φ : Lifetime → Lifetime} {v : Value} {q : Option (SymbolId × Bool)}
    {l : Literal} (h : v.layoutMap φ = .lit q l) : v = .lit q l := by
  cases v with
  | lit q' l' =>
      simp only [Value.layoutMap] at h
      exact h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem inv_ifThenElse {φ : Lifetime → Lifetime} {v : Value} {s : SymbolId} {b : Bool}
    {w : Value} {τ_i_0 τ : BC.Value} (h : v.layoutMap φ = .ifThenElse s b w τ_i_0 τ) :
    ∃ w' τ_i_0' τ', v = .ifThenElse s b w' τ_i_0' τ' := by
  cases v with
  | ifThenElse s' b' w' τ_i_0' τ' =>
      simp only [Value.layoutMap, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, -, -, -⟩ := h
      exact ⟨w', τ_i_0', τ', rfl⟩
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap] at h
      | some w => simp [Value.layoutMap] at h
  | _ => simp [Value.layoutMap] at h

private theorem loanId_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).loanId = v.loanId := by
  cases v with
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap, Value.loanId]
      | some w => simp [Value.layoutMap, Value.loanId]
  | _ => simp [Value.layoutMap, Value.loanId]

private theorem mutBorrowId_layoutMap (φ : Lifetime → Lifetime) (v : Value) :
    (v.layoutMap φ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap, Value.mutBorrowId]
      | some w => simp [Value.layoutMap, Value.mutBorrowId]
  | _ => simp [Value.layoutMap, Value.mutBorrowId]

private theorem Env.WellFormed.read_wf {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormed D Δ Γ Ω) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ Α', v.WellFormed D Δ Γ Α' true := by
  cases hr with
  | base hlook hread =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      exact (h.bindingsWf (b, _) hmem).read hread h.declsWf

/-- The values whose children `shared_hidden_constraints` does not visit are kept by `L_φ`. -/
private theorem Value.shcOpaque_of_layoutMap (φ : Lifetime → Lifetime) (v : Value)
    (h : (v.layoutMap φ).ShcOpaque) : v.ShcOpaque := by
  cases v with
  | bot inner τ =>
      cases inner with
      | none => simp [Value.layoutMap, Value.ShcOpaque] at h
      | some w => simp [Value.layoutMap, Value.ShcOpaque] at h
  | _ => simp [Value.layoutMap, Value.ShcOpaque] at h ⊢

/-- The bounded shared views of the shared borrows along `L_φ`. -/
theorem SharedSubtypeVTB.UpToSat.layoutMap (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVTB.UpToSat U D Δ Γ m v τ) {Α₀ : BC.LftSet} {ad : Bool}
    (hwf : v.WellFormed D Δ Γ Α₀ ad) (hτ : τ.WellFormed D Δ.toBC) :
    SharedSubtypeVTB.UpToSat U D Δ Γ m (v.layoutMap φ) (BCL φ τ) := by
  intro _ Γ' hle hnew hsat hsatU
  have hplain : ∀ {ρ : Lifetime}, Value.PlainSatBelow Γ' ρ (v.layoutMap φ) →
      Value.PlainSatBelow Γ' ρ v := by
    intro ρ hs
    refine Value.PlainSatBelow.of_reads (u := v.layoutMap φ)
      (fun {P _ _ _ _ _ _ _} hr => ?_) (fun {P _ _ _ _ _ _} hr => ?_)
      (fun {P _ _ _ _ _ _ _ _ _ _ _} hr => ?_) (fun {P _} hr hop => ?_) hs
    · have hr' := Read.layoutMap φ P hr
      simp only [Value.layoutMap] at hr'
      exact ⟨_, _, _, _, _, _, hr'⟩
    · obtain ⟨w₀, hr₀, he⟩ := Read.layoutMap_inv φ P hr
      obtain ⟨_, _, _, rfl, -⟩ := Value.layoutMap_eq_mutBorrow he
      exact ⟨_, _, _, _, _, hr₀⟩
    · obtain ⟨w₀, hr₀, he⟩ := Read.layoutMap_inv φ P hr
      obtain ⟨_, _, _, _, rfl, -⟩ := Value.layoutMap_eq_resLoan he
      exact ⟨_, _, _, _, _, _, _, _, _, _, hr₀⟩
    · obtain ⟨w₀, hr₀, rfl⟩ := Read.layoutMap_inv φ P hr
      exact ⟨w₀, hr₀, Value.shcOpaque_of_layoutMap φ w₀ hop⟩
  have hsat₀ : Value.SatBelow Γ' Γ.hidden m v :=
    fun α₀ ρ hm hρ hle' => hplain (hsat α₀ ρ hm hρ hle')
  have hsatU₀ : Value.SatBelowBound Γ' Γ.hidden U v :=
    fun ρ hρ hρU => hplain (hsatU ρ hρ hρU)
  exact SharedSubtypeVTB.layoutMapRel hD φ (h hτ Γ' hle hnew hsat₀ hsatU₀) hwf hτ.toL hτ.closed _
    (BCValue.layoutMap_le hD φ hτ.toL hτ.closed) (BC.wfL_lm' φ hD hτ.toL hτ.closed)
    (BCValue.closed_layoutMap φ hτ.closed)

/-- The well-formedness conjuncts of the simulation invariant along `L_φ`. -/
theorem Env.WellFormed.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime)
    (h : Env.WellFormed D Δ Γ Ω) :
    Env.WellFormed D Δ Γ (Ω.layoutMap φ) := by
  have hdisj : (BC.ExtLftCtx.ext Γ).exists ∩ (BC.ExtLftCtx.ext Γ).consumed = ∅ := by
    simp [BC.ExtLftCtx.ext]
  have hD := h.declsWf
  have hsub : ∀ {τ τ' : BC.Value}, BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ τ' →
      τ.WellFormed D Δ.toBC →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular (BCL φ τ) (BCL φ τ') :=
    fun hs hw => BC.ExtSubtype.layoutMapRec hD φ hs hw.toL (BC.Value.WellFormed.closed _ hw)
      hdisj
  have hcomp : ∀ {τ τ' : BC.Value}, BC.Compat D τ τ' → τ.WellFormed D Δ.toBC →
      τ'.WellFormed D Δ.toBC → BC.Compat D (BCL φ τ) (BCL φ τ') :=
    fun hc hw hw' => BCValue.compat_layoutMap hD φ hc hw.toL (BC.Value.WellFormed.closed _ hw)
      hw'.toL (BC.Value.WellFormed.closed _ hw')
  have hmap : ∀ {π : Path} {v : Value}, EnvRead Ω π v →
      EnvRead (Ω.layoutMap φ) π (v.layoutMap φ) := fun hr => EnvRead.layoutMap φ hr
  refine
    { declsWf := hD
      tyVarsWf := h.tyVarsWf
      bindingsWf := ?bindingsWf
      mlToMb := ?mlToMb
      mbToMl := ?mbToMl
      cmlToCmb := ?cmlToCmb
      cmbToCml := ?cmbToCml
      rlToRb := ?rlToRb
      rbToRl := ?rbToRl
      crlToCrb := ?crlToCrb
      crbToCrl := ?crbToCrl
      loanUnique := ?loanUnique
      borrowUnique := ?borrowUnique
      sbToSl := ?sbToSl
      symbolicAgreement := ?symbolicAgreement
      symbolicConditionalAgreement := ?symbolicConditionalAgreement
      conditionalAgreement := ?conditionalAgreement
      cmbContent := ?cmbContent
      crlContent := ?crlContent }
  case bindingsWf =>
    intro p hp
    rw [Env.bindings_layoutMap] at hp
    obtain ⟨⟨b, v⟩, hmem, rfl⟩ := List.mem_map.mp hp
    exact Value.WellFormed.layoutMap hD φ (h.bindingsWf _ hmem)
  case mlToMb =>
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_f', τs', rfl, rfl, rfl⟩ := inv_mutLoan he
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hrb, heq, hs⟩ := h.mlToMb hr₀
    obtain ⟨_, hwb⟩ := h.read_wf hrb
    have hrb' := hmap hrb
    simp only [Value.layoutMap] at hrb'
    exact ⟨π_b, α_b₀, α_b, _, _, _, hrb', heq, hsub hs hwb.2.2.2.2⟩
  case mbToMl =>
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_p_0', τ_p', v_cur', rfl, rfl, rfl, rfl⟩ := inv_mutBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, heq, hs⟩ := h.mbToMl hr₀
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    exact ⟨π_l, vis, α_l₀, α_l, _, _, hrl', heq, hsub hs hwb.2.2.2.2⟩
  case cmlToCmb =>
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_f', τs', rfl, rfl, rfl⟩ := Value.layoutMap_eq_cyclicMutLoan he
    obtain ⟨_, hwl⟩ := h.read_wf hr₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, hc⟩ := h.cmlToCmb hr₀
    obtain ⟨_, hwb⟩ := h.read_wf hrb
    have hrb' := hmap hrb
    simp only [Value.layoutMap] at hrb'
    exact ⟨π_b, β, _, _, _, _, _, hrb', hcomp hc hwb.2.2.2.2.2.1 hwl.2.2.2.1⟩
  case cmbToCml =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutMap_eq_cyclicMutBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hc⟩ := h.cmbToCml hr₀
    obtain ⟨_, hwl⟩ := h.read_wf hrl
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    exact ⟨π_l, vis, α, _, _, hrl', hcomp hc hwb.2.2.2.2.2.1 hwl.2.2.2.1⟩
  case rlToRb =>
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_p', v_c', τ_f', τs', rfl, rfl, rfl, rfl, rfl⟩ := inv_resLoan he
    obtain ⟨_, hwl⟩ := h.read_wf hr₀
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hrb, hs₁, hs₂⟩ :=
      h.rlToRb hr₀
    obtain ⟨_, hwb⟩ := h.read_wf hrb
    have hrb' := hmap hrb
    simp only [Value.layoutMap] at hrb'
    exact ⟨π_b, res_b, α_b, β_b, _, _, _, _, hrb', hsub hs₁ hwl.2.2.2.2.2.2.2.2.2.1,
      hsub hs₂ hwb.2.2.2.2.2.2.2.2.1⟩
  case rbToRl =>
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_p', τs', τ_f_0', τ_f', rfl, rfl, rfl, rfl, rfl⟩ := inv_resBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hs₁, hs₂⟩ := h.rbToRl hr₀
    obtain ⟨_, hwl⟩ := h.read_wf hrl
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    exact ⟨π_l, res, vis, α_l, β_l, _, _, _, _, hrl', hsub hs₁ hwl.2.2.2.2.2.2.2.2.2.1,
      hsub hs₂ hwb.2.2.2.2.2.2.2.2.1⟩
  case crlToCrb =>
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_f', τs', v_c', rfl, rfl, rfl, rfl⟩ := Value.layoutMap_eq_cyclicResLoan he
    obtain ⟨_, hwl⟩ := h.read_wf hr₀
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, ⟨τ_c, hty, hc⟩, hs⟩ := h.crlToCrb hr₀
    obtain ⟨_, hwb⟩ := h.read_wf hrb
    have hrb' := hmap hrb
    simp only [Value.layoutMap] at hrb'
    have hwc := hty.wf_fwd hD (Value.WellFormed.toBC_wf hD hwl.2.2.2.1)
    exact ⟨π_b, β_b, _, _, _, _, hrb',
      ⟨BCL φ τ_c, HasType.layoutMap hD φ hty hwl.2.2.2.1 hwc.toL
        (BC.Value.WellFormed.closed _ hwc), hcomp hc hwc hwb.2.2.2.2.2.2.1⟩,
      hsub hs hwb.2.2.2.2.2.1⟩
  case crbToCrl =>
    intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_f_0', τ_f', τ_p', τs', rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutMap_eq_cyclicResBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, ⟨τ_c, hty, hc⟩, hs⟩ := h.crbToCrl hr₀
    obtain ⟨_, hwl⟩ := h.read_wf hrl
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    have hwc := hty.wf_fwd hD (Value.WellFormed.toBC_wf hD hwl.2.2.2.1)
    exact ⟨π_l, vis, β_l, _, _, _, hrl',
      ⟨BCL φ τ_c, HasType.layoutMap hD φ hty hwl.2.2.2.1 hwc.toL
        (BC.Value.WellFormed.closed _ hwc), hcomp hc hwc hwb.2.2.2.2.2.2.1⟩,
      hsub hs hwb.2.2.2.2.2.1⟩
  case loanUnique =>
    intro π π' ℓ v v' hr hr' hl hl'
    obtain ⟨v₀, hr₀, rfl⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₀', hr₀', rfl⟩ := EnvRead.layoutMap_inv φ hr'
    rw [loanId_layoutMap] at hl hl'
    exact h.loanUnique hr₀ hr₀' hl hl'
  case borrowUnique =>
    intro π π' ℓ v v' hr hr' hl hl'
    obtain ⟨v₀, hr₀, rfl⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₀', hr₀', rfl⟩ := EnvRead.layoutMap_inv φ hr'
    rw [mutBorrowId_layoutMap] at hl hl'
    exact h.borrowUnique hr₀ hr₀' hl hl'
  case sbToSl =>
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ₀', τ', rfl, rfl, rfl⟩ := Value.layoutMap_eq_shrBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, vis, β, v_l, hrl, hle, U, hαU, hU, hup⟩ := h.sbToSl hr₀
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    obtain ⟨_, hwl⟩ := h.read_wf (hrl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
    refine ⟨π_l, vis, β, _, hrl', hle, U, hαU, ?_,
      hup.layoutMap hD φ hwl hwb.2.2.1⟩
    simpa only [Value.layoutMap] using hU.layoutMap φ
  case symbolicAgreement =>
    intro π π' s vis vis' v_lit v'_lit hr hr'
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₀', hr₀', he'⟩ := EnvRead.layoutMap_inv φ hr'
    rw [inv_lit he] at hr₀
    rw [inv_lit he'] at hr₀'
    exact h.symbolicAgreement hr₀ hr₀'
  case symbolicConditionalAgreement =>
    intro π π' s v_lit vis b v τ_i_0 τ hr hr'
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₀', hr₀', he'⟩ := EnvRead.layoutMap_inv φ hr'
    rw [inv_lit he] at hr₀
    obtain ⟨w', τ_i_0', τ'', rfl⟩ := inv_ifThenElse he'
    exact h.symbolicConditionalAgreement hr₀ hr₀'
  case conditionalAgreement =>
    intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨v₀', hr₀', he'⟩ := EnvRead.layoutMap_inv φ hr'
    obtain ⟨w, τ_i_0₀, τ₀, rfl⟩ := inv_ifThenElse he
    obtain ⟨w', τ'_i_0₀, τ'₀, rfl⟩ := inv_ifThenElse he'
    exact h.conditionalAgreement hr₀ hr₀'
  case cmbContent =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.layoutMap_eq_cyclicMutBorrow he
    obtain ⟨_, hwb⟩ := h.read_wf hr₀
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := h.cmbContent hr₀
    obtain ⟨_, hwl⟩ := h.read_wf hrl
    have hrl' := hmap hrl
    simp only [Value.layoutMap] at hrl'
    exact ⟨π_l, vis, α, _, _, hrl', HasType.layoutMap hD φ hty hwb.2.2.2.1 hwl.2.2.2.1.toL
      (BC.Value.WellFormed.closed _ hwl.2.2.2.1)⟩
  case crlContent =>
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨v₀, hr₀, he⟩ := EnvRead.layoutMap_inv φ hr
    obtain ⟨τ_f', τs', v_c', rfl, rfl, rfl, rfl⟩ := Value.layoutMap_eq_cyclicResLoan he
    obtain ⟨_, hwl⟩ := h.read_wf hr₀
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, hty⟩ := h.crlContent hr₀
    obtain ⟨_, hwb⟩ := h.read_wf hrb
    have hrb' := hmap hrb
    simp only [Value.layoutMap] at hrb'
    exact ⟨π_b, β_b, _, _, _, _, hrb', HasType.layoutMap hD φ hty hwl.2.2.2.1
      hwb.2.2.2.2.2.2.1.toL (BC.Value.WellFormed.closed _ hwb.2.2.2.2.2.2.1)⟩

theorem Env.WellFormedAndLive.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.layoutMap φ) :=
  { toWellFormed := h.toWellFormed.layoutMap φ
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
    ExtSubtype-Shared-Adt-Struct-View (`adt(T, α⃗, τ⃗) ≤ cons(T, 0, τ⃗, τ⃗_f)`). -/
theorem Env.SimInvariant.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) :=
  hinv.layoutMap_of_core φ
    ⟨Env.WellFormedAndLive.layoutMap φ hinv.core.wellFormedAndLive,
      Env.AnonDroppable.layoutMap φ hinv.core.wellFormedAndLive.toWellFormed
        hinv.core.anonDroppable,
      Env.OuterFramesFrozen.layoutMap φ
        (fun p hp => (hinv.core.wellFormedAndLive.bindingsWf p
          (Env.mem_bindings_of_mem_outFrames hp)).unfoldedArgsFree
            hinv.core.wellFormedAndLive.declsWf)
        hinv.core.outerFrozen⟩

end BorrowCheck.LLBCA

end
