/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCContext — the BC view `toBC(Γ)` of an
  LLBC^α lifetime context (`doc/Proofs/llbca.typ`, § Lifetime contexts) under the
  first point of `hidden_wf`, and its relation to `Γ.toLftCtx`, in which the hidden
  lifetimes are live.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.BC.Proofs.WeakenExcept

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftConstraint LftLive)

/-- The first point of `hidden_wf(Γ, Ω)` (`Env.HiddenWf`): the hidden lifetimes are
    live, not frozen and unconstrained. Proof-only abbreviation. -/
abbrev LftCtx.HiddenCtxWf (Γ : LftCtx) : Prop :=
  Γ.hidden ⊆ Γ.live ∧ Γ.hidden ∩ Γ.frozen = ∅ ∧
    ∀ α β, (⟨α, β⟩ : LftConstraint) ∈ Γ.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden

theorem Env.HiddenWf.ctxWf {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω) :
    Γ.HiddenCtxWf := h.1

theorem Env.SimInvariant.hiddenCtxWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (h : Env.SimInvariant D Δ Γ held Ω) :
    Γ.HiddenCtxWf := h.core.hiddenWf.1

/-- The record `toBC(Γ)` is a well-formed BC lifetime context. -/
theorem LftCtx.HiddenCtxWf.record {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    Γ.frozen ⊆ Γ.live \ Γ.hidden ∧
      ∀ c ∈ Γ.constraints, c.shorter ∈ Γ.live \ Γ.hidden ∧ c.longer ∈ Γ.live \ Γ.hidden := by
  refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Γ.frozenLive hx, fun hh => ?_⟩, fun c hc => ?_⟩
  · have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hx⟩
    rw [h.2.1] at hm
    exact Finset.notMem_empty x hm
  · obtain ⟨a, b⟩ := c
    have hab := h.2.2 a b hc
    exact ⟨Finset.mem_sdiff.mpr ⟨(Γ.liveValid _ hc).1, hab.1⟩,
      Finset.mem_sdiff.mpr ⟨(Γ.liveValid _ hc).2, hab.2⟩⟩

theorem LftCtx.HiddenCtxWf.toBC_live {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    Γ.toBC.live = Γ.live \ Γ.hidden := by
  simp only [LftCtx.toBC, bcLftCtxRecord, dif_pos h.record]

theorem LftCtx.HiddenCtxWf.toBC_frozen {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    Γ.toBC.frozen = Γ.frozen := by
  simp only [LftCtx.toBC, bcLftCtxRecord, dif_pos h.record]

theorem LftCtx.HiddenCtxWf.toBC_constraints {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    Γ.toBC.constraints = Γ.constraints := by
  simp only [LftCtx.toBC, bcLftCtxRecord, dif_pos h.record]

/-- Two BC lifetime contexts with the same three sets are equal. -/
theorem bcLftCtx_ext {Γ Γ' : BC.LftCtx} (hl : Γ.live = Γ'.live)
    (hf : Γ.frozen = Γ'.frozen) (hc : Γ.constraints = Γ'.constraints) : Γ = Γ' := by
  obtain ⟨l, f, c, _, _⟩ := Γ
  obtain ⟨l', f', c', _, _⟩ := Γ'
  simp only at hl hf hc
  subst hl hf hc
  rfl

/-- Without hidden lifetimes, `toBC(Γ)` is the BC lifetime context of `Γ`. -/
theorem LftCtx.toBC_eq_of_hidden_empty {Γ : LftCtx} (h : Γ.hidden = ∅) :
    Γ.toBC = Γ.toLftCtx := by
  unfold LftCtx.toBC bcLftCtxRecord
  split
  · exact bcLftCtx_ext (by simp [h]) rfl rfl
  · rfl

/-- When the hidden lifetimes are frozen (as in the lifted callee contexts of the
    proofs), the record `toBC(Γ)` is not well formed unless there is no hidden
    lifetime, and `toBC(Γ)` is the BC lifetime context of `Γ` in both cases. -/
theorem LftCtx.toBC_eq_of_hidden_frozen {Γ : LftCtx} (h : Γ.hidden ⊆ Γ.frozen) :
    Γ.toBC = Γ.toLftCtx := by
  by_cases he : Γ.hidden = ∅
  · exact LftCtx.toBC_eq_of_hidden_empty he
  · obtain ⟨η, hη⟩ := Finset.nonempty_iff_ne_empty.mpr he
    unfold LftCtx.toBC bcLftCtxRecord
    split
    · rename_i hrec
      exact absurd hη (Finset.mem_sdiff.mp (hrec.1 (h hη))).2
    · rfl

/-- A lifetime live in `toBC(Γ)` is live and not hidden, and conversely. -/
theorem LftCtx.HiddenCtxWf.toBC_live_iff {Γ : LftCtx} (h : Γ.HiddenCtxWf) {α : Lifetime} :
    LftLive Γ.toBC α ↔ α ∈ Γ.live ∧ α ∉ Γ.hidden := by
  simp only [LftLive, h.toBC_live, Finset.mem_sdiff]

/-- `Γ.toLftCtx` weakens `toBC(Γ)` except on the hidden lifetimes: it has the same
    constraints, and only the hidden lifetimes are live in it and not in `toBC(Γ)`. -/
theorem LftCtx.HiddenCtxWf.leExcept {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    BC.Ctx.LeExcept Γ.hidden Γ.toBC Γ.toLftCtx := by
  refine ⟨fun c hc => .assum ?_, fun x hx hl => .mem fun hl' => hl ?_⟩
  · rw [h.toBC_constraints] at hc
    exact hc
  · exact h.toBC_live_iff.mpr ⟨hl', hx⟩

/-- No hidden lifetime is live in `toBC(Γ)`. -/
theorem LftCtx.HiddenCtxWf.hidden_not_toBC_live {Γ : LftCtx} (h : Γ.HiddenCtxWf) :
    ∀ z ∈ Γ.hidden, z ∉ Γ.toBC.live := fun _ hz hl => (h.toBC_live_iff.mp hl).2 hz

/-- A lifetime live in `toBC(Γ)` is not hidden. -/
theorem LftCtx.HiddenCtxWf.not_hidden {Γ : LftCtx} (h : Γ.HiddenCtxWf) {α : Lifetime}
    (hα : LftLive Γ.toBC α) : α ∉ Γ.hidden := (h.toBC_live_iff.mp hα).2

/-- A lifetime live in `toBC(Γ)` is live in `Γ`. -/
theorem LftCtx.HiddenCtxWf.live {Γ : LftCtx} (h : Γ.HiddenCtxWf) {α : Lifetime}
    (hα : LftLive Γ.toBC α) : LftLive Γ.toLftCtx α := (h.toBC_live_iff.mp hα).1

/-! ### `toBC` of the context operations of reorganizations -/

theorem LftCtx.HiddenCtxWf.addLive {Γ : LftCtx} (h : Γ.HiddenCtxWf) (α : Lifetime) :
    (Γ.addLive α).HiddenCtxWf :=
  ⟨fun _ hx => Finset.mem_insert_of_mem (h.1 hx), h.2.1, h.2.2⟩

theorem LftCtx.HiddenCtxWf.toBC_addLive {Γ : LftCtx} (h : Γ.HiddenCtxWf) {α : Lifetime}
    (hα : α ∉ Γ.hidden) : (Γ.addLive α).toBC = Γ.toBC.addLive α := by
  have h' := h.addLive α
  apply bcLftCtx_ext
  · rw [h'.toBC_live]
    change (insert α Γ.live) \ Γ.hidden = insert α Γ.toBC.live
    rw [h.toBC_live, Finset.insert_sdiff_of_notMem _ hα]
  · rw [h'.toBC_frozen]
    exact h.toBC_frozen.symm
  · rw [h'.toBC_constraints]
    exact h.toBC_constraints.symm

theorem LftCtx.HiddenCtxWf.addConstraint {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (c : LftConstraint) (hs : LftLive Γ.toBC c.shorter) (hl : LftLive Γ.toBC c.longer) :
    (Γ.addConstraint c hs hl).HiddenCtxWf := by
  refine ⟨h.1, h.2.1, fun a b hab => ?_⟩
  rcases Finset.mem_insert.mp hab with he | hm
  · subst he
    exact ⟨h.not_hidden hs, h.not_hidden hl⟩
  · exact h.2.2 a b hm

theorem LftCtx.HiddenCtxWf.toBC_addConstraint {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (c : LftConstraint) (hs : LftLive Γ.toBC c.shorter) (hl : LftLive Γ.toBC c.longer) :
    (Γ.addConstraint c hs hl).toBC = Γ.toBC.addConstraint c hs hl := by
  have h' := h.addConstraint c hs hl
  apply bcLftCtx_ext
  · rw [h'.toBC_live]
    exact h.toBC_live.symm
  · rw [h'.toBC_frozen]
    exact h.toBC_frozen.symm
  · rw [h'.toBC_constraints]
    change insert c Γ.constraints = insert c Γ.toBC.constraints
    rw [h.toBC_constraints]

/-- A renaming that maps no visible live lifetime onto (the image of) a hidden one. -/
theorem LftCtx.HiddenCtxWf.substLifetimes_of {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : ∀ x ∈ Γ.live, σ x ∈ Γ.hidden.image σ → x ∈ Γ.hidden) :
    (LftCtx.substLifetimes σ Γ).HiddenCtxWf := by
  have hvis : ∀ x ∈ Γ.live, x ∉ Γ.hidden → σ x ∉ Γ.hidden.image σ :=
    fun x hx hxh hm => hxh (hσ x hx hm)
  refine ⟨Finset.image_subset_image h.1, ?_, fun a b hab => ?_⟩
  · change Γ.hidden.image σ ∩ Γ.frozen.image σ = ∅
    rw [← Finset.subset_empty]
    intro y hy
    obtain ⟨hyh, hyf⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyf
    exact absurd hyh (hvis x (Γ.frozenLive hx) (fun hxh => by
      have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hxh, hx⟩
      rw [h.2.1] at hm
      exact Finset.notMem_empty x hm))
  · change (⟨a, b⟩ : LftConstraint) ∈ Γ.constraints.image (LftConstraint.substLifetimes σ) at hab
    obtain ⟨⟨a₀, b₀⟩, hc, he⟩ := Finset.mem_image.mp hab
    simp only [LftConstraint.substLifetimes, LftConstraint.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hab₀ := h.2.2 a₀ b₀ hc
    have hv := Γ.liveValid _ hc
    exact ⟨hvis a₀ hv.1 hab₀.1, hvis b₀ hv.2 hab₀.2⟩

theorem LftCtx.HiddenCtxWf.toBC_substLifetimes_of {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : ∀ x ∈ Γ.live, σ x ∈ Γ.hidden.image σ → x ∈ Γ.hidden) :
    (LftCtx.substLifetimes σ Γ).toBC = BC.LftCtx.substLifetimes σ Γ.toBC := by
  have h' := h.substLifetimes_of hσ
  apply bcLftCtx_ext
  · rw [h'.toBC_live]
    change Γ.live.image σ \ Γ.hidden.image σ = Γ.toBC.live.image σ
    rw [h.toBC_live]
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, fun hxh => hy ⟨x, hxh, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxh⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, fun hm => hxh (hσ x hx (Finset.mem_image.mpr hm))⟩
  · rw [h'.toBC_frozen]
    change Γ.frozen.image σ = Γ.toBC.frozen.image σ
    rw [h.toBC_frozen]
  · rw [h'.toBC_constraints]
    change Γ.constraints.image _ = Γ.toBC.constraints.image _
    rw [h.toBC_constraints]

theorem LftCtx.HiddenCtxWf.substLifetimes {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) :
    (LftCtx.substLifetimes σ Γ).HiddenCtxWf :=
  h.substLifetimes_of fun _ _ hm => by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    exact hσ he ▸ hy

theorem LftCtx.HiddenCtxWf.toBC_substLifetimes {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {σ : Lifetime → Lifetime} (hσ : Function.Injective σ) :
    (LftCtx.substLifetimes σ Γ).toBC = BC.LftCtx.substLifetimes σ Γ.toBC :=
  h.toBC_substLifetimes_of fun _ _ hm => by
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hm
    exact hσ he ▸ hy

theorem LftCtx.HiddenCtxWf.lftLe {Γ : LftCtx} (h : Γ.HiddenCtxWf) {a b : Option Lifetime}
    (hle : BC.LftLe Γ.toBC a b) (ha : BC.LftAvoids Γ.hidden a) : BC.LftLe Γ.toLftCtx a b :=
  h.leExcept.lftLe hle ha

/-! ### LLBC^α contexts with a given BC view -/

/-- The LLBC^α lifetime context whose BC view is `Γ_r` and whose hidden lifetimes are
    `H` (live, not frozen, unconstrained). Proof-only. -/
def LftCtx.ofBCHidden (Γ_r : BC.LftCtx) (H : Finset Lifetime) : LftCtx where
  live := Γ_r.live ∪ H
  frozen := Γ_r.frozen
  constraints := Γ_r.constraints
  frozenLive := fun _ hx => Finset.mem_union_left _ (Γ_r.frozenLive hx)
  liveValid := fun c hc =>
    ⟨Finset.mem_union_left _ (Γ_r.liveValid c hc).1,
      Finset.mem_union_left _ (Γ_r.liveValid c hc).2⟩
  hidden := H

theorem LftCtx.ofBCHidden_hiddenCtxWf {Γ_r : BC.LftCtx} {H : Finset Lifetime}
    (hH : ∀ x ∈ H, x ∉ Γ_r.live) : (LftCtx.ofBCHidden Γ_r H).HiddenCtxWf := by
  refine ⟨fun _ hx => Finset.mem_union_right _ hx, ?_, fun a b hab => ?_⟩
  · rw [← Finset.subset_empty]
    intro x hx
    obtain ⟨hxH, hxf⟩ := Finset.mem_inter.mp hx
    exact absurd (Γ_r.frozenLive hxf) (hH x hxH)
  · have hv := Γ_r.liveValid _ hab
    exact ⟨fun ha => hH a ha hv.1, fun hb => hH b hb hv.2⟩

theorem LftCtx.ofBCHidden_toBC {Γ_r : BC.LftCtx} {H : Finset Lifetime}
    (hH : ∀ x ∈ H, x ∉ Γ_r.live) : (LftCtx.ofBCHidden Γ_r H).toBC = Γ_r := by
  have h := LftCtx.ofBCHidden_hiddenCtxWf hH
  apply bcLftCtx_ext
  · rw [h.toBC_live]
    change (Γ_r.live ∪ H) \ H = Γ_r.live
    rw [Finset.union_sdiff_right, Finset.sdiff_eq_self_of_disjoint]
    exact Finset.disjoint_left.mpr (fun x hx hxH => hH x hxH hx)
  · rw [h.toBC_frozen]
    rfl
  · rw [h.toBC_constraints]
    rfl

/-- The inclusion of LLBC^α contexts with the same hidden lifetimes follows from the
    inclusion of their BC views. -/
theorem LftCtx.le_of_toBC_le {Γ Γ' : LftCtx} (hΓ : Γ.HiddenCtxWf) (hΓ' : Γ'.HiddenCtxWf)
    (hH : Γ.hidden = Γ'.hidden) (hle : BC.LftCtx.Le Γ.toBC Γ'.toBC) : Γ.Le Γ' := by
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun a b hab => ?_⟩, hH⟩
  · by_cases hxh : x ∈ Γ.hidden
    · exact hΓ'.1 (hH ▸ hxh)
    · exact hΓ'.live (hle.1 x (hΓ.toBC_live_iff.mpr ⟨hx, hxh⟩))
  · have hx' : x ∈ Γ.toBC.frozen := by rw [hΓ.toBC_frozen]; exact hx
    have := hle.2.1 x hx'
    rwa [hΓ'.toBC_frozen] at this
  · induction hab with
    | refl he => exact .refl he
    | @assum α β hc =>
        have hc' : (⟨α, β⟩ : LftConstraint) ∈ Γ.toBC.constraints := by
          rw [hΓ.toBC_constraints]; exact hc
        refine hΓ'.lftLe (hle.2.2 _ _ (.assum hc')) ?_
        intro z hz he
        cases he
        exact (hΓ.2.2 α β hc).1 (hH ▸ hz)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | @deadLe a b hd =>
        cases hd with
        | empty => exact .deadLe .empty
        | @mem x hx =>
            have hxh : x ∉ Γ.hidden := fun hxh => hx (hΓ.1 hxh)
            refine hΓ'.lftLe (hle.2.2 _ _ (.deadLe (.mem fun hl => hx (hΓ.live hl)))) ?_
            intro z hz he
            cases he
            exact hxh (hH ▸ hz)

/-- Without hidden lifetimes on either side, an unsealed caller resumes in its own
    context after a call: `Γ ◁ Γ' = Γ`. -/
theorem LftCtx.retake_eq_self {Γ Γ' : LftCtx} (hH : Γ.hidden = ∅) (hH' : Γ'.hidden = ∅)
    (hseal : Γ.sealed = false) : Γ.retake Γ' = Γ := by
  obtain ⟨Γb, H, s⟩ := Γ
  simp only at hH hseal
  subst hH hseal
  have hrec : Γb.frozen ⊆ Γb.live ∧
      ∀ c ∈ Γb.constraints, c.shorter ∈ Γb.live ∧ c.longer ∈ Γb.live :=
    ⟨Γb.frozenLive, Γb.liveValid⟩
  simp only [LftCtx.retake, hH', Finset.sdiff_empty, Finset.union_empty, bcLftCtxRecord,
    dif_pos hrec]

/-- The target context of LLBCα's Reorg-Subtype-Exists satisfies the first point of
    `hidden_wf`: the revealed lifetimes `Β` leave the hidden set, the hidden lifetimes
    `Α` (live in `toBC(Γ)`, not frozen, unconstrained but for reflexive constraints, which
    the record drops) join it, and the new lower bounds `𝒞` relate visible lifetimes to `Β`. -/
theorem LftCtx.HiddenCtxWf.subtypeExists {Γ Γ₁ : LftCtx} {Α Β : Finset Lifetime}
    {C : Finset LftConstraint} (h : Γ.HiddenCtxWf) (hΑ : Α ⊆ Γ.toBC.live)
    (hΑfrozen : Α ∩ Γ.frozen = ∅) (hΒ : Β ⊆ Γ.hidden)
    (hC : (↑C : Set LftConstraint) ⊆
      {c | ∃ «λ» ∈ Γ.toBC.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩})
    (hrec : Γ₁.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ C)
      ((Γ.hidden \ Β) ∪ Α)) :
    Γ₁.HiddenCtxWf := by
  obtain ⟨hL, hF, hK, hH⟩ := hrec
  have hlive := h.toBC_live
  have hΑvis : ∀ x ∈ Α, x ∈ Γ.live ∧ x ∉ Γ.hidden := fun x hx => by
    have hx' := hΑ hx
    rw [hlive, Finset.mem_sdiff] at hx'
    exact hx'
  refine ⟨?_, ?_, ?_⟩
  · rw [hH, hL]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact h.1 (Finset.mem_sdiff.mp hx).1
    · exact (hΑvis x hx).1
  · rw [hH, hF]
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨hxH, hxF⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hxH with hxH | hxΑ
    · have hm : x ∈ Γ.hidden ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxH).1, hxF⟩
      rw [h.2.1] at hm
      exact Finset.notMem_empty x hm
    · have hm : x ∈ Α ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hxΑ, hxF⟩
      rw [hΑfrozen] at hm
      exact Finset.notMem_empty x hm
  · intro α β hc
    rw [hK] at hc
    rw [hH]
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨hc, hαΑ, hβΑ⟩ := Finset.mem_filter.mp hc
      obtain ⟨hαH, hβH⟩ := h.2.2 α β hc
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hαH (Finset.mem_sdiff.mp hm).1
        · exact hαΑ hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hβH (Finset.mem_sdiff.mp hm).1
        · exact hβΑ hm
    · obtain ⟨l, hl, b, hb, heq⟩ := hC (Finset.mem_coe.mpr hc)
      obtain ⟨rfl, rfl⟩ := LftConstraint.mk.inj heq
      obtain ⟨hlvis, hlΑ⟩ := Finset.mem_sdiff.mp hl
      rw [hlive, Finset.mem_sdiff] at hlvis
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact hlvis.2 (Finset.mem_sdiff.mp hm).1
        · exact hlΑ hm
      · rcases Finset.mem_union.mp hm with hm | hm
        · exact (Finset.mem_sdiff.mp hm).2 hb
        · exact (hΑvis _ hm).2 (hΒ hb)

/-- `hidden_wf` after LLBCα's Reorg-Subtype-Exists (`Γ₁` as in the rule), for an
    environment step that reveals `Β` (the lists of the result avoid `Β`, the other lists
    are kept or dropped, `Ω₁`) and then hides `Α` (fresh lifetimes of `Α` per binding,
    pairwise disjoint between positions, `Ω'`), when the named BC views of the result
    avoid the new hidden set. -/
theorem Env.HiddenWf.subtypeExists {Γ Γ₁ : LftCtx} {Α Β : Finset Lifetime}
    {C : Finset LftConstraint} {Ω Ω₁ Ω' : Env} (hhid : Env.HiddenWf Γ Ω)
    (hΑ : Α ⊆ Γ.toBC.live) (hΑfrozen : Α ∩ Γ.frozen = ∅) (hΒ : Β ⊆ Γ.hidden)
    (hC : (↑C : Set LftConstraint) ⊆
      {c | ∃ «λ» ∈ Γ.toBC.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩})
    (hrec : Γ₁.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ C)
      ((Γ.hidden \ Β) ∪ Α))
    (hkept : List.Forall₂ (fun s t : Binder × Value => Value.ListsKept s.2 t.2)
      Ω.bindings Ω₁.bindings)
    (hreveal : ∀ (i : Nat) (v : Value), Ω₁.lookup i = some v → ∀ z ∈ v.hiddenLists, z ∉ Β)
    (A : Nat → Finset Lifetime) (hA : ∀ i, A i ⊆ Α)
    (hAdisj : ∀ i j, j ≠ i → ∀ z, z ∈ A i → z ∈ A j → False)
    (hhide : ∀ (i : Nat) (v' : Value), Ω'.lookup i = some v' →
      ∃ v, Ω₁.lookup i = some v ∧ v'.ListsWf ∧ v'.hiddenLists ⊆ v.hiddenLists ∪ A i)
    (hnamed : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.bindings →
      v.toBC.lifetimes ∩ Γ₁.hidden = ∅) :
    Env.HiddenWf Γ₁ Ω' := by
  have hctx₁ := hhid.ctxWf.subtypeExists hΑ hΑfrozen hΒ hC hrec
  have hlive := hhid.ctxWf.toBC_live
  have hΑH : ∀ z ∈ Α, z ∉ Γ.hidden \ Β := fun z hz hm => by
    have hz' := hΑ hz
    rw [hlive, Finset.mem_sdiff] at hz'
    exact hz'.2 (Finset.mem_sdiff.mp hm).1
  have hlists := Env.ListsIn.hide (Env.ListsIn.reveal hhid.2.1 hkept hreveal) hΑH A hA hAdisj
    hhide
  rw [← hrec.2.2.2] at hlists
  exact ⟨hctx₁, hlists, hnamed⟩

end BorrowCheck.LLBCA

end
