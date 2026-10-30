/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstFix — extended subtyping and forgettability
  along a compatible lifetime substitution `σ` (`LftSubstCompat σ Γ.ctx`) in an extended
  context `Γ` which may bind and consume lifetimes, when `σ` fixes the forbidden lifetimes of
  `Γ` and sends no other lifetime among them (`LftFixIso σ Γ.forbidden`). The lifetime context
  is substituted (`BC.LftCtx.substLifetimesTight`), the bindable and consumed sets are kept.

  This generalizes `BC.ExtSubtype.substCompat_ext` (`ExtSubstCompat.lean`, contexts binding
  and consuming nothing) to the contexts of the chains of LLBC^α typing and forgettability,
  which bind hidden lifetimes. It covers the collapse of Reorg-CollapseLifetimes, which
  identifies no lifetime with a hidden one. The function-pointer premises are `fnptr`
  derivations in contexts binding nothing, transported by `BC.ExtSubtype.collapse_fnptr`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstCompat
public import BorrowCheck.BC.Proofs.ExtCollapse

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

variable {σ : Lifetime → Lifetime}

/-- `σ` fixes every lifetime of `F` and sends no other lifetime into `F`. Proof-only. -/
def LftFixIso (σ : Lifetime → Lifetime) (F : Finset Lifetime) : Prop :=
  ∀ x, x ∈ F ∨ σ x ∈ F → σ x = x

namespace LftFixIso

variable {F F' : Finset Lifetime}

theorem fix (h : LftFixIso σ F) {x : Lifetime} (hx : x ∈ F) : σ x = x := h x (Or.inl hx)

theorem mem_iff (h : LftFixIso σ F) {x : Lifetime} : σ x ∈ F ↔ x ∈ F := by
  constructor
  · intro hx
    rw [← h x (Or.inr hx)]
    exact hx
  · intro hx
    rw [h.fix hx]
    exact hx

theorem mono (h : LftFixIso σ F) (hs : F' ⊆ F) : LftFixIso σ F' :=
  fun x hx => h x (hx.imp (fun h' => hs h') (fun h' => hs h'))

theorem image_eq (h : LftFixIso σ F) {S : Finset Lifetime} (hS : S ⊆ F) : S.image σ = S := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [h.fix (hS hy)]
    exact hy
  · intro hx
    exact ⟨x, hx, h.fix (hS hx)⟩

/-- An element of `F` is live in the tight image of a context exactly when it is live in the
    context. -/
theorem mem_tight_live (h : LftFixIso σ F) {Γ₀ : BC.LftCtx} [LftSubstCompat σ Γ₀]
    {x : Lifetime} (hx : x ∈ F) :
    x ∈ (BC.LftCtx.substLifetimesTight σ Γ₀).live ↔ x ∈ Γ₀.live := by
  change x ∈ BC.LftCtx.substSet σ Γ₀.live ↔ _
  rw [BC.LftCtx.mem_substSet]
  constructor
  · rintro ⟨-, hall⟩
    exact hall x (h.fix hx)
  · intro hl
    refine ⟨⟨x, hl, h.fix hx⟩, fun γ hγ => ?_⟩
    have hγF : σ γ ∈ F := hγ ▸ hx
    rw [← h γ (Or.inr hγF), hγ]
    exact hl

end LftFixIso

/-- `Γ` with the lifetime context `Γ₀`, binding and consuming as `Γ`. Proof-only. -/
def _root_.BorrowCheck.BC.ExtLftCtx.withLftCtx (Γ : BC.ExtLftCtx) (Γ₀ : BC.LftCtx) :
    BC.ExtLftCtx :=
  ⟨Γ₀, Γ.exists, Γ.consumed⟩

namespace FixCtx

variable {F : Finset Lifetime}

theorem notForbidden {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    (Γ.withLftCtx Γ₀).NotForbidden (α.map σ) := by
  intro a ha hm
  rcases α with _ | x
  · cases ha
  · simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    exact hα x rfl (h.mem_iff.mp hm)

theorem noForbidden {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) {Γ₀ : BC.LftCtx}
    {τ : BC.Value} (hτ : Γ.NoForbidden τ) :
    (Γ.withLftCtx Γ₀).NoForbidden (τ.substLifetimes σ) := by
  unfold BC.ExtLftCtx.NoForbidden at hτ ⊢
  rw [BC.Value.lifetimes_substLifetimes]
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy₁
  exact Finset.notMem_empty x (hτ ▸ Finset.mem_inter.mpr ⟨hx, h.mem_iff.mp hy₂⟩)

theorem seal_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) :
    LftFixIso σ Γ.seal.forbidden :=
  h.mono (by simp [BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden])

theorem restrict_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) (α : Option Lifetime) :
    LftFixIso σ (Γ.restrict α).forbidden := by
  refine h.mono fun x hx => ?_
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.restrict, Finset.mem_union,
    Finset.mem_filter] at hx ⊢
  tauto

theorem kill_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) (α : Option Lifetime) :
    LftFixIso σ (Γ.kill α).forbidden := by
  refine h.mono fun x hx => ?_
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, Finset.mem_union,
    Finset.mem_inter] at hx ⊢
  tauto

theorem withExists_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) {Y : Finset Lifetime}
    (hY : Y ⊆ Γ.exists) : LftFixIso σ (Γ.withExists Y).forbidden := by
  refine h.mono fun x hx => ?_
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl (hY hx)
  · exact Or.inr hx

theorem split_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden) {Γs : List BC.ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < Γs.length) : LftFixIso σ Γs[k].forbidden := by
  refine h.mono fun x hx => ?_
  have hsub : Γs[k].exists ⊆ Γ.exists := fun y hy =>
    hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
  have hc := hs.2.2.2 ⟨k, hk⟩
  simp only [Fin.getElem_fin] at hc
  simp only [BC.ExtLftCtx.forbidden, Finset.mem_union] at hx ⊢
  rw [hc] at hx
  simp only [Finset.mem_union, Finset.mem_sdiff] at hx
  rcases hx with hx | hx | ⟨hx, -⟩
  · exact Or.inl (hsub hx)
  · exact Or.inr hx
  · exact Or.inl hx

theorem split {Γ : BC.ExtLftCtx} {Γs : List BC.ExtLftCtx} (hs : Γ.Split Γs) (Γ₀ : BC.LftCtx) :
    (Γ.withLftCtx Γ₀).Split (Γs.map (fun Γk => Γk.withLftCtx Γ₀)) := by
  obtain ⟨_, hsub, hdisj, hcons⟩ := hs
  have hget : ∀ k : Fin (Γs.map (fun Γk => Γk.withLftCtx Γ₀)).length,
      (Γs.map (fun Γk => Γk.withLftCtx Γ₀))[k] =
        (Γs[k.1]'(by simpa using k.2)).withLftCtx Γ₀ := fun k => List.getElem_map ..
  refine ⟨fun k => ?_, ?_, fun k j hkj => ?_, fun k => ?_⟩
  · rw [hget]
    rfl
  · intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
    rw [hget] at hk
    exact hsub (Finset.mem_biUnion.mpr ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _, hk⟩)
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun h =>
      hkj (Fin.ext (by simpa using congrArg Fin.val h))
    rw [hget, hget]
    exact hdisj ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
  · rw [hget]
    exact hcons ⟨k.1, by simpa using k.2⟩

theorem restrict {Γ : BC.ExtLftCtx} {Γ₀ Γ₀' : BC.LftCtx} {α : Option Lifetime}
    (hle : ∀ γ ∈ Γ.exists, BC.LftLe Γ₀' (α.map σ) (some γ) ↔ BC.LftLe Γ.ctx α (some γ))
    (hΓ₀ : Γ₀ = Γ₀') :
    (Γ.restrict α).withLftCtx Γ₀ = (Γ.withLftCtx Γ₀').restrict (α.map σ) := by
  subst hΓ₀
  simp only [BC.ExtLftCtx.restrict, BC.ExtLftCtx.withLftCtx, BC.ExtLftCtx.mk.injEq, true_and]
  refine ⟨Finset.filter_congr fun γ hγ => (hle γ hγ).symm, ?_⟩
  congr 1
  exact Finset.filter_congr fun γ hγ => not_congr (hle γ hγ).symm

theorem kill {Γ : BC.ExtLftCtx} {Γ₀ Γ₀' : BC.LftCtx} {α : Option Lifetime}
    (hlive : ∀ x ∈ Γ.exists, x ∈ Γ₀.live ↔ x ∈ (Γ.ctx.kill α).live)
    (hΓ₀ : Γ₀ = Γ₀'.kill (α.map σ)) :
    (Γ.kill α).withLftCtx Γ₀ = (Γ.withLftCtx Γ₀').kill (α.map σ) := by
  simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.withLftCtx, BC.ExtLftCtx.mk.injEq, and_true]
  refine ⟨hΓ₀, ?_⟩
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hl⟩
    exact ⟨hx, hΓ₀ ▸ (hlive x hx).mpr hl⟩
  · rintro ⟨hx, hl⟩
    exact ⟨hx, (hlive x hx).mp (hΓ₀ ▸ hl)⟩

/-- The kill of the tight image, for a context whose forbidden lifetimes are fixed. -/
theorem kill_tight {Γ : BC.ExtLftCtx} [hc : LftSubstCompat σ Γ.ctx]
    (h : LftFixIso σ Γ.forbidden) (α : Option Lifetime) :
    (Γ.kill α).withLftCtx (BC.LftCtx.substLifetimesTight σ (Γ.ctx.kill α)
        (hc := LftSubstCompat.kill (Γ := Γ.ctx) α)) =
      (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).kill (α.map σ) :=
  kill (fun x hx => @LftFixIso.mem_tight_live σ _ h (Γ.ctx.kill α)
      (LftSubstCompat.kill (Γ := Γ.ctx) α) x (Finset.mem_union_left _ hx))
    (BC.LftCtx.substLifetimesTight_kill σ Γ.ctx α)

/-- The restriction of the tight image, for a context whose forbidden lifetimes are fixed. -/
theorem restrict_tight {Γ : BC.ExtLftCtx} [hc : LftSubstCompat σ Γ.ctx]
    (h : LftFixIso σ Γ.forbidden) (α : Option Lifetime) :
    (Γ.restrict α).withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx) =
      (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).restrict (α.map σ) := by
  refine restrict (fun γ hγ => ?_) rfl
  have hfix : σ γ = γ := h.fix (Finset.mem_union_left _ hγ)
  have := BC.LftLe.substLifetimesTight_iff (σ := σ) (Γ := Γ.ctx) (a := α) (b := some γ)
  rwa [Option.map_some, hfix] at this

/-- Retargeting the index filtered at a lifetime along `σ`. -/
theorem retarget_filterLe {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    [hc : LftSubstCompat σ Γ.ctx] {μ : Option Lifetime} {Α : BC.LftSet}
    {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx))
      ((BC.LftSet.filterLe Γ.ctx μ Α).image (Option.map σ)) m τ τ') :
    BC.ExtSubtype D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx))
      (BC.LftSet.filterLe (BC.LftCtx.substLifetimesTight σ Γ.ctx) (μ.map σ)
        (Α.image (Option.map σ))) m τ τ' :=
  h.retarget_alpha fun β hβ =>
    (BC.LftSet.filterLe_image_substCompat β hβ).elim (fun h => Or.inr (Or.inl h)) Or.inl

/-- Compatibility transported along an equality of lifetime contexts. -/
theorem compat_transport {Γ₀ Γ₁ : BC.LftCtx} (he : Γ₁ = Γ₀) [hc : LftSubstCompat σ Γ₀] :
    ∃ hc' : LftSubstCompat σ Γ₁,
      BC.LftCtx.substLifetimesTight σ Γ₁ (hc := hc') = BC.LftCtx.substLifetimesTight σ Γ₀ := by
  subst he
  exact ⟨hc, rfl⟩

/-- `ext_adt_lft_forgettable` along `σ`, for a context whose forbidden lifetimes are fixed. -/
theorem extAdtLftForgettable {D : BC.DeclCtx} {Γ : BC.ExtLftCtx} [LftSubstCompat σ Γ.ctx]
    (hF : LftFixIso σ Γ.forbidden) {T : String} {αs : List (Option Lifetime)}
    (h : BC.ExtAdtLftForgettable D Γ T αs) :
    BC.ExtAdtLftForgettable D (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)) T
      (αs.map (Option.map σ)) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hnf, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map (Option.map σ), by simpa only [List.length_map] using hlen,
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map, BC.ExtLftCtx.withLftCtx] using
      BC.LftComp.substLifetimesTight σ (Γ := Γ.ctx) (hcomp i hi)
  · simp only [List.length_map] at hi
    simpa only [List.getElem_map] using notForbidden hF (Γ₀ := BC.LftCtx.substLifetimesTight σ Γ.ctx)
      (hnf i hi)
  · simpa only [← BC.TypeDecl.lftArg_map (f := Option.map σ) rfl, BC.ExtLftCtx.withLftCtx] using
      BC.LftLe.substLifetimesTight σ (Γ := Γ.ctx) (hcons c hc)

theorem extendC_fix {Γ : BC.ExtLftCtx} (h : LftFixIso σ Γ.forbidden)
    (C : List BC.LftOptConstraint) : LftFixIso σ (Γ.extendC C).forbidden := by
  refine h.mono fun x hx => ?_
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend,
    Finset.mem_union, Finset.mem_inter] at hx ⊢
  tauto

theorem split_cast {Γ₁ Γ₂ : BC.ExtLftCtx} {Γs : List BC.ExtLftCtx} (e : Γ₁ = Γ₂)
    (h : Γ₁.Split Γs) : Γ₂.Split Γs :=
  e ▸ h

end FixCtx

/-- Compatibility survives adding constraints (and no lifetime) before the kill of an
    extension. -/
theorem LftSubstCompat.extendPre_nil {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (C : List BC.LftOptConstraint) : LftSubstCompat σ (Γ₀.extendPre [] C) where
  live := by
    intro γ δ hσ hδ
    have hδ' : BC.LftLive Γ₀ δ := by
      have := BC.LftCtx.mem_extendPre_live.mp hδ
      simp only [List.not_mem_nil, or_false] at this
      exact this
    exact BC.LftCtx.mem_extendPre_live.mpr (Or.inl (hc.live γ δ hσ hδ'))
  lftLe := by
    intro γ δ hσ
    rcases BC.LftLe.dead_or_of_constraints_subset (Γ' := Γ₀.extendPre [] C)
        (by intro k hk; simp only [BC.LftCtx.extendPre]; exact Finset.mem_union_left _ hk)
        (hc.lftLe γ δ hσ) with hd | hle
    · refine .deadLe (.mem fun hl => ?_)
      have := BC.LftCtx.mem_extendPre_live.mp hl
      simp only [List.not_mem_nil, or_false] at this
      exact (BC.LftDead.some_iff.mp hd) this
    · exact hle

/-- Compatibility survives adding constraints (and no lifetime) to a context. -/
theorem LftSubstCompat.extend_nil {Γ₀ : BC.LftCtx} (hc : LftSubstCompat σ Γ₀)
    (C : List BC.LftOptConstraint) : LftSubstCompat σ (Γ₀.extend [] C) := by
  rw [BC.LftCtx.extend_eq_killSet]
  exact (hc.extendPre_nil C).killSet _

theorem BC.LftOptConstraint.substLifetimes_leEach' (α : Option Lifetime) (γs : List Lifetime) :
    BC.LftOptConstraint.substLifetimes σ (BC.LftOptConstraint.leEach α γs) =
      BC.LftOptConstraint.leEach (α.map σ) (γs.map σ) := by
  simp only [BC.LftOptConstraint.substLifetimes, BC.LftOptConstraint.leEach, List.map_map,
    Function.comp_def, Option.map_some]

namespace FixCtx

/-- Adding constraints to a context whose forbidden lifetimes are fixed, along `σ`. -/
theorem extendC_tight {Γ : BC.ExtLftCtx} [hc : LftSubstCompat σ Γ.ctx]
    (hF : LftFixIso σ Γ.forbidden) (C : List BC.LftOptConstraint) :
    ∃ hc' : LftSubstCompat σ (Γ.extendC C).ctx,
      (Γ.extendC C).withLftCtx (BC.LftCtx.substLifetimesTight σ (Γ.extendC C).ctx (hc := hc')) =
        (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).extendC
          (BC.LftOptConstraint.substLifetimes σ C) := by
  have hpre := hc.extendPre_nil C
  have hc' : LftSubstCompat σ (Γ.extendC C).ctx := hc.extend_nil C
  have hT : BC.LftCtx.substLifetimesTight σ (Γ.extendC C).ctx (hc := hc') =
      (BC.LftCtx.substLifetimesTight σ Γ.ctx).extend [] (BC.LftOptConstraint.substLifetimes σ C) := by
    rw [hc'.tight_eq, hc.tight_eq]
    exact hpre.extend_subst
  refine ⟨hc', ?_⟩
  simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withLftCtx,
    BC.ExtLftCtx.mk.injEq, and_true]
  refine ⟨hT, ?_⟩
  ext x
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hl⟩
    refine ⟨hx, ?_⟩
    rw [← hT]
    exact (@LftFixIso.mem_tight_live σ _ hF (Γ.ctx.extend [] C) hc' x
      (Finset.mem_union_left _ hx)).mpr hl
  · rintro ⟨hx, hl⟩
    refine ⟨hx, ?_⟩
    rw [← hT] at hl
    exact (@LftFixIso.mem_tight_live σ _ hF (Γ.ctx.extend [] C) hc' x
      (Finset.mem_union_left _ hx)).mp hl

end FixCtx

/-- Every lifetime of a context is live in it. -/
theorem BC.LftCtx.mem_live_of_lifetimes {Ξ : BC.LftCtx} {x : Lifetime} (h : x ∈ Ξ.lifetimes) :
    x ∈ Ξ.live := by
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, Finset.mem_union,
    Finset.mem_image] at h
  rcases h with (h | h) | (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
  · exact h
  · exact Ξ.frozenLive h
  · exact (Ξ.liveValid c hc).1
  · exact (Ξ.liveValid c hc).2

theorem BC.LftCtx.mem_lifetimes_of_live {Ξ : BC.LftCtx} {x : Lifetime} (h : x ∈ Ξ.live) :
    x ∈ Ξ.lifetimes := by
  simp only [BC.LftCtx.lifetimes, Finset.mem_union]
  exact Or.inl (Or.inl h)

/-! ### The transport -/

theorem ExtSubtype.cast_ctx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (e : Γ₁ = Γ₂)
    (h : BC.ExtSubtype D Δ Γ₁ Α m τ τ') : BC.ExtSubtype D Δ Γ₂ Α m τ τ' :=
  e ▸ h

theorem ExtForgettable.cast_ctx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₁ Γ₂ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value} (e : Γ₁ = Γ₂)
    (h : BC.ExtForgettable D Δ Γ₁ μ Α inside τ) : BC.ExtForgettable D Δ Γ₂ μ Α inside τ :=
  e ▸ h

/-- The transport of extended subtyping along `σ`. Proof-only. -/
private def FixT (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (m : BC.ExtSubtypeMode) (v w : BC.Value) : Prop :=
  ∀ [LftSubstCompat σ Γ.ctx], LftFixIso σ Γ.forbidden →
    BC.ExtSubtype D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx))
      (Α.image (Option.map σ)) (m.substLifetimes σ) (v.substLifetimes σ) (w.substLifetimes σ)

/-- The transport of variance-indexed extended subtyping along `σ`. Proof-only. -/
private def FixTV (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (m : BC.ExtSubtypeMode) (p : BC.Variance) (v w : BC.Value) : Prop :=
  ∀ [LftSubstCompat σ Γ.ctx], LftFixIso σ Γ.forbidden →
    BC.ExtSubtypeV D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx))
      (m.substLifetimes σ) p (v.substLifetimes σ) (w.substLifetimes σ)

/-- The transport of extended forgettability along `σ`. Proof-only. -/
private def FixF (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (σ : Lifetime → Lifetime)
    (Γ : BC.ExtLftCtx) (μ : Option Lifetime) (Α : BC.LftSet) (inside : Bool) (v : BC.Value) :
    Prop :=
  ∀ [LftSubstCompat σ Γ.ctx], LftFixIso σ Γ.forbidden →
    BC.ExtForgettable D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)) (μ.map σ)
      (Α.image (Option.map σ)) inside (v.substLifetimes σ)

private theorem list_map_fix {F : Finset Lifetime} (hF : LftFixIso σ F) {γs : List Lifetime}
    (hγ : γs.toFinset ⊆ F) : γs.map σ = γs := by
  conv_rhs => rw [← List.map_id γs]
  exact List.map_congr_left fun γ h => hF.fix (hγ (List.mem_toFinset.mpr h))

/-- **Extended subtyping and forgettability along a compatible substitution fixing the
    forbidden lifetimes**, moving finitely many lifetimes, in every mode: the enclosing
    shared-loan set, the innermost forgotten borrow and the lifetime of a `shared-exists(ρ^?)`
    mode are substituted with the types. -/
private theorem BC.ExtSubtype.substFix_all {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x) :
    (∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
      (_ : BC.ExtSubtype D Δ Γ Α m τ τ'), FixT D Δ σ Γ Α m τ τ') ∧
    (∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
      {τ : BC.Value} (_ : BC.ExtForgettable D Δ Γ μ Α inside τ),
      FixF D Δ σ Γ μ Α inside τ) := by
  refine ⟨@BC.ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => FixT D Δ σ Γ Α m τ τ')
      (fun Γ m p τ τ' _ => FixTV D Δ σ Γ m p τ τ')
      (fun Γ μ Α inside τ _ => FixF D Δ σ Γ μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @BC.ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => FixT D Δ σ Γ Α m τ τ')
      (fun Γ m p τ τ' _ => FixTV D Δ σ Γ m p τ τ')
      (fun Γ μ Α inside τ _ => FixF D Δ σ Γ μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ hnf hc hF
    subst he₀ he₁
    exact .refl rfl rfl (FixCtx.noForbidden hF hnf)
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀ he₁ hc hF
    subst he₀ he₁
    simpa [BC.Value.substLifetimes, BC.Literal.Val.toType] using
      (BC.ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := Γ.withLftCtx _) (Α := _) (m := _)
        (lit := lit) rfl rfl)
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ hc hF
    exact .transRule (@ih₀ hc (FixCtx.seal_fix hF)) (@ih₁ hc (FixCtx.seal_fix hF))
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hnf _ _ ihp ihc hc hF
    subst he₀ he₁
    have hsp := @ihp hc (FixCtx.seal_fix hF)
    have hsc := @ihc hc hF
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hge)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩ hsp
      (FixCtx.retarget_filterLe hsc)
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hge hnf _ ih hc hF
    subst he₀ he₁
    have hs := @ih hc (FixCtx.seal_fix hF)
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_share'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hge)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩ hs
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hc hF
    subst he₀ he₁
    have hs := @ih hc (FixCtx.seal_fix hF)
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl rfl (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩ hs
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hα hβ hnf _ _ ihp ihf hc hF
    subst he₀ he₁
    have hsp := @ihp hc (FixCtx.seal_fix hF)
    have hsf := @ihf hc (FixCtx.seal_fix hF)
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrow rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hβ)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2.1, FixCtx.notForbidden hF hnf.2.2.2⟩
      (FixCtx.retarget_filterLe (Γ := Γ.seal) (hc := hc) hsp) hsf
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hm hd hnf hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowActivate rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) (FixCtx.notForbidden hF hnf)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ hnf hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resBorrowRight rfl rfl ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ hnf _ _ _ ihp ihc
      ihf hc hF
    subst he₀ he₁
    have hsp := @ihp hc (FixCtx.seal_fix hF)
    have hsc := @ihc hc hF
    have hsf := @ihf hc (FixCtx.seal_fix hF)
    rw [Finset.image_empty, ← BC.ExtSubtypeMode.substLifetimes_strict'] at hsp
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hsc hsf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoan rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hβ)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2.1, FixCtx.notForbidden hF hnf.2.2.2⟩
      hsp (FixCtx.retarget_filterLe hsc) hsf
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ hm hd hle hnf hcf _ _ ih ihf hc hF
    subst he₀ he₁
    have hfg := @ih hc hF
    have hfut := @ihf hc (FixCtx.seal_fix hF)
    rw [Finset.image_empty, Option.map_none] at hfg
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hfut
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hfg ⊢
    exact .resLoanActivate rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩
      (BC.Compat.substLifetimes σ hcf) hfg hfut
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd hnf hnp hnc hpc hcf hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .resLoanDeadRight rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hd) (FixCtx.notForbidden hF hnf)
      (FixCtx.noForbidden hF hnp) (FixCtx.noForbidden hF hnc) (BC.Compat.substLifetimes σ hpc)
      (BC.Compat.substLifetimes σ hcf)
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hc hF
    subst he₀ he₁
    have hin := @ih hc (FixCtx.restrict_fix hF α)
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl rfl (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩ ?_
    rw [← FixCtx.restrict_tight hF α]
    exact hin
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hm hmem hle hnf _ ih hc hF
    subst he₀ he₁
    have hin := @ih hc (FixCtx.restrict_fix hF α)
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoanSubsumed rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (Finset.mem_image_of_mem _ hmem) (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩ ?_
    rw [← FixCtx.restrict_tight hF α]
    exact hin
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ _ ih hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .box rfl rfl (@ih hc hF)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ he₁ _ hcb hfn ihforget hc hF
    subst he₀ he₁
    have hf := @ihforget hc hF
    rw [Option.map_none] at hf
    simp only [BC.Value.substLifetimes]
    refine .bot rfl rfl hf (BC.Compat.substLifetimes σ hcb)
      (BC.ExtSubtypeMode.substLifetimes_fnptr_imp (fun hm => ?_))
    obtain ⟨τ'', rfl⟩ := hfn hm
    exact ⟨τ''.substLifetimes σ, by simp only [BC.Value.substLifetimes]⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hc hF
    subst he₀ he₁
    have hs := @ih hc hF
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanDeadLeft rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hdead) hs
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hdead _ ih hc hF
    subst he₀ he₁
    have hin := @ih hc (FixCtx.restrict_fix hF α)
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoanDeadLeft rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (BC.LftDead.substLifetimesTight σ hdead) ?_
    rw [← FixCtx.restrict_tight hF α]
    exact hin
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hnf _ _ ih ihforget hc hF
    subst he₀ he₁
    have hs := @ih (LftSubstCompat.kill (Γ := Γ.ctx) α)
      (FixCtx.kill_fix (FixCtx.seal_fix hF) α)
    have hf := @ihforget hc hF
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    rw [Option.map_none] at hf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .mutLoanRight rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
      (FixCtx.notForbidden hF hnf) ?_ hf
    exact ExtSubtype.cast_ctx
      (FixCtx.kill_tight (Γ := Γ.seal) (hc := hc) (FixCtx.seal_fix hF) α) hs
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hc hF
    subst he₀ he₁
    have hs := @ih hc (FixCtx.seal_fix hF)
    rw [← BC.ExtSubtypeMode.substLifetimes_strict'] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoanSame rfl rfl (FixCtx.notForbidden hF hnf) hs
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hc hF
    subst he₀ he₁
    have hin := @ih hc (FixCtx.restrict_fix hF α)
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoanRight rfl rfl (FixCtx.notForbidden hF hnf) ?_
    rw [← FixCtx.restrict_tight hF α]
    exact hin
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    refine .tuple rfl rfl (by simpa using hlen) (FixCtx.split hsplit _) (by simpa using hlenΓ)
      (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq i (by omega))
    have hs := @ih i hi₀ hc' (FixCtx.split_fix hF hsplit i (by omega))
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hlft hnfα hnfτ _ ih hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
      (fun i hi => ?_) (fun j hj => ?_) (fun j hj => ?_)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map, BC.ExtLftCtx.withLftCtx] using
        BC.LftComp.substLifetimesTight σ (Γ := Γ.ctx) (hlft i hi₀)
    · have hi₀ : i < αs.length := by simpa using hi
      simpa only [List.getElem_map] using
        (⟨FixCtx.notForbidden hF (hnfα i hi₀).1, FixCtx.notForbidden hF (hnfα i hi₀).2⟩ :
          (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).NotForbidden
              (αs[i].map σ) ∧
            (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).NotForbidden
              ((αs'[i]'(by omega)).map σ))
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        (⟨FixCtx.noForbidden hF (hnfτ j hj₀).1, FixCtx.noForbidden hF (hnfτ j hj₀).2⟩ :
          (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).NoForbidden
              (τs[j].substLifetimes σ) ∧
            (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).NoForbidden
              ((τs'[j]'(by omega)).substLifetimes σ))
    · have hj₀ : j < τs.length := by simpa using hj
      have hs := @ih j hj₀ hc (FixCtx.seal_fix hF)
      rw [BC.TypeDecl.extAdtMode_strict_substLifetimes] at hs
      rw [List.getElem_map, List.getElem_map]
      exact hs
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' Γs he₀ he₁ hlenτ hcompat hlenυ hsplit hlenΓ _ ih hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ)
      (FixCtx.split hsplit _) (by simpa using hlenΓ) (fun k hk => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hc' (FixCtx.split_fix hF hsplit k (by omega))
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcompat hn hex
      hγ hnd hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hc hF
    subst he₀ he₁ hf
    have hγfix : γs.map σ = γs :=
      list_map_fix hF (hγ.trans Finset.subset_union_left)
    have hτf : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))
        (γs.map some) =
        (T_d.fieldTypes n αs' τs' (γs.map some)).map (BC.Value.substLifetimes σ) := by
      have h := BC.TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (σ := σ) (n := n) (αs := αs')
        (τs := τs') (γs := γs.map some) rfl
      rwa [List.map_map, show (Option.map σ ∘ some) = (some ∘ σ) from rfl, ← List.map_map,
        hγfix] at h
    have hFX : LftFixIso σ (Γ.withExists (Γ.exists \ γs.toFinset)).forbidden :=
      FixCtx.withExists_fix hF Finset.sdiff_subset
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun j hj => ?_)
      hn hex hγ hnd (fun i hi => ?_) (fun j hj => ?_) hτf (by simpa using hlenυ)
      (FixCtx.split hsplit _) (by simpa using hlenΓ) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length := by simpa using hk'
      obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (Γ₀ := Γ.ctx) (hc := hc)
        (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ hc' (FixCtx.split_fix hFX hsplit k (by omega))
      rw [he] at hs
      simp only [List.getElem_map] at hs ⊢
      exact hs
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hone hlenτ hcompat hex hγ
      hnd hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hc hF
    subst he₀ he₁ hf
    have hγfix : γs.map σ = γs :=
      list_map_fix hF (hγ.trans Finset.subset_union_left)
    have hτf : T_d.fieldTypes 0 (αs.map (Option.map σ)) (τs.map (BC.Value.substLifetimes σ))
        (γs.map some) =
        (T_d.fieldTypes 0 αs τs (γs.map some)).map (BC.Value.substLifetimes σ) := by
      have h := BC.TypeDecl.fieldTypes_substLifetimes (T_d := T_d) (σ := σ) (n := 0) (αs := αs)
        (τs := τs) (γs := γs.map some) rfl
      rwa [List.map_map, show (Option.map σ ∘ some) = (some ∘ σ) from rfl, ← List.map_map,
        hγfix] at h
    have hFX : LftFixIso σ (Γ.withExists (Γ.exists \ γs.toFinset)).forbidden :=
      FixCtx.withExists_fix hF Finset.sdiff_subset
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adtStruct rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ)
      (fun j hj => ?_) hex hγ hnd (fun i hi => ?_) (fun j hj => ?_) hτf (by simpa using hlenυ)
      (FixCtx.split hsplit _) (by simpa using hlenΓ) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi))
    · simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes 0 αs τs (γs.map some)).length := by simpa using hk'
      obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (Γ₀ := Γ.ctx) (hc := hc)
        (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ hc' (FixCtx.split_fix hFX hsplit k (by omega))
      rw [he] at hs
      simp only [List.getElem_map] at hs ⊢
      exact hs
  case fnPtr =>
    intro Γ Γ₁ Γ₂ Γ₃ Α m τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁
      hlen hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _ hc hF
    subst hΓ₁ hΓ₂ hΓ₃
    unfold BC.Value.replaceDead at hv₀ hv₁
    /- The premises are `fnptr` derivations in contexts binding nothing; they are transported
       by `BC.ExtSubtype.collapse_fnptr`, along a morphism choosing fresh lifetimes at the
       target (`BC.LftMorph.fnPtr_inst_step`). When `γ` is a bindable lifetime of `Γ`, it is
       also forbidden in the premises, and the morphism is post-composed with a redirection
       of `γ` (dead at the target) to a fresh lifetime. -/
    have hmorph := LftSubstCompat.lftMorph hc hcof
    have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
        A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
      Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
    have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
        x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Or.inr h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_union_right _ h)
    have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
      hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
    have hfr₀ : BC.Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes) := BC.Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem =>
      hfr.not_mem hβ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hβZ : ∀ β ∈ βs, β ∉ Γ.forbidden := fun β hβ hmem => hfr.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) hmem)))
    have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪ τ_fn.allLifetimes ∪
        τ'_fn.allLifetimes := fun hmem =>
      hδ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.forbidden)) hmem)
    have hδZ : δ ∉ Γ.forbidden := fun hmem => hδ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')).lifetimes) hmem)))
    obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
      hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'Z₀, hδ'Z₀, hβ'Z₀, hσ₂Z⟩ :=
      hmorph.fnPtr_inst_step hγ₀ hv₀ hv₁ hfr₀ hC' hδ₀ hιlive hsat (Z := Γ.forbidden.erase γ)
        (Finset.notMem_erase γ _) (fun β hβ h => hβZ β hβ (Finset.mem_of_mem_erase h))
        (fun h => hδZ (Finset.mem_of_mem_erase h)) Γ.forbidden
    have hγ'F : γ' ∉ Γ.forbidden := fun h => hγ'Z₀ (Finset.mem_union_right _ h)
    have hδ'F : δ' ∉ Γ.forbidden := fun h => hδ'Z₀ (Finset.mem_union_right _ h)
    have hβ'F : ∀ β ∈ βs', β ∉ Γ.forbidden := fun β hβ h =>
      hβ'Z₀ β hβ (Finset.mem_union_right _ h)
    have hγ'' : γ' ∉ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).lifetimes ∪
        (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes :=
      fun hmem => by
        rcases hsplit₃ (A := (BC.LftCtx.substLifetimesTight σ Γ.ctx).lifetimes)
          (Y := Γ.consumed) hmem with h | h
        · exact hγ' h
        · exact hγ'F (Finset.mem_union_right _ h)
    have hfr'' : BC.Fresh n' βs'
        (((Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).seal.freshBelow γ').lifetimes ∪
          (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes) :=
      BC.Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        rcases hsplit₃ (A := ((BC.LftCtx.substLifetimesTight σ Γ.ctx).freshBelow γ').lifetimes)
          (Y := Γ.forbidden) hmem with h | h
        · exact hfr'.not_mem hβ h
        · exact hβ'F β hβ h
    have hδ'' : δ' ∉ (((Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).seal.freshBelow
        γ').extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (τ_fn.substLifetimes σ).allLifetimes ∪ (τ'_fn.substLifetimes σ).allLifetimes :=
      fun hmem => by
        rcases hsplit₃ (A := (((BC.LftCtx.substLifetimesTight σ Γ.ctx).freshBelow γ').extend βs'
          (BC.LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γ.forbidden) hmem
          with h | h
        · exact hδ' h
        · exact hδ'F h
    have hX₃ : (((Γ.seal.freshBelow γ).extend βs
        (BC.LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).exists = ∅ := by
      simp [BC.ExtLftCtx.freshBelow, BC.ExtLftCtx.extend, BC.ExtLftCtx.seal]
    -- `γ`, when forbidden, is dead at the target
    have hγlive : γ ∈ Γ.forbidden → γ ∉ ((((BC.LftCtx.substLifetimesTight σ Γ.ctx).freshBelow
        γ').extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ').live := by
      intro hγF h
      have hγT : γ ∉ (BC.LftCtx.substLifetimesTight σ Γ.ctx).live := fun h => by
        obtain ⟨⟨y, hy, hyγ⟩, -⟩ := (BC.LftCtx.mem_substSet _ _ _).mp h
        have hfix : σ y = y := hF y (Or.inr (hyγ ▸ hγF))
        rw [hfix] at hyγ
        subst hyγ
        exact hγ₀ (Finset.mem_union_left _ (Finset.mem_union_left _
          (BC.LftCtx.mem_lifetimes_of_live hy)))
      simp only [BC.LftCtx.freshBelow, Finset.mem_insert] at h
      rcases h with h | h
      · exact hδ'F (h ▸ hγF)
      · rcases BC.LftCtx.mem_extend_live h with h | h
        · simp only [Finset.mem_insert] at h
          rcases h with h | h
          · exact hγ'F (h ▸ hγF)
          · exact hγT h
        · exact hβ'F γ h hγF
    have hok : ∀ σ₃ : Lifetime → Lifetime,
        BC.LftMorph (Option.map σ₃)
          (((Γ.ctx.freshBelow γ).extend βs (BC.LftVarConstraint.openFree (βs.map some) C')).freshBelow
            δ)
          ((((BC.LftCtx.substLifetimesTight σ Γ.ctx).freshBelow γ').extend βs'
            (BC.LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') →
        (∀ x, x ∉ Γ.forbidden → σ₃ x ∉ Γ.forbidden) →
        BC.ExtLftCtx.CollapseOk σ₃ (((Γ.seal.freshBelow γ).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
          ((((Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).seal.freshBelow γ').extend βs'
            (BC.LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') :=
      fun σ₃ hm hx => ⟨hm, by simp [BC.ExtLftCtx.freshBelow, BC.ExtLftCtx.extend,
        BC.ExtLftCtx.seal], fun x hx' => hx', hx⟩
    have key : ∃ σ₃ : Lifetime → Lifetime,
        BC.ExtLftCtx.CollapseOk σ₃ (((Γ.seal.freshBelow γ).extend βs
          (BC.LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
          ((((Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)).seal.freshBelow γ').extend βs'
            (BC.LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') ∧
        ∀ v : BC.Value, (γ ∈ Γ.forbidden → γ ∉ (v.substLifetimes σ₂).allLifetimes) →
          v.substLifetimes σ₃ = v.substLifetimes σ₂ := by
      by_cases hγF : γ ∈ Γ.forbidden
      case neg =>
        refine ⟨σ₂, hok σ₂ hm₂ fun x hx => ?_, fun v _ => rfl⟩
        rcases hσ₂Z x (fun h => hx (Finset.mem_of_mem_erase h)) with h | ⟨y, hy, h⟩
        · rw [h]
          exact hγ'F
        · rw [h]
          intro hσy
          have hyF : y ∈ Γ.forbidden := hF.mem_iff.mp hσy
          by_cases hyγ : y = γ
          · exact hγF (hyγ ▸ hyF)
          · exact hy (Finset.mem_erase.mpr ⟨hyγ, hyF⟩)
      case pos =>
        obtain ⟨ω, hω⟩ := Infinite.exists_notMem_finset
          (((((BC.LftCtx.substLifetimesTight σ Γ.ctx).freshBelow γ').extend βs'
            (BC.LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ').lifetimes ∪
            Γ.forbidden)
        rw [Finset.mem_union, not_or] at hω
        have hred := BC.LftMorph.redirect (BC.Ctx.Le.refl _)
          (fun h => hγlive hγF (BC.LftCtx.mem_live_of_lifetimes h)) hω.1
        refine ⟨(fun x => if x = γ then ω else x) ∘ σ₂, hok _ ?_ fun x hx => ?_,
          fun v hv => ?_⟩
        · have hcomp := hm₂.comp hred
          rwa [Option.map_comp_map] at hcomp
        · show (if σ₂ x = γ then ω else σ₂ x) ∉ Γ.forbidden
          split_ifs with hxγ
          · exact hω.2
          · rcases hσ₂Z x (fun h => hx (Finset.mem_of_mem_erase h)) with h | ⟨y, hy, h⟩
            · rw [h]
              exact hγ'F
            · rw [h]
              intro hσy
              have hyF : y ∈ Γ.forbidden := hF.mem_iff.mp hσy
              by_cases hyγ : y = γ
              · subst hyγ
                exact hxγ (h.trans (hF.fix hγF))
              · exact hy (Finset.mem_erase.mpr ⟨hyγ, hyF⟩)
        · rw [← BC.Value.substLifetimes_comp]
          exact BC.Value.substLifetimes_eq_self fun x hx =>
            if_neg (fun (he : x = γ) => hv hγF (he ▸ hx))
    obtain ⟨σ₃, hok₃, hσ₃⟩ := key
    -- the target components do not mention `γ`, when it is forbidden
    have hfnγ : γ ∈ Γ.forbidden → ∀ v : BC.Value, v = τ_fn ∨ v = τ'_fn →
        γ ∉ ((v.substLifetimes σ).mapOptLifetimes
          ((BC.LftCtx.substLifetimesTight σ Γ.ctx).substDead γ')).allLifetimes := by
      intro hγF v hv hmem
      rcases Finset.mem_insert.mp (BC.Value.allLifetimes_mapOpt_substDead_subset _ γ' _ hmem)
        with h | h
      · exact hγ'F (h ▸ hγF)
      · rw [BC.Value.allLifetimes_substLifetimes] at h
        obtain ⟨y, hy, hyγ⟩ := Finset.mem_image.mp h
        have hyγ' : y = γ := (hF y (Or.inr (hyγ ▸ hγF))).symm.trans hyγ
        subst hyγ'
        rcases hv with rfl | rfl
        · exact hγ₀ (Finset.mem_union_left _ (Finset.mem_union_right _ hy))
        · exact hγ₀ (Finset.mem_union_right _ hy)
    have hoβ : γ ∈ Γ.forbidden → ∀ w : BC.Value, γ ∉ w.allLifetimes →
        γ ∉ (w.openBody (βs'.map some)).allLifetimes := by
      intro hγF w hw hmem
      rcases BC.Value.mem_allLifetimes_openBody hmem with h | h
      · exact hw h
      · exact hβ'F γ h hγF
    have hoι : γ ∈ Γ.forbidden → ∀ w : BC.Value, γ ∉ w.allLifetimes →
        γ ∉ (w.openBody ((ιs.map σ₂).map some)).allLifetimes := by
      intro hγF w hw hmem
      rcases BC.Value.mem_allLifetimes_openBody hmem with h | h
      · exact hw h
      · obtain ⟨ι, hι, hιγ⟩ := List.mem_map.mp h
        exact hγlive hγF (hιγ ▸ hlive' (σ₂ ι) (List.mem_map_of_mem hι))
    have hcomp₀ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₂) (τs := τs₂)
      (τ := τ₂)
    have hcomp₁ := BC.Value.allLifetimes_fnPtr_components (n := n') (C := C₂') (τs := τs₂')
      (τ := τ₂')
    refine .fnPtr (ιs := ιs.map σ₂) (FixCtx.noForbidden hF hnf₀) (FixCtx.noForbidden hF hnf₁)
      hγ'' rfl hw₀ hw₁ (by omega) hfr'' hcl' rfl hδ'' rfl
      (by simp only [List.length_map, hιlen]) hlive' (hclι hC) hsat' ?_ ?_
    · intro k hk
      have hk₀ : k < τs.length := by omega
      have hk₁ : k < τs'.length := by omega
      have h := BC.ExtSubtype.collapse_fnptr (hargs k hk₀) hX₃ rfl hok₃ ∅
      rw [hσ₃ _ fun hγF => ?_, hσ₃ _ fun hγF => ?_, hτs' k hk₁ (by omega), hτs k hk₀ hk] at h
      · exact h
      · rw [hτs k hk₀ hk]
        refine hoι hγF _ fun hm => hfnγ hγF τ_fn (Or.inl rfl) ?_
        rw [hw₀]
        exact hcomp₀.2.1 _ (List.getElem_mem _) γ hm
      · rw [hτs' k hk₁ (by omega)]
        refine hoβ hγF _ fun hm => hfnγ hγF τ'_fn (Or.inr rfl) ?_
        rw [hw₁]
        exact hcomp₁.2.1 _ (List.getElem_mem _) γ hm
    · have h := BC.ExtSubtype.collapse_fnptr hret hX₃ rfl hok₃ ∅
      rw [hσ₃ _ fun hγF => ?_, hσ₃ _ fun hγF => ?_, hτ, hτ'] at h
      · exact h
      · rw [hτ']
        refine hoβ hγF _ fun hm => hfnγ hγF τ'_fn (Or.inr rfl) ?_
        rw [hw₁]
        exact hcomp₁.2.2 γ hm
      · rw [hτ]
        refine hoι hγF _ fun hm => hfnγ hγF τ_fn (Or.inl rfl) ?_
        rw [hw₀]
        exact hcomp₀.2.2 γ hm
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀ he₁ hm hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .symbolicElim rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm)
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀ he₁ hm _ ih hc hF
    subst he₀ he₁
    have hs := @ih hc hF
    simp only [BC.Value.substLifetimes] at hs ⊢
    exact .symbolicSubtype rfl rfl (BC.ExtSubtypeMode.substLifetimes_ne_fnptr hm) hs
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ _ _ ih₀ ih₁ hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl rfl (@ih₀ hc hF) (@ih₁ hc hF)
  case sharedShrLoanLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm _ ih hc hF
    subst he₀ he₁
    have hin := @ih hc (FixCtx.restrict_fix hF α)
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .sharedShrLoanLeft rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm) ?_
    rw [← FixCtx.restrict_tight hF α]
    exact hin
  case sharedBot =>
    intro Γ Α m v₀ v₁ τ τ_p he₀ he₁ hm hcb hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes]
    exact .sharedBot rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm)
      (BC.Compat.substLifetimes σ hcb)
  case sharedMutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hm hnf _ ih hc hF
    subst he₀ he₁
    have hs := @ih (LftSubstCompat.kill (Γ := Γ.ctx) α)
      (FixCtx.kill_fix (FixCtx.seal_fix hF) α)
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .sharedMutLoanRight rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm)
      (FixCtx.notForbidden hF hnf) ?_
    exact ExtSubtype.cast_ctx
      (FixCtx.kill_tight (Γ := Γ.seal) (hc := hc) (FixCtx.seal_fix hF) α) hs
  case sharedResLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hβ hnf hpc _ _ ihc ihf
      hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoan rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm)
      (BC.LftLe.substLifetimesTight σ hα) (BC.LftLe.substLifetimesTight σ hβ)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2.1, FixCtx.notForbidden hF hnf.2.2.2⟩
      (BC.Compat.substLifetimes σ hpc) (FixCtx.retarget_filterLe (@ihc hc hF))
      (@ihf hc (FixCtx.seal_fix hF))
  case sharedResLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ hm hd hnf hpc hcf hc hF
    subst he₀ he₁
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoanActivate rfl rfl (BC.ExtSubtypeMode.IsShared.substCompat hm)
      (BC.LftDead.substLifetimesTight σ hd) (FixCtx.notForbidden hF hnf)
      (BC.Compat.substLifetimes σ hpc) (BC.Compat.substLifetimes σ hcf)
  case mutBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hm hle hnf hcp _ ih hc hF
    subst he₀ he₁ hm
    have hsc := @ih hc hF
    rw [BC.ExtSubtypeMode.cross_substCompat] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrowExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2⟩
      (BC.Compat.substLifetimes σ hcp) (FixCtx.retarget_filterLe hsc)
  case sharedMutLoanExists =>
    intro Γ Α m v₀ v₁ ρ α β τ τ' he₀ he₁ hm hle hnf _ ih hc hF
    subst he₀ he₁ hm
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedMutLoanExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hle)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2⟩
      (@ih hc (FixCtx.seal_fix hF))
  case sharedResLoanExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hm hα hρβ hnf hcp _ _ ihc
      ihf hc hF
    subst he₀ he₁ hm
    have hsc := @ihc hc hF
    rw [BC.ExtSubtypeMode.cross_substCompat] at hsc
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResLoanExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hα)
      (BC.LftLe.substLifetimesTight σ hρβ)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2.1, FixCtx.notForbidden hF hnf.2.2.2.1,
        FixCtx.notForbidden hF hnf.2.2.2.2⟩
      (BC.Compat.substLifetimes σ hcp) (FixCtx.retarget_filterLe hsc)
      (@ihf hc (FixCtx.seal_fix hF))
  case sharedResBorrowExists =>
    intro Γ Α m v₀ v₁ ρ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ hm hρα hβ hnf hcp hcf hc hF
    subst he₀ he₁ hm
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .sharedResBorrowExists rfl rfl rfl (BC.LftLe.substLifetimesTight σ hρα)
      (BC.LftLe.substLifetimesTight σ hβ)
      ⟨FixCtx.notForbidden hF hnf.1, FixCtx.notForbidden hF hnf.2.1,
        FixCtx.notForbidden hF hnf.2.2.1, FixCtx.notForbidden hF hnf.2.2.2.1,
        FixCtx.notForbidden hF hnf.2.2.2.2⟩
      (BC.Compat.substLifetimes σ hcp) (BC.Compat.substLifetimes σ hcf)
  case sharedAdtStructView =>
    intro Γ Α m v₀ v₁ ρ T T_d αs τs τf he₀ he₁ hm hd hone hlenα hlenτ hnfα hnfτ hnfρ hf hc hF
    subst he₀ he₁ hm hf
    have hτf : T_d.fieldTypes 0 (αs.map (Option.map σ)) (τs.map (BC.Value.substLifetimes σ))
        (T_d.existsArgs 0 (ρ.map σ)) =
        (T_d.fieldTypes 0 αs τs (T_d.existsArgs 0 ρ)).map (BC.Value.substLifetimes σ) := by
      rw [← BC.TypeDecl.existsArgs_substCompat]
      exact BC.TypeDecl.fieldTypes_substLifetimes rfl
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    exact .sharedAdtStructView rfl rfl rfl hd hone (by simpa using hlenα) (by simpa using hlenτ)
      (fun i hi => by
        simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj)))
      (FixCtx.notForbidden hF hnfρ) hτf
  case sharedConsAdtView =>
    intro Γ Α m v₀ v₁ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hm hd hn hlenα hlenτ hcompat hnfα
      hnfτ hnfρ hf hlenυ hsplit hlenΓ _ ih hc hF
    subst he₀ he₁ hm hf
    have hτf : T_d.fieldTypes n (αs'.map (Option.map σ)) (τs'.map (BC.Value.substLifetimes σ))
        (T_d.existsArgs n (ρ.map σ)) =
        (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).map (BC.Value.substLifetimes σ) := by
      rw [← BC.TypeDecl.existsArgs_substCompat]
      exact BC.TypeDecl.fieldTypes_substLifetimes rfl
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .sharedConsAdtView rfl rfl rfl hd hn (by simpa using hlenα) (by simpa using hlenτ)
      (fun j hj => ?_)
      (fun i hi => by
        simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj)))
      (FixCtx.notForbidden hF hnfρ) hτf (by simpa using hlenυ) (FixCtx.split hsplit _)
      (by simpa using hlenΓ) (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        BC.Compat.substLifetimes σ (hcompat j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
        simpa using hk'
      obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
      have hs := @ih k hk₀ hk₁ hc' (FixCtx.split_fix hF hsplit k (by omega))
      rw [he] at hs
      simpa only [List.getElem_map] using hs
  case covariant =>
    intro Γ m τ τ' _ ih hc hF
    have hs := @ih hc hF
    rw [Finset.image_empty] at hs
    exact .covariant hs
  case contravariant =>
    intro Γ m τ τ' _ ih hc hF
    have hs := @ih hc hF
    rw [Finset.image_empty] at hs
    exact .contravariant hs
  case invariant =>
    intro Γ m τ τ' _ _ ih ih' hc hF
    have hs := @ih hc hF
    have hs' := @ih' hc hF
    rw [Finset.image_empty] at hs hs'
    exact .invariant hs hs'
  case fVar =>
    intro Γ α Α inside v a hv hforget hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .var rfl hforget
  case fBox =>
    intro Γ α Α inside v τ hv _ ih hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .box rfl (@ih hc hF)
  case fLit =>
    intro Γ α Α inside v τ_lit hv hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .lit rfl
  case fShrBorrow =>
    intro Γ α Α inside v β τ hv hnf hc hF
    subst hv
    have h := FixCtx.noForbidden hF (Γ₀ := BC.LftCtx.substLifetimesTight σ Γ.ctx) hnf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at h ⊢
    exact .shrBorrow rfl h
  case fBot =>
    intro Γ α Α inside v τ hv hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .bot rfl
  case fFnPtr =>
    intro Γ α Α inside v n C τs τ hv hnf hc hF
    subst hv
    have h := FixCtx.noForbidden hF (Γ₀ := BC.LftCtx.substLifetimesTight σ Γ.ctx) hnf
    simp only [BC.Value.substLifetimes] at h ⊢
    exact .fnPtr rfl h
  case fTuple =>
    intro Γ α Α inside v τs Γs hv hsplit hlenΓ _ ih hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    refine .tuple rfl (FixCtx.split hsplit _) (by simpa using hlenΓ) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq i (by omega))
    have hs := @ih i hi₀ hc' (FixCtx.split_fix hF hsplit i (by omega))
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fMutLoan =>
    intro Γ α Α inside v β τ hv hnf _ hallow ih hc hF
    subst hv
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutLoan rfl (FixCtx.notForbidden hF hnf) (@ih hc (FixCtx.seal_fix hF))
      (hallow.imp_right (BC.LftDead.substLifetimesTight σ))
  case fShrLoan =>
    intro Γ α Α inside v β τ hv hnf _ hallow ih hc hF
    subst hv
    have hin := @ih hc (FixCtx.restrict_fix hF β)
    rw [Finset.image_insert] at hin
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    refine .shrLoan rfl (FixCtx.notForbidden hF hnf) ?_ ?_
    · rw [← FixCtx.restrict_tight hF β]
      exact hin
    · rcases hallow with hins | hdead | ⟨γ, hγ, hnfγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (BC.LftDead.substLifetimesTight σ hdead))
      · exact Or.inr (Or.inr ⟨γ.map σ, Finset.mem_image_of_mem _ hγ,
          FixCtx.notForbidden hF hnfγ, BC.LftLe.substLifetimesTight σ hle⟩)
  case fMutBorrow =>
    intro Γ α Α inside v β τ_p τ_c hv hnf _ _ ihsub ihcur hc hF
    subst hv
    have hs := @ihsub (LftSubstCompat.kill (Γ := Γ.ctx) β) (FixCtx.kill_fix hF β)
    rw [Finset.image_empty] at hs
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind]
    exact .mutBorrow rfl (FixCtx.notForbidden hF hnf) (ExtSubtype.cast_ctx
      (FixCtx.kill_tight hF β) hs) (@ihcur hc hF).change_alpha_inside
  case fResBorrow =>
    intro Γ α Α inside v α' β τ_p τ_f hv _ ih hc hF
    subst hv
    have hs := @ih hc hF
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hs ⊢
    exact .resBorrow rfl hs
  case fResLoan =>
    intro Γ α Α inside v α' β τ_p τ_c τ_f hv _ _ ihc ihf hc hF
    subst hv
    have hs₁ := @ihc hc hF
    have hs₂ := @ihf hc hF
    simp only [BC.Value.substLifetimes, BC.LftVar.map_rename_bind] at hs₁ hs₂ ⊢
    exact .resLoan rfl hs₁ hs₂
  case fAdt =>
    intro Γ α Α inside v T T_d αs' τs hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hc hF
    subst hv
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ)
      (fun i hi => by
        simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj)))
      (FixCtx.extAdtLftForgettable hF hlft) (fun j hj hC => ?_)
    have hj₀ : j < τs.length := by simpa using hj
    have hs := @ih j hj₀ (by simpa only [List.getElem_map] using hC) hc (FixCtx.seal_fix hF)
    rw [Finset.image_empty, Option.map_none] at hs
    rw [List.getElem_map]
    exact hs
  case fCons =>
    intro Γ α Α inside v T T_d n τs υs Γs hv hd hlenτd hn hlenυd hsplit hlenΓ _ ih hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    refine .cons rfl hd (by simpa only [List.length_map] using hlenτd) hn
      (by simpa only [List.length_map] using hlenυd) (FixCtx.split hsplit _)
      (by simpa using hlenΓ) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq k (by omega))
    have hs := @ih k hk₀ hc' (FixCtx.split_fix hF hsplit k (by omega))
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fConsExists =>
    intro Γ Γ₁ α Α inside v T T_d n τs υs γs Γs hv hd hlenτd hn hlenυd hex hγ hnd hΓ₁ hsplit
      hlenΓ _ ih hc hF
    subst hv hΓ₁
    have hγfix : γs.map σ = γs := list_map_fix hF (hγ.trans Finset.subset_union_left)
    have hFX : LftFixIso σ (Γ.withExists (Γ.exists \ γs.toFinset)).forbidden :=
      FixCtx.withExists_fix hF Finset.sdiff_subset
    obtain ⟨hc₁, he₁⟩ := FixCtx.extendC_tight (Γ := Γ.withExists (Γ.exists \ γs.toFinset))
      (hc := hc) hFX (BC.LftOptConstraint.leEach α γs)
    rw [BC.LftOptConstraint.substLifetimes_leEach', hγfix] at he₁
    have hF₁ := FixCtx.extendC_fix hFX (BC.LftOptConstraint.leEach α γs)
    simp only [BC.Value.substLifetimes]
    refine .consExists rfl hd (by simpa only [List.length_map] using hlenτd) hn
      (by simpa only [List.length_map] using hlenυd) hex hγ hnd rfl
      (FixCtx.split_cast he₁ (FixCtx.split hsplit _)) (by simpa using hlenΓ) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hc := hc₁)
      (hsplit.ctx_eq k (by omega))
    have hs := @ih k hk₀ hc' (FixCtx.split_fix hF₁ hsplit k (by omega))
    rw [he] at hs
    simp only [List.getElem_map] at hs ⊢
    exact hs
  case fStruct =>
    intro Γ α Α inside v T T_d αs' τs τf Γs hv hd hlenα hlenτ hone hex hnfα hnfτ hτf hsplit
      hlenΓ _ ih hc hF
    subst hv hτf
    simp only [BC.Value.substLifetimes, BC.LftVar.map_map_ofOpt_rename]
    refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
      (by simpa only [List.length_map] using hlenτ) hone hex
      (fun i hi => by
        simpa only [List.getElem_map] using FixCtx.notForbidden hF (hnfα i (by simpa using hi)))
      (fun j hj => by
        simpa only [List.getElem_map] using FixCtx.noForbidden hF (hnfτ j (by simpa using hj)))
      (BC.TypeDecl.fieldTypes_substLifetimes (σ := σ) (γs := []) rfl) (FixCtx.split hsplit _)
      (by simpa using hlenΓ) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    have hk₁ : k < (T_d.fieldTypes 0 αs' τs []).length := by simpa using hk'
    obtain ⟨hc', he⟩ := FixCtx.compat_transport (σ := σ) (hsplit.ctx_eq k hk₀)
    have hs := @ih k hk₀ hk₁ hc' (FixCtx.split_fix hF hsplit k hk₀)
    rw [he] at hs
    simpa only [List.getElem_map] using hs
  case fSymbolic =>
    intro Γ α Α inside v s τ_lit hv hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .symbolic rfl
  case fIfThenElse =>
    intro Γ α Α inside v τ₀ τ₁ s hv _ _ ih₀ ih₁ hc hF
    subst hv
    simp only [BC.Value.substLifetimes]
    exact .ifThenElse rfl (@ih₀ hc hF) (@ih₁ hc hF)

/-- **Extended subtyping along a compatible substitution fixing the forbidden lifetimes**
    and moving finitely many lifetimes: the lifetime context is substituted, the bindable
    and consumed lifetimes are kept. -/
theorem BC.ExtSubtype.substFix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x)
    {Γ : BC.ExtLftCtx} [hc : LftSubstCompat σ Γ.ctx] (hF : LftFixIso σ Γ.forbidden)
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α m τ τ') :
    BC.ExtSubtype D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx))
      (Α.image (Option.map σ)) (m.substLifetimes σ) (τ.substLifetimes σ)
      (τ'.substLifetimes σ) :=
  by
    have h' := (BC.ExtSubtype.substFix_all (D := D) (Δ := Δ) hcof).1 h
    exact h' hF

/-- **Extended forgettability along a compatible substitution fixing the forbidden
    lifetimes** and moving finitely many lifetimes. -/
theorem BC.ExtForgettable.substFix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hcof : ∃ S : Finset Lifetime, ∀ x, x ∉ S → BC.LftMorph.FreshFor (Option.map σ) x)
    {Γ : BC.ExtLftCtx} [hc : LftSubstCompat σ Γ.ctx] (hF : LftFixIso σ Γ.forbidden)
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside τ) :
    BC.ExtForgettable D Δ (Γ.withLftCtx (BC.LftCtx.substLifetimesTight σ Γ.ctx)) (μ.map σ)
      (Α.image (Option.map σ)) inside (τ.substLifetimes σ) :=
  by
    have h' := (BC.ExtSubtype.substFix_all (D := D) (Δ := Δ) hcof).2 h
    exact h' hF

end BorrowCheck.LLBCA

end
