/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedFreshLft — `Reorg-FreshLifetime` for the mixed
  judgements, under the hypotheses BC's `Subtype.addLive` uses: the fresh lifetime avoids
  the lifetimes of the compared types (`Value.lifetimes`), not necessarily their bottom
  annotations.

  `SubtypeMixed.addLive` (`Ghost/MixedFresh.lean`) needs the fresh lifetime to avoid every
  lifetime of the endpoints, layout annotations included (`Value.allLifetimes`). Here the
  endpoints are first renamed along the swap of the fresh lifetime with a second lifetime
  fresh for everything: the renamed endpoints avoid it entirely, and they are layout
  equivalent to the original ones (the swap fixes their non-layout lifetimes), whose layout
  subtypings are BC's (`Value.LayoutEquivalent.subtypeRecV`) lifted to `⊢_G`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedFresh
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForget
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.Binders

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftLe LftDead)

/-- The swap of a lifetime with a lifetime fresh for `X`, fixing `X`'s other lifetimes. -/
private theorem swap_fix {α α' x : BC.Lifetime} {X : Finset BC.Lifetime} (hα : α ∉ X)
    (hα' : α' ∉ X) (hx : x ∈ X) : Equiv.swap α α' x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun h => hα (h ▸ hx)) (fun h => hα' (h ▸ hx))

private theorem layout_swap {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {α α' : BC.Lifetime} {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hα : α ∉ τ.lifetimes) (hα' : α' ∉ τ.allLifetimes) :
    BC.Value.LayoutEquivalent D τ (τ.substLifetimes (Equiv.swap α α')) := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  refine BC.Value.layoutEquivalent_mapOptLifetimes hD rfl τ hw hc fun x hx => ?_
  simp only [Option.map_some]
  congr 1
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hα (h ▸ hx))
    (fun h => hα' (h ▸ BC.Value.lifetimes_subset_allLifetimes τ hx))

private theorem not_mem_allLifetimes_swap {α α' : BC.Lifetime} {τ : BC.Value}
    (hα' : α' ∉ τ.allLifetimes) : α ∉ (τ.substLifetimes (Equiv.swap α α')).allLifetimes := by
  rw [BC.Value.allLifetimes_substLifetimes]
  intro h
  obtain ⟨y, hy, hyα⟩ := Finset.mem_image.mp h
  have : y = α' := by
    have := congrArg (Equiv.swap α α') hyα
    simpa using this
  exact hα' (this ▸ hy)

/-- **`Reorg-FreshLifetime` for `⊢_G ≤`**, the fresh lifetime avoiding only the non-layout
    lifetimes of the endpoints. -/
theorem SubtypeMixed.addLive_lft {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    {α : BC.Lifetime} (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.lifetimes)
    (hαG : α ∉ G) (hα₀ : α ∉ τ₀.lifetimes) (hα₁ : α ∉ τ₁.lifetimes) (hαA : α ∉ Α.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) :
    SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ.toBC := (h.wellFormedL_iff hD hc₀).mp hw₀
  have hc₁ : τ₁.Closed := (h.closed_iff hD).mp hc₀
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₁.allLifetimes ∪ Α.lifetimes ∪ G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨⟨hα'Γ, hα'₀⟩, hα'₁⟩, hα'A⟩, hα'G⟩, hα'α⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσG : G.image σ = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [swap_fix hαG hα'G hy]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, swap_fix hαG hα'G hx⟩
  have hσβ : ∀ β ∈ Α, Option.map σ β = β := by
    intro β hβ
    rcases β with _ | b
    · rfl
    · have hb : b ∈ Α.lifetimes := Finset.mem_biUnion.mpr ⟨some b, hβ, by simp⟩
      simp only [Option.map_some, Option.some.injEq]
      exact swap_fix hαA hα'A hb
  have hσA : Α.image (Option.map σ) = Α := by
    ext β
    constructor
    · intro hβ
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hβ
      rw [hσβ y hy]
      exact hy
    · intro hβ
      exact Finset.mem_image.mpr ⟨β, hβ, hσβ β hβ⟩
  have h₁ := h.substLifetimes σ (Γ' := Γ) hσΓ
  rw [hσG, hσA] at h₁
  have h₂ := SubtypeMixed.addLive h₁ hΓ' hG (fun hl => hα (by simp [BC.LftCtx.lifetimes, hl]))
    (not_mem_allLifetimes_swap hα'₀) (not_mem_allLifetimes_swap hα'₁) hαA
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have he₁ := layout_swap hD hw₁ hc₁ hα₁ hα'₁
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hw₁' : (τ₁.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₁ _ hc₁).mpr hw₁
  have hl₀ := (he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₀ (by lcv_close) hw₀ hw₀').1
  have hl₁ := (he₁.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₁ (by lcv_close) hw₁ hw₁').2
  exact .transRule (SubtypeMixed.of_bc hl₀) (.transRule h₂ (SubtypeMixed.of_bc hl₁))

/-- **`Reorg-FreshLifetime` for `⊢_G^inside ≤ ⊥`** (as `SubtypeMixed.addLive_lft`). -/
theorem ForgettableMixed.addLive_lft {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ₀ : BC.Value}
    {α : BC.Lifetime} (h : ForgettableMixed D Δ Γ G .circ Α inside τ₀)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.lifetimes)
    (hαG : α ∉ G) (hα₀ : α ∉ τ₀.lifetimes) (hαA : α ∉ Α.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ₀ := by
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ Α.lifetimes ∪ G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨hα'Γ, hα'₀⟩, hα'A⟩, hα'G⟩, hα'α⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσG : G.image σ = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [swap_fix hαG hα'G hy]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, swap_fix hαG hα'G hx⟩
  have hσβ : ∀ β ∈ Α, Option.map σ β = β := by
    intro β hβ
    rcases β with _ | b
    · rfl
    · have hb : b ∈ Α.lifetimes := Finset.mem_biUnion.mpr ⟨some b, hβ, by simp⟩
      simp only [Option.map_some, Option.some.injEq]
      exact swap_fix hαA hα'A hb
  have hσA : Α.image (Option.map σ) = Α := by
    ext β
    constructor
    · intro hβ
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hβ
      rw [hσβ y hy]
      exact hy
    · intro hβ
      exact Finset.mem_image.mpr ⟨β, hβ, hσβ β hβ⟩
  have h₁ := h.substLifetimes σ (Γ' := Γ) hσΓ
  rw [hσG, hσA] at h₁
  have h₂ := ForgettableMixed.addLive h₁ hΓ' hG (fun hl => hα (by simp [BC.LftCtx.lifetimes, hl]))
    (not_mem_allLifetimes_swap hα'₀) hαA
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hl₀ := (he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₀ (by lcv_close) hw₀ hw₀').1
  exact ForgettableMixed.of_subtype hD hw₀ hc₀ (SubtypeMixed.of_bc hl₀) h₂

/-- **`Reorg-FreshLifetime` for `⊢_G ≤&`** (as `SubtypeMixed.addLive_lft`). -/
theorem SharedSubtypeMixed.addLive_lft {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G G' : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value}
    {α : BC.Lifetime} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.lifetimes)
    (hαG : α ∉ G) (hα₀ : α ∉ τ₀.lifetimes) (hα₁ : α ∉ τ₁.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁ := by
  have hw₁ : τ₁.WellFormedL D Δ.toBC := (h.wellFormedL_iff hD hc₀).mp hw₀
  have hc₁ : τ₁.Closed := (h.closed_iff hD).mp hc₀
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪ τ₁.allLifetimes ∪ G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨hα'Γ, hα'₀⟩, hα'₁⟩, hα'G⟩, hα'α⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσG : G.image σ = G := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [swap_fix hαG hα'G hy]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, swap_fix hαG hα'G hx⟩
  have h₁ := h.substLifetimes σ (Γ' := Γ) hσΓ
  rw [hσG] at h₁
  have h₂ := SharedSubtypeMixed.addLive h₁ hΓ' hG (fun hl => hα (by simp [BC.LftCtx.lifetimes, hl]))
    (not_mem_allLifetimes_swap hα'₀) (not_mem_allLifetimes_swap hα'₁)
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have he₁ := layout_swap hD hw₁ hc₁ hα₁ hα'₁
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hw₁' : (τ₁.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₁ _ hc₁).mpr hw₁
  have hl₀ := ((he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) ∅ hc₀ (by lcv_close) hw₀ hw₀').1).toSharedRec hD hw₀
  have hl₁ := ((he₁.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) ∅ hc₁ (by lcv_close) hw₁ hw₁').2).toSharedRec hD hw₁'
  exact .transRule (SharedSubtypeMixed.of_bc hl₀) (.transRule h₂ (SharedSubtypeMixed.of_bc hl₁))

end BorrowCheck.LLBCA

end
