module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedForgetBackPol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree

@[expose] public section

/-!
# Transports of the mixed forgettability at `±` (RC-16a)

The LLBCα forgettability of the invariant (`wf_value`, `anon_droppable`, the reserved-loan
clause of `endable_dying`) is read at `±Γ` (RC-16a); its BC-type premises are the mixed
forgettability at `±Γ`. This file collects the `±` counterparts of the `∘` transports of that
judgement which the transports of the invariant need.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftDead LftLe)

/-- **`Reorg-FreshLifetime` for `⊢_G^{±Γ_b,inside} ≤ ⊥`**, with the protection context revived
    together with the reading context (`ForgettableMixed` counterpart of
    `SubtypeMixed.addLive_lft_pm_prot`). -/
theorem ForgettableMixed.addLive_lft_pm_prot {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Γ_b Γ_b' : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet}
    {inside : Bool} {τ₀ : BC.Value} {α : BC.Lifetime}
    (h : ForgettableMixed D Δ Γ G (.pm Γ_b) Α inside τ₀)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α)
    (hΓ_b' : Γ_b'.toLftCtx = Γ_b.toLftCtx.addLive α)
    (hα : α ∉ Γ.toLftCtx.lifetimes) (hα_b : α ∉ Γ_b.toLftCtx.lifetimes) (hαG : α ∉ G)
    (hα₀ : α ∉ τ₀.lifetimes) (hαA : α ∉ Α.lifetimes)
    (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed)
    (hA : AnchorT Γ_b Γ_b' := by anchorT_tac) :
    ForgettableMixed D Δ Γ' G (.pm Γ_b') Α inside τ₀ := by
  obtain ⟨βs, hlen, -, hfr⟩ := BC.Lifetime.exists_fresh_list
    (Γ.toLftCtx.lifetimes ∪ Γ_b.toLftCtx.lifetimes ∪ τ₀.allLifetimes ∪
      Α.lifetimes ∪ G ∪ {α}) 1
  obtain ⟨α', hβs⟩ : ∃ α', βs = [α'] := by
    match βs, hlen with
    | [a], _ => exact ⟨a, rfl⟩
  subst hβs
  have hα'all := hfr α' (List.mem_singleton_self _)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hα'all
  obtain ⟨⟨⟨⟨⟨hα'Γ, hα'b⟩, hα'₀⟩, hα'A⟩, hα'G⟩, -⟩ := hα'all
  let σ := Equiv.swap α α'
  have hσΓ : Γ.toLftCtx = BC.LftCtx.substLifetimes σ Γ.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα hα'Γ hx).symm
  have hσb : Γ_b.toLftCtx = BC.LftCtx.substLifetimes σ Γ_b.toLftCtx :=
    (BC.LftCtx.substLifetimes_eq_self (ρ := σ) fun x hx => swap_fix hα_b hα'b hx).symm
  have h₁ := h.substLifetimes_pol σ (Γ' := Γ) (ε' := .pm Γ_b) hσΓ ⟨Γ_b, rfl, hσb, fun r hr ha => by
    rwa [swap_fix hα_b hα'b (by unfold BC.LftCtx.lifetimes; simp [hr])]⟩
  rw [finset_image_fix (fun x hx => swap_fix hαG hα'G hx),
    BC.LftSet.image_eq_self (fun x hx => swap_fix hαA hα'A hx)] at h₁
  have hZ : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ.toLftCtx.live := fun z hz hl => hα (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hZb : ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ Γ_b.toLftCtx.live := fun z hz hl => hα_b (by
    rw [Finset.mem_singleton.mp hz] at hl
    exact BC.LftCtx.live_sub_lifetimes _ _ hl)
  have hX : AddLiveInv {α} Γ Γ' G G (.pm Γ_b) (.pm Γ_b') :=
    ⟨hΓ' ▸ AddCtx.addLive Γ.toLftCtx α, rfl, fun z hz => Finset.mem_singleton.mp hz ▸ hαG,
      Γ_b', rfl, hΓ_b' ▸ AddCtx.addLive Γ_b.toLftCtx α, hZb, hA⟩
  have h₂ := h₁.addLive_pol hX hZ
    (fun z hz => Finset.mem_singleton.mp hz ▸ not_mem_allLifetimes_swap hα'₀)
    (fun z hz => Finset.mem_singleton.mp hz ▸ hαA)
  have he₀ := layout_swap hD hw₀ hc₀ hα₀ hα'₀
  have hw₀' : (τ₀.substLifetimes σ).WellFormedL D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact (BC.Value.WellFormedL.mapOptLifetimes_iff hD τ₀ _ hc₀).mpr hw₀
  have hl₀ := (he₀.subtypeRecV hD Δ.toBC (Γ'.toLftCtx) Α hc₀ (by lcv_close) hw₀ hw₀').1
  exact ForgettableMixed.of_subtypePol hD (BC.PullPol.pm _) hw₀ hc₀
    (SubtypeMixed.of_bc_le_pm hl₀ (BC.Ctx.Le.refl _)) h₂

/-- `ForgettableMixed.addLive_lft_pm_prot` protected in the reading context. -/
theorem ForgettableMixed.addLive_lft_pm {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ₀ : BC.Value}
    {α : BC.Lifetime} (h : ForgettableMixed D Δ Γ G (.pm Γ) Α inside τ₀)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α)
    (hα : α ∉ Γ.toLftCtx.lifetimes) (hαG : α ∉ G) (hα₀ : α ∉ τ₀.lifetimes)
    (hαA : α ∉ Α.lifetimes) (hw₀ : τ₀.WellFormedL D Δ.toBC) (hc₀ : τ₀.Closed)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    ForgettableMixed D Δ Γ' G (.pm Γ') Α inside τ₀ :=
  h.addLive_lft_pm_prot hD hΓ' hΓ' hα hα hαG hα₀ hαA hw₀ hc₀ hA

/-- The forgettability evidence of a trans-free step read at `±Γ_b` (RC-16a): the forgettability
    itself, or its backward transport at `±Γ_b` (`ForgettableMixed.of_subtypePol`) from the type
    above (`BC.ForgetEvidence.pkill` reads it at `∘`). -/
theorem _root_.BorrowCheck.BC.ForgetEvidence.pm {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {ins : Bool}
    {τ v₁ : BC.Value} (hw : τ.WellFormedL D Δ.toBC) (hl : τ.Closed)
    (h : BC.ForgetEvidence D Δ Γ G (.pm Γ_b) Α ins τ v₁) :
    ForgettableMixed D Δ Γ G (.pm Γ_b) Α ins τ := by
  rcases h with hf | ⟨_, _, b, hb, hf⟩
  · exact hf
  · exact ForgettableMixed.of_subtypePol hD (BC.PullPol.pm _) hw hl hb hf

end BorrowCheck.LLBCA

end
