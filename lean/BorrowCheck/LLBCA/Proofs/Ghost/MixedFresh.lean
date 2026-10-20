/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedFresh — the mixed judgements `⊢_G` under the fresh
  extensions of the machine context: `Γ ∪ {α}` (`Reorg-FreshLifetime`), `Γ ∪^ghost {α}`
  (`Reorg-FreshGhost`, the new lifetime is also a ghost) and `freshBelow(Γ, γ)` (the pre-call
  ghost of a pointer call), keeping the ghost set or adding the fresh lifetime to it.

  All are instances of `*.leExcept` (`MixedLeExcept.lean`) with `Z = {α}`: the skeleton is a
  weakening except on `{α}`, and so is the leaf context for any larger ghost set
  (`Ctx.LeExcept.killSet`, then `Ctx.Le.killSet_subset`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedLeExcept
public import BorrowCheck.LLBCA.Proofs.LftCtx

@[expose] public section

namespace BorrowCheck.BC

/-- `Γ ∪ {α}` weakens `Γ` except on `{α}`. -/
theorem Ctx.LeExcept.addLive_self (Γ : LftCtx) (α : Lifetime) :
    Ctx.LeExcept {α} Γ (Γ.addLive α) := by
  refine ⟨fun c hc => LftLe.assum hc, fun x hx hl => .mem ?_⟩
  intro hlive
  simp only [LftCtx.addLive, Finset.mem_insert] at hlive
  rcases hlive with rfl | hlive
  · exact hx (Finset.mem_singleton_self _)
  · exact hl hlive

/-- `freshBelow(Γ, γ)` weakens `Γ` except on `{γ}`. -/
theorem Ctx.LeExcept.freshBelow_self (Γ : LftCtx) (γ : Lifetime) :
    Ctx.LeExcept {γ} Γ (Γ.freshBelow γ) := by
  refine ⟨fun c hc => LftLe.assum (Finset.mem_union_left _ hc), fun x hx hl => .mem ?_⟩
  intro hlive
  simp only [LftCtx.freshBelow, Finset.mem_insert] at hlive
  rcases hlive with rfl | hlive
  · exact hx (Finset.mem_singleton_self _)
  · exact hl hlive

/-- A weakening except on `Z` of the machine context is one of the typing contexts for any
    larger ghost set. -/
theorem Ctx.LeExcept.killSet_subset {Z G G' : Finset Lifetime} {Γ Γ' : LftCtx}
    (h : Ctx.LeExcept Z Γ Γ') (hG : G ⊆ G') :
    Ctx.LeExcept Z (Γ.killSet G) (Γ'.killSet G') :=
  h.killSet.trans_le (Ctx.Le.killSet_subset Γ' hG)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- `⊢_G ≤&` under a weakening except on `Z` of the machine context, into a larger ghost
    set. -/
theorem SharedSubtypeMixed.leExcept_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' Z : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hG : G ⊆ G')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁ :=
  h.leExcept hΓ (hΓ.killSet_subset hG) hZ hz₀ hz₁

/-- `⊢_G ≤` under a weakening except on `Z` of the machine context, into a larger ghost
    set. -/
theorem SubtypeMixed.leExcept_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' Z : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hG : G ⊆ G')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live)
    (hz₀ : ∀ z ∈ Z, z ∉ τ₀.allLifetimes) (hz₁ : ∀ z ∈ Z, z ∉ τ₁.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁ :=
  h.leExcept hΓ (hΓ.killSet_subset hG) hZ hz₀ hz₁ hzA

private theorem singleton_avoid {α : BC.Lifetime} {X : Finset BC.Lifetime} (h : α ∉ X) :
    ∀ z ∈ ({α} : Finset BC.Lifetime), z ∉ X := by
  intro z hz
  rw [Finset.mem_singleton] at hz
  exact hz ▸ h

/-- **`Reorg-FreshLifetime`** for `⊢_G ≤&`: a lifetime fresh for `Γ` and the compared
    types may be added to the machine context, and to the ghost set. -/
theorem SharedSubtypeMixed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value} {α : BC.Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.live)
    (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.addLive_self Γ.toLftCtx α) hG
    (singleton_avoid hα) (singleton_avoid hα₀) (singleton_avoid hα₁)

/-- **`Reorg-FreshLifetime`** for `⊢_G ≤`. -/
theorem SubtypeMixed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value} {α : BC.Lifetime}
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.live)
    (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes) (hαA : α ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.addLive_self Γ.toLftCtx α) hG
    (singleton_avoid hα) (singleton_avoid hα₀) (singleton_avoid hα₁) (singleton_avoid hαA)

/-- **`Reorg-FreshGhost`** for `⊢_ghost ≤&`: `Γ ⊢_ghost` ⇒ `Γ ∪^ghost {α} ⊢_ghost`. -/
theorem SharedSubtypeMixed.addGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ₁ : BC.Value} {α : BC.Lifetime} (h : SharedSubtypeGhost D Δ Γ τ₀ τ₁)
    (hα : α ∉ Γ.toLftCtx.live) (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes) :
    SharedSubtypeGhost D Δ (Γ.addGhost α) τ₀ τ₁ :=
  SharedSubtypeMixed.addLive h rfl Finset.subset_union_left hα hα₀ hα₁

/-- **`Reorg-FreshGhost`** for `⊢_ghost ≤`. -/
theorem SubtypeMixed.addGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ₀ τ₁ : BC.Value} {α : BC.Lifetime} (h : SubtypeGhost D Δ Γ Α τ₀ τ₁)
    (hα : α ∉ Γ.toLftCtx.live) (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes)
    (hαA : α ∉ Α.lifetimes) :
    SubtypeGhost D Δ (Γ.addGhost α) Α τ₀ τ₁ :=
  SubtypeMixed.addLive h rfl Finset.subset_union_left hα hα₀ hα₁ hαA

/-- `Γ ∪ {α} ⊢_ghost` (the new lifetime is not a ghost) for `≤&`. -/
theorem SharedSubtypeMixed.addLive_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ₁ : BC.Value} {α : BC.Lifetime} (h : SharedSubtypeGhost D Δ Γ τ₀ τ₁)
    (hα : α ∉ Γ.toLftCtx.live) (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes) :
    SharedSubtypeGhost D Δ (Γ.addLive α) τ₀ τ₁ :=
  SharedSubtypeMixed.addLive h rfl (Finset.Subset.refl _) hα hα₀ hα₁

/-- `Γ ∪ {α} ⊢_ghost` (the new lifetime is not a ghost) for `≤`. -/
theorem SubtypeMixed.addLive_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {τ₀ τ₁ : BC.Value} {α : BC.Lifetime} (h : SubtypeGhost D Δ Γ Α τ₀ τ₁)
    (hα : α ∉ Γ.toLftCtx.live) (hα₀ : α ∉ τ₀.allLifetimes) (hα₁ : α ∉ τ₁.allLifetimes)
    (hαA : α ∉ Α.lifetimes) :
    SubtypeGhost D Δ (Γ.addLive α) Α τ₀ τ₁ :=
  SubtypeMixed.addLive h rfl (Finset.Subset.refl _) hα hα₀ hα₁ hαA

/-- `freshBelow(Γ, γ)` for `⊢_G ≤&` (a fresh `γ` below every live lifetime), into any
    larger ghost set (e.g. `G ∪ {γ}`, the pre-call ghost). -/
theorem SharedSubtypeMixed.freshBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {τ₀ τ₁ : BC.Value} {γ : BC.Lifetime}
    (h : SharedSubtypeMixed D Δ Γ G .circ τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.freshBelow γ) (hG : G ⊆ G') (hγ : γ ∉ Γ.toLftCtx.live)
    (hγ₀ : γ ∉ τ₀.allLifetimes) (hγ₁ : γ ∉ τ₁.allLifetimes) :
    SharedSubtypeMixed D Δ Γ' G' .circ τ₀ τ₁ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.freshBelow_self Γ.toLftCtx γ) hG
    (singleton_avoid hγ) (singleton_avoid hγ₀) (singleton_avoid hγ₁)

/-- `freshBelow(Γ, γ)` for `⊢_G ≤`. -/
theorem SubtypeMixed.freshBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {τ₀ τ₁ : BC.Value} {γ : BC.Lifetime}
    (h : SubtypeMixed D Δ Γ G .circ Α τ₀ τ₁)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.freshBelow γ) (hG : G ⊆ G') (hγ : γ ∉ Γ.toLftCtx.live)
    (hγ₀ : γ ∉ τ₀.allLifetimes) (hγ₁ : γ ∉ τ₁.allLifetimes) (hγA : γ ∉ Α.lifetimes) :
    SubtypeMixed D Δ Γ' G' .circ Α τ₀ τ₁ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.freshBelow_self Γ.toLftCtx γ) hG
    (singleton_avoid hγ) (singleton_avoid hγ₀) (singleton_avoid hγ₁) (singleton_avoid hγA)

/-- `⊢_G^inside ≤ ⊥` under a weakening except on `Z` of the machine context, into a larger
    ghost set. -/
theorem ForgettableMixed.leExcept_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' Z : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ : BC.Ctx.LeExcept Z Γ.toLftCtx Γ'.toLftCtx) (hG : G ⊆ G')
    (hZ : ∀ z ∈ Z, z ∉ Γ.toLftCtx.live) (hz : ∀ z ∈ Z, z ∉ τ.allLifetimes)
    (hzA : ∀ z ∈ Z, z ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ :=
  h.leExcept hΓ (hΓ.killSet_subset hG) hZ hz hzA

/-- **`Reorg-FreshLifetime`** for `⊢_G^inside ≤ ⊥`. -/
theorem ForgettableMixed.addLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    {α : BC.Lifetime} (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.addLive α) (hG : G ⊆ G') (hα : α ∉ Γ.toLftCtx.live)
    (hατ : α ∉ τ.allLifetimes) (hαA : α ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.addLive_self Γ.toLftCtx α) hG
    (singleton_avoid hα) (singleton_avoid hατ) (singleton_avoid hαA)

/-- **`Reorg-FreshGhost`** for `⊢_ghost^inside ≤ ⊥`. -/
theorem ForgettableMixed.addGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value} {α : BC.Lifetime}
    (h : ForgettableGhost D Δ Γ Α inside τ)
    (hα : α ∉ Γ.toLftCtx.live) (hατ : α ∉ τ.allLifetimes) (hαA : α ∉ Α.lifetimes) :
    ForgettableGhost D Δ (Γ.addGhost α) Α inside τ :=
  ForgettableMixed.addLive h rfl Finset.subset_union_left hα hατ hαA

/-- `Γ ∪ {α} ⊢_ghost` (the new lifetime is not a ghost) for `≤ ⊥`. -/
theorem ForgettableMixed.addLive_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {τ : BC.Value} {α : BC.Lifetime}
    (h : ForgettableGhost D Δ Γ Α inside τ)
    (hα : α ∉ Γ.toLftCtx.live) (hατ : α ∉ τ.allLifetimes) (hαA : α ∉ Α.lifetimes) :
    ForgettableGhost D Δ (Γ.addLive α) Α inside τ :=
  ForgettableMixed.addLive h rfl (Finset.Subset.refl _) hα hατ hαA

/-- `freshBelow(Γ, γ)` for `⊢_G^inside ≤ ⊥`. -/
theorem ForgettableMixed.freshBelow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {G G' : Finset BC.Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    {γ : BC.Lifetime} (h : ForgettableMixed D Δ Γ G .circ Α inside τ)
    (hΓ' : Γ'.toLftCtx = Γ.toLftCtx.freshBelow γ) (hG : G ⊆ G') (hγ : γ ∉ Γ.toLftCtx.live)
    (hγτ : γ ∉ τ.allLifetimes) (hγA : γ ∉ Α.lifetimes) :
    ForgettableMixed D Δ Γ' G' .circ Α inside τ :=
  h.leExcept_subset (hΓ' ▸ BC.Ctx.LeExcept.freshBelow_self Γ.toLftCtx γ) hG
    (singleton_avoid hγ) (singleton_avoid hγτ) (singleton_avoid hγA)

end BorrowCheck.LLBCA

end
