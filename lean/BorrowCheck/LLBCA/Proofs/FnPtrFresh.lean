/-
  BorrowCheck.LLBCA.Proofs.FnPtrFresh — fresh lifetimes placed below every live
  lifetime.

  The last (*) condition of the function-pointer well-formedness
  (`doc/Proofs/llbca.typ`, § Function pointers) is stated in the context
  extended with a fresh lifetime `γ` placed below every live lifetime
  (`LftCtx.freshBelow`). This file collects the facts about such lifetimes: one
  always exists (`LftCtx.exists_fresh`), freshness is not being live
  (`LftCtx.fresh_iff`), and the orderings of the live lifetimes survive the
  extension (`LftLe.freshBelow_of_live`, `LftLe.freshBelow_fresh`).
-/
module

public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- Every lifetime context has a fresh lifetime. -/
theorem LftCtx.exists_fresh (Γ : LftCtx) : ∃ γ, Γ.fresh γ := by
  obtain ⟨γ, hγ⟩ : ∃ γ : Lifetime, γ ∉ Γ.live := by
    refine ⟨⟨String.ofList (List.replicate (Γ.live.sup (fun α => α.name.length) + 1) '#')⟩, ?_⟩
    intro h
    have hb := Finset.le_sup (f := fun α : Lifetime => α.name.length) h
    simp only [String.length_ofList, List.length_replicate] at hb
    omega
  exact ⟨γ, hγ, fun h => hγ (Γ.frozenLive h), fun c hc =>
    ⟨fun he => hγ (he ▸ (Γ.liveValid c hc).1), fun he => hγ (he ▸ (Γ.liveValid c hc).2)⟩⟩

/-- A lifetime is fresh exactly when it is not live: frozen lifetimes and the
    endpoints of the constraints are live. -/
theorem LftCtx.fresh_iff {Γ : LftCtx} {γ : Lifetime} : Γ.fresh γ ↔ γ ∉ Γ.live :=
  ⟨fun h => h.1, fun hγ => ⟨hγ, fun h => hγ (Γ.frozenLive h), fun c hc =>
    ⟨fun he => hγ (he ▸ (Γ.liveValid c hc).1), fun he => hγ (he ▸ (Γ.liveValid c hc).2)⟩⟩⟩

/-- An ordering of `Γ` holds in `Γ.freshBelow γ` unless its lower end is dead. -/
private theorem LftLe.freshBelow_or_dead {Γ : LftCtx} {γ : Lifetime} {α β : Option Lifetime}
    (h : LftLe Γ α β) : LftDead Γ α ∨ LftLe (Γ.freshBelow γ) α β := by
  induction h with
  | refl he => exact Or.inr (.refl he)
  | assum hc => exact Or.inr (.assum (Finset.mem_union_left _ hc))
  | trans h₁ _ ih₁ ih₂ =>
      rcases ih₁ with hd | h₁'
      · exact Or.inl hd
      · rcases ih₂ with hd | h₂'
        · exact Or.inl (hd.leDead h₁)
        · exact Or.inr (.trans h₁' h₂')
  | deadLe hd => exact Or.inl hd

/-- An ordering of `Γ` between live lifetimes holds in `Γ.freshBelow γ`. -/
theorem LftLe.freshBelow_of_live {Γ : LftCtx} {γ : Lifetime} {a b : Lifetime}
    (h : LftLe Γ (some a) (some b)) (ha : LftLive Γ a) :
    LftLe (Γ.freshBelow γ) (some a) (some b) := by
  rcases h.freshBelow_or_dead (γ := γ) with hd | h'
  · cases hd with
    | mem hn => exact absurd ha hn
  · exact h'

/-- The fresh lifetime lies below every live lifetime of `Γ`. -/
theorem LftLe.freshBelow_fresh {Γ : LftCtx} {γ l : Lifetime} (hl : LftLive Γ l) :
    LftLe (Γ.freshBelow γ) (some γ) (some l) :=
  .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

/-- Placing a fresh lifetime below the live ones preserves a weakening which keeps
    every live lifetime alive. -/
theorem Ctx.Le.freshBelow {Γ Γ' : LftCtx} (h : Ctx.Le Γ Γ')
    (hlive : ∀ a, LftLive Γ a → LftLive Γ' a) (γ : Lifetime) :
    Ctx.Le (Γ.freshBelow γ) (Γ'.freshBelow γ) := by
  refine ⟨fun c hc => ?_, fun x hx => LftDead.mem (fun hx' => hx ?_)⟩
  · rcases Finset.mem_union.mp hc with hc | hc
    · exact LftLe.freshBelow_of_live (h.1 c hc) (hlive _ (Γ.liveValid c hc).1)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact LftLe.freshBelow_fresh (hlive l hl)
  · change x ∈ insert γ Γ'.live at hx'
    change x ∈ insert γ Γ.live
    rcases Finset.mem_insert.mp hx' with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · by_contra hn
      cases h.2 x (fun hl => hn (Finset.mem_insert_of_mem hl)) with
      | mem hd => exact hd hx'

end BorrowCheck.BC

end
