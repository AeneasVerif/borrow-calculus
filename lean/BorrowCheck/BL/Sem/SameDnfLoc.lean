module

public import BorrowCheck.BL.Sem.ResCoreLoc

@[expose] public noncomputable section

/-! L4: the steps of the deep normalisation of a real code (`splitW` of `Sem/DnfI.lean`) read through `same`: a dead
    lender gives its content, a dead claim gives its logged content, under one-hole contexts. Two steps of the
    present split are not `same`: the content `none` plugged at a claim, and the continuation re-pinned under a dead
    owner. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.ResCore

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

theorem same_show_dead {s : Slot} {R : Share CAtom K B} {ℓ : Loc} : same L D (.life .show s R, ℓ) (R, ℓ) :=
  ⟨_, _, unfF_refl, unfF_refl, ⟨rfl, Share.er_show⟩⟩

theorem same_claim {t : Slot} {P σ₀ : Share CAtom K B} {ℓ : Loc} (hd : D t.atom) (hL : L t (σ₀, ℓ))
    (hy : σ₀.layout = P.layout) (hn : σ₀.isNone = false) : same L D (.life .none t P, ℓ) (σ₀, ℓ) :=
  ⟨(σ₀, ℓ), (σ₀, ℓ), ⟨rfl, .claim hd hL rfl hy hn .keep⟩, unfF_refl, req_refl⟩

theorem same_pin {x : Nat} {σ σ' : Share CAtom K B} {ℓ : Loc} (h : same L D (σ, ℓ) (σ', ℓ)) :
    same L D (.pin x σ, ℓ) (.pin x σ', ℓ) := by
  obtain ⟨⟨R, l₁⟩, ⟨R', l₂⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, ⟨-, ee⟩⟩ := h
  exact ⟨(.pin x R, ℓ), (.pin x R', ℓ), ⟨rfl, .pin h₁⟩, ⟨rfl, .pin h₂⟩, ⟨rfl, by simp only [Share.er_pin]; rw [ee]⟩⟩

theorem same_edit_dead {C P σ σ' : Share CAtom K B} {a : Slot} {ℓ : Loc} (hd : D a.atom)
    (h : same L D (σ, ℓ) (σ', ℓ)) : same L D (.life (.edit C P) a σ, ℓ) (.life (.edit C P) a σ', ℓ) := by
  obtain ⟨⟨R, l₁⟩, ⟨R', l₂⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, ⟨-, ee⟩⟩ := h
  exact ⟨(.life (.edit C P) a R, ℓ), (.life (.edit C P) a R', ℓ), ⟨rfl, .editD hd .keep h₁⟩,
    ⟨rfl, .editD hd .keep h₂⟩, ⟨rfl, by simp only [Share.er_edit]; rw [ee]⟩⟩

/-- FAILS: a dead claim whose logged content is `none` is not `same` as that content, at the functional log of it. -/
theorem same_claim_none_fails (t : Slot) (P : Share CAtom K B) (L₀ : Layout B) (ℓ : Loc) (D : Atom → Prop) :
    ¬ same (fun t' c => t' = t ∧ c = (.none L₀, ℓ)) D (.life .none t P, ℓ) (.none L₀, ℓ) := by
  rintro ⟨⟨R, l₁⟩, ⟨R', l₂⟩, ⟨e₁, h₁⟩, ⟨e₂, h₂⟩, ⟨-, ee⟩⟩
  have hR' := ResF.inv_noneLeaf h₂
  subst hR'
  rcases ResF.inv_none h₁ with rfl | ⟨c', -, ⟨-, rfl⟩, -, -, hn, h'⟩
  · simp at ee
  · rw [ResF.inv_noneLeaf h'] at hn; simp [Share.isNone] at hn

end BorrowCheck.BL.ResCore
