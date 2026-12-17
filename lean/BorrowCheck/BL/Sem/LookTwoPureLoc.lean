module

public import BorrowCheck.BL.Sem.LookRunPureLoc
public import BorrowCheck.BL.Sem.ReadNodePureLoc
public import BorrowCheck.BL.Sem.NarrowHgPureLoc
public import BorrowCheck.BL.Sem.ErLeRLoc

@[expose] public noncomputable section

/-! L4, located: the look's second level and the owner's side at a read node (`core-r8.md` §4.4, `readnode-r10.md`
    §3.2, §3.5, §4.2). TRANSPORT (UP, (COMM), (E1)); BACK-C ((COMM-C), (TRANS-C), (DIA-C)); the look with its leaf
    replaceable (`LookDom.look_plug`); level 2 over the `LookInv` rows (no order on its output); block B's leaf on the
    walk `STKg` under (DEAD-SELF) (`narrowHgS_read`); OWN-SIDE. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

open Worlds (dead dead_mono)

namespace ResCore

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

section Transport

variable {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}

/-- TRANSPORT: after a refresh, the look's invariant moves from the stored annotation to the refreshed one. -/
theorem LookInv.transport (hD : ∀ a, D a → a ∈ w.dead) (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂)
    {ρ_c r₁ ρ' T : Share CAtom K B} {ℓ : Loc} (h₁ : ResC w L D (ρ_c, ℓ) r₁) (he : r₁.er = ρ'.er)
    (hl : LookInv L D w (ρ_c, ℓ) T) : LookInv L D w (ρ', ℓ) T := by
  obtain ⟨R₀, h₀, hle⟩ := hl
  obtain ⟨R', h1, h2⟩ := ResC.up hD hfun h₁ h₀
  obtain ⟨R'', h3, e⟩ := ResF.comm he h1
  exact ⟨R'', h3, leR_trans (leR_of_er_eq e.symm) (leR_trans (leHf_leR h2) hle)⟩

/-- BACK-C: the look's unfolding of the refreshed annotation, carried back to the stored one up to erasure. -/
theorem ResC.back {ρ r₁ ρ' W' : Share CAtom K B} {ℓ : Loc} (hW : ResC w L D (ρ', ℓ) W')
    (h₁ : ResC w L D (ρ, ℓ) r₁) (he : r₁.er = ρ'.er) : ∃ ρ'', ResC w L D (ρ, ℓ) ρ'' ∧ ρ''.er = W'.er := by
  obtain ⟨X, hX, e⟩ := ResC.comm he.symm hW
  exact ⟨X, ResC.trans h₁ hX, e.symm⟩

/-- BACK-C on the stored annotation `ρ_c`, then (DIA-C) to the walk's `ρ` (`Res (ρ_c) ρ`). -/
theorem ResC.back_dia (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {ρ_c ρ r₁ ρ' W' : Share CAtom K B} {ℓ : Loc}
    (hW : ResC w L D (ρ', ℓ) W') (h₁ : ResC w L D (ρ_c, ℓ) r₁) (he : r₁.er = ρ'.er) (hρ : Res L D (ρ_c, ℓ) ρ) :
    ∃ ρ'' J, ResC w L D (ρ_c, ℓ) ρ'' ∧ ρ''.er = W'.er ∧ ResC w L D (ρ, ℓ) J ∧ Res L D (ρ'', ℓ) J := by
  obtain ⟨ρ'', h, e⟩ := ResC.back hW h₁ he
  obtain ⟨J, hJ, hJ'⟩ := ResC.dia hfun h hρ
  exact ⟨ρ'', J, h, e, hJ, hJ'⟩

end Transport

end ResCore

end BorrowCheck.BL
