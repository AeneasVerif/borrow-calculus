module

public import BorrowCheck.BL.Sem.LdWalkHelpLLoc

@[expose] public noncomputable section

/-! L4, located: the head spine a segment of the walk normalises. `HeadG w thru σ`: no dead claim and no dead lender
    on the head spine (pins, dead-owner wraps, and live lenders when `thru`). `SpineTo`: a node reached through pins and
    dead-owner wraps. A dead claim on the spine of a code whose unfolding is below a type not hollow has a content that
    is not `none` (`spineTo_claim_none`). -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open ResCore
open Worlds (dead)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]

/-- The head spine at `w` has no dead claim and no dead lender; live lenders stop it unless `thru`. -/
def HeadG (w : World) (thru : Bool) : Share CAtom K B → Prop
  | .pin _ σ => HeadG w thru σ
  | .life .show s X => dead w s = false ∧ (thru = true → HeadG w thru X)
  | .life (.edit _ _) e κ =>
      dead w e = true → (∀ L, κ ≠ .none L) → (∀ s L, κ ≠ .life .show s (.none L)) → HeadG w thru κ
  | .life .none t _ => dead w t = false
  | _ => True

/-- A node reached through pins and dead-owner wraps. -/
inductive SpineTo (w : World) : Share CAtom K B → Share CAtom K B → Prop
  | refl {σ : Share CAtom K B} : SpineTo w σ σ
  | pin {y : Nat} {σ x : Share CAtom K B} : SpineTo w σ x → SpineTo w (.pin y σ) x
  | wrap {C P κ x : Share CAtom K B} {e : CAtom} : dead w e = true → SpineTo w κ x →
      SpineTo w (.life (.edit C P) e κ) x

/-- A dead claim on the spine whose content is `none` contradicts an unfolding below a type that is not hollow,
    under a single-valued log: kept, its promise admits `none`; unfolded, its content unfolds to `none`. -/
theorem spineTo_claim_none {w : World} {L : Slot → (Share CAtom K B × Loc) → Prop} {D : Atom → Prop}
    (hfun : ∀ t c₁ c₂, L t c₁ → L t c₂ → c₁ = c₂) {t : Slot} {P T : Share CAtom K B} {L₀ : Layout B} {ℓ : Loc}
    (hdt : dead w t = true) (hL : L t ((.none L₀ : Share CAtom K B), ℓ)) (hP : LeF LeHf w (.none L₀) P)
    (hT : T.hollow (dead w) = false) :
    ∀ {σ : Share CAtom K B}, SpineTo w σ (.life .none t P) → ∀ {R : Share CAtom K B}, ResF true L D (σ, ℓ) R →
      LeF LeHf w R T → False := by
  intro σ hS
  generalize hx : (Share.life .none t P : Share CAtom K B) = x at hS
  induction hS with
  | refl =>
    subst hx
    intro R hR hRT
    rcases ResF.inv_none hR with rfl | ⟨c', -, hc', hl, -, hn, h'⟩
    · have hPh : P.hollow (dead w) = true := hollow_of_leF _ _ hP rfl
      have hRh : (Share.life .none t P : Share CAtom K B).hollow (dead w) = true := by
        rw [← hdR_hollow]; simpa [Share.hdR, hdt, hdR_hollow] using hPh
      exact not_leF_hollow hRT hRh hT
    · obtain ⟨c₁, ℓ₁⟩ := c'
      simp only at hl
      subst hl
      have e := hfun _ _ _ hc' hL
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, -⟩ := e
      rw [ResF.inv_noneLeaf h'] at hn
      simp [Share.isNone] at hn
  | pin _ ih =>
    intro R hR hRT
    obtain ⟨ρ, rfl, hρ⟩ := ResF.inv_pin hR
    exact ih hx hρ ((PeelW.pin .refl).leF hRT)
  | wrap he _ ih =>
    intro R hR hRT
    rcases ResF.inv_edit hR with rfl | ⟨R_C, rfl, -⟩ | ⟨R_C, R_σ, rfl, -, -, hσ⟩
    · exact ih hx .keep ((PeelW.wrap he .refl).leF hRT)
    · exact ih hx .keep ((PeelW.wrap he .refl).leF hRT)
    · exact ih hx hσ ((PeelW.wrap he .refl).leF hRT)

end Pure

end BorrowCheck.BL.RawI
