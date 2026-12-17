module

public import BorrowCheck.BL.Spec.SoundPort

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The doubts on the meanings of `Spec/Sound.lean`. A lender that lives is never droppable. Two BC derivations
    once refused by the order and now accepted (a live lender of a content from which nothing can be read is
    vacant for the owner): `Subtype-SharedLoan-Right` and `Subtype-SharedLoan` at a mutably lent content. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC
open Worlds (dead)

section General
variable {W A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W} {a : A} {σ T : Share A K B}

/-- An alive lender is not droppable. -/
theorem not_droppable_show (ha : dead w a = false) : ¬ (Share.life .show a σ).Droppable w := by
  intro h
  exact ((Share.droppable_iff.1 h w le_rfl).2) (.live (fun _ _ h => by cases h) ha)

end General

variable [Adts]

/-- **`Subtype-SharedLoan-Right` at a mutably lent content.** BC derives
    `mutLoan β l ≤ shrLoan α (mutLoan β l)` (Subtype-Refl, Subtype-SharedLoan-Right). -/
theorem bc_shrLoanRight_mutLoan (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (α β : Lifetime) (l : Literal.Ty) :
    SubtypeM D Δ Γ ∅ .regular (.mutLoan (some (.free β)) (.lit l))
      (.shrLoan (some (.free α)) (.mutLoan (some (.free β)) (.lit l))) :=
  .shrLoanRight (α := some α) rfl .refl

/-- **`Subtype-SharedLoan` at a mutably lent content.** BC derives
    `shrLoan α (mutLoan δ l) ≤ shrLoan β (mutLoan δ l)` from `α ≤ β`. -/
theorem bc_shrLoan_mutLoan (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (α β δ : Lifetime)
    (hαβ : LftLe Γ (some α) (some β)) (l : Literal.Ty) :
    SubtypeM D Δ Γ ∅ .regular (.shrLoan (some (.free α)) (.mutLoan (some (.free δ)) (.lit l)))
      (.shrLoan (some (.free β)) (.mutLoan (some (.free δ)) (.lit l))) :=
  .shrLoan (α := some α) (β := some β) rfl rfl hαβ .refl

end BorrowCheck.BL.Sound
