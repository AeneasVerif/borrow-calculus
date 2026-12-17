module

public import BorrowCheck.BL.Spec.LdFreshWit

@[expose] public section

/-! DECORATE assembled (`lodger-r12.md` §6.5, §7.2): BC's steps on the type with the facts the walk's rows ask
    (`TyCL`), a witness below the root type whose reachable nodes are walkable and whose live owners face their
    type, give a `WalkO`; by `WalkO.sound` the walked witness is below the written type. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL

variable {W : Type*} {A : Type} {K B : Type*} [Worlds W A] [Leaf K B] [LeafLe W K]

open Worlds (dead)

theorem PeelW.hdR_eq {w : W} {σ c : Share A K B} (h : PeelW w σ c) :
    ∀ v, w ≤ v → σ.hdR (dead v) = c.hdR (dead v) := by
  induction h with
  | refl => exact fun _ _ => rfl
  | pin _ ih => exact fun v hv => by simpa [Share.hdR] using ih v hv
  | «show» _ ih => exact fun v hv => by simpa [Share.hdR] using ih v hv
  | wrap he _ ih => exact fun v hv => by simp [Share.hdR, Worlds.dead_mono hv he, ih v hv]

theorem PeelW.leF {X : Rel W A K B} {w : W} {σ c τ : Share A K B} (h : PeelW w σ c) (hF : LeF X w σ τ) :
    LeF X w c τ :=
  leF_iff.2 fun v hv => by rw [← h.hdR_eq v hv]; exact leF_iff.1 hF v hv

end BorrowCheck.BL
