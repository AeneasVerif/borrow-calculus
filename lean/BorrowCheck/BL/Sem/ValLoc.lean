module

public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! Located-code level: what is below a value leaf, with the world-free packaging the value layer uses. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

section Pure

variable {K B : Type} [Leaf K B] [LeafLe World K] {w : World} {σ : Share CAtom K B} {k : K}

/-- `k'` is below `k` at some time (for BC's leaves the order does not depend on the time). -/
abbrev leafLeE (k' k : K) : Prop := ∃ w : World, LeafLe.le w k' k

/-- A head-normal share below a value leaf is a value leaf below it, or made as nobody. -/
theorem whnf_le_val (h : w ⊩ σ ≤ .val k) (hw : σ.Whnf (Worlds.dead w)) :
    σ.Void ∨ ∃ k', σ = .val k' ∧ LeafLe.le w k' k := by
  obtain ⟨σ', hu, hc | ha⟩ := le_val_inv h
  · obtain ⟨k', rfl, hk⟩ := hc
    exact .inr ⟨k', (hw.unwraps hu rfl).1.symm, hk⟩
  · obtain ⟨rfl, hs⟩ := hw.unwraps hu (by rw [ha]; rfl)
    exact .inl (Share.void_of_absurd hs hw.2 ha)

end Pure

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

/-- Below a value leaf, a share that is head-normal at every time is a leaf below it, or made as nobody. -/
theorem leS_val_inv {σ : Share CAtom K B} {k : K} (hw : ∀ d, σ.Whnf d) :
    leS (GF := GF) (Loc := Loc) σ (.val k) ⊢@{T} ⌜σ.Void ∨ ∃ k', σ = .val k' ∧ leafLeE k' k⌝ :=
  fact_elim.trans (now_elim fun w (h : w ⊩ σ ≤ₕ .val k) =>
    (whnf_le_val (leHf_le h) (hw _)).imp_right fun ⟨k', e, hk⟩ => ⟨k', e, w, hk⟩)

/-- Below a value leaf, a head-normal share is a value leaf below it, or made as nobody. -/
theorem leF_val_whnf {σ : Share CAtom K B} {k : K} {ℓ : Loc} :
    leF (σ, ℓ) (.val k, ℓ) ∗ whnfN σ ⊢@{T} ⌜σ.Void ∨ ∃ k', σ = .val k' ∧ leafLeE k' k⌝ :=
  (sep_mono_left fact_elim).trans <| now_sep_now.trans <| now_elim fun w h =>
    (whnf_le_val (leHf_le h.1.2) h.2).imp_right fun ⟨k', e, hk⟩ => ⟨k', e, w, hk⟩

end BorrowCheck.BL.RawI
