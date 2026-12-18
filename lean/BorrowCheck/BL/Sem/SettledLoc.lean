module

public import BorrowCheck.BL.Sem.CodeLoc

@[expose] public noncomputable section

/-! Located codes: the pointee of a live borrow, from the laws of shares. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes)

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ τ C P : Share CAtom K B} {a : CAtom} {ℓ : Loc} {b : B} {L : Layout B}

theorem leF_edit : leF (σ, ℓ) (C, ℓ) ⊢@{T} leF (.life (.edit σ P) a (.none L), ℓ) (.life (.edit C P) a (.none L), ℓ) :=
  fact_mono fun _ h => ⟨rfl, leHf_edit_same h.2 (leHf_refl _ _)⟩

/-- The orders read a slot only through its atom. -/
theorem leF_edit_at {a' : CAtom} (h : a.atom = a'.atom) :
    leF (σ, ℓ) (C, ℓ) ⊢@{T} leF (.life (.edit σ P) a (.none L), ℓ) (.life (.edit C P) a' (.none L), ℓ) :=
  fact_mono fun _ h' => ⟨rfl, leHf_edit h'.2 (leHf_refl _ _) fun _ _ hd =>
    IslandsReal.dead_iff.2 (h ▸ IslandsReal.dead_iff.1 hd)⟩

theorem leF_loan_at {a' : CAtom} (h : a.atom = a'.atom) :
    leF (σ, ℓ) (P, ℓ) ⊢@{T} leF (.life .none a σ, ℓ) (.life .none a' P, ℓ) :=
  fact_mono fun _ h' => ⟨rfl, leHf_loan_loan h'.2 fun _ _ hd =>
    IslandsReal.dead_iff.2 (h ▸ IslandsReal.dead_iff.1 hd)⟩

/-- The pointee of a live mutable borrow is solid now. -/
theorem solidN_edit : alive a.atom ⊢@{T} solidN (.life (.edit C P) a (.none L)) :=
  now_mono fun _ h => by simp [Share.silent, alive_iff.1 h]

/-- The pointee of a live shared borrow is solid now. -/
theorem solidN_read {U : Share CAtom K B} : alive a.atom ⊢@{T} solidN (.life (.read U) a (.none L)) :=
  now_mono fun _ h => by simp [Share.silent, alive_iff.1 h]

theorem solidN_empty : emp ⊢@{T} solidN (.empty L) := now_intro fun _ => by simp [Share.silent]

/-- A key at `a` is below the same key at `b` once `b` dies no later than `a`. -/
theorem leF_edit_incl {a' : CAtom} : incl a'.atom a.atom ⊢@{T}
    leF (.life (.edit C P) a (.none L), ℓ) (.life (.edit C P) a' (.none L), ℓ) :=
  stable_incl.trans (hence_mono (now_mono fun _ hinc => ⟨rfl, leHf_edit (leHf_refl _ _) (leHf_refl _ _)
    fun u hu hd => IslandsReal.dead_iff.2 (u.dead_down (hu.1 _ _ hinc) (IslandsReal.dead_iff.1 hd))⟩))

end BorrowCheck.BL.RawI
