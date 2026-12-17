module

public import BorrowCheck.BL.Logic.IslandsDerived

@[expose] public noncomputable section

/-! Lenses into the contents of a ticket: a META-level entailment that the reads show a frozen content of a
    code, without taking anything out for good. Generic in `interp`. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.IslandsI

open Iris Iris.BI Timed BigSepL
open Islands2 (Codes)

variable {GF : BundledGFunctors} {C : Type} [DecidableEq C] [Codes World C] [IslandsTok GF C]
  {interp : C → tProp GF C} {X₀ : Type} [Islands2.Seat.SeatCodes C X₀] [IslandsG GF C interp]

variable {θ θ' : IslandsG.Tk (interp := interp)} {c c' : C} {X : tProp GF C}

theorem stripAt_false {f : Finset (Islands2.End C)} : stripAt f (iprop(False) : tProp GF C) ⊢ False :=
  fun w g => by rw [stripAt_at]; exact and_elim_r

section Acc

variable {P Q R : tProp GF C} {f : Finset (Islands2.End C)}

theorem sSep {f : Finset (Islands2.End C)} {P Q : tProp GF C} :
    stripAt f iprop(P ∗ Q) ⊣⊢ ∃ f₁ f₂, ⌜f = f₁ ∪ f₂ ∧ Disjoint f₁ f₂⌝ ∧ (stripAt f₁ P ∗ stripAt f₂ Q) := stripAt_sep

theorem sLift {f : Finset (Islands2.End C)} {A : IProp GF} :
    stripAt f (liftI A : tProp GF C) ⊣⊢ ⌜f = ∅⌝ ∧ liftI A := stripAt_liftI

/-- A part of a stripped content, with the way back. -/
theorem stripAt_acc : stripAt f iprop(Q ∗ (Q -∗ P)) ⊢ ∃ f', ⌜f' ⊆ f⌝ ∧ (stripAt f' Q ∗ (stripAt f' Q -∗ stripAt f P)) := by
  refine stripAt_sep.1.trans (exists_elim fun f₁ => exists_elim fun f₂ => pure_elim_left fun ⟨hf, hd⟩ => ?_)
  iintro ⟨HQ, HW⟩
  iexists f₁
  isplit
  · ipureintro; rw [hf]; exact Finset.subset_union_left
  iframe HQ
  iintro HQ
  iapply (stripAt_mono (P := iprop(Q ∗ (Q -∗ P))) wand_elim_right)
  iapply (sSep (f := f) (P := Q) (Q := iprop(Q -∗ P))).2
  iexists f₁, f₂
  isplit; ipureintro; exact ⟨hf, hd⟩
  isplitl [HQ] <;> iassumption

theorem stripAt_cell {A : IProp GF} : stripAt f iprop(liftI A ∗ R) ⊣⊢ liftI A ∗ stripAt f R := by
  constructor
  · iintro H
    ihave ⟨%f₁, %f₂, %h, H1, H2⟩ := (sSep (f := f) (P := liftI A) (Q := R)).1 $$ H
    ihave ⟨%e, HA⟩ := (sLift (f := f₁) (A := A)).1 $$ H1
    obtain ⟨hf, -⟩ := h
    subst e; rw [Finset.empty_union] at hf; subst hf
    iframe HA; iexact H2
  · iintro ⟨HA, H⟩
    iapply (sSep (f := f) (P := liftI A) (Q := R)).2
    iexists ∅, f
    isplit; ipureintro; exact ⟨(Finset.empty_union f).symm, Finset.disjoint_empty_left f⟩
    isplitl [HA]
    · iapply (sLift (C := C) (GF := GF) (f := (∅ : Finset (Islands2.End C))) (A := A)).2; isplit; ipureintro; rfl; iexact HA
    · iexact H

end Acc

end BorrowCheck.BL.IslandsI
