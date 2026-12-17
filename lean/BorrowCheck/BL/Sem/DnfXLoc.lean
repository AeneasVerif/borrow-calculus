module

public import BorrowCheck.BL.Sem.DnfLoc
public import BorrowCheck.BL.Sem.CertRLoc
public import BorrowCheck.BL.Sem.SameDnfLoc

@[expose] public noncomputable section

/-! L4: the registry's test with an escape (`dnfGX`): a dead claim passes when `none` is below its promise now,
    the one place where a pull cannot be `same` (`same_claim_none_fails`); and `SameU` at the real codes. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc]
  [DecidableEq K] [DecidableEq B]

local notation "T" => tProp GF (LCode Loc K B)

attribute [local instance] Classical.propDecidable

variable {σ P : Share CAtom K B} {σs : List (Share CAtom K B)} {a : CAtom} {b : B} {n x : Nat}

section Same

variable [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]

theorem sameUR_refl {c : LCode Loc K B} : emp ⊢@{T} SameU c c := by
  unfold SameU
  iintro -
  iexists [], []
  isplit
  · ipureintro; exact fun L D _ _ _ => ResCore.same_refl
  · iapply (evLog_nil (GF := GF) (C := LCode Loc K B)); iempintro

theorem sameUR_map {c c' d d' : LCode Loc K B}
    (h : ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop), FunL L →
      ResCore.same L D c c' → ResCore.same L D d d') :
    SameU c c' ⊢@{T} SameU d d' := by
  unfold SameU
  iintro ⟨%Zs, %Ds, %hs, H⟩
  iexists Zs, Ds
  isplit
  · ipureintro; exact fun L D hL hF hD => h L D hF (hs L D hL hF hD)
  · iexact H

theorem sameUR_dead {m : Atom} {c c' d d' : LCode Loc K B}
    (h : ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop), FunL L → D m →
      ResCore.same L D c c' → ResCore.same L D d d') :
    Timed.dead m ∗ SameU c c' ⊢@{T} SameU d d' := by
  unfold SameU
  iintro ⟨Hd, %Zs, %Ds, %hs, H⟩
  iexists Zs, Ds ++ [m]
  isplit
  · ipureintro
    exact fun L D hL hF hD => h L D hF (hD m (by simp))
      (hs L D hL hF (fun a ha => hD a (List.mem_append_left _ ha)))
  · iapply (ResCore.evLog_deaths (GF := GF) (C := LCode Loc K B)); iframe H
    iapply (BigSepL.bigSepL_singleton (Φ := fun _ (x : Atom) => (Timed.dead x : T))).2; iexact Hd

theorem sameUR_pure {c d : LCode Loc K B}
    (h : ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop), ResCore.same L D c d) :
    emp ⊢@{T} SameU c d :=
  (sameUR_refl (c := c)).trans (sameUR_map (c := c) (c' := c) fun L D _ _ => h L D)

end Same

end BorrowCheck.BL.RawI
