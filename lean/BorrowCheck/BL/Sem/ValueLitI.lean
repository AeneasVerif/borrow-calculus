module

public import BorrowCheck.BL.Sem.ValueI
public import BorrowCheck.BL.Sem.ValLoc

@[expose] public noncomputable section

/-! L4: values of a value type: a value owned at a value leaf is a leaf value, and holds no end. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

/-- A value owned at a value leaf is a leaf value of a leaf below it. -/
theorem ownVI_val_elim {k : K} {v : Val} :
    ownVI (GF := GF) (.val k) v ⊢@{T} ∃ k', ⌜leafLeE k' k⌝ ∧ liftI (LeafI.interp Loc B k' v) := by
  unfold ownVI
  iintro ⟨%σ, HS, HV⟩
  have hw : ValHead σ ∨ ∀ v', valI (GF := GF) (Loc := Loc) σ v' ⊢ False := by
    cases σ <;> first | exact .inl trivial | exact .inr fun _ => by rw [valI]
  rcases hw with hw | hf
  · ihave ⟨%R, %hR, #Hle⟩ := (satV_open (GF := GF) (Loc := Loc) (σ := σ) (τ := .val k)) $$ HS
    obtain ⟨hRv, hvoid, hval, -⟩ := hR.valHead hw
    have hwR : ∀ d, R.Whnf d := by
      cases R <;> first | exact fun _ => ⟨.inl trivial, id⟩ | exact fun _ => Share.whnf_fn | exact hRv.elim
    ihave %h := leS_val_inv (GF := GF) (Loc := Loc) (σ := R) (k := k) hwR $$ Hle
    rcases h with hv | ⟨k', rfl, hk⟩
    · iexfalso; iapply (valI_void (GF := GF) (Loc := Loc) (hvoid hv)); iexact HV
    · obtain rfl := hval k' rfl
      rw [valI]
      iexists k'
      isplit
      · ipureintro; exact hk
      · iexact HV
  · iexfalso; iapply (hf v); iexact HV

/-- A leaf value of a leaf makes a value of it. -/
theorem ownVI_val_intro {k : K} {v : Val} : liftI (LeafI.interp Loc B k v) ⊢@{T} ownVI (GF := GF) (.val k) v := by
  refine .trans ?_ (ownVI_mk (σ := .val k))
  iintro H
  isplitl []
  · iapply (leS_satV (GF := GF) (Loc := Loc) (σ := .val k) (τ := .val k))
    iapply (leS_refl (GF := GF) (Loc := Loc) (σ := .val k)); iempintro
  · rw [valI]; iexact H

/-- The value of a value leaf, as the leaf's fact (holds no end): exact when the leaf's facts grow along the order
    of leaves. -/
theorem ownVI_val {k : K} {v : Val}
    (hmono : ∀ k', leafLeE k' k → LeafI.interp Loc B k' v ⊢ LeafI.interp (GF := GF) Loc B k v) :
    ownVI (GF := GF) (.val k) v ⊢@{T} liftI (LeafI.interp Loc B k v) :=
  ownVI_val_elim.trans (exists_elim fun k' => pure_elim_left fun h => liftI_mono (hmono k' h))

end BorrowCheck.BL.RawI
