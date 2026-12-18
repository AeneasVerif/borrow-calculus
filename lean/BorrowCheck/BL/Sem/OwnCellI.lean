module

public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.CellLoc

@[expose] public noncomputable section

/-! L4: owned places read in place: the ways back through a cell under any guard, an owned place with the reader's token
    beside it (`ownS`), the pointer step of an owned place, and the layout of a value. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ σ' τ C P : Share CAtom K B} {a : Atom} {ℓ : Loc} {b : B} {L : Layout B} {Bk : tProp GF (LCode Loc K B)}

/-- `ptr_close` under any guard. -/
theorem ptr_closeO {g : Option ℚ} {ℓ' : Loc} (h : ∀ x, σ'.pinOf = some x → Mem.addr GF ℓ' = x) :
    liftI (Mem.ptr ℓ b ℓ' σ'.layout) ∗ boxTok b ℓ' ∗ ownP (Leaf.isRef (K := K) b) σ' ℓ' ⊢@{T}
      ownO g (.ptr b σ') ℓ := by
  unfold ownP
  iintro ⟨Hp, Htk, %σ₁, %hr, H1, HR⟩
  ihave ⟨%hl, H1⟩ := (satF_layout (GF := GF) (σ := σ₁) (τ := σ') (ℓ := ℓ') (ℓ' := ℓ')) $$ H1
  have hp : ∀ r : Share CAtom K B, σ'.pinOf = Option.none ∨ (Share.pin (Mem.addr GF ℓ') r).pinOf = σ'.pinOf := by
    intro r
    cases e : σ'.pinOf with
    | none => exact .inl rfl
    | some y => exact .inr (by rw [← h y e]; rfl)
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .ptr b (.pin (Mem.addr GF ℓ') σ₁)) (τ := .ptr b σ') (ℓ := ℓ) (.ptr _ _))
  isplitl [H1]
  · iapply (satF_map (GF := GF) (c := (σ₁, ℓ')) (p := (σ', ℓ')) (fun r => (.ptr b (.pin (Mem.addr GF ℓ') r), ℓ))
      (fun _ _ _ hu => ResCore.ResLaws.con_ptr hu rfl ℓ)
      (fun r => (leF_pin_l (GF := GF) (Loc := Loc) (x := Mem.addr GF ℓ') (σ₁ := r) (τ₁ := σ') (ℓ := ℓ')).trans
        (leF_ptr (GF := GF) (b := b) (ℓ := ℓ) (ℓ' := ℓ') (σ := .pin (Mem.addr GF ℓ') r) (τ := σ') (hp r))))
    iexact H1
  · iapply (rawI_ptr_pin (GF := GF) (σ := σ₁) (ℓ := ℓ) (b := b) (ℓ' := ℓ') hl hr)
    iframe Hp Htk HR

theorem valI_cellHead : ∀ (σ : Share CAtom K B) (v : Val), valI σ v ⊢@{T} ⌜CellHead σ⌝ ∧ valI σ v
  | .val k, _ => and_intro (pure_intro (.val k)) .rfl
  | .empty L, _ => and_intro (pure_intro (.empty L)) .rfl
  | .tuple σs, _ => and_intro (pure_intro (.tuple σs)) .rfl
  | .ptr b σ, _ => and_intro (pure_intro (.ptr b σ)) .rfl
  | .fn (.decl k) ats b, _ => and_intro (pure_intro (.fn k ats b)) .rfl
  | .variant b [(n, σs)], _ => and_intro (pure_intro (.variant b n σs)) .rfl
  | .variant b [], v => by rw [valI, valAltsI]; exact false_elim
  | .variant b (_ :: _ :: _), v => by rw [valI, valAltsI]; exact false_elim
  | .none _, v => by rw [valI]; exact false_elim
  | .life _ _ _, v => by rw [valI]; exact false_elim
  | .pin _ _, v => by rw [valI]; exact false_elim
  | .nom _ _ _ _, v => by rw [valI]; exact false_elim
  | .fn (.ty _) _ _, v => by rw [valI]; exact false_elim
  | .ex xs σ, v => by
    cases σ with
    | variant b alts =>
      cases alts with
      | nil => rw [valI, valAltsI_at]; exact sep_elim_right.trans false_elim
      | cons p rest =>
        cases rest with
        | nil => rcases p with ⟨n, σs⟩; exact and_intro (pure_intro (.ex (.variant b n σs))) .rfl
        | cons _ _ => rw [valI, valAltsI_at]; exact sep_elim_right.trans false_elim
    | _ =>
      rw [valI]
      · exact false_elim
      · intro _ _ e; cases e

/-- A value put into a cell makes a place under any guard: a value is a cell. -/
theorem ownO_put {g : Option ℚ} {τ : Share CAtom K B} {v : Val} :
    liftI (Mem.pt ℓ v) ∗ ownVI τ v ⊢@{T} ownO g τ ℓ := by
  unfold ownVI
  iintro ⟨Hp, %σ, Hle, HV⟩
  ihave ⟨%hc, HV⟩ := valI_cellHead (GF := GF) (Loc := Loc) (K := K) (B := B) σ v $$ HV
  iapply (ownO_cellS (GF := GF) (g := g) (σ := σ) (τ := τ) (ℓ := ℓ) hc)
  isplitl [Hle]
  · iapply (satV_satF (GF := GF) (Loc := Loc) (σ := σ) (τ := τ) (ℓ := ℓ)); iexact Hle
  · iapply (putW σ ℓ v); isplitl [Hp] <;> iassumption

/-! ## Owned counterparts: the place after a move, the layout of a value -/

theorem valAltsI_at_fits {B₀ : Finset Atom} : ∀ (alts : List (Nat × List (Share CAtom K B))) (b : B) (v : Val),
    valAltsI_at B₀ alts b v ⊢@{T} ⌜Mem.Fits (GF := GF) (Loc := Loc) v (.base b)⌝
  | [], _, _ => by rw [valAltsI_at]; exact false_elim
  | [(n, σs)], b, v => by
    rw [valAltsI_at]
    iintro ⟨%vs, %hc, -⟩
    ipureintro; exact Mem.fits_con hc
  | _ :: _ :: _, _, _ => by rw [valAltsI_at]; exact false_elim

theorem valAltsI_fits (alts : List (Nat × List (Share CAtom K B))) (b : B) (v : Val) :
    valAltsI alts b v ⊢@{T} ⌜Mem.Fits (GF := GF) (Loc := Loc) v (.base b)⌝ := by
  rw [← valAltsI_at_empty]; exact valAltsI_at_fits alts b v

mutual
theorem valI_fits : ∀ (σ : Share CAtom K B) (v : Val), valI σ v ⊢@{T} ⌜Mem.Fits (GF := GF) (Loc := Loc) v σ.layout⌝
  | .val k, v => by
    rw [valI]
    exact (liftI_mono (RawI.LeafI.interp_fits (GF := GF) (Loc := Loc) (B := B))).trans liftI_pure
  | .empty L, v => by rw [valI]; exact liftI_pure
  | .tuple σs, v => by
    rw [valI, Share.layout_tuple]
    iintro ⟨%vs, %e, HV⟩
    ihave %h := valsI_fits σs vs $$ HV
    ipureintro; subst e; exact Mem.fits_tup h
  | .variant b alts, v => by rw [valI, Share.layout_variant]; exact valAltsI_fits alts b v
  | .ptr b σ, v => by
    rw [valI, Share.layout_ptr]
    iintro ⟨%ℓ', Hi, -⟩
    ihave %h := (liftI_mono sep_elim_left).trans (liftI_pure (GF := GF) (Loc := Loc) (K := K) (B := B)) $$ Hi
    ipureintro; exact Mem.fits_ptr h
  | .none _, _ => by rw [valI]; exact false_elim
  | .life _ _ _, _ => by rw [valI]; exact false_elim
  | .pin _ _, _ => by rw [valI]; exact false_elim
  | .fn (.decl k) ats b, v => by
    rw [valI, Share.layout_fn]
    exact (liftI_mono (RawI.LeafI.fnInterp_fits (GF := GF) (Loc := Loc) (K := K) (B := B))).trans liftI_pure
  | .nom _ _ _ _, _ | .fn (.ty _) _ _, _ => by rw [valI]; exact false_elim
  | .ex xs σ, v => by
    cases σ with
    | variant b alts =>
      rw [valI, Share.layout_ex, Share.layout_variant]
      exact sep_elim_right.trans (valAltsI_at_fits alts b v)
    | _ =>
      rw [valI]
      · exact false_elim
      · intro _ _ e; cases e
termination_by σ => 3 * σ.size
decreasing_by simp only [Share.size]; omega

theorem valsI_fits : ∀ (σs : List (Share CAtom K B)) (vs : List Val),
    valsI σs vs ⊢@{T} ⌜List.Forall₂ (Mem.Fits (GF := GF) (Loc := Loc)) vs (σs.map Share.layout)⌝
  | [], [] => by rw [valsI]; exact pure_intro .nil
  | σ :: σs, v :: vs => by
    rw [valsI]
    iintro ⟨H, Hs⟩
    ihave %h₁ := valI_fits σ v $$ H
    ihave %h₂ := valsI_fits σs vs $$ Hs
    ipureintro; exact .cons h₁ h₂
  | [], v :: vs => by
    have e : valsI (GF := GF) ([] : List (Share CAtom K B)) (v :: vs) = iprop(False) := by rw [valsI] <;> simp
    rw [e]; exact false_elim
  | σ :: σs, [] => by
    have e : valsI (GF := GF) (σ :: σs) ([] : List Val) = iprop(False) := by rw [valsI] <;> simp
    rw [e]; exact false_elim
termination_by σs => 3 * Share.sizes σs + 1
decreasing_by
  all_goals simp only [Share.sizes]
  all_goals have := σ.one_le_size
  all_goals omega
end

/-- A value of type `τ` fits the layout of `τ`. -/
theorem ownVI_fits {τ : Share CAtom K B} {v : Val} :
    ownVI τ v ⊢@{T} ⌜Mem.Fits (GF := GF) (Loc := Loc) v τ.layout⌝ := by
  unfold ownVI
  iintro ⟨%σ, HS, HV⟩
  ihave %hl := satV_layout (GF := GF) (Loc := Loc) (σ := σ) (τ := τ) $$ HS
  ihave %h := valI_fits (GF := GF) (Loc := Loc) σ v $$ HV
  ipureintro; exact hl ▸ h

end BorrowCheck.BL.RawI
