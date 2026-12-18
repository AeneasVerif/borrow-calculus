module

public import BorrowCheck.BL.Sem.OwnCellI
public import BorrowCheck.BL.Sem.ResCoreUpLoc

@[expose] public noncomputable section

/-! L4, located: an owned place opened at the real unfolding. The stored code `σ₀` is held raw, its unfolding `r`
    through a held log is what the order sees; a child is handed out at its own unfolding, and the way back closes
    the cell at `r`, the siblings read through the same log. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open Islands2 (Codes Laws)
open ResCore (ResLaws)

section Pure

variable {Loc K B : Type} [LocGeom Loc] [Leaf K B] [LeafLe World K] [DecidableEq Loc] [DecidableEq K] [DecidableEq B]

/-- A deeply normal code without a pin on top keeps a claim on top. -/
theorem noClaimTop_of_dnf {L : Slot → LCode Loc K B → Prop} {D : Atom → Prop} {d : CAtom → Bool}
    (hD : ∀ e : Slot, D e.atom → d e = true) {σ₀ r : Share CAtom K B} {ℓ : Loc} (hp : ∀ x υ, σ₀ ≠ .pin x υ)
    (hn : σ₀.dnf d = true) (h : Codes.unf (W := World) L D ((σ₀, ℓ) : LCode Loc K B) (r, ℓ)) :
    ResCore.NoClaimTop σ₀ r := by
  rintro t P rfl
  have hs := ResLaws.srcHeadU_of hD hp (ResLaws.dnf_not_loanTop hp hn) (ResLaws.dnf_stripped hp hn) h
  exact hs.2

end Pure

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)]
  [IslandsExTok GF] [LeafI GF K] [IslandsG GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]
  [IslandsO GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ r : Share CAtom K B} {ℓ : Loc} {b : B} {Zs : LogL Loc K B} {Ds : List Atom}

theorem satF_of_unf (h : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)) :
    evLog (GF := GF) Zs Ds ⊢@{T} SatF ((σ, ℓ) : LCode Loc K B) (r, ℓ) := by
  unfold SatF
  iintro HE
  iexists (r, ℓ), Zs, Ds
  isplit; ipureintro; exact h
  isplitl [HE]; iexact HE
  iapply (leF_refl (GF := GF) (c := ((r, ℓ) : LCode Loc K B))); iempintro

theorem ownO_of_rawO_unf {g : Option ℚ}
    (h : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)) :
    evLog (GF := GF) Zs Ds ∗ rawO g σ ℓ ⊢@{T} ownO g r ℓ := by
  unfold ownO
  exact (sep_mono_left (satF_of_unf (GF := GF) h)).trans
    (exists_intro (Ψ := fun σ' => iprop(SatF ((σ', ℓ) : LCode Loc K B) (r, ℓ) ∗ rawO g σ' ℓ)) σ)

theorem ownI_of_rawI_unf (h : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)) :
    evLog (GF := GF) Zs Ds ∗ rawI σ ℓ ⊢@{T} ownI r ℓ := by
  rw [← ownO_none]; exact ownO_of_rawO_unf (g := none) h

theorem ownG_of_guardR_unf {l : ℚ} (h : Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σ, ℓ) : LCode Loc K B) (r, ℓ)) :
    evLog (GF := GF) Zs Ds ∗ GuardR l σ ℓ ⊢@{T} ownG l r ℓ := by
  rw [← ownO_some]; exact ownO_of_rawO_unf (g := some l) h

/-- `satF_map` with a held log: the map may use the log's unfoldings. -/
theorem satF_mapLog {c c' p q : LCode Loc K B} (F : Share CAtom K B → LCode Loc K B)
    (hF : ∀ (L : Slot → LCode Loc K B → Prop) (D : Atom → Prop) r, (∀ t x, finOf Zs t x → L t x) →
      (∀ a, a ∈ Ds → D a) → Codes.unf (W := World) L D c (r, c.2) → Codes.unf (W := World) L D c' (F r))
    (hle : ∀ r, leF (r, c.2) p ⊢@{T} leF (F r) q) : evLog (GF := GF) Zs Ds ∗ SatF c p ⊢@{T} SatF c' q := by
  unfold SatF
  iintro ⟨HE, %R, %Z₁, %D₁, %h, HE₁, H⟩
  obtain ⟨r, ℓ'⟩ := R
  have e : ℓ' = c.2 := ResLaws.loc h
  subst e
  iexists F r, Z₁ ++ Zs, D₁ ++ Ds
  isplit
  · ipureintro
    exact hF _ _ r finOf_right (fun _ h => List.mem_append_right _ h)
      (ResLaws.mono finOf_left (fun _ h => List.mem_append_left _ h) h)
  isplitl [HE₁ HE]
  · iapply (evLog_app (GF := GF) (Zs₁ := Z₁) (Zs₂ := Zs) (Ds₁ := D₁) (Ds₂ := Ds)); isplitl [HE₁]; iexact HE₁; iexact HE
  · iapply (hle r); iexact H

/-- A field replaced, the other fields unfolded through the held log. -/
theorem satF_setU {σs ρs : List (Share CAtom K B)} {i : Nat} (hl : ρs.length = σs.length) (hi : i < ρs.length)
    (hs : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), j ≠ i →
      Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[j], LocGeom.field ℓ j) : LCode Loc K B) (ρs[j], LocGeom.field ℓ j)) :
    evLog (GF := GF) Zs Ds ∗ SatF ((σ, LocGeom.field ℓ i) : LCode Loc K B) (ρs[i], LocGeom.field ℓ i) ⊢@{T}
      SatF ((.tuple (σs.set i σ), ℓ) : LCode Loc K B) (.tuple ρs, ℓ) := by
  have e : ρs = ρs.set i ρs[i] := (List.set_getElem_self hi).symm
  refine (satF_mapLog (c := ((σ, LocGeom.field ℓ i) : LCode Loc K B))
    (c' := ((.tuple (σs.set i σ), ℓ) : LCode Loc K B)) (p := (ρs[i], LocGeom.field ℓ i))
    (q := (.tuple (ρs.set i ρs[i]), ℓ)) (fun r => ((.tuple (ρs.set i r), ℓ) : LCode Loc K B))
    (fun L D r hL hD h => ResLaws.con_tuple (by simp [hl]) fun j h₁ h₂ => by
      by_cases e : i = j
      · subst e; simpa using h
      · simpa [List.getElem_set, e] using ResLaws.mono hL hD
          (hs j (by simpa using h₁) (by simpa using h₂) (Ne.symm e)))
    (fun _ => leF_tuple_set)).trans ?_
  rw [← e]

/-- A constructor field replaced, the other fields unfolded through the held log. -/
theorem satF_csetU {σs ρs : List (Share CAtom K B)} {n i : Nat} (hl : ρs.length = σs.length) (hi : i < ρs.length)
    (hs : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), j ≠ i →
      Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[j], LocGeom.cfield ℓ n j) : LCode Loc K B)
        (ρs[j], LocGeom.cfield ℓ n j)) :
    evLog (GF := GF) Zs Ds ∗ SatF ((σ, LocGeom.cfield ℓ n i) : LCode Loc K B) (ρs[i], LocGeom.cfield ℓ n i) ⊢@{T}
      SatF ((.variant b [(n, σs.set i σ)], ℓ) : LCode Loc K B) (.variant b [(n, ρs)], ℓ) := by
  have e : ρs = ρs.set i ρs[i] := (List.set_getElem_self hi).symm
  refine (satF_mapLog (c := ((σ, LocGeom.cfield ℓ n i) : LCode Loc K B))
    (c' := ((.variant b [(n, σs.set i σ)], ℓ) : LCode Loc K B)) (p := (ρs[i], LocGeom.cfield ℓ n i))
    (q := (.variant b [(n, ρs.set i ρs[i])], ℓ)) (fun r => ((.variant b [(n, ρs.set i r)], ℓ) : LCode Loc K B))
    (fun L D r hL hD h => ResLaws.con_con (by simp [hl]) fun j h₁ h₂ => by
      by_cases e : i = j
      · subst e; simpa using h
      · simpa [List.getElem_set, e] using ResLaws.mono hL hD
          (hs j (by simpa using h₁) (by simpa using h₂) (Ne.symm e)))
    (fun _ => (leF_tuple_set (ℓ := LocGeom.cfield ℓ n 0)).trans (leF_con_variant (List.mem_singleton_self _)))).trans ?_
  rw [← e]

/-- `tuple_closeO` at the unfolding `ρs` of the fields `σs`. -/
theorem tuple_closeOU {g : Option ℚ} {σs ρs : List (Share CAtom K B)} {i : Nat} (hl : ρs.length = σs.length)
    (hi : i < ρs.length)
    (hs : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), j ≠ i →
      Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[j], LocGeom.field ℓ j) : LCode Loc K B) (ρs[j], LocGeom.field ℓ j)) :
    evLog (GF := GF) Zs Ds ∗ liftI (Mem.node ℓ σs.length) ∗
      (∀ σ₁, rawI σ₁ (Mem.field GF ℓ i) -∗ rawsI (σs.set i σ₁) (Mem.field GF ℓ) 0) ∗
      ownI ρs[i] (Mem.field GF ℓ i) ⊢@{T} ownO g (.tuple ρs) ℓ := by
  unfold ownI
  iintro ⟨HE, Hn, HB, %σ₁, H1, HR⟩
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .tuple (σs.set i σ₁)) (τ := .tuple ρs) (ℓ := ℓ) (.tuple _))
  isplitl [HE H1]
  · iapply (satF_setU (GF := GF) (σ := σ₁) hl hi hs); isplitl [HE]; iexact HE; iexact H1
  · iapply (rawI_tuple_intro (GF := GF) (σs := σs.set i σ₁) (ℓ := ℓ) (List.length_set ..))
    isplitl [Hn]; iexact Hn
    iapply HB; iexact HR

/-- `con_closeO` at the unfolding `ρs` of the fields `σs`. -/
theorem con_closeOU {g : Option ℚ} {σs ρs : List (Share CAtom K B)} {n i : Nat} (hl : ρs.length = σs.length)
    (hi : i < ρs.length)
    (hs : ∀ j (h₁ : j < σs.length) (h₂ : j < ρs.length), j ≠ i →
      Codes.unf (W := World) (finOf Zs) (· ∈ Ds) ((σs[j], LocGeom.cfield ℓ n j) : LCode Loc K B)
        (ρs[j], LocGeom.cfield ℓ n j)) :
    evLog (GF := GF) Zs Ds ∗ liftI (Mem.cnode ℓ b n σs.length) ∗
      (∀ σ₁, rawI σ₁ (Mem.cfield GF ℓ n i) -∗ rawsI (σs.set i σ₁) (Mem.cfield GF ℓ n) 0) ∗
      ownI ρs[i] (Mem.cfield GF ℓ n i) ⊢@{T} ownO g (.variant b [(n, ρs)]) ℓ := by
  unfold ownI
  iintro ⟨HE, Hn, HB, %σ₁, H1, HR⟩
  iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant b [(n, σs.set i σ₁)]) (τ := .variant b [(n, ρs)]) (ℓ := ℓ)
    (.variant _ _ _))
  isplitl [HE H1]
  · iapply (satF_csetU (GF := GF) (σ := σ₁) hl hi hs); isplitl [HE]; iexact HE; iexact H1
  · iapply (rawI_con_intro (GF := GF) (ℓ := ℓ) (b := b) (σs := σs.set i σ₁) (n := n))
    isplitl [Hn]
    · iapply (cnode_len (GF := GF) (Loc := Loc) (K := K) (B := B) (List.length_set ..).symm); iexact Hn
    · iapply HB; iexact HR

end BorrowCheck.BL.RawI
