module

public import BorrowCheck.BL.Sem.ForgetI
public import BorrowCheck.BL.Sem.FocusI
public import BorrowCheck.BL.Sem.SettledLoc
public import BorrowCheck.BL.Sem.DnfSeatLoc
public import BorrowCheck.BL.Sem.ForgetRLoc

@[expose] public noncomputable section

/-! L4: freeing a box whose pointee may be forgotten: the pointer cell and the pointee's cell come out. -/

set_option linter.unusedSectionVars false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI

variable {GF : BundledGFunctors} {Loc Val K B : Type} [LocGeom Loc] [Mem GF Loc Val B] [Leaf K B] [LeafLe World K]
  [DecidableEq Loc] [DecidableEq K] [DecidableEq B] [IslandsTok GF (LCode Loc K B)] [IslandsIdxTok0 GF (LCode Loc K B)] [IslandsExTok GF] [LeafI GF K]
  [IslandsG GF (LCode Loc K B) interpI] [IslandsO GF (LCode Loc K B) interpI] [IslandsIdxTok GF (LCode Loc K B) interpI]

local notation "T" => tProp GF (LCode Loc K B)

variable {σ : Share CAtom K B} {ℓ ℓ' : Loc} {b : B}

/-- A box whose pointee is below the empty share: the pointer cell and a cell of the pointee's layout. -/
theorem free_ptr [IslandsTokBind GF (LCode Loc K B)] [IslandsEx GF (LCode Loc K B) interpI]
    [IslandsFin GF (LCode Loc K B) interpI] : leF (σ, ℓ) (.empty σ.layout, ℓ) ∗ ownI (.ptr b σ) ℓ' ⊢@{T}
    upd iprop(∃ ℓ₁, liftI (Mem.ptr ℓ' b ℓ₁ σ.layout) ∗ boxTok b ℓ₁ ∗ liftI (Mem.cell ℓ₁ σ.layout)) := by
  iintro ⟨#Hle, HO⟩
  ihave #HS := leF_ptr_leS (GF := GF) (σ := σ) (τ := .empty σ.layout) (b := b) (ℓ' := ℓ) rfl $$ Hle
  ihave HO := sub (GF := GF) (τ := .ptr b σ) (τ' := .ptr b (.empty σ.layout)) (ℓ := ℓ') $$ [HO]
  · isplitl []
    · iapply (leS_leF (GF := GF) (Loc := Loc) (σ := .ptr b σ) (τ := .ptr b (.empty σ.layout)) (ℓ := ℓ')); iexact HS
    · iexact HO
  imod own_dnfW (GF := GF) (K := K) (τ := .ptr b (.empty σ.layout)) (ℓ := ℓ') $$ HO
    with ⟨%σ₀, %r, %Zs, %Ds, %⟨hp, hv, hu, d, hD, hn⟩, -, HE, #Hle₀, #HW, HR⟩
  ihave Hi := leF_ptr_whnf (GF := GF) (σ := r) (τ := .empty σ.layout) (b := b) (ℓ := ℓ') $$ []
  · isplitl []
    · iapply (solidN_empty (GF := GF) (Loc := Loc) (K := K) (L := σ.layout)); iempintro
    isplitl [] <;> iassumption
  icases Hi with (HV | ⟨%σ', %e, Hf⟩)
  · iexfalso; icases HV with %hv'
    exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ') : LCode Loc K B)) hD hp hn hu hv') hv
  subst e
  obtain ⟨X, rfl⟩ := ResCore.ResLaws.ptr_dnf (R := ((Share.ptr b σ', ℓ') : LCode Loc K B)) hD hp hn hu rfl
  obtain ⟨hlX, hX⟩ := ResCore.ResLaws.ptr_pointee hu
  rw [rawI_ptr]
  icases HR with ⟨%ℓ₁, Hp, Htk, HR⟩
  ihave #Hf' := Hf $$ %ℓ₁
  ihave %hl := leF_layout (GF := GF) (r := (σ', ℓ₁)) (q := (.empty σ.layout, ℓ₁)) $$ Hf'
  simp only [Share.layout] at hl
  ihave HC := forget (GF := GF) (K := K) (τ := .empty σ.layout) (L := σ.layout) (ℓ := ℓ₁) $$ [HR HE]
  · isplitl []
    · iapply (leF_refl (GF := GF) (c := ((Share.empty σ.layout, ℓ₁) : LCode Loc K B))); iempintro
    unfold ownI
    rcases hX with rfl | ⟨y, X₀, ρ, rfl, rfl, hρ⟩
    · ihave HE := evLog_drop (GF := GF) (Zs := Zs) (Ds := Ds) $$ HE
      iexists σ'
      isplitl [HE]
      · iapply (leF_satF (GF := GF) (c := ((σ', ℓ₁) : LCode Loc K B))); iexact Hf'
      · iexact HR
    · ihave ⟨%hy, HR⟩ := (show rawI (GF := GF) (.pin y X₀) ℓ₁ ⊢@{T} iprop(⌜Mem.addr GF ℓ₁ = y⌝ ∧ rawI X₀ ℓ₁) by
        rw [rawI]) $$ HR
      iexists X₀
      isplitl [HE]
      · unfold SatF
        iexists ((ρ, ℓ₁) : LCode Loc K B), Zs, Ds
        isplit; ipureintro; exact hρ ℓ₁ hy
        isplitl [HE]; iexact HE
        iapply (leF_trans (GF := GF) (c' := ((Share.pin y ρ, ℓ₁) : LCode Loc K B))); isplitl []
        · iapply (leS_leF (GF := GF) (σ := ρ) (τ := .pin y ρ) (ℓ := ℓ₁))
          iapply (leS_pin (GF := GF) (Loc := Loc) (x := y) (σ := ρ)); iempintro
        · iexact Hf'
      · iexact HR
  imod HC
  imodintro
  iexists ℓ₁
  rw [hlX, ← hl]
  isplitl [Hp]; iexact Hp; isplitl [Htk]; iexact Htk; iassumption

end BorrowCheck.BL.RawI
