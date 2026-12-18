module

public import BorrowCheck.BL.Sem.TypedI
public import BorrowCheck.BL.Sem.NomLoc
public import BorrowCheck.BL.Sem.DnfSeatLoc

@[expose] public noncomputable section

/-! L4: a place of a declared type is a place of the constructor type its tag cell names. Nothing moves: the
    witness is kept, its type is narrowed by the order. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC FromBC

variable {GF : BundledGFunctors} {Loc Val : Type} [Adts] [LocGeom Loc] [Mem GF Loc Val Shape] [DecidableEq Loc]
  [IslandsTok GF (LCode Loc BCK Shape)] [IslandsIdxTok0 GF (LCode Loc BCK Shape)] [LeafI GF BCK] [IslandsG GF (LCode Loc BCK Shape) interpI] [IslandsO GF (LCode Loc BCK Shape) interpI]
  {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
  {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
  {ι : Interp CAtom} {ℓ : Loc}

local notation "TP" => tProp GF (LCode Loc BCK Shape)

section Adt

include hD hd hlen

/-- Narrow a place of a declared type, under the optional guard of an island, to the constructor its tag cell names:
    the cell at hand, and the place at the constructor type once the constructor is rebuilt as a cell. -/
theorem own_adt_narrowO [IslandsFin GF (LCode Loc BCLeaf Shape) interpI] {g : Option ℚ} :
    ownO g (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) ℓ ⊢@{TP} upd iprop(∃ n m, ⌜n < T_d.constructors.length⌝ ∧
      (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) ∗
        (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) -∗
          ownO g (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs))))) ℓ))) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{TP} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn⟩ := hd
  ihave %hc := leF_adt_whnf (GF := GF) (σ := r) (ℓ := ℓ) hD hd hlen $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts, e⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu hv') hv
  obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu e
  subst e
  rcases alts' with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
  · iexfalso; rw [rawI, rawAltsI]; iexact HR
  · obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e
    ihave ⟨%hn', #Hc⟩ := leF_con_adt (GF := GF) (n := n) (σs := ρs) (ℓ := ℓ) hD hd hlen $$ Hle
    rw [rawI, rawAltsI]
    icases HR with ⟨Hn, HF⟩
    imodintro
    iexists n, σs.length
    isplit
    · ipureintro; exact hn'
    iframe Hn
    iintro Hn
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]) (ℓ := ℓ) (.variant _ _ _))
    isplitl [HE]
    · unfold SatF
      iexists ((.variant (.adt T (τs.map ι.shapeOf)) [(n, ρs)], ℓ) : LCode Loc BCK Shape), Zs, Ds
      isplit; ipureintro; exact hu
      isplitl [HE]; iexact HE; iexact Hc
    · iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ)); iframe
  · iexfalso; rw [rawI, rawAltsI]; iexact HR

end Adt

/-- Narrow a place of a set of variants, under the optional guard of an island, to the constructor its tag cell
    names: the cell at hand, and the place at that constructor's type once the constructor is rebuilt as a cell. -/
theorem own_variants_narrowO [IslandsFin GF (LCode Loc BCLeaf Shape) interpI]
    {V : List (Option (List Ty))} {g : Option ℚ} :
    ownO g (shareIn ι (.variants T τs V)) ℓ ⊢@{TP} upd iprop(∃ n m υs, ⌜Variants.lookup V n = some υs⌝ ∧
      (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) ∗
        (liftI (Mem.cnode ℓ (Shape.adt T (τs.map ι.shapeOf)) n m) -∗
          ownO g (shareIn ι (.cons T n τs υs)) ℓ))) := by
  iintro HO
  ihave HO := ownO_ownI (GF := GF) (g := g) (τ := shareIn ι (.variants T τs V)) (ℓ := ℓ) $$ HO
  imod own_dnfP (GF := GF) (τ := shareIn ι (.variants T τs V)) (ℓ := ℓ) $$ HO
    with ⟨%σ, %hp, Hs, #HD, HR⟩
  by_cases hv : σ.Void
  · iexfalso; iapply (rawI_void (GF := GF) (ℓ := ℓ) hv); iexact HR
  have hu0 : σ.unpin = σ := ResCore.unpin_of_not_pin hp
  have hW : dnfN σ ⊢@{TP} whnfN σ := by
    have := dnfN_whnfN_unpin (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (by rwa [hu0])
    rwa [hu0] at this
  ihave #HW := hW $$ HD
  ihave ⟨%r, %Zs, %Ds, %hu, #HDs, HE, #Hle, #Hr⟩ := satF_whnf_dnf (GF := GF) (σ := σ) (ℓ := ℓ) hp $$ [Hs]
  · isplitl [Hs]; iexact Hs; isplitl []; iexact HD; iexact HW
  ihave %hd := deaths_dnf (GF := GF) (Loc := Loc) (K := BCK) (B := Shape) (σ := σ) (Ds := Ds) $$ [HDs]
  · isplitl []; iexact HDs; iexact HD
  obtain ⟨d, hD', hn⟩ := hd
  ihave %hc := leF_variants_whnf (GF := GF) (σ := r) (ℓ := ℓ) (V := V) $$ [Hle Hr]
  · isplitl [] <;> iassumption
  rcases hc with hv' | ⟨alts, e⟩
  · exact absurd (ResCore.ResLaws.void_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu hv') hv
  obtain ⟨alts', rfl⟩ := ResCore.ResLaws.variant_dnf (R := ((r, ℓ) : LCode Loc BCK Shape)) hD' hp hn hu e
  subst e
  rcases alts' with _ | ⟨⟨n, σs⟩, _ | ⟨_, _⟩⟩
  · iexfalso; rw [rawI, rawAltsI]; iexact HR
  · obtain ⟨ρs, e, -, -⟩ := ResCore.ResLaws.inv_con hu
    simp only [Prod.mk.injEq, Share.variant.injEq, true_and, and_true] at e
    subst e
    ihave ⟨%υs, %hlu, #Hc⟩ := leF_con_variants (GF := GF) (n := n) (σs := ρs) (ℓ := ℓ) (V := V) $$ Hle
    rw [rawI, rawAltsI]
    icases HR with ⟨Hn, HF⟩
    imodintro
    iexists n, σs.length, υs
    isplit
    · ipureintro; exact hlu
    iframe Hn
    iintro Hn
    iapply (ownO_cellS (GF := GF) (g := g) (σ := .variant (.adt T (τs.map ι.shapeOf)) [(n, σs)]) (ℓ := ℓ) (.variant _ _ _))
    isplitl [HE]
    · unfold SatF
      iexists ((.variant (.adt T (τs.map ι.shapeOf)) [(n, ρs)], ℓ) : LCode Loc BCK Shape), Zs, Ds
      isplit; ipureintro; exact hu
      isplitl [HE]; iexact HE; iexact Hc
    · iapply (rawI_con_intro (GF := GF) (σs := σs) (ℓ := ℓ)); iframe
  · iexfalso; rw [rawI, rawAltsI]; iexact HR

end BorrowCheck.BL.RawI
