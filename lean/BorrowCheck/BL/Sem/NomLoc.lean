module

public import BorrowCheck.BL.Sem.CodeLoc
public import BorrowCheck.BL.Spec.NomUnfold

@[expose] public noncomputable section

/-! Located codes below a declared type: a head-normal witness below `T⟨αs, τs⟩` is a variant of its shape,
    and one alternative of it is below the constructor type of its tag. -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RawI

open Iris Iris.BI Timed IslandsI
open BorrowCheck.BC FromBC

variable {Loc : Type} [LocGeom Loc] [DecidableEq Loc] [Adts] {GF : BundledGFunctors} [IslandsTok GF (LCode Loc BCK Shape)]
  {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
  {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length)
  {ι : Interp CAtom} {σ : Share CAtom BCK Shape} {ℓ : Loc}

local notation "TP" => tProp GF (LCode Loc BCK Shape)

section Adt

include hD hd hlen

/-- Below a declared type is below the variant of its instantiated constructors. -/
theorem leF_adt_inst :
    leF (σ, ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      leF (σ, ℓ) (.variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs), ℓ) := by
  have h : emp ⊢@{TP} leF ((shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) : LCode Loc BCK Shape)
      (.variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs), ℓ) :=
    leF_of_spec (fun w => shareIn_adt_leHf_inst (w := w) hD hd hlen) rfl
  iintro #H
  iapply (leF_trans (GF := GF) (c' := ((shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) : LCode Loc BCK Shape)))
  isplitl []
  · iexact H
  · iapply h; iempintro

/-- Below a declared type, a head-normal share is a variant of its shape or made as nobody. -/
theorem leF_adt_whnf :
    leF (σ, ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ∗ whnfN σ ⊢@{TP}
      ⌜σ.Void ∨ ∃ alts, σ = .variant (.adt T (τs.map ι.shapeOf)) alts⌝ :=
  (sep_mono_left (leF_adt_inst hD hd hlen)).trans leF_variant_whnf

/-- One alternative below a declared type: its tag is a constructor, and it is below that constructor's type. -/
theorem leF_con_adt {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs), ℓ) ⊢@{TP}
      ⌜n < T_d.constructors.length⌝ ∧ leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ)
        (shareIn ι (.cons T n τs ((T_d.ctor n).types.map (Ty.subst (T_d.substParams αs τs)))), ℓ) := by
  refine (leF_adt_inst hD hd hlen).trans <| (leF_variant_alt (ℓ' := ℓ) List.mem_cons_self).trans <|
    exists_elim fun τs' => pure_elim_left fun hm => ?_
  unfold instAlts at hm
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hm
  simp only [List.length_mapIdx] at hi
  simp only [List.getElem_mapIdx, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  have hc : T_d.ctor i = T_d.constructors[i] := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hi]
  refine and_intro (pure_intro hi) ?_
  rw [shareIn_cons, hc, List.map_map]
  exact leF_con_variant (List.mem_singleton.2 rfl)

end Adt

/-- Below a set of variants, a head-normal share is a variant of its shape or made as nobody. -/
theorem leF_variants_whnf {V : List (Option (List Ty))} :
    leF (σ, ℓ) (shareIn ι (.variants T τs V), ℓ) ∗ whnfN σ ⊢@{TP}
      ⌜σ.Void ∨ ∃ alts, σ = .variant (.adt T (τs.map ι.shapeOf)) alts⌝ := by
  rw [shareIn_variants]
  exact leF_variant_whnf

/-- One alternative below a set of variants: its tag is present in `V`, and it is below that constructor's type. -/
theorem leF_con_variants {V : List (Option (List Ty))} {n : Nat} {σs : List (Share CAtom BCK Shape)} :
    leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.variants T τs V), ℓ) ⊢@{TP}
      ∃ υs, ⌜Variants.lookup V n = some υs⌝ ∧
        leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.cons T n τs υs), ℓ) := by
  rw [shareIn_variants]
  refine (leF_variant_alt (ℓ' := ℓ) List.mem_cons_self).trans <|
    exists_elim fun τs' => pure_elim_left fun hm => ?_
  obtain ⟨υs, hlu, rfl⟩ := mem_shareVariants_iff.mp hm
  have h1 : leF ((.tuple σs : Share CAtom BCK Shape), ℓ)
      (.tuple (υs.map (shareR ι.lft ι.args.shp ι.args.codeSk ι.args.codeAtoms ι.args.ty ι.sym)), ℓ) ⊢@{TP}
      leF (.variant (.adt T (τs.map ι.shapeOf)) [(n, σs)], ℓ) (shareIn ι (.cons T n τs υs), ℓ) := by
    rw [shareIn_cons]
    exact leF_con_variant (List.mem_singleton.2 rfl)
  iintro H
  iexists υs
  isplit
  · ipureintro; exact hlu
  · iapply h1; iexact H

end BorrowCheck.BL.RawI
