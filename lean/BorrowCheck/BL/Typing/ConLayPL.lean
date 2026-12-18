module

public import BorrowCheck.BL.Typing.HeapPL
public import BorrowCheck.BL.Spec.InterpSubst

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The layout of a constructor field read through `ι`, when `ι` gives each type variable the shape of a ground
    instance: PL's `ConLay` of the variant. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Iris

variable [Adts]

theorem declSubst_tyVars_map {T_d : TypeDecl} {τs : List Ty} {αs αs' : List (Option Lifetime)} (g : Ty → Ty)
    (hlen : τs.length = T_d.typeVars.length) {a : String} (ha : a ∈ T_d.typeVars.map TyVarBinder.name) :
    (T_d.substParams αs' (τs.map g)).tyVars a = g ((T_d.substParams αs τs).tyVars a) ∧
      (T_d.substParams αs τs).tyVars a ∈ τs := by
  obtain ⟨j, hj⟩ : ∃ j, (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = a)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨a, ha, by simp⟩)
  have hjl : j < τs.length := by
    have := (List.findIdx?_eq_some_iff_getElem.1 hj).1
    simpa [hlen] using this
  simp only [TypeDecl.substParams, Subst.ofParams, hj, List.getElem?_map, List.getElem?_eq_getElem hjl,
    Option.map_some, Option.getD_some]
  exact ⟨trivial, List.getElem_mem hjl⟩

theorem shapeOf_of_ground {A : Type} {ι : Interp A} {Δ : TyVarCtx} {σ : Subst} {D : DeclCtx}
    (hsh : ∀ a ∈ Δ.names, ι.args.shp a = (σ.tyVars a).shape) {τ : Ty} (hτ : τ.WellFormed D Δ) :
    ι.shapeOf τ = (τ.subst σ).shape := by
  simp only [Interp.shapeOf, Ty.shape_subst]
  exact shapeSubst_shape_congr τ fun a ha => hsh a (allTypeVars_of_wellFormed hτ a ha)

variable {GF : BundledGFunctors} [PL.Logic.PLHeapGS GF] {D : DeclCtx} [PLDecls D]

/-- A field of a well-formed constructor type, read through `ι`, is laid as the declaration says. -/
theorem conLay_cons {A : Type} {ι : Interp A} {Δ : TyVarCtx} {σ : Subst} {T : String} {n : Nat}
    {τs υs : List Ty} {k : Nat} (hw : (Ty.cons T n τs υs).WellFormed D Δ)
    (hsh : ∀ a ∈ Δ.names, ι.args.shp a = (σ.tyVars a).shape) (hk : k < υs.length) :
    Mem.ConLay (GF := GF) (Loc := PLoc) (Val := PL.Value) (BC.Shape.adt T (τs.map ι.shapeOf)) n k
      (ι.layoutOf υs[k]) := by
  obtain ⟨hτs, ⟨T_d, hT, hlenT, hn, hlen, hcomp⟩, -⟩ := Ty.WellFormed.cons_iff.mp hw
  have hD := PLDecls.wf (D := D)
  have hlen' : (T_d.ctor n).fields.length = υs.length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hlen
  have hkf : k < (T_d.ctor n).fields.length := by omega
  have hctor := (hD.typeDecl hT).2.1 n hn k hkf
  refine ⟨T, T_d, [], τs.map (Ty.subst σ), (T_d.ctor n).fields[k], hT, ?_, List.getElem?_eq_getElem hkf, ?_⟩
  · have e : List.map (Ty.shape ∘ Ty.subst σ) τs = List.map ι.shapeOf τs :=
      List.map_congr_left fun τ hτ => (shapeOf_of_ground hsh (hτs τ hτ)).symm
    simp only [layoutOf, Ty.shape, List.map_map, e]
    rfl
  · have hc := (hcomp k (by simpa [TypeDecl.fieldTypes, Constructor.types] using hkf) hk).toShape
    simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hc
    simp only [Interp.layoutOf, layoutOf]
    congr 1
    rw [Interp.shapeOf, ← hc, Ty.shape_subst, shapeSubst_comp, Ty.shape_subst]
    refine shapeSubst_shape_congr _ fun a ha => ?_
    have ha' : a ∈ T_d.typeVars.map TyVarBinder.name := by
      have := allTypeVars_of_wellFormed hctor a ha
      simpa [TypeDecl.tyVarCtx, TypeDecl.boundTypeVars] using this
    obtain ⟨h1, h2⟩ := declSubst_tyVars_map (αs := List.replicate T_d.lifetimes.length none)
      (αs' := T_d.emptyLftArgs) (Ty.subst σ) hlenT.symm ha'
    rw [h1]
    exact shapeOf_of_ground hsh (hτs _ h2)

end BorrowCheck.BL
