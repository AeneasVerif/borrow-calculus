module

public import BorrowCheck.BL.Spec.FnCodesOk
public import BorrowCheck.BC.Proofs.FullLifetimes
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BL.Spec.InterpLft
public import BorrowCheck.BL.Spec.FnInst
public import BorrowCheck.BL.Spec.NomUnfold

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The type variables of a substituted type, and what a code whose skeleton is closed asks of the caller's codes. -/

namespace BorrowCheck.BL

open BorrowCheck.BC

section Symbols

theorem mem_foldl_unionS {β : Type} [DecidableEq β] (f : Ty → Finset β) :
    ∀ (τs : List Ty) (acc : Finset β) (x : β),
      x ∈ τs.foldl (fun acc τ => acc ∪ f τ) acc ↔ x ∈ acc ∨ ∃ τ ∈ τs, x ∈ f τ
  | [], acc, x => by simp
  | τ :: τs, acc, x => by
    rw [List.foldl_cons, mem_foldl_unionS f τs]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp, or_assoc]

end Symbols

section AtomsCongr
variable {X : Type*}

/-- The slots are the atoms read without variables. -/
theorem Ty.slots_map_eq_atomsIn (f : Option Lifetime → X) : ∀ τ : Ty, τ.slots.map f = τ.atomsIn f (fun _ => []) := by
  apply Ty.induct
  case lit => intros; simp [Ty.slots, Ty.atomsIn]
  case var => intros; simp [Ty.slots, Ty.atomsIn]
  case symbolic => intros; simp [Ty.slots, Ty.atomsIn]
  case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.slots, Ty.atomsIn, ih₁, ih₂]
  case mutLoan => intro _ _ ih; simp [Ty.slots, Ty.atomsIn, ih]
  case shrBorrow => intro _ _ ih; simp [Ty.slots, Ty.atomsIn, ih]
  case shrLoan => intro _ _ ih; simp [Ty.slots, Ty.atomsIn, ih]
  case box => intro _ ih; simp [Ty.slots, Ty.atomsIn, ih]
  case bot => intros; simp [Ty.slots, Ty.atomsIn]
  case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.slots, Ty.atomsIn, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.slots, Ty.atomsIn, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂; simp [Ty.slots, Ty.atomsIn, ih₁, ih₂]
  case tuple => intro τs ih; simp [Ty.slots, Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih]
  case adt => intro _ _ τs ih; simp [Ty.slots, Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih]
  case cons => intro _ _ _ υs _ ih₂; simp [Ty.slots, Ty.atomsIn, List.map_flatMap, List.flatMap_congr ih₂]
  case fnPtr => intro _ _ τs τ ihs ih; simp [Ty.slots, Ty.atomsIn, List.map_flatMap, List.flatMap_congr ihs, ih]
  case variants =>
    intro _ _ V _ ihV
    simp only [Ty.slots, Ty.atomsIn, Variants.slots_eq, Variants.atomsIn_eq, List.map_flatMap]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.getD_some]
        exact List.flatMap_congr (ihV υs hmem)

end AtomsCongr

section SlotNames

theorem Ty.mem_fullLifetimes_of_slot (τ : Ty) {x : Lifetime} (h : some x ∈ τ.slots) : x ∈ τ.fullLifetimes :=
  Ty.lifetimes_subset_fullLifetimes _ (Ty.mem_lifetimes_of_slot τ h)

end SlotNames

section Helpers

/-- The skeleton as a substitution: every free lifetime to `∅`, every variable to itself. -/
theorem Ty.skel_eq_subst : ∀ τ : Ty, τ.skel = τ.subst ⟨fun _ => none, Ty.var⟩ := by
  have hα : ∀ α : Option LftVar, LftVar.mapFree (fun _ => none) α = LftVar.subst ⟨fun _ => none, Ty.var⟩ α
    | none => rfl
    | some (.free _) => rfl
    | some (.bound _) => rfl
  have hsh : (⟨fun _ => none, Ty.var⟩ : Subst).shift = ⟨fun _ => none, Ty.var⟩ := by
    simp [Subst.shift, Ty.shiftLft]
  intro τ
  simp only [Ty.skel]
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.mapOptLifetimes, Ty.subst]
  | tuple τs ih => simp only [Ty.mapOptLifetimes, Ty.subst]; exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α p q ihp ihq => simp only [Ty.mapOptLifetimes, Ty.subst, hα, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih => simp only [Ty.mapOptLifetimes, Ty.subst, hα, ih]
  | box τ ih | bot τ ih => simp only [Ty.mapOptLifetimes, Ty.subst, ih]
  | resLoan α p q β r ihp ihq ihr => simp only [Ty.mapOptLifetimes, Ty.subst, hα, ihp, ihq, ihr]
  | resBorrow α p β r ihp ihr => simp only [Ty.mapOptLifetimes, Ty.subst, hα, ihp, ihr]
  | adt T αs τs ih =>
    simp only [Ty.mapOptLifetimes, Ty.subst]
    rw [List.map_congr_left ih, List.map_congr_left fun α _ => hα α]
  | cons T n τs υs ihτ ihυ =>
    simp only [Ty.mapOptLifetimes, Ty.subst]
    rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
    simp only [Ty.mapOptLifetimes, Ty.subst, hsh, ih, LftVarConstraint.mapFree, hα]
    rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.mapOptLifetimes, Ty.subst, ih₀, ih₁]
  | variants T τs V ihτ ihV =>
    rw [Ty.mapOptLifetimes_variants, Ty.subst_variants]
    exact congrArg₂ (Ty.variants T) (List.map_congr_left ihτ)
      (Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs))

theorem instDecl_substParams_lft (ns : List Lifetime) (vs : List String) (θs : List Ty) (α : Lifetime) :
    ((instDecl ns vs).substParams (ns.map some) θs).lftVars α = if α ∈ ns then some α else none := by
  have := instDecl_lftArg ns vs α
  simp only [TypeDecl.lftArg, instDecl] at this
  simp only [TypeDecl.substParams, Subst.ofParams, instDecl, List.map_map, Function.comp_def]
  rw [← this]
  congr 1
  simp [List.findIdx?_map, Function.comp_def]

theorem instDecl_substParams_ty (ns : List Lifetime) (vs : List String) (θ : String → Ty) {a : String}
    (ha : a ∈ vs) : ((instDecl ns vs).substParams (ns.map some) (vs.map θ)).tyVars a = θ a := by
  simp only [TypeDecl.substParams, Subst.ofParams, instDecl, List.map_map, Function.comp_def]
  split
  · rename_i j hj
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
    simp only [decide_eq_true_eq, List.map_id_fun', id_eq] at hp hlt hj
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
    simp only [Option.map_some, Option.getD_some]
    rw [hp]
  · rename_i hn
    have := List.findIdx?_eq_none_iff.1 hn a (by simpa using ha)
    simp at this

end Helpers

section SameSym
variable {A : Type}

/-- `shareR` reads the variables only at the type's variables, symbols included when the reading of symbols is the
    same. -/
theorem shareR_congr_vars_sym {lft : Option Lifetime → A} {shp shp' : String → Shape}
    {ty ty' : String → Share A FromBC.BCLeaf Shape} {sym : SymbolicId → Literal.Ty → Literal.Val} {τ : Ty}
    (hp : ∀ a ∈ τ.allTypeVars, shp a = shp' a) (ht : ∀ a ∈ τ.allTypeVars, ty a = ty' a) :
    shareR lft shp ck ca ty sym τ = shareR lft shp' ck ca ty' sym τ := by
  have hw : shapeSubst shp τ.shape = shapeSubst shp' τ.shape := shapeSubst_shape_congr τ hp
  induction τ using Ty.induct with
  | lit => rfl
  | var a => exact ht a (by simp [Ty.allTypeVars])
  | symbolic => rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    have e₀ := shapeSubst_shape_congr τ₀ fun a ha => hp a (.inl ha)
    have e₁ := shapeSubst_shape_congr τ₁ fun a ha => hp a (.inr ha)
    simp only [shareR, e₀, ih₀ (fun a ha => hp a (.inl ha)) (fun a ha => ht a (.inl ha)) e₀,
      ih₁ (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) e₁]
  | bot τ => simp only [Ty.shape] at hw; simp only [shareR, hw]
  | fnPtr => simp only [shareR, hw]
  | tuple τs ih =>
    simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at hp ht
    simp only [shareR, shareRs_eq]
    exact congrArg _ (List.map_congr_left fun τ hτ => ih τ hτ (fun a ha => hp a ⟨τ, hτ, ha⟩)
      (fun a ha => ht a ⟨τ, hτ, ha⟩) (shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩))
  | box τ ih =>
    simp only [Ty.allTypeVars] at hp ht
    simp only [shareR, ih hp ht (shapeSubst_shape_congr τ hp), shapeSubst_shape_congr τ hp]
  | mutLoan _ τ ih | shrLoan _ τ ih =>
    simp only [Ty.allTypeVars] at hp ht
    simp only [shareR, ih hp ht (shapeSubst_shape_congr τ hp)]
  | shrBorrow _ τ ih =>
    simp only [Ty.allTypeVars] at hp ht
    simp only [shareR, ih hp ht (shapeSubst_shape_congr τ hp), shapeSubst_shape_congr τ hp]
  | mutBorrow _ p c ihp ihc =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl ha)
    have ec := shapeSubst_shape_congr c fun a ha => hp a (.inr ha)
    simp only [shareR, ep, ec, ihp (fun a ha => hp a (.inl ha)) (fun a ha => ht a (.inl ha)) ep,
      ihc (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) ec]
  | resBorrow _ p _ q ihp ihq =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl ha)
    have eq := shapeSubst_shape_congr q fun a ha => hp a (.inr ha)
    simp only [shareR, ep, eq, ihp (fun a ha => hp a (.inl ha)) (fun a ha => ht a (.inl ha)) ep,
      ihq (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) eq]
  | resLoan _ p c _ q ihp ihc ihq =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl (.inl ha))
    have ec := shapeSubst_shape_congr c fun a ha => hp a (.inl (.inr ha))
    have eq := shapeSubst_shape_congr q fun a ha => hp a (.inr ha)
    simp only [shareR, ec, ihp (fun a ha => hp a (.inl (.inl ha))) (fun a ha => ht a (.inl (.inl ha))) ep,
      ihc (fun a ha => hp a (.inl (.inr ha))) (fun a ha => ht a (.inl (.inr ha))) ec,
      ihq (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) eq]
  | cons T n τs υs _ ih =>
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty] at hp ht
    simp only [shareR, shareRs_eq]
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha => hp a (.inl ⟨τ, hτ, ha⟩),
      List.map_congr_left fun υ hυ => ih υ hυ (fun a ha => hp a (.inr ⟨υ, hυ, ha⟩))
        (fun a ha => ht a (.inr ⟨υ, hυ, ha⟩))
        (shapeSubst_shape_congr υ fun a ha => hp a (.inr ⟨υ, hυ, ha⟩))]
  | adt T αs τs ih =>
    simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at hp ht
    simp only [shareR, shareRs_eq]
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩,
      List.map_congr_left fun τ hτ => ih τ hτ (fun a ha => hp a ⟨τ, hτ, ha⟩)
        (fun a ha => ht a ⟨τ, hτ, ha⟩) (shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩)]
  | variants T τs V _ ihV =>
    simp only [shareR]
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha =>
      hp a (Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨τ, hτ, ha⟩)))]
    refine congrArg _ (shareVariants_congr 0 V fun υs hυs υ hυ => ?_)
    have hpυ : ∀ a ∈ υ.allTypeVars, shp a = shp' a := fun a ha =>
      hp a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))
    have htυ : ∀ a ∈ υ.allTypeVars, ty a = ty' a := fun a ha =>
      ht a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))
    exact ihV υs hυs υ hυ hpυ htυ (shapeSubst_shape_congr υ hpυ)

end SameSym

section Reading
open Classical
variable [Adts] {W A : Type} [Worlds W A] {ι : Interp A} {w : W}

/-- The combined naming: a name of a reading by that reading's naming, any other name by `ι`. -/
noncomputable def combName (ι : Interp A) (Tv : List String) (R : String → Ty × (Option Lifetime → A)) :
    Option Lifetime → A
  | some x => if h : ∃ a ∈ Tv, x ∈ (R a).1.fullLifetimes then (R (Classical.choose h)).2 (some x) else ι.lft (some x)
  | none => ι.lft none

theorem combName_in {Tv : List String} {R : String → Ty × (Option Lifetime → A)}
    (hdis : ∀ a ∈ Tv, ∀ b ∈ Tv, a ≠ b → ∀ x ∈ (R a).1.fullLifetimes, x ∉ (R b).1.fullLifetimes)
    {a : String} (ha : a ∈ Tv) {x : Lifetime} (hx : x ∈ (R a).1.fullLifetimes) :
    combName ι Tv R (some x) = (R a).2 (some x) := by
  have h : ∃ a ∈ Tv, x ∈ (R a).1.fullLifetimes := ⟨a, ha, hx⟩
  simp only [combName, dite_eq_left h]
  obtain ⟨hb, hxb⟩ := Classical.choose_spec h
  by_cases e : Classical.choose h = a
  · rw [e]
  · exact absurd hx (hdis _ hb a ha e x hxb)

theorem combName_out {Tv : List String} {R : String → Ty × (Option Lifetime → A)} {x : Lifetime}
    (hx : ∀ a ∈ Tv, x ∉ (R a).1.fullLifetimes) : combName ι Tv R (some x) = ι.lft (some x) := by
  have h : ¬ ∃ a ∈ Tv, x ∈ (R a).1.fullLifetimes := fun ⟨a, ha, h⟩ => hx a ha h
  simp only [combName, dite_eq_right h]

end Reading

end BorrowCheck.BL
