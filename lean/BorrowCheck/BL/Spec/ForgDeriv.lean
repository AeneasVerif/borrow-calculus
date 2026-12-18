module

public import BorrowCheck.BL.Spec.ForgDecl
public import BorrowCheck.BL.Spec.ForgCoind
public import BorrowCheck.BL.Spec.FnServeOpen

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The droppability pairs of a forgettability judgement (`DropPair`). An instance of a declaration is such a pair
    once its arguments are read as the declaration's own type variables (`instI`, `instDrop_dropPair`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Pairs
variable (W A : Type) [Worlds W A] (D : DeclCtx)

/-- The droppability pairs of a forgettability judgement outside an indirection. -/
def DropPair : Rel W A BCLeaf Shape := fun v x y =>
  ∃ (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (τ : Ty) (ι : Interp A) (w : W),
    Forgettable D Δ Γ Α false τ ∧ τ.WellFormed D Δ ∧ Δ.names.Finite ∧ ReadsOn ι.args ∧
    (∀ a, TyVarForget Δ a → (ι.args.ty a).Droppable w) ∧
    Models ι.lft Γ w ∧ w ≤ v ∧
    (∀ γ ∈ Α, dead v (ι.lft γ)) ∧ x = shareIn ι τ ∧ y = .empty x.layout

end Pairs

section Inst
variable {A : Type}

/-- An instance's interpretation: its arguments read as the declaration's own type variables. -/
def instI (ι : Interp A) (T_d : TypeDecl) (τs : List Ty) : Interp A where
  lft := ι.lft
  sym := ι.sym
  args :=
    { shp := declShp T_d (τs.map ι.shapeOf)
      ty := declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))
      ty_layout := fun a => by
        simp only [declTy, declShp]
        split
        · rename_i j _
          by_cases h : j < τs.length
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, layout_shareIn, Interp.layoutOf]
          · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using h)]
        · rfl
      ty_over := fun a => by
        simp only [declTy]
        split
        · rename_i j _
          by_cases h : j < τs.length
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some,
              Option.getD_some]
            exact over_shareIn ι _
          · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by simpa using h),
              Option.map_none, Option.getD_none]
            exact .none _
        · exact .none _
      code := fun a => match T_d.tyIdx a with
        | some j => (τs[j]?).map fun τ => ((τ.resolve ι.sym).skelIn ι.args.codeSk,
            (τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms)
        | Option.none => Option.none
      code_len := by
        intro a sk as h
        split at h
        · rename_i j _
          rcases e : τs[j]? with _ | τ
          · rw [e] at h; cases h
          · rw [e] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact Ty.atomsIn_length_subst _ _ _ _ fun b => ι.args.codeAtoms_length b
        · cases h }

/-- The declaration's type variables, as types. -/
def declVars (T_d : TypeDecl) : List Ty := T_d.typeVars.map fun b => .var b.name

theorem shareIn_instI {T : String} {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (ι : Interp A) (αs : List (Option Lifetime)) {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) :
    shareIn (instI ι T_d τs) (.adt T (αs.map LftVar.ofOpt) (declVars T_d)) = shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  rw [shareIn_adt', shareIn_adt']
  have key : ∀ i (hi : i < T_d.typeVars.length) (hi' : i < τs.length),
      (instI ι T_d τs).args.shp T_d.typeVars[i].name = ι.shapeOf τs[i] ∧
      (instI ι T_d τs).args.ty T_d.typeVars[i].name = shareIn ι τs[i] := by
    intro i hi hi'
    simp only [instI, declShp, declTy, tyIdx_self hnd hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  have h1 : (declVars T_d).map (instI ι T_d τs).shapeOf = τs.map ι.shapeOf := by
    refine List.ext_getElem (by simp [declVars, hlen]) fun i h₁ h₂ => ?_
    simp only [declVars, List.getElem_map]
    rw [← (key i (by simpa [declVars] using h₁) (by simpa using h₂)).1]
    simp [Interp.shapeOf, Ty.shape, shapeSubst]
  have h2 : (declVars T_d).map (shareIn (instI ι T_d τs)) = τs.map (shareIn ι) := by
    refine List.ext_getElem (by simp [declVars, hlen]) fun i h₁ h₂ => ?_
    simp only [declVars, List.getElem_map, shareIn_var]
    exact (key i (by simpa [declVars] using h₁) (by simpa using h₂)).2
  have hk : ∀ i (hi : i < T_d.typeVars.length) (hi' : i < τs.length),
      (instI ι T_d τs).args.codeSk T_d.typeVars[i].name = (τs[i].resolve ι.sym).skelIn ι.args.codeSk ∧
      (instI ι T_d τs).args.codeAtoms T_d.typeVars[i].name = (τs[i].resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
    intro i hi hi'
    simp [instI, TyArgs.codeSk, TyArgs.codeAtoms, tyIdx_self hnd hi, List.getElem?_eq_getElem hi']
  have h3 : (instI ι T_d τs).argSks (declVars T_d) = ι.argSks τs := by
    refine List.ext_getElem (by simp [declVars, hlen]) fun i h₁ h₂ => ?_
    simp only [declVars, Interp.argSks, List.getElem_map]
    rw [← (hk i (by simpa [declVars] using h₁) (by simpa using h₂)).1]
    simp [Ty.resolve, Ty.skelIn, Ty.subst, instI]
  have h4 : (instI ι T_d τs).argAtoms (declVars T_d) = ι.argAtoms τs := by
    have h4' : (declVars T_d).map (fun τ => (τ.resolve (instI ι T_d τs).sym).atomsIn (instI ι T_d τs).lft
        (instI ι T_d τs).args.codeAtoms) = τs.map fun τ => (τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
      refine List.ext_getElem (by simp [declVars, hlen]) fun i h₁ h₂ => ?_
      simp only [declVars, List.getElem_map]
      rw [← (hk i (by simpa [declVars] using h₁) (by simpa using h₂)).2]
      simp [Ty.resolve, Ty.atomsIn]
    simp only [Interp.argAtoms, List.flatMap, h4']
  rw [h1, h2, h3, h4]
  rfl

end Inst

section InstReads
variable {A : Type}

/-- **An instance keeps the readings**: its variables are the type arguments, read at `ι`. -/
theorem readsOn_instI (hD : Adts.decls.WellFormed) {ι : Interp A} {Δ : TyVarCtx} (hfin : Δ.names.Finite)
    (hR : ReadsOn ι.args) {T_d : TypeDecl} {τs : List Ty} (hτ : ∀ τ ∈ τs, τ.WellFormed Adts.decls Δ) :
    ReadsOn (instI ι T_d τs).args := fun a => by
  have hvar : ¬ (Shape.var a).Closed := fun h => h a .var
  rcases e : T_d.tyIdx a with _ | j
  · right
    show ¬ (declShp T_d (τs.map ι.shapeOf) a).Closed
    simp only [declShp, e]; exact hvar
  · by_cases hj : j < τs.length
    · have hsk : (instI ι T_d τs).args.codeSk a = (τs[j].resolve ι.sym).skelIn ι.args.codeSk := by
        simp [instI, TyArgs.codeSk, e, List.getElem?_eq_getElem hj]
      have hat : (instI ι T_d τs).args.codeAtoms a = (τs[j].resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
        simp [instI, TyArgs.codeAtoms, e, List.getElem?_eq_getElem hj]
      have hsh : (instI ι T_d τs).args.shp a = ι.shapeOf τs[j] := by
        simp [instI, declShp, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      by_cases hcl : (ι.shapeOf τs[j]).Closed
      · obtain ⟨R, ρ, hw, hr, hs⟩ := reads_of_wf hD hfin hR (hτ _ (List.getElem_mem hj)) hcl
        exact .inl ⟨R, ρ, hw, by rw [hsk, hsh]; exact hr, by rw [hat]; exact hs⟩
      · exact .inr (hsh ▸ hcl)
    · right
      show ¬ (declShp T_d (τs.map ι.shapeOf) a).Closed
      simp only [declShp, e, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simpa using hj)]
      exact hvar

end InstReads

section Field
variable {W A : Type} [Worlds W A] {D : DeclCtx} {Δ : TyVarCtx}

/-- **An instance pair is a droppability pair**: at the instance's interpretation the declared type applied to its
    own type variables is forgettable by `Forgettable-Adt` and `Forgettable-Var`. -/
theorem instDrop_dropPair [AdtsDecls D] (hD : D.WellFormed) {w : W} {x y : Sh A} (h : InstDrop W A D Δ w x y) :
    DropPair W A D w x y := by
  obtain ⟨ι, w₀, Γ, T, T_d, αs, τs, hw, ha, hco, hm, hd, hwT, hlα, hlτ, hl, hs, rfl, rfl⟩ := h
  have hnd := (hD.lookup_nodup hd).2
  have hD' : Adts.decls.WellFormed := AdtsDecls.decls_eq (D := D) ▸ hD
  refine ⟨T_d.tyVarCtx, Γ, ∅, .adt T (αs.map LftVar.ofOpt) (declVars T_d), instI ι T_d τs, w₀, ?_, ?_,
    List.finite_toSet _, readsOn_instI hD' ha.2.1 ha.2.2 fun τ h => AdtsDecls.decls_eq (D := D) ▸
      (Ty.WellFormed.adt_iff.1 hwT).2.1 τ h, ?_,
    hm, hw,
    by simp, (shareIn_instI hnd ι αs hlτ.symm).symm, rfl⟩
  · refine .adt rfl hd hlα (by simp [declVars]) hl fun j hj hf => ?_
    simp only [declVars, List.getElem_map]
    exact .var rfl ⟨j, by simpa [declVars] using hj, hf, rfl⟩
  · refine .adt rfl hd hlα (by simp [declVars]) fun j hj => ?_
    simp only [declVars, List.getElem_map]
    exact .var rfl (by
      simp only [TypeDecl.tyVarCtx, TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
      exact ⟨_, List.getElem_mem (by simpa [declVars] using hj), rfl⟩)
  · intro a ha'
    simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha'
    obtain ⟨i, hi, hf, he⟩ := ha'
    simp only [TyVarConstraint.mk.injEq, and_true] at he
    subst he
    have hi' : i < τs.length := hlτ ▸ hi
    have hty : (instI ι T_d τs).args.ty T_d.typeVars[i].name = shareIn ι τs[i] := by
      simp only [instI, declTy, tyIdx_self hnd hi]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hty]
    exact (hs i hi' hf ι w₀ ha hco hm).2 rfl w₀ le_rfl (by simp)

end Field

end BorrowCheck.BL.Sound
