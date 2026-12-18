module

public import BorrowCheck.BL.Spec.FromBCV
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.DeclWellFormed
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BL.Spec.Formed
public import BorrowCheck.BL.Spec.FnCodes

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The interpretation `ι` under BC's substitutions: `shareIn` commutes with a substitution (`ι.subst σ`), with a
    renaming of lifetimes (`ι.relabel f`), depends only on the lifetimes of the type, and is preserved by writes
    of equal shares. -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable {A : Type}

/-! ### Shapes -/

mutual
theorem shapeSubst_comp (f g : String → Shape) : ∀ s : Shape,
    shapeSubst f (shapeSubst g s) = shapeSubst (fun a => shapeSubst f (g a)) s
  | .var _ => rfl
  | .lit _ => rfl
  | .tuple ss => by simp only [shapeSubst]; rw [shapeSubsts_comp f g ss]
  | .mutBorrow p c => by simp only [shapeSubst]; rw [shapeSubst_comp f g p, shapeSubst_comp f g c]
  | .shrBorrow s => by simp only [shapeSubst]; rw [shapeSubst_comp f g s]
  | .box s => by simp only [shapeSubst]; rw [shapeSubst_comp f g s]
  | .adt T ss => by simp only [shapeSubst]; rw [shapeSubsts_comp f g ss]
  | .fnPtr ss s => by simp only [shapeSubst]; rw [shapeSubsts_comp f g ss, shapeSubst_comp f g s]

theorem shapeSubsts_comp (f g : String → Shape) : ∀ ss : List Shape,
    shapeSubsts f (shapeSubsts g ss) = shapeSubsts (fun a => shapeSubst f (g a)) ss
  | [] => rfl
  | s :: ss => by simp only [shapeSubsts]; rw [shapeSubst_comp f g s, shapeSubsts_comp f g ss]
end

theorem _root_.BorrowCheck.BC.Ty.shape_subst (τ : Ty) : ∀ σ : Subst, (τ.subst σ).shape = shapeSubst (fun a => (σ.tyVars a).shape) τ.shape := by
  induction τ using Ty.induct with
  | lit | symbolic => intro σ; simp [Ty.subst, Ty.shape, shapeSubst]
  | var a => intro σ; simp [Ty.subst, Ty.shape, shapeSubst]
  | mutBorrow _ _ _ ihp ihc => intro σ; simp [Ty.subst, Ty.shape, shapeSubst, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | bot _ ih => intro σ; simp [Ty.subst, Ty.shape, ih]
  | shrBorrow _ _ ih | box _ ih => intro σ; simp [Ty.subst, Ty.shape, shapeSubst, ih]
  | resBorrow _ _ _ _ ihp ihf => intro σ; simp [Ty.subst, Ty.shape, shapeSubst, ihp, ihf]
  | resLoan _ _ _ _ _ _ ih _ => intro σ; simp [Ty.subst, Ty.shape, ih]
  | ifThenElse _ _ _ ih _ => intro σ; simp [Ty.subst, Ty.shape, ih]
  | tuple τs ih =>
    intro σ; simp only [Ty.subst, Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | adt T _ τs ih =>
    intro σ; simp only [Ty.subst, Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | cons T _ τs _ ih _ =>
    intro σ; simp only [Ty.subst, Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | variants T τs _ ih _ =>
    intro σ; rw [Ty.subst_variants]
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ
  | fnPtr _ _ τs τ ihs ih =>
    intro σ
    have e : (fun a => (σ.shift.tyVars a).shape) = fun a => (σ.tyVars a).shape := by
      funext a; simp [Subst.shift, Ty.shape_shiftLft]
    simp only [Ty.subst, Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.fnPtr.injEq, ih, e, and_true]
    exact List.map_congr_left fun τ hτ => by simp only [Function.comp_apply, ihs τ hτ, e]

theorem shapeSubst_shape_congr {f g : String → Shape} (τ : Ty) (h : ∀ a ∈ τ.allTypeVars, f a = g a) :
    shapeSubst f τ.shape = shapeSubst g τ.shape := by
  have hl : ∀ {τs : List Ty} {a : String}, a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ↔
      ∃ τ ∈ τs, a ∈ τ.allTypeVars := by
    intro τs a
    suffices ∀ (acc : Finset String), a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc ↔
        a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.allTypeVars by simpa using this ∅
    induction τs with
    | nil => simp
    | cons τ τs ih => intro acc; rw [List.foldl_cons, ih]; simp only [Finset.mem_union, List.mem_cons,
        exists_eq_or_imp]; tauto
  induction τ using Ty.induct with
  | lit | symbolic => simp [Ty.shape, shapeSubst]
  | var a => simpa [Ty.shape, shapeSubst, Ty.allTypeVars] using h
  | mutBorrow _ _ _ ihp ihc =>
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp [Ty.shape, shapeSubst, ihp fun a ha => h a (.inl ha), ihc fun a ha => h a (.inr ha)]
  | mutLoan _ _ ih | shrLoan _ _ ih | bot _ ih =>
    simp only [Ty.allTypeVars] at h; simpa [Ty.shape] using ih h
  | shrBorrow _ _ ih | box _ ih => simp only [Ty.allTypeVars] at h; simp [Ty.shape, shapeSubst, ih h]
  | resBorrow _ _ _ _ ihp ihf =>
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp [Ty.shape, shapeSubst, ihp fun a ha => h a (.inl ha), ihf fun a ha => h a (.inr ha)]
  | resLoan _ _ _ _ _ _ ih _ =>
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simpa [Ty.shape] using ih fun a ha => h a (.inl (.inr ha))
  | ifThenElse _ _ _ ih _ =>
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simpa [Ty.shape] using ih fun a ha => h a (.inl ha)
  | tuple τs ih =>
    simp only [Ty.allTypeVars, hl] at h
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a ⟨τ, hτ, ha⟩
  | adt T _ τs ih =>
    simp only [Ty.allTypeVars, hl] at h
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a ⟨τ, hτ, ha⟩
  | cons T _ τs _ ih _ =>
    simp only [Ty.allTypeVars, Finset.mem_union, hl] at h
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a (.inl ⟨τ, hτ, ha⟩)
  | variants T τs _ ih _ =>
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha =>
      h a (Ty.mem_allTypeVars_variants.mpr (.inl (hl.mpr ⟨τ, hτ, ha⟩)))
  | fnPtr _ _ τs τ ihs ih =>
    simp only [Ty.allTypeVars, Finset.mem_union, hl] at h
    simp only [Ty.shape, shapeSubst, shapeSubsts_eq, List.map_map, Shape.fnPtr.injEq]
    exact ⟨List.map_congr_left fun τ hτ => ihs τ hτ fun a ha => h a (.inl ⟨τ, hτ, ha⟩),
      ih fun a ha => h a (.inr ha)⟩

/-! ### Interpretation of a substitution -/

section Over
variable [Adts] {ι : Interp A}

theorem over_symLeaf (c : Literal.Val) (l : Literal.Ty) :
    (symLeaf c l : Share A BCLeaf Shape).Over fun _ => True := by
  unfold symLeaf; split
  · exact .val _
  · exact .variant (by simp)

/-- The shares of the interpretation hold no pin. -/
theorem over_shareIn (ι : Interp A) (τ : Ty) : (shareIn ι τ).Over fun _ => True := by
  induction τ using Ty.induct with
  | lit => exact .val _
  | var a => exact ι.args.ty_over a
  | symbolic => exact over_symLeaf _ _
  | ifThenElse _ _ _ ih₀ ih₁ => rw [shareIn_ifThenElse]; split <;> [split <;> assumption; exact .empty _]
  | tuple τs ih => rw [shareIn_tuple]; exact .tuple (by simpa using ih)
  | box _ ih => exact .ptr ih
  | mutLoan _ _ ih => exact .loan trivial ih
  | shrLoan _ _ ih => exact .show trivial ih
  | shrBorrow _ _ ih => exact .ptr (.read ih trivial (.none _))
  | mutBorrow _ _ _ ihp ihc => exact .ptr (.edit ihc ihp trivial (.none _))
  | resBorrow _ _ _ _ ihp ihf => exact .ptr (.loan trivial (.edit ihp ihf trivial (.none _)))
  | resLoan _ _ τ_c _ τ_f ihp ihc ihf =>
    by_cases h : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan h]; exact .edit ihc ihp trivial (.loan trivial ihf)
    · rw [shareIn_resLoan_ne h]; exact Share.over_absurdOf _
  | bot => exact .empty _
  | cons _ _ _ υs _ ih => rw [shareIn_cons]; exact .variant (by simpa using ih)
  | variants _ _ V _ ihV =>
    rw [shareIn_variants]
    refine .variant fun a ha σ hσ => ?_
    obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    rw [heq] at hσ
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hσ
    exact ihV υs (Variants.lookup_mem hlu) υ hυ
  | adt T αs τs ih => rw [shareIn_adt]; exact .nom (fun _ _ => trivial) (by simpa using ih)
  | fnPtr => exact .fn fun _ _ => trivial

end Over

namespace Interp

/-- `ι` read after `σ`: lifetimes through `σ`, type variables by the shares of their images. -/
noncomputable def subst [Adts] (ι : Interp A) (σ : Subst) : Interp A where
  lft a := ι.lft (a.bind σ.lftVars)
  args := ⟨fun a => ι.shapeOf (σ.tyVars a), fun a => shareIn ι (σ.tyVars a), fun _ => layout_shareIn ι _,
    fun _ => over_shareIn ι _,
    fun a => some (((σ.tyVars a).resolve ι.sym).skelIn ι.args.codeSk,
      ((σ.tyVars a).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms), fun a sk as h => by
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Ty.atomsIn_length_subst _ _ _ _ fun b => ι.args.codeAtoms_length b⟩
  sym := ι.sym

variable [Adts] {ι : Interp A} {σ : Subst}

@[simp] theorem subst_lft (a : Option Lifetime) : (ι.subst σ).lft a = ι.lft (a.bind σ.lftVars) := rfl
@[simp] theorem subst_sym : (ι.subst σ).sym = ι.sym := rfl
@[simp] theorem subst_ty (a : String) : (ι.subst σ).args.ty a = shareIn ι (σ.tyVars a) := rfl
@[simp] theorem subst_codeSk (a : String) :
    (ι.subst σ).args.codeSk a = ((σ.tyVars a).resolve ι.sym).skelIn ι.args.codeSk := rfl
@[simp] theorem subst_codeAtoms (a : String) :
    (ι.subst σ).args.codeAtoms a = ((σ.tyVars a).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := rfl

/-- **The codes commute with substitution**: the skeleton of `τ` under `σ`, read through `ι`, is the skeleton of
    `τ` read through `ι.subst σ`. -/
theorem skelIn_subst_codes (τ : Ty) :
    ((τ.subst σ).resolve ι.sym).skelIn ι.args.codeSk = (τ.resolve (ι.subst σ).sym).skelIn (ι.subst σ).args.codeSk := by
  rw [Ty.resolve_subst, Ty.skelIn_subst]; rfl

/-- **The codes commute with substitution**: the slot atoms likewise. -/
theorem atomsIn_subst_codes (τ : Ty) :
    ((τ.subst σ).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms =
      (τ.resolve (ι.subst σ).sym).atomsIn (ι.subst σ).lft (ι.subst σ).args.codeAtoms := by
  rw [Ty.resolve_subst, Ty.atomsIn_subst]; rfl

theorem shapeOf_subst (τ : Ty) : (ι.subst σ).shapeOf τ = ι.shapeOf (τ.subst σ) := by
  simp only [shapeOf, Ty.shape_subst, shapeSubst_comp]; rfl

theorem layoutOf_subst (τ : Ty) : (ι.subst σ).layoutOf τ = ι.layoutOf (τ.subst σ) := by
  simp only [layoutOf, shapeOf_subst]

end Interp

end BorrowCheck.BL

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable {A : Type}

/-! ### Type variables of a type -/

theorem mem_foldl_allTypeVars : ∀ (τs : List Ty) (acc : Finset String) (a : String),
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc ↔ a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.allTypeVars
  | [], acc, a => by simp
  | τ :: τs, acc, a => by
    rw [List.foldl_cons, mem_foldl_allTypeVars τs]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_foldl_allTypeVars_empty {τs : List Ty} {a : String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ↔ ∃ τ ∈ τs, a ∈ τ.allTypeVars := by
  rw [mem_foldl_allTypeVars]; simp

theorem allTypeVars_open (βs : List (Option Lifetime)) :
    ∀ (τ : Ty) (k : Nat), (τ.open βs k).allTypeVars = τ.allTypeVars := by
  have hl : ∀ (τs : List Ty) (k : Nat), (∀ τ ∈ τs, ∀ k, (τ.open βs k).allTypeVars = τ.allTypeVars) →
      (τs.map (Ty.open βs k)).foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ =
        τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ := by
    intro τs k ih
    ext a
    simp only [mem_foldl_allTypeVars_empty, List.mem_map]
    constructor
    · rintro ⟨_, ⟨τ, hτ, rfl⟩, ha⟩; exact ⟨τ, hτ, by rwa [ih τ hτ] at ha⟩
    · rintro ⟨τ, hτ, ha⟩; exact ⟨_, ⟨τ, hτ, rfl⟩, by rwa [ih τ hτ]⟩
  apply Ty.induct
  case lit => intros; simp [Ty.open, Ty.allTypeVars]
  case var => intros; simp [Ty.open, Ty.allTypeVars]
  case symbolic => intros; simp [Ty.open, Ty.allTypeVars]
  case mutBorrow => intro _ _ _ ih₁ ih₂ k; simp [Ty.open, Ty.allTypeVars, ih₁, ih₂]
  case mutLoan => intro _ _ ih k; simp [Ty.open, Ty.allTypeVars, ih]
  case shrBorrow => intro _ _ ih k; simp [Ty.open, Ty.allTypeVars, ih]
  case shrLoan => intro _ _ ih k; simp [Ty.open, Ty.allTypeVars, ih]
  case box => intro _ ih k; simp [Ty.open, Ty.allTypeVars, ih]
  case bot => intro _ ih k; simp [Ty.open, Ty.allTypeVars, ih]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ k; simp [Ty.open, Ty.allTypeVars, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ k; simp [Ty.open, Ty.allTypeVars, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂ k; simp [Ty.open, Ty.allTypeVars, ih₁, ih₂]
  case tuple => intro τs ih k; simp only [Ty.open, Ty.allTypeVars]; exact hl τs k ih
  case adt => intro _ _ τs ih k; simp only [Ty.open, Ty.allTypeVars]; exact hl τs k ih
  case cons =>
    intro _ _ τs υs ih₁ ih₂ k
    simp only [Ty.open, Ty.allTypeVars]; rw [hl τs k ih₁, hl υs k ih₂]
  case fnPtr =>
    intro _ _ τs τ ihs ih k
    simp only [Ty.open, Ty.allTypeVars]; rw [hl τs _ ihs, ih]
  case variants =>
    intro _ τs V ihτ ihV k
    ext a
    rw [Ty.open_variants, Ty.mem_allTypeVars_variants, Ty.mem_allTypeVars_variants, hl τs k ihτ]
    refine or_congr Iff.rfl ?_
    simp only [Variants.some_mem_map_optMap]
    constructor
    · rintro ⟨_, ⟨υs, hυs, rfl⟩, υ', hυ', ha⟩
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ⟨υs, hυs, υ, hυ, by rwa [ihV υs hυs υ hυ] at ha⟩
    · rintro ⟨υs, hυs, υ, hυ, ha⟩
      exact ⟨_, ⟨υs, hυs, rfl⟩, _, List.mem_map_of_mem hυ, by rwa [ihV υs hυs υ hυ]⟩

/-- The type variables of a well-formed type are names of its context. -/
theorem allTypeVars_of_wellFormed {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (hw : τ.WellFormed D Δ) : ∀ a ∈ τ.allTypeVars, a ∈ Δ.names := by
  induction hw with
  | lit hv => subst hv; simp [Ty.allTypeVars]
  | var hv ha => subst hv; simpa [Ty.allTypeVars] using ha
  | symbolic hv => subst hv; simp [Ty.allTypeVars]
  | tuple hv _ ih =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars] at ha
      obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
      exact ih τ hτ a ha
  | adt hv _ _ _ _ ih =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars] at ha
      obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
      exact ih τ hτ a ha
  | cons hv _ _ _ _ _ _ _ ih₁ ih₂ =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
        exact ih₁ τ hτ a ha
      · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
        exact ih₂ τ hτ a ha
  | box hv _ ih => subst hv; simpa [Ty.allTypeVars] using ih
  | bot hv _ ih => subst hv; simpa [Ty.allTypeVars] using ih
  | shrBorrow hv _ ih => subst hv; simpa [Ty.allTypeVars] using ih
  | mutLoan hv _ ih => subst hv; simpa [Ty.allTypeVars] using ih
  | shrLoan hv _ ih => subst hv; simpa [Ty.allTypeVars] using ih
  | mutBorrow hv _ _ _ ih₁ ih₂ =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      exact ha.elim (ih₁ a) (ih₂ a)
  | resBorrow hv _ _ _ ih₁ ih₂ =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      exact ha.elim (ih₁ a) (ih₂ a)
  | ifThenElse hv _ _ _ ih₁ ih₂ =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      exact ha.elim (ih₁ a) (ih₂ a)
  | resLoan hv _ _ _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      exacts [ih₁ a ha, ih₂ a ha, ih₃ a ha]
  | fnPtr hv _ _ _ _ ihs ih =>
      subst hv; intro a ha
      simp only [Ty.allTypeVars, Finset.mem_union] at ha
      rcases ha with ha | ha
      · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
        exact ihs τ hτ a (by rw [allTypeVars_open]; exact ha)
      · exact ih a (by rw [allTypeVars_open]; exact ha)
  | variants hv _ _ _ _ _ _ _ _ ihτ ihυ =>
      subst hv; intro a ha
      rcases Ty.mem_allTypeVars_variants.mp ha with ha | ⟨υs, hυs, υ, hυ, ha⟩
      · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact ihτ j hj a ha
      · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
        exact ihυ n υs hn k hk a ha

/-- A substitution acts on the type variables of a type only. -/
theorem subst_congr_allTypeVars : ∀ (τ : Ty) (σ σ' : Subst), σ.lftVars = σ'.lftVars →
    (∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) → τ.subst σ = τ.subst σ' := by
  apply Ty.induct
  case lit => intro l σ σ' _ _; simp only [Ty.subst]
  case var => intro a σ σ' _ h; simp only [Ty.subst]; exact h a (by simp [Ty.allTypeVars])
  case symbolic => intro s l σ σ' _ _; simp only [Ty.subst]
  case tuple =>
    intro τs ih σ σ' hl h
    simp only [Ty.subst, Ty.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ σ' hl fun a ha =>
      h a (by simp only [Ty.allTypeVars, mem_foldl_allTypeVars]; exact .inr ⟨τ, hτ, ha⟩)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ihp σ σ' hl (fun a ha => h a (.inl ha)),
      ihc σ σ' hl (fun a ha => h a (.inr ha))]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ σ' hl h
    simp only [Ty.allTypeVars] at h
    simp only [Ty.subst, LftVar.subst, hl, ih σ σ' hl h]
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ihp σ σ' hl (fun a ha => h a (.inl (.inl ha))),
      ihc σ σ' hl (fun a ha => h a (.inl (.inr ha))), ihf σ σ' hl (fun a ha => h a (.inr ha))]
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ihp σ σ' hl (fun a ha => h a (.inl ha)),
      ihf σ σ' hl (fun a ha => h a (.inr ha))]
  case box | bot =>
    intro τ ih σ σ' hl h
    simp only [Ty.allTypeVars] at h
    simp only [Ty.subst, ih σ σ' hl h]
  case adt =>
    intro T αs τs ih σ σ' hl h
    have hf : LftVar.subst σ = LftVar.subst σ' := by funext x; simp only [LftVar.subst, hl]
    simp only [Ty.subst, hf, Ty.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ σ σ' hl fun a ha =>
      h a (by simp only [Ty.allTypeVars, mem_foldl_allTypeVars]; exact .inr ⟨τ, hτ, ha⟩)
  case cons =>
    intro T n τs υs ihτ ihυ σ σ' hl h
    simp only [Ty.subst, Ty.cons.injEq, true_and]
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars] at h
    exact ⟨List.map_congr_left fun τ hτ => ihτ τ hτ σ σ' hl fun a ha => h a (.inl (.inr ⟨τ, hτ, ha⟩)),
      List.map_congr_left fun υ hυ => ihυ υ hυ σ σ' hl fun a ha => h a (.inr (.inr ⟨υ, hυ, ha⟩))⟩
  case fnPtr =>
    intro n C τs τ ihs ih σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars] at h
    have hl' : σ.shift.lftVars = σ'.shift.lftVars := hl
    have ht : ∀ a, σ.tyVars a = σ'.tyVars a → σ.shift.tyVars a = σ'.shift.tyVars a :=
      fun a e => by simp only [Subst.shift, e]
    have hf : LftVar.subst σ = LftVar.subst σ' := by funext x; simp only [LftVar.subst, hl]
    simp only [Ty.subst, hf, Ty.fnPtr.injEq, true_and]
    exact ⟨List.map_congr_left fun τ' hτ' => ihs τ' hτ' _ _ hl' fun a ha =>
        ht a (h a (.inl (.inr ⟨τ', hτ', ha⟩))),
      ih _ _ hl' fun a ha => ht a (h a (.inr ha))⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, ih₀ σ σ' hl (fun a ha => h a (.inl ha)),
      ih₁ σ σ' hl (fun a ha => h a (.inr ha))]
  case variants =>
    intro T τs V ihτ ihV σ σ' hl h
    rw [Ty.subst_variants, Ty.subst_variants]
    refine congrArg₂ (Ty.variants T) ?_ ?_
    · exact List.map_congr_left fun τ hτ => ihτ τ hτ σ σ' hl fun a ha =>
        h a (Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨τ, hτ, ha⟩)))
    · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ =>
        ihV υs hυs υ hυ σ σ' hl fun a ha =>
          h a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))

/-! ### Declared constructors under a substitution -/

variable [Adts]

end BorrowCheck.BL

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts] {A : Type} {ι : Interp A}

/-! ### `shareIn` under a substitution -/

theorem shareIn_subst_adt {σ : Subst} {T : String} {αs : List (Option LftVar)} {τs : List Ty}
    (ih : ∀ τ ∈ τs, shareIn ι (τ.subst σ) = shareIn (ι.subst σ) τ) :
    shareIn ι ((Ty.adt T αs τs).subst σ) = shareIn (ι.subst σ) (.adt T αs τs) := by
  simp only [Ty.subst, shareIn_adt, List.map_map, Function.comp_def, ← Interp.shapeOf_subst, Interp.subst_lft,
    Option.bind_none, LftVar.toFree?_subst, Interp.argSks, Interp.argAtoms, List.flatMap_map,
    Interp.skelIn_subst_codes, Interp.atomsIn_subst_codes]
  rw [List.map_congr_left ih]

theorem shareIn_subst_mutLoan {σ : Subst} {γ : Option LftVar} {τ : Ty}
    (ih : shareIn ι (τ.subst σ) = shareIn (ι.subst σ) τ) :
    shareIn ι ((Ty.mutLoan γ τ).subst σ) = shareIn (ι.subst σ) (.mutLoan γ τ) := by
  simp [Ty.subst, ih, LftVar.toFree?_subst]

theorem shareIn_subst_mutBorrow {σ : Subst} {γ : Option LftVar} {τ_p τ_c : Ty}
    (ihp : shareIn ι (τ_p.subst σ) = shareIn (ι.subst σ) τ_p) (ihc : shareIn ι (τ_c.subst σ) = shareIn (ι.subst σ) τ_c) :
    shareIn ι ((Ty.mutBorrow γ τ_p τ_c).subst σ) = shareIn (ι.subst σ) (.mutBorrow γ τ_p τ_c) := by
  simp [Ty.subst, ihp, ihc, LftVar.toFree?_subst, Interp.shapeOf_subst, Interp.layoutOf_subst]

theorem shareIn_subst_resBorrow {σ : Subst} {γ δ : Option LftVar} {τ_p τ_f : Ty}
    (ihp : shareIn ι (τ_p.subst σ) = shareIn (ι.subst σ) τ_p) (ihf : shareIn ι (τ_f.subst σ) = shareIn (ι.subst σ) τ_f) :
    shareIn ι ((Ty.resBorrow γ τ_p δ τ_f).subst σ) = shareIn (ι.subst σ) (.resBorrow γ τ_p δ τ_f) := by
  simp [Ty.subst, ihp, ihf, LftVar.toFree?_subst, Interp.shapeOf_subst, Interp.layoutOf_subst]

theorem shareIn_subst_resLoan {σ : Subst} {γ δ : Option LftVar} {τ_p τ_c τ_f : Ty} (hcf : τ_c.shape = τ_f.shape)
    (ihp : shareIn ι (τ_p.subst σ) = shareIn (ι.subst σ) τ_p) (ihc : shareIn ι (τ_c.subst σ) = shareIn (ι.subst σ) τ_c)
    (ihf : shareIn ι (τ_f.subst σ) = shareIn (ι.subst σ) τ_f) :
    shareIn ι ((Ty.resLoan γ τ_p τ_c δ τ_f).subst σ) = shareIn (ι.subst σ) (.resLoan γ τ_p τ_c δ τ_f) := by
  have hcf' : (τ_c.subst σ).shape = (τ_f.subst σ).shape := by rw [Ty.shape_subst, Ty.shape_subst, hcf]
  simp only [Ty.subst]
  rw [shareIn_resLoan hcf', shareIn_resLoan hcf, ihp, ihc, ihf]
  simp [LftVar.toFree?_subst]

theorem shareIn_subst_ifThenElse {σ : Subst} {s : SymbolicId} {τ₀ τ₁ : Ty} (he : τ₀.shape = τ₁.shape)
    (ih₀ : shareIn ι (τ₀.subst σ) = shareIn (ι.subst σ) τ₀) (ih₁ : shareIn ι (τ₁.subst σ) = shareIn (ι.subst σ) τ₁) :
    shareIn ι ((Ty.ifThenElse s τ₀ τ₁).subst σ) = shareIn (ι.subst σ) (.ifThenElse s τ₀ τ₁) := by
  have he' : (τ₀.subst σ).shape = (τ₁.subst σ).shape := by rw [Ty.shape_subst, Ty.shape_subst, he]
  simp only [Ty.subst]
  rw [shareIn_ite_eq he', shareIn_ite_eq he, ih₀, ih₁]; rfl

theorem shareIn_subst_cons {σ : Subst} {T : String} {n : Nat} {τs υs : List Ty}
    (ih : ∀ υ ∈ υs, shareIn ι (υ.subst σ) = shareIn (ι.subst σ) υ) :
    shareIn ι ((Ty.cons T n τs υs).subst σ) = shareIn (ι.subst σ) (.cons T n τs υs) := by
  simp only [Ty.subst, shareIn_cons, List.map_map, Function.comp_def, ← Interp.shapeOf_subst]
  rw [List.map_congr_left ih]

theorem shareIn_subst_variants {σ : Subst} {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (ih : ∀ υs, some υs ∈ V → ∀ υ ∈ υs, shareIn ι (υ.subst σ) = shareIn (ι.subst σ) υ) :
    shareIn ι ((Ty.variants T τs V).subst σ) = shareIn (ι.subst σ) (.variants T τs V) := by
  rw [Ty.subst_variants, shareIn_variants, shareIn_variants]
  simp only [List.map_map, Function.comp_def, ← Interp.shapeOf_subst]
  exact congrArg _ (shareVariants_map_optMap 0 V ih)

/-! ### Renaming lifetimes -/

/-- `ι` read after a renaming of the lifetimes. -/
def Interp.relabel (ι : Interp A) (f : Lifetime → Lifetime) : Interp A := { ι with lft := fun a => ι.lft (a.map f) }

@[simp] theorem Interp.relabel_shapeOf (f : Lifetime → Lifetime) (τ : Ty) : (ι.relabel f).shapeOf τ = ι.shapeOf τ := rfl
@[simp] theorem Interp.relabel_layoutOf (f : Lifetime → Lifetime) (τ : Ty) : (ι.relabel f).layoutOf τ = ι.layoutOf τ :=
  rfl

theorem _root_.BorrowCheck.BC.Ty.shape_substLifetimes (f : Lifetime → Lifetime) (τ : Ty) : (τ.substLifetimes f).shape = τ.shape := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp [Ty.substLifetimes]
  | mutBorrow _ _ _ ihp ihc => simp [Ty.substLifetimes, Ty.shape, ihp, ihc]
  | mutLoan _ _ ih | shrLoan _ _ ih | bot _ ih | shrBorrow _ _ ih | box _ ih =>
    simp [Ty.substLifetimes, Ty.shape, ih]
  | resBorrow _ _ _ _ ihp ihf => simp [Ty.substLifetimes, Ty.shape, ihp, ihf]
  | resLoan _ _ _ _ _ _ ih _ => simp [Ty.substLifetimes, Ty.shape, ih]
  | ifThenElse _ _ _ ih _ => simp [Ty.substLifetimes, Ty.shape, ih]
  | tuple τs ih =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.tuple.injEq]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | adt _ _ τs ih | cons _ _ τs _ ih _ =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | variants _ τs _ ih _ =>
    rw [Ty.substLifetimes_variants]
    simp only [Ty.shape, List.map_map, Shape.adt.injEq, true_and]
    exact List.map_congr_left fun τ hτ => ih τ hτ
  | fnPtr _ _ τs τ ihs ih =>
    simp only [Ty.substLifetimes, Ty.shape, List.map_map, Shape.fnPtr.injEq, ih, and_true]
    exact List.map_congr_left fun τ hτ => ihs τ hτ

/-! ### Dependence on the lifetimes -/

theorem mem_foldl_union {g : Ty → Finset Lifetime} : ∀ (τs : List Ty) (acc : Finset Lifetime) (a : Lifetime),
    a ∈ τs.foldl (fun acc τ => acc ∪ g τ) acc ↔ a ∈ acc ∨ ∃ τ ∈ τs, a ∈ g τ
  | [], acc, a => by simp
  | τ :: τs, acc, a => by
    rw [List.foldl_cons, mem_foldl_union τs]
    simp only [Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_foldl_lifetimes {τs : List Ty} {a : Lifetime} {τ : Ty} (hτ : τ ∈ τs) (ha : a ∈ τ.lifetimes) :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := (mem_foldl_union τs ∅ a).2 (.inr ⟨τ, hτ, ha⟩)

/-! ### Layouts of instances -/

/-! ### Writes -/

theorem shareIn_shrBorrow {γ : Option LftVar} {τ : Ty} :
    shareIn ι (.shrBorrow γ τ) = .ptr (.shrBorrow (ι.shapeOf τ))
      (.life (.read (shareIn ι τ)) (ι.lft (LftVar.toFree? γ)) (.none (ι.layoutOf τ))) := by
  rfl

theorem shareIn_shrLoan {γ : Option LftVar} {τ : Ty} :
    shareIn ι (.shrLoan γ τ) = .life .show (ι.lft (LftVar.toFree? γ)) (shareIn ι τ) := by
  rfl

theorem shareIn_resLoan_ite {γ δ : Option LftVar} {τ_p τ_c τ_f : Ty} :
    shareIn ι (.resLoan γ τ_p τ_c δ τ_f) = if τ_c.shape = τ_f.shape then
      .life (.edit (shareIn ι τ_c) (shareIn ι τ_p)) (ι.lft (LftVar.toFree? γ))
        (.life .none (ι.lft (LftVar.toFree? δ)) (shareIn ι τ_f)) else .absurdOf (ι.layoutOf τ_c) := by
  by_cases h : τ_c.shape = τ_f.shape
  · simp only [h, ↓reduceIte]; exact shareIn_resLoan h
  · simp only [h, ↓reduceIte]
    exact shareIn_resLoan_ne h

theorem write_nil_inv {τ τn τo : Ty} (h : Ty.Write τ [] τn τo) : τo = τn := by
  cases h <;> simp_all

theorem write_box_inv' {τ₀ τn τo : Ty} {Pi : PathElems} (h : Ty.Write (.box τ₀) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .box τ₁ ∧ Ty.Write τ₀ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_mutBorrow_inv' {a : Option LftVar} {τ_p τ_c τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.mutBorrow a τ_p τ_c) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .mutBorrow a τ_p τ₁ ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_shrBorrow_inv {a : Option LftVar} {τ₀ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.shrBorrow a τ₀) (.deref :: Pi) τn τo) :
    ∃ τ₁, τo = .shrBorrow a τ₁ ∧ Ty.Write τ₀ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_mutLoan_inv {a : Option LftVar} {τ₀ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.mutLoan a τ₀) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .mutLoan a τ₁ ∧ Ty.Write τ₀ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_shrLoan_inv {a : Option LftVar} {τ₀ τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.shrLoan a τ₀) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .shrLoan a τ₁ ∧ Ty.Write τ₀ Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_resLoan_inv' {a b : Option LftVar} {τ_p τ_c τ_f τn τo : Ty} {Pi : PathElems}
    (h : Ty.Write (.resLoan a τ_p τ_c b τ_f) (.loan :: Pi) τn τo) :
    ∃ τ₁, τo = .resLoan a τ_p τ₁ b τ_f ∧ Ty.Write τ_c Pi τn τ₁ := by
  cases h <;> simp_all

theorem write_tuple_inv {τs : List Ty} {i : Nat} {τn τo : Ty} {Pi : PathElems} (hi : i < τs.length)
    (h : Ty.Write (.tuple τs) (.field i :: Pi) τn τo) :
    ∃ τ₁, τo = .tuple (τs.set i τ₁) ∧ Ty.Write τs[i] Pi τn τ₁ := by
  cases h using Ty.Write.casesOn with
  | fieldTuple hv hp ho _ hw => cases hv; cases hp; exact ⟨_, ho, hw⟩
  | _ => simp_all

theorem write_cons_inv {T : String} {n : Nat} {τs υs : List Ty} {i : Nat} {τn τo : Ty} {Pi : PathElems}
    (hi : i < υs.length) (h : Ty.Write (.cons T n τs υs) (.field i :: Pi) τn τo) :
    ∃ υ₁, τo = .cons T n τs (υs.set i υ₁) ∧ Ty.Write υs[i] Pi τn υ₁ := by
  cases h using Ty.Write.casesOn with
  | fieldCons hv hp ho _ hw => cases hv; cases hp; exact ⟨_, ho, hw⟩
  | _ => simp_all

theorem map_set_getElem {α β : Type} (g : α → β) (l : List α) (i : Nat) (hi : i < l.length) (x : α)
    (h : g x = g l[i]) : (l.set i x).map g = l.map g := by
  refine List.ext_getElem (by simp) fun j h₁ _ => ?_
  by_cases hj : i = j
  · subst hj; simp [h]
  · simp [hj]

theorem shareIn_write_shape {Γ : LftCtx} {τ υ υ' τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k υ Pi) (hw : Ty.Write τ Pi υ' τ') (he : shareIn ι υ' = shareIn ι υ)
    (hs : υ'.shape = υ.shape) : shareIn ι τ' = shareIn ι τ ∧ τ'.shape = τ.shape := by
  induction hp using Ty.PlaceProj.rec generalizing τ' with
  | base _ hps' => subst hps'; rw [write_nil_inv hw]; exact ⟨he, hs⟩
  | derefBox hv _ hps' _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_box_inv' hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [e₁, e₂, Ty.shape, shapeOf_eq e₂]
  | derefMutBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutBorrow_inv' hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [e₁, e₂, Ty.shape, shapeOf_eq e₂, layoutOf_eq e₂]
  | derefShrBorrow hv _ hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrBorrow_inv hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [shareIn_shrBorrow, e₁, e₂, Ty.shape, shapeOf_eq e₂, layoutOf_eq e₂]
  | enterMutLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_mutLoan_inv hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [e₁, e₂, Ty.shape]
  | enterShrLoan hv hps' _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_shrLoan_inv hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [shareIn_shrLoan, e₁, e₂, Ty.shape]
  | enterResLoan hv hps' _ _ _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_resLoan_inv' hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp [shareIn_resLoan_ite, e₁, e₂, Ty.shape, layoutOf_eq e₂]
  | fieldTuple hv _ hps' hi _ ih =>
    subst hv hps'
    obtain ⟨τ₁, rfl, hw'⟩ := write_tuple_inv hi hw
    obtain ⟨e₁, e₂⟩ := ih hw' he hs
    simp only [shareIn_tuple, Ty.shape]
    exact ⟨by rw [map_set_getElem _ _ _ hi _ e₁], by rw [map_set_getElem _ _ _ hi _ e₂]⟩
  | fieldCons hv _ hps' hf _ ih =>
    subst hv hps'
    obtain ⟨υ₁, rfl, hw'⟩ := write_cons_inv hf hw
    obtain ⟨e₁, -⟩ := ih hw' he hs
    simp only [shareIn_cons, Ty.shape]
    exact ⟨by rw [map_set_getElem _ _ _ hf _ e₁], trivial⟩

/-- Writing at a place a type with the share and the shape of the one there leaves the share. -/
theorem shareIn_write_congr {Γ : LftCtx} {τ υ υ' τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems}
    (hp : Ty.PlaceProj Γ τ P k υ Pi) (hw : Ty.Write τ Pi υ' τ') (he : shareIn ι υ' = shareIn ι υ)
    (hs : υ'.shape = υ.shape) : shareIn ι τ' = shareIn ι τ :=
  (shareIn_write_shape hp hw he hs).1

/-! ### Well-formed instances -/

theorem wellFormed_restrict {D : DeclCtx} {Δ Δ' : TyVarCtx} {τ : Ty}
    (hw : τ.WellFormed D Δ) : (∀ a ∈ τ.allTypeVars, a ∈ Δ'.names) → τ.WellFormed D Δ' := by
  induction hw with
  | lit hv => intro _; exact .lit hv
  | var hv _ => intro h; subst hv; exact .var rfl (h _ (by simp [Ty.allTypeVars]))
  | symbolic hv => intro _; exact .symbolic hv
  | tuple hv _ ih =>
      subst hv; intro h
      refine .tuple rfl fun i hi => ih _ (List.getElem_mem hi) fun a ha => h a ?_
      simp only [Ty.allTypeVars]
      exact mem_foldl_allTypeVars_empty.mpr ⟨_, List.getElem_mem hi, ha⟩
  | adt hv h₁ h₂ h₃ _ ih =>
      subst hv; intro h
      refine .adt rfl h₁ h₂ h₃ fun i hi => ih _ (List.getElem_mem hi) fun a ha => h a ?_
      simp only [Ty.allTypeVars]
      exact mem_foldl_allTypeVars_empty.mpr ⟨_, List.getElem_mem hi, ha⟩
  | cons hv _ h₁ h₂ h₃ hlen h₄ _ ih₁ ih₂ =>
      subst hv; intro h
      refine Ty.WellFormed.cons_iff.mpr ⟨fun τ hτ => ih₁ τ hτ fun a ha => h a ?_,
        ⟨_, h₁, h₂, h₃, by simpa [TypeDecl.length_fieldTypes] using hlen, h₄⟩,
        fun τ hτ => ih₂ τ hτ fun a ha => h a ?_⟩
      · simp only [Ty.allTypeVars, Finset.mem_union]
        exact Or.inl (mem_foldl_allTypeVars_empty.mpr ⟨_, hτ, ha⟩)
      · simp only [Ty.allTypeVars, Finset.mem_union]
        exact Or.inr (mem_foldl_allTypeVars_empty.mpr ⟨_, hτ, ha⟩)
  | box hv _ ih => subst hv; intro h; exact .box rfl (ih fun a ha => h a (by simpa [Ty.allTypeVars]))
  | bot hv _ ih => subst hv; intro h; exact .bot rfl (ih fun a ha => h a (by simpa [Ty.allTypeVars]))
  | shrBorrow hv _ ih =>
      subst hv; intro h; exact .shrBorrow rfl (ih fun a ha => h a (by simpa [Ty.allTypeVars]))
  | mutLoan hv _ ih =>
      subst hv; intro h; exact .mutLoan rfl (ih fun a ha => h a (by simpa [Ty.allTypeVars]))
  | shrLoan hv _ ih =>
      subst hv; intro h; exact .shrLoan rfl (ih fun a ha => h a (by simpa [Ty.allTypeVars]))
  | mutBorrow hv hc _ _ ih₁ ih₂ =>
      subst hv; intro h
      exact .mutBorrow rfl hc (ih₁ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
        (ih₂ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
  | resBorrow hv hc _ _ ih₁ ih₂ =>
      subst hv; intro h
      exact .resBorrow rfl hc (ih₁ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
        (ih₂ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
  | ifThenElse hv hc _ _ ih₁ ih₂ =>
      subst hv; intro h
      exact .ifThenElse rfl hc (ih₁ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
        (ih₂ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
  | resLoan hv hc₁ hc₂ _ _ _ ih₁ ih₂ ih₃ =>
      subst hv; intro h
      exact .resLoan rfl hc₁ hc₂ (ih₁ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
        (ih₂ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
        (ih₃ fun a ha => h a (by simp [Ty.allTypeVars, ha]))
  | fnPtr hv hβ hC _ _ ihs ih =>
      subst hv; intro h
      refine .fnPtr rfl hβ hC (fun i hi => ihs _ (List.getElem_mem hi) fun a ha => h a ?_)
        (ih fun a ha => h a ?_)
      · rw [allTypeVars_open] at ha
        simp only [Ty.allTypeVars, Finset.mem_union]
        exact Or.inl (mem_foldl_allTypeVars_empty.mpr ⟨_, List.getElem_mem hi, ha⟩)
      · rw [allTypeVars_open] at ha
        simp only [Ty.allTypeVars, Finset.mem_union]
        exact Or.inr ha
  | variants hv _ hd hlenτ hlenV hσ hlenυ hcompat _ ihτ ihυ =>
      subst hv; intro h
      refine .variants rfl (fun j hj => ihτ j hj fun a ha => h a ?_) hd hlenτ hlenV hσ hlenυ hcompat
        fun n υs hn k hk => ihυ n υs hn k hk fun a ha => h a ?_
      · exact Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨_, List.getElem_mem hj, ha⟩))
      · exact Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, Variants.lookup_mem hn, _, List.getElem_mem hk, ha⟩)

theorem lftVar_subst_of_id {σ : Subst} (hσ : ∀ α, σ.lftVars α = some α) (x : Option LftVar) :
    LftVar.subst σ x = x := by
  rcases x with _ | ⟨α⟩ | b <;> simp [LftVar.subst, hσ, LftVar.ofOpt]

theorem subst_eq_substTy {T_d : TypeDecl} {τs : List Ty} :
    ∀ (τ : Ty) (σ : Subst), (∀ α, σ.lftVars α = some α) →
      (∀ a ∈ τ.allTypeVars, T_d.tyArg τs a = some (σ.tyVars a) ∧ (σ.tyVars a).Closed) →
      τ.subst σ = τ.substTy T_d τs := by
  have hl : ∀ (vs : List Ty) (σ : Subst),
      (∀ v ∈ vs, ∀ (σ : Subst), (∀ α, σ.lftVars α = some α) →
        (∀ a ∈ v.allTypeVars, T_d.tyArg τs a = some (σ.tyVars a) ∧ (σ.tyVars a).Closed) →
        v.subst σ = v.substTy T_d τs) →
      (∀ α, σ.lftVars α = some α) →
      (∀ a ∈ vs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅,
        T_d.tyArg τs a = some (σ.tyVars a) ∧ (σ.tyVars a).Closed) →
      vs.map (Ty.subst σ) = vs.map (Ty.substTy T_d τs) := by
    intro vs σ ih hσ h
    refine List.map_congr_left fun v hv => ih v hv σ hσ fun a ha => h a ?_
    exact mem_foldl_allTypeVars_empty.mpr ⟨v, hv, ha⟩
  have hshift : ∀ σ : Subst, (∀ α, σ.lftVars α = some α) → ∀ (s : Finset String),
      (∀ a ∈ s, T_d.tyArg τs a = some (σ.tyVars a) ∧ (σ.tyVars a).Closed) →
      (∀ α, σ.shift.lftVars α = some α) ∧
        ∀ a ∈ s, T_d.tyArg τs a = some (σ.shift.tyVars a) ∧ (σ.shift.tyVars a).Closed := by
    intro σ hσ s h
    refine ⟨hσ, fun a ha => ?_⟩
    have e : σ.shift.tyVars a = σ.tyVars a :=
      Ty.shiftLft_of_LC _ [] 0 (h a ha).2 (Nat.zero_le _)
    rw [e]; exact h a ha
  apply Ty.induct
  case lit => intros; simp [Ty.subst, Ty.substTy]
  case symbolic => intros; simp [Ty.subst, Ty.substTy]
  case var =>
    intro a σ _ h
    simp [Ty.subst, Ty.substTy, (h a (by simp [Ty.allTypeVars])).1]
  case mutBorrow =>
    intro _ _ _ ih₁ ih₂ σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih₁ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      ih₂ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha])]
  case resBorrow =>
    intro _ _ _ _ ih₁ ih₂ σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih₁ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      ih₂ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha])]
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ σ hσ h
    simp only [Ty.subst, Ty.substTy,
      ih₁ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      ih₂ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha])]
  case resLoan =>
    intro _ _ _ _ _ ih₁ ih₂ ih₃ σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih₁ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      ih₂ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      ih₃ σ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha])]
  case mutLoan =>
    intro _ _ ih σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih σ hσ fun a ha => h a (by simpa [Ty.allTypeVars])]
  case shrBorrow =>
    intro _ _ ih σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih σ hσ fun a ha => h a (by simpa [Ty.allTypeVars])]
  case shrLoan =>
    intro _ _ ih σ hσ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      ih σ hσ fun a ha => h a (by simpa [Ty.allTypeVars])]
  case box =>
    intro _ ih σ hσ h
    simp only [Ty.subst, Ty.substTy, ih σ hσ fun a ha => h a (by simpa [Ty.allTypeVars])]
  case bot =>
    intro _ ih σ hσ h
    simp only [Ty.subst, Ty.substTy, ih σ hσ fun a ha => h a (by simpa [Ty.allTypeVars])]
  case tuple =>
    intro vs ih σ hσ h
    simp only [Ty.subst, Ty.substTy, hl vs σ ih hσ fun a ha => h a (by simpa [Ty.allTypeVars] using ha)]
  case adt =>
    intro _ αs vs ih σ hσ h
    have e : LftVar.subst σ = id := funext (lftVar_subst_of_id hσ)
    simp only [Ty.subst, Ty.substTy, e, List.map_id,
      hl vs σ ih hσ fun a ha => h a (by simpa [Ty.allTypeVars] using ha)]
  case cons =>
    intro _ _ vs ws ih₁ ih₂ σ hσ h
    simp only [Ty.subst, Ty.substTy,
      hl vs σ ih₁ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha]),
      hl ws σ ih₂ hσ fun a ha => h a (by simp [Ty.allTypeVars, ha])]
  case fnPtr =>
    intro _ C vs v ihs ih σ hσ h
    obtain ⟨hσ', h'⟩ := hshift σ hσ _ h
    simp only [Ty.subst, Ty.substTy, lftVar_subst_of_id hσ,
      hl vs σ.shift ihs hσ' fun a ha => h' a (by simp [Ty.allTypeVars, ha]),
      ih σ.shift hσ' fun a ha => h' a (by simp [Ty.allTypeVars, ha])]
    simp
  case variants =>
    intro _ τs V ihτ ihV σ hσ h
    rw [Ty.subst_variants, Ty.substTy_variants]
    refine congrArg₂ (Ty.variants _) ?_ ?_
    · exact hl τs σ ihτ hσ fun a ha => h a (Ty.mem_allTypeVars_variants.mpr (.inl ha))
    · exact Variants.map_optMap_congr fun υs hυs =>
        hl υs σ (ihV υs hυs) hσ fun a ha => by
          obtain ⟨υ, hυ, ha⟩ := mem_foldl_allTypeVars_empty.mp ha
          exact h a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))

def tyVarsDecl (L : List String) : TypeDecl where
  name := ""
  lifetimes := []
  typeVars := L.map fun a => ⟨a, .invariant⟩
  constructors := []
  lifetimeConstraints := []
  forget := []
  call := []
  move := none
  copy := none

theorem tyVarsDecl_tyArg {L : List String} {θ : String → Ty} {a : String}
    (ha : a ∈ L) : (tyVarsDecl L).tyArg (L.map θ) a = some (θ a) := by
  have hsome : ((tyVarsDecl L).typeVars.findIdx? (fun b => b.name = a)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨⟨a, .invariant⟩, by simp [tyVarsDecl, ha], by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hjl, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  simp only [tyVarsDecl, List.length_map] at hjl
  simp only [tyVarsDecl, List.getElem_map, decide_eq_true_eq] at hp
  simp [TypeDecl.tyArg, hj, List.getElem?_map, List.getElem?_eq_getElem hjl, hp]

theorem tyVarsDecl_boundTypeVars (L : List String) :
    (tyVarsDecl L).boundTypeVars = L.toFinset := by
  simp [TypeDecl.boundTypeVars, tyVarsDecl, Function.comp_def]

theorem subst_ofRenaming_eq_substTy {D : DeclCtx} {θ : String → Ty} {L : List String}
    {τ : Ty} (hL : ∀ a ∈ τ.allTypeVars, a ∈ L ∧ (θ a).WellFormed D .empty) :
    τ.subst (Subst.ofRenaming id θ) = τ.substTy (tyVarsDecl L) (L.map θ) :=
  subst_eq_substTy τ _ (fun _ => rfl) fun a ha =>
    ⟨tyVarsDecl_tyArg (hL a ha).1, Ty.WellFormed.closed _ (hL a ha).2⟩

/-- Substituting closed well-formed types for the type variables, lifetimes unchanged,
    gives a closed well-formed type. -/
theorem wellFormed_subst_closedTy {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {θ : String → Ty} (hθ : ∀ a ∈ Δ.names, (θ a).WellFormed D .empty) {τ : Ty}
    (hw : τ.WellFormed D Δ) : (τ.subst (Subst.ofRenaming id θ)).WellFormed D .empty := by
  have hsub := allTypeVars_of_wellFormed hw
  let L := τ.allTypeVars.toList
  rw [subst_ofRenaming_eq_substTy (L := L) fun a ha =>
    ⟨Finset.mem_toList.mpr ha, hθ a (hsub a ha)⟩]
  refine Ty.WellFormed.substTy_of hD (Δ₁ := ⟨{a | a ∈ τ.allTypeVars}, ∅⟩)
    (by simp [tyVarsDecl, L]) ?_ ?_ τ (wellFormed_restrict hw fun a ha => ha)
  · intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact hθ a (hsub a (Finset.mem_toList.mp ha))
  · intro a ha
    left
    simpa [tyVarsDecl_boundTypeVars, L] using ha

theorem lftVar_subst_lft (l : Lifetime → Option Lifetime) (x : Option LftVar) :
    LftVar.subst ⟨l, Ty.var⟩ x = LftVar.mapFree (fun o => o.bind l) x := by
  rcases x with _ | ⟨α⟩ | b <;> rfl

theorem subst_lft_eq (τ : Ty) (l : Lifetime → Option Lifetime) :
    τ.subst ⟨l, Ty.var⟩ = τ.mapOptLifetimes (fun o => o.bind l) := by
  have hs : (⟨l, Ty.var⟩ : Subst).shift = ⟨l, Ty.var⟩ := by simp only [Subst.shift, Ty.shiftLft]
  have hv : LftVar.subst ⟨l, Ty.var⟩ = LftVar.mapFree (fun o => o.bind l) := funext (lftVar_subst_lft l)
  induction τ using Ty.induct with
  | lit | symbolic | var => simp only [Ty.subst, Ty.mapOptLifetimes]
  | tuple τs ih => simp only [Ty.subst, Ty.mapOptLifetimes]; rw [List.map_congr_left ih]
  | mutBorrow _ _ _ ihp ihq => simp only [Ty.subst, Ty.mapOptLifetimes, ihp, ihq, hv]
  | shrBorrow _ _ ih | mutLoan _ _ ih | shrLoan _ _ ih => simp only [Ty.subst, Ty.mapOptLifetimes, ih, hv]
  | box _ ih | bot _ ih => simp only [Ty.subst, Ty.mapOptLifetimes, ih]
  | resBorrow _ _ _ _ ihp ihf => simp only [Ty.subst, Ty.mapOptLifetimes, ihp, ihf, hv]
  | resLoan _ _ _ _ _ ihp ihq ihf => simp only [Ty.subst, Ty.mapOptLifetimes, ihp, ihq, ihf, hv]
  | adt _ _ _ ih => simp only [Ty.subst, Ty.mapOptLifetimes, hv]; rw [List.map_congr_left ih]
  | cons _ _ _ _ ih ihυ =>
    simp only [Ty.subst, Ty.mapOptLifetimes]; rw [List.map_congr_left ih, List.map_congr_left ihυ]
  | fnPtr _ _ _ _ ihs ih =>
    simp only [Ty.subst, Ty.mapOptLifetimes, hs, ih, hv, LftVarConstraint.mapFree]
    rw [List.map_congr_left ihs]
  | ifThenElse _ _ _ ih₀ ih₁ => simp only [Ty.subst, Ty.mapOptLifetimes, ih₀, ih₁]
  | variants _ _ _ ihτ ihV =>
    rw [Ty.subst_variants, Ty.mapOptLifetimes_variants]
    exact congrArg₂ (Ty.variants _) (List.map_congr_left ihτ)
      (Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs))

/-- An instance at ground type arguments of a well-formed type is well formed in the empty context. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.subst_ground {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {σ : Subst} {τ : Ty}
    (hτ : τ.WellFormed D Δ) (hσ : ∀ a ∈ Δ.names, (σ.tyVars a).WellFormed D .empty) :
    (τ.subst σ).WellFormed D .empty := by
  rw [← Ty.subst_comp τ ⟨σ.lftVars, Ty.var⟩ (Subst.ofRenaming id σ.tyVars) σ
    (fun α => by cases σ.lftVars α <;> rfl) (fun _ => by simp [Ty.subst, Subst.ofRenaming]), subst_lft_eq]
  exact wellFormed_subst_closedTy hD hσ (hτ.mapOpt hD _)

/-! ### Expansion of a symbol -/

end BorrowCheck.BL

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts] {A : Type} {ι : Interp A} {D : DeclCtx}

theorem list_map_eq_of_getElem {f : Ty → Ty} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), f τs'[i] = f τs[i]) : τs'.map f = τs.map f :=
  List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => by simpa using h i (by simpa using h₂)

/-- **Reading through `sym` forgets an expansion that `sym` agrees with.** -/
theorem Ty.resolve_expand {sym : SymbolicId → Literal.Ty → Literal.Val} {s : SymbolicId} {b : Bool} {τ τ' : Ty}
    (he : Ty.Expand s b τ τ') (hb : sym s .bool = .bool b) : τ'.resolve sym = τ.resolve sym := by
  induction he using Ty.Expand.rec with
  | lit hv hv' | var hv hv' | bot hv hv' | symbolic hv hv' => subst hv hv'; rfl
  | tuple hv hv' hlen _ ih => subst hv hv'; simp only [Ty.resolve]; rw [list_map_eq_of_getElem hlen ih]
  | adt hv hv' hlen _ ih => subst hv hv'; simp only [Ty.resolve]; rw [list_map_eq_of_getElem hlen ih]
  | cons hv hv' hlen _ ih => subst hv hv'; simp only [Ty.resolve]; rw [list_map_eq_of_getElem hlen ih]
  | mutBorrow hv hv' _ _ ih₁ ih₂ | resBorrow hv hv' _ _ ih₁ ih₂ => subst hv hv'; simp only [Ty.resolve, ih₁, ih₂]
  | shrBorrow hv hv' _ ih | box hv hv' _ ih | mutLoan hv hv' _ ih | shrLoan hv hv' _ ih =>
    subst hv hv'; simp only [Ty.resolve, ih]
  | resLoan hv hv' _ _ _ ih₁ ih₂ ih₃ => subst hv hv'; simp only [Ty.resolve, ih₁, ih₂, ih₃]
  | ifThenElseTrue hv hbt _ ih => subst hv hbt; simp only [Ty.resolve, hb, ite_true, ih]
  | ifThenElseFalse hv hbf _ ih =>
    subst hv hbf; simp only [Ty.resolve, hb, ih]; simp
  | ifThenElseOther hv _ hv' _ _ ih₀ ih₁ => subst hv hv'; simp only [Ty.resolve, ih₀, ih₁]
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs hv hv' hfr hlen hlen' _ hk _ h₀ ihs ih =>
    subst hv hv'
    have hc : ∀ x : Ty, (∀ β ∈ βs, β ∉ x.lifetimes) →
        (((x.resolve sym).open (βs.map some)).close βs) = x.resolve sym := fun x hx =>
      Ty.closeLft_openLft hfr.2.1 _ 0 fun β hβ hm => hx β hβ (Ty.fullLifetimes_resolve sym x hm)
    have hfree : ∀ β ∈ βs, β ∉ (Ty.fnPtr n C τs τ₀).lifetimes := fun β hβ hm =>
      Finset.disjoint_left.1 (Finset.disjoint_iff_inter_eq_empty.2 hfr.2.2) (List.mem_toFinset.2 hβ) hm
    simp only [Ty.resolve]
    congr 1
    · refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map]
      have hi : i < τs.length := by simpa using h₂
      rw [hk i hi, Ty.resolve_close, ihs i hi, Ty.resolve_open]
      exact hc _ fun β hβ hm => hfree β hβ (by
        simp only [Ty.lifetimes, Finset.mem_union]; exact .inl (.inr (mem_foldl_lifetimes (List.getElem_mem hi) hm)))
    · rw [h₀, Ty.resolve_close, ih, Ty.resolve_open]
      exact hc _ fun β hβ hm => hfree β hβ (by simp only [Ty.lifetimes, Finset.mem_union]; exact .inr hm)
  | @variants _ _ _ _ V V' hv hv' hlenV hnone hlenυ _ ih =>
    subst hv hv'
    rw [Ty.resolve_variants, Ty.resolve_variants]
    refine congrArg _ (Variants.ext_lookup (by simp [hlenV]) fun n => ?_)
    rw [Variants.lookup_map_optMap, Variants.lookup_map_optMap]
    cases hVn : Variants.lookup V n with
    | none => rw [(hnone n).mp hVn]
    | some υs =>
        have hne : Variants.lookup V' n ≠ none := fun h => by rw [(hnone n).mpr h] at hVn; cases hVn
        obtain ⟨υs', hVn'⟩ := Option.ne_none_iff_exists'.mp hne
        rw [hVn', Option.map_some, Option.map_some]
        exact congrArg some (list_map_eq_of_getElem (hlenυ n υs υs' ⟨hVn, hVn'⟩) fun k hk =>
          ih n υs υs' ⟨hVn, hVn'⟩ k hk (hlenυ n υs υs' ⟨hVn, hVn'⟩ ▸ hk))

theorem shareIn_expand_shape {s : SymbolicId} {b : Bool} {τ τ' : Ty} (he : Ty.Expand s b τ τ') (h : τ.Formed D)
    (hb : ι.sym s .bool = .bool b) : shareIn ι τ' = shareIn ι τ ∧ τ'.shape = τ.shape := by
  induction he using Ty.Expand.rec with
  | lit hv hv' | var hv hv' | bot hv hv' | symbolic hv hv' => subst hv hv'; exact ⟨rfl, rfl⟩
  | tuple hv hv' hlen _ ih =>
    subst hv hv'
    cases h with
    | tuple hτ =>
      have ih' := fun i hi => ih i hi (hτ _ (List.getElem_mem hi))
      simp only [shareIn_tuple, Ty.shape]
      exact ⟨congrArg _ (List.ext_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by
          simpa using (ih' i (by simpa using h₂)).1),
        congrArg _ (List.ext_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by
          simpa using (ih' i (by simpa using h₂)).2)⟩
  | mutBorrow hv hv' _ _ ihp ihc =>
    subst hv hv'
    cases h with
    | mutBorrow _ hp hc =>
      obtain ⟨e₁, e₂⟩ := ihp hp
      obtain ⟨e₃, e₄⟩ := ihc hc
      simp [e₁, e₃, Ty.shape, e₂, e₄, shapeOf_eq e₂, shapeOf_eq e₄, layoutOf_eq e₄]
  | shrBorrow hv hv' _ ih =>
    subst hv hv'
    cases h with
    | shrBorrow _ h =>
      obtain ⟨e₁, e₂⟩ := ih h
      simp [shareIn_shrBorrow, e₁, e₂, Ty.shape, shapeOf_eq e₂, layoutOf_eq e₂]
  | resBorrow hv hv' _ _ ihp ihf =>
    subst hv hv'
    cases h with
    | resBorrow _ _ hp hf =>
      obtain ⟨e₁, e₂⟩ := ihp hp
      obtain ⟨e₃, e₄⟩ := ihf hf
      simp [e₁, e₃, Ty.shape, e₂, e₄, shapeOf_eq e₂, shapeOf_eq e₄, layoutOf_eq e₂]
  | box hv hv' _ ih =>
    subst hv hv'
    cases h with
    | box h =>
      obtain ⟨e₁, e₂⟩ := ih h
      simp [e₁, e₂, Ty.shape, shapeOf_eq e₂]
  | @adt _ _ _ _ τs τs' hv hv' hlen hex ih =>
    subst hv hv'
    cases h with
    | adt _ hτ =>
      have ih' := fun i hi => ih i hi (hτ _ (List.getElem_mem hi))
      have e₁ : List.map (shareIn ι) _ = List.map (shareIn ι) _ := List.ext_getElem (by simpa using hlen.symm)
        fun i h₁ h₂ => by simpa using (ih' i (by simpa using h₂)).1
      have e₂ : List.map Ty.shape _ = List.map Ty.shape _ := List.ext_getElem (by simpa using hlen.symm)
        fun i h₁ h₂ => by simpa using (ih' i (by simpa using h₂)).2
      have e₃ : List.map ι.shapeOf _ = List.map ι.shapeOf _ := List.ext_getElem (by simpa using hlen.symm)
        fun i h₁ h₂ => by simpa using shapeOf_eq (ih' i (by simpa using h₂)).2
      have hr : τs'.map (Ty.resolve ι.sym) = τs.map (Ty.resolve ι.sym) :=
        list_map_eq_of_getElem hlen fun i hi => Ty.resolve_expand (hex i hi) hb
      have hk : ι.argSks τs' = ι.argSks τs := by
        have := congrArg (List.map (Ty.skelIn ι.args.codeSk)) hr; simpa [List.map_map, Function.comp_def] using this
      have ha : ι.argAtoms τs' = ι.argAtoms τs := by
        have := congrArg (List.flatMap (Ty.atomsIn ι.lft ι.args.codeAtoms)) hr; simpa [List.flatMap_map] using this
      simp only [shareIn_adt, Ty.shape]
      exact ⟨by rw [e₁, e₃, hk, ha], by rw [e₂]⟩
  | cons hv hv' hlen _ ih =>
    subst hv hv'
    cases h with
    | cons _ hυ =>
      simp only [shareIn_cons, Ty.shape]
      exact ⟨congrArg _ (List.ext_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by
          simpa using (ih i (by simpa using h₂) (hυ _ (List.getElem_mem _))).1), trivial⟩
  | mutLoan hv hv' _ ih =>
    subst hv hv'
    cases h with
    | mutLoan _ h =>
      obtain ⟨e₁, e₂⟩ := ih h
      simp [e₁, e₂, Ty.shape]
  | shrLoan hv hv' _ ih =>
    subst hv hv'
    cases h with
    | shrLoan _ h =>
      obtain ⟨e₁, e₂⟩ := ih h
      simp [shareIn_shrLoan, e₁, e₂, Ty.shape]
  | resLoan hv hv' _ _ _ ihp ihc ihf =>
    subst hv hv'
    cases h with
    | resLoan _ _ hp hc hf =>
      obtain ⟨e₁, e₂⟩ := ihp hp
      obtain ⟨e₃, e₄⟩ := ihc hc
      obtain ⟨e₅, e₆⟩ := ihf hf
      simp [shareIn_resLoan_ite, e₁, e₃, e₅, Ty.shape, e₄, e₆, layoutOf_eq e₄]
  | @fnPtr τ τ' n C τs τs' τs'' τ₀ τ'₀ τ''₀ βs hv hv' hfr hlen hlen' hex hcl hex₀ hcl₀ ihs ih =>
    have hr := Ty.resolve_expand (.fnPtr hv hv' hfr hlen hlen' hex hcl hex₀ hcl₀) hb
    subst hv hv' hcl₀
    cases h with
    | fnPtr hτs hτ =>
      have hsh : Ty.shape (.fnPtr n C τs' (τ''₀.close βs)) = Ty.shape (.fnPtr n C τs τ₀) := by
        simp only [Ty.shape, Ty.shape_closeLft, (ih ((Ty.Formed.open_iff _ _ _).2 hτ)).2, Ty.shape_openLft,
          Shape.fnPtr.injEq, and_true]
        refine List.ext_getElem (by simpa using hlen.symm) fun i h₁ h₂ => ?_
        have hi : i < τs.length := by simpa using h₂
        simp only [List.getElem_map, hcl i hi, Ty.shape_closeLft,
          (ihs i hi ((Ty.Formed.open_iff _ _ _).2 (hτs _ (List.getElem_mem hi)))).2, Ty.shape_openLft]
      exact ⟨by simp only [shareIn, shareR, hr, hsh], hsh⟩
  | ifThenElseTrue hv hb' _ ih =>
    subst hv hb'
    cases h with
    | ifThenElse _ h₀ _ hsh =>
      obtain ⟨e₁, e₂⟩ := ih h₀
      rw [shareIn_ite_eq hsh, hb, ← e₁]
      exact ⟨by simp only [↓reduceIte], by simp [Ty.shape, e₂]⟩
  | ifThenElseFalse hv hb' _ ih =>
    subst hv hb'
    cases h with
    | ifThenElse _ _ h₁ hsh =>
      obtain ⟨e₁, e₂⟩ := ih h₁
      rw [shareIn_ite_eq hsh, hb, ← e₁]
      exact ⟨by simp only [Literal.Val.bool.injEq, Bool.false_eq_true, ↓reduceIte], by simp [Ty.shape, e₂, hsh]⟩
  | ifThenElseOther hv _ hv' _ _ ih₀ ih₁ =>
    subst hv hv'
    cases h with
    | ifThenElse _ h₀ h₁ _ =>
      obtain ⟨e₁, e₂⟩ := ih₀ h₀
      obtain ⟨e₃, e₄⟩ := ih₁ h₁
      rw [shareIn_ifThenElse, shareIn_ifThenElse, e₁, e₃, e₂, e₄, layoutOf_eq e₂]
      exact ⟨rfl, by simp [Ty.shape, e₂]⟩
  | variants hv hv' hlenV hnone hlenυ _ ih =>
    subst hv hv'
    cases h with
    | variants _ hV =>
      rw [shareIn_variants, shareIn_variants]
      refine ⟨congrArg _ (shareVariants_eq_of_pointwise 0 _ _ hlenV.symm (fun n => (hnone n).symm) ?_),
        by simp only [Ty.shape]⟩
      intro n υs' υs ⟨hn', hn⟩
      refine List.ext_getElem (by simp [(hlenυ n υs υs' ⟨hn, hn'⟩).symm]) fun k hk₁ hk₂ => ?_
      simp only [List.getElem_map]
      have hk : k < υs.length := by simpa using hk₂
      have hk' : k < υs'.length := by simpa using hk₁
      exact (ih n υs υs' ⟨hn, hn'⟩ k hk hk' (hV υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))).1

/-- Expanding a symbol that `ι` reads as `b` leaves the share of a formed type. -/
theorem shareIn_expand {s : SymbolicId} {b : Bool} {τ τ' : Ty} (he : Ty.Expand s b τ τ') (h : τ.Formed D)
    (hb : ι.sym s .bool = .bool b) : shareIn ι τ' = shareIn ι τ :=
  (shareIn_expand_shape he h hb).1

end BorrowCheck.BL
