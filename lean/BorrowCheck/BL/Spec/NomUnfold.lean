module

public import BorrowCheck.BL.Spec.InterpLft

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A declared type read through `ι` is a nominal node; one unfolding gives the constructors of its declaration,
    whose fields are the instantiated fields read through `ι` (for a well-formed declaration at its arity). -/

namespace BorrowCheck.BL

open BorrowCheck.BC (Shape)
open BorrowCheck.BC FromBC

variable [Adts] {A : Type}

section Vars

theorem foldl_symbolicIds_eq_empty : ∀ {τs : List Ty} {acc : Finset SymbolicId},
    τs.foldl (fun acc τ => acc ∪ τ.symbolicIds) acc = ∅ → acc = ∅ ∧ ∀ τ ∈ τs, τ.symbolicIds = ∅
  | [], _, h => ⟨h, by simp⟩
  | τ :: τs, acc, h => by
    obtain ⟨h₁, h₂⟩ := foldl_symbolicIds_eq_empty (τs := τs) h
    rw [Finset.union_eq_empty] at h₁
    refine ⟨h₁.1, fun τ' hτ' => ?_⟩
    rcases List.mem_cons.1 hτ' with rfl | hτ'
    exacts [h₁.2, h₂ τ' hτ']


/-- `atomsIn` reads `f` at the slots only and `va` at the variables only. -/
theorem Ty.atomsIn_congr {X : Type*} {f g : Option Lifetime → X} {va vb : String → List X} : ∀ τ : Ty,
    (∀ x ∈ τ.slots, f x = g x) → (∀ a ∈ τ.allTypeVars, va a = vb a) → τ.atomsIn f va = τ.atomsIn g vb := by
  apply Ty.induct
  case lit => intros; simp [Ty.atomsIn]
  case var => intro a _ hv; simpa [Ty.atomsIn, Ty.allTypeVars] using hv
  case symbolic => intros; simp [Ty.atomsIn]
  case mutBorrow =>
    intro α p q ih₁ ih₂ hs hv
    simp only [Ty.slots, Ty.allTypeVars, List.mem_append, Finset.mem_union] at hs hv
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl h)),
      ih₁ (fun x h => hs x (.inl (.inr h))) (fun a h => hv a (.inl h)), ih₂ (fun x h => hs x (.inr h)) (fun a h => hv a (.inr h))]
  case mutLoan | shrBorrow | shrLoan =>
    intro α τ ih hs hv
    simp only [Ty.slots, Ty.allTypeVars, List.mem_append] at hs hv
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl h), ih (fun x h => hs x (.inr h)) hv]
  case box => intro τ ih hs hv; simp only [Ty.slots, Ty.allTypeVars] at hs hv; simp only [Ty.atomsIn, ih hs hv]
  case bot => intros; simp [Ty.atomsIn]
  case resBorrow =>
    intro α p β q ih₁ ih₂ hs hv
    simp only [Ty.slots, Ty.allTypeVars, List.mem_append, Finset.mem_union] at hs hv
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl (.inl h))),
      List.map_congr_left fun x h => hs x (.inl (.inr h)),
      ih₁ (fun x h => hs x (.inl (.inl (.inr h)))) (fun a h => hv a (.inl h)),
      ih₂ (fun x h => hs x (.inr h)) (fun a h => hv a (.inr h))]
  case resLoan =>
    intro α p q β r ih₁ ih₂ ih₃ hs hv
    simp only [Ty.slots, Ty.allTypeVars, List.mem_append, Finset.mem_union] at hs hv
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl (.inl (.inl h)))),
      List.map_congr_left fun x h => hs x (.inl (.inr h)),
      ih₁ (fun x h => hs x (.inl (.inl (.inl (.inr h))))) (fun a h => hv a (.inl (.inl h))),
      ih₂ (fun x h => hs x (.inl (.inl (.inr h)))) (fun a h => hv a (.inl (.inr h))),
      ih₃ (fun x h => hs x (.inr h)) (fun a h => hv a (.inr h))]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ hs hv
    simp only [Ty.slots, Ty.allTypeVars, List.mem_append, Finset.mem_union] at hs hv
    simp only [Ty.atomsIn, ih₀ (fun x h => hs x (.inl h)) (fun a h => hv a (.inl h)),
      ih₁ (fun x h => hs x (.inr h)) (fun a h => hv a (.inr h))]
  case tuple =>
    intro τs ih hs hv
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap, Ty.allTypeVars, mem_foldl_allTypeVars_empty] at hs hv
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    exact List.flatMap_congr fun τ h => ih τ h (fun x hx => hs x ⟨τ, h, hx⟩) (fun a ha => hv a ⟨τ, h, ha⟩)
  case adt =>
    intro T αs τs ih hs hv
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap, Ty.allTypeVars,
      mem_foldl_allTypeVars_empty] at hs hv
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    rw [List.map_congr_left fun x h => hs x (.inl (List.mem_flatMap.1 h)),
      List.flatMap_congr fun τ h => ih τ h (fun x hx => hs x (.inr ⟨τ, h, hx⟩)) (fun a ha => hv a ⟨τ, h, ha⟩)]
  case cons =>
    intro T n τs υs _ ih₂ hs hv
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap, Ty.allTypeVars, Finset.mem_union,
      mem_foldl_allTypeVars_empty] at hs hv
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    exact List.flatMap_congr fun τ h => ih₂ τ h (fun x hx => hs x ⟨τ, h, hx⟩) (fun a ha => hv a (.inr ⟨τ, h, ha⟩))
  case fnPtr =>
    intro n C τs τ ihs ih hs hv
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap, Ty.allTypeVars, Finset.mem_union,
      mem_foldl_allTypeVars_empty] at hs hv
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    rw [List.map_congr_left fun x h => hs x (.inl (.inl h)),
      List.flatMap_congr fun τ h => ihs τ h (fun x hx => hs x (.inl (.inr ⟨τ, h, hx⟩))) (fun a ha => hv a (.inl ⟨τ, h, ha⟩)),
      ih (fun x hx => hs x (.inr hx)) (fun a ha => hv a (.inr ha))]
  case variants =>
    intro _ _ V _ ihV hs hv
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Variants.atomsIn_eq]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.getD_some]
        exact List.flatMap_congr fun υ hυ => ihV υs hmem υ hυ
          (fun x hx => hs x ⟨some υs, hmem, υ, hυ, hx⟩)
          (fun a ha => hv a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hmem, υ, hυ, ha⟩)))

theorem Ty.allTypeVars_resolve (sym : SymbolicId → Literal.Ty → Literal.Val) :
    ∀ (τ : Ty) {a : String}, a ∈ (τ.resolve sym).allTypeVars → a ∈ τ.allTypeVars := by
  apply Ty.induct
  case lit => intros; simp_all [Ty.resolve, Ty.allTypeVars]
  case var => intros; simp_all [Ty.resolve, Ty.allTypeVars]
  case symbolic => intros; simp_all [Ty.resolve, Ty.allTypeVars]
  case bot => intros; simp_all [Ty.resolve, Ty.allTypeVars]
  case mutBorrow | resBorrow =>
    intros; simp only [Ty.resolve, Ty.allTypeVars, Finset.mem_union] at *; aesop
  case mutLoan | shrBorrow | shrLoan => intro _ _ ih a h; simp only [Ty.resolve, Ty.allTypeVars] at h ⊢; exact ih h
  case box => intro _ ih a h; simp only [Ty.resolve, Ty.allTypeVars] at h ⊢; exact ih h
  case resLoan => intros; simp only [Ty.resolve, Ty.allTypeVars, Finset.mem_union] at *; aesop
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ a h; simp only [Ty.resolve] at h; simp only [Ty.allTypeVars, Finset.mem_union]
    split at h
    exacts [.inl (ih₁ h), .inr (ih₂ h)]
  case tuple | adt =>
    intros; simp only [Ty.resolve, Ty.allTypeVars, mem_foldl_allTypeVars_empty, List.mem_map] at *; aesop
  case cons =>
    intros; simp only [Ty.resolve, Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty, List.mem_map,
      List.foldl_nil, Finset.notMem_empty, false_or] at *; aesop
  case fnPtr =>
    intros; simp only [Ty.resolve, Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty, List.mem_map] at *
    aesop
  case variants =>
    intro _ _ V _ ihV a h
    rw [Ty.resolve_variants, Ty.mem_allTypeVars_variants] at h
    rcases h with h | ⟨υs', hυs', υ', hυ', ha⟩
    · simp at h
    · obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ ha⟩)

theorem Ty.subst_congr_vars : ∀ (τ : Ty) {σ σ' : Subst}, σ.lftVars = σ'.lftVars →
    (∀ a ∈ τ.allTypeVars, σ.tyVars a = σ'.tyVars a) → τ.subst σ = τ.subst σ' := by
  apply Ty.induct
  case lit => intros; simp [Ty.subst]
  case var => intro a σ σ' _ h; simpa [Ty.subst, Ty.allTypeVars] using h
  case symbolic => intros; simp [Ty.subst]
  case mutBorrow =>
    intro α _ _ ih₁ ih₂ σ σ' hl h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ih₁ hl fun a ha => h a (.inl ha), ih₂ hl fun a ha => h a (.inr ha)]
  case mutLoan | shrBorrow | shrLoan =>
    intro α _ ih σ σ' hl h; simp only [Ty.allTypeVars] at h; simp only [Ty.subst, LftVar.subst, hl, ih hl h]
  case box => intro _ ih σ σ' hl h; simp only [Ty.allTypeVars] at h; simp only [Ty.subst, ih hl h]
  case bot => intro _ ih σ σ' hl h; simp only [Ty.allTypeVars] at h; simp only [Ty.subst, ih hl h]
  case resBorrow =>
    intro α _ β _ ih₁ ih₂ σ σ' hl h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ih₁ hl fun a ha => h a (.inl ha), ih₂ hl fun a ha => h a (.inr ha)]
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ σ σ' hl h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, LftVar.subst, hl, ih₁ hl fun a ha => h a (.inl (.inl ha)),
      ih₂ hl fun a ha => h a (.inl (.inr ha)), ih₃ hl fun a ha => h a (.inr ha)]
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ σ σ' hl h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [Ty.subst, ih₁ hl fun a ha => h a (.inl ha), ih₂ hl fun a ha => h a (.inr ha)]
  case tuple =>
    intro τs ih σ σ' hl h; simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at h
    simp only [Ty.subst]; congr 1; exact List.map_congr_left fun τ hτ => ih τ hτ hl fun a ha => h a ⟨τ, hτ, ha⟩
  case adt =>
    intro _ αs τs ih σ σ' hl h; simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at h
    simp only [Ty.subst]; congr 1
    · exact List.map_congr_left fun α _ => by rcases α with _ | (_ | _) <;> simp [LftVar.subst, hl]
    · exact List.map_congr_left fun τ hτ => ih τ hτ hl fun a ha => h a ⟨τ, hτ, ha⟩
  case cons =>
    intro _ _ τs υs ih₁ ih₂ σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty] at h
    simp only [Ty.subst]; congr 1
    · exact List.map_congr_left fun τ hτ => ih₁ τ hτ hl fun a ha => h a (.inl ⟨τ, hτ, ha⟩)
    · exact List.map_congr_left fun τ hτ => ih₂ τ hτ hl fun a ha => h a (.inr ⟨τ, hτ, ha⟩)
  case fnPtr =>
    intro _ C τs τ ihs ih σ σ' hl h
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty] at h
    have hl' : σ.shift.lftVars = σ'.shift.lftVars := hl
    have hv : ∀ a, (∃ τ' ∈ τs, a ∈ τ'.allTypeVars) ∨ a ∈ τ.allTypeVars → σ.shift.tyVars a = σ'.shift.tyVars a :=
      fun a ha => by simp only [Subst.shift, h a ha]
    simp only [Ty.subst, LftVar.subst, hl, ih hl' fun a ha => hv a (.inr ha)]; congr 1
    exact List.map_congr_left fun τ' hτ' => ihs τ' hτ' hl' fun a ha => hv a (.inl ⟨τ', hτ', ha⟩)
  case variants =>
    intro _ τs V ihτ ihV σ σ' hl h
    rw [Ty.subst_variants, Ty.subst_variants]
    refine congrArg₂ (Ty.variants _) ?_ ?_
    · exact List.map_congr_left fun τ hτ => ihτ τ hτ hl fun a ha =>
        h a (Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨τ, hτ, ha⟩)))
    · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ =>
        ihV υs hυs υ hυ hl fun a ha =>
          h a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))

/-- The code of a type depends on the codes of its type variables only. -/
theorem Ty.code_congr_vars {X : Type*} (sym : SymbolicId → Literal.Ty → Literal.Val) {ck ck' : String → Ty}
    {ca ca' : String → List X} (f : Option Lifetime → X) (τ : Ty) (hk : ∀ a ∈ τ.allTypeVars, ck a = ck' a)
    (hc : ∀ a ∈ τ.allTypeVars, ca a = ca' a) :
    (τ.resolve sym).skelIn ck = (τ.resolve sym).skelIn ck' ∧
      (τ.resolve sym).atomsIn f ca = (τ.resolve sym).atomsIn f ca' :=
  ⟨Ty.subst_congr_vars _ rfl fun a ha => hk a (Ty.allTypeVars_resolve sym τ ha),
    Ty.atomsIn_congr _ (fun _ _ => rfl) fun a ha => hc a (Ty.allTypeVars_resolve sym τ ha)⟩

/-- `shareR` reads the codes of the type variables of the type only. -/
theorem shareR_congr_codes {lft : Option Lifetime → A} {shp : String → Shape} {ck ck' : String → Ty}
    {ca ca' : String → List A} {ty : String → Share A BCLeaf Shape} {sym : SymbolicId → Literal.Ty → Literal.Val} :
    ∀ τ : Ty, (∀ a ∈ τ.allTypeVars, ck a = ck' a ∧ ca a = ca' a) →
      shareR lft shp ck ca ty sym τ = shareR lft shp ck' ca' ty sym τ := by
  apply Ty.induct
  case lit | var | symbolic | bot => intros; rfl
  case fnPtr =>
    intro n C τs τ _ _ h
    have e := Ty.code_congr_vars sym lft (Ty.fnPtr n C τs τ) (fun a ha => (h a ha).1) (fun a ha => (h a ha).2)
    simp only [shareR, e.1, e.2]
  case ifThenElse =>
    intro _ _ _ ih₀ ih₁ h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [shareR, ih₀ fun a ha => h a (.inl ha), ih₁ fun a ha => h a (.inr ha)]
  case tuple =>
    intro τs ih h; simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at h
    simp only [shareR, shareRs_eq]; congr 1; exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a ⟨τ, hτ, ha⟩
  case box => intro _ ih h; simp only [Ty.allTypeVars] at h; simp only [shareR, ih h]
  case mutLoan | shrLoan | shrBorrow => intro _ _ ih h; simp only [Ty.allTypeVars] at h; simp only [shareR, ih h]
  case mutBorrow =>
    intro _ _ _ ih₀ ih₁ h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [shareR, ih₀ fun a ha => h a (.inl ha), ih₁ fun a ha => h a (.inr ha)]
  case resBorrow =>
    intro _ _ _ _ ih₀ ih₁ h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [shareR, ih₀ fun a ha => h a (.inl ha), ih₁ fun a ha => h a (.inr ha)]
  case resLoan =>
    intro _ _ _ _ _ ih₀ ih₁ ih₂ h; simp only [Ty.allTypeVars, Finset.mem_union] at h
    simp only [shareR, ih₀ fun a ha => h a (.inl (.inl ha)), ih₁ fun a ha => h a (.inl (.inr ha)),
      ih₂ fun a ha => h a (.inr ha)]
  case cons =>
    intro _ _ _ υs _ ih h; simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty] at h
    simp only [shareR, shareRs_eq]; congr 1
    exact List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a (.inr ⟨τ, hτ, ha⟩)
  case adt =>
    intro _ _ τs ih h; simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at h
    simp only [shareR, shareRs_eq]
    have hs := List.map_congr_left fun τ hτ => ih τ hτ fun a ha => h a ⟨τ, hτ, ha⟩
    have hk := List.map_congr_left fun τ (hτ : τ ∈ τs) => (Ty.code_congr_vars sym lft τ
      (fun a ha => (h a ⟨τ, hτ, ha⟩).1) (fun a ha => (h a ⟨τ, hτ, ha⟩).2)).1
    have hc := List.flatMap_congr fun τ (hτ : τ ∈ τs) => (Ty.code_congr_vars sym lft τ
      (fun a ha => (h a ⟨τ, hτ, ha⟩).1) (fun a ha => (h a ⟨τ, hτ, ha⟩).2)).2
    rw [hs, hk, hc]
  case variants =>
    intro _ _ V _ ihV h
    simp only [shareR]
    exact congrArg _ (shareVariants_congr 0 V fun υs hυs υ hυ => ihV υs hυs υ hυ fun a ha =>
      h a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩)))

/-- `shareR` reads the type variables of the type only, and no symbol of a symbol-free type. -/
theorem shareR_congr_vars {lft : Option Lifetime → A} {shp shp' : String → Shape}
    {ty ty' : String → Share A BCLeaf Shape} {sym sym' : SymbolicId → Literal.Ty → Literal.Val} {τ : Ty}
    (hp : ∀ a ∈ τ.allTypeVars, shp a = shp' a) (ht : ∀ a ∈ τ.allTypeVars, ty a = ty' a)
    (hs : τ.symbolicIds = ∅) : shareR lft shp ck ca ty sym τ = shareR lft shp' ck ca ty' sym' τ := by
  have hw : shapeSubst shp τ.shape = shapeSubst shp' τ.shape := shapeSubst_shape_congr τ hp
  induction τ using Ty.induct with
  | lit => rfl
  | var a => exact ht a (by simp [Ty.allTypeVars])
  | symbolic => simp [Ty.symbolicIds] at hs
  | ifThenElse => simp [Ty.symbolicIds] at hs
  | bot τ => simp only [Ty.shape] at hw; simp only [shareR, hw]
  | fnPtr n C τs τ =>
    have hr : (Ty.fnPtr n C τs τ).resolve sym = (Ty.fnPtr n C τs τ).resolve sym' :=
      Ty.resolve_congr_sym _ fun x hx => by simp [hs] at hx
    simp only [shareR, hw, hr]
  | tuple τs ih =>
    simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at hp ht
    simp only [Ty.symbolicIds] at hs
    have hs' := (foldl_symbolicIds_eq_empty hs).2
    simp only [shareR, shareRs_eq]
    exact congrArg _ (List.map_congr_left fun τ hτ => ih τ hτ (fun a ha => hp a ⟨τ, hτ, ha⟩)
      (fun a ha => ht a ⟨τ, hτ, ha⟩) (hs' τ hτ) (shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩))
  | box τ ih =>
    simp only [Ty.allTypeVars] at hp ht; simp only [Ty.symbolicIds] at hs
    simp only [shareR, ih hp ht hs (shapeSubst_shape_congr τ hp), shapeSubst_shape_congr τ hp]
  | mutLoan _ τ ih | shrLoan _ τ ih =>
    simp only [Ty.allTypeVars] at hp ht; simp only [Ty.symbolicIds] at hs
    simp only [shareR, ih hp ht hs (shapeSubst_shape_congr τ hp)]
  | shrBorrow _ τ ih =>
    simp only [Ty.allTypeVars] at hp ht; simp only [Ty.symbolicIds] at hs
    simp only [shareR, ih hp ht hs (shapeSubst_shape_congr τ hp), shapeSubst_shape_congr τ hp]
  | mutBorrow _ p c ihp ihc =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl ha)
    have ec := shapeSubst_shape_congr c fun a ha => hp a (.inr ha)
    simp only [shareR, ep, ec, ihp (fun a ha => hp a (.inl ha)) (fun a ha => ht a (.inl ha)) hs.1 ep,
      ihc (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) hs.2 ec]
  | resBorrow _ p _ q ihp ihq =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl ha)
    have eq := shapeSubst_shape_congr q fun a ha => hp a (.inr ha)
    simp only [shareR, ep, eq, ihp (fun a ha => hp a (.inl ha)) (fun a ha => ht a (.inl ha)) hs.1 ep,
      ihq (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) hs.2 eq]
  | resLoan _ p c _ q ihp ihc ihq =>
    simp only [Ty.allTypeVars, Finset.mem_union] at hp ht
    simp only [Ty.symbolicIds, Finset.union_eq_empty] at hs
    have ep := shapeSubst_shape_congr p fun a ha => hp a (.inl (.inl ha))
    have ec := shapeSubst_shape_congr c fun a ha => hp a (.inl (.inr ha))
    have eq := shapeSubst_shape_congr q fun a ha => hp a (.inr ha)
    simp only [shareR, ec, ihp (fun a ha => hp a (.inl (.inl ha))) (fun a ha => ht a (.inl (.inl ha))) hs.1.1 ep,
      ihc (fun a ha => hp a (.inl (.inr ha))) (fun a ha => ht a (.inl (.inr ha))) hs.1.2 ec,
      ihq (fun a ha => hp a (.inr ha)) (fun a ha => ht a (.inr ha)) hs.2 eq]
  | cons T n τs υs _ ih =>
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty] at hp ht
    simp only [Ty.symbolicIds] at hs
    have hs' := (foldl_symbolicIds_eq_empty hs).2
    simp only [shareR, shareRs_eq]
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha => hp a (.inl ⟨τ, hτ, ha⟩),
      List.map_congr_left fun υ hυ => ih υ hυ (fun a ha => hp a (.inr ⟨υ, hυ, ha⟩))
        (fun a ha => ht a (.inr ⟨υ, hυ, ha⟩)) (hs' υ hυ)
        (shapeSubst_shape_congr υ fun a ha => hp a (.inr ⟨υ, hυ, ha⟩))]
  | adt T αs τs ih =>
    simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty] at hp ht
    simp only [Ty.symbolicIds] at hs
    have hs' := (foldl_symbolicIds_eq_empty hs).2
    simp only [shareR, shareRs_eq]
    have hr : ∀ τ ∈ τs, τ.resolve sym = τ.resolve sym' := fun τ hτ =>
      Ty.resolve_congr_sym τ fun x hx => by simp [hs' τ hτ] at hx
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩,
      List.map_congr_left fun τ hτ => ih τ hτ (fun a ha => hp a ⟨τ, hτ, ha⟩)
        (fun a ha => ht a ⟨τ, hτ, ha⟩) (hs' τ hτ) (shapeSubst_shape_congr τ fun a ha => hp a ⟨τ, hτ, ha⟩)]
    have hk : (τs.map fun τ => (τ.resolve sym).skelIn ck) = τs.map fun τ => (τ.resolve sym').skelIn ck :=
      List.map_congr_left fun τ hτ => by rw [hr τ hτ]
    have hc : (τs.flatMap fun τ => (τ.resolve sym).atomsIn lft ca) = τs.flatMap fun τ => (τ.resolve sym').atomsIn lft ca :=
      List.flatMap_congr fun τ hτ => by rw [hr τ hτ]
    rw [hk, hc]
  | variants T τs V _ ihV =>
    simp only [shareR]
    rw [List.map_congr_left fun τ hτ => shapeSubst_shape_congr τ fun a ha =>
      hp a (Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨τ, hτ, ha⟩)))]
    refine congrArg _ (shareVariants_congr 0 V fun υs hυs υ hυ => ?_)
    have hpυ : ∀ a ∈ υ.allTypeVars, shp a = shp' a := fun a ha =>
      hp a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))
    have htυ : ∀ a ∈ υ.allTypeVars, ty a = ty' a := fun a ha =>
      ht a (Ty.mem_allTypeVars_variants.mpr (.inr ⟨υs, hυs, υ, hυ, ha⟩))
    have hsυ : υ.symbolicIds = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have : x ∈ (Ty.variants T τs V).symbolicIds := Ty.mem_symbolicIds_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩
      simp [hs] at this
    exact ihV υs hυs υ hυ hpυ htυ hsυ (shapeSubst_shape_congr υ hpυ)

end Vars

section Subst
variable {ι : Interp A} {σ : Subst}

/-- `shareIn` commutes with a substitution on a well-formed type (its guards compare equal shapes). -/
theorem shareIn_subst_wf {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} (h : τ.WellFormed D Δ) :
    shareIn ι (τ.subst σ) = shareIn (ι.subst σ) τ := by
  induction h with
  | lit hv | symbolic hv => subst hv; simp [Ty.subst]
  | var hv _ => subst hv; simp [Ty.subst]
  | tuple hv _ ih =>
    subst hv
    simp only [Ty.subst, shareIn_tuple, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left fun τ hτ => ih τ hτ)
  | adt hv _ _ _ _ ih =>
    subst hv
    exact shareIn_subst_adt fun τ hτ => ih τ hτ
  | cons hv _ _ _ _ _ _ _ _ ih₂ =>
    subst hv
    exact shareIn_subst_cons fun υ hυ => ih₂ υ hυ
  | box hv _ ih => subst hv; simp [Ty.subst, ih, Interp.shapeOf_subst]
  | mutBorrow hv _ _ _ ihp ihc => subst hv; exact shareIn_subst_mutBorrow ihp ihc
  | @shrBorrow _ α _ hv _ ih =>
    subst hv
    simp only [Ty.subst, shareIn_shrBorrow, ih, Interp.shapeOf_subst, Interp.layoutOf_subst, Interp.subst_lft]
    rw [← LftVar.toFree?_subst]
  | resBorrow hv _ _ _ ihp ihf => subst hv; exact shareIn_subst_resBorrow ihp ihf
  | mutLoan hv _ ih => subst hv; exact shareIn_subst_mutLoan ih
  | @shrLoan _ α _ hv _ ih =>
    subst hv
    simp only [Ty.subst, shareIn_shrLoan, ih, Interp.subst_lft]
    rw [← LftVar.toFree?_subst]
  | resLoan hv hpc hpf _ _ _ ihp ihc ihf =>
    subst hv; exact shareIn_subst_resLoan (hpc.toShape.symm.trans hpf.toShape) ihp ihc ihf
  | bot hv _ _ => subst hv; simp [Ty.subst, Interp.layoutOf_subst]
  | ifThenElse hv hc _ _ ih₀ ih₁ => subst hv; exact shareIn_subst_ifThenElse hc.toShape ih₀ ih₁
  | @fnPtr _ n C τs τ _ hv _ _ _ _ _ =>
    subst hv
    have e := Interp.shapeOf_subst (ι := ι) (σ := σ) (Ty.fnPtr n C τs τ)
    simp only [Ty.subst] at e ⊢
    have e1 := Interp.skelIn_subst_codes (ι := ι) (σ := σ) (Ty.fnPtr n C τs τ)
    have e2 := Interp.atomsIn_subst_codes (ι := ι) (σ := σ) (Ty.fnPtr n C τs τ)
    simp only [Ty.subst] at e1 e2
    show Share.fn (FnNode.ty (BCLeaf.ty _ (ι.shapeOf _))) _ (ι.shapeOf _) =
      Share.fn (FnNode.ty (BCLeaf.ty _ ((ι.subst σ).shapeOf _))) _ ((ι.subst σ).shapeOf _)
    rw [e, e1, e2]
  | variants hv _ _ _ _ _ _ _ _ _ ihυ =>
    subst hv
    exact shareIn_subst_variants fun υs hυs υ hυ => by
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ n υs hn k hk

end Subst

section Decl
variable {ι : Interp A}

theorem declLft_subst (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty) (x : Option Lifetime) :
    declLft T_d (ι.lft none) (αs.map ι.lft) x = (ι.subst (T_d.substParams αs τs)).lft x := by
  rcases x with _ | β
  · rfl
  · rw [Interp.subst_lft, Option.bind_some]
    simp only [declLft, TypeDecl.substParams, Subst.ofParams, TypeDecl.lftIdx]
    cases (T_d.lifetimes.map LftBinder.name).findIdx? (fun b => decide (b = β)) with
    | none => rfl
    | some i => simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases αs[i]? <;> rfl

theorem tyIdx_lt {T_d : TypeDecl} {a : String} {j : Nat} (h : T_d.tyIdx a = some j) : j < T_d.typeVars.length := by
  have := (List.findIdx?_eq_some_iff_getElem.1 h).1
  simpa using this

theorem tyIdx_of_bound {T_d : TypeDecl} {a : String} (h : a ∈ T_d.typeVars.map TyVarBinder.name) :
    ∃ j, T_d.tyIdx a = some j := by
  cases e : T_d.tyIdx a with
  | some j => exact ⟨j, rfl⟩
  | none => exact absurd (List.findIdx?_eq_none_iff.1 e a h) (by simp)

theorem substParams_tyVars {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {a : String} {j : Nat}
    (hj : T_d.tyIdx a = some j) (hjl : j < τs.length) : (T_d.substParams αs τs).tyVars a = τs[j] := by
  simp only [TypeDecl.substParams, Subst.ofParams]
  rw [show (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = a)) = some j from hj]
  simp [List.getElem?_eq_getElem hjl]

/-- The code atoms of the arguments, cut by the slot counts of their skeletons, are the codes of the arguments. -/
theorem blocks_argAtoms (ι : Interp A) (τs : List Ty) :
    List.blocks ((ι.argSks τs).map fun sk => sk.slots.length) (ι.argAtoms τs) =
      τs.map fun τ => (τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms := by
  have hl : ((ι.argSks τs).map fun sk => sk.slots.length) =
      (τs.map fun τ => (τ.resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms).map List.length := by
    simp only [Interp.argSks, List.map_map]
    refine List.map_congr_left fun τ _ => ?_
    exact (Ty.atomsIn_length_subst _ _ _ ⟨fun _ => none, ι.args.codeSk⟩ fun b => ι.args.codeAtoms_length b).symm
  rw [hl, Interp.argAtoms, List.flatMap_def, ← List.append_nil (List.flatten _), List.blocks_flatten]

theorem argAtoms_length (ι : Interp A) (τs : List Ty) : (ι.argAtoms τs).length = declCodeLen (ι.argSks τs) := by
  simp only [Interp.argAtoms, Interp.argSks, declCodeLen, List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun τ _ =>
    Ty.atomsIn_length_subst _ _ _ ⟨fun _ => none, ι.args.codeSk⟩ fun b => ι.args.codeAtoms_length b

/-- A template of a declaration (well formed in its variables, without symbol) read at the arguments of an instance:
    the declaration's packs read it as the instance reads its substitution. -/
theorem declTemplate_eq {D : DeclCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) {υ : Ty}
    (hw : υ.WellFormed D T_d.tyVarCtx) (hs : υ.symbolicIds = ∅) :
    shareR (declLft T_d (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
          ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)))) (declShp T_d (τs.map ι.shapeOf))
        (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
        (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ =
      shareIn ι (υ.subst (T_d.substParams αs τs)) := by
  have hb : ∀ a ∈ υ.allTypeVars, a ∈ T_d.typeVars.map TyVarBinder.name := fun a ha => by
    simpa [TypeDecl.tyVarCtx, TypeDecl.boundTypeVars] using allTypeVars_of_wellFormed hw a ha
  rw [shareIn_subst_wf (ι := ι) hw]
  unfold shareIn
  have hn : (αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs) = (αs.map ι.lft).length := by
    rw [List.length_append, argAtoms_length]; omega
  rw [hn, List.take_left]
  have hl : (ι.subst (T_d.substParams αs τs)).lft = declLft T_d (ι.lft none) (αs.map ι.lft) :=
    funext fun x => (declLft_subst T_d αs τs x).symm
  rw [hl]
  have hcodes : ∀ a ∈ υ.allTypeVars, declCk T_d (ι.argSks τs) a = (ι.subst (T_d.substParams αs τs)).args.codeSk a ∧
      declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs) a =
        (ι.subst (T_d.substParams αs τs)).args.codeAtoms a := fun a ha => by
    obtain ⟨j, hj⟩ := tyIdx_of_bound (hb a ha)
    have hjl : j < τs.length := hlen ▸ tyIdx_lt hj
    rw [Interp.subst_codeSk, Interp.subst_codeAtoms, substParams_tyVars hj hjl]
    refine ⟨?_, ?_⟩
    · simp only [declCk, hj, Interp.argSks, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
    · have hdrop : (αs.map ι.lft ++ ι.argAtoms τs).drop ((αs.map ι.lft ++ ι.argAtoms τs).length -
          declCodeLen (ι.argSks τs)) = ι.argAtoms τs := by rw [hn, List.drop_left]
      simp only [declCa, hj, hdrop, blocks_argAtoms, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hjl, Option.map_some, Option.getD_some]
  rw [shareR_congr_codes υ hcodes]
  refine shareR_congr_vars (fun a ha => ?_) (fun a ha => ?_) hs
  · obtain ⟨j, hj⟩ := tyIdx_of_bound (hb a ha)
    have hjl : j < τs.length := hlen ▸ tyIdx_lt hj
    simp only [declShp, hj, Interp.subst, TypeDecl.substParams, Subst.ofParams]
    rw [show (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = a)) = some j from hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]
  · obtain ⟨j, hj⟩ := tyIdx_of_bound (hb a ha)
    have hjl : j < τs.length := hlen ▸ tyIdx_lt hj
    simp only [declTy, hj, Interp.subst, TypeDecl.substParams, Subst.ofParams]
    rw [show (T_d.typeVars.map TyVarBinder.name).findIdx? (fun b => decide (b = a)) = some j from hj]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; rfl

/-- A declared field read at the arguments of the nominal node is the instantiated field read through `ι`. -/
theorem declField_eq {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) {n : Nat} {υ : Ty}
    (hυ : υ ∈ (T_d.ctor n).types) :
    shareR (declLft T_d (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
          ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)))) (declShp T_d (τs.map ι.shapeOf))
        (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
        (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ =
      shareIn ι (υ.subst (T_d.substParams αs τs)) := by
  have hw := hD.ctor_wellFormed hd n hυ
  have hs : υ.symbolicIds = ∅ := by
    have hC : T_d.ctor n ∈ T_d.constructors := by
      simp only [TypeDecl.ctor] at hυ ⊢
      cases hn : T_d.constructors[n]? with
      | none => rw [hn] at hυ; simp [Constructor.types] at hυ
      | some C => simpa using List.mem_of_getElem? hn
    exact (hD.consistent hd).2.2.2.2.2.2.2.2.2 _ hC υ hυ
  exact declTemplate_eq hlen hw hs

/-- The constructors of `T⟨αs, τs⟩`, their fields instantiated and read through `ι`. -/
def instAlts (ι : Interp A) (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty) :
    List (Nat × List (Share A BCLeaf Shape)) :=
  T_d.constructors.mapIdx fun n C => (n, C.types.map fun υ => shareIn ι (υ.subst (T_d.substParams αs τs)))

theorem declAlts_eq {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) :
    declAlts T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none) (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) =
      instAlts ι T_d αs τs := by
  unfold declAlts instAlts
  refine List.ext_getElem (by simp) fun n h₁ h₂ => ?_
  simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
  have hc : T_d.constructors[n] = T_d.ctor n := by
    simp [TypeDecl.ctor, List.getElem?_eq_getElem (by simpa using h₁)]
  refine List.map_congr_left fun υ hυ => declField_eq hD hd hlen (n := n) (hc ▸ hυ)

/-- The atoms of `T⟨αs⟩`: `'static` first. -/
theorem adt_atoms (αs : List (Option Lifetime)) :
    (ι.lft none :: (αs.map LftVar.ofOpt).map fun α => ι.lft (LftVar.toFree? α)) = ι.lft none :: αs.map ι.lft := by
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => by rcases a with _ | a <;> rfl

/-- One unfolding of `T⟨αs, τs⟩` read through `ι`: the constructors of its declaration. -/
theorem unfold_shareIn_adt {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    (αs : List (Option Lifetime)) (τs : List Ty) :
    Leaf.unfold (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs)
        (τs.map (shareIn ι)) =
      declAlts T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none) (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) := by
  show nomUnfold _ _ _ _ = _
  simp only [List.cons_append, nomUnfold, AdtsDecls.decl_of hd]; rfl

theorem shareIn_adt' {T : String} {αs : List (Option Lifetime)} {τs : List Ty} :
    shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) =
      .nom (.adt T (τs.map ι.shapeOf)) (.args (ι.argSks τs)) (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs)
        (τs.map (shareIn ι)) := by
  rw [shareIn_adt, adt_atoms]

section Pack
variable {A : Type}

/-- An abstract pack read as an interpretation: the type variables read as empty cells of their layouts, the codes
    the pack's. Only the fn nodes are meant to be read through it. -/
def packI (lft : Option Lifetime → A) (shp : String → Shape) (ck : String → Ty) (ca : String → List A)
    (sym : SymbolicId → Literal.Ty → Literal.Val) (hck : ∀ a, (ca a).length = (ck a).slots.length) : Interp A where
  lft := lft
  args := ⟨shp, fun a => .none (.ofShape (shp a)), fun _ => rfl, fun _ => .none _, fun a => some (ck a, ca a),
    fun a sk as h => by simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hck a⟩
  sym := sym

end Pack

section Order
variable {W : Type} [Worlds W A] {w : W}

/-- A declared type is below the variant of its instantiated constructors. -/
theorem shareIn_adt_le_inst {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) :
    w ⊩ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) ≤ .variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs) := by
  have := nom_le_unfold (w := w) (b := Shape.adt T (τs.map ι.shapeOf)) (kc := .args (ι.argSks τs)) (ats := ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs)
    (σs := τs.map (shareIn ι))
  rwa [unfold_shareIn_adt hd, declAlts_eq hD hd hlen, ← shareIn_adt'] at this

/-- The variant of the instantiated constructors is below the declared type. -/
theorem inst_le_shareIn_adt {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)} {τs : List Ty} (hlen : τs.length = T_d.typeVars.length) :
    w ⊩ .variant (.adt T (τs.map ι.shapeOf)) (instAlts ι T_d αs τs) ≤ shareIn ι (.adt T (αs.map LftVar.ofOpt) τs) := by
  have := unfold_le_nom (w := w) (b := Shape.adt T (τs.map ι.shapeOf)) (kc := .args (ι.argSks τs)) (ats := ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs)
    (σs := τs.map (shareIn ι))
  rwa [unfold_shareIn_adt hd, declAlts_eq hD hd hlen, ← shareIn_adt'] at this

end Order

end Decl

end BorrowCheck.BL
