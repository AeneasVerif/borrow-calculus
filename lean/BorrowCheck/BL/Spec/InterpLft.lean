module

public import BorrowCheck.BL.Spec.InterpSubst

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! `shareIn` and the lifetimes, on every type: a renaming of the lifetimes (`ι.relabel f`), a naming changed
    outside the lifetimes of the type, and a renaming of the atoms. -/

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC

section Maps
variable {A A' A'' K B : Type}

mutual
theorem Share.map_comp (g : A → A') (h : A' → A'') : ∀ σ : Share A K B, (σ.map g).map h = σ.map (h ∘ g)
  | .tuple σs => by simp only [Share.map, Share.tuple.injEq]; exact Share.maps_comp g h σs
  | .variant _ alts => by simp only [Share.map, Share.variant.injEq, true_and]; exact Share.mapAlts_comp g h alts
  | .ptr _ σ => by simp [Share.map_comp g h σ]
  | .life π a σ => by simp [Access.map_comp g h π, Share.map_comp g h σ]
  | .pin _ σ => by simp [Share.map_comp g h σ]
  | .val _ | .empty _ | .none _ => by simp
  | .fn _ _ _ => by simp
  | .nom _ _ _ σs => by
    simp only [Share.map, List.map_map, Share.nom.injEq, true_and]; exact Share.maps_comp g h σs

theorem Access.map_comp (g : A → A') (h : A' → A'') : ∀ π : Access A K B, (π.map g).map h = π.map (h ∘ g)
  | .none => by simp
  | .edit C P => by simp [Share.map_comp g h C, Share.map_comp g h P]
  | .show => by simp
  | .read T => by simp [Share.map_comp g h T]

theorem Share.maps_comp (g : A → A') (h : A' → A'') :
    ∀ σs : List (Share A K B), Share.maps h (Share.maps g σs) = Share.maps (h ∘ g) σs
  | [] => rfl
  | σ :: σs => by simp only [Share.maps, Share.map_comp g h σ, Share.maps_comp g h σs]

theorem Share.mapAlts_comp (g : A → A') (h : A' → A'') :
    ∀ alts : List (Nat × List (Share A K B)), Share.mapAlts h (Share.mapAlts g alts) = Share.mapAlts (h ∘ g) alts
  | [] => rfl
  | (_, σs) :: alts => by simp only [Share.mapAlts, Share.maps_comp g h σs, Share.mapAlts_comp g h alts]
end

theorem Share.Over.map_true {σ : Share A K B} (hσ : σ.Over fun _ => True) (h : A → A') :
    (σ.map h).Over fun _ => True := by
  induction hσ with
  | val => exact .val _
  | empty => exact .empty _
  | none => exact .none _
  | tuple _ ih =>
    simp only [Share.map_tuple]
    exact .tuple fun σ' hσ' => by obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hσ'; exact ih σ hσ
  | variant _ ih =>
    simp only [Share.map_variant]
    refine .variant fun a' ha' σ' hσ' => ?_
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.1 ha'
    obtain ⟨σ₀, hσ₀, rfl⟩ := List.mem_map.1 hσ'
    exact ih a₀ ha₀ σ₀ hσ₀
  | ptr _ ih => exact .ptr ih
  | loan _ _ ih => exact .loan trivial ih
  | edit _ _ _ _ ihC ihP ih => exact .edit ihC ihP trivial ih
  | «show» _ _ ih => exact .show trivial ih
  | read _ _ _ ihT ih => exact .read ihT trivial ih
  | nom _ _ ih =>
    simp only [Share.map_nom]
    exact .nom (fun _ _ => trivial) fun σ' hσ' => by obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hσ'; exact ih σ hσ
  | fn _ => simp only [Share.map_fn]; exact .fn fun _ _ => trivial

end Maps

variable [Adts] {A : Type}

/-! ### Renaming the lifetimes -/

section Relabel
variable {ι : Interp A} {f : Lifetime → Lifetime}

@[simp] theorem Interp.relabel_lft (a : Option Lifetime) : (ι.relabel f).lft a = ι.lft (a.map f) := rfl

theorem shapeOf_substLifetimes (τ : Ty) : ι.shapeOf (τ.substLifetimes f) = ι.shapeOf τ :=
  shapeOf_eq (Ty.shape_substLifetimes f τ)

theorem layoutOf_substLifetimes (τ : Ty) : ι.layoutOf (τ.substLifetimes f) = ι.layoutOf τ :=
  layoutOf_eq (Ty.shape_substLifetimes f τ)

theorem lft_toFree_rename (γ : Option LftVar) :
    ι.lft (LftVar.toFree? (γ.map (LftVar.rename f))) = (ι.relabel f).lft (LftVar.toFree? γ) := by
  rw [LftVar.toFree?_map_rename]; rfl

/-- `shareIn` commutes with a renaming of the lifetimes, on every type. -/
theorem shareIn_substLifetimes_all (τ : Ty) : shareIn ι (τ.substLifetimes f) = shareIn (ι.relabel f) τ := by
  induction τ using Ty.induct with
  | lit | var | symbolic => simp only [Ty.substLifetimes]; rfl
  | ifThenElse _ τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.substLifetimes, shareIn_ifThenElse, Ty.shape_substLifetimes, layoutOf_substLifetimes, ih₀, ih₁]; rfl
  | tuple τs ih =>
    simp only [Ty.substLifetimes, shareIn_tuple, List.map_map, Function.comp_def]
    rw [List.map_congr_left ih]
  | box _ ih => simp only [Ty.substLifetimes, shareIn_box, shapeOf_substLifetimes, ih]; rfl
  | mutLoan _ _ ih => simp only [Ty.substLifetimes, shareIn_mutLoan, lft_toFree_rename, ih]
  | shrLoan _ _ ih => simp only [Ty.substLifetimes, shareIn_shrLoan, lft_toFree_rename, ih]
  | shrBorrow _ _ ih =>
    simp only [Ty.substLifetimes, shareIn_shrBorrow, lft_toFree_rename, ih, shapeOf_substLifetimes,
      layoutOf_substLifetimes]; rfl
  | mutBorrow _ _ _ ihp ihc =>
    simp only [Ty.substLifetimes, shareIn_mutBorrow, lft_toFree_rename, ihp, ihc, shapeOf_substLifetimes,
      layoutOf_substLifetimes]; rfl
  | resBorrow _ _ _ _ ihp ihf =>
    simp only [Ty.substLifetimes, shareIn_resBorrow, lft_toFree_rename, ihp, ihf, shapeOf_substLifetimes,
      layoutOf_substLifetimes]; rfl
  | resLoan _ _ τ_c _ τ_f ihp ihc ihf =>
    simp only [Ty.substLifetimes]
    by_cases h : τ_c.shape = τ_f.shape
    · rw [shareIn_resLoan (by rw [Ty.shape_substLifetimes, Ty.shape_substLifetimes, h]), shareIn_resLoan h, ihp, ihc,
        ihf, lft_toFree_rename, lft_toFree_rename]
    · rw [shareIn_resLoan_ne (by rw [Ty.shape_substLifetimes, Ty.shape_substLifetimes]; exact h), shareIn_resLoan_ne h,
        layoutOf_substLifetimes]; rfl
  | bot => simp only [Ty.substLifetimes, shareIn_bot, layoutOf_substLifetimes]; rfl
  | cons _ _ τs υs _ ih =>
    simp only [Ty.substLifetimes, shareIn_cons, List.map_map, Function.comp_def, shapeOf_substLifetimes]
    rw [List.map_congr_left ih]; rfl
  | variants _ τs V _ ihV =>
    rw [Ty.substLifetimes_variants, shareIn_variants, shareIn_variants]
    simp only [List.map_map, Function.comp_def, shapeOf_substLifetimes]
    exact congrArg _ (shareVariants_map_optMap 0 V ihV)
  | adt _ αs τs ih =>
    have hk : ∀ τ : Ty, ((τ.substLifetimes f).resolve ι.sym).skelIn ι.args.codeSk =
        (τ.resolve ι.sym).skelIn ι.args.codeSk := fun τ => by
      rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.skelIn_mapOptLifetimes]
    have ha : ∀ τ : Ty, ((τ.substLifetimes f).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms =
        (τ.resolve ι.sym).atomsIn (ι.relabel f).lft (ι.relabel f).args.codeAtoms := fun τ => by
      rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.atomsIn_mapOptLifetimes]; rfl
    simp only [Ty.substLifetimes, shareIn_adt, List.map_map, Function.comp_def, shapeOf_substLifetimes,
      lft_toFree_rename, Interp.argSks, Interp.argAtoms, List.flatMap_map, hk, ha]
    rw [List.map_congr_left ih]; rfl
  | fnPtr n C τs τ =>
    have e := shapeOf_substLifetimes (ι := ι) (f := f) (Ty.fnPtr n C τs τ)
    have hk : (((Ty.fnPtr n C τs τ).substLifetimes f).resolve ι.sym).skelIn ι.args.codeSk =
        ((Ty.fnPtr n C τs τ).resolve ι.sym).skelIn ι.args.codeSk := by
      rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.skelIn_mapOptLifetimes]
    have ha : (((Ty.fnPtr n C τs τ).substLifetimes f).resolve ι.sym).atomsIn ι.lft ι.args.codeAtoms =
        ((Ty.fnPtr n C τs τ).resolve ι.sym).atomsIn (ι.relabel f).lft (ι.relabel f).args.codeAtoms := by
      rw [Ty.substLifetimes_eq_mapOpt, Ty.resolve_mapOptLifetimes, Ty.atomsIn_mapOptLifetimes]; rfl
    simp only [Ty.substLifetimes] at e hk ha ⊢
    simp only [shareIn, shareR, Interp.shapeOf] at e hk ha ⊢
    rw [hk, ha, e]; rfl

end Relabel

/-! ### The naming outside the lifetimes of the type -/

section Congr
variable {ι : Interp A} {ρ : Option Lifetime → A}

theorem shareR_lft_congr {lft ρ : Option Lifetime → A} {shp : String → Shape} {ty : String → Share A BCLeaf Shape}
    {sym : SymbolicId → Literal.Ty → Literal.Val} (h0 : ρ none = lft none) {τ : Ty}
    (h : ∀ α ∈ τ.lifetimes, ρ (some α) = lft (some α)) : shareR ρ shp ck ca ty sym τ = shareR lft shp ck ca ty sym τ := by
  have hv : ∀ γ : Option LftVar, (∀ α ∈ LftVar.freeLifetimes γ, ρ (some α) = lft (some α)) →
      ρ (LftVar.toFree? γ) = lft (LftVar.toFree? γ) := fun γ hγ => by
    cases e : LftVar.toFree? γ with
    | none => exact h0
    | some α => exact hγ α (by simp [LftVar.freeLifetimes, e])
  induction τ using Ty.induct with
  | lit | var | symbolic | bot => rfl
  | fnPtr n C τs τ =>
    simp only [shareR]
    rw [Ty.atomsIn_congr_lft _ _ fun x hx => ?_]
    rcases x with _ | α
    · exact h0
    · exact h α (Ty.mem_lifetimes_of_slot_resolve _ _ hx)
  | ifThenElse _ τ₀ τ₁ ih₀ ih₁ =>
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [shareR, ih₀ fun α hα => h α (.inl hα), ih₁ fun α hα => h α (.inr hα)]
  | tuple τs ih =>
    simp only [shareR, shareRs_eq]
    exact congrArg _ (List.map_congr_left fun τ hτ => ih τ hτ fun α hα => h α (by
      simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hτ hα))
  | box τ ih => simp only [Ty.lifetimes] at h; simp only [shareR, ih h]
  | mutLoan γ τ ih | shrLoan γ τ ih | shrBorrow γ τ ih =>
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [shareR, ih fun α hα => h α (.inr hα), hv γ fun α hα => h α (.inl hα)]
  | mutBorrow γ p c ihp ihc =>
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [shareR, ihp fun α hα => h α (.inl (.inr hα)), ihc fun α hα => h α (.inr hα),
      hv γ fun α hα => h α (.inl (.inl hα))]
  | resBorrow γ p δ q ihp ihq =>
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [shareR, ihp fun α hα => h α (.inl (.inl (.inr hα))), ihq fun α hα => h α (.inr hα),
      hv γ fun α hα => h α (.inl (.inl (.inl hα))), hv δ fun α hα => h α (.inl (.inr hα))]
  | resLoan γ p c δ q ihp ihc ihq =>
    simp only [Ty.lifetimes, Finset.mem_union] at h
    simp only [shareR, ihp fun α hα => h α (.inl (.inl (.inl (.inr hα)))),
      ihc fun α hα => h α (.inl (.inl (.inr hα))), ihq fun α hα => h α (.inr hα),
      hv γ fun α hα => h α (.inl (.inl (.inl (.inl hα)))), hv δ fun α hα => h α (.inl (.inr hα))]
  | cons T n τs υs _ ih =>
    simp only [shareR, shareRs_eq]
    exact congrArg _ (List.map_congr_left fun υ hυ => ih υ hυ fun α hα => h α (by
      simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hυ hα))
  | variants T τs V _ ihV =>
    simp only [shareR]
    exact congrArg _ (shareVariants_congr 0 V fun υs hυs υ hυ => ihV υs hυs υ hυ fun α hα =>
      h α (Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hα⟩))
  | adt T αs τs ih =>
    simp only [shareR, shareRs_eq, h0]
    have hτ := List.map_congr_left fun τ hτ => ih τ hτ fun α hα => h α (by
      simp only [Ty.lifetimes, Finset.mem_union]; exact .inr (mem_foldl_lifetimes hτ hα))
    have hα : ∀ γ ∈ αs, ρ (LftVar.toFree? γ) = lft (LftVar.toFree? γ) := fun γ hγ =>
      hv γ fun α hα => h α (by
        simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
        refine .inl ⟨γ, hγ, ?_⟩
        rcases γ with _ | (β | β) <;> simp_all [LftVar.freeLifetimes, LftVar.toFree?])
    have hat : (τs.flatMap fun τ => (τ.resolve sym).atomsIn ρ ca) = τs.flatMap fun τ => (τ.resolve sym).atomsIn lft ca :=
      List.flatMap_congr fun τ hτ => Ty.atomsIn_congr_lft _ _ fun x hx => by
        rcases x with _ | α
        · exact h0
        · exact h α (by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (mem_foldl_lifetimes hτ (Ty.mem_lifetimes_of_slot_resolve sym τ hx)))
    rw [List.map_congr_left hα, hτ, hat]

/-- `shareIn` reads the naming at `∅` and at the free lifetimes of the type only, on every type. -/
theorem shareIn_lft_congr_all {τ : Ty} (h0 : ρ none = ι.lft none)
    (h : ∀ α ∈ τ.lifetimes, ρ (some α) = ι.lft (some α)) : shareIn { ι with lft := ρ } τ = shareIn ι τ :=
  shareR_lft_congr h0 h

end Congr

/-! ### Renaming the atoms -/

section Natural
variable {A' : Type} {ι : Interp A} {ι' : Interp A'} {g : A → A'}

/-- `shareIn` commutes with a renaming of the atoms. -/
theorem shareIn_map (hl : ∀ a, ι'.lft a = g (ι.lft a)) (ht : ∀ a, ι'.args.ty a = (ι.args.ty a).map g)
    (hp : ι'.args.shp = ι.args.shp) (hs : ι'.sym = ι.sym) (hk : ι'.args.codeSk = ι.args.codeSk)
    (hc : ∀ a, ι'.args.codeAtoms a = (ι.args.codeAtoms a).map g) (τ : Ty) : shareIn ι' τ = (shareIn ι τ).map g := by
  unfold shareIn; rw [hp, hs, hk]; exact shareR_map hl hc ht τ

end Natural

/-- The interpretation with the lifetimes left as names and the atoms of the type arguments kept. -/
def Interp.free (ι : Interp A) : Interp (Option Lifetime ⊕ A) where
  lft := Sum.inl
  args := ⟨ι.args.shp, fun a => (ι.args.ty a).map Sum.inr, fun a => by simp [ι.args.ty_layout],
    fun a => (ι.args.ty_over a).map_true _, fun a => (ι.args.code a).map fun p => (p.1, p.2.map Sum.inr),
    fun a sk as h => by
      cases e : ι.args.code a with
      | none => simp [e] at h
      | some p =>
        simp only [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa using ι.args.code_len a p.1 p.2 e⟩
  sym := ι.sym

/-- `shareIn ι` is `shareIn ι.free` with the names read through `ι.lft`. -/
theorem shareIn_eq_free (ι : Interp A) (τ : Ty) :
    shareIn ι τ = (shareIn ι.free τ).map (Sum.elim ι.lft id) := by
  refine shareIn_map (ι := ι.free) (ι' := ι) (g := Sum.elim ι.lft id) (fun _ => rfl) (fun a => ?_) rfl rfl
    (funext fun a => by simp only [Interp.free, TyArgs.codeSk, Option.map_map]; rfl) (fun a => ?_) τ
  · show ι.args.ty a = ((ι.args.ty a).map Sum.inr).map (Sum.elim ι.lft id)
    rw [Share.map_comp]; exact (Share.map_id _).symm
  · show ((ι.args.code a).map Prod.snd).getD [] =
      ((((ι.args.code a).map fun p => (p.1, p.2.map Sum.inr)).map Prod.snd).getD []).map (Sum.elim ι.lft id)
    cases ι.args.code a <;> simp [Function.comp_def]

end BorrowCheck.BL
