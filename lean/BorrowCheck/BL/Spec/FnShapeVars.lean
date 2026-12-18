module

public import BorrowCheck.BL.Spec.FnCodesOk
public import BorrowCheck.BL.Spec.InterpSubst
public import BorrowCheck.BC.Proofs.DeclWellFormed

@[expose] public section

set_option linter.unusedSectionVars false

/-! The type variables a well-formed type mentions are those its shape mentions; a shape substituted at a
    variable whose image is not closed is not closed. -/

namespace BorrowCheck.BC

open BorrowCheck.BL

theorem Shape.mentions_shapeSubst {f : String → Shape} {a b : String} (hb : (f a).Mentions b) :
    ∀ {s : Shape}, s.Mentions a → (shapeSubst f s).Mentions b := by
  intro s h
  induction h with
  | var => exact hb
  | tuple hm _ ih => simp only [shapeSubst, shapeSubsts_eq]; exact .tuple (List.mem_map_of_mem hm) ih
  | mutBorrowP _ ih => exact .mutBorrowP ih
  | mutBorrowC _ ih => exact .mutBorrowC ih
  | shrBorrow _ ih => exact .shrBorrow ih
  | box _ ih => exact .box ih
  | adt hm _ ih => simp only [shapeSubst, shapeSubsts_eq]; exact .adt (List.mem_map_of_mem hm) ih
  | fnPtrArg hm _ ih => simp only [shapeSubst, shapeSubsts_eq]; exact .fnPtrArg (List.mem_map_of_mem hm) ih
  | fnPtrRet _ ih => simp only [shapeSubst]; exact .fnPtrRet ih

theorem Shape.not_closed_shapeSubst {f : String → Shape} {a : String} {s : Shape} (hs : s.Mentions a)
    (hf : ¬ (f a).Closed) : ¬ (shapeSubst f s).Closed := by
  intro hc
  apply hf
  intro b hb
  exact hc b (Shape.mentions_shapeSubst hb hs)

theorem Ty.allTypeVars_of_mentions {a : String} : ∀ τ : Ty, τ.shape.Mentions a → a ∈ τ.allTypeVars := by
  apply Ty.induct
  case var => intro b h; simp only [Ty.shape] at h; cases h; simp [Ty.allTypeVars]
  case tuple =>
    intro τs ih h
    simp only [Ty.shape] at h
    cases h with
    | tuple hm hs =>
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty]; exact ⟨τ, hτ, ih τ hτ hs⟩
  case adt =>
    intro _ _ τs ih h
    simp only [Ty.shape] at h
    cases h with
    | adt hm hs =>
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      simp only [Ty.allTypeVars, mem_foldl_allTypeVars_empty]; exact ⟨τ, hτ, ih τ hτ hs⟩
  case cons =>
    intro _ _ τs _ ih _ h
    simp only [Ty.shape] at h
    cases h with
    | adt hm hs =>
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty]; exact .inl ⟨τ, hτ, ih τ hτ hs⟩
  case fnPtr =>
    intro _ _ τs τ ihs ih h
    simp only [Ty.shape] at h
    simp only [Ty.allTypeVars, Finset.mem_union, mem_foldl_allTypeVars_empty]
    cases h with
    | fnPtrArg hm hs => obtain ⟨τ', hτ', rfl⟩ := List.mem_map.1 hm; exact .inl ⟨τ', hτ', ihs τ' hτ' hs⟩
    | fnPtrRet hs => exact .inr (ih hs)
  case mutBorrow =>
    intro _ _ _ ih₁ ih₂ h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars, Finset.mem_union]
    cases h with
    | mutBorrowP hs => exact .inl (ih₁ hs)
    | mutBorrowC hs => exact .inr (ih₂ hs)
  case resBorrow =>
    intro _ _ _ _ ih₁ ih₂ h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars, Finset.mem_union]
    cases h with
    | mutBorrowP hs => exact .inr (ih₂ hs)
    | mutBorrowC hs => exact .inl (ih₁ hs)
  case shrBorrow => intro _ _ ih h; simp only [Ty.shape] at h; cases h with | shrBorrow hs => simp only [Ty.allTypeVars]; exact ih hs
  case box => intro _ ih h; simp only [Ty.shape] at h; cases h with | box hs => simp only [Ty.allTypeVars]; exact ih hs
  case mutLoan | shrLoan => intro _ _ ih h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars]; exact ih h
  case bot => intro _ ih h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars]; exact ih h
  case resLoan =>
    intro _ _ _ _ _ _ ih₂ _ h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars, Finset.mem_union]
    exact .inl (.inr (ih₂ h))
  case ifThenElse =>
    intro _ _ _ ih₁ _ h; simp only [Ty.shape] at h; simp only [Ty.allTypeVars, Finset.mem_union]; exact .inl (ih₁ h)
  case variants =>
    intro _ τs _ ih _ h; simp only [Ty.shape] at h
    cases h with
    | adt hm hs =>
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hm
      exact Ty.mem_allTypeVars_variants.mpr (.inl (mem_foldl_allTypeVars_empty.mpr ⟨τ, hτ, ih τ hτ hs⟩))
  all_goals intros; simp_all [Ty.shape]; contradiction

/-- A type without type variables has a closed shape. -/
theorem Ty.shape_closed {τ : Ty} (h : τ.allTypeVars = ∅) : τ.shape.Closed := fun a hm => by
  have := Ty.allTypeVars_of_mentions τ hm; rw [h] at this; simp at this

theorem Shape.mentions_of_shapeSubst {f : String → Shape} {b : String} :
    ∀ {s : Shape}, (shapeSubst f s).Mentions b → ∃ a, s.Mentions a ∧ (f a).Mentions b := by
  intro s
  induction s using Shape.rec (motive_2 := fun ss => ∀ s ∈ ss, (shapeSubst f s).Mentions b →
      ∃ a, s.Mentions a ∧ (f a).Mentions b) with
  | var a => intro h; exact ⟨a, .var, h⟩
  | tuple ss ih =>
    intro h; simp only [shapeSubst, shapeSubsts_eq] at h
    cases h with
    | tuple hm hs =>
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hm
      obtain ⟨a, ha, hb⟩ := ih s hs' hs; exact ⟨a, .tuple hs' ha, hb⟩
  | mutBorrow p c ihp ihc =>
    intro h; simp only [shapeSubst] at h
    cases h with
    | mutBorrowP hs => obtain ⟨a, ha, hb⟩ := ihp hs; exact ⟨a, .mutBorrowP ha, hb⟩
    | mutBorrowC hs => obtain ⟨a, ha, hb⟩ := ihc hs; exact ⟨a, .mutBorrowC ha, hb⟩
  | shrBorrow s ih =>
    intro h; simp only [shapeSubst] at h
    cases h with | shrBorrow hs => obtain ⟨a, ha, hb⟩ := ih hs; exact ⟨a, .shrBorrow ha, hb⟩
  | box s ih =>
    intro h; simp only [shapeSubst] at h
    cases h with | box hs => obtain ⟨a, ha, hb⟩ := ih hs; exact ⟨a, .box ha, hb⟩
  | adt T ss ih =>
    intro h; simp only [shapeSubst, shapeSubsts_eq] at h
    cases h with
    | adt hm hs =>
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hm
      obtain ⟨a, ha, hb⟩ := ih s hs' hs; exact ⟨a, .adt hs' ha, hb⟩
  | fnPtr ss r ih ihr =>
    intro h; simp only [shapeSubst, shapeSubsts_eq] at h
    cases h with
    | fnPtrArg hm hs =>
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hm
      obtain ⟨a, ha, hb⟩ := ih s hs' hs; exact ⟨a, .fnPtrArg hs' ha, hb⟩
    | fnPtrRet hs => obtain ⟨a, ha, hb⟩ := ihr hs; exact ⟨a, .fnPtrRet ha, hb⟩
  | nil => rename_i hs _; cases hs
  | cons s ss ih ihs =>
    rename_i s' hs' h
    rcases List.mem_cons.1 hs' with rfl | hs'
    · exact ih h
    · exact ihs s' hs' h
  | _ => intro h; simp only [shapeSubst] at h; cases h

theorem Ty.WellFormed.allTypeVars_mem {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty} (h : τ.WellFormed D Δ) :
    ∀ a ∈ τ.allTypeVars, a ∈ Δ.names := by
  induction h with
  | lit hv | symbolic hv => subst hv; simp [Ty.allTypeVars]
  | var hv hm => subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_singleton] at ha; subst ha; exact hm
  | tuple hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha
    obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
    exact ih τ hτ a ha
  | adt hv _ _ _ _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha
    obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
    exact ih τ hτ a ha
  | cons hv _ _ _ _ _ _ _ ih₁ ih₂ =>
    subst hv; intro a ha
    simp only [Ty.allTypeVars, Finset.mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      exact ih₁ τ hτ a ha
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      exact ih₂ τ hτ a ha
  | box hv _ ih | shrBorrow hv _ ih | mutLoan hv _ ih | shrLoan hv _ ih | bot hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; exact ih a ha
  | mutBorrow hv _ _ _ ih₁ ih₂ | resBorrow hv _ _ _ ih₁ ih₂ | ifThenElse hv _ _ _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha
    rcases ha with ha | ha
    · exact ih₁ a ha
    · exact ih₂ a ha
  | resLoan hv _ _ _ _ _ ih₁ ih₂ ih₃ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha
    rcases ha with (ha | ha) | ha
    · exact ih₁ a ha
    · exact ih₂ a ha
    · exact ih₃ a ha
  | fnPtr hv _ _ _ _ ihs ih =>
    subst hv; intro a ha
    simp only [Ty.allTypeVars, Finset.mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      exact ihs τ hτ a (by rw [allTypeVars_open]; exact ha)
    · exact ih a (by rw [allTypeVars_open]; exact ha)
  | variants hv _ _ _ _ _ _ _ _ ihτ ihυ =>
    subst hv; intro a ha
    rcases Ty.mem_allTypeVars_variants.mp ha with ha | ⟨υs, hυs, υ, hυ, ha⟩
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact ihτ j hj a ha
    · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ n υs hn k hk a ha

theorem Ty.WellFormed.allTypeVars_empty {D : DeclCtx} {τ : Ty} (h : τ.WellFormed D TyVarCtx.empty) :
    τ.allTypeVars = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  have := h.allTypeVars_mem a ha
  simp [TyVarCtx.empty] at this

/-- **Every type variable of a well-formed type shows in its shape.** -/
theorem Ty.WellFormed.mentions {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Ty} (h : τ.WellFormed D Δ) :
    ∀ a ∈ τ.allTypeVars, τ.shape.Mentions a := by
  induction h with
  | lit hv | symbolic hv => subst hv; simp [Ty.allTypeVars]
  | var hv _ => subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_singleton] at ha; subst ha; simp only [Ty.shape]; exact .var
  | tuple hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; simp only [Ty.shape]
    obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
    exact .tuple (List.mem_map_of_mem hτ) (ih τ hτ a ha)
  | adt hv _ _ _ _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; simp only [Ty.shape]
    obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
    exact .adt (List.mem_map_of_mem hτ) (ih τ hτ a ha)
  | @cons v T n τs υs T_d hv _ hd htv hn hlen hcmp _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.shape]
    simp only [Ty.allTypeVars, Finset.mem_union] at ha
    rcases ha with ha | ha
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      exact .adt (List.mem_map_of_mem hτ) (ih₁ τ hτ a ha)
    · obtain ⟨υ, hυ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      have hm := ih₂ _ hυ a ha
      have hk0 : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by simpa [TypeDecl.fieldTypes, Constructor.types, hlen] using hk
      have hk' : k < (T_d.ctor n).fields.length := by simpa [TypeDecl.fieldTypes, Constructor.types] using hk0
      rw [← (hcmp k hk0 hk).toShape] at hm
      simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hm
      rw [Ty.shape_subst] at hm
      obtain ⟨c, hc, hca⟩ := Shape.mentions_of_shapeSubst hm
      have hF : ((T_d.ctor n).fields[k].type) ∈ (T_d.ctor n).types := by
        simp only [Constructor.types]; exact List.mem_map_of_mem (List.getElem_mem hk')
      have hmem : T_d.ctor n ∈ T_d.constructors := by
        rw [← (show T_d.constructors[n] = T_d.ctor n by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn])]
        exact List.getElem_mem hn
      obtain ⟨hcons, -⟩ := hD.typeDecl hd
      have hcb : c ∈ T_d.boundTypeVars := (hcons.1 _ hmem _ hF).2 (Ty.allTypeVars_of_mentions _ hc)
      simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hcb
      obtain ⟨⟨c', vc⟩, hcv, rfl⟩ := hcb
      obtain ⟨j, hj, hjc⟩ := List.getElem_of_mem hcv
      simp only [TypeDecl.substParams, Subst.ofParams] at hca
      split at hca
      · rename_i j' hj'
        obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj'
        have hlt' : j' < τs.length := by simpa [htv] using hlt
        rw [List.getElem?_eq_getElem hlt', Option.getD_some] at hca
        exact .adt (List.mem_map_of_mem (List.getElem_mem hlt')) hca
      · rename_i hnone
        exfalso
        have := List.findIdx?_eq_none_iff.1 hnone c' (List.mem_map.2 ⟨_, hcv, rfl⟩)
        simp at this
  | @variants v T τs V T_d σ hv _ hd htv hV hσ hlen hcmp _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.shape]
    rcases Ty.mem_allTypeVars_variants.mp ha with ha | ⟨υs, hυs, υ, hυ, ha⟩
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hτ
      exact .adt (List.mem_map_of_mem (List.getElem_mem hj)) (ih₁ j hj a ha)
    · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      have hm := ih₂ n υs hn k hk a ha
      have hnlt : n < T_d.constructors.length := hV ▸ Variants.lt_length_of_lookup hn
      have hk' : k < (T_d.ctor n).fields.length := (hlen n υs hn) ▸ hk
      rw [← (hcmp n υs hn k hk hk').toShape, hσ, Ty.shape_subst] at hm
      obtain ⟨c, hc, hca⟩ := Shape.mentions_of_shapeSubst hm
      have hF : ((T_d.ctor n).fields[k].type) ∈ (T_d.ctor n).types := by
        simp only [Constructor.types]; exact List.mem_map_of_mem (List.getElem_mem hk')
      have hmem : T_d.ctor n ∈ T_d.constructors := by
        rw [← (show T_d.constructors[n] = T_d.ctor n by simp [TypeDecl.ctor, List.getElem?_eq_getElem hnlt])]
        exact List.getElem_mem hnlt
      obtain ⟨hcons, -⟩ := hD.typeDecl hd
      have hcb : c ∈ T_d.boundTypeVars := (hcons.1 _ hmem _ hF).2 (Ty.allTypeVars_of_mentions _ hc)
      simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hcb
      obtain ⟨⟨c', vc⟩, hcv, rfl⟩ := hcb
      simp only [TypeDecl.substParams, Subst.ofParams] at hca
      split at hca
      · rename_i j' hj'
        obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj'
        have hlt' : j' < τs.length := by simpa [htv] using hlt
        rw [List.getElem?_eq_getElem hlt', Option.getD_some] at hca
        exact .adt (List.mem_map_of_mem (List.getElem_mem hlt')) hca
      · rename_i hnone
        exfalso
        have := List.findIdx?_eq_none_iff.1 hnone c' (List.mem_map.2 ⟨_, hcv, rfl⟩)
        simp at this
  | box hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; simp only [Ty.shape]; exact .box (ih a ha)
  | shrBorrow hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; simp only [Ty.shape]; exact .shrBorrow (ih a ha)
  | mutLoan hv _ ih | shrLoan hv _ ih | bot hv _ ih =>
    subst hv; intro a ha; simp only [Ty.allTypeVars] at ha; simp only [Ty.shape]; exact ih a ha
  | mutBorrow hv _ _ _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha; simp only [Ty.shape]
    rcases ha with ha | ha
    · exact .mutBorrowP (ih₁ a ha)
    · exact .mutBorrowC (ih₂ a ha)
  | resBorrow hv _ _ _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha; simp only [Ty.shape]
    rcases ha with ha | ha
    · exact .mutBorrowC (ih₁ a ha)
    · exact .mutBorrowP (ih₂ a ha)
  | ifThenElse hv hc _ _ ih₁ ih₂ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha
    simp only [Ty.shape]
    rcases ha with ha | ha
    · exact ih₁ a ha
    · rw [hc.toShape]; exact ih₂ a ha
  | resLoan hv hpc hpf _ _ _ ih₁ ih₂ ih₃ =>
    subst hv; intro a ha; simp only [Ty.allTypeVars, Finset.mem_union] at ha
    simp only [Ty.shape]
    rcases ha with (ha | ha) | ha
    · rw [← hpc.toShape]; exact ih₁ a ha
    · exact ih₂ a ha
    · rw [← hpc.toShape, hpf.toShape]; exact ih₃ a ha
  | fnPtr hv _ _ _ _ ihs ih =>
    subst hv; intro a ha
    simp only [Ty.allTypeVars, Finset.mem_union] at ha
    simp only [Ty.shape]
    rcases ha with ha | ha
    · obtain ⟨τ, hτ, ha⟩ := mem_foldl_allTypeVars_empty.1 ha
      have := ihs τ hτ a (by rw [allTypeVars_open]; exact ha)
      rw [Ty.shape_openBody] at this
      exact .fnPtrArg (List.mem_map_of_mem hτ) this
    · have := ih a (by rw [allTypeVars_open]; exact ha)
      rw [Ty.shape_openBody] at this
      exact .fnPtrRet this

end BorrowCheck.BC
