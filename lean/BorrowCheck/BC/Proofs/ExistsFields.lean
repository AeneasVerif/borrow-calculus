module

public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.VarianceFnPtr

@[expose] public section

/-!
# Field types at an existential instantiation

The variance of a declaration relates the field types of a constructor at two
argument vectors when its existential lifetimes are instantiated with the same
lifetimes on both sides (`TypeDecl.fieldTypes_subtype` is the case `∅⃗`).
-/

namespace BorrowCheck.BC

/-- `TypeDecl.fieldTypes_subtype` with the existential lifetimes of the constructor
    instantiated with pairwise equivalent lifetimes `γ⃗` and `γ'⃗` (the existential
    lifetimes are invariant binders of `T_d.ctorBinders n`). -/
theorem TypeDecl.fieldTypes_subtype_exists_equiv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCallable D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    {γs γs' : List (Option Lifetime)} (hlenγ : γs.length = γs'.length)
    (hγ : ∀ j (hj : j < γs.length), LftEq Γ γs[j] (γs'[j]'(hlenγ ▸ hj)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hmem := TypeDecl.ctor_mem hn
  have hwf : WfVariance D .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ hmem _ (List.getElem_mem hk)
  -- the existential binders are fresh invariant binders of `T_d.ctorBinders n`
  have hwf' : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).fields[k]'hk) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _) hwf
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ hmem k hk
  have hnd : ((T_d.ctorBinders n).lifetimes.map LftBinder.name).Nodup := by
    simp only [TypeDecl.ctorBinders, List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨hcons.2.2.2.2.2.1, ?_, ?_⟩
    · simpa [Function.comp_def, TypeDecl.ctorExists] using (hcons.2.2.2.1 _ hmem).1
    · intro a ha b hb hab
      subst hab
      simp only [List.mem_map, Function.comp_apply] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact (hcons.2.2.2.1 _ hmem).2 _ hb (by simpa [TypeDecl.boundLifetimes] using ha)
  have hpad : ∀ i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)[i]?).getD none =
        (αs[i]?).getD none := by
    intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hpad' : ∀ i, i < T_d.lifetimes.length →
      ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs')[i]?).getD none =
        (αs'[i]?).getD none := by
    intro i hi
    rw [List.getElem?_append_left (by simpa using hi)]
    simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hi]
  have hbridge := TypeDecl.lftArg_bridge (T_d := T_d.ctorBinders n) (Γ := Γ) hnd
    (αs := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs)
    (αs' := T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs')
    (by simp [hlenγ]) (fun i hi => ?_)
  · exact (hwf'.substDecl (hcall.field hmem (List.getElem_mem hk)) hshape hbridge
      (TypeDecl.tyArg_bridge hcons.2.2.2.2.2.2.1 hlenτ hτ)
      (show SubstWfOkC D (T_d.ctorBinders n) Δ τs τs' from
        SubstWfOkC.of_positional ⟨hok.decls, hok.len, hok.len', hok.args, hok.args',
          hok.shape, hok.closed, hok.closed'⟩ hargs hargs' hcons.2.2.2.2.2.2.1) hwff
      (Value.WellFormed.arityOk hwff)
      (hcons.2.1 _ hmem _ (List.getElem_mem hk))).out_cov.of_empty_alpha
  · have hi' : i < (T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs').length := by
      simpa [← hlenγ] using hi
    by_cases hiL : i < T_d.lifetimes.length
    case pos =>
      have h1 := hpad i hiL
      have h2 := hpad' i hiL
      rw [List.getElem?_eq_getElem hi, Option.getD_some] at h1
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at h2
      rw [h1, h2]
      have hv : (T_d.ctorBinders n).lftVariance i = T_d.lftVariance i := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders,
          List.getElem?_append_left hiL]
      rw [hv]
      by_cases hlt : i < αs.length
      case pos =>
        rw [List.getElem?_eq_getElem hlt,
          List.getElem?_eq_getElem (show i < αs'.length by omega)]
        exact hα i hlt
      case neg =>
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (show αs'.length ≤ i by omega)]
        exact LftComp.refl_self
    case neg =>
      have hv : (T_d.ctorBinders n).lftVariance i = .invariant := by
        simp only [TypeDecl.lftVariance, TypeDecl.ctorBinders]
        rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_map]
        cases (T_d.ctorExists n)[i - T_d.lifetimes.length]? with
        | none => rfl
        | some γ => rfl
      rw [hv, List.getElem_append_right (by simpa using hiL),
        List.getElem_append_right (by simpa using hiL)]
      simp only [List.length_mapIdx]
      exact hγ _ (by simp at hi; omega)

/-- `TypeDecl.fieldTypes_subtype` with the existential lifetimes of the constructor
    instantiated with the same `γ⃗` on both sides. -/
theorem TypeDecl.fieldTypes_subtype_exists {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCallable D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (γs : List (Option Lifetime))
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  TypeDecl.fieldTypes_subtype_exists_equiv hcons hvar hctors hcall rfl
    (fun _ _ => ⟨.refl rfl, .refl rfl⟩) hok hlenα hα hlenτ hτ hargs hargs'

end BorrowCheck.BC
