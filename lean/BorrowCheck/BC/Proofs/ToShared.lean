/-
  BorrowCheck.BC.Proofs.ToShared — consequences of the bridge from subtyping
  to shared subtyping (`BC.Proofs.SubtypeToShared`).

  `TypeDecl.fieldTypes_subtype` feeds the shared bridge to
  `TypeDecl.tyArg_bridgeShared`.
-/
module

public import BorrowCheck.BC.Proofs.SharedTransitivity
public import BorrowCheck.BC.Proofs.SubtypeToShared

@[expose] public section

namespace BorrowCheck.BC

/-- Subtyping implies shared subtyping, read from the *target*. -/
private theorem Subtype.toShared_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    SharedSubtype D Δ Γ v₀ v₁ :=
  h.toSharedRec hD (((h.wellFormedLayout_iff hD).mpr h₁.toLayout).toL)
    ((h.closed_iff hD).mpr (h₁.closed v₁))

theorem TypeDecl.fieldTypes_subtype {D : DeclCtx} [CoreRD D] {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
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
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDecl hwff.toCS.outermostCS hshape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    (TypeDecl.tyArg_bridge hcons.2.2.2.2.1 hlenτ hτ)
    (TypeDecl.tyArg_bridgeShared hcons.2.2.2.2.1 hlenτ (fun j hj =>
      (hτ j hj).toSharedRec hok.decls (hok.args _ (List.getElem_mem hj))
        (hok.closed _ (List.getElem_mem hj))))
    rfl (SubstWfOkC.of_positional hcons.2.2.2.2.1 hok hlenτ hcall hargs hargs') hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov.of_empty_alpha

end BorrowCheck.BC

end
