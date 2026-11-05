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

theorem SubtypeMV.toShape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h : SubtypeMV D Δ Γ m p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.toShape
  | contravariant h => exact h.toShape.symm
  | invariant h _ => exact h.toShape

theorem TypeDecl.fieldTypes_subtype {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D) (hcall : T_d.WfCall D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j .regular) (T_d.tyVarVariance j) τs[j] τs'[j])
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ)
    {γs : List (Option Lifetime)} :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs γs).length),
      Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k]
        ((T_d.fieldTypes n αs' τs' γs)[k]'(by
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
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).types[k]'hk) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _)
      (hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))
  have hwff : ((T_d.ctor n).types[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors.types (TypeDecl.ctor_mem hn) k hk
  exact (hwf.substDecl (hcall.field (TypeDecl.ctor_mem hn) (List.getElem_mem hk)) hshape
    (TypeDecl.lftArg_bridge_ctorBinders hcons hn hlenα hα γs)
    (TypeDecl.tyArg_bridge (T_d := T_d) hcons.typeVars_nodup hlenτ hτ)
    ((SubstWfOkC.of_positional hok hargs hargs' hcons.typeVars_nodup).ctorBinders n) hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov.of_empty_alpha

end BorrowCheck.BC

end
