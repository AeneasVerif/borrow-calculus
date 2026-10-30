module

public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.ExtFieldForgettable
import all BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

/-!
# Endable witnesses of the instantiated field types of a constructor with existential lifetimes

`TypeDecl.fieldTypes_endable_equivWF` (EndableSubst.lean) gives an endable, source-live witness
for each instantiated field type of a non-pending endable ADT, for constructors without
existential lifetimes. Here the existential lifetimes are instantiated by optional lifetimes
`γ?⃗`, one per existential lifetime, that are live in the source context and not dead in the
target context: the declared fields are forgettable in `Γ_n` (`TypeDecl.ctorLftCtx`), where the
existential lifetimes are live and unconstrained, and the instantiation is `Value.substDecl` at
the binders `T_d.ctorBinders n` of the constructor.

Proof-only. -/

namespace BorrowCheck.BC

open private Forgettable.substDecl_endable_equiv from BorrowCheck.BC.Proofs.EndableSubst

/-- Completing lifetime arguments of the declared arity is the identity. -/
private theorem TypeDecl.lftArgs_pad_eq {T_d : TypeDecl} {αs : List (Option Lifetime)}
    (hlenα : T_d.lifetimes.length = αs.length) :
    T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) = αs := by
  refine List.ext_getElem (by simp [hlenα]) fun i h₁ h₂ => ?_
  simp [List.getElem?_eq_getElem h₂]

/-- **A field of a non-pending endable ADT has an equivalent endable, source-live witness**, for
    any constructor, when its existential lifetimes are instantiated by lifetimes live in `Γ₀`
    and not dead in `Γ`: the counterpart of `TypeDecl.fieldTypes_endable_equivWF` for
    constructors with existential lifetimes. -/
theorem TypeDecl.fieldTypes_endable_equivWF_exists {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ₀ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length)
    (hnot : ¬ AdtLftPending Γ αs)
    (hsel : ∀ j (hj : j < τs.length), T_d.forget[j]? = some true → Value.Endable D Δ Γ τs[j])
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ₀ α)
    (hτs : Values.AllValidLifetimes Γ₀ τs)
    (n : Nat) {γs : List (Option Lifetime)}
    (hlenγ : γs.length = (T_d.ctorExists n).length)
    (hγlive : ∀ γ ∈ γs, LftLiveOpt Γ₀ γ) (hγdead : ∀ γ ∈ γs, ¬ LftDead Γ γ)
    {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs γs) :
    ∃ τ', EquivType D Δ Γ τ τ' ∧
      τ'.Endable D Δ Γ ∧ τ'.AllValidLifetimes Γ₀ := by
  have hc := hD.consistent hd
  simp only [TypeDecl.fieldTypes] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp only [TypeDecl.ctor, List.getElem?_eq_none (Nat.le_of_not_lt hn),
      Option.getD_none] at hf
    simp at hf
  have hctor := TypeDecl.ctor_mem hn
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hc) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.2.1.1 n hn f hf
  rw [TypeDecl.lftArgs_pad_eq hlenα]
  have hlenB : (T_d.ctorBinders n).lifetimes.length = (αs ++ γs).length := by
    simp [TypeDecl.ctorBinders, hlenα, hlenγ, TypeDecl.ctorExists]
  apply Forgettable.substDecl_endable_equiv (T_d := T_d.ctorBinders n) hD
    (fun α hα => (List.mem_append.mp hα).elim (hαs α) (hγlive α)) hτs
    (fun a ha => Value.Endable.tyArg hc.2.2.2.2.2.2.1 hlenτ hsel ha)
    hdecl (hD.ctor_wellFormed hd n hf)
  · intro a ha hdead
    have hb : a ∈ (T_d.ctorBinders n).boundLifetimes := by
      rw [TypeDecl.boundLifetimes_ctorBinders]
      exact ha
    rcases List.mem_append.mp (TypeDecl.lftArg_mem hb hlenB) with hmem | hmem
    case inl =>
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      exact hnot ⟨i, hi, heq ▸ hdead⟩
    case inr => exact hγdead _ hmem hdead
  · exact Value.allLive_of_lifetimes f (TypeDecl.ctor_fields_LC hD hd n hf)
      (fun a ha => (hc.1 _ hctor f hf).1 (f.lifetimes_subset_allLifetimes ha))
  · exact hc.2.1 _ hctor f hf

end BorrowCheck.BC

end
