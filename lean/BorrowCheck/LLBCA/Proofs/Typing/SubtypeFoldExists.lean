/- Subtype-Adt folds of constructor applications at chosen hidden lifetimes. -/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Subtype-Adt `cons → cons` dropping the hidden list (and the pin) of a constructor
    application, the fields unchanged. -/
theorem Subtype.dropList {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {T : String} {n : Nat} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value} :
    Subtype D Δ Γ Α Λ (.adt T n true none τs vs ηs τ_h_0?) (.adt T n true none τs vs [] none) :=
  .adt rfl rfl (by simp) (by simp) (Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩)
    (fun _ h => (h rfl).elim) rfl (fun _ _ => BC.Compat.refl rfl)
    (fun _ _ h => by cases h) (fun _ => rfl) (fun _ h => by cases h.1) rfl
    (fun _ _ => .refl rfl) (fun h => by cases h)

/-- Subtype-Adt `cons → ¬cons` folding a constructor application with an empty hidden list at
    the chosen distinct hidden lifetimes `γ⃗`; the target fields are typed at
    `field_types(T_d, n, α'⃗, τ'⃗, γ⃗)` exactly. -/
private theorem Subtype.foldExistsNil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs τs' : List BC.Value} {αs' : List (Option Lifetime)} {vs vs' : List Value}
    {γs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hT : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hn : n < T_d.constructors.length)
    (hlenτ : τs.length = τs'.length) (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hγ : γs.toFinset ⊆ Γ.hidden) (hnd : γs.Nodup)
    (hlenγ : γs.length = (T_d.ctorExists n).length) (hseal : γs ≠ [] → Γ.sealed = false)
    (hlen : vs.length = vs'.length)
    (hfields : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k])
    (htypes : ∀ k (hk : k < vs'.length)
      (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
      vs'[k].toBC = (T_d.fieldTypes n αs' τs' (γs.map some))[k]) :
    Subtype D Δ Γ Α Λ (.adt T n true none τs vs [] τ_h_0?)
      (.adt T n false (some αs') τs' vs' γs
        (if γs ≠ [] then some (.adt T αs' τs') else none)) := by
  have hstep : Γ.HiddenStep true [] false γs :=
    Or.inr (Or.inl ⟨rfl, rfl, fun h => (h rfl).elim, hγ, hnd, hseal⟩)
  refine .adt rfl rfl (by simp) (by simp) hstep (fun h => by cases h) hlenτ hcompat
    (fun _ _ h => by cases h) (fun h => by cases h) ?_ hlen hfields ?_
  · intro αs'' h
    cases h.1
    simp
  · intro _
    refine ⟨T_d, αs', rfl, hT, hlenα, hn, hlenγ, ?_⟩
    intro τf hτf k hk hk'
    subst hτf
    rw [htypes k hk hk']
    exact BC.Subtype.refl' _

/-- **Fold at chosen hidden lifetimes.** Subtype-Adt folds a constructor application at any
    distinct hidden lifetimes `γ⃗` (one per existential), whatever its hidden list `η⃗`: when
    `η⃗ ≠ []` the fold of Subtype-Adt must keep `η⃗` (`hidden_step`), so the list is first
    dropped (`cons → cons`, Subtype-Trans). The field steps are taken with the source's loans
    reserved, as the second step of Subtype-Trans requires. -/
theorem Subtype.foldExists {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {τs τs' : List BC.Value} {αs' : List (Option Lifetime)} {vs vs' : List Value}
    {ηs γs : List Lifetime} {τ_h_0? : Option BC.Value}
    (hT : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hn : n < T_d.constructors.length)
    (hlenτ : τs.length = τs'.length) (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hγ : γs.toFinset ⊆ Γ.hidden) (hnd : γs.Nodup)
    (hlenγ : γs.length = (T_d.ctorExists n).length) (hseal : γs ≠ [] → Γ.sealed = false)
    (hlen : vs.length = vs'.length)
    (hfields : ∀ k (hk : k < vs.length),
      Subtype D Δ Γ Α
        (((Λ ∪ (Value.tuple vs).loanSet) ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
          (Value.tuple (vs'.take k)).loanSet)
        vs[k] vs'[k])
    (htypes : ∀ k (hk : k < vs'.length)
      (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
      vs'[k].toBC = (T_d.fieldTypes n αs' τs' (γs.map some))[k]) :
    Subtype D Δ Γ Α Λ (.adt T n true none τs vs ηs τ_h_0?)
      (.adt T n false (some αs') τs' vs' γs
        (if γs ≠ [] then some (.adt T αs' τs') else none)) := by
  have hfold := Subtype.foldExistsNil (τ_h_0? := none) hT hlenα hn hlenτ hcompat hγ hnd hlenγ
    hseal hlen hfields htypes
  exact Subtype.trans Subtype.dropList hfold (subset_refl _)

end BorrowCheck.LLBCA

end
