module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.BC.Proofs.HR.TrivEq

@[expose] public section

namespace BorrowCheck.LLBCA.Call


private theorem killOptFree_dead {Γ Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftDead Γ α) : BC.LftDead Ξ (FrozenForget.killOptFree Γ α) := by
  simp only [FrozenForget.killOptFree, if_pos h]
  exact .empty

private theorem caller_lifetime_morphism {Γ Ξ : BC.LftCtx}
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer)) :
    FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Ξ := by
  refine ⟨by simp only [FrozenForget.killOptFree, ite_self], ?_, ?_⟩
  · intro α β h
    induction h with
    | refl he => exact .refl (congrArg _ he)
    | @assum α β hc =>
        have hends := Γ.liveValid ⟨α, β⟩ hc
        have hfix : ∀ x, x ∈ Γ.live → FrozenForget.killOptFree Γ (some x) = some x :=
          fun x hx => if_neg (fun hd => by cases hd with | mem h => exact h hx)
        rw [hfix α hends.1, hfix β hends.2]
        exact horder ⟨α, β⟩ hc
    | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (killOptFree_dead hd)
  · intro α h
    exact killOptFree_dead h

/-- Transport of a caller subtyping obligation whose lifetimes are all valid
    to a context related by a kill morphism. -/
private theorem subtype_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {a b : BC.Value} (hs : BC.Subtype D Δ Γ ∅ a b)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hla : a.AllValidLifetimes Γ) (hlb : b.AllValidLifetimes Γ) :
    BC.Subtype D Δ Γ_f ∅ a b := by
  /- Through `killOutside`, which is the identity on these valid types. -/
  have hwa' : (a.killOutside Γ).WellFormed D Δ := by
    rw [BC.Value.killOutside_eq_of_valid hla]
    exact hwa
  have hwb' : (b.killOutside Γ).WellFormed D Δ := by
    rw [BC.Value.killOutside_eq_of_valid hlb]
    exact hwb
  have hs' := FrozenForget.subtype_morphism hD hs _ hm hwa hwb hwa' hwb'
    (BC.KillRel.killOutside Γ a) (BC.KillRel.killOutside Γ b)
  rw [Finset.image_empty, BC.Value.killOutside_eq_of_valid hla,
    BC.Value.killOutside_eq_of_valid hlb] at hs'
  exact hs'

/-- `subtype_transport` for forgettability. -/
private theorem forgettable_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {inside : Bool} {τ : BC.Value} (hf : BC.Forgettable D Δ Γ ∅ inside τ)
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ) :
    BC.Forgettable D Δ Γ_f ∅ inside τ := by
  have hw' : (τ.killOutside Γ).WellFormed D Δ := by
    rw [BC.Value.killOutside_eq_of_valid hl]
    exact hw
  have hf' := FrozenForget.forgettable_morphism hD hf _ hm hw hw' (BC.KillRel.killOutside Γ τ)
  rw [Finset.image_empty, BC.Value.killOutside_eq_of_valid hl] at hf'
  exact hf'

theorem type_argument_forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {τ : BC.Value} {inside : Bool} (hD : D.WellFormed)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer))
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ)
    (hf : BC.Forgettable D Δ Γ ∅ inside τ) :
    BC.Forgettable D Δ Ξ ∅ inside τ :=
  forgettable_transport hD (caller_lifetime_morphism horder) hf hw hl

end BorrowCheck.LLBCA.Call

end
