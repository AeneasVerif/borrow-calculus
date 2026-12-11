module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.RuntimePreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.MixedPreparation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Explicit fuel for cyclic jumps before the next program projection.
    Physical transparent children preserve the fuel; consuming a projection
    starts a fresh finite observation. This is data, not the size of a proof. -/
def Value.PreparationFuel (Ω : Env) (fuel : Nat) (v : Value) : Prop :=
  match v with
  | .cyclicMutLoan _ ℓ _ _ _ _ =>
      ∃ next : Fin fuel,
        ∀ {π : Path} {Α_c : BC.LftSet} {β : Option Lifetime} {promise₀ promise current₀ current : BC.Ty}
          {child : Value},
          EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β promise₀ promise current₀ current child) →
          Value.PreparationFuel Ω next.val child
  | .shrLoan _ _ _ child | .fakeMutLoan _ child | .virtualMutLoan _ _ child _ _
  | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child | .activatedResBorrow _ _ _ _ child
  | .deadMutBorrow _ _ _ _ _ (some child) | .deadShrBorrow _ _ _ (some child)
  | .bot (some child) _ => Value.PreparationFuel Ω fuel child
  | _ => True
termination_by (fuel, sizeOf v)
decreasing_by
  all_goals
    simp_wf
    omega

theorem Value.PreparationFuel.child
    {Ω : Env} {fuel : Nat} {v child : Value} {e : PathElem}
    (h : v.PreparationFuel Ω fuel) (he : v.preparationChild = some (e, child)) :
    child.PreparationFuel Ω fuel := by
  unfold Value.preparationChild at he
  split at he
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 =>
      cases he
      rw [Value.PreparationFuel] at h
      exact h
  case h_7 => cases he

theorem Value.PreparationFuel.sharedChild
    {Ω : Env} {fuel : Nat} {v child : Value} {e : PathElem}
    (h : v.PreparationFuel Ω fuel)
    (he : v.sharedPreparationChild = some (e, child)) :
    child.PreparationFuel Ω fuel := by
  unfold Value.sharedPreparationChild at he
  split at he
  case h_1 | h_2 =>
      cases he
      rw [Value.PreparationFuel] at h
      exact h
  case h_3 => exact h.child he

/-- The actual finite evaluation supplies zero-entry fuel. Borrow uniqueness
    makes the bound valid for every matching retained-payload read. -/
theorem PlaceEval.preparationFuel
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx} {Ω : Env} {allow : Bool}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa}
    (hwf : Env.WellFormed D Δ Γ Ω allow)
    (hp : PlaceEval Γp Ω pre v P k out π)
    {T : String} {n : Nat} (ho : out.ConsLeaf T n) :
    ∃ fuel, v.PreparationFuel Ω fuel := by
  induction hp with
  | ifThenElse he hp ih =>
      subst he
      refine ⟨0, ?_⟩
      simp only [Value.PreparationFuel]
  | base hP hout =>
      subst hout
      rcases ho with ⟨cons, αs, τs, values, ηs, ζ, φ, rfl⟩ | ⟨τs, values, V, rfl⟩
      · exact ⟨0, by simp only [Value.PreparationFuel]⟩
      · exact ⟨0, by simp only [Value.PreparationFuel]⟩
  | derefBox he hP hp ih | derefMutBorrow he hP hk hp ih
  | derefPinnedMutBorrow he hP hk hp ih
  | derefMutBorrowDerefCapa he hP hk hle hp ih | derefShrBorrow he hl hk hp ih
  | fieldTuple he hi hP hp ih | fieldAdt he hi hP hp ih | fieldVariants he hi hP hp ih
  | cyclicResBorrow he hP hk hl hp ih =>
      subst he
      refine ⟨0, ?_⟩
      simp only [Value.PreparationFuel]
  | enterReservedLoan he hk hp ih
  | enterSharedLoan he hk hp ih | enterVirtualMutLoan he hk hp ih
  | enterFakeMutLoan he hp ih | enterVirtualBottom he hp ih
  | enterDeadShrBorrow he hp ih | enterDeadMutBorrow he hp ih
  | enterActivatedResLoan he hp ih | enterActivatedResBorrow he hp ih =>
      subst he
      obtain ⟨fuel, hf⟩ := ih ho
      refine ⟨fuel, ?_⟩
      rw [Value.PreparationFuel]
      exact hf
  | cyclicMutLoan he hborrow hp ih =>
      subst he
      obtain ⟨fuel, hf⟩ := ih ho
      refine ⟨fuel + 1, ?_⟩
      rw [Value.PreparationFuel]
      refine ⟨⟨fuel, Nat.lt_succ_self fuel⟩, ?_⟩
      intro π' A β promise₀ promise current₀ current child hborrow'
      have hpath := hwf.borrowUnique hborrow hborrow' rfl rfl
      cases hpath
      cases hborrow.det hborrow'
      exact hf

end BorrowCheck.LLBCA

end
