module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A declared input's finite instantiation agrees with the chosen substitution,
    without changing the caller context or the actual value. -/
theorem input_hasType_subst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {k : Nat} {x : String} {τ : BC.Ty} {v : Value}
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hlenτ : τs.length = f_d.typeVars.length)
    (hargsWF : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hget : f_d.inputs[k]? = some (x, τ))
    (ht : HasType D Δ Γ ∅ v (τ.substFunDecl f_d αs τs)) :
    HasType D Δ Γ ∅ v (τ.subst σ) := by
  obtain ⟨hLE, hw₁, hw₂⟩ := subst_layoutEquivalent_substFunDecl_of_signature hD hwf hσlft hσty
    hlenτ hargsWF (List.mem_append_left _ (List.mem_map.mpr
      ⟨(x, τ), List.mem_of_getElem? hget, rfl⟩))
  exact BC.SubtypeM.trans ht (hLE.subtypeRecCS hD .regular Δ.toBC Γ ∅ hw₁.closed hw₂.closed hw₁.toL
    hw₂.toL).2

end BorrowCheck.LLBCA.Call

end
