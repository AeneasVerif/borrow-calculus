module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Signature
public import BorrowCheck.LLBCA.Proofs.HasType

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A declared input's finite instantiation agrees with the chosen substitution,
    without changing the caller context or the actual value. -/
theorem input_hasType_subst {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {k : Nat} {x : String} {τ : BC.Value} {v : Value}
    (hwf : f_d.WellFormed D)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α →
      αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      τs[j]? = some (σ.applyTy a))
    (hget : f_d.inputs[k]? = some (x, τ))
    (ht : HasType D Δ Γ ∅ v (τ.substFunDecl f_d αs τs)) :
    HasType D Δ Γ ∅ v (τ.subst σ) := by
  rw [subst_eq_substFunDecl_of_signature hwf hσlft hσty
    (List.mem_append_left _ (List.mem_map.mpr
      ⟨(x, τ), List.mem_of_getElem? hget, rfl⟩))]
  exact ht

end BorrowCheck.LLBCA.Call

end
