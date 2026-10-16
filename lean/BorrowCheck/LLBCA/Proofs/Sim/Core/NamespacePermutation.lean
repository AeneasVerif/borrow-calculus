module

public import BorrowCheck.LLBCA.Proofs.Symbols
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Extend a namespace on the finite physical support that a caller must retain. -/
theorem exists_namespace_permutation {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν) (S : Finset SymbolId) :
    ∃ η : Equiv.Perm SymbolId, ∀ s ∈ S, η s = ν s := by
  classical
  obtain ⟨η, hη⟩ := Equiv.Perm.exists_extending_pair
    (fun s : {s // s ∈ S} => (s : SymbolId))
    (fun s : {s // s ∈ S} => ν s)
    Subtype.val_injective (hinj.comp Subtype.val_injective)
  exact ⟨η, fun s hs => hη ⟨s, hs⟩⟩

theorem substSymbols_perm_symm (η : Equiv.Perm SymbolId) (τ : BC.Value) :
    (τ.substSymbols η.symm).substSymbols η = τ := by
  rw [BC.Value.substSymbols_comp]
  have h : (η : SymbolId → SymbolId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Value.substSymbols_id]

theorem env_substSymbols_perm_symm (η : Equiv.Perm SymbolId) (Ω : BC.Env) :
    (Ω.substSymbols η.symm).substSymbols η = Ω := by
  rw [BC.Env.substSymbols_comp]
  have h : (η : SymbolId → SymbolId) ∘ η.symm = id :=
    funext η.apply_symm_apply
  rw [h, BC.Env.substSymbols_id]

theorem toBCWithSymbols_perm_pullback (η : Equiv.Perm SymbolId) (Ω : Env) :
    (Ω.toBCWithSymbols η).substSymbols η.symm = Ω.toBC := by
  rw [Env.toBCWithSymbols, BC.Env.substSymbols_comp]
  have h : (η.symm : SymbolId → SymbolId) ∘ η = id :=
    funext η.symm_apply_apply
  rw [h, BC.Env.substSymbols_id]

theorem allValidLifetimes_substSymbols (ρ : SymbolId → SymbolId)
    (Γ : BC.LftCtx) (τ : BC.Value) :
    (τ.substSymbols ρ).AllValidLifetimes Γ ↔ τ.AllValidLifetimes Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

end BorrowCheck.LLBCA
