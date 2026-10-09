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
  apply BC.Value.rec
    (motive_1 := fun τ =>
      (τ.substSymbols ρ).AllValidLifetimes Γ ↔ τ.AllValidLifetimes Γ)
    (motive_2 := fun τs =>
      BC.Values.AllValidLifetimes Γ (τs.map (BC.Value.substSymbols ρ)) ↔
        BC.Values.AllValidLifetimes Γ τs)
    (t := τ)
  case lit => intro l; simp only [BC.Value.substSymbols]
  case var => intro a; simp only [BC.Value.substSymbols]
  case tuple =>
    intro vs ih
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc]
  case shrBorrow =>
    intro α v ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case mutLoan =>
    intro α v ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case shrLoan =>
    intro α v ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc, ihf]
  case box =>
    intro v ih
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih
  case adt =>
    intro T αs vs ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case cons =>
    intro T n ts vs iht ihv
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ihv
  case bot => intro v ih; simp only [BC.Value.substSymbols]
  case fnPtr =>
    intro τs τ ihs ih
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihs, ih]
  case symbolic =>
    intro s l
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes]
  case ifThenElse =>
    intro s v w ihv ihw
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihv, ihw]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih, ihs]

end BorrowCheck.LLBCA
