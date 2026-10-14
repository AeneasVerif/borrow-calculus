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
    (Γ : BC.LftCtx) (τ : BC.Value) {A : List Nat} :
    (τ.substSymbols ρ).AllValidLifetimes Γ A ↔ τ.AllValidLifetimes Γ A := by
  revert A
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ A : List Nat,
      (τ.substSymbols ρ).AllValidLifetimes Γ A ↔ τ.AllValidLifetimes Γ A)
    (motive_2 := fun τs => ∀ A : List Nat,
      BC.Values.AllValidLifetimes Γ (τs.map (BC.Value.substSymbols ρ)) A ↔
        BC.Values.AllValidLifetimes Γ τs A)
    (t := τ)
  case lit => intro l A; simp only [BC.Value.substSymbols]
  case var => intro a A; simp only [BC.Value.substSymbols]
  case tuple =>
    intro vs ih A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih A
  case mutBorrow =>
    intro α p c ihp ihc A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc]
  case shrBorrow =>
    intro α v ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case mutLoan =>
    intro α v ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case shrLoan =>
    intro α v ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihp, ihc, ihf]
  case box =>
    intro v ih A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ih A
  case adt =>
    intro T αs vs ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ih]
  case cons =>
    intro T n ts vs iht ihv A
    simpa only [BC.Value.substSymbols, BC.Value.AllValidLifetimes] using ihv A
  case bot => intro v ih A; simp only [BC.Value.substSymbols]
  case fnPtr =>
    intro n C τs τ ihs ih A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihs, ih]
  case symbolic =>
    intro s l A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes]
  case ifThenElse =>
    intro s v w ihv ihw A
    simp only [BC.Value.substSymbols, BC.Value.AllValidLifetimes, ihv, ihw]
  case nil => intro A; rfl
  case cons =>
    intro v vs ih ihs A
    simp only [List.map_cons, BC.Values.AllValidLifetimes, ih, ihs]

end BorrowCheck.LLBCA
