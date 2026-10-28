module

public import BorrowCheck.LLBCA.Proofs.Sim
public import BorrowCheck.Sim.WrapperDefs

@[expose] public section

namespace BorrowCheck.Sim

open LLBCA

/-- Reading into a bottom without a virtual value only reaches the bottom itself. -/
theorem read_botNone {τ : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.bot none τ) P r) : r = .bot none τ := by
  cases P with
  | nil => exact Read.det h (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      simp [Value.childAt] at hc

/-- The only binding of the LLBCα wrapper environment. -/
theorem wrapperLLBCAEnv_lookup {i : Nat} {v : Value}
    (h : wrapperLLBCAEnv.lookup i = some v) : i = 0 ∧ v = .bot none (.lit (.int .u32)) := by
  cases i with
  | zero =>
      simp [wrapperLLBCAEnv, Env.lookup, Env.bindings] at h
      exact ⟨rfl, h.symm⟩
  | succ i =>
      simp [wrapperLLBCAEnv, Env.lookup, Env.bindings] at h

/-- Every read in the LLBCα wrapper environment yields `⊥(u32)`. -/
theorem wrapperLLBCAEnv_read {π : Path} {v : Value}
    (h : EnvRead wrapperLLBCAEnv π v) : v = .bot none (.lit (.int .u32)) := by
  cases h with
  | base hlook hr =>
      obtain ⟨-, rfl⟩ := wrapperLLBCAEnv_lookup hlook
      exact read_botNone hr

/-- The LLBCα wrapper environment is well formed and live. -/
theorem wrapperLLBCAEnv_wellFormedAndLive {D : BC.DeclCtx} (hD : D.WellFormed) :
    Env.WellFormedAndLive D TyVarCtx.empty (LftCtx.ofBC BC.LftCtx.empty) wrapperLLBCAEnv where
  declsWf := hD
  tyVarsWf := TyVarCtx.WellFormed.empty D BC.LftCtx.empty
  bindingsWf := by
    intro p hp
    simp only [wrapperLLBCAEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton] at hp
    subst hp
    exact .lit rfl
  mlToMb := fun h => by cases wrapperLLBCAEnv_read h
  mbToMl := fun h => by cases wrapperLLBCAEnv_read h
  cmlToCmb := fun h => by cases wrapperLLBCAEnv_read h
  cmbToCml := fun h => by cases wrapperLLBCAEnv_read h
  rlToRb := fun h => by cases wrapperLLBCAEnv_read h
  rbToRl := fun h => by cases wrapperLLBCAEnv_read h
  crlToCrb := fun h => by cases wrapperLLBCAEnv_read h
  crbToCrl := fun h => by cases wrapperLLBCAEnv_read h
  cmbContent := fun h => by cases wrapperLLBCAEnv_read h
  crlContent := fun h => by cases wrapperLLBCAEnv_read h
  loanUnique := fun h _ hl _ => by
    rw [wrapperLLBCAEnv_read h] at hl
    simp [Value.loanId] at hl
  borrowUnique := fun h _ hl _ => by
    rw [wrapperLLBCAEnv_read h] at hl
    simp [Value.mutBorrowId] at hl
  sbToSl := fun h => by cases wrapperLLBCAEnv_read h
  symbolicAgreement := fun h => by cases wrapperLLBCAEnv_read h
  symbolicConditionalAgreement := fun h => by cases wrapperLLBCAEnv_read h
  conditionalAgreement := fun h => by cases wrapperLLBCAEnv_read h
  allLive := by
    intro p hp
    simp only [wrapperLLBCAEnv, Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton] at hp
    subst hp
    simp [Value.AllValidLifetimes]

/-- The LLBCα wrapper environment has no cyclic pair. -/
theorem wrapperLLBCAEnv_closedCycles : wrapperLLBCAEnv.ClosedCycles := by
  constructor
  · intro π_l vis ℓ Α_c α τ_f τs h
    cases wrapperLLBCAEnv_read h
  · intro π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs h
    cases wrapperLLBCAEnv_read h

/-- The LLBCα wrapper environment has no direct borrow dependency. -/
theorem wrapperLLBCAEnv_not_directBorrowDep {ℓ ℓ' : LoanId} {n : Nat} :
    ¬ DirectBorrowDep wrapperLLBCAEnv ℓ ℓ' n := by
  intro h
  cases h with
  | borrow hr hb =>
      rw [wrapperLLBCAEnv_read hr] at hb
      simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at hb
  | loan hr hb =>
      rw [wrapperLLBCAEnv_read hr] at hb
      simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow] at hb

/-- The LLBCα wrapper environment has no borrow dependency. -/
theorem wrapperLLBCAEnv_not_borrowDep {ℓ ℓ' : LoanId} {n : Nat} :
    ¬ BorrowDep wrapperLLBCAEnv ℓ ℓ' n := by
  intro h
  induction h with
  | single hd => exact wrapperLLBCAEnv_not_directBorrowDep hd
  | trans _ _ _ ih => exact ih

/-- The LLBCα wrapper environment is borrow-dependency acyclic. -/
theorem wrapperLLBCAEnv_borrowDepAcyclic : wrapperLLBCAEnv.BorrowDepAcyclic :=
  fun h => absurd h wrapperLLBCAEnv_not_borrowDep

end BorrowCheck.Sim

end
