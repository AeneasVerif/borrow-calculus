/-
  Conditional simplification preserves the simulation invariant
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic): environment reads are
  transported along the path translation `Value.trProjs`.
-/
module

public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Inversion of simplified values -/

theorem Value.expand_eq_mutLoan {s : SymbolicId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : y.expandFn s c = .mutLoan vis ℓ α₀ α τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Ty.expandFn s c) := by
  cases y with
  | mutLoan vis' ℓ' α₀' α' f ts =>
      simp only [Value.expandFn, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutLoan {s : SymbolicId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : y.expandFn s c = .cyclicMutLoan vis ℓ Α_c α τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ Α_c α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Ty.expandFn s c) := by
  cases y with
  | cyclicMutLoan vis' ℓ' Α_c' α' f ts =>
      simp only [Value.expandFn, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_mutBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : y.expandFn s c = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p_00 τ_p₀ v₀, y = .mutBorrow ℓ α₀ α τ_p_00 τ_p₀ v₀ ∧
      τ_p_0 = τ_p_00.expandFn s c ∧ τ_p = τ_p₀.expandFn s c ∧
      v_c = v₀.expandFn s c := by
  cases y with
  | mutBorrow ℓ' α₀' α' p₀ p w =>
      simp only [Value.expandFn, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p₀, p, w, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    {v_c : Value}
    (h : y.expandFn s c = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀_0 τ_p₀ τ_c₀_0 τ_c₀ v₀,
      y = .cyclicMutBorrow ℓ Α_c β τ_p₀_0 τ_p₀ τ_c₀_0 τ_c₀ v₀ ∧
      τ_p_0 = τ_p₀_0.expandFn s c ∧ τ_p = τ_p₀.expandFn s c ∧
      τ_c_0 = τ_c₀_0.expandFn s c ∧ τ_c = τ_c₀.expandFn s c ∧ v_c = v₀.expandFn s c := by
  cases y with
  | cyclicMutBorrow ℓ' Α_c' β' τ'_p_0 p τ'_c_0 q w =>
      simp only [Value.expandFn, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ'_p_0, p, τ'_c_0, q, w, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resLoan {s : SymbolicId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty}
    (h : y.expandFn s c = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ v₀ τ_f₀ τs₀, y = .resLoan res ℓ α₀ α τ_p₀ v₀ vis β₀ β τ_f₀ τs₀ ∧
      τ_p = τ_p₀.expandFn s c ∧ v_c = v₀.expandFn s c ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Ty.expandFn s c) := by
  cases y with
  | resLoan res' ℓ' α₀' α' p w vis' β₀' β' f ts =>
      simp only [Value.expandFn, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, w, f, ts, rfl, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty}
    (h : y.expandFn s c = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ τs₀ τ_f_00 τ_f₀, y = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f_00 τ_f₀ ∧
      τ_p = τ_p₀.expandFn s c ∧ τs = τs₀.map (BC.Ty.expandFn s c) ∧
      τ_f_0 = τ_f_00.expandFn s c ∧ τ_f = τ_f₀.expandFn s c := by
  cases y with
  | resBorrow res' ℓ' α₀' α' p ts β₀' β' f₀ f =>
      simp only [Value.expandFn, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, ts, f₀, f, rfl, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResLoan {s : SymbolicId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c : Value}
    (h : y.expandFn s c = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀ v₀, y = .cyclicResLoan vis ℓ Α_c β₀ β τ_f₀ τs₀ v₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Ty.expandFn s c) ∧ v_c = v₀.expandFn s c := by
  cases y with
  | cyclicResLoan vis' ℓ' Α_c' β₀' β' f ts w =>
      simp only [Value.expandFn, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, w, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (h : y.expandFn s c = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f_00 τ_f₀ τ_p₀ τs₀, y = .cyclicResBorrow ℓ Α_c β₀ β τ_f_00 τ_f₀ τ_p₀ τs₀ ∧
      τ_f_0 = τ_f_00.expandFn s c ∧ τ_f = τ_f₀.expandFn s c ∧
      τ_p = τ_p₀.expandFn s c ∧ τs = τs₀.map (BC.Ty.expandFn s c) := by
  cases y with
  | cyclicResBorrow ℓ' Α_c' β₀' β' f₀ f p ts =>
      simp only [Value.expandFn, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f₀, f, p, ts, rfl, rfl, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime}
    {τ : BC.Ty}
    (h : y.expandFn s c = .shrBorrow ℓ α₀ τ₀ α τ)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ₀' τ', y = .shrBorrow ℓ α₀ τ₀' α τ' ∧ τ₀ = τ₀'.expandFn s c ∧ τ = τ'.expandFn s c := by
  cases y with
  | shrBorrow ℓ' α₀' τ₀' α' τ' =>
      simp only [Value.expandFn, Value.shrBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ₀', τ', rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrLoan {s : SymbolicId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : y.expandFn s c = .shrLoan vis ℓ α v)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .shrLoan vis ℓ α v₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | shrLoan vis' ℓ' α' w =>
      simp only [Value.expandFn, Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_lit {s : SymbolicId} {c : Bool} {y : Value}
    {q : Option (SymbolicId × Bool)} {lv : Literal}
    (h : y.expandFn s c = .lit q lv)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    y = .lit q lv := by
  cases y with
  | lit q' lv' =>
      simpa only [Value.expandFn] using h
  | var | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_ifThenElse {s : SymbolicId} {c : Bool} {y : Value}
    {s' : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (h : y.expandFn s c = .ifThenElse s' b v τ_i_0 τ)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀ τ₀_i_0 τ₀, y = .ifThenElse s' b v₀ τ₀_i_0 τ₀ ∧ s ≠ s' ∧ v = v₀.expandFn s c ∧
      τ_i_0 = τ₀_i_0.expandFn s c ∧ τ = τ₀.expandFn s c := by
  cases y with
  | ifThenElse s'' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s'' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w', τ'_i_0, τ', rfl, hs, rfl, rfl, rfl⟩
  | lit | fnPtr =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | var =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt | variants =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h


/-! ### Environment reads -/

/-- Translate an environment path along the simplification. -/
def Env.trPath (s : SymbolicId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => Value.trProjs s v π.projs
    | none => π.projs⟩

theorem Env.lookup_expand (s : SymbolicId) (c : Bool) (Ω : Env) (i : Nat) :
    (Ω.expandFn s c).lookup i = (Ω.lookup i).map (Value.expandFn s c) := by
  simp only [Env.lookup, Env.expand_bindings, List.getElem?_map, Option.map_map]
  rfl

theorem EnvRead.expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {π : Path} {y : Value}
    (h : EnvRead Ω π y) :
    EnvRead (Ω.expandFn s c) (Env.trPath s Ω π) (y.expandFn s c) := by
  cases h with
  | @base root hl hr =>
      refine .base (v₀ := root.expandFn s c) ?_ ?_
      · simp only [Env.trPath, Env.lookup_expand, hl, Option.map_some]
      · simp only [Env.trPath, hl]
        exact hr.expandFn

theorem EnvRead.of_expand {s : SymbolicId} {c : Bool} {Ω : Env} {π : Path} {x : Value}
    (h : EnvRead (Ω.expandFn s c) π x) :
    ∃ π' y, EnvRead Ω π' y ∧ x = y.expandFn s c ∧
      (∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) ∧ Env.trPath s Ω π' = π := by
  cases h with
  | @base root hl hr =>
      rw [Env.lookup_expand] at hl
      obtain ⟨root₀, hl₀, rfl⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨P', y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
      refine ⟨⟨π.pos, P'⟩, y, .base hl₀ hry, hx, hy, ?_⟩
      simp only [Env.trPath, hl₀, htr]

theorem Env.trPath_append {s : SymbolicId} {Ω : Env} {π : Path} {y : Value}
    (h : EnvRead Ω π y) (Q : PathElems) :
    Env.trPath s Ω (π ++ Q) = Env.trPath s Ω π ++ Value.trProjs s y Q := by
  cases h with
  | @base root hl hr =>
      have h₁ : (π ++ Q).pos = π.pos := rfl
      have h₂ : (π ++ Q).projs = π.projs ++ Q := rfl
      simp only [Env.trPath, h₁, h₂, hl]
      rw [Value.trProjs_append hr Q]
      rfl

theorem Env.trPath_pos (s : SymbolicId) (Ω : Env) (π : Path) : (Env.trPath s Ω π).pos = π.pos :=
  rfl

theorem Env.GuardsAgree.read {s : SymbolicId} {c : Bool} {Ω : Env} (h : Ω.GuardsAgree s c)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : v.GuardsAgree s c := by
  intro P b w τ_i_0 τ hite
  cases hr with
  | base hl hr₀ => exact h (π := ⟨π.pos, π.projs ++ P⟩) (.base hl (hr₀.append hite))

private theorem Path.append_nil' (π : Path) : π ++ ([] : PathElems) = π := by
  cases π with
  | mk pos projs =>
      change (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
      rw [List.append_nil]

private theorem EnvRead.step {Ω : Env} {π : Path} {v w : Value} {e : PathElem}
    (hr : EnvRead Ω π v) (hc : v.childAt e = some w) : EnvRead Ω (π ++ [e]) w := by
  cases hr with
  | base hl hr₀ =>
      exact .base hl (hr₀.append (Read.cons_iff.mpr ⟨w, hc, .base rfl rfl⟩))

private theorem Env.trPath_step {s : SymbolicId} {Ω : Env} {π : Path} {v w : Value} {e : PathElem}
    (hr : EnvRead Ω π v) (hv : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ) (hc : v.childAt e = some w) :
    Env.trPath s Ω (π ++ [e]) = Env.trPath s Ω π ++ [e] := by
  rw [Env.trPath_append hr, Value.trProjs_cons_of_ne hv hc]
  rfl

/-- **Place evaluation is transported along the simplification.** -/
theorem PlaceEval.expandFn {s : SymbolicId} {c : Bool} {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k w π') (hr : EnvRead Ω π v) :
    PlaceEval Γ (Ω.expandFn s c) (Env.trPath s Ω π) (v.expandFn s c) P k
      (w.expandFn s c) (Env.trPath s Ω π') := by
  induction h with
  | base hP hw =>
      subst hP; subst hw
      exact .base rfl rfl
  | ifThenElse hv hin ih =>
      subst hv
      rename_i π₀ π₁ u w₀ s' b τ_i_0 τ P₀ k₀
      have hr' := hr.step (e := .ifThenElse) rfl
      have hih := ih hr'
      by_cases hs : s = s'
      · subst s'
        rw [Env.trPath_append hr, Value.trProjs_cons_guard] at hih
        simp only [Value.expandFn, ↓reduceIte]
        simp only [Value.trProjs] at hih
        rwa [Path.append_nil'] at hih
      · have hne : ∀ b' u' τ'_i_0 τ', Value.ifThenElse s' b u τ_i_0 τ ≠ .ifThenElse s b' u' τ'_i_0 τ' :=
          fun b' u' τ'_i_0 τ' he => hs (Value.ifThenElse.inj he).1.symm
        rw [Env.trPath_step hr hne rfl] at hih
        simp only [Value.expandFn, hs, ↓reduceIte]
        exact .ifThenElse rfl hih
  | derefBox hv hP hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefBox rfl rfl hih
  | derefMutBorrow hv hP hk hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefMutBorrow rfl rfl hk hih
  | derefMutBorrowDerefCapa hv hP hk hle hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefMutBorrowDerefCapa rfl rfl hk hle hih
  | derefShrBorrow hv hl hk hin ih =>
      subst hv
      have hl' := hl.step (e := .loan) rfl
      have hih := ih hl'
      rw [Env.trPath_step hl (fun _ _ _ _ he => by cases he) rfl] at hih
      have hlx := hl.expandFn (s := s) (c := c)
      simp only [Value.expandFn] at hlx ⊢
      exact .derefShrBorrow rfl hlx hk hih
  | enterSharedLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterSharedLoan rfl hk hih
  | enterVirtualMutLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterVirtualMutLoan rfl hk hih
  | enterFakeMutLoan hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterFakeMutLoan rfl hih
  | cyclicMutLoan hv hb hin ih =>
      subst hv
      have hih := ih (hb.step (e := .cycle) rfl)
      rw [Env.trPath_step hb (fun _ _ _ _ he => by cases he) rfl] at hih
      have hbx := hb.expandFn (s := s) (c := c)
      simp only [Value.expandFn] at hbx ⊢
      exact .cyclicMutLoan rfl hbx hih
  | enterVirtualBottom hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterVirtualBottom rfl hih
  | enterDeadMutBorrow hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterDeadMutBorrow rfl hih
  | enterDeadShrBorrow hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterDeadShrBorrow rfl hih
  | enterActivatedResBorrow hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterActivatedResBorrow rfl hih
  | cyclicResBorrow hv hP hk hl hin ih =>
      subst hv; subst hP
      have hih := ih (hl.step (e := .loan) rfl)
      rw [Env.trPath_step hl (fun _ _ _ _ he => by cases he) rfl] at hih
      have hlx := hl.expandFn (s := s) (c := c)
      simp only [Value.expandFn] at hlx ⊢
      exact .cyclicResBorrow rfl rfl hk hlx hih
  | enterReservedLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterReservedLoan rfl hk hih
  | enterActivatedResLoan hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterActivatedResLoan rfl hih
  | fieldTuple hv hget hP hin ih =>
      subst hv; subst hP
      rename_i π₀ π₁ v_i w₀ vs i Q k₀
      have hc : (Value.tuple vs).childAt (.field i) = some v_i := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih
  | fieldAdt hv hget hP hin ih =>
      subst hv; subst hP
      rename_i π₀ π₁ υ_f w₀ T n cons αs τs υs f Q k₀
      have hc : (Value.adt T n cons αs τs υs).childAt (.field f) = some υ_f := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldAdt rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih
  | fieldVariants hv hget hP hin ih =>
      subst hv; subst hP
      rename_i π₀ π₁ υ_f w₀ T n τs υs V f Q k₀
      have hc : (Value.variants T n τs υs V).childAt (.field f) = some υ_f := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldVariants rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih

/-! ### Identifiers -/

theorem Value.loanId_expand {s : SymbolicId} {c : Bool} {y : Value}
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) : (y.expandFn s c).loanId = y.loanId := by
  have key : ∀ ℓ, (y.expandFn s c).loanId = some ℓ ↔ y.loanId = some ℓ := by
    intro ℓ
    constructor
    · intro h
      rcases Value.loanId_eq_some_iff.mp h with
        ⟨vis, α₀, α, τ_f, τs, he⟩ | ⟨vis, Α_c, α, τ_f, τs, he⟩ | ⟨vis, α, w, he⟩ |
        ⟨res, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, he⟩ |
        ⟨vis, Α_c, β₀, β, τ_f, τs, v_c, he⟩
      · obtain ⟨_, _, rfl, -, -⟩ := Value.expand_eq_mutLoan he hy
        rfl
      · obtain ⟨_, _, rfl, -, -⟩ := Value.expand_eq_cyclicMutLoan he hy
        rfl
      · obtain ⟨_, rfl, -⟩ := Value.expand_eq_shrLoan he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_resLoan he hy
        rfl
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_cyclicResLoan he hy
        rfl
    · intro h
      rcases Value.loanId_eq_some_iff.mp h with
        ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, Α_c, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
        ⟨res, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl⟩ |
        ⟨vis, Α_c, β₀, β, τ_f, τs, v_c, rfl⟩
      · simp only [Value.expandFn, Value.loanId]
      · simp only [Value.expandFn, Value.loanId]
      · simp only [Value.expandFn, Value.loanId]
      · simp only [Value.expandFn, Value.loanId]
      · simp only [Value.expandFn, Value.loanId]
  cases h : y.loanId with
  | none =>
      cases h' : (y.expandFn s c).loanId with
      | none => rfl
      | some ℓ => rw [(key ℓ).mp h'] at h; cases h
  | some ℓ => exact (key ℓ).mpr h

theorem Value.mutBorrowId_expand {s : SymbolicId} {c : Bool} {y : Value}
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    (y.expandFn s c).mutBorrowId = y.mutBorrowId := by
  have key : ∀ ℓ, (y.expandFn s c).mutBorrowId = some ℓ ↔ y.mutBorrowId = some ℓ := by
    intro ℓ
    constructor
    · intro h
      rcases Value.mutBorrowId_eq_some_iff.mp h with
        ⟨α₀, α, τ_p₀, τ_p, w, he⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, he⟩ |
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f₀, τ_f, he⟩ | ⟨Α_c, β₀, β, τ_f₀, τ_f, τ_p, τs, he⟩
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_mutBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, _, rfl, -, -, -, -, -⟩ := Value.expand_eq_cyclicMutBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_cyclicResBorrow he hy
        rfl
    · intro h
      rcases Value.mutBorrowId_eq_some_iff.mp h with
        ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f₀, τ_f, rfl⟩ | ⟨Α_c, β₀, β, τ_f₀, τ_f, τ_p, τs, rfl⟩
      · simp only [Value.expandFn, Value.mutBorrowId]
      · simp only [Value.expandFn, Value.mutBorrowId]
      · simp only [Value.expandFn, Value.mutBorrowId]
      · simp only [Value.expandFn, Value.mutBorrowId]
  cases h : y.mutBorrowId with
  | none =>
      cases h' : (y.expandFn s c).mutBorrowId with
      | none => rfl
      | some ℓ => rw [(key ℓ).mp h'] at h; cases h
  | some ℓ => exact (key ℓ).mpr h

/-! ### Environment well-formedness -/

/-- **Simplification preserves environment well-formedness** when every conditional
    guarded by `s` selects `c`. -/
theorem Value.expand_eq_box {s : SymbolicId} {c : Bool} {y v : Value}
    (h : y.expandFn s c = .box v) (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .box v₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | box w =>
      simp only [Value.expandFn, Value.box.injEq] at h
      exact ⟨w, rfl, h.symm⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_bot {s : SymbolicId} {c : Bool} {y v : Value} {τ : BC.Ty}
    (h : y.expandFn s c = .bot (some v) τ)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .bot (some v₀) τ ∧ v = v₀.expandFn s c := by
  cases y with
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, Value.bot.injEq, reduceCtorEq, false_and] at h
      | some u =>
          simp only [Value.expandFn, Value.bot.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨u, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_deadMutBorrowSome {s : SymbolicId} {c : Bool} {y v : Value}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (h : y.expandFn s c = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v))
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ p₀ p c₀ q v₀, y = .deadMutBorrow α p₀ p c₀ q (some v₀) ∧ v = v₀.expandFn s c := by
  cases y with
  | deadMutBorrow α' p₀ p c₀ q ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, Value.deadMutBorrow.injEq, reduceCtorEq, and_false] at h
      | some u =>
          simp only [Value.expandFn, Value.deadMutBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, -, -, -, rfl⟩ := h
          exact ⟨_, _, _, _, u, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_deadShrBorrowSome {s : SymbolicId} {c : Bool} {y v : Value}
    {α : Option Lifetime} {τ₀ τ : BC.Ty}
    (h : y.expandFn s c = .deadShrBorrow α τ₀ τ (some v))
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ t₀ t v₀, y = .deadShrBorrow α t₀ t (some v₀) ∧ v = v₀.expandFn s c := by
  cases y with
  | deadShrBorrow α' t₀ t ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, Value.deadShrBorrow.injEq, reduceCtorEq, and_false] at h
      | some u =>
          simp only [Value.expandFn, Value.deadShrBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, -, rfl⟩ := h
          exact ⟨_, _, u, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadMutBorrow α' p₀ p c₀ q ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_virtualMutLoan {s : SymbolicId} {c : Bool} {y v : Value}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : y.expandFn s c = .virtualMutLoan α₀ α v τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀ τ_f₀ τs₀, y = .virtualMutLoan α₀ α v₀ τ_f₀ τs₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | virtualMutLoan α₀' α' w f ts =>
      simp only [Value.expandFn, Value.virtualMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      exact ⟨w, f, ts, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_fakeMutLoan {s : SymbolicId} {c : Bool} {y v : Value}
    {α : Option Lifetime}
    (h : y.expandFn s c = .fakeMutLoan α v)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .fakeMutLoan α v₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | fakeMutLoan α' w =>
      simp only [Value.expandFn, Value.fakeMutLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_activatedResBorrow {s : SymbolicId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    (h : y.expandFn s c = .activatedResBorrow α τ_p β τ_f v)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ τ_f₀ v₀, y = .activatedResBorrow α τ_p₀ β τ_f₀ v₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | activatedResBorrow α' p' β' f' w =>
      simp only [Value.expandFn, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, -, rfl⟩ := h
      exact ⟨p', f', w, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_activatedResLoan {s : SymbolicId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    (h : y.expandFn s c = .activatedResLoan α τ_p τ_c β τ_f v)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ τ_c₀ τ_f₀ v₀, y = .activatedResLoan α τ_p₀ τ_c₀ β τ_f₀ v₀ ∧
      v = v₀.expandFn s c := by
  cases y with
  | activatedResLoan α' p' q' β' f' w =>
      simp only [Value.expandFn, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, rfl⟩ := h
      exact ⟨p', q', f', w, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_tuple {s : SymbolicId} {c : Bool} {y : Value} {vs : List Value}
    (h : y.expandFn s c = .tuple vs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ vs₀, y = .tuple vs₀ ∧ vs = vs₀.map (Value.expandFn s c) := by
  cases y with
  | tuple ws =>
      simp only [Value.expandFn, Value.tuple.injEq] at h
      exact ⟨ws, rfl, h.symm⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_adt {s : SymbolicId} {c : Bool} {y : Value} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Ty}
    {vs : List Value}
    (h : y.expandFn s c = .adt T n cons αs? τs vs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τs₀ vs₀, y = .adt T n cons αs? τs₀ vs₀ ∧ vs = vs₀.map (Value.expandFn s c) := by
  cases y with
  | adt T' n' cons' αs' τs' ws =>
      simp only [Value.expandFn, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl⟩ := h
      exact ⟨τs', ws, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_variants {s : SymbolicId} {c : Bool} {y : Value} {T : String}
    {n : Nat} {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    (h : y.expandFn s c = .variants T n τs vs V)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ vs₀ V₀, y = .variants T n τs vs₀ V₀ ∧ vs = vs₀.map (Value.expandFn s c) := by
  cases y with
  | variants T' n' τs' ws V' =>
      simp only [Value.expandFn, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨ws, V', rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' ow' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

/-- Place evaluation from a value can first step through the conditionals guarded
    by `s` at its root. -/
theorem PlaceEval.stripGuard_lift {Γ : LftCtx} {Ω : Env} (s : SymbolicId) (y : Value) :
    ∀ π : Path, ∃ π₁ : Path, ∀ {P : Projs} {k : Capa} {w : Value} {πe : Path},
      PlaceEval Γ Ω π₁ (y.stripGuard s) P k w πe → PlaceEval Γ Ω π y P k w πe := by
  induction y using Value.stripGuard.induct s with
  | case1 b' w τ_i_0 τ ih =>
      intro π
      obtain ⟨π₁, hl⟩ := ih (π ++ [PathElem.ifThenElse])
      refine ⟨π₁, fun hp => .ifThenElse rfl (hl ?_)⟩
      simpa only [Value.stripGuard, ↓reduceIte] using hp
  | case2 s' b' w τ_i_0 τ hs =>
      intro π
      refine ⟨π, fun hp => ?_⟩
      simpa only [Value.stripGuard, hs, ↓reduceIte] using hp
  | case3 v hv =>
      intro π
      have hstrip : v.stripGuard s = v := by
        rw [Value.stripGuard.eq_def]
        split
        · rename_i s' b' w τ_i_0 τ
          exact absurd rfl (hv s' b' w τ_i_0 τ)
        · rfl
      refine ⟨π, fun hp => ?_⟩
      rwa [hstrip] at hp

/-- **Place evaluation is pulled back along the simplification**: a walk of
    `Ω.expandFn s c` from a simplified value comes from a walk of `Ω` that
    re-enters the conditionals guarded by `s`, ending at an unguarded value. -/
theorem PlaceEval.of_expand {s : SymbolicId} {c : Bool} {Γ : LftCtx} {Ω : Env}
    {π' πe : Path} {x w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Ω.expandFn s c) π' x P k w' πe) :
    ∀ {π : Path} {y : Value}, x = y.expandFn s c →
      ∃ w πe₀, PlaceEval Γ Ω π y P k w πe₀ ∧ w' = w.expandFn s c ∧
        ∀ b u τ_i_0 τ, w ≠ .ifThenElse s b u τ_i_0 τ := by
  induction h with
  | base hP hw =>
      intro π y hx
      subst hP hw
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      refine ⟨y.stripGuard s, π₁, hl (.base rfl rfl), ?_, Value.stripGuard_ne s y⟩
      rw [hx, Value.expand_stripGuard]
  | ifThenElse hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, τ₀_i_0, τ₀, hy₀, -, rfl, -, -⟩ :=
        Value.expand_eq_ifThenElse hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.ifThenElse]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .ifThenElse rfl hp), hw, hng⟩
  | derefBox hv hP hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, hy₀, rfl⟩ := Value.expand_eq_box hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.deref]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .derefBox rfl rfl hp), hw, hng⟩
  | derefMutBorrow hv hP hk hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p_00, τ_p₀, v₀, hy₀, -, -, rfl⟩ :=
        Value.expand_eq_mutBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.deref]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .derefMutBorrow rfl rfl hk hp), hw, hng⟩
  | derefMutBorrowDerefCapa hv hP hk hle hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p_00, τ_p₀, v₀, hy₀, -, -, rfl⟩ :=
        Value.expand_eq_mutBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.deref]) rfl
      exact ⟨w, πe₀,
        hl (by rw [hy₀]; exact .derefMutBorrowDerefCapa rfl rfl hk hle hp), hw, hng⟩
  | derefShrBorrow hv hr hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ₀', τ', hy₀, -, -⟩ :=
        Value.expand_eq_shrBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨ρ, z, hrz, hz, hzg, -⟩ := EnvRead.of_expand hr
      obtain ⟨vl₀, rfl, rfl⟩ := Value.expand_eq_shrLoan hz.symm hzg
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := ρ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .derefShrBorrow rfl hrz hk hp), hw, hng⟩
  | enterSharedLoan hv hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, hy₀, rfl⟩ := Value.expand_eq_shrLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterSharedLoan rfl hk hp), hw, hng⟩
  | enterVirtualMutLoan hv hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, τ_f₀, τs₀, hy₀, rfl⟩ :=
        Value.expand_eq_virtualMutLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterVirtualMutLoan rfl hk hp), hw, hng⟩
  | enterFakeMutLoan hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, hy₀, rfl⟩ := Value.expand_eq_fakeMutLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterFakeMutLoan rfl hp), hw, hng⟩
  | cyclicMutLoan hv hb hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_f₀, τs₀, hy₀, -, -⟩ :=
        Value.expand_eq_cyclicMutLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨ρ, z, hrz, hz, hzg, -⟩ := EnvRead.of_expand hb
      obtain ⟨_, τ_p₀, _, τ_c₀, v₀, rfl, -, -, -, -, rfl⟩ := Value.expand_eq_cyclicMutBorrow hz.symm hzg
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := ρ ++ [PathElem.cycle]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .cyclicMutLoan rfl hrz hp), hw, hng⟩
  | enterVirtualBottom hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, hy₀, rfl⟩ := Value.expand_eq_bot hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.bot]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterVirtualBottom rfl hp), hw, hng⟩
  | enterDeadMutBorrow hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨_, _, _, _, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_deadMutBorrowSome hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.bot]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterDeadMutBorrow rfl hp), hw, hng⟩
  | enterDeadShrBorrow hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨_, _, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_deadShrBorrowSome hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.bot]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterDeadShrBorrow rfl hp), hw, hng⟩
  | enterActivatedResBorrow hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p₀, τ_f₀, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_activatedResBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterActivatedResBorrow rfl hp), hw, hng⟩
  | cyclicResBorrow hv hP hk hlr hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_f_00, τ_f₀, τ_p₀, τs₀, hy₀, -, -, -, -⟩ :=
        Value.expand_eq_cyclicResBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨ρ, z, hrz, hz, hzg, -⟩ := EnvRead.of_expand hlr
      obtain ⟨τ_f₁, τs₁, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicResLoan hz.symm hzg
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := ρ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .cyclicResBorrow rfl rfl hk hrz hp), hw, hng⟩
  | enterReservedLoan hv hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p₀, v₀, τ_f₀, τs₀, hy₀, -, rfl, -, -⟩ :=
        Value.expand_eq_resLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterReservedLoan rfl hk hp), hw, hng⟩
  | enterActivatedResLoan hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p₀, τ_c₀, τ_f₀, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_activatedResLoan hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterActivatedResLoan rfl hp), hw, hng⟩
  | fieldTuple hv hget hP hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨vs₀, hy₀, rfl⟩ := Value.expand_eq_tuple hx.symm (Value.stripGuard_ne s y)
      rw [List.getElem?_map] at hget
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hget
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.field _]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .fieldTuple rfl hu rfl hp), hw, hng⟩
  | fieldAdt hv hget hP hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τs₀, vs₀, hy₀, rfl⟩ := Value.expand_eq_adt hx.symm (Value.stripGuard_ne s y)
      rw [List.getElem?_map] at hget
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hget
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.field _]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .fieldAdt rfl hu rfl hp), hw, hng⟩
  | fieldVariants hv hget hP hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨vs₀, V₀, hy₀, rfl⟩ := Value.expand_eq_variants hx.symm (Value.stripGuard_ne s y)
      rw [List.getElem?_map] at hget
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hget
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.field _]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .fieldVariants rfl hu rfl hp), hw, hng⟩

theorem Env.WellFormed.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead) {Γv : LftCtx}
    (hal : Env.AllValidLifetimes Γv Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.WellFormed D Δ Γ (Ω.expandFn s c) allowDead := by
  have hD := hwf.declsWf
  have hvr := fun {π : Path} {v : Value} (h : EnvRead Ω π v) => hal.read h
  have hsym : ∀ {name : String} {τ : BC.Ty}, Δ.types name = some τ → τ.symbolicIds = ∅ :=
    fun h => hwf.tyVarsWf.symbolicIds h
  have hrd := fun {π : Path} {v : Value} (h : EnvRead Ω π v) =>
    Env.wellFormed_read_at hwf.bindingsWf h
  refine ⟨hD, hwf.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.WellFormed.expandFn hD hsym s c (hwf.bindingsWf q hq) (hal q hq) (hg.mem hq)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_mutLoan hx.symm hy
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hrb, hrel⟩ := hwf.mlToMb hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwb
    have hvb := hvr hrb
    have hvl := hvr hry
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_b, α_b₀, α_b, τ_p_0.expandFn s c, τ_p.expandFn s c,
      v_cur.expandFn s c, ?_, hrel.1,
      hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed⟩
    simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p_00, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := hwf.mbToMl hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    have hvb := hvr hry
    have hvl := hvr hrl
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_l, vis, α_l₀, α_l, τ_f.expandFn s c,
      τs.map (BC.Ty.expandFn s c), ?_, hrel.1,
      hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, hty⟩ := hwf.cmlToCmb hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_b, β, τ_p_0.expandFn s c, τ_p.expandFn s c, τ_c_0.expandFn s c,
      τ_c.expandFn s c, v_c.expandFn s c, ?_, ?_⟩
    · simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · have hvb := hvr hrb
      have hvl := hvr hry
      simp only [Value.AllValidLifetimes] at hvb hvl
      exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hrb) (e := .cycle) rfl) hty
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwf.cmbToCml hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_l, vis, α, τ_f.expandFn s c,
      τs.map (BC.Ty.expandFn s c), ?_, ?_⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · have hvb := hvr hry
      have hvl := hvr hrl
      simp only [Value.AllValidLifetimes] at hvb hvl
      exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hry) (e := .cycle) rfl) hty
  · intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, v₀, τ_f₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_resLoan hx.symm hy
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hrb, hp, hf⟩ :=
      hwf.rlToRb hry
    have hwl := hrd hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwl hwb
    have hvl := hvr hry
    have hvb := hvr hrb
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_b, res_b, α_b, β_b, τ_p_b.expandFn s c,
      τ_f_b_0.expandFn s c, τ_f_b.expandFn s c, τ_s_b.map (BC.Ty.expandFn s c), ?_,
      hp.expandRec hD s c hwl.2.2.2.2.2.2.2.2.2.1.toL hwl.2.2.2.2.2.2.2.2.2.1.closed,
      hf.expandRec hD s c hwb.2.2.2.2.2.2.2.2.1.toL hwb.2.2.2.2.2.2.2.2.1.closed⟩
    simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
  · intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, τ_f_00, τ_f₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_resBorrow hx.symm hy
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ := hwf.rbToRl hry
    have hwl := hrd hrl
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwl hwb
    have hvl := hvr hrl
    have hvb := hvr hry
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_l, res, vis, α_l, β_l, τ_p_l.expandFn s c,
      τ_f_l.expandFn s c, τ_s_l.map (BC.Ty.expandFn s c), v_c.expandFn s c, ?_,
      hp.expandRec hD s c hwl.2.2.2.2.2.2.2.2.2.1.toL hwl.2.2.2.2.2.2.2.2.2.1.closed,
      hf.expandRec hD s c hwb.2.2.2.2.2.2.2.2.1.toL hwb.2.2.2.2.2.2.2.2.1.closed⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
  · intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, hty, hf⟩ := hwf.crlToCrb hry
    have hwl := hrd hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwl hwb
    have hvl := hvr hry
    have hvb := hvr hrb
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_b, β_b, τ_f_b_0.expandFn s c, τ_f_b.expandFn s c, τ_p.expandFn s c,
      τ_s_b.map (BC.Ty.expandFn s c), ?_, ?_,
      hf.expandRec hD s c hwb.2.2.2.2.2.1.toL hwb.2.2.2.2.2.1.closed⟩
    · simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · exact HasType.expandFn hD s c (hwl.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hry) (e := .loan) rfl) hty
  · intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f_00, τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicResBorrow hx.symm hy
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, hty, hf⟩ := hwf.crbToCrl hry
    have hwl := hrd hrl
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwl hwb
    have hvl := hvr hrl
    have hvb := hvr hry
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_l, vis, β_l, τ_f_l.expandFn s c,
      τ_s_l.map (BC.Ty.expandFn s c), v_c.expandFn s c, ?_, ?_,
      hf.expandRec hD s c hwb.2.2.2.2.2.1.toL hwb.2.2.2.2.2.1.closed⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · exact HasType.expandFn hD s c (hwl.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hrl) (e := .loan) rfl) hty
  · intro π π' ℓ v v' hr hr' hl hl'
    obtain ⟨π₀, y, hry, rfl, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', rfl, hy', rfl⟩ := EnvRead.of_expand hr'
    rw [Value.loanId_expand hy] at hl
    rw [Value.loanId_expand hy'] at hl'
    rw [hwf.loanUnique hry hry' hl hl']
  · intro π π' ℓ v v' hr hr' hl hl'
    obtain ⟨π₀, y, hry, rfl, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', rfl, hy', rfl⟩ := EnvRead.of_expand hr'
    rw [Value.mutBorrowId_expand hy] at hl
    rw [Value.mutBorrowId_expand hy'] at hl'
    rw [hwf.borrowUnique hry hry' hl hl']
  · intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ₀', τ', rfl, rfl, rfl⟩ := Value.expand_eq_shrBorrow hx.symm hy
    obtain ⟨π_l, vis, β, v_l, hrl, hle, hvt⟩ := hwf.sbToSl hry
    have hwsb := hrd hry
    simp only [Value.WellFormed] at hwsb
    have hstart : EnvRead Ω (π_l ++ [PathElem.loan]) v_l := hrl.step rfl
    refine ⟨Env.trPath s Ω π_l, vis, β, v_l.expandFn s c, ?_, hle, ?_⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · have hvb := hvr hry
      simp only [Value.AllValidLifetimes] at hvb
      exact hvt.expandFn hD hsym s c (hrd hstart) hwsb.2.2.1.toL (hvr hstart)
        (hg.read hstart)
  · intro π π' s' vis vis' v_lit v'_lit hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    rw [Value.expand_eq_lit hx.symm hy] at hry
    rw [Value.expand_eq_lit hx'.symm hy'] at hry'
    exact hwf.symbolicAgreement hry hry'
  · intro π π' s' v_lit vis b v τ_i_0 τ hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    rw [Value.expand_eq_lit hx.symm hy] at hry
    obtain ⟨v₀, τ₀_i_0, τ₀, rfl, -, -, -, -⟩ := Value.expand_eq_ifThenElse hx'.symm hy'
    exact hwf.symbolicConditionalAgreement hry hry'
  · intro π π' s' b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    obtain ⟨v₀, τ₀_i_0, τ₀, rfl, -, -, -, -⟩ := Value.expand_eq_ifThenElse hx.symm hy
    obtain ⟨v₀', τ₀'_i_0, τ₀', rfl, -, -, -, -⟩ := Value.expand_eq_ifThenElse hx'.symm hy'
    exact hwf.conditionalAgreement hry hry'

theorem Value.trProjs_derefCount (s : SymbolicId) :
    ∀ (v : Value) (P : PathElems),
      PathElems.derefCount (Value.trProjs s v P) = PathElems.derefCount P
  | _, [] => rfl
  | v, e :: P => by
      have ih : ∀ w, ((Value.trProjs s w P).map PathElem.derefCount).sum =
          (P.map PathElem.derefCount).sum :=
        fun w => Value.trProjs_derefCount s w P
      by_cases hg : v.isGuard s && e == .ifThenElse
      · have he : e = .ifThenElse := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hg
          exact hg.2
        subst he
        cases hc : v.childAt .ifThenElse with
        | none =>
            simp only [Value.trProjs, hc, hg, ↓reduceIte, PathElems.derefCount, List.map_cons,
              List.sum_cons, PathElem.derefCount, Nat.zero_add]
        | some w =>
            simp only [Value.trProjs, hc, hg, ↓reduceIte, PathElems.derefCount, List.map_cons,
              List.sum_cons, PathElem.derefCount, Nat.zero_add]
            exact ih w
      · cases hc : v.childAt e with
        | none =>
            simp only [Value.trProjs, hc, hg, Bool.false_eq_true, ↓reduceIte]
        | some w =>
            simp only [Value.trProjs, hc, hg, Bool.false_eq_true, ↓reduceIte,
              PathElems.derefCount, List.map_cons, List.sum_cons, ih w]

private theorem toBorrowCurrent_eq_some_iff {v v_c : Value} {ℓ : LoanId} :
    v.toBorrowCurrent = some (ℓ, v_c) ↔
      (∃ α₀ α τ_p₀ τ_p, v = .mutBorrow ℓ α₀ α τ_p₀ τ_p v_c) ∨
      (∃ Α_c β τ_p_0 τ_p τ_c_0 τ_c, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∨
      (∃ res α₀ α p vis β₀ β f ts, v = .resLoan res ℓ α₀ α p v_c vis β₀ β f ts) ∨
      (∃ vis Α_c β₀ β f ts, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts v_c) := by
  cases v with
  | mutBorrow | cyclicMutBorrow => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, eq_comm]
  | resLoan | cyclicResLoan => simp [Value.toBorrowCurrent, eq_comm]
  | lit | fnPtr | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | variants | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse =>
      simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow]

private theorem toMutOrCyclicLoan_eq_some_iff {v : Value} {ℓ : LoanId} :
    v.toMutOrCyclicLoan = some ℓ ↔
      (∃ vis α₀ α τ_f τs, v = .mutLoan vis ℓ α₀ α τ_f τs) ∨
      (∃ vis Α_c α τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∨
      (∃ res α₀ α p v_c vis β₀ β f ts, v = .resLoan res ℓ α₀ α p v_c vis β₀ β f ts) ∨
      (∃ vis Α_c β₀ β f ts v_c, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts v_c) := by
  cases v with
  | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan =>
      simp [Value.toMutOrCyclicLoan, eq_comm]
  | lit | fnPtr | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | variants | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse =>
      simp [Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_of_expand {s : SymbolicId} {c : Bool} {y v : Value}
    {ℓ : LoanId} (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ)
    (h : (y.expandFn s c).toBorrowCurrent = some (ℓ, v)) :
    ∃ v₀, y.toBorrowCurrent = some (ℓ, v₀) ∧ v = v₀.expandFn s c := by
  rcases toBorrowCurrent_eq_some_iff.mp h with
    ⟨α₀, α, τ_p₀, τ_p, he⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, he⟩ | ⟨res, α₀, α, p, vis, β₀, β, f, ts, he⟩ |
    ⟨vis, Α_c, β₀, β, f, ts, he⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_mutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, _, _, v₀, rfl, -, -, -, -, rfl⟩ := Value.expand_eq_cyclicMutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, v₀, _, _, rfl, -, rfl, -, -⟩ := Value.expand_eq_resLoan he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicResLoan he hy
    exact ⟨v₀, rfl, rfl⟩

theorem Value.toMutOrCyclicLoan_of_expand {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ)
    (h : (y.expandFn s c).toMutOrCyclicLoan = some ℓ) :
    y.toMutOrCyclicLoan = some ℓ := by
  rcases toMutOrCyclicLoan_eq_some_iff.mp h with
    ⟨vis, α₀, α, τ_f, τs, he⟩ | ⟨vis, Α_c, α, τ_f, τs, he⟩ |
    ⟨res, α₀, α, p, v_c, vis, β₀, β, f, ts, he⟩ | ⟨vis, Α_c, β₀, β, f, ts, v_c, he⟩
  · obtain ⟨_, _, rfl, -, -⟩ := Value.expand_eq_mutLoan he hy
    rfl
  · obtain ⟨_, _, rfl, -, -⟩ := Value.expand_eq_cyclicMutLoan he hy
    rfl
  · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_resLoan he hy
    rfl
  · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_cyclicResLoan he hy
    rfl

/-- Every simplified dependency edge is an original edge of the same weight. -/
theorem DirectBorrowDep.of_expand {s : SymbolicId} {c : Bool} {Ω : Env}
    {ℓ ℓ' : LoanId} {n : Nat} (h : DirectBorrowDep (Ω.expandFn s c) ℓ ℓ' n) :
    DirectBorrowDep Ω ℓ ℓ' n := by
  cases h with
  | borrow hr hb hrd hid hn =>
      obtain ⟨π₀, y, hry, rfl, hy, -⟩ := EnvRead.of_expand hr
      obtain ⟨v₀, hb₀, rfl⟩ := Value.toBorrowCurrent_of_expand hy hb
      obtain ⟨P', y', hry', rfl, hy', htr⟩ := Read.of_expand_tr hrd
      rw [Value.mutBorrowId_expand hy'] at hid
      refine .borrow hry hb₀ hry' hid ?_
      rw [hn, ← htr, Value.trProjs_derefCount]
  | loan hr hb hrd hid hn =>
      obtain ⟨π₀, y, hry, rfl, hy, -⟩ := EnvRead.of_expand hr
      obtain ⟨v₀, hb₀, rfl⟩ := Value.toBorrowCurrent_of_expand hy hb
      obtain ⟨P', y', hry', rfl, hy', htr⟩ := Read.of_expand_tr hrd
      refine .loan hry hb₀ hry' (Value.toMutOrCyclicLoan_of_expand hy' hid) ?_
      rw [hn, ← htr, Value.trProjs_derefCount]

theorem BorrowDep.of_expand {s : SymbolicId} {c : Bool} {Ω : Env}
    {ℓ ℓ' : LoanId} {n : Nat} (h : BorrowDep (Ω.expandFn s c) ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction h with
  | single h => exact .single h.of_expand
  | trans hn _ _ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.BorrowDepAcyclic.expandFn {Ω : Env} (h : Ω.BorrowDepAcyclic) (s : SymbolicId)
    (c : Bool) : (Ω.expandFn s c).BorrowDepAcyclic :=
  fun hd => h hd.of_expand

private theorem trPath_prefix {s : SymbolicId} {Ω : Env} {π_b π_l : Path} {y : Value}
    {e : PathElem} {w : Value} (hrb : EnvRead Ω π_b y)
    (hy : ∀ b u τ_i_0 τ, y ≠ .ifThenElse s b u τ_i_0 τ) (hc : y.childAt e = some w)
    (hp : Path.IsPrefix (π_b ++ [e]) π_l) :
    Path.IsPrefix (Env.trPath s Ω π_b ++ [e]) (Env.trPath s Ω π_l) := by
  obtain ⟨hpos, R, hR⟩ := hp
  have hl : π_l = π_b ++ (e :: R) := by
    cases π_l with
    | mk pos projs =>
        change π_b.pos = pos at hpos
        change (π_b.projs ++ [e]) ++ R = projs at hR
        subst hpos
        subst hR
        change (⟨π_b.pos, π_b.projs ++ [e] ++ R⟩ : Path) = ⟨π_b.pos, π_b.projs ++ e :: R⟩
        simp only [List.append_assoc, List.cons_append, List.nil_append]
  subst hl
  rw [Env.trPath_append hrb, Value.trProjs_cons_of_ne hy hc]
  refine ⟨rfl, Value.trProjs s w R, ?_⟩
  change ((Env.trPath s Ω π_b).projs ++ [e]) ++ Value.trProjs s w R =
    (Env.trPath s Ω π_b).projs ++ e :: Value.trProjs s w R
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem Env.ClosedCycles.expandFn {Ω : Env} (h : Ω.ClosedCycles) (s : SymbolicId) (c : Bool) :
    (Ω.expandFn s c).ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, hp⟩ := h.1 hry
    refine ⟨Env.trPath s Ω π_b, β, τ_p_0.expandFn s c, τ_p.expandFn s c, τ_c_0.expandFn s c,
      τ_c.expandFn s c, v_c.expandFn s c, ?_, trPath_prefix hrb (fun _ _ _ _ he => by cases he) rfl hp⟩
    simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
  · intro π_b ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f_00, τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicResBorrow hx.symm hy
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hrl, hp⟩ := h.2 hry
    refine ⟨Env.trPath s Ω π_l, vis, β, τ_f.expandFn s c, τs'.map (BC.Ty.expandFn s c),
      v_c.expandFn s c, ?_, trPath_prefix hrl (fun _ _ _ _ he => by cases he) rfl hp⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)

/-- **Simplification preserves the full simulation invariant** when every
    conditional guarded by `s` selects `c`. -/
theorem Env.SimInvariant.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.SimInvariant D Δ Γ [] (Ω.expandFn s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwal.declsWf
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    refine ⟨hwal.toWellFormed.expandFn hwal.allLive hg, ?_⟩
    intro p hp
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.AllValidLifetimes.expandFn s c q.2 (hwal.allLive q hq)
  · intro b v hp hb
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hinv.core.anonDroppable hq hb).expandFn hD s c
      ((hwal.bindingsWf q hq).weak hD) (hwal.allLive q hq) (hg.mem hq)
  · intro p hp
    rw [Env.expand_outFrames, Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := hinv.core.outerFrozen q hq
    unfold Value.FrozenLifetimes at hq' ⊢
    rw [Value.eraseHidden_expand, Value.eraseCyclicSets_expand]
    exact Value.AllValidLifetimes.expandFn s c _ hq'
  · have h := hinv.closedCycles
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expandFn s c
  · have h : (Env.consAnonList [] Ω).BorrowDepAcyclic := hinv.borrowDepAcyclic
    rw [Env.consAnonList_nil] at h ⊢
    unfold Env.BorrowDepAcyclic
    intro ℓ n hd
    exact h hd.of_expand

end BorrowCheck.LLBCA

end
