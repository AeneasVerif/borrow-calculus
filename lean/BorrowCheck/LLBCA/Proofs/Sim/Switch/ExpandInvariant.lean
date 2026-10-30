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

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Inversion of simplified values -/

theorem Value.expand_eq_mutLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expandFn s c = .mutLoan vis ℓ α₀ α τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Value.expandFn s c) := by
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expandFn s c = .cyclicMutLoan vis ℓ Α_c α τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ Α_c α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Value.expandFn s c) := by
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_mutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resLoan {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : y.expandFn s c = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ v₀ τ_f₀ τs₀, y = .resLoan res ℓ α₀ α τ_p₀ v₀ vis β₀ β τ_f₀ τs₀ ∧
      τ_p = τ_p₀.expandFn s c ∧ v_c = v₀.expandFn s c ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Value.expandFn s c) := by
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resBorrow {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Value} {τs : List BC.Value}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Value}
    (h : y.expandFn s c = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ τs₀ τ_f_00 τ_f₀, y = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f_00 τ_f₀ ∧
      τ_p = τ_p₀.expandFn s c ∧ τs = τs₀.map (BC.Value.expandFn s c) ∧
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (h : y.expandFn s c = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f₀ τs₀ v₀, y = .cyclicResLoan vis ℓ Α_c β₀ β τ_f₀ τs₀ v₀ ∧ τ_f = τ_f₀.expandFn s c ∧
      τs = τs₀.map (BC.Value.expandFn s c) ∧ v_c = v₀.expandFn s c := by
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : y.expandFn s c = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_f_00 τ_f₀ τ_p₀ τs₀, y = .cyclicResBorrow ℓ Α_c β₀ β τ_f_00 τ_f₀ τ_p₀ τs₀ ∧
      τ_f_0 = τ_f_00.expandFn s c ∧ τ_f = τ_f₀.expandFn s c ∧
      τ_p = τ_p₀.expandFn s c ∧ τs = τs₀.map (BC.Value.expandFn s c) := by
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrLoan {s : SymbolId} {c : Bool} {y : Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_lit {s : SymbolId} {c : Bool} {y : Value}
    {q : Option (SymbolId × Bool)} {lv : Literal}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_ifThenElse {s : SymbolId} {c : Bool} {y : Value}
    {s' : SymbolId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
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
  | ghost =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | box =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h


/-! ### Environment reads -/

/-- Translate an environment path along the simplification. -/
def Env.trPath (s : SymbolId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => Value.trProjs s v π.projs
    | none => π.projs⟩

theorem Env.lookup_expand (s : SymbolId) (c : Bool) (Ω : Env) (i : Nat) :
    (Ω.expandFn s c).lookup i = (Ω.lookup i).map (Value.expandFn s c) := by
  simp only [Env.lookup, Env.expand_bindings, List.getElem?_map, Option.map_map]
  rfl

theorem EnvRead.expandFn {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {y : Value}
    (h : EnvRead Ω π y) :
    EnvRead (Ω.expandFn s c) (Env.trPath s Ω π) (y.expandFn s c) := by
  cases h with
  | @base root hl hr =>
      refine .base (v₀ := root.expandFn s c) ?_ ?_
      · simp only [Env.trPath, Env.lookup_expand, hl, Option.map_some]
      · simp only [Env.trPath, hl]
        exact hr.expandFn

theorem EnvRead.of_expand {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {x : Value}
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

theorem Env.trPath_append {s : SymbolId} {Ω : Env} {π : Path} {y : Value}
    (h : EnvRead Ω π y) (Q : PathElems) :
    Env.trPath s Ω (π ++ Q) = Env.trPath s Ω π ++ Value.trProjs s y Q := by
  cases h with
  | @base root hl hr =>
      have h₁ : (π ++ Q).pos = π.pos := rfl
      have h₂ : (π ++ Q).projs = π.projs ++ Q := rfl
      simp only [Env.trPath, h₁, h₂, hl]
      rw [Value.trProjs_append hr Q]
      rfl

theorem Env.trPath_pos (s : SymbolId) (Ω : Env) (π : Path) : (Env.trPath s Ω π).pos = π.pos :=
  rfl

theorem Env.GuardsAgree.read {s : SymbolId} {c : Bool} {Ω : Env} (h : Ω.GuardsAgree s c)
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

private theorem Env.trPath_step {s : SymbolId} {Ω : Env} {π : Path} {v w : Value} {e : PathElem}
    (hr : EnvRead Ω π v) (hv : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ) (hc : v.childAt e = some w) :
    Env.trPath s Ω (π ++ [e]) = Env.trPath s Ω π ++ [e] := by
  rw [Env.trPath_append hr, Value.trProjs_cons_of_ne hv hc]
  rfl

/-- **Place evaluation is transported along the simplification.** -/
theorem PlaceEval.expandFn {s : SymbolId} {c : Bool} {Γ : LftCtx} {Ω : Env}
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
  | enterGhost hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterGhost rfl hih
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
      rename_i π₀ π₁ υ_f w₀ T n cons αs τs υs ηs f Q k₀
      have hc : (Value.adt T n cons αs τs υs ηs).childAt (.field f) = some υ_f := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldAdt rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih

/-- **Outer shared-loan walks are transported along the simplification**, with the same sets:
    the selected conditionals are skipped. -/
theorem OuterSharedLoans.expandFn {s : SymbolId} {c : Bool} {Γ : LftCtx} {Ω : Env}
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') (hr : EnvRead Ω π v) :
    OuterSharedLoans Γ (Ω.expandFn s c) Α (Env.trPath s Ω π) (v.expandFn s c) P Α'
      (Env.trPath s Ω π') := by
  induction h with
  | base hP =>
      exact .base hP
  | @ifThenElse Α₀ Α₁ π₀ π₁ source u s' b τ_i_0 τ P₀ hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .ifThenElse) rfl)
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
  | derefBox hv hP _ ih =>
      subst hv
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefBox rfl hP hih
  | derefMutBorrow hv hP _ ih =>
      subst hv
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefMutBorrow rfl hP hih
  | enterSharedLoan hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterSharedLoan rfl hih
  | enterVirtualMutLoan hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterVirtualMutLoan rfl hih
  | enterFakeMutLoan hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterFakeMutLoan rfl hih
  | cyclicMutLoan hv hb _ ih =>
      subst hv
      have hih := ih (hb.step (e := .cycle) rfl)
      rw [Env.trPath_step hb (fun _ _ _ _ he => by cases he) rfl] at hih
      have hbx := hb.expandFn (s := s) (c := c)
      simp only [Value.expandFn] at hbx ⊢
      exact .cyclicMutLoan rfl hbx hih
  | cyclicResBorrow hv hP hl _ ih =>
      subst hv
      have hih := ih (hl.step (e := .loan) rfl)
      rw [Env.trPath_step hl (fun _ _ _ _ he => by cases he) rfl] at hih
      have hlx := hl.expandFn (s := s) (c := c)
      simp only [Value.expandFn] at hlx ⊢
      exact .cyclicResBorrow rfl hP hlx hih
  | enterVirtualBottom hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterVirtualBottom rfl hih
  | enterActivatedResBorrow hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterActivatedResBorrow rfl hih
  | enterResLoan hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterResLoan rfl hih
  | enterActivatedResLoan hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterActivatedResLoan rfl hih
  | enterGhost hv _ ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .enterGhost rfl hih
  | @fieldTuple Α₀ Α₁ π₀ π₁ v₀ v_i vs i P₀ Q hv hget hP _ ih =>
      subst hv
      have hc : (Value.tuple vs).childAt (.field i) = some v_i := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hget, Option.map_some]) hP hih
  | @fieldAdt Α₀ Α₁ π₀ π₁ v₀ υ_f T n cons αs τs υs ηs f P₀ Q hv hget hP _ ih =>
      subst hv
      have hc : (Value.adt T n cons αs τs υs ηs).childAt (.field f) = some υ_f := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) hc] at hih
      simp only [Value.expandFn]
      exact .fieldAdt rfl (by simp only [List.getElem?_map, hget, Option.map_some]) hP hih

/-- `cyclic_sets_covered` is kept by the simplification: the cyclic pairs of `Ω.expandFn s c`
    are those of `Ω` with the same sets, and their anchor walks are transported. -/
theorem CyclicSetsCovered.expandFn {Γ : LftCtx} {Ω : Env} {s : SymbolId} {c : Bool}
    (h : CyclicSetsCovered Γ Ω) : CyclicSetsCovered Γ (Ω.expandFn s c) := by
  constructor
  case left =>
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_b₀, y_b, hb₀, hxb, hyb, rfl⟩ := EnvRead.of_expand hb
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, -, -, -, -, -⟩ :=
      Value.expand_eq_cyclicMutBorrow hxb.symm hyb
    obtain ⟨π_l₀, y_l, hl₀, hxl, hyl, rfl⟩ := EnvRead.of_expand hl
    obtain ⟨τ_f₀, τs₀, rfl, -, -⟩ := Value.expand_eq_cyclicMutLoan hxl.symm hyl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b₀ ℓ Α_c β τ_p₀_0 τ_p₀ τ_c₀_0 τ_c₀ v₀ π_l₀ vis α τ_f₀ τs₀ hb₀ hl₀
    exact ⟨Env.trPath s Ω π_src, v_src.expandFn s c, P_src, Α_l, hsrc.expandFn,
      hwalk.expandFn hsrc, hcov⟩
  case right =>
    intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_l₀, y_l, hl₀, hxl, hyl, rfl⟩ := EnvRead.of_expand hl
    obtain ⟨τ_f₀, τs₀, v₀, rfl, -, -, -⟩ := Value.expand_eq_cyclicResLoan hxl.symm hyl
    obtain ⟨π_b₀, y_b, hb₀, hxb, hyb, rfl⟩ := EnvRead.of_expand hb
    obtain ⟨τ_b₀_0, τ_b₀, τ_p₀, τs₀', rfl, -, -, -, -⟩ :=
      Value.expand_eq_cyclicResBorrow hxb.symm hyb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l₀ vis ℓ Α_c β₀ β τ_f₀ τs₀ v₀ π_b₀ β_b τ_b₀_0 τ_b₀ τ_p₀ τs₀' hl₀ hb₀
    exact ⟨Env.trPath s Ω π_src, v_src.expandFn s c, P_src, Α_b, hsrc.expandFn,
      hwalk.expandFn hsrc, hcov⟩

/-! ### Identifiers -/

theorem Value.loanId_expand {s : SymbolId} {c : Bool} {y : Value}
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

theorem Value.mutBorrowId_expand {s : SymbolId} {c : Bool} {y : Value}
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
theorem Value.expand_eq_box {s : SymbolId} {c : Bool} {y v : Value}
    (h : y.expandFn s c = .box v) (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .box v₀ ∧ v = v₀.expandFn s c := by
  cases y with
  | box w =>
      simp only [Value.expandFn, Value.box.injEq] at h
      exact ⟨w, rfl, h.symm⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_bot {s : SymbolId} {c : Bool} {y v : Value} {τ : BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_virtualMutLoan {s : SymbolId} {c : Bool} {y v : Value}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_fakeMutLoan {s : SymbolId} {c : Bool} {y v : Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_activatedResBorrow {s : SymbolId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_ghost {s : SymbolId} {c : Bool} {y v : Value} {ηs : List Lifetime}
    (h : y.expandFn s c = .ghost v ηs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ v₀, y = .ghost v₀ ηs ∧ v = v₀.expandFn s c := by
  cases y with
  | ghost w ηs' =>
      simp only [Value.expandFn, Value.ghost.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | lit | fnPtr | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt =>
      simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_activatedResLoan {s : SymbolId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {ηs : List Lifetime}
    (h : y.expandFn s c = .activatedResLoan α τ_p τ_c β τ_f v ηs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀ τ_c₀ τ_f₀ v₀, y = .activatedResLoan α τ_p₀ τ_c₀ β τ_f₀ v₀ ηs ∧
      v = v₀.expandFn s c := by
  cases y with
  | activatedResLoan α' p' q' β' f' w ηs' =>
      simp only [Value.expandFn, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, rfl, rfl⟩ := h
      exact ⟨p', q', f', w, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_tuple {s : SymbolId} {c : Bool} {y : Value} {vs : List Value}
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

theorem Value.expand_eq_adt {s : SymbolId} {c : Bool} {y : Value} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime}
    (h : y.expandFn s c = .adt T n cons αs? τs vs ηs)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τs₀ vs₀, y = .adt T n cons αs? τs₀ vs₀ ηs ∧ vs = vs₀.map (Value.expandFn s c) := by
  cases y with
  | adt T' n' cons' αs' τs' ws ηs' =>
      simp only [Value.expandFn, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl⟩ := h
      exact ⟨τs', ws, rfl, rfl⟩
  | ifThenElse s' b' w' τ'_i_0 τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ'_i_0 τ' (he ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' => simp only [Value.expandFn, reduceCtorEq] at h
  | deadShrBorrow α' τ'₀ τ' => simp only [Value.expandFn, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some u => simp only [Value.expandFn, reduceCtorEq] at h
  | _ => simp only [Value.expandFn, reduceCtorEq] at h

/-- Place evaluation from a value can first step through the conditionals guarded
    by `s` at its root. -/
theorem PlaceEval.stripGuard_lift {Γ : LftCtx} {Ω : Env} (s : SymbolId) (y : Value) :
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
theorem PlaceEval.of_expand {s : SymbolId} {c : Bool} {Γ : LftCtx} {Ω : Env}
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
  | enterGhost hv hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨v₀, hy₀, rfl⟩ := Value.expand_eq_ghost hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.loan]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterGhost rfl hp), hw, hng⟩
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

/-- The path conditions of a read are pushed forward along the simplification, the read path
    being translated. -/
theorem HiddenPathConds.expandFn {Γ : BC.LftCtx} {«λ» : Lifetime} {s : SymbolId} {c : Bool}
    {a r : Value} {P : PathElems} (hrv : Read a P r) (hP : HiddenPathConds Γ «λ» a P)
    (hend : ∀ b w τ_i_0 τ, r ≠ .ifThenElse s b w τ_i_0 τ) :
    HiddenPathConds Γ «λ» (a.expandFn s c) (Value.trProjs s a P) := by
  obtain ⟨hcmb, hcrl, hmb, hrs⟩ := hP
  -- a prefix of the translated path reading `y.expandFn` is the translation of a prefix
  -- of `P` reading `y`, followed by the same projection
  have reflect : ∀ {P₁' P₂' : PathElems} {e : PathElem} {x : Value},
      Value.trProjs s a P = P₁' ++ e :: P₂' → Read (a.expandFn s c) P₁' x →
      ∃ P₁ P₂ y, P = P₁ ++ e :: P₂ ∧ Read a P₁ y ∧ x = y.expandFn s c ∧
        ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ := by
    intro P₁' P₂' e x htr hr
    obtain ⟨Q, y, hry, hx, hy, hQ⟩ := Read.of_expand_tr hr
    obtain ⟨R, rfl, hR⟩ := Value.trProjs_prefix_reflect hry hy hrv hend
      (by rw [hQ, htr])
    cases R with
    | nil => simp only [Value.trProjs, reduceCtorEq] at hR
    | cons e' R' =>
        simp only [Value.trProjs, Value.isGuard_false hy, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hR
        obtain ⟨rfl, -⟩ := hR
        exact ⟨Q, R', y, rfl, hry, hx, hy⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro P₁' P₂' ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c htr hr
    obtain ⟨P₁, P₂, y, rfl, hry, hx, hy⟩ := reflect htr hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, -, -, -, -, -⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    exact hcmb P₁ P₂ ℓ' Α_c α τ_p₀_0 τ_p₀ τ_c₀_0 τ_c₀ v₀ rfl hry
  case refine_2 =>
    intro P₁' P₂' vis' ℓ' Α_c β₀ β τ_f τs' v_c htr hr
    obtain ⟨P₁, P₂, y, rfl, hry, hx, hy⟩ := reflect htr hr
    obtain ⟨τ_f₀, τs₀, v₀, rfl, -, -, -⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    exact hcrl P₁ P₂ vis' ℓ' Α_c β₀ β τ_f₀ τs₀ v₀ rfl hry
  case refine_3 =>
    intro P₁' P₂' ℓ' α₀ α τ_p_0 τ_p v_c htr hr
    obtain ⟨P₁, P₂, y, rfl, hry, hx, hy⟩ := reflect htr hr
    obtain ⟨τ_p_00, τ_p₀, v₀, rfl, -, -, -⟩ := Value.expand_eq_mutBorrow hx.symm hy
    exact hmb P₁ P₂ ℓ' α₀ α τ_p_00 τ_p₀ v₀ rfl hry
  case refine_4 =>
    intro P₁' P₂' res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' htr hr
    obtain ⟨P₁, P₂, y, rfl, hry, hx, hy⟩ := reflect htr hr
    obtain ⟨τ_p₀, v₀, τ_f₀, τs₀, rfl, -, -, -, -⟩ := Value.expand_eq_resLoan hx.symm hy
    exact hrs P₁ P₂ res ℓ' α₀ α τ_p₀ v₀ vis' β₀ β τ_f₀ τs₀ rfl hry

private theorem Value.shcOpaque_of_expandFn {s : SymbolId} {c : Bool} {y : Value}
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) (hx : (y.expandFn s c).ShcOpaque) :
    y.ShcOpaque := by
  cases y with
  | var | cyclicMutBorrow | cyclicResLoan => trivial
  | ifThenElse s' b' w τ_i_0 τ =>
      have hs : s ≠ s' := fun h => hy b' w τ_i_0 τ (h ▸ rfl)
      simp only [Value.expandFn, hs, ↓reduceIte, Value.ShcOpaque] at hx
  | bot ow τ =>
      cases ow with
      | none => simp only [Value.expandFn, Value.ShcOpaque] at hx
      | some w => simp only [Value.expandFn, Value.ShcOpaque] at hx
  | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | ghost | box | adt | fnPtr =>
      simp only [Value.expandFn, Value.ShcOpaque] at hx

/-- The read paths visited by `shared_hidden_constraints` are pushed forward along the
    simplification, the read path being translated. -/
theorem Value.ShcEdges.expandFn {s : SymbolId} {c : Bool} {a r : Value} {P : PathElems}
    (hrv : Read a P r) (hE : a.ShcEdges P) (hend : ∀ b w τ_i_0 τ, r ≠ .ifThenElse s b w τ_i_0 τ) :
    (a.expandFn s c).ShcEdges (Value.trProjs s a P) := by
  intro P₁' e P₂' x htr hr hx
  obtain ⟨Q, y, hry, hxy, hy, hQ⟩ := Read.of_expand_tr hr
  obtain ⟨R, rfl, hR⟩ := Value.trProjs_prefix_reflect hry hy hrv hend (by rw [hQ, htr])
  cases R with
  | nil => simp only [Value.trProjs, reduceCtorEq] at hR
  | cons e' R' =>
      simp only [Value.trProjs, Value.isGuard_false hy, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at hR
      obtain ⟨rfl, -⟩ := hR
      subst hxy
      exact hE Q e' R' y rfl hry (Value.shcOpaque_of_expandFn hy hx)

/-- The hidden constraints justified inside a value below a lifetime are those justified inside
    its simplification. -/
theorem Value.PlainSatBelow.of_expandFn {Γ' : LftCtx} {ρ : Lifetime} {s : SymbolId} {c : Bool}
    {v : Value} (h : Value.PlainSatBelow Γ' ρ (v.expandFn s c)) : Value.PlainSatBelow Γ' ρ v := by
  intro lam η P hlam hadt hP hE
  obtain ⟨T, n, cons, αs?, τs, vs, ηs, hr, hη⟩ := hadt
  have hr' := hr.expandFn (s := s) (c := c)
  simp only [Value.expandFn] at hr'
  exact h lam η _ hlam ⟨_, _, _, _, _, _, _, hr', hη⟩
    (HiddenPathConds.expandFn hr hP (fun _ _ _ _ he => nomatch he))
    (Value.ShcEdges.expandFn hr hE (fun _ _ _ _ he => nomatch he))

/-- `Value.PlainSatBelow.of_expandFn` below the mode. -/
theorem Value.SatBelow.of_expandFn {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} {s : SymbolId} {c : Bool} {v : Value}
    (h : Value.SatBelow Γ' H m (v.expandFn s c)) : Value.SatBelow Γ' H m v :=
  fun α₀ ρ hm hρ hle => (h α₀ ρ hm hρ hle).of_expandFn

/-- `Value.PlainSatBelow.of_expandFn` below the bounds. -/
theorem Value.SatBelowBound.of_expandFn {Γ' : LftCtx} {H : Finset Lifetime}
    {U : List (Option Lifetime)} {s : SymbolId} {c : Bool} {v : Value}
    (h : Value.SatBelowBound Γ' H U (v.expandFn s c)) : Value.SatBelowBound Γ' H U v :=
  fun ρ hρ hρU => (h ρ hρ hρU).of_expandFn

/-- A logical read transports along the simplification, when it does not end at a conditional on
    the guard. -/
theorem HiddenLogicalRead.expandFn {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {s : SymbolId}
    {c : Bool} {a r : Value} (h : HiddenLogicalRead Γ Ω «λ» a r)
    (hr : ∀ b w τ_i_0 τ, r ≠ .ifThenElse s b w τ_i_0 τ) :
    HiddenLogicalRead Γ (Ω.expandFn s c) «λ» (a.expandFn s c) (r.expandFn s c) := by
  have hseg : ∀ {a a' r : Value} {P : PathElems}, a' = a.expandFn s c → Read a P r →
      HiddenPathConds Γ «λ» a P → (∀ b w τ_i_0 τ, r ≠ .ifThenElse s b w τ_i_0 τ) →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ «λ» a' P' ∧ r' = r.expandFn s c := by
    intro a a' r P hR hrv hP hend
    subst hR
    exact ⟨Value.trProjs s a P, _, hrv.expandFn, HiddenPathConds.expandFn hrv hP hend, rfl⟩
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      w' = (Value.cyclicMutLoan vis ℓ Α α τ_f τs).expandFn s c →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' := by
    intro vis ℓ Α α τ_f τs w' hR
    subst hR
    simp only [Value.expandFn]
    exact ⟨_, _, _, _, _, rfl⟩
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead (Ω.expandFn s c) π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
        v_c' = v_c.expandFn s c := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    have h := hb.expandFn (s := s) (c := c)
    simp only [Value.expandFn] at h
    exact ⟨_, _, _, _, _, _, _, _, h, rfl⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      w' = (Value.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs).expandFn s c →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' := by
    intro ℓ Α β₀ β τ_f_0 τ_f τ_p τs w' hR
    subst hR
    simp only [Value.expandFn]
    exact ⟨_, _, _, _, _, _, rfl⟩
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead (Ω.expandFn s c) π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        v_c' = v_c.expandFn s c := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl
    have h := hl.expandFn (s := s) (c := c)
    simp only [Value.expandFn] at h
    exact ⟨_, _, _, _, _, _, _, h, rfl⟩
  obtain ⟨x, hx, rfl⟩ := h.transportE id (fun a a' => a' = a.expandFn s c)
    (fun a a' => a' = a.expandFn s c) (fun r => ∀ b w τ_i_0 τ, r ≠ .ifThenElse s b w τ_i_0 τ)
    (fun _ h => h) hseg hcml hcmb hcrb hcrl (fun _ _ _ _ he => by cases he)
    (fun _ _ _ _ he => by cases he) hr rfl
  exact hx

/-- The positional bounds of a value which is not a conditional on the guard are kept by the
    simplification. -/
theorem Value.BoundAtLoan.expandFn {Ω : Env} {s : SymbolId} {c : Bool}
    {U : List (Option Lifetime)} {l : Value} (hl : ∀ b w τ_i_0 τ, l ≠ .ifThenElse s b w τ_i_0 τ)
    (h : Value.BoundAtLoan Ω U l) : Value.BoundAtLoan (Ω.expandFn s c) U (l.expandFn s c) := by
  obtain ⟨π_o, vis, ℓ, ρ_o, w, hr, hρo, hlog⟩ := h
  refine ⟨Env.trPath s Ω π_o, vis, ℓ, ρ_o, w.expandFn s c, ?_, hρo, fun Γ ρ hρ => ?_⟩
  · simpa only [Value.expandFn] using hr.expandFn (s := s) (c := c)
  · simpa only [Value.expandFn] using (hlog Γ ρ hρ).expandFn (s := s) (c := c) hl

theorem Env.WellFormed.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead) {Γv : LftCtx}
    (hal : Env.AllValidLifetimes Γv Ω) {s : SymbolId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.WellFormed D Δ Γ (Ω.expandFn s c) allowDead := by
  have hD := hwf.declsWf
  have hvr := fun {π : Path} {v : Value} (h : EnvRead Ω π v) => hal.read h
  have hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅ :=
    fun h => hwf.tyVarsWf.symbols h
  have hrd := fun {π : Path} {v : Value} (h : EnvRead Ω π v) =>
    Env.wellFormed_read_at hwf.bindingsWf h
  refine ⟨hD, hwf.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed
        (ext_exists_inter_consumed _)⟩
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
      τs.map (BC.Value.expandFn s c), ?_, hrel.1,
      hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed
        (ext_exists_inter_consumed _)⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, hty⟩ := hwf.cmlToCmb hry
    have hwb := hrd hrb
    have hwl := hrd hry
    simp only [Value.WellFormed] at hwb hwl
    refine ⟨Env.trPath s Ω π_b, β, τ_p_0.expandFn s c, τ_p.expandFn s c, τ_c_0.expandFn s c,
      τ_c.expandFn s c, v_c.expandFn s c, ?_, ?_⟩
    · simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · exact BC.Compat.expandFn s c hwb.2.2.2.2.2.1 hwl.2.2.2.1 hty
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwf.cmbToCml hry
    have hwb := hrd hry
    have hwl := hrd hrl
    simp only [Value.WellFormed] at hwb hwl
    refine ⟨Env.trPath s Ω π_l, vis, α, τ_f.expandFn s c,
      τs.map (BC.Value.expandFn s c), ?_, ?_⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · exact BC.Compat.expandFn s c hwb.2.2.2.2.2.1 hwl.2.2.2.1 hty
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
      τ_f_b_0.expandFn s c, τ_f_b.expandFn s c, τ_s_b.map (BC.Value.expandFn s c), ?_,
      hp.expandRec hD s c hwl.2.2.2.2.2.2.2.2.2.1.toL hwl.2.2.2.2.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _),
      hf.expandRec hD s c hwb.2.2.2.2.2.2.2.2.1.toL hwb.2.2.2.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _)⟩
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
      τ_f_l.expandFn s c, τ_s_l.map (BC.Value.expandFn s c), v_c.expandFn s c, ?_,
      hp.expandRec hD s c hwl.2.2.2.2.2.2.2.2.2.1.toL hwl.2.2.2.2.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _),
      hf.expandRec hD s c hwb.2.2.2.2.2.2.2.2.1.toL hwb.2.2.2.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _)⟩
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
      τ_s_b.map (BC.Value.expandFn s c), ?_, ?_,
      hf.expandRec hD s c hwb.2.2.2.2.2.1.toL hwb.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _)⟩
    · simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · exact CompatType.reservedPayload (BC.Compat.trans
        (CompatType.expand_left s c (hwl.2.2.2.1.weak hD)
          (Value.GuardsAgree.child (hg.read hry) (e := .loan) rfl)
          (HasType.reservedCompat hD (hwl.2.2.2.1.weak hD) hty))
        (BC.Value.compat_expand s c τ_p hwb.2.2.2.2.2.2.1).symm)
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
      τ_s_l.map (BC.Value.expandFn s c), v_c.expandFn s c, ?_, ?_,
      hf.expandRec hD s c hwb.2.2.2.2.2.1.toL hwb.2.2.2.2.2.1.closed
        (ext_exists_inter_consumed _)⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · exact CompatType.reservedPayload (BC.Compat.trans
        (CompatType.expand_left s c (hwl.2.2.2.1.weak hD)
          (Value.GuardsAgree.child (hg.read hrl) (e := .loan) rfl)
          (HasType.reservedCompat hD (hwl.2.2.2.1.weak hD) hty))
        (BC.Value.compat_expand s c τ_p₀ hwb.2.2.2.2.2.2.1).symm)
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
    obtain ⟨π_l, vis, β, v_l, hrl, hle, U, hαU, hU, hvt⟩ := hwf.sbToSl hry
    have hwsb := hrd hry
    simp only [Value.WellFormed] at hwsb
    have hstart : EnvRead Ω (π_l ++ [PathElem.loan]) v_l := hrl.step rfl
    refine ⟨Env.trPath s Ω π_l, vis, β, v_l.expandFn s c, ?_, hle, U, hαU, ?_, ?_⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · simpa only [Value.expandFn] using
        hU.expandFn (s := s) (c := c) (fun _ _ _ _ he => by cases he)
    · intro hwτ Γ' hle' hnew hs hsU
      exact (hvt hwsb.2.2.1 Γ' hle' hnew hs.of_expandFn hsU.of_expandFn).expandFn hD s c
        (hrd hstart) hwsb.2.2.1.toL (hvr hstart) (hg.read hstart)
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
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwf.cmbContent hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_l, vis, α, τ_f.expandFn s c,
      τs.map (BC.Value.expandFn s c), ?_, ?_⟩
    · simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
    · exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD)
        ((hvr hry).read ((Read.cons_iff (e := .cycle)).mpr ⟨_, rfl, .base rfl rfl⟩))
        (Value.GuardsAgree.child (hg.read hry) (e := .cycle) rfl) hty
  · intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, hty⟩ := hwf.crlContent hry
    have hwl := hrd hry
    simp only [Value.WellFormed] at hwl
    refine ⟨Env.trPath s Ω π_b, β_b, τ_f_b_0.expandFn s c, τ_f_b.expandFn s c, τ_p.expandFn s c,
      τ_s_b.map (BC.Value.expandFn s c), ?_, ?_⟩
    · simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · exact HasType.expandFn hD s c (hwl.2.2.2.1.weak hD)
        ((hvr hry).read ((Read.cons_iff (e := .loan)).mpr ⟨_, rfl, .base rfl rfl⟩))
        (Value.GuardsAgree.child (hg.read hry) (e := .loan) rfl) hty

theorem Value.trProjs_derefCount (s : SymbolId) :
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
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse | ghost =>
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
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse | ghost =>
      simp [Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_of_expand {s : SymbolId} {c : Bool} {y v : Value}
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

theorem Value.toMutOrCyclicLoan_of_expand {s : SymbolId} {c : Bool} {y : Value}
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
theorem DirectBorrowDep.of_expand {s : SymbolId} {c : Bool} {Ω : Env}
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

theorem BorrowDep.of_expand {s : SymbolId} {c : Bool} {Ω : Env}
    {ℓ ℓ' : LoanId} {n : Nat} (h : BorrowDep (Ω.expandFn s c) ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction h with
  | single h => exact .single h.of_expand
  | trans hn _ _ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.BorrowDepAcyclic.expandFn {Ω : Env} (h : Ω.BorrowDepAcyclic) (s : SymbolId)
    (c : Bool) : (Ω.expandFn s c).BorrowDepAcyclic :=
  fun hd => h hd.of_expand

private theorem trPath_prefix {s : SymbolId} {Ω : Env} {π_b π_l : Path} {y : Value}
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

theorem Env.ClosedCycles.expandFn {Ω : Env} (h : Ω.ClosedCycles) (s : SymbolId) (c : Bool) :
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
    refine ⟨Env.trPath s Ω π_l, vis, β, τ_f.expandFn s c, τs'.map (BC.Value.expandFn s c),
      v_c.expandFn s c, ?_, trPath_prefix hrl (fun _ _ _ _ he => by cases he) rfl hp⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)

/-- `shared_hidden_constraints` commutes with the expansion of a symbolic value (a selected
    conditional records the constraints of its value). -/
theorem Value.sharedHiddenConstraints_expandFn {Γ : LftCtx} {s : SymbolId} {c : Bool} :
    ∀ (m : BC.ExtSubtypeMode) (v : Value),
      Value.sharedHiddenConstraints Γ m (v.expandFn s c) = Value.sharedHiddenConstraints Γ m v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ m (v.expandFn s c) =
        Value.sharedHiddenConstraints Γ m v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            (vs.map (Value.expandFn s c)).foldl
                (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ := by
          intro m' vs hvs
          rw [List.foldl_map]
          apply List.foldl_ext
          intro acc w hw
          have := List.sizeOf_lt_of_mem hw
          rw [ih w (by omega) m']
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.expandFn, Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.expandFn, Value.sharedHiddenConstraints]
            | some w =>
                simp only [Value.expandFn, Value.sharedHiddenConstraints]
                exact ih w (by simp at hv; omega) m
        | box w =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | fakeMutLoan α w =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | shrLoan vis ℓ α w =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ghost w ηs =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ifThenElse s' b w τ_i_0 τ =>
            by_cases hs : s = s'
            · simp only [Value.expandFn, if_pos hs]
              rw [ih w (by simp at hv; omega) m]
              cases m with
              | regular => simp only [Value.sharedHiddenConstraints]
              | fnptr => simp only [Value.sharedHiddenConstraints]
              | sharedStrict => simp only [Value.sharedHiddenConstraints]
              | sharedExists ρ =>
                  cases ρ with
                  | none => simp only [Value.sharedHiddenConstraints]
                  | some ρ => simp only [Value.sharedHiddenConstraints]
            · simp only [Value.expandFn, if_neg hs, Value.sharedHiddenConstraints]
              exact ih w (by simp at hv; omega) m
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) _
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) _
        | tuple vs =>
            simp only [Value.expandFn, Value.sharedHiddenConstraints]
            exact hfold m vs (by simp)
        | adt T n cons αs? τs vs ηs =>
            match m, hm with
            | .sharedExists (some ρ), _ =>
                simp only [Value.expandFn, Value.sharedHiddenConstraints]
                rw [hfold _ vs (by simp; omega)]
            | .sharedExists none, _ => simp [Value.expandFn, Value.sharedHiddenConstraints]
            | .regular, _ => simp [Value.expandFn, Value.sharedHiddenConstraints]
            | .fnptr, _ => simp [Value.expandFn, Value.sharedHiddenConstraints]
  intro m v
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m

/-- `shc_closed` is kept by the expansion of a symbolic value: the shared borrows and loans of
    the expanded environment are the expanded ones of `Ω`. -/
theorem ShcClosed.expandFn {Γ : LftCtx} {Ω : Env} {s : SymbolId} {c : Bool}
    (h : ShcClosed Γ Ω) : ShcClosed Γ (Ω.expandFn s c) := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hh hl co hco
  obtain ⟨π_b', y_b, hb', hxb, hyb, -⟩ := EnvRead.of_expand hb
  obtain ⟨τ₀', τ', rfl, -, -⟩ := Value.expand_eq_shrBorrow hxb.symm hyb
  obtain ⟨π_l', y_l, hl', hxl, hyl, -⟩ := EnvRead.of_expand hl
  obtain ⟨u, rfl, rfl⟩ := Value.expand_eq_shrLoan hxl.symm hyl
  rw [Value.sharedHiddenConstraints_expandFn] at hco
  exact h π_b' ℓ α₀ τ₀' α τ' π_l' vis ρ u hb' hh hl' co hco

/-- **Simplification preserves the full simulation invariant** when every
    conditional guarded by `s` selects `c`. -/
theorem Env.SimInvariant.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {s : SymbolId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.SimInvariant D Δ Γ [] (Ω.expandFn s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwal.declsWf
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact ((hinv.core.anonDroppable hq hb).expandFn hD s c
      ((hwal.bindingsWf q hq).weak hD) (hwal.allLive q hq) (hg.mem hq) rfl).of_hiddenOf_eq
      (Value.hiddenOf_expandFn s c _)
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
  · have hhw : HiddenWf D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := hhw
    rw [Env.consAnonList_nil]
    have back : ∀ {π : Path} {T : String} {n : Nat} {cons : Bool}
        {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
        {ηs : List Lifetime}, EnvRead (Ω.expandFn s c) π (.adt T n cons αs? τs vs ηs) →
        ∃ π₀ τs₀ vs₀, EnvRead Ω π₀ (.adt T n cons αs? τs₀ vs₀ ηs) ∧
          Env.trPath s Ω π₀ = π := by
      intro π T n cons αs? τs vs ηs hr
      obtain ⟨π₀, y, hy, hx, hne, htr⟩ := EnvRead.of_expand hr
      obtain ⟨τs₀, vs₀, rfl, -⟩ := Value.expand_eq_adt hx.symm hne
      exact ⟨π₀, τs₀, vs₀, hy, htr⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro π T n cons αs? τs vs ηs hr
      obtain ⟨π₀, τs₀, vs₀, hr₀, -⟩ := back hr
      exact hdecl _ _ _ _ _ _ _ _ hr₀
    · intro π T n cons αs? τs vs ηs hr
      obtain ⟨π₀, τs₀, vs₀, hr₀, -⟩ := back hr
      exact hnodup _ _ _ _ _ _ _ _ hr₀
    · intro π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne
      obtain ⟨π₀, τs₀, vs₀, hr₀, rfl⟩ := back hr
      obtain ⟨π₀', τs₀', vs₀', hr₀', rfl⟩ := back hr'
      exact hdisj _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr₀ hr₀' (fun he => hne (he ▸ rfl))
    · intro x hx
      apply hsub
      obtain ⟨bv, hbv, hxv⟩ := Env.mem_hiddenOf_bindings.mp (Multiset.mem_toFinset.mp hx)
      rw [Env.expand_bindings] at hbv
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hbv
      rw [Value.hiddenOf_expandFn] at hxv
      exact Multiset.mem_toFinset.mpr (Env.mem_hiddenOf_bindings.mpr ⟨q, hq, hxv⟩)
    · intro x w hmem
      rw [Env.expand_bindings] at hmem
      obtain ⟨⟨b, q⟩, hq, he⟩ := List.mem_map.mp hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rw [Value.toBC_expand s c q (hg.mem hq)]
      exact Finset.subset_empty.mp ((Finset.inter_subset_inter
        (BC.Value.lifetimes_expandFn_subset s c _) subset_rfl).trans (hnamed x q hq).subset)
  · have hhc : HiddenConstraintsValid Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid
    rw [Env.consAnonList_nil]
    intro co hco
    obtain ⟨v₀, v, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := hhc co hco
    have hx := hlog.expandFn (s := s) (c := c) (fun _ _ _ _ he => by cases he)
    refine ⟨v₀.expandFn s c, _,
      ⟨T, n, cons, αs?, _, _, ηs, by simp only [Value.expandFn]; rfl, hη⟩, ?_, hx⟩
    cases hroot with
    | sharedLoan hrl hle =>
        exact .sharedLoan (by simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)) hle
    | anon hm =>
        refine .anon ?_
        rw [Env.expand_bindings]
        exact List.mem_map.mpr ⟨_, hm, rfl⟩
    | bot hrb =>
        exact .bot (by simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c))
  · have hcsc : CyclicSetsCovered Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
    rw [Env.consAnonList_nil]
    exact hcsc.expandFn
  · have hshc : ShcClosed Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.shcClosed
    rw [Env.consAnonList_nil]
    exact hshc.expandFn

end BorrowCheck.LLBCA

end
