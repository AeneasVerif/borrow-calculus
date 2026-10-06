/-
  Conditional simplification preserves the simulation invariant
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic): environment reads are
  transported along the path translation `Value.trProjs`.
-/
module

public import BorrowCheck.LLBCA.Proofs.EraseHidden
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
    (h : y.expand s c = .mutLoan vis ℓ α₀ α τ_f τs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_f₀ τs₀, y = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expand s c ∧
      τs = τs₀.map (BC.Value.expand s c) := by
  cases y with
  | mutLoan vis' ℓ' α₀' α' f ts =>
      simp only [Value.expand, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expand s c = .cyclicMutLoan vis ℓ Α_c α τ_f τs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_f₀ τs₀, y = .cyclicMutLoan vis ℓ Α_c α τ_f₀ τs₀ ∧ τ_f = τ_f₀.expand s c ∧
      τs = τs₀.map (BC.Value.expand s c) := by
  cases y with
  | cyclicMutLoan vis' ℓ' Α_c' α' f ts =>
      simp only [Value.expand, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_mutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (h : y.expand s c = .mutBorrow ℓ α₀ α τ_p v_c)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ v₀, y = .mutBorrow ℓ α₀ α τ_p₀ v₀ ∧ τ_p = τ_p₀.expand s c ∧
      v_c = v₀.expand s c := by
  cases y with
  | mutBorrow ℓ' α₀' α' p w =>
      simp only [Value.expand, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, w, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicMutBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v_c : Value}
    (h : y.expand s c = .cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ τ_c₀ v₀, y = .cyclicMutBorrow ℓ Α_c β τ_p₀ τ_c₀ v₀ ∧ τ_p = τ_p₀.expand s c ∧
      τ_c = τ_c₀.expand s c ∧ v_c = v₀.expand s c := by
  cases y with
  | cyclicMutBorrow ℓ' Α_c' β' p q w =>
      simp only [Value.expand, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, q, w, rfl, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resLoan {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : y.expand s c = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ v₀ τ_f₀ τs₀, y = .resLoan res ℓ α₀ α τ_p₀ v₀ vis β₀ β τ_f₀ τs₀ ∧
      τ_p = τ_p₀.expand s c ∧ v_c = v₀.expand s c ∧ τ_f = τ_f₀.expand s c ∧
      τs = τs₀.map (BC.Value.expand s c) := by
  cases y with
  | resLoan res' ℓ' α₀' α' p w vis' β₀' β' f ts =>
      simp only [Value.expand, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, w, f, ts, rfl, rfl, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_resBorrow {s : SymbolId} {c : Bool} {y : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Value} {τs : List BC.Value}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    (h : y.expand s c = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ τs₀ τ_f₀, y = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f₀ ∧
      τ_p = τ_p₀.expand s c ∧ τs = τs₀.map (BC.Value.expand s c) ∧
      τ_f = τ_f₀.expand s c := by
  cases y with
  | resBorrow res' ℓ' α₀' α' p ts β₀' β' f =>
      simp only [Value.expand, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, ts, f, rfl, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (h : y.expand s c = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_f₀ τs₀ v₀, y = .cyclicResLoan vis ℓ Α_c β₀ β τ_f₀ τs₀ v₀ ∧ τ_f = τ_f₀.expand s c ∧
      τs = τs₀.map (BC.Value.expand s c) ∧ v_c = v₀.expand s c := by
  cases y with
  | cyclicResLoan vis' ℓ' Α_c' β₀' β' f ts w =>
      simp only [Value.expand, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, w, rfl, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_cyclicResBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {τ_f τ_p : BC.Value}
    {τs : List BC.Value}
    (h : y.expand s c = .cyclicResBorrow ℓ Α_c β₀ β τ_f τ_p τs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_f₀ τ_p₀ τs₀, y = .cyclicResBorrow ℓ Α_c β₀ β τ_f₀ τ_p₀ τs₀ ∧ τ_f = τ_f₀.expand s c ∧
      τ_p = τ_p₀.expand s c ∧ τs = τs₀.map (BC.Value.expand s c) := by
  cases y with
  | cyclicResBorrow ℓ' Α_c' β₀' β' f p ts =>
      simp only [Value.expand, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, p, ts, rfl, rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrBorrow {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value}
    (h : y.expand s c = .shrBorrow ℓ α₀ τ₀ α τ)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ₀' τ', y = .shrBorrow ℓ α₀ τ₀' α τ' ∧ τ₀ = τ₀'.expand s c ∧ τ = τ'.expand s c := by
  cases y with
  | shrBorrow ℓ' α₀' τ₀' α' τ' =>
      simp only [Value.expand, Value.shrBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ₀', τ', rfl, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_shrLoan {s : SymbolId} {c : Bool} {y : Value}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : y.expand s c = .shrLoan vis ℓ α v)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀, y = .shrLoan vis ℓ α v₀ ∧ v = v₀.expand s c := by
  cases y with
  | shrLoan vis' ℓ' α' w =>
      simp only [Value.expand, Value.shrLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_lit {s : SymbolId} {c : Bool} {y : Value}
    {q : Option (SymbolId × Bool)} {lv : Literal}
    (h : y.expand s c = .lit q lv)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    y = .lit q lv := by
  cases y with
  | lit q' lv' =>
      simpa only [Value.expand] using h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h

theorem Value.expand_eq_ifThenElse {s : SymbolId} {c : Bool} {y : Value}
    {s' : SymbolId} {b : Bool} {v : Value} {τ : BC.Value}
    (h : y.expand s c = .ifThenElse s' b v τ)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀ τ₀, y = .ifThenElse s' b v₀ τ₀ ∧ s ≠ s' ∧ v = v₀.expand s c ∧
      τ = τ₀.expand s c := by
  cases y with
  | ifThenElse s'' b' w' τ' =>
      have hs : s ≠ s'' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨w', τ', rfl, hs, rfl, rfl⟩
  | lit =>
      simp only [Value.expand, reduceCtorEq] at h
  | var =>
      simp only [Value.expand, reduceCtorEq] at h
  | tuple =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | mutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicMutBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | virtualMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | fakeMutLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | shrBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | resBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResBorrow =>
      simp only [Value.expand, reduceCtorEq] at h
  | resLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | activatedResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | cyclicResLoan =>
      simp only [Value.expand, reduceCtorEq] at h
  | box =>
      simp only [Value.expand, reduceCtorEq] at h
  | adt =>
      simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h


/-! ### Environment reads -/

/-- Translate an environment path along the simplification. -/
def Env.trPath (s : SymbolId) (Ω : Env) (π : Path) : Path :=
  ⟨π.pos, match Ω.lookup π.pos with
    | some v => Value.trProjs s v π.projs
    | none => π.projs⟩

theorem Env.lookup_expand (s : SymbolId) (c : Bool) (Ω : Env) (i : Nat) :
    (Ω.expand s c).lookup i = (Ω.lookup i).map (Value.expand s c) := by
  simp only [Env.lookup, Env.expand_bindings, List.getElem?_map, Option.map_map]
  rfl

theorem EnvRead.expand {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {y : Value}
    (h : EnvRead Ω π y) :
    EnvRead (Ω.expand s c) (Env.trPath s Ω π) (y.expand s c) := by
  cases h with
  | @base root hl hr =>
      refine .base (v₀ := root.expand s c) ?_ ?_
      · simp only [Env.trPath, Env.lookup_expand, hl, Option.map_some]
      · simp only [Env.trPath, hl]
        exact hr.expand

theorem EnvRead.of_expand {s : SymbolId} {c : Bool} {Ω : Env} {π : Path} {x : Value}
    (h : EnvRead (Ω.expand s c) π x) :
    ∃ π' y, EnvRead Ω π' y ∧ x = y.expand s c ∧
      (∀ b w τ, y ≠ .ifThenElse s b w τ) ∧ Env.trPath s Ω π' = π := by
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
  intro P b w τ hite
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
    (hr : EnvRead Ω π v) (hv : ∀ b u τ, v ≠ .ifThenElse s b u τ) (hc : v.childAt e = some w) :
    Env.trPath s Ω (π ++ [e]) = Env.trPath s Ω π ++ [e] := by
  rw [Env.trPath_append hr, Value.trProjs_cons_of_ne hv hc]
  rfl

/-- **Place evaluation is transported along the simplification.** -/
theorem PlaceEval.expand {s : SymbolId} {c : Bool} {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v w : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k w π') (hr : EnvRead Ω π v) :
    PlaceEval Γ (Ω.expand s c) (Env.trPath s Ω π) (v.expand s c) P k
      (w.expand s c) (Env.trPath s Ω π') := by
  induction h with
  | base hP hw =>
      subst hP; subst hw
      exact .base rfl rfl
  | ifThenElse hv hin ih =>
      subst hv
      rename_i π₀ π₁ u w₀ s' b τ P₀ k₀
      have hr' := hr.step (e := .ifThenElse) rfl
      have hih := ih hr'
      by_cases hs : s = s'
      · subst s'
        rw [Env.trPath_append hr, Value.trProjs_cons_guard] at hih
        simp only [Value.expand, ↓reduceIte]
        simp only [Value.trProjs] at hih
        rwa [Path.append_nil'] at hih
      · have hne : ∀ b' u' τ', Value.ifThenElse s' b u τ ≠ .ifThenElse s b' u' τ' :=
          fun b' u' τ' he => hs (Value.ifThenElse.inj he).1.symm
        rw [Env.trPath_step hr hne rfl] at hih
        simp only [Value.expand, hs, ↓reduceIte]
        exact .ifThenElse rfl hih
  | derefBox hv hP hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .derefBox rfl rfl hih
  | derefMutBorrow hv hP hk hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .derefMutBorrow rfl rfl hk hih
  | derefMutBorrowDerefCapa hv hP hk hle hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .derefMutBorrowDerefCapa rfl rfl hk hle hih
  | derefShrBorrow hv hl hk hin ih =>
      subst hv
      have hl' := hl.step (e := .loan) rfl
      have hih := ih hl'
      rw [Env.trPath_step hl (fun _ _ _ he => by cases he) rfl] at hih
      have hlx := hl.expand (s := s) (c := c)
      simp only [Value.expand] at hlx ⊢
      exact .derefShrBorrow rfl hlx hk hih
  | enterDeadMutBorrow hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterDeadMutBorrow rfl hk hih
  | enterDeadShrBorrow hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterDeadShrBorrow rfl hk hih
  | enterSharedLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterSharedLoan rfl hk hih
  | enterVirtualMutLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterVirtualMutLoan rfl hk hih
  | enterFakeMutLoan hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterFakeMutLoan rfl hih
  | cyclicMutLoan hv hb hin ih =>
      subst hv
      have hih := ih (hb.step (e := .cycle) rfl)
      rw [Env.trPath_step hb (fun _ _ _ he => by cases he) rfl] at hih
      have hbx := hb.expand (s := s) (c := c)
      simp only [Value.expand] at hbx ⊢
      exact .cyclicMutLoan rfl hbx hih
  | enterVirtualBottom hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .bot) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterVirtualBottom rfl hih
  | enterActivatedResBorrow hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterActivatedResBorrow rfl hih
  | cyclicResBorrow hv hP hk hl hin ih =>
      subst hv; subst hP
      have hih := ih (hl.step (e := .loan) rfl)
      rw [Env.trPath_step hl (fun _ _ _ he => by cases he) rfl] at hih
      have hlx := hl.expand (s := s) (c := c)
      simp only [Value.expand] at hlx ⊢
      exact .cyclicResBorrow rfl rfl hk hlx hih
  | enterReservedLoan hv hk hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterReservedLoan rfl hk hih
  | enterActivatedResLoan hv hin ih =>
      subst hv
      have hih := ih (hr.step (e := .loan) rfl)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expand]
      exact .enterActivatedResLoan rfl hih
  | fieldTuple hv hget hP hin ih =>
      subst hv; subst hP
      rename_i π₀ π₁ v_i w₀ vs i Q k₀
      have hc : (Value.tuple vs).childAt (.field i) = some v_i := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) hc] at hih
      simp only [Value.expand]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih
  | fieldAdt hv hget hP hin ih =>
      subst hv; subst hP
      rename_i π₀ π₁ υ_f w₀ T n cons αs τs υs f Q k₀
      have hc : (Value.adt T n cons αs τs υs).childAt (.field f) = some υ_f := by
        simp only [Value.childAt, hget]
      have hih := ih (hr.step hc)
      rw [Env.trPath_step hr (fun _ _ _ he => by cases he) hc] at hih
      simp only [Value.expand]
      exact .fieldAdt rfl (by simp only [List.getElem?_map, hget, Option.map_some]) rfl hih

/-! ### Identifiers -/

theorem Value.loanId_expand {s : SymbolId} {c : Bool} {y : Value}
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) : (y.expand s c).loanId = y.loanId := by
  have key : ∀ ℓ, (y.expand s c).loanId = some ℓ ↔ y.loanId = some ℓ := by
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
      · simp only [Value.expand, Value.loanId]
      · simp only [Value.expand, Value.loanId]
      · simp only [Value.expand, Value.loanId]
      · simp only [Value.expand, Value.loanId]
      · simp only [Value.expand, Value.loanId]
  cases h : y.loanId with
  | none =>
      cases h' : (y.expand s c).loanId with
      | none => rfl
      | some ℓ => rw [(key ℓ).mp h'] at h; cases h
  | some ℓ => exact (key ℓ).mpr h

theorem Value.mutBorrowId_expand {s : SymbolId} {c : Bool} {y : Value}
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    (y.expand s c).mutBorrowId = y.mutBorrowId := by
  have key : ∀ ℓ, (y.expand s c).mutBorrowId = some ℓ ↔ y.mutBorrowId = some ℓ := by
    intro ℓ
    constructor
    · intro h
      rcases Value.mutBorrowId_eq_some_iff.mp h with
        ⟨α₀, α, τ_p, w, he⟩ | ⟨Α_c, β, τ_p, τ_c, w, he⟩ |
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f, he⟩ | ⟨Α_c, β₀, β, τ_f, τ_p, τs, he⟩
      · obtain ⟨_, _, rfl, -, -⟩ := Value.expand_eq_mutBorrow he hy
        rfl
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_cyclicMutBorrow he hy
        rfl
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_resBorrow he hy
        rfl
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_cyclicResBorrow he hy
        rfl
    · intro h
      rcases Value.mutBorrowId_eq_some_iff.mp h with
        ⟨α₀, α, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p, τ_c, w, rfl⟩ |
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f, rfl⟩ | ⟨Α_c, β₀, β, τ_f, τ_p, τs, rfl⟩
      · simp only [Value.expand, Value.mutBorrowId]
      · simp only [Value.expand, Value.mutBorrowId]
      · simp only [Value.expand, Value.mutBorrowId]
      · simp only [Value.expand, Value.mutBorrowId]
  cases h : y.mutBorrowId with
  | none =>
      cases h' : (y.expand s c).mutBorrowId with
      | none => rfl
      | some ℓ => rw [(key ℓ).mp h'] at h; cases h
  | some ℓ => exact (key ℓ).mpr h

/-! ### Environment well-formedness -/

/-- **Simplification preserves environment well-formedness** when every conditional
    guarded by `s` selects `c`. -/
theorem Value.expand_eq_box {s : SymbolId} {c : Bool} {y v : Value}
    (h : y.expand s c = .box v) (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀, y = .box v₀ ∧ v = v₀.expand s c := by
  cases y with
  | box w =>
      simp only [Value.expand, Value.box.injEq] at h
      exact ⟨w, rfl, h.symm⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h
theorem Value.expand_eq_deadMutBorrow {s : SymbolId} {c : Bool} {y v : Value}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    (h : y.expand s c = .deadMutBorrow α τ_p τ_c (some v))
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ τ_c₀ v₀, y = .deadMutBorrow α τ_p₀ τ_c₀ (some v₀) ∧ v = v₀.expand s c := by
  cases y with
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none =>
          simp only [Value.expand, Value.deadMutBorrow.injEq, reduceCtorEq, and_false] at h
      | some u =>
          simp only [Value.expand, Value.deadMutBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, -, rfl⟩ := h
          exact ⟨p', q', u, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_deadShrBorrow {s : SymbolId} {c : Bool} {y v : Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : y.expand s c = .deadShrBorrow α τ (some v))
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ₀ v₀, y = .deadShrBorrow α τ₀ (some v₀) ∧ v = v₀.expand s c := by
  cases y with
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none =>
          simp only [Value.expand, Value.deadShrBorrow.injEq, reduceCtorEq, and_false] at h
      | some u =>
          simp only [Value.expand, Value.deadShrBorrow.injEq, Option.some.injEq] at h
          obtain ⟨rfl, -, rfl⟩ := h
          exact ⟨τ', u, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_bot {s : SymbolId} {c : Bool} {y v : Value} {τ : BC.Value}
    (h : y.expand s c = .bot (some v) τ)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀, y = .bot (some v₀) τ ∧ v = v₀.expand s c := by
  cases y with
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, Value.bot.injEq, reduceCtorEq, false_and] at h
      | some u =>
          simp only [Value.expand, Value.bot.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨u, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_virtualMutLoan {s : SymbolId} {c : Bool} {y v : Value}
    {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : y.expand s c = .virtualMutLoan α₀ α v τ_f τs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀ τ_f₀ τs₀, y = .virtualMutLoan α₀ α v₀ τ_f₀ τs₀ ∧ v = v₀.expand s c := by
  cases y with
  | virtualMutLoan α₀' α' w f ts =>
      simp only [Value.expand, Value.virtualMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -⟩ := h
      exact ⟨w, f, ts, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_fakeMutLoan {s : SymbolId} {c : Bool} {y v : Value}
    {α : Option Lifetime}
    (h : y.expand s c = .fakeMutLoan α v)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ v₀, y = .fakeMutLoan α v₀ ∧ v = v₀.expand s c := by
  cases y with
  | fakeMutLoan α' w =>
      simp only [Value.expand, Value.fakeMutLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨w, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_activatedResBorrow {s : SymbolId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (h : y.expand s c = .activatedResBorrow α τ_p β τ_f v)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ τ_f₀ v₀, y = .activatedResBorrow α τ_p₀ β τ_f₀ v₀ ∧ v = v₀.expand s c := by
  cases y with
  | activatedResBorrow α' p' β' f' w =>
      simp only [Value.expand, Value.activatedResBorrow.injEq] at h
      obtain ⟨rfl, -, rfl, -, rfl⟩ := h
      exact ⟨p', f', w, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_activatedResLoan {s : SymbolId} {c : Bool} {y v : Value}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    (h : y.expand s c = .activatedResLoan α τ_p τ_c β τ_f v)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τ_p₀ τ_c₀ τ_f₀ v₀, y = .activatedResLoan α τ_p₀ τ_c₀ β τ_f₀ v₀ ∧
      v = v₀.expand s c := by
  cases y with
  | activatedResLoan α' p' q' β' f' w =>
      simp only [Value.expand, Value.activatedResLoan.injEq] at h
      obtain ⟨rfl, -, -, rfl, -, rfl⟩ := h
      exact ⟨p', q', f', w, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_tuple {s : SymbolId} {c : Bool} {y : Value} {vs : List Value}
    (h : y.expand s c = .tuple vs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ vs₀, y = .tuple vs₀ ∧ vs = vs₀.map (Value.expand s c) := by
  cases y with
  | tuple ws =>
      simp only [Value.expand, Value.tuple.injEq] at h
      exact ⟨ws, rfl, h.symm⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

theorem Value.expand_eq_adt {s : SymbolId} {c : Bool} {y : Value} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value}
    (h : y.expand s c = .adt T n cons αs? τs vs)
    (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ) :
    ∃ τs₀ vs₀, y = .adt T n cons αs? τs₀ vs₀ ∧ vs = vs₀.map (Value.expand s c) := by
  cases y with
  | adt T' n' cons' αs' τs' ws =>
      simp only [Value.expand, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl⟩ := h
      exact ⟨τs', ws, rfl, rfl⟩
  | ifThenElse s' b' w' τ' =>
      have hs : s ≠ s' := fun he => hy b' w' τ' (he ▸ rfl)
      simp only [Value.expand, hs, ↓reduceIte, reduceCtorEq] at h
  | deadMutBorrow α' p' q' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | deadShrBorrow α' τ' ow' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | bot ow' τ' =>
      cases ow' with
      | none => simp only [Value.expand, reduceCtorEq] at h
      | some u => simp only [Value.expand, reduceCtorEq] at h
  | _ => simp only [Value.expand, reduceCtorEq] at h

/-- Place evaluation from a value can first step through the conditionals guarded
    by `s` at its root. -/
theorem PlaceEval.stripGuard_lift {Γ : LftCtx} {Ω : Env} (s : SymbolId) (y : Value) :
    ∀ π : Path, ∃ π₁ : Path, ∀ {P : Projs} {k : Capa} {w : Value} {πe : Path},
      PlaceEval Γ Ω π₁ (y.stripGuard s) P k w πe → PlaceEval Γ Ω π y P k w πe := by
  induction y using Value.stripGuard.induct s with
  | case1 b' w τ ih =>
      intro π
      obtain ⟨π₁, hl⟩ := ih (π ++ [PathElem.ifThenElse])
      refine ⟨π₁, fun hp => .ifThenElse rfl (hl ?_)⟩
      simpa only [Value.stripGuard, ↓reduceIte] using hp
  | case2 s' b' w τ hs =>
      intro π
      refine ⟨π, fun hp => ?_⟩
      simpa only [Value.stripGuard, hs, ↓reduceIte] using hp
  | case3 v hv =>
      intro π
      have hstrip : v.stripGuard s = v := by
        rw [Value.stripGuard.eq_def]
        split
        · rename_i s' b' w τ
          exact absurd rfl (hv s' b' w τ)
        · rfl
      refine ⟨π, fun hp => ?_⟩
      rwa [hstrip] at hp

/-- **Place evaluation is pulled back along the simplification**: a walk of
    `Ω.expand s c` from a simplified value comes from a walk of `Ω` that
    re-enters the conditionals guarded by `s`, ending at an unguarded value. -/
theorem PlaceEval.of_expand {s : SymbolId} {c : Bool} {Γ : LftCtx} {Ω : Env}
    {π' πe : Path} {x w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Ω.expand s c) π' x P k w' πe) :
    ∀ {π : Path} {y : Value}, x = y.expand s c →
      ∃ w πe₀, PlaceEval Γ Ω π y P k w πe₀ ∧ w' = w.expand s c ∧
        ∀ b u τ, w ≠ .ifThenElse s b u τ := by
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
      obtain ⟨v₀, τ₀, hy₀, -, rfl, -⟩ :=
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
      obtain ⟨τ_p₀, v₀, hy₀, -, rfl⟩ :=
        Value.expand_eq_mutBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.deref]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .derefMutBorrow rfl rfl hk hp), hw, hng⟩
  | derefMutBorrowDerefCapa hv hP hk hle hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p₀, v₀, hy₀, -, rfl⟩ :=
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
  | enterDeadMutBorrow hv hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p₀, τ_c₀, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_deadMutBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.bot]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterDeadMutBorrow rfl hk hp), hw, hng⟩
  | enterDeadShrBorrow hv hk hin ih =>
      intro π y hx
      subst hv
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ₀, v₀, hy₀, rfl⟩ :=
        Value.expand_eq_deadShrBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.bot]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .enterDeadShrBorrow rfl hk hp), hw, hng⟩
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
      obtain ⟨τ_p₀, τ_c₀, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicMutBorrow hz.symm hzg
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
      obtain ⟨τ_f₀, τ_p₀, τs₀, hy₀, -, -, -⟩ :=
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

theorem Env.WellFormed.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead) {s : SymbolId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.WellFormed D Δ Γ (Ω.expand s c) allowDead := by
  have hD := hwf.declsWf
  have hsym : ∀ {name : String} {τ : BC.Value}, Δ.types name = some τ → τ.symbols = ∅ :=
    fun h => hwf.tyVarsWf.symbols h
  have hrd := fun {π : Path} {v : Value} (h : EnvRead Ω π v) =>
    Env.wellFormed_read_at hwf.bindingsWf h
  refine ⟨hD, hwf.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro p hp
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.WellFormed.expand hD hsym s c (hwf.bindingsWf q hq) (hg.mem hq)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_mutLoan hx.symm hy
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hrb, hrel⟩ := hwf.mlToMb hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_b, α_b₀, α_b, τ_p.expand s c, v_cur.expand s c, ?_,
      hrel.1, hrel.2.expand hD s c hwb.2.2.2⟩
    simpa only [Value.expand] using hrb.expand (s := s) (c := c)
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, v₀, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := hwf.mbToMl hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_l, vis, α_l₀, α_l, τ_f.expand s c,
      τs.map (BC.Value.expand s c), ?_, hrel.1, hrel.2.expand hD s c hwb.2.2.2⟩
    simpa only [Value.expand] using hrl.expand (s := s) (c := c)
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hrb, hty⟩ := hwf.cmlToCmb hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_b, β, τ_p.expand s c, τ_c.expand s c,
      v_c.expand s c, ?_, ?_⟩
    · simpa only [Value.expand] using hrb.expand (s := s) (c := c)
    · exact HasType.expand hD s c (hwb.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hrb) (e := .cycle) rfl) hty
  · intro π_b ℓ Α_c β τ_p τ_c v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τ_c₀, v₀, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwf.cmbToCml hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    refine ⟨Env.trPath s Ω π_l, vis, α, τ_f.expand s c,
      τs.map (BC.Value.expand s c), ?_, ?_⟩
    · simpa only [Value.expand] using hrl.expand (s := s) (c := c)
    · exact HasType.expand hD s c (hwb.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hry) (e := .cycle) rfl) hty
  · intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, v₀, τ_f₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_resLoan hx.symm hy
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b, τ_s_b, hrb, hp, hf⟩ := hwf.rlToRb hry
    have hwl := hrd hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwl hwb
    refine ⟨Env.trPath s Ω π_b, res_b, α_b, β_b, τ_p_b.expand s c,
      τ_f_b.expand s c, τ_s_b.map (BC.Value.expand s c), ?_,
      hp.expand hD s c hwl.2.2.2.2.2.2.2.2.2.1, hf.expand hD s c hwb.2.2.2.2.2.2.2.1⟩
    simpa only [Value.expand] using hrb.expand (s := s) (c := c)
  · intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, τ_f₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_resBorrow hx.symm hy
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ := hwf.rbToRl hry
    have hwl := hrd hrl
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwl hwb
    refine ⟨Env.trPath s Ω π_l, res, vis, α_l, β_l, τ_p_l.expand s c,
      τ_f_l.expand s c, τ_s_l.map (BC.Value.expand s c), v_c.expand s c, ?_,
      hp.expand hD s c hwl.2.2.2.2.2.2.2.2.2.1, hf.expand hD s c hwb.2.2.2.2.2.2.2.1⟩
    simpa only [Value.expand] using hrl.expand (s := s) (c := c)
  · intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    obtain ⟨π_b, β_b, τ_f_b, τ_p, τ_s_b, hrb, hty, hf⟩ := hwf.crlToCrb hry
    have hwl := hrd hry
    have hwb := hrd hrb
    simp only [Value.WellFormed] at hwl hwb
    refine ⟨Env.trPath s Ω π_b, β_b, τ_f_b.expand s c, τ_p.expand s c,
      τ_s_b.map (BC.Value.expand s c), ?_, ?_, hf.expand hD s c hwb.2.2.2.1⟩
    · simpa only [Value.expand] using hrb.expand (s := s) (c := c)
    · exact HasType.expand hD s c (hwl.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hry) (e := .loan) rfl) hty
  · intro π_b ℓ Α_c β₀ β_b τ_f_b τ_p τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResBorrow hx.symm hy
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, hty, hf⟩ := hwf.crbToCrl hry
    have hwl := hrd hrl
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwl hwb
    refine ⟨Env.trPath s Ω π_l, vis, β_l, τ_f_l.expand s c,
      τ_s_l.map (BC.Value.expand s c), v_c.expand s c, ?_, ?_,
      hf.expand hD s c hwb.2.2.2.1⟩
    · simpa only [Value.expand] using hrl.expand (s := s) (c := c)
    · exact HasType.expand hD s c (hwl.2.2.2.1.weak hD)
        (Value.GuardsAgree.child (hg.read hrl) (e := .loan) rfl) hty
  · have hjust : ∀ {π₀ : Path} {g : Lifetime},
        (∃ (π' : Path) (ℓ' : LoanId) (g' : Lifetime) (v' : Value) (P : Projs) (w : Value),
          EnvRead Ω π' (.shrLoan true ℓ' (some g') v') ∧
          BC.LftLe Γ (some g) (some g') ∧ BC.LftLive Γ g' ∧
          PlaceEval Γ Ω (π' ++ [PathElem.loan]) v' P (.deref g) w π₀) →
        ∃ (π' : Path) (ℓ' : LoanId) (g' : Lifetime) (v' : Value) (P : Projs) (w : Value),
          EnvRead (Ω.expand s c) π' (.shrLoan true ℓ' (some g') v') ∧
          BC.LftLe Γ (some g) (some g') ∧ BC.LftLive Γ g' ∧
          PlaceEval Γ (Ω.expand s c) (π' ++ [PathElem.loan]) v' P (.deref g) w
            (Env.trPath s Ω π₀) := by
      intro π₀ g ⟨π', ℓ', g', v', P, w, hl, hle, hlive, hp⟩
      have hstart : EnvRead Ω (π' ++ [PathElem.loan]) v' := hl.step rfl
      have hp' := hp.expand (s := s) (c := c) hstart
      rw [Env.trPath_step hl (fun _ _ _ he => by cases he) rfl] at hp'
      exact ⟨Env.trPath s Ω π', ℓ', g', v'.expand s c, P, w.expand s c,
        by simpa only [Value.expand] using hl.expand (s := s) (c := c), hle, hlive, hp'⟩
    constructor
    · intro π vis ℓ Α_c α τ_f τs g hr hg hlive
      obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
      obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
      exact hjust (hwf.cyclicSetJustified.1 hry hg hlive)
    · intro π ℓ Α_c β₀ β τ_f τ_p τs g hr hg hlive
      obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
      obtain ⟨τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl⟩ :=
        Value.expand_eq_cyclicResBorrow hx.symm hy
      exact hjust (hwf.cyclicSetJustified.2 hry hg hlive)
  · constructor
    · intro π_l vis ℓ Α_c α τ_f τs π' ℓ' g g' v' P w hr hl hlive hle hp
      obtain ⟨ρ, z, hrz, hz, hzg, -⟩ := EnvRead.of_expand hl
      obtain ⟨v₀, rfl, rfl⟩ := Value.expand_eq_shrLoan hz.symm hzg
      obtain ⟨w₀, q, hp₀, hw, hwg⟩ := hp.of_expand (π := ρ ++ [PathElem.loan]) rfl
      have hend := EnvRead.det (hp.read_endpoint hl.shrLoan_content) hr
      rw [hw] at hend
      obtain ⟨τ_f₀, τs₀, rfl, -, -⟩ := Value.expand_eq_cyclicMutLoan hend hwg
      exact hwf.cyclicSetComplete.1 (hp₀.read_endpoint hrz.shrLoan_content) hrz hlive hle hp₀
    · intro π_b ℓ Α_c β₀ β τ_f τ_p τs π' ℓ' g g' v' P w hr hl hlive hle hp
      obtain ⟨ρ, z, hrz, hz, hzg, -⟩ := EnvRead.of_expand hl
      obtain ⟨v₀, rfl, rfl⟩ := Value.expand_eq_shrLoan hz.symm hzg
      obtain ⟨w₀, q, hp₀, hw, hwg⟩ := hp.of_expand (π := ρ ++ [PathElem.loan]) rfl
      have hend := EnvRead.det (hp.read_endpoint hl.shrLoan_content) hr
      rw [hw] at hend
      obtain ⟨τ_f₀, τ_p₀, τs₀, rfl, -, -, -⟩ := Value.expand_eq_cyclicResBorrow hend hwg
      exact hwf.cyclicSetComplete.2 (hp₀.read_endpoint hrz.shrLoan_content) hrz hlive hle hp₀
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
    refine ⟨Env.trPath s Ω π_l, vis, β, v_l.expand s c, ?_, hle, ?_⟩
    · simpa only [Value.expand] using hrl.expand (s := s) (c := c)
    · exact hvt.expand hD hsym s c (hrd hstart) hwsb.2.2.1 (hg.read hstart)
  · intro π π' s' vis vis' v_lit v'_lit hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    rw [Value.expand_eq_lit hx.symm hy] at hry
    rw [Value.expand_eq_lit hx'.symm hy'] at hry'
    exact hwf.symbolicAgreement hry hry'
  · intro π π' s' v_lit vis b v τ hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    rw [Value.expand_eq_lit hx.symm hy] at hry
    obtain ⟨v₀, τ₀, rfl, -, -, -⟩ := Value.expand_eq_ifThenElse hx'.symm hy'
    exact hwf.symbolicConditionalAgreement hry hry'
  · intro π π' s' b b' v v' τ τ' hr hr'
    obtain ⟨π₀, y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
    obtain ⟨π₀', y', hry', hx', hy', -⟩ := EnvRead.of_expand hr'
    obtain ⟨v₀, τ₀, rfl, -, -, -⟩ := Value.expand_eq_ifThenElse hx.symm hy
    obtain ⟨v₀', τ₀', rfl, -, -, -⟩ := Value.expand_eq_ifThenElse hx'.symm hy'
    exact hwf.conditionalAgreement hry hry'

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
      (∃ α₀ α τ_p, v = .mutBorrow ℓ α₀ α τ_p v_c) ∨
      (∃ Α_c β τ_p τ_c, v = .cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c) ∨
      (∃ res α₀ α p vis β₀ β f ts, v = .resLoan res ℓ α₀ α p v_c vis β₀ β f ts) ∨
      (∃ vis Α_c β₀ β f ts, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts v_c) := by
  cases v with
  | mutBorrow | cyclicMutBorrow => simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, eq_comm]
  | resLoan | cyclicResLoan => simp [Value.toBorrowCurrent, eq_comm]
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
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
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse =>
      simp [Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_of_expand {s : SymbolId} {c : Bool} {y v : Value}
    {ℓ : LoanId} (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ)
    (h : (y.expand s c).toBorrowCurrent = some (ℓ, v)) :
    ∃ v₀, y.toBorrowCurrent = some (ℓ, v₀) ∧ v = v₀.expand s c := by
  rcases toBorrowCurrent_eq_some_iff.mp h with
    ⟨α₀, α, τ_p, he⟩ | ⟨Α_c, β, τ_p, τ_c, he⟩ | ⟨res, α₀, α, p, vis, β₀, β, f, ts, he⟩ |
    ⟨vis, Α_c, β₀, β, f, ts, he⟩
  · obtain ⟨_, v₀, rfl, -, rfl⟩ := Value.expand_eq_mutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicMutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, v₀, _, _, rfl, -, rfl, -, -⟩ := Value.expand_eq_resLoan he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicResLoan he hy
    exact ⟨v₀, rfl, rfl⟩

theorem Value.toMutOrCyclicLoan_of_expand {s : SymbolId} {c : Bool} {y : Value}
    {ℓ : LoanId} (hy : ∀ b w τ, y ≠ .ifThenElse s b w τ)
    (h : (y.expand s c).toMutOrCyclicLoan = some ℓ) :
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
    {ℓ ℓ' : LoanId} {n : Nat} (h : DirectBorrowDep (Ω.expand s c) ℓ ℓ' n) :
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
    {ℓ ℓ' : LoanId} {n : Nat} (h : BorrowDep (Ω.expand s c) ℓ ℓ' n) :
    BorrowDep Ω ℓ ℓ' n := by
  induction h with
  | single h => exact .single h.of_expand
  | trans hn _ _ ih₀ ih₁ => exact .trans hn ih₀ ih₁

theorem Env.BorrowDepAcyclic.expand {Ω : Env} (h : Ω.BorrowDepAcyclic) (s : SymbolId)
    (c : Bool) : (Ω.expand s c).BorrowDepAcyclic :=
  fun hd => h hd.of_expand

private theorem trPath_prefix {s : SymbolId} {Ω : Env} {π_b π_l : Path} {y : Value}
    {e : PathElem} {w : Value} (hrb : EnvRead Ω π_b y)
    (hy : ∀ b u τ, y ≠ .ifThenElse s b u τ) (hc : y.childAt e = some w)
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

theorem Env.ClosedCycles.expand {Ω : Env} (h : Ω.ClosedCycles) (s : SymbolId) (c : Bool) :
    (Ω.expand s c).ClosedCycles := by
  refine ⟨?_, ?_⟩
  · intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hrb, hp⟩ := h.1 hry
    refine ⟨Env.trPath s Ω π_b, β, τ_p.expand s c, τ_c.expand s c,
      v_c.expand s c, ?_, trPath_prefix hrb (fun _ _ _ he => by cases he) rfl hp⟩
    simpa only [Value.expand] using hrb.expand (s := s) (c := c)
  · intro π_b ℓ Α_c β₀ β_b τ_b τ_p τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResBorrow hx.symm hy
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hrl, hp⟩ := h.2 hry
    refine ⟨Env.trPath s Ω π_l, vis, β, τ_f.expand s c, τs'.map (BC.Value.expand s c),
      v_c.expand s c, ?_, trPath_prefix hrl (fun _ _ _ he => by cases he) rfl hp⟩
    simpa only [Value.expand] using hrl.expand (s := s) (c := c)

/-- **Simplification preserves the full simulation invariant** when every
    conditional guarded by `s` selects `c`. -/
theorem Env.SimInvariant.expand {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {s : SymbolId} {c : Bool}
    (hg : Ω.GuardsAgree s c) :
    Env.SimInvariant D Δ Γ [] (Ω.expand s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwal.declsWf
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [Env.consAnonList_nil]
    refine ⟨hwal.toWellFormed.expand hg, ?_⟩
    intro p hp
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.AllValidLifetimes.expand s c q.2 (hwal.allLive q hq)
  · intro b v hp hb
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hinv.core.anonDroppable hq hb).expand hD s c
      ((hwal.bindingsWf q hq).weak hD) (hg.mem hq)
  · intro p hp
    rw [Env.expand_outFrames, Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := hinv.core.outerFrozen q hq
    unfold Value.FrozenLifetimes at hq' ⊢
    rw [Value.eraseHidden_expand]
    exact Value.AllValidLifetimes.expand s c _ hq'
  · have h := hinv.closedCycles
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expand s c
  · have h : (Env.consAnonList [] Ω).BorrowDepAcyclic := hinv.borrowDepAcyclic
    rw [Env.consAnonList_nil] at h ⊢
    unfold Env.BorrowDepAcyclic
    intro ℓ n hd
    exact h hd.of_expand

end BorrowCheck.LLBCA

end
