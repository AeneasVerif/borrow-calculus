/-
  Conditional simplification preserves the simulation invariant
  (doc/Proofs/llbca.typ, Eval-Switch-Symbolic): environment reads are
  transported along the path translation `Value.trProjs`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitHeaderWf
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.ExpandTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Defs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchSkel
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandLandingKit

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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadMutBorrow α' τ'_p_0 p' τ'_c_0 q' o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some _ => simp only [Value.expandFn, reduceCtorEq] at h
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
  | deadShrBorrow α' τ'₀ τ' o =>
      cases o with
      | none => simp only [Value.expandFn, reduceCtorEq] at h
      | some _ => simp only [Value.expandFn, reduceCtorEq] at h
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

theorem Value.expand_eq_pinnedMutBorrow {s : SymbolicId} {c : Bool} {y : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty}
    {v_c : Value}
    (h : y.expandFn s c = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ τ_p₀_0 τ_p₀ τ_c₀ v₀,
      y = .pinnedMutBorrow ℓ α₀ β_c τ_p₀_0 τ_p₀ τ_c₀ v₀ ∧
      τ_p_0 = τ_p₀_0.expandFn s c ∧ τ_p = τ_p₀.expandFn s c ∧
      τ_c = τ_c₀.expandFn s c ∧ v_c = v₀.expandFn s c := by
  cases y with
  | pinnedMutBorrow ℓ' α₀' β' τ'_p_0 p q w =>
      simp only [Value.expandFn, Value.pinnedMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨τ'_p_0, p, q, w, rfl, rfl, rfl, rfl, rfl⟩
  | cyclicMutBorrow =>
      simp only [Value.expandFn, reduceCtorEq] at h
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | pinnedMutBorrow =>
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
  | derefPinnedMutBorrow hv hP hk hin ih =>
      subst hv; subst hP
      have hih := ih (hr.step (e := .deref) rfl)
      rw [Env.trPath_step hr (fun _ _ _ _ he => by cases he) rfl] at hih
      simp only [Value.expandFn]
      exact .derefPinnedMutBorrow rfl rfl hk hih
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
      rename_i π₀ π₁ υ_f w₀ T n cons αs τs υs ηs ζ φ f Q k₀
      have hc : (Value.adt T n cons αs τs υs ηs ζ φ).childAt (.field f) = some υ_f := by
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
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f₀, τ_f, he⟩ | ⟨Α_c, β₀, β, τ_f₀, τ_f, τ_p, τs, he⟩ |
        ⟨α₀, β_c, τ_p₀, τ_p, τ_c, w, he⟩
      · obtain ⟨_, _, _, rfl, -, -, -⟩ := Value.expand_eq_mutBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, _, rfl, -, -, -, -, -⟩ := Value.expand_eq_cyclicMutBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_cyclicResBorrow he hy
        rfl
      · obtain ⟨_, _, _, _, rfl, -, -, -, -⟩ := Value.expand_eq_pinnedMutBorrow he hy
        rfl
    · intro h
      rcases Value.mutBorrowId_eq_some_iff.mp h with
        ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
        ⟨res, α₀, α, τ_p, τs, β₀, β, τ_f₀, τ_f, rfl⟩ | ⟨Α_c, β₀, β, τ_f₀, τ_f, τ_p, τs, rfl⟩ |
        ⟨α₀, β_c, τ_p₀, τ_p, τ_c, w, rfl⟩
      · simp only [Value.expandFn, Value.mutBorrowId]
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
    {cons : Bool} {αs? : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value}
    (h : y.expandFn s c = .adt T n cons αs? τs vs ηs ζ φ)
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) :
    ∃ αs₀ τs₀ vs₀, y = .adt T n cons αs₀ τs₀ vs₀ ηs ζ φ ∧ vs = vs₀.map (Value.expandFn s c) := by
  cases y with
  | adt T' n' cons' αs' τs' ws ηs' ζ' φ' =>
      simp only [Value.expandFn, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨αs', τs', ws, rfl, rfl⟩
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
  | derefPinnedMutBorrow hv hP hk hin ih =>
      intro π y hx
      subst hv hP
      obtain ⟨π₁, hl⟩ := PlaceEval.stripGuard_lift (Γ := Γ) (Ω := Ω) s y π
      rw [← Value.expand_stripGuard] at hx
      obtain ⟨τ_p_00, τ_p₀, τ_c₀, v₀, hy₀, -, -, -, rfl⟩ :=
        Value.expand_eq_pinnedMutBorrow hx.symm (Value.stripGuard_ne s y)
      obtain ⟨w, πe₀, hp, hw, hng⟩ := ih (π := π₁ ++ [PathElem.deref]) rfl
      exact ⟨w, πe₀, hl (by rw [hy₀]; exact .derefPinnedMutBorrow rfl rfl hk hp), hw, hng⟩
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
      obtain ⟨αs₀, τs₀, vs₀, hy₀, rfl⟩ := Value.expand_eq_adt hx.symm (Value.stripGuard_ne s y)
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

mutual
theorem Value.hidden_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (v : Value), (v.expandFn s b).hidden = v.hidden
  | .var _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .box v => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.expandFn, Value.hidden, Value.hidden_expandFn s b v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.hidden, Values.hidden_map_expandFn s b vs]
  | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.hidden, Values.hidden_map_expandFn s b vs]
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.hidden, Value.hidden_expandFn s' b v]
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.hidden, Value.hidden_expandFn s b v]
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .cyclicMutLoan ..
  | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.hidden]

theorem Values.hidden_map_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (vs : List Value), Values.hidden (vs.map (Value.expandFn s b)) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.hidden, Value.hidden_expandFn s b v,
        Values.hidden_map_expandFn s b vs]
end

mutual
theorem Value.folds_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (v : Value), (v.expandFn s b).folds = v.folds
  | .var _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .box v => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.expandFn, Value.folds, Value.folds_expandFn s b v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.folds, Values.folds_map_expandFn s b vs]
  | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.folds, Values.folds_map_expandFn s b vs]
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.folds, Value.folds_expandFn s' b v]
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.folds, Value.folds_expandFn s b v]
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .cyclicMutLoan ..
  | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.folds]

theorem Values.folds_map_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (vs : List Value), Values.folds (vs.map (Value.expandFn s b)) = Values.folds vs
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.folds, Value.folds_expandFn s b v,
        Values.folds_map_expandFn s b vs]
end

theorem Env.hctx_expandFn {Γ : LftCtx} (s : SymbolicId) (b : Bool) (Ω : Env) :
    Env.hctx Γ (Ω.expandFn s b) = Env.hctx Γ Ω :=
  Env.hctx_eq_of_folds (by
    simp only [Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn])

mutual
/-- Expansion keeps the initial lifetimes: it only rewrites BC types and drops selected
    conditionals, which have the initial lifetimes of their payload. -/

theorem Value.initLfts_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (v : Value), (v.expandFn s b).initLfts = v.initLfts
  | .lit .. | .var .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _)
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .resBorrow .. | .cyclicResBorrow .. | .cyclicResLoan .. | .activatedResBorrow ..
  | .activatedResLoan .. | .bot none _ | .bot (some _) _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.initLfts]
  | .mutBorrow _ _ _ _ _ v | .fakeMutLoan _ v | .shrLoan _ _ _ v | .box v => by
      simp only [Value.expandFn, Value.initLfts, Value.initLfts_expandFn s b v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.initLfts, Value.initLfts_expandFn s b v]
  | .tuple vs => by
      simp only [Value.expandFn, Value.initLfts, Values.initLfts_map_expandFn s b vs]
  | .adt _ _ cons _ _ vs _ _ _ => by
      cases cons with
      | false | true =>
        simp only [Value.expandFn, Value.initLfts, Values.initLfts_map_expandFn s b vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.initLfts, Values.initLfts_map_expandFn s b vs,
        List.length_map]
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.initLfts, Value.initLfts_expandFn s' b v]
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.initLfts, Value.initLfts_expandFn s b v]

theorem Values.initLfts_map_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (vs : List Value), Values.initLfts (vs.map (Value.expandFn s b)) = Values.initLfts vs
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.initLfts, Value.initLfts_expandFn s b v,
        Values.initLfts_map_expandFn s b vs]
end

theorem Env.hidden_expandFn (s : SymbolicId) (b : Bool) (Ω : Env) :
    (Ω.expandFn s b).hidden = Ω.hidden := by
  simp only [Env.hidden, Env.expand_bindings, List.flatMap_map, Value.hidden_expandFn]

theorem BC.Ty.mem_lifetimes_expandFn (s : SymbolicId) (b : Bool) (τ : BC.Ty) :
    ∀ {a : Lifetime}, a ∈ (τ.expandFn s b).lifetimes → a ∈ τ.lifetimes := by
  induction τ using BC.Ty.induct with
  | lit => intro a h; simpa only [BC.Ty.expandFn] using h
  | var => intro a h; simpa only [BC.Ty.expandFn] using h
  | symbolic => intro a h; simpa only [BC.Ty.expandFn] using h
  | bot => intro a h; simpa only [BC.Ty.expandFn] using h
  | tuple τs ih =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, BC.Tys.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or, List.mem_map] at h ⊢
      obtain ⟨_, ⟨τ, hτ, rfl⟩, ha⟩ := h
      exact ⟨τ, hτ, ih τ hτ ha⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (ihp h))
      · exact Or.inr (ihc h)
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)
  | box τ ih =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes] at h ⊢
      exact ih h
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (ihp h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (ihf h)
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union] at h ⊢
      rcases h with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (ihp h))))
      · exact Or.inl (Or.inl (Or.inr (ihc h)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr (ihf h)
  | adt T αs τs ih =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union,
        BC.Tys.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or, List.mem_map] at h ⊢
      rcases h with h | ⟨_, ⟨τ, hτ, rfl⟩, ha⟩
      · exact Or.inl h
      · exact Or.inr ⟨τ, hτ, ih τ hτ ha⟩
  | cons T n τs υs ihτ ihυ =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, BC.Tys.mem_foldl_lifetimes_iff,
        Finset.notMem_empty, false_or, List.mem_map] at h ⊢
      obtain ⟨_, ⟨υ, hυ, rfl⟩, ha⟩ := h
      exact ⟨υ, hυ, ihυ υ hυ ha⟩
  | fnPtr n C τs τ ihs ih =>
      intro a h
      simp only [BC.Ty.expandFn, BC.Ty.lifetimes, Finset.mem_union,
        BC.Tys.mem_foldl_lifetimes_iff, Finset.notMem_empty, false_or, List.mem_map] at h ⊢
      rcases h with (h | ⟨_, ⟨τ', hτ', rfl⟩, ha⟩) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨τ', hτ', ihs τ' hτ' ha⟩)
      · exact Or.inr (ih h)
  | ifThenElse s' τ₀ τ₁ ih₀ ih₁ =>
      intro a h
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      by_cases hs : s = s'
      · subst hs
        cases b with
        | true =>
            simp only [BC.Ty.expandFn, ↓reduceIte] at h
            exact Or.inl (ih₀ h)
        | false =>
            simp only [BC.Ty.expandFn, ↓reduceIte, Bool.false_eq_true] at h
            exact Or.inr (ih₁ h)
      · simp only [BC.Ty.expandFn, hs, ↓reduceIte, BC.Ty.lifetimes, Finset.mem_union] at h
        rcases h with h | h
        · exact Or.inl (ih₀ h)
        · exact Or.inr (ih₁ h)
  | variants T τs V _ ihV =>
      intro a h
      rw [BC.Ty.expandFn_variants, BC.Ty.mem_lifetimes_variants] at h
      obtain ⟨υs', hυs', υ', hυ', ha⟩ := h
      obtain ⟨υs, h₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact BC.Ty.mem_lifetimes_variants.mpr ⟨υs, h₀, υ, hυ, ihV υs h₀ υ hυ ha⟩

mutual
theorem Value.anchorsHidden_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (v : Value), v.AnchorsHidden → (v.expandFn s b).AnchorsHidden
  | .var _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .box v => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Value.anchorsHidden_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Values.anchorsHidden_map_expandFn s b vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact fun h => ⟨h.1, Values.anchorsHidden_map_expandFn s b vs h.2⟩
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact Values.anchorsHidden_map_expandFn s b vs
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsHidden]
        exact Value.anchorsHidden_expandFn s' b v
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsHidden]
        exact Value.anchorsHidden_expandFn s b v
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) | .cyclicMutLoan ..
  | .bot (some _) _ => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact fun _ => trivial
  | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.AnchorsHidden]
      exact fun _ => trivial

theorem Values.anchorsHidden_map_expandFn (s : SymbolicId) (b : Bool) :
    ∀ (vs : List Value), Values.AnchorsHidden vs →
      Values.AnchorsHidden (vs.map (Value.expandFn s b))
  | [] => fun _ => trivial
  | v :: vs => fun h =>
      ⟨Value.anchorsHidden_expandFn s b v h.1, Values.anchorsHidden_map_expandFn s b vs h.2⟩
end

mutual
theorem Value.anchorsDead_expandFn (s : SymbolicId) (b : Bool) {Γ : LftCtx} :
    ∀ (v : Value), v.AnchorsDead Γ → (v.expandFn s b).AnchorsDead Γ
  | .var _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .box v => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Value.anchorsDead_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Values.anchorsDead_map_expandFn s b vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact fun h => ⟨h.1, Values.anchorsDead_map_expandFn s b vs h.2⟩
  | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact Values.anchorsDead_map_expandFn s b vs
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsDead]
        exact Value.anchorsDead_expandFn s' b v
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsDead]
        exact Value.anchorsDead_expandFn s b v
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .deadMutBorrow _ _ _ _ _ (some _) | .deadShrBorrow _ _ _ (some _) | .cyclicMutLoan ..
  | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. | .bot (some _) _ => by
      simp only [Value.expandFn, Value.AnchorsDead]
      exact fun _ => trivial

theorem Values.anchorsDead_map_expandFn (s : SymbolicId) (b : Bool) {Γ : LftCtx} :
    ∀ (vs : List Value), Values.AnchorsDead Γ vs →
      Values.AnchorsDead Γ (vs.map (Value.expandFn s b))
  | [] => fun _ => trivial
  | v :: vs => fun h =>
      ⟨Value.anchorsDead_expandFn s b v h.1, Values.anchorsDead_map_expandFn s b vs h.2⟩
end

mutual
theorem Value.anchorsContained_expandFn (s : SymbolicId) (b : Bool) {Γ : LftCtx} :
    ∀ (v : Value), v.AnchorsContained Γ → (v.expandFn s b).AnchorsContained Γ
  | .var _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .fakeMutLoan _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .shrLoan _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun h => ⟨Value.anchorsDead_expandFn s b v h.1, Value.anchorsContained_expandFn s b v h.2⟩
  | .box v => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .tuple vs => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Values.anchorsContained_map_expandFn s b vs
  | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Values.anchorsContained_map_expandFn s b vs
  | .bot (some v) _ => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact Value.anchorsContained_expandFn s b v
  | .ifThenElse s' _ v _ _ => by
      by_cases hs : s = s'
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsContained]
        exact Value.anchorsContained_expandFn s' b v
      · simp only [Value.expandFn, hs, ↓reduceIte, Value.AnchorsContained]
        exact Value.anchorsContained_expandFn s b v
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .cyclicMutLoan ..
  | .resBorrow .. | .cyclicResBorrow .. | .bot none _ | .fnPtr .. => by
      simp only [Value.expandFn, Value.AnchorsContained]
      exact fun _ => trivial

theorem Values.anchorsContained_map_expandFn (s : SymbolicId) (b : Bool) {Γ : LftCtx} :
    ∀ (vs : List Value), Values.AnchorsContained Γ vs →
      Values.AnchorsContained Γ (vs.map (Value.expandFn s b))
  | [] => fun _ => trivial
  | v :: vs => fun h =>
      ⟨Value.anchorsContained_expandFn s b v h.1, Values.anchorsContained_map_expandFn s b vs h.2⟩
end

/-- `hidden_wf` survives simplification under guard agreement. -/
theorem Env.HiddenWf.expandFn {Γ : LftCtx} {Ω : Env} (h : Env.HiddenWf Γ Ω) {s : SymbolicId}
    {c : Bool} (hg : Ω.GuardsAgree s c) : Env.HiddenWf Γ (Ω.expandFn s c) := by
  obtain ⟨hnd, hdisj, hnamed, hanc⟩ := h
  rw [Env.HiddenWf, Env.hidden_expandFn]
  refine ⟨hnd, hdisj, fun x v hm => ?_, fun b v hm => ?_⟩
  · rw [Env.expand_bindings] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    obtain ⟨hb, rfl⟩ := Prod.mk.inj he
    rw [Value.toBC_expand s c q.2 (hg.mem hq)]
    have hq' : (BC.Binder.named x, q.2) ∈ Ω.bindings := by
      rw [← hb]
      exact hq
    have h0 := hnamed x q.2 hq'
    ext a
    simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
    intro ha hl
    have : a ∈ Ω.hidden.toFinset ∩ q.2.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, BC.Ty.mem_lifetimes_expandFn s c _ hl⟩
    rw [h0] at this
    simp at this
  · rw [Env.expand_bindings] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Value.anchorsHidden_expandFn s c q.2 (hanc q.1 q.2 hq)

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
  have hhid : (Ω.expandFn s c).hidden = Ω.hidden := Env.hidden_expandFn s c Ω
  refine ⟨hD, hwf.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro p hp
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.WellFormed.expandFn hD hsym s c (hwf.bindingsWf q hq) (hal q hq) (hg.mem hq)
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_l vis ℓ α_l₀ α_l τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_mutLoan hx.symm hy
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hrb, hrel⟩ := hwf.mlToMbH hry
    rcases hrb with hrb | ⟨τ_c, hrb⟩
    · have hwb := hrd hrb
      simp only [Value.WellFormed] at hwb
      refine ⟨Env.trPath s Ω π_b, α_b₀, α_b, τ_p_0.expandFn s c, τ_p.expandFn s c,
        v_cur.expandFn s c, Or.inl ?_, hrel.1,
        hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed⟩
      simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
    · have hwb := hrd hrb
      simp only [Value.WellFormed] at hwb
      refine ⟨Env.trPath s Ω π_b, α_b₀, α_b, τ_p_0.expandFn s c, τ_p.expandFn s c,
        v_cur.expandFn s c, Or.inr ⟨τ_c.expandFn s c, ?_⟩, hrel.1,
        hrel.2.expandRec hD s c hwb.2.2.2.2.1.toL hwb.2.2.2.2.1.closed⟩
      simpa only [Value.expandFn] using hrb.expandFn (s := s) (c := c)
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p_00, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hrl, hrel⟩ := hwf.mbToMlH hry
    have hwb := hrd hry
    simp only [Value.WellFormed] at hwb
    have hvb := hvr hry
    have hvl := hvr hrl
    simp only [Value.AllValidLifetimes] at hvb hvl
    refine ⟨Env.trPath s Ω π_l, vis, α_l₀, α_l, τ_f.expandFn s c,
      τs.map (BC.Ty.expandFn s c), ?_, hrel.1,
      hrel.2.expandRec hD s c hwb.2.2.2.2.toL hwb.2.2.2.2.closed⟩
    simpa only [Value.expandFn] using hrl.expandFn (s := s) (c := c)
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_l vis ℓ Α_c α τ_f τs hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicMutLoan hx.symm hy
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hrb, hty⟩ := hwf.cmlToCmbH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α, τ_f, τs, hrl, hty⟩ := hwf.cmbToCmlH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_l res vis ℓ α₀ β₀ β_l α_l τ_p_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, v₀, τ_f₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_resLoan hx.symm hy
    obtain ⟨π_b, res_b, α_b, β_b, τ_p_b, τ_f_b_0, τ_f_b, τ_s_b, hrb, hp, hf⟩ :=
      hwf.rlToRbH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_b res_b ℓ α₀ α_b β₀ β_b τ_p_b τ_f_b_0 τ_f_b τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀, τs₀, τ_f_00, τ_f₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_resBorrow hx.symm hy
    obtain ⟨π_l, res, vis, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hp, hf⟩ := hwf.rbToRlH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_l vis ℓ Α_c β₀ β_l τ_f_l τ_s_l v_c hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f₀, τs₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    obtain ⟨π_b, β_b, τ_f_b_0, τ_f_b, τ_p, τ_s_b, hrb, hty, hf⟩ := hwf.crlToCrbH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_b ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p τ_s_b hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_f_00, τ_f₀, τ_p₀, τs₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_cyclicResBorrow hx.symm hy
    obtain ⟨π_l, vis, β_l, τ_f_l, τ_s_l, v_c, hrl, hty, hf⟩ := hwf.crbToCrlH hry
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
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    intro π_b ℓ α₀ τ₀ α τ hr
    obtain ⟨π₀, y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ₀', τ', rfl, rfl, rfl⟩ := Value.expand_eq_shrBorrow hx.symm hy
    obtain ⟨π_l, vis, β, v_l, hrl, hle, hvt⟩ := hwf.sbToSlH hry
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
      (∃ vis Α_c β₀ β f ts, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts v_c) ∨
      (∃ α₀ β_c τ_p_0 τ_p τ_c, v = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) := by
  cases v with
  | mutBorrow | cyclicMutBorrow | pinnedMutBorrow =>
      simp [Value.toBorrowCurrent, Value.toMutOrCyclicBorrow, eq_comm]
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
  | lit | fnPtr | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | variants | bot
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow | ifThenElse =>
      simp [Value.toMutOrCyclicLoan]

theorem Value.toBorrowCurrent_of_expand {s : SymbolicId} {c : Bool} {y v : Value}
    {ℓ : LoanId} (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ)
    (h : (y.expandFn s c).toBorrowCurrent = some (ℓ, v)) :
    ∃ v₀, y.toBorrowCurrent = some (ℓ, v₀) ∧ v = v₀.expandFn s c := by
  rcases toBorrowCurrent_eq_some_iff.mp h with
    ⟨α₀, α, τ_p₀, τ_p, he⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, he⟩ | ⟨res, α₀, α, p, vis, β₀, β, f, ts, he⟩ |
    ⟨vis, Α_c, β₀, β, f, ts, he⟩ | ⟨α₀, β_c, τ_p_0, τ_p, τ_c, he⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_mutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, _, _, v₀, rfl, -, -, -, -, rfl⟩ := Value.expand_eq_cyclicMutBorrow he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, v₀, _, _, rfl, -, rfl, -, -⟩ := Value.expand_eq_resLoan he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, v₀, rfl, -, -, rfl⟩ := Value.expand_eq_cyclicResLoan he hy
    exact ⟨v₀, rfl, rfl⟩
  · obtain ⟨_, _, _, v₀, rfl, -, -, -, rfl⟩ := Value.expand_eq_pinnedMutBorrow he hy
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

/-- Simplification keeps the converted children of a value that is not a conditional guarded
    by `s`. -/

theorem Value.visibleChildAt_expand (s : SymbolicId) (b : Bool) (v : Value) (e : PathElem)
    (hv : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ) :
    (v.expandFn s b).visibleChildAt e = (v.visibleChildAt e).map (Value.expandFn s b) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.expandFn, Value.visibleChildAt]
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.expandFn, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i => simp [Value.expandFn, Value.visibleChildAt]
          | deref | loan | bot | var | cycle | ifThenElse =>
              simp [Value.expandFn, Value.visibleChildAt]
      | false => simp [Value.expandFn, Value.visibleChildAt]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp [Value.expandFn, Value.visibleChildAt, hn]
          · simp [Value.expandFn, Value.visibleChildAt, hn]
      | deref | loan | bot | var | cycle | ifThenElse => simp [Value.expandFn, Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.expandFn, Value.visibleChildAt]
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandFn, Value.visibleChildAt]
      | false => simp [Value.expandFn, Value.visibleChildAt]
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.expandFn, Value.visibleChildAt]
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.expandFn, Value.visibleChildAt]
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.expandFn, Value.visibleChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandFn, Value.visibleChildAt]
  | ifThenElse s' b' w τ_i_0 τ =>
      have hs : s ≠ s' := fun he => hv b' w τ_i_0 τ (by rw [he])
      cases e with
      | ifThenElse => simp [Value.expandFn, Value.visibleChildAt, hs]
      | deref | loan | bot | var | cycle | field => simp [Value.expandFn, Value.visibleChildAt, hs]
  | bot o τ =>
      cases o with
      | none => simp [Value.expandFn, Value.visibleChildAt]
      | some u => simp [Value.expandFn, Value.visibleChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.expandFn, Value.visibleChildAt]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
    | cyclicResLoan | fnPtr =>
      simp [Value.expandFn, Value.visibleChildAt]

theorem Value.upToFoldedChildAt_expand (s : SymbolicId) (b : Bool) (v : Value) (e : PathElem)
    (hv : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ) :
    (v.expandFn s b).upToFoldedChildAt e = (v.upToFoldedChildAt e).map (Value.expandFn s b) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.expandFn, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.expandFn, Value.upToFoldedChildAt]
  | adt | variants =>
      cases e with
      | field i => simp [Value.expandFn, Value.upToFoldedChildAt]
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp [Value.expandFn, Value.upToFoldedChildAt]
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan => simp [Value.expandFn, Value.upToFoldedChildAt]
          | deref | bot | var | cycle | field | ifThenElse =>
              simp [Value.expandFn, Value.upToFoldedChildAt]
      | false => simp [Value.expandFn, Value.upToFoldedChildAt]
  | mutBorrow | box =>
      cases e with
      | deref => simp [Value.expandFn, Value.upToFoldedChildAt]
      | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandFn, Value.upToFoldedChildAt]
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan => simp [Value.expandFn, Value.upToFoldedChildAt]
      | deref | bot | var | cycle | field | ifThenElse =>
          simp [Value.expandFn, Value.upToFoldedChildAt]
  | ifThenElse s' b' w τ_i_0 τ =>
      have hs : s ≠ s' := fun he => hv b' w τ_i_0 τ (by rw [he])
      cases e with
      | ifThenElse => simp [Value.expandFn, Value.upToFoldedChildAt, hs]
      | deref | loan | bot | var | cycle | field =>
          simp [Value.expandFn, Value.upToFoldedChildAt, hs]
  | bot o τ =>
      cases o with
      | none => simp [Value.expandFn, Value.upToFoldedChildAt]
      | some u => simp [Value.expandFn, Value.upToFoldedChildAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.expandFn, Value.upToFoldedChildAt]
  | lit | var | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
    | cyclicResLoan | fnPtr =>
      simp [Value.expandFn, Value.upToFoldedChildAt]

/-- Simplification keeps visible paths visible, along the translated path. -/
theorem Value.VisibleAlong.expandFn {s : SymbolicId} {c : Bool} {v y : Value} {P : PathElems}
    (h : Read v P y) (hv : v.VisibleAlong P) :
    (v.expandFn s c).VisibleAlong (Value.trProjs s v P) := by
  induction P generalizing v with
  | nil => exact Value.visibleAlong_nil _
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      obtain ⟨w', hw', hvw⟩ := Value.visibleAlong_cons.mp hv
      obtain rfl : w' = w :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hw').symm.trans hw)
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard]
            simpa only [Value.expandFn, ↓reduceIte] using ih hr hvw
        | _ => simp [Value.childAt] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw]
        refine Value.visibleAlong_cons.mpr ⟨w'.expandFn s c, ?_, ih hr hvw⟩
        rw [Value.visibleChildAt_expand s c v e hne, hw']
        rfl

/-- A path whose translation is visible after simplification is visible before it: only guard
    conditionals, which are visible, are removed. -/

theorem Value.VisibleAlong.of_expandFn {s : SymbolicId} {c : Bool} {v y : Value} {P : PathElems}
    (h : Read v P y) (hv : (v.expandFn s c).VisibleAlong (Value.trProjs s v P)) :
    v.VisibleAlong P := by
  induction P generalizing v with
  | nil => exact Value.visibleAlong_nil _
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard] at hv
            simp only [Value.expandFn, ↓reduceIte] at hv
            exact ih hr hv
        | _ => simp [Value.childAt] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw] at hv
        obtain ⟨c', hc', hvc⟩ := Value.visibleAlong_cons.mp hv
        rw [Value.visibleChildAt_expand s c v e hne] at hc'
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hc'
        have hww : w' = w :=
          Option.some.inj ((Value.childAt_of_visibleChildAt hw').symm.trans hw)
        subst hww
        exact Value.visibleAlong_cons.mpr ⟨w', hw', ih hr hvc⟩

theorem Value.revealableChildAt_expand (s : SymbolicId) (b : Bool) (v : Value) (e : PathElem)
    (hv : ∀ b' w τ_i_0 τ, v ≠ .ifThenElse s b' w τ_i_0 τ) :
    (v.expandFn s b).revealableChildAt e = (v.revealableChildAt e).map (Value.expandFn s b) := by
  by_cases ha : ∃ a b₁ c d u, v = .activatedResBorrow a b₁ c d u
  · obtain ⟨a, b₁, c, d, u, rfl⟩ := ha
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse =>
      simp [Value.expandFn, Value.revealableChildAt, Value.upToFoldedChildAt]
  · have ha₀ : ∀ a b₁ c d u, v ≠ .activatedResBorrow a b₁ c d u :=
      fun a b₁ c d u h => ha ⟨a, b₁, c, d, u, h⟩
    have ha' : ∀ a b₁ c d u, v.expandFn s b ≠ .activatedResBorrow a b₁ c d u := by
      intro a b₁ c d u h
      cases v with
      | ifThenElse s' b' w τ0 τ =>
          by_cases hs : s = s'
          · subst hs
            exact hv _ _ _ _ rfl
          · simp [Value.expandFn, hs] at h
      | activatedResBorrow => exact ha₀ _ _ _ _ _ rfl
      | bot o τ =>
          cases o with | none | some => simp [Value.expandFn] at h
      | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
          cases o with | none | some => simp [Value.expandFn] at h
      | _ => simp [Value.expandFn] at h
    rw [Value.revealableChildAt_of_ne ha', Value.revealableChildAt_of_ne ha₀,
      Value.upToFoldedChildAt_expand s b v e hv]

/-- Revealability along the translation of a path, after simplification, is revealability along
    the path. -/

theorem Value.RevealableAlong.of_expandFn {s : SymbolicId} {c : Bool} {v y : Value}
    {P : PathElems} (h : Read v P y)
    (hv : (v.expandFn s c).RevealableAlong (Value.trProjs s v P)) : v.RevealableAlong P := by
  induction P generalizing v with
  | nil => exact Value.revealableAlong_nil _
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard] at hv
            simp only [Value.expandFn, ↓reduceIte] at hv
            exact Value.revealableAlong_cons.mpr ⟨u, rfl, ih hr hv⟩
        | _ => simp [Value.childAt] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw] at hv
        obtain ⟨c', hc', hvc⟩ := Value.revealableAlong_cons.mp hv
        rw [Value.revealableChildAt_expand s c v e hne] at hc'
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hc'
        have hww : w' = w :=
          Option.some.inj ((Value.childAt_of_revealableChildAt hw').symm.trans hw)
        subst hww
        exact Value.revealableAlong_cons.mpr ⟨w', hw', ih hr hvc⟩

/-- A folded ancestor without hidden lifetimes along the translation of a path, after
    simplification, is the simplification of one along the path. -/

theorem Value.foldedNotHiding_of_expandFn {s : SymbolicId} {c : Bool} {P : PathElems} :
    ∀ {v y : Value}, Read v P y →
    ∀ {Q' : PathElems} {k : Nat} {S' : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value},
      Value.trProjs s v P = Q' ++ .field k :: S' →
      Read (v.expandFn s c) Q' (.adt T n false αs τs υs ηs ζ φ) → υs[k]? = some υ →
      υ.VisibleAlong S' → (v.expandFn s c).VisibleAlongUpToFolded Q' →
      ∃ (Q : PathElems) (S : PathElems) (αs₀ : Option AdtHeader)
        (τs₀ : List BC.Ty) (υs₀ : List Value) (υ₀ : Value),
        P = Q ++ .field k :: S ∧ Read v Q (.adt T n false αs₀ τs₀ υs₀ ηs ζ φ) ∧
        υs₀[k]? = some υ₀ ∧ υ₀.VisibleAlong S ∧ v.VisibleAlongUpToFolded Q := by
  induction P with
  | nil =>
      intro v y _ Q' k S' T n αs τs υs ηs ζ φ υ htr
      simp [Value.trProjs] at htr
  | cons e P ih =>
      intro v y h Q' k S' T n αs τs υs ηs ζ φ υ htr hrd hυ hvυ hvq
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard] at htr
            simp only [Value.expandFn, ↓reduceIte] at hrd hvq
            obtain ⟨Q, S, αs₀, τs₀, υs₀, υ₀, rfl, hQ, hυ₀, hv₀, hvQ⟩ := ih hr htr hrd hυ hvυ hvq
            exact ⟨.ifThenElse :: Q, S, αs₀, τs₀, υs₀, υ₀, rfl,
              Read.cons_iff.mpr ⟨u, rfl, hQ⟩, hυ₀, hv₀,
              Value.visibleAlongUpToFolded_cons.mpr ⟨u, rfl, hvQ⟩⟩
        | _ => simp [Value.childAt] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw] at htr
        cases Q' with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at htr
            obtain ⟨rfl, hS'⟩ := htr
            have hv := Read.det hrd (.base rfl rfl)
            cases v with
            | adt T₀ n₀ cons₀ αs₀ τs₀ υs₀ ηs₀ ζ₀ φ₀ =>
                cases cons₀ with
                | true => simp [Value.expandFn] at hv
                | false =>
                    simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte,
                      Value.adt.injEq] at hv
                    obtain ⟨rfl, rfl, -, -, -, hυs, rfl, rfl, rfl⟩ := hv
                    simp only [Value.childAt] at hw
                    rw [hυs, List.getElem?_map, hw, Option.map_some, Option.some.injEq] at hυ
                    subst hυ hS'
                    exact ⟨[], P, αs₀, τs₀, υs₀, w, rfl, .base rfl rfl, hw,
                      Value.VisibleAlong.of_expandFn hr hvυ, Value.visibleAlongUpToFolded_nil _⟩
            | ifThenElse s' b' u τ_i_0 τ =>
                by_cases hs : s = s'
                · subst hs
                  exact absurd rfl (hne b' u τ_i_0 τ)
                · simp [Value.expandFn, hs] at hv
            | bot o τ =>
                cases o with
                | none => simp [Value.expandFn] at hv
                | some u => simp [Value.expandFn] at hv
            | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
                cases o with
                | none => simp [Value.expandFn] at hv
                | some u => simp [Value.expandFn] at hv
            | _ => simp [Value.expandFn] at hv
        | cons q Q'' =>
            simp only [List.cons_append, List.cons.injEq] at htr
            obtain ⟨rfl, htr'⟩ := htr
            obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hrd
            rw [Value.childAt_expand s c v e hne, hw, Option.map_some, Option.some.injEq] at hc'
            subst hc'
            obtain ⟨d, hd, hdQ⟩ := Value.visibleAlongUpToFolded_cons.mp hvq
            rw [Value.upToFoldedChildAt_expand s c v e hne] at hd
            obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hd
            obtain rfl : w' = w :=
              Option.some.inj ((Value.childAt_of_upToFoldedChildAt hw').symm.trans hw)
            obtain ⟨Q, S, αs₀, τs₀, υs₀, υ₀, rfl, hQ, hυ₀, hv₀, hvQ⟩ := ih hr htr' hcr hυ hvυ hdQ
            exact ⟨e :: Q, S, αs₀, τs₀, υs₀, υ₀, rfl, Read.cons_iff.mpr ⟨w', hw, hQ⟩, hυ₀, hv₀,
              Value.visibleAlongUpToFolded_cons.mpr ⟨w', hw', hvQ⟩⟩

/-- Simplification keeps visible paths visible, along the translated path. -/
theorem Env.VisiblePath.expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {π : Path} {y : Value}
    (hr : EnvRead Ω π y) (hv : Ω.VisiblePath π) :
    (Ω.expandFn s c).VisiblePath (Env.trPath s Ω π) := by
  obtain ⟨x, root, hget, hvis⟩ := hv
  cases hr with
  | @base root' hl hread =>
      have hroot : root' = root := by
        unfold Env.lookup at hl
        rw [hget] at hl
        exact (Option.some.inj hl).symm
      subst hroot
      refine ⟨x, root'.expandFn s c, ?_, ?_⟩
      · simp only [Env.trPath, Env.expand_bindings, List.getElem?_map, hget, Option.map_some]
      · simp only [Env.trPath, hl]
        exact Value.VisibleAlong.expandFn hread hvis

theorem Env.outsideCurFrame_expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {π : Path} :
    (Ω.expandFn s c).OutsideCurFrame (Env.trPath s Ω π) ↔ Ω.OutsideCurFrame π := by
  unfold Env.OutsideCurFrame
  rw [Env.expand_curFrame, Env.expand_bindings, List.length_map]
  rfl


/-- `outer_anchor` (stored form) across the switch expansion (round m151D; no row since round
    m166A): every outer root steps by `Value.AnchStep_m155I.expandFn_m166A` (the expansion is the
    identity on the skeleton of the peeled root), against `outer_frozen` of the target. -/
theorem Env.OuterAnchAtP_m160A.expandFn_m151D
    {K : Finset Lifetime} {Ω : Env} {s : SymbolicId} {c : Bool} (h : Env.OuterAnchAtP_m160A K Ω)
    (hfr : ∀ x v', (BC.Binder.named x, v') ∈ (Ω.expandFn s c).outFrames.bindings →
      v'.toBC.lifetimes ∪ v'.initLfts ⊆ K) :
    Env.OuterAnchAtP_m160A K (Ω.expandFn s c) := by
  intro x v' hm
  have hm' := hm
  rw [Env.expand_outFrames, Env.expand_bindings] at hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  obtain ⟨hb, rfl⟩ := Prod.mk.inj he
  have hq' : (BC.Binder.named x, q.2) ∈ Ω.outFrames.bindings := by
    rw [← hb]
    exact hq
  exact Value.AnchStep_m155I.expandFn_m166A s c q.2 _ (hfr x _ hm') (h x q.2 hq')

/-- Simplification preserves `outer_frozen`, `hidden_pinned`, `pinned_links` and
    `frozen_kill_steps`: it keeps the initial lifetimes, does not add lifetimes to the BC views,
    keeps the visible paths visible, and transports the typings. -/

theorem Env.selfrefFields_expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : LftCtx} {Ω : Env}
    (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (hof : Env.OuterFramesFrozen K Ω)
    (h : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsV1 D Δ Γ Ω) :
    Env.OuterFramesFrozen K (Ω.expandFn s c) ∧ Env.HiddenPinned Γ (Ω.expandFn s c) ∧
      Env.PinnedLinks D Δ Γ (Ω.expandFn s c) ∧ Env.FrozenKillStepsV1 D Δ Γ (Ω.expandFn s c) := by
  obtain ⟨hp, hl, hf⟩ := h
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hD := hwal.declsWf
  have hH := Env.hidden_expandFn s c Ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x v' hm
    rw [Env.expand_outFrames, Env.expand_bindings] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    obtain ⟨hb, rfl⟩ := Prod.mk.inj he
    have hq' : (BC.Binder.named x, q.2) ∈ Ω.outFrames.bindings := by
      rw [← hb]
      exact hq
    have h0 := hof x q.2 hq'
    rw [Value.toBC_expand s c q.2 (hg.outFrames hq), Value.initLfts_expandFn]
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact h0 (Finset.mem_union_left _ (BC.Ty.mem_lifetimes_expandFn s c _ ha))
    · exact h0 (Finset.mem_union_right _ ha)
  · intro x v' hm
    rw [Env.expand_bindings] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    obtain ⟨hb, rfl⟩ := Prod.mk.inj he
    have hq' : (BC.Binder.named x, q.2) ∈ Ω.bindings := by
      rw [← hb]
      exact hq
    rw [hH, Value.initLfts_expandFn, Env.prot_congr_perm (Ω' := Ω) rfl fun p => by
      simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
        Value.folds_expandFn]]
    exact hp x q.2 hq'
  · intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, τ_c₀, v₀, rfl, rfl, rfl, rfl, rfl⟩ :=
      Value.expand_eq_pinnedMutBorrow hx.symm hy
    obtain ⟨π_l, vis, α_l, τ_f, τs, hml, hs, ht⟩ := hl π' ℓ α₀ β_c τ_p₀_0 τ_p₀ τ_c₀ v₀ hry
    obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
    obtain ⟨p', P'⟩ := π'
    have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
    rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    refine ⟨Env.trPath s Ω π_l, vis, α_l, τ_f.expandFn s c, τs.map (BC.Ty.expandFn s c),
      ?_, ?_, ?_⟩
    · simpa only [Value.expandFn] using hml.expandFn (s := s) (c := c)
    · exact BC.Subtype.expandRec hD s c hs hwb.2.2.2.2.1.toL (hwb.2.2.2.2.1.closed _)
    · exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv ht
  · rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
    obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    rw [Env.prot_congr_perm rfl hA, hH, Env.outsideCurFrame_expandFn] at hcond
    have hfold₀ : ¬ Ω.InsideFoldedHidingChain π' α₀ := by
      refine fun hi => hfold (Env.InsideFoldedHidingChain.of_prefixReadsHeader
        (fun η h => by
          rwa [Env.chain_congr_perm (fun x => by rw [hH]) hA α₀])
        (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
      have htr := Env.trPath_append (s := s) hrQ (e :: S)
      have hπ' : π' = (⟨π'.pos, Q⟩ : Path) ++ (e :: S) := by
        obtain ⟨k, P⟩ := π'
        change P = Q ++ e :: S at hP
        subst hP
        rfl
      rw [← hπ'] at htr
      have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
        fun _ _ _ _ h => by cases h
      have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
        cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
        | none =>
            refine ⟨S, ?_⟩
            simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
        | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
      obtain ⟨R, hR⟩ := hcons
      refine ⟨(Env.trPath s Ω ⟨π'.pos, Q⟩).projs, e, R,
        (αs.map fun (αs, θ₀) => (αs, θ₀.expandFn s c)), τs.map (BC.Ty.expandFn s c),
        υs.map (Value.expandFn s c), ?_, ?_⟩
      · rw [htr, hR]
        rfl
      · have h₁ := EnvRead.expandFn (s := s) (c := c) hrQ
        simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte] at h₁
        exact h₁
    have hnh : (Ω.expandFn s c).InsideFoldedNotHiding (Env.trPath s Ω π') α₀ →
        Ω.InsideFoldedNotHiding π' α₀ := by
      rintro ⟨ρ, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, ⟨x, u, hu, hvu⟩, hrQ, hη, hυ,
        hvυ⟩
      cases hry with
      | @base root hl hread =>
          obtain ⟨ρp, Q'⟩ := ρ
          change ρp = π'.pos at hpos
          subst hpos
          have htr : Value.trProjs s root π'.projs = Q' ++ .field k :: S' := by
            have h₀ : (Env.trPath s Ω π').projs = Value.trProjs s root π'.projs := by
              simp only [Env.trPath, hl]
            rw [← h₀]
            exact hQ
          cases hrQ with
          | @base root' hl' hread' =>
              change (Ω.expandFn s c).lookup π'.pos = some root' at hl'
              rw [Env.lookup_expand, hl, Option.map_some, Option.some.injEq] at hl'
              subst hl'
              obtain ⟨b, r, hbr, hlr⟩ : ∃ b r, Ω.bindings[π'.pos]? = some (b, r) ∧ r = root := by
                unfold Env.lookup at hl
                obtain ⟨⟨b, r⟩, hbr, hlr⟩ := Option.map_eq_some_iff.mp hl
                exact ⟨b, r, hbr, hlr⟩
              subst hlr
              change (Ω.expandFn s c).bindings[π'.pos]? = _ at hu
              rw [Env.expand_bindings, List.getElem?_map, hbr, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hu
              obtain ⟨rfl, rfl⟩ := hu
              obtain ⟨Q, S, αs₀, τs₀, υs₀, υ₀, hP, hQr, hυ₀, hv₀, hvQ⟩ :=
                Value.foldedNotHiding_of_expandFn hread htr hread' hυ hvυ hvu
              exact ⟨⟨π'.pos, Q⟩, k, S, T, n, αs₀, τs₀, υs₀, ηs, ζ, φ, υ₀, rfl, hP,
                ⟨x, r, hbr, hvQ⟩, .base hl hQr, hη, hυ₀, hv₀⟩
    obtain ⟨hn, hs⟩ := hf π' ℓ α₀ α τ_p₀_0 τ_p₀ v₀
      ⟨hry, fun hv => hnv (Env.VisiblePath.expandFn hry hv), hcond, hfold₀⟩
    obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
    obtain ⟨p', P'⟩ := π'
    have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    exact ⟨fun hα => HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv (hn (hα.imp_right hnh)),
      fun hα => HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv (hs hα)⟩

/-- `Env.selfrefFields_expandFn` for the held v2 body: the v2 deltas (R) and (O) over the v1 body
    (`Env.FrozenKillStepsHeld2.of_v1_zero`). -/

theorem Env.FrozenKillStepsHeld2.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.expandFn s c))
    (H : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.expandFn s c) := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hD := hwal.declsWf
  have hH := Env.hidden_expandFn s c Ω
  refine .of_v1_zero hfks (fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hcond hfold hrev => ?_)
    (fun π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, ho, hh, hfr⟩ => ?_)
  · obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    rw [Env.prot_congr_perm rfl hA, hH] at hcond
    have hfold₀ : ¬ Ω.InsideFoldedHidingChain π' α₀ := by
      refine fun hi => hfold (Env.InsideFoldedHidingChain.of_prefixReadsHeader
        (fun η h => by
          rwa [Env.chain_congr_perm (fun x => by rw [hH]) hA α₀])
        (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi)
      have htr := Env.trPath_append (s := s) hrQ (e :: S)
      have hπ' : π' = (⟨π'.pos, Q⟩ : Path) ++ (e :: S) := by
        obtain ⟨k, P⟩ := π'
        change P = Q ++ e :: S at hP
        subst hP
        rfl
      rw [← hπ'] at htr
      have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
        fun _ _ _ _ h => by cases h
      have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
        cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
        | none =>
            refine ⟨S, ?_⟩
            simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
        | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
      obtain ⟨R, hR⟩ := hcons
      refine ⟨(Env.trPath s Ω ⟨π'.pos, Q⟩).projs, e, R,
        (αs.map fun (αs, θ₀) => (αs, θ₀.expandFn s c)), τs.map (BC.Ty.expandFn s c),
        υs.map (Value.expandFn s c), ?_, ?_⟩
      · rw [htr, hR]
        rfl
      · have h₁ := EnvRead.expandFn (s := s) (c := c) hrQ
        simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte] at h₁
        exact h₁
    have hrev₀ : Ω.RevealablePath π' := by
      obtain ⟨x, u, hu, hR⟩ := hrev
      cases hry with
      | @base root hl hread =>
          obtain ⟨⟨b, r⟩, hbr, hlr⟩ := Option.map_eq_some_iff.mp hl
          change r = root at hlr
          subst hlr
          have hbr' : Ω.bindings[π'.pos]? = some (b, r) := hbr
          change (Ω.expandFn s c).bindings[π'.pos]? = _ at hu
          rw [Env.expand_bindings, List.getElem?_map, hbr', Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hu
          obtain ⟨rfl, rfl⟩ := hu
          have h₀ : (Env.trPath s Ω π').projs = Value.trProjs s r π'.projs := by
            simp only [Env.trPath, hl]
          rw [h₀] at hR
          exact ⟨x, r, hbr', Value.RevealableAlong.of_expandFn hread hR⟩
    have hh₀ : α₀ ∈ Ω.hidden.toFinset := (Finset.mem_sdiff.mp hcond).1
    have ht := (H.main π' ℓ α₀ α τ_p₀_0 τ_p₀ v₀ hry
      (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) (.inl hcond) hfold₀).1
      (.inr (.inr (.inr ⟨hh₀, .inl hrev₀⟩)))
    obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
    obtain ⟨p', P'⟩ := π'
    have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv ht
  · obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
    obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
    rw [hH] at hh hfr
    have ht := H.outer π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ ⟨hry,
      fun hv => hnv (Env.VisiblePath.expandFn hry hv), Env.outsideCurFrame_expandFn.mp ho,
      hh, hfr⟩
    obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
    obtain ⟨p', P'⟩ := π'
    have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv ht

theorem Value.isContentContainer_of_expandFn {s : SymbolicId} {c : Bool} {y : Value}
    (hy : ∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ)
    (h : (y.expandFn s c).IsContentContainer) : y.IsContentContainer := by
  cases y with
  | ifThenElse s' b w τ_i_0 τ =>
      by_cases hs : s' = s
      · subst hs
        exact absurd rfl (hy b w τ_i_0 τ)
      · simp [Value.expandFn, Ne.symm hs, Value.IsContentContainer] at h
  | bot o τ => cases o with | _ => simp_all [Value.expandFn, Value.IsContentContainer]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with | none | some => simp_all [Value.expandFn, Value.IsContentContainer]
  | adt T n cons =>
      cases cons with
      | false | true => simp_all [Value.expandFn, Value.IsContentContainer]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | box | variants | fnPtr =>
      simp_all [Value.expandFn, Value.IsContentContainer]

theorem Value.hardInitLfts_expandFn {s : SymbolicId} {c : Bool} {u : Value}
    (hu : ∀ b w τ_i_0 τ, u ≠ .ifThenElse s b w τ_i_0 τ) :
    (u.expandFn s c).hardInitLfts = u.hardInitLfts := by
  cases u with
  | ifThenElse s' b w τ_i_0 τ =>
      by_cases hs : s' = s
      · subst hs
        exact absurd rfl (hu b w τ_i_0 τ)
      · simp [Value.expandFn, Ne.symm hs, Value.hardInitLfts]
  | bot o τ => cases o with | none | some => simp [Value.expandFn, Value.hardInitLfts]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp [Value.expandFn, Value.hardInitLfts]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
      simp [Value.expandFn, Value.hardInitLfts]

theorem Value.forgetSourceAt_none_of_expandFn {s : SymbolicId} {c : Bool} {v : Value}
    {e : PathElem} (hv : ∀ b w τ_i_0 τ, v ≠ .ifThenElse s b w τ_i_0 τ)
    (h : (v.expandFn s c).forgetSourceAt e = none) : v.forgetSourceAt e = none := by
  cases v with
  | ifThenElse s' b w τ_i_0 τ => rfl
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.expandFn, Value.forgetSourceAt]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.expandFn, Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp_all [Value.expandFn, Value.forgetSourceAt]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.expandFn, Value.forgetSourceAt]

/-- A path whose translation crosses no forgettability source after simplification crosses
    none before it: the removed guard conditionals are no sources. -/

theorem Value.ForgetFreeAlong.of_expandFn {s : SymbolicId} {c : Bool} {v y : Value}
    {P : PathElems} (h : Read v P y)
    (hv : (v.expandFn s c).ForgetFreeAlong (Value.trProjs s v P)) : v.ForgetFreeAlong P := by
  induction P generalizing v with
  | nil => trivial
  | cons e P ih =>
      obtain ⟨w, hw, hr⟩ := Read.cons_iff.mp h
      by_cases hg : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hg
        cases e with
        | ifThenElse =>
            simp only [Value.childAt, Option.some.injEq] at hw
            subst hw
            rw [Value.trProjs_cons_guard] at hv
            simp only [Value.expandFn, ↓reduceIte] at hv
            refine ⟨rfl, fun d hd => ?_⟩
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact ih hr hv
        | _ => simp [Value.childAt] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hg ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw] at hv
        obtain ⟨hfs, hch⟩ := hv
        refine ⟨Value.forgetSourceAt_none_of_expandFn hne hfs, fun d hd => ?_⟩
        obtain rfl : w = d := Option.some.inj (hw.symm.trans hd)
        exact ih hr (hch _ (by rw [Value.childAt_expand s c v e hne, hw]; rfl))

/-- **Simplification keeps `outer_revealed_covered`**: it removes guard conditionals only, so a
    read of the target is the image of a read of the source along the translated path, with the
    same heads; the covers are mapped by `BC.Forgettable.expandRec`. -/

theorem Env.OuterRevealedCovered.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {s : SymbolicId} {c : Bool} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hwal : Env.WellFormedAndLive D Δ Γ Ω) (hg : Ω.GuardsAgree s c) :
    Env.OuterRevealedCovered D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro x r' Q₀' e R' y' c' u' hmem hvis hy' hct hyc hu hfree hmb ⟨a, ha, hfz, hh⟩
  rw [Env.expand_outFrames, Env.expand_bindings] at hmem
  obtain ⟨⟨b, r⟩, hq, he⟩ := List.mem_map.mp hmem
  obtain ⟨hb, rfl⟩ := Prod.mk.inj he
  have hmem₀ : (BC.Binder.named x, r) ∈ Ω.outFrames.bindings := by
    simp only at hb
    rw [← hb]
    exact hq
  obtain ⟨Q₀, y, hy, rfl, hyng, htrQ⟩ := Read.of_expand_tr hy'
  have hvis₀ : r.VisibleAlong Q₀ := Value.VisibleAlong.of_expandFn hy (htrQ ▸ hvis)
  have hct₀ := Value.isContentContainer_of_expandFn hyng hct
  rw [Value.childAt_expand s c y e hyng] at hyc
  obtain ⟨d, hyd, rfl⟩ := Option.map_eq_some_iff.mp hyc
  obtain ⟨R, u, hu₀, rfl, hung, htrR⟩ := Read.of_expand_tr hu
  have hfree₀ : r.ForgetFreeAlong (Q₀ ++ e :: R) := by
    apply Value.ForgetFreeAlong.of_expandFn (hy.append (Read.cons_iff.mpr ⟨d, hyd, hu₀⟩))
    rw [Value.trProjs_append hy, Value.trProjs_cons_of_ne hyng hyd, htrQ, htrR]
    exact hfree
  have hmb₀ : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w hu'
    subst hu'
    exact hmb ℓ α₀ α (τ_p_0.expandFn s c) (τ_p.expandFn s c) (w.expandFn s c)
      (by simp [Value.expandFn])
  rw [Value.hardInitLfts_expandFn hung] at ha
  rw [Env.hidden_expandFn] at hh
  obtain ⟨R₁, R₂, w, hR, hw₁, Α, inside, hf⟩ :=
    h x r Q₀ e R y d u hmem₀ hvis₀ hy hct₀ hyd hu₀ hfree₀ hmb₀ ⟨a, ha, hfz, hh⟩
  obtain ⟨i, hri⟩ := Env.OuterRevealedCovered.envRead hmem₀ hy hyd hw₁
  have hgw : w.GuardsAgree s c := hg.read hri
  obtain ⟨Αw, hwfw⟩ := hwal.toWellFormed.wellFormed_read_hctx hri
  refine ⟨Value.trProjs s d R₁, Value.trProjs s w R₂, w.expandFn s c, ?_, hw₁.expandFn, Α,
    inside, ?_⟩
  · rw [← htrR, hR, Value.trProjs_append hw₁]
  · rw [(Env.hctx_expandFn (Γ := Γ) s c Ω), Value.toBC_expand s c w hgw]
    exact BC.Forgettable.expandRec hD s c hf (hwfw.weak hD).toBCWF.toL
      (hwfw.weak hD).toBC_closed

/-- Simplification keeps `var_frozen`: a type-variable payload of the simplified environment is
    the simplification of a payload of the original (`Read.of_expand_tr`). -/

theorem Env.VarPayloadsFrozen.expandFn {Γ : LftCtx} {Ω : Env} (s : SymbolicId) (c : Bool)
    (h : Env.VarPayloadsFrozen Γ Ω) : Env.VarPayloadsFrozen Γ (Ω.expandFn s c) := by
  intro b hb P name w hr
  rw [Env.expand_bindings, List.mem_map] at hb
  obtain ⟨⟨b₀, v⟩, hv, rfl⟩ := hb
  obtain ⟨P', y, hy, hx, hng, -⟩ := Read.of_expand_tr hr
  cases y with
  | var name' w₀ =>
      simp only [Value.expandFn, Value.var.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Value.Frozen.expandFn s c w₀ (h _ hv hy)
  | ifThenElse s' b' w' τ₀ τ =>
      by_cases hs : s' = s
      · subst hs; exact (hng b' w' τ₀ τ rfl).elim
      · simp [Value.expandFn, Ne.symm hs] at hx
  | bot v τ =>
      cases v with | none | some => simp [Value.expandFn] at hx
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with | none | some => simp [Value.expandFn] at hx
  | _ => simp [Value.expandFn] at hx

/-- A value that blocks pinning still blocks it after simplification. -/
theorem Value.PinBlocks.expandFn {H : Lifetime → Prop} {s : SymbolicId} {c : Bool} {y : Value}
    (hy : y.PinBlocks H) : (y.expandFn s c).PinBlocks H := by
  cases y with
  | bot v τ =>
      cases v with | none | some => simp [Value.expandFn, Value.PinBlocks]
  | resLoan res =>
      cases res with
      | false | true =>
        simp_all [Value.expandFn, Value.PinBlocks, Value.ownHidden,
      Value.foldInfo]
  | ifThenElse => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hy
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none | some =>
          simp_all [Value.expandFn, Value.PinBlocks]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
    | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | variants | fnPtr =>
      simp_all [Value.expandFn, Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- Pinnable paths of a simplified value come from pinnable paths of the original. -/
theorem Value.PinnableAlong.of_expandFn {H : Lifetime → Prop} {s : SymbolicId} {c : Bool}
    {v : Value} {P : PathElems}
    (h : (v.expandFn s c).PinnableAlong H (Value.trProjs s v P)) : v.PinnableAlong H P := by
  intro P₁ e P₂ w hP hr hblk
  subst hP
  by_cases hg : ∃ b w' τ_i_0 τ, w = .ifThenElse s b w' τ_i_0 τ
  · obtain ⟨b, w', τ_i_0, τ, rfl⟩ := hg
    simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hblk
  · have hng : ∀ b w' τ_i_0 τ, w ≠ .ifThenElse s b w' τ_i_0 τ := fun b w' τ_i_0 τ he =>
      hg ⟨b, w', τ_i_0, τ, he⟩
    rw [Value.trProjs_append hr] at h
    obtain ⟨rest, htr⟩ : ∃ rest, Value.trProjs s w (e :: P₂) = e :: rest := by
      cases hc : w.childAt e with | none | some => simp [Value.trProjs, hc, Value.isGuard_false hng]
    rw [htr] at h
    exact h _ e _ _ rfl hr.expandFn hblk.expandFn

/-- Pinnable paths of the simplified environment come from pinnable paths of the original. -/
theorem Env.PinnablePath.of_expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {α₀ : Lifetime}
    {π : Path} (h : (Ω.expandFn s c).PinnablePath α₀ (Env.trPath s Ω π)) :
    Ω.PinnablePath α₀ π := by
  obtain ⟨x, root', hb', hp⟩ := h
  rw [Env.trPath_pos, Env.expand_bindings, List.getElem?_map] at hb'
  obtain ⟨⟨b, root⟩, hroot, he⟩ := Option.map_eq_some_iff.mp hb'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hroot]
  have hc : (Ω.expandFn s c).chain α₀ = Ω.chain α₀ :=
    Env.chain_congr (Env.hidden_expandFn s c Ω)
      (by simp [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
        Value.folds_expandFn]) α₀
  refine ⟨x, root, hroot, Value.PinnableAlong.of_expandFn (s := s) (c := c) ?_⟩
  have hpr : (Env.trPath s Ω π).projs = Value.trProjs s root π.projs := by
    simp only [Env.trPath, hl]
  rw [hpr, hc] at hp
  exact hp

/-- **L7.2 across simplification**: borrows of the simplified environment come from borrows of
    the original with the same loan and initial lifetime; the hidden lifetimes and anchor pairs
    are unchanged. -/

theorem Env.HiddenPinned2.expandFn {Γ : BC.LftCtx} {Ω : Env} (s : SymbolicId) (c : Bool)
    (h : Env.HiddenPinned2 Γ Ω) : Env.HiddenPinned2 Γ (Ω.expandFn s c) := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα₀
  obtain ⟨π', y, hr', hx, hng, rfl⟩ := EnvRead.of_expand hr
  have hP : Env.prot Γ Ω = Env.prot Γ (Ω.expandFn s c) :=
    Env.prot_congr rfl (Env.hidden_expandFn s c Ω).symm
      (by simp [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
        Value.folds_expandFn])
  rw [← hP]
  rw [Env.hidden_expandFn] at hα₀
  cases y with
  | mutBorrow ℓ' α₀' α' τ₀' τ' w' =>
      simp only [Value.expandFn, Value.mutBorrow.injEq] at hx
      obtain ⟨rfl, rfl, -, -, -, -⟩ := hx
      exact h π' ℓ α₀ α' τ₀' τ' w' hr' hpin.of_expandFn hα₀
  | ifThenElse s' b' w' τ₀ τ =>
      by_cases hs : s' = s
      · subst hs; exact (hng b' w' τ₀ τ rfl).elim
      · simp [Value.expandFn, Ne.symm hs] at hx
  | bot v τ =>
      cases v with | none | some => simp [Value.expandFn] at hx
  | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with | none | some => simp [Value.expandFn] at hx
  | _ => simp [Value.expandFn] at hx

theorem Env.CurHiddenPinned2V.expandFn {Γ : BC.LftCtx} {Ω : Env} (s : SymbolicId) (c : Bool)
    (h : Env.CurHiddenPinned2V Γ Ω) : Env.CurHiddenPinned2V Γ (Ω.expandFn s c) := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnotcur hpin ha
  obtain ⟨π', y, hr', hx, hng, rfl⟩ := EnvRead.of_expand hr
  have hP : Env.prot Γ Ω = Env.prot Γ (Ω.expandFn s c) :=
    Env.prot_congr rfl (Env.hidden_expandFn s c Ω).symm
      (by simp [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
        Value.folds_expandFn])
  rw [← hP]
  rw [Env.hidden_expandFn] at ha
  obtain ⟨τ₀', τ', w', rfl, -, -, -⟩ := Value.expand_eq_mutBorrow hx.symm hng
  exact h π' ℓ α₀ a τ₀' τ' w' hr'
    (fun ho => hnotcur (Env.outsideCurFrame_expandFn.mpr ho))
    hpin.of_expandFn ha

/-- A position inside a folded value hiding `α₀` or its chain stays so after simplification (at its
    translated path). -/

theorem Env.InsideFoldedHidingChain.expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {π' : Path}
    {α₀ : Lifetime} (hi : Ω.InsideFoldedHidingChain π' α₀) :
    (Ω.expandFn s c).InsideFoldedHidingChain (Env.trPath s Ω π') α₀ := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hH := Env.hidden_expandFn s c Ω
  refine Env.InsideFoldedHidingChain.of_prefixReadsHeader
    (fun η h => by
      rwa [Env.chain_congr_perm (fun x => by rw [hH]) hA α₀])
    (fun Q e S T n αs τs υs ηs ζ φ hP hrQ => ?_) hi
  have htr := Env.trPath_append (s := s) hrQ (e :: S)
  have hπ' : π' = (⟨π'.pos, Q⟩ : Path) ++ (e :: S) := by
    obtain ⟨k, P⟩ := π'
    change P = Q ++ e :: S at hP
    subst hP
    rfl
  rw [← hπ'] at htr
  have hne : ∀ b w τ_i_0 τ, Value.adt T n false αs τs υs ηs ζ φ ≠ .ifThenElse s b w τ_i_0 τ :=
    fun _ _ _ _ h => by cases h
  have hcons : ∃ R, Value.trProjs s (.adt T n false αs τs υs ηs ζ φ) (e :: S) = e :: R := by
    cases hc : (Value.adt T n false αs τs υs ηs ζ φ).childAt e with
    | none =>
        refine ⟨S, ?_⟩
        simp only [Value.trProjs, hc, Value.isGuard_false hne, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
    | some w => exact ⟨_, Value.trProjs_cons_of_ne hne hc⟩
  obtain ⟨R, hR⟩ := hcons
  refine ⟨(Env.trPath s Ω ⟨π'.pos, Q⟩).projs, e, R,
    (αs.map fun (αs, θ₀) => (αs, θ₀.expandFn s c)), τs.map (BC.Ty.expandFn s c),
    υs.map (Value.expandFn s c), ?_, ?_⟩
  · rw [htr, hR]
    rfl
  · have h₁ := EnvRead.expandFn (s := s) (c := c) hrQ
    simp only [Value.expandFn, Bool.false_eq_true, ↓reduceIte] at h₁
    exact h₁

/-- **Simplification keeps `dead_forms_outer`** (R27.27 §2, kit elimination): a subject of the
    simplified environment is a subject of the original at the untranslated path (same initial
    lifetime, outside the current frame, not inside a folded value hiding its chain), and its form
    or frozen class transfers (`HasType.expandFn`; the hidden lifetimes and anchor pairs, hence
    `Env.frz`, are unchanged). -/

theorem Env.DeadFormsOuter.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.DeadFormsOuter D Δ Γ Ω) :
    Env.DeadFormsOuter D Δ Γ (Ω.expandFn s c) := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hD := hwal.declsWf
  have hF : Env.frz Γ (Ω.expandFn s c) = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at ho
  rcases h π' ℓ α₀ τ_p₀_0 τ_p₀ v₀ hry (fun hi => hfold hi.expandFn) ho with hf | hf
  · obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
    obtain ⟨p', P'⟩ := π'
    have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
    exact .inl (HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf)
  · exact .inr (by rwa [hF])

/-- The protected lifetimes are unchanged by the simplification (round m18; the anchor pairs are
    kept). -/
theorem Env.prot_expandFn_m18 (Γ : LftCtx) (s : SymbolicId) (c : Bool) (Ω : Env) :
    Env.prot Γ (Ω.expandFn s c) = Env.prot Γ Ω := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  exact Finset.Subset.antisymm
    (Env.prot_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
    (Env.prot_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)

/-- The frozen-reached lifetimes are unchanged by the simplification (round m18). -/
theorem Env.frz_expandFn_m18 (Γ : LftCtx) (s : SymbolicId) (c : Bool) (Ω : Env) :
    Env.frz Γ (Ω.expandFn s c) = Env.frz Γ Ω := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  unfold Env.frz
  exact Finset.Subset.antisymm
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
    (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)

/-- **Simplification keeps `outer_prot_kill_forms`** (round m18; F-OUT2): a subject of the
    simplified environment is one of the original at the untranslated path (its gates read the
    hidden lifetimes, the anchor pairs, the frame shape and the visibility, all kept), and its
    kill-step transfers (`HasType.expandFn`). -/
theorem Env.OuterProtKillForms.expandFn_m18 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.OuterProtKillForms D Δ Γ Ω) :
    Env.OuterProtKillForms D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hfold ho hnv hh hp hnf
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at ho
  rw [Env.hidden_expandFn] at hh
  rw [Env.prot_expandFn_m18] at hp
  rw [Env.frz_expandFn_m18] at hnf
  have hf := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry (fun hi => hfold hi.expandFn) ho
    (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) hh hp hnf
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [Env.hctx_expandFn (Γ := Γ) s c Ω]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- **Simplification keeps P2-K-H** (round m287A), as `Env.OuterProtKillForms.expandFn_m18`. -/
theorem Env.OuterProtKillFormsH_m281I.expandFn_m18 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.OuterProtKillFormsH_m281I D Δ Γ Ω) :
    Env.OuterProtKillFormsH_m281I D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr ho hnv ha hp hnf hne
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at ho
  rw [Env.hidden_expandFn] at ha
  rw [Env.prot_expandFn_m18] at hp
  rw [Env.frz_expandFn_m18] at hnf
  have hf := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry ho
    (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) ha hp hnf hne
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [Env.hctx_expandFn (Γ := Γ) s c Ω]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- **Simplification keeps the gate G₂ of `frozen_kill_steps`** (round m18; P2-K), as
    `Env.OuterProtKillForms.expandFn_m18`. -/
theorem Env.FksViewKillProt.expandFn_m18 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.FksViewKillProt D Δ Γ Ω) :
    Env.FksViewKillProt D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv ho hh ha hfa
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.outsideCurFrame_expandFn] at ho
  rw [Env.hidden_expandFn] at hh ha
  have hf := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) ho
    hh ha hfa
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [Env.hctx_expandFn (Γ := Γ) s c Ω]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- **`fks_view_all` across the simplification** (round m22): a borrow of the target is the source's
    with simplified annotations, its exemption (a hiding fold) transported forward, its kill-step
    typing simplified (`HasType.expandFn`). -/
theorem Env.FksViewAll.expandFn_m22 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.FksViewAll D Δ Γ Ω) :
    Env.FksViewAll D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha hnifhc
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.hidden_expandFn] at hh
  have hf := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry (fun hv => hnv (Env.VisiblePath.expandFn hry hv)) hh
    ha (fun hi => hnifhc hi.expandFn)
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [Env.hctx_expandFn (Γ := Γ) s c Ω]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- **`fks_view_hid` (F‴ₕ) across the simplification** (round m114D; the twin of
    `Env.FksViewAll.expandFn_m22`, `prot` kept, `Env.prot_expandFn_m18`). -/
theorem Env.FksViewHidUnprot_m112D.expandFn_m114D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.expandFn s c) := by
  have hD := hwal.declsWf
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  have hnp' : (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π' α₀) ∨
      (a ∈ Ω.hidden.toFinset ∧ a ∉ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π' a) :=
    hnp.imp
      (fun ⟨hh, hp, hifh⟩ => ⟨by rwa [Env.hidden_expandFn] at hh,
        by rwa [Env.prot_expandFn_m18] at hp, fun hi => hifh hi.expandFn⟩)
      (fun ⟨hh, hp, hifh⟩ => ⟨by rwa [Env.hidden_expandFn] at hh,
        by rwa [Env.prot_expandFn_m18] at hp, fun hi => hifh hi.expandFn⟩)
  have hf := h π' ℓ α₀ a τ_p₀_0 τ_p₀ v₀ hry (fun hv => hnv (Env.VisiblePath.expandFn hry hv))
    hne hnp'
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [Env.hctx_expandFn (Γ := Γ) s c Ω]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- A read path whose translation extends the translation of a read path ending on a value that is
    not a conditional guarded by `s` extends that path. -/

theorem Value.trProjs_prefix_ex {s : SymbolicId} :
    ∀ {v : Value} {Q P T : PathElems} {y z : Value}, Read v Q y →
      (∀ b w τ_i_0 τ, y ≠ .ifThenElse s b w τ_i_0 τ) → Read v P z →
      Value.trProjs s v P = Value.trProjs s v Q ++ T → T ≠ [] → ∃ R, P = Q ++ R
  | v, [], P, _, _, _, _, _, _, _, _ => ⟨P, rfl⟩
  | v, q :: Q, [], T, y, z, hQ, _, _, htr, hT => by
      simp only [Value.trProjs] at htr
      obtain ⟨w, hw, -⟩ := Read.cons_iff.mp hQ
      by_cases hg : v.isGuard s && q == .ifThenElse
      · simp only [hg, ↓reduceIte, hw] at htr
        exact absurd (List.append_eq_nil_iff.mp htr.symm).2 hT
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, hw, List.cons_append] at htr
        exact absurd htr (List.cons_ne_nil _ _).symm
  | v, q :: Q, p :: P, T, y, z, hQ, hy, hP, htr, hT => by
      obtain ⟨w, hw, hQ'⟩ := Read.cons_iff.mp hQ
      obtain ⟨w', hw', hP'⟩ := Read.cons_iff.mp hP
      by_cases hgv : ∃ b u τ_i_0 τ, v = .ifThenElse s b u τ_i_0 τ
      · obtain ⟨b, u, τ_i_0, τ, rfl⟩ := hgv
        cases q with
        | ifThenElse =>
            cases p with
            | ifThenElse =>
                simp only [Value.childAt, Option.some.injEq] at hw hw'
                subst hw hw'
                rw [Value.trProjs_cons_guard, Value.trProjs_cons_guard] at htr
                obtain ⟨R, hR⟩ := Value.trProjs_prefix_ex hQ' hy hP' htr hT
                exact ⟨R, by rw [hR]; rfl⟩
            | var | deref | loan | cycle | bot | field i =>
                simp only [Value.childAt, reduceCtorEq] at hw'
        | var | deref | loan | cycle | bot | field i =>
            simp only [Value.childAt, reduceCtorEq] at hw
      · have hne : ∀ b u τ_i_0 τ, v ≠ .ifThenElse s b u τ_i_0 τ :=
          fun b u τ_i_0 τ he => hgv ⟨b, u, τ_i_0, τ, he⟩
        rw [Value.trProjs_cons_of_ne hne hw, Value.trProjs_cons_of_ne hne hw',
          List.cons_append, List.cons.injEq] at htr
        obtain ⟨rfl, htr⟩ := htr
        rw [hw] at hw'
        obtain rfl := Option.some.inj hw'
        obtain ⟨R, hR⟩ := Value.trProjs_prefix_ex hQ' hy hP' htr hT
        exact ⟨R, by rw [hR]; rfl⟩

/-- A position of the original environment whose translation enters the content of a pinned or
    cyclic mutable borrow of the simplified environment enters one in the original. -/

theorem Env.EntersPinnedContent.of_expandFn {s : SymbolicId} {c : Bool} {Ω : Env} {π' : Path}
    {v : Value} (hry : EnvRead Ω π' v)
    (h : (Ω.expandFn s c).EntersPinnedContent (Env.trPath s Ω π')) :
    Ω.EntersPinnedContent π' := by
  obtain ⟨b, root', P₁, e, P₂, u, hb, hP, hrd, hu⟩ := h
  cases hry with
  | @base root hl hread =>
      obtain ⟨⟨b₀, r⟩, hbr, hlr⟩ := Option.map_eq_some_iff.mp hl
      change r = root at hlr
      subst hlr
      rw [Env.trPath_pos, Env.expand_bindings, List.getElem?_map, hbr, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have htrP : (Env.trPath s Ω π').projs = Value.trProjs s r π'.projs := by
        simp only [Env.trPath, hl]
      obtain ⟨Q, y, hQ, rfl, hyng, htrQ⟩ := Read.of_expand_tr hrd
      obtain ⟨R, hR⟩ := Value.trProjs_prefix_ex hQ hyng hread
        (by rw [← htrP, hP, htrQ]) (List.cons_ne_nil _ _)
      cases R with
      | nil =>
          rw [List.append_nil] at hR
          have h1 := htrP.symm.trans hP
          rw [hR, htrQ] at h1
          have h2 := congrArg List.length h1
          simp only [List.length_append, List.length_cons] at h2
          omega
      | cons e' P₂' =>
          refine ⟨b₀, r, Q, e', P₂', y, hbr, hR, hQ, ?_⟩
          rcases hu with ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, w, hw⟩ | ⟨ℓ, Α_c, β, τ_p_0, τ_c_0, τ_p, τ_c, w, hw⟩
          · obtain ⟨_, _, _, _, rfl, -⟩ := Value.expand_eq_pinnedMutBorrow hw hyng
            exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
          · obtain ⟨_, _, _, _, _, rfl, -⟩ := Value.expand_eq_cyclicMutBorrow hw hyng
            exact .inr ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **Simplification keeps `pinned_dead_forms`** (R27.27 §2, kit elimination): a subject of the
    simplified environment is a subject of the original at the untranslated path (same hidden,
    unprotected initial lifetime, entering a pinned or cyclic content, not inside a folded value
    hiding its chain), and its form transfers (`HasType.expandFn`). -/

theorem Env.PinnedDeadForms.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwal : Env.WellFormedAndLive D Δ Γ Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c) (h : Env.PinnedDeadForms D Δ Γ Ω) :
    Env.PinnedDeadForms D Δ Γ (Ω.expandFn s c) := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  have hD := hwal.declsWf
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hent hα hfold
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.prot_congr_perm rfl hA, Env.hidden_expandFn] at hα
  have hf := h π' ℓ α₀ τ_p₀_0 τ_p₀ v₀ hry (Env.EntersPinnedContent.of_expandFn hry hent) hα
    (fun hi => hfold hi.expandFn)
  obtain ⟨_, hwb⟩ := hwal.toWellFormed.wellFormed_read_hctx hry
  obtain ⟨p', P'⟩ := π'
  have hgv : v₀.GuardsAgree s c :=
    hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
  rw [(Env.hctx_expandFn (Γ := Γ) s c Ω)]
  exact HasType.expandFn hD s c (hwb.2.2.2.1.weak hD) hgv hf

/-- A landing subject of a simplified value is one of the value, at a path translating to it
    (round m19). -/
theorem Value.LandSubjectAt.of_expand_m19 {s : SymbolicId} {c : Bool} {root : Value}
    {P : PathElems} {a : Lifetime} (h : (root.expandFn s c).LandSubjectAt P a) :
    ∃ P₀ y, Read root P₀ y ∧ Value.trProjs s root P₀ = P ∧ root.LandSubjectAt P₀ a := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · obtain ⟨P₀, y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
    obtain ⟨f, ts, rfl, -, -⟩ := Value.expand_eq_mutLoan hx.symm hy
    exact ⟨P₀, _, hry, htr, .inl (.inl (.inl ⟨vis, ℓ, α, f, ts, hry⟩))⟩
  · obtain ⟨P₀, y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
    obtain ⟨v₀, f, ts, rfl, -⟩ := Value.expand_eq_virtualMutLoan hx.symm hy
    exact ⟨P₀, _, hry, htr, .inl (.inl (.inr ⟨α, v₀, f, ts, hry⟩))⟩
  · obtain ⟨P₀, y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
    obtain ⟨p, v₀, f, ts, rfl, -, -, -, -⟩ := Value.expand_eq_resLoan hx.symm hy
    exact ⟨P₀, _, hry, htr, .inl (.inr ⟨ℓ, α₀, α, p, v₀, vis, β₀, β, f, ts, hry, ha⟩)⟩
  · obtain ⟨P₀, y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
    obtain ⟨p, v₀, f, ts, rfl, -, -, -, -⟩ := Value.expand_eq_resLoan hx.symm hy
    exact ⟨P₀, _, hry, htr, .inr (.inl ⟨ℓ, α, p, v₀, vis, β₀, β, f, ts, hry⟩)⟩
  · obtain ⟨P₀, y, hry, hx, hy, htr⟩ := Read.of_expand_tr hr
    obtain ⟨f, ts, v₀, rfl, -, -, -⟩ := Value.expand_eq_cyclicResLoan hx.symm hy
    exact ⟨P₀, _, hry, htr, .inr (.inr ⟨vis, ℓ, Α_c, β, f, ts, v₀, hry⟩)⟩

/-- The simplification keeps the chain of every lifetime (round m19). -/
theorem Env.chain_expandFn_m19 (s : SymbolicId) (c : Bool) (Ω : Env) (a : Lifetime) :
    Env.chain Ω a ⊆ Env.chain (Ω.expandFn s c) a := by
  have hA : ∀ p, p ∈ Ω.anchors ↔ p ∈ (Ω.expandFn s c).anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  exact (Env.chain_congr_perm (fun x => by rw [Env.hidden_expandFn]) hA a).subset

theorem Env.curFrame_length_expandFn_m19 (s : SymbolicId) (c : Bool) (Ω : Env) :
    (Ω.expandFn s c).curFrame.bindings.length = Ω.curFrame.bindings.length := by
  rw [Env.expand_curFrame, Env.expand_bindings, List.length_map]

/-- **`loans_landed` across a simplification** (round m19). -/
theorem Env.LoansLanded.expandFn_m19 {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {s : SymbolicId}
    {c : Bool} (hD : D.WellFormed) (h : Env.LoansLanded D Γ Ω) (hg : Ω.GuardsAgree s c) :
    Env.LoansLanded D Γ (Ω.expandFn s c) := by
  intro i x r P a hb hsub ha
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨P₀, y, hry, rfl, hsub₀⟩ := Value.LandSubjectAt.of_expand_m19 hsub
  have hgr : root.GuardsAgree s c :=
    hg.read (π := ⟨i, []⟩) (.base (by simp [Env.lookup, hget]) (.base rfl rfl))
  rw [Env.hidden_expandFn, Env.curFrame_length_expandFn_m19] at ha
  exact (h i x root P₀ a hget hsub₀ ha).expandFn_m19 hD hry hgr
    (Env.chain_expandFn_m19 s c Ω a)

/-- **`promise_landed` across a simplification** (round m19). -/
theorem Env.PromiseLandedInv.expandFn_m19 {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {c : Bool} (hD : D.WellFormed) (h : Env.PromiseLandedInv D Γ Ω)
    (hg : Ω.GuardsAgree s c) : Env.PromiseLandedInv D Γ (Ω.expandFn s c) := by
  intro i x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c :=
    hg.read (π := ⟨i, []⟩) (.base (by simp [Env.lookup, hget]) (.base rfl rfl))
  obtain ⟨S₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hrS
  obtain ⟨p0, p, w₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  obtain ⟨X₀, z, hrz, rfl, hlX₀⟩ := Value.LandSubjectAt.of_expand_m19 hlX
  have hsub₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    simpa only [Env.PromiseSubject, Env.hidden_expandFn, Env.curFrame_length_expandFn_m19]
      using hsub
  have hexp₀ : root.ExposedMB D S₀ :=
    ⟨(Value.foldedSpineAlong_expandFn_m19 hry).mp hexp.1,
      fun hbb => hexp.2.1 (hbb.expandFn_m19 hD hgr), fun harl => hexp.2.2 harl.expandFn_m19⟩
  rw [Env.hidden_expandFn, Env.curFrame_length_expandFn_m19] at ha
  exact (h i x root S₀ ℓ α₀ α p0 p w₀ X₀ a hget hry hsub₀ hexp₀ hlX₀ ha).expandFn_m19 hD hry hrz
    hgr (Env.chain_expandFn_m19 s c Ω a)

/-- **The stored `loans_landed` across a simplification** (round m98I; stored-clause twin of
    `Env.LoansLanded.expandFn_m19`). -/
theorem Env.LoansLandedOuter.expandFn_m98I {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {c : Bool} (hD : D.WellFormed) (h : Env.LoansLandedOuter D Γ Ω)
    (hg : Ω.GuardsAgree s c) : Env.LoansLandedOuter D Γ (Ω.expandFn s c) := by
  intro i x r P a hb hsub hle ha
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨P₀, y, hry, rfl, hsub₀⟩ := Value.LandSubjectAt.of_expand_m19 hsub
  have hgr : root.GuardsAgree s c :=
    hg.read (π := ⟨i, []⟩) (.base (by simp [Env.lookup, hget]) (.base rfl rfl))
  rw [Env.curFrame_length_expandFn_m19] at hle
  rw [Env.hidden_expandFn] at ha
  exact (h i x root P₀ a hget hsub₀ hle ha).expandFn_m19 hD hry hgr
    (Env.chain_expandFn_m19 s c Ω a)

/-- **A V1 subject of a simplified value is one of the value** at the untranslated path (round
    m402A): loan subjects by `Value.LandSubjectAt.of_expand_m19`, a reserved borrow by
    `Value.expand_eq_resBorrow` (its initial lifetimes kept). -/
theorem Value.SubjA_m402A.of_expand_m402A {s : SymbolicId} {c : Bool} {root : Value}
    {P : PathElems} {a : Lifetime} (hsub : (root.expandFn s c).SubjA_m402A P a) :
    ∃ P₀ y, Read root P₀ y ∧ Value.trProjs s root P₀ = P ∧ root.SubjA_m402A P₀ a := by
  rcases hsub with hsub | ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩
  · obtain ⟨P₀, y, hry, hP, hsub₀⟩ := Value.LandSubjectAt.of_expand_m19 hsub
    exact ⟨P₀, y, hry, hP, .inl hsub₀⟩
  · obtain ⟨P₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hr
    obtain ⟨τ_p₀, τs₀, τ_f_00, τ_f₀, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow hx.symm hy
    exact ⟨P₀, _, hry, rfl, .inr ⟨res, ℓ, α, τ_p₀, τs₀, β₀, β, τ_f_00, τ_f₀, hry, hne⟩⟩

/-- **`outer_nf_syn` across a simplification** (round m354A; the syntactic twin of
    `Env.LoansLandedOuter.expandFn_m98I`, at the translated paths). -/
theorem Env.OuterNFSyn_m349I.expandFn_m354A {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {c : Bool} (h : Env.OuterNFSyn_m349I Γ Ω) :
    Env.OuterNFSyn_m349I Γ (Ω.expandFn s c) := by
  intro i x r P a hle hb hsub
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [Env.curFrame_length_expandFn_m19] at hle
  rcases hsub with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
  · obtain ⟨P₀, y, hry, rfl, hl₀⟩ := Value.LandSubjectAt.of_expand_m19 hl
    rcases h i x root P₀ a hle hget (.inl ⟨hl₀, hf⟩) with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19
        (Env.chain_expandFn_m19 s c Ω a))
  · obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := hrb
    obtain ⟨P₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hr
    obtain ⟨τ_p₀, τs₀, τ_f_00, τ_f₀, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow hx.symm hy
    rw [Env.frz_expandFn_m18] at hfrz
    rcases h i x root P₀ a hle hget
        (.inr ⟨⟨res, ℓ, α, τ_p₀, τs₀, β₀, β, τ_f_00, τ_f₀, hry, hne⟩, hf, hfrz⟩) with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19
        (Env.chain_expandFn_m19 s c Ω a))

/-- **`outer_mb_syn` across a simplification** (round m367B; the borrow twin of
    `Env.OuterNFSyn_m349I.expandFn_m354A`): a subject of the simplified value is the
    simplification of a subject with the same initial lifetime; `frz` is kept
    (`Env.frz_expandFn_m18`). -/
theorem Env.OuterMbSyn_m353I.expandFn_m367B {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {c : Bool} (h : Env.OuterMbSyn_m353I Γ Ω) :
    Env.OuterMbSyn_m353I Γ (Ω.expandFn s c) := by
  intro i x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨P₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hr
  obtain ⟨p0, p, w₀, rfl, -, -, -⟩ := Value.expand_eq_mutBorrow hx.symm hy
  rw [Env.curFrame_length_expandFn_m19] at hle
  have h' := h i x root P₀ ℓ α₀ α p0 p w₀ hle hget hry
  refine ⟨fun hf hfrz => ?_, fun a ha hf hfrz => ?_⟩
  · rw [Env.frz_expandFn_m18] at hfrz
    rcases h'.1 hf hfrz with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19
        (Env.chain_expandFn_m19 s c Ω α₀))
  · rw [Env.frz_expandFn_m18] at hfrz
    rcases h'.2 a ha hf hfrz with hns | hfc
    · exact .inl fun hs => hns ((Value.foldedSpineAlong_expandFn_m19 hry).mp hs)
    · exact .inr ((Value.InsideFoldedHidingChainAlong.expandFn_m19 hfc).mono_m19
        (Env.chain_expandFn_m19 s c Ω a))

/-- Round m418B: **`rb_hidden_eq` across a simplification** (`Value.expandFn` keeps every
    reserved borrow's initial lifetimes and the hidden lifetimes). -/
theorem Env.RbHiddenEq.expandFn_m418B {Ω : Env} {s : SymbolicId} {c : Bool}
    (h : Env.RbHiddenEq Ω) : Env.RbHiddenEq (Ω.expandFn s c) := by
  refine h.mono (fun π res ℓ a₀ α τ_p τs b₀ β g f hr => .inr ?_) fun y hy => by
    rwa [Env.hidden_expandFn] at hy
  cases hr with
  | base hl hr =>
      unfold Env.lookup at hl
      rw [Env.expand_bindings, List.getElem?_map] at hl
      obtain ⟨⟨b₀', root⟩, hget, he⟩ := Option.map_eq_some_iff.mp (Option.map_map _ _ _ ▸ hl)
      simp only [Function.comp_apply] at he
      subst he
      obtain ⟨P₀, y, hry, hx, hy, -⟩ := Read.of_expand_tr hr
      obtain ⟨τ_p₀, τs₀, g₀, f₀, rfl, -, -, -, -⟩ := Value.expand_eq_resBorrow hx.symm hy
      exact ⟨⟨π.pos, P₀⟩, res, ℓ, α, τ_p₀, τs₀, β, g₀, f₀,
        .base (by simp [Env.lookup, hget]) hry⟩

/-- **The stored `promise_landed` across a simplification** (round m98I; stored-clause twin of
    `Env.PromiseLandedInv.expandFn_m19`). -/
theorem Env.PromiseLandedOuter.expandFn_m98I {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env}
    {s : SymbolicId} {c : Bool} (hD : D.WellFormed) (h : Env.PromiseLandedOuter D Γ Ω)
    (hg : Ω.GuardsAgree s c) : Env.PromiseLandedOuter D Γ (Ω.expandFn s c) := by
  intro i x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hle hsub hexp hlX ha
  rw [Env.expand_bindings, List.getElem?_map] at hb
  obtain ⟨⟨b₀, root⟩, hget, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hgr : root.GuardsAgree s c :=
    hg.read (π := ⟨i, []⟩) (.base (by simp [Env.lookup, hget]) (.base rfl rfl))
  obtain ⟨S₀, y, hry, hx, hy, rfl⟩ := Read.of_expand_tr hrS
  obtain ⟨p0, p, w₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  obtain ⟨X₀, z, hrz, rfl, hlX₀⟩ := Value.LandSubjectAt.of_expand_m19 hlX
  have hsub₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    simpa only [Env.PromiseSubject, Env.hidden_expandFn, Env.curFrame_length_expandFn_m19]
      using hsub
  have hexp₀ : root.ExposedMB D S₀ :=
    ⟨(Value.foldedSpineAlong_expandFn_m19 hry).mp hexp.1,
      fun hbb => hexp.2.1 (hbb.expandFn_m19 hD hgr), fun harl => hexp.2.2 harl.expandFn_m19⟩
  rw [Env.curFrame_length_expandFn_m19] at hle
  rw [Env.hidden_expandFn] at ha
  exact (h i x root S₀ ℓ α₀ α p0 p w₀ X₀ a hget hry hle hsub₀ hexp₀ hlX₀ ha).expandFn_m19 hD hry hrz
    hgr (Env.chain_expandFn_m19 s c Ω a)

/-- **Simplification preserves the full simulation invariant** when every
    conditional guarded by `s` selects `c`. -/

theorem Env.SimInvariant.expandFn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) {s : SymbolicId} {c : Bool}
    (hg : Ω.GuardsAgree s c)
    /- round m248B: `outer_unexposed` of the expansion (from the source's by
       `Env.MembersUnexposed_m210C.expandFn_m248B`, above this file in the import graph; the
       caller `symbolic_switch_branch_state` passes it) -/
    (hou : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] (Ω.expandFn s c))) :
    Env.SimInvariant D Δ Γ [] (Ω.expandFn s c) := by
  have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwal.declsWf
  obtain ⟨hof, hhp, hpl, hfks⟩ :=
    Env.selfrefFields_expandFn hwal hg hinv.core.outerFrozen.stored
      ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps.1⟩
  -- the invariant kit of the target
  have hk₀ : Env.SimKitB D Δ Γ Ω := hinv.kitB
  have hWx : Env.hctx Γ (Ω.expandFn s c) = Env.hctx Γ Ω := Env.hctx_expandFn s c Ω
  have hk : Env.SimKitB D Δ Γ (Ω.expandFn s c) := by
    refine ⟨?_, fun {π_b} {T} {n} {cons} {hdr} {τs} {vs} {ηs} {ζ} hr => ?_⟩
    · refine Env.pmbAnchorsHidden_iff_in.mpr ?_
      rw [hWx]
      intro b v hm Q ℓ α₀ β τ_p_0 τ_p τ_c u hrd hα
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
      have hrd' : EnvRead (Ω.expandFn s c) ⟨i, Q⟩ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) :=
        .base (by simp [Env.lookup, hi]) hrd
      obtain ⟨π', y, hry, hx, hy, -⟩ := EnvRead.of_expand hrd'
      obtain ⟨_, _, _, v₀, rfl, -, -, -, rfl⟩ := Value.expand_eq_pinnedMutBorrow hx.symm hy
      exact Value.anchorsDead_expandFn s c v₀ (hk₀.pmbAnchorsHidden _ ℓ α₀ β _ _ _ v₀ hry hα)
    · obtain ⟨π', y, hry, hx, hy, -⟩ := EnvRead.of_expand hr
      obtain ⟨αs₀, τs₀, vs₀, rfl, -⟩ := Value.expand_eq_adt hx.symm hy
      exact hk₀.phiFoldExists hry
  -- the stored landing clauses (round m98I; twins of round m19's `ExpandLandingKit`): proved
  have hloE : Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using
      (show Env.LoansLandedOuter D Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter).expandFn_m98I hD hg
  have hploE : Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using
      (show Env.PromiseLandedOuter D Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter).expandFn_m98I hD hg
  -- the kill-step kit (round m18): proved
  have hksE : Env.SimKitKS D Δ Γ [] (Ω.expandFn s c) :=
    ⟨by simpa only [Env.consAnonList_nil] using
        (show Env.OuterProtKillForms D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms).expandFn_m18 hwal hg,
      by simpa only [Env.consAnonList_nil] using
        (show Env.FksViewKillProt D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt).expandFn_m18 hwal hg,
      by simpa only [Env.consAnonList_nil] using
        (show Env.OuterProtKillFormsH_m281I D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH).expandFn_m18 hwal hg⟩
  have hfvaE : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using
      (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
        simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).expandFn_m114D hwal hg
  /- round m354A: `outer_nf_syn` across the simplification -/
  have hnfE : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using hinv.outerNFSyn_nil_m354A.expandFn_m354A
  /- round m367B: `outer_mb_syn` across the simplification -/
  have hmbE : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    simpa only [Env.consAnonList_nil] using hinv.outerMbSyn_nil_m367B.expandFn_m367B
  have hupE : Env.UpWf Γ (Env.consAnonList [] (Ω.expandFn s c)) := by
    rw [Env.consAnonList_nil]
    refine (by simpa only [Env.consAnonList_nil] using hinv.upWf : Env.UpWf Γ Ω).congr
      (by simp [Env.expandFn])
      (fun a ha => by rwa [Env.hidden_expandFn])
      (fun p hp => by
        simpa only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map,
          Value.folds_expandFn] using hp)
      (fun x v₂ hv₂ β hβ => ?_)
    rw [Env.expand_bindings] at hv₂
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hv₂
    obtain ⟨hb, rfl⟩ := Prod.mk.inj he
    rw [Value.toBC_expand s c q.2 (hg.mem hq)] at hβ
    exact ⟨x, q.2, hb ▸ hq, BC.Ty.mem_lifetimes_expandFn s c _ hβ⟩
  refine Env.SimInvariant.PreFlip.toSimOO_m98I (hfva := hfvaE) (hou := hou) (hnf := hnfE)
    /- round m418B: `rb_hidden_eq` across the simplification -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.expandFn_m418B)
    (hpin2V := by
      simpa only [Env.consAnonList_nil] using
        (show Env.CurHiddenPinned2V Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).expandFn s c)
    (hmb := hmbE) (hvf := by
      simpa [Env.consAnonList] using
        (show Env.VarPayloadsFrozen Γ Ω by simpa [Env.consAnonList] using hinv.varFrozen).expandFn s c)
    (hk := hk) (hlo := hloE) (hplo := hploE) (hks := hksE)
    (hdo := .of_deadFormsOuter (Env.DeadFormsOuter.expandFn hwal hg (Ω := Ω) hinv.deadFormsOuter))
    ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    Env.HiddenPinned2W.ofReal (by
      simpa [Env.consAnonList] using
        (show Env.HiddenPinned2 Γ Ω by
          simpa [Env.consAnonList] using hinv.hiddenPinned2.real).expandFn s c),
    hinv.anchorsAcyclic.of_folds_subset fun f hf => by
      simpa [Env.consAnonList_nil, Env.folds, Env.expand_bindings, List.flatMap_map,
        Value.folds_expandFn] using hf,
    Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.expandFn hwal hg hfks hinv.fks2),
    hupE⟩
  · rw [Env.consAnonList_nil]
    refine ⟨hwal.toWellFormed.expandFn hwal.allLive hg, ?_⟩
    intro p hp
    rw [Value.AllValidLifetimes.hctx_iff, Env.hidden_expandFn]
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact Value.AllValidLifetimes.expandFn s c q.2
      (Value.AllValidLifetimes.hctx_iff.mp (hwal.allLive q hq))
  · intro b v hp hb
    rw [Env.expand_bindings] at hp
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    simp only [Env.consAnonList_nil, id (Env.hctx_expandFn (Γ := Γ) s c Ω)] at hinv ⊢
    exact (hinv.core.anonDroppable hq hb).expandFn hD s c
      ((hwal.bindingsWf q hq).weak hD) (hwal.allLive q hq) (hg.mem hq)
  · rw [Env.consAnonList_nil]
    exact hof.toOuterFrozen (Env.hctx_frozen_le_of_eq (Env.hctx_expandFn s c Ω))
  · rw [Env.consAnonList_nil]
    exact (Env.OuterAnchAtP_m160A.expandFn_m151D
      (by simpa only [Env.consAnonList_nil] using hinv.core.outerAnch.stored)
      (fun x v' hm => hof x v' hm)).toStored
      (Env.hctx_frozen_le_of_eq (Env.hctx_expandFn s c Ω))
  · have h := hinv.closedCycles
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expandFn s c
  · have h : (Env.consAnonList [] Ω).BorrowDepAcyclic := hinv.borrowDepAcyclic
    rw [Env.consAnonList_nil] at h ⊢
    unfold Env.BorrowDepAcyclic
    intro ℓ n hd
    exact h hd.of_expand
  · have h : Env.HiddenWf Γ (Env.consAnonList [] Ω) := hinv.hiddenWf
    rw [Env.consAnonList_nil] at h ⊢
    exact h.expandFn hg
  · rw [Env.consAnonList_nil]; exact hhp
  · rw [Env.consAnonList_nil]; exact hpl
  · rw [Env.consAnonList_nil]; exact Env.frozenKillStepsHeld_zero.mpr hfks
  · rw [Env.consAnonList_nil]
    exact (Env.consAnonList_nil Ω ▸ hinv.outerRevealedCovered).expandFn hwal hg
  · have h : Env.AnchorsContained Γ Ω := hinv.anchorsContained
    rw [Env.consAnonList_nil]
    intro b v hm
    rw [Env.hctx_expandFn]
    rw [Env.expand_bindings] at hm
    obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
    obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact Value.anchorsContained_expandFn s c q.2 (h q.1 q.2 hq)

end BorrowCheck.LLBCA

end
