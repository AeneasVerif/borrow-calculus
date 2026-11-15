/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.InitsKept — paths along which `inits_kept` descends

  `inits_kept(Γ, X, v)` (`doc/Proofs/llbca.typ`, § Type variables; Lean `Value.InitsKept`)
  descends into every child of `v` except the contents of `var`, `⊥`, virtual mutable loans,
  cyclic mutable borrows and cyclic reserved loans; a folded ADT extends `X` with its hidden
  list. This file gives the paths it descends along (`Value.KeptPath`), the descent lemma, and
  the decomposition of an arbitrary read into a kept prefix followed by one of the excluded
  entries.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FramingRule
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LocalCycles
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NoSelfList
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Inversion of `inits_kept` -/

theorem Value.InitsKept.tuple_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vs : List Value}
    (h : Value.InitsKept Γ X (.tuple vs)) :
    ∀ (i : Nat) (hi : i < vs.length), vs[i].InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.adt_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {T : String} {n : Nat}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Value.InitsKept Γ X (.adt T n true αs? τs υs ηs τ_h_0?)) :
    ∀ (k : Nat) (hk : k < υs.length), υs[k].InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.adtFolded_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {T : String}
    {n : Nat} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
    {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : Value.InitsKept Γ X (.adt T n false αs? τs υs ηs τ_h_0?)) :
    ∀ (k : Nat) (hk : k < υs.length), υs[k].InitsKept Γ (X ∪ ηs.toFinset) := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.box_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {v₀ : Value}
    (h : Value.InitsKept Γ X (.box v₀)) : v₀.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.fakeMutLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime}
    {α : Option Lifetime} {v₀ : Value}
    (h : Value.InitsKept Γ X (.fakeMutLoan α v₀)) : v₀.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.shrLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {v₀ : Value}
    (h : Value.InitsKept Γ X (.shrLoan vis ℓ α v₀)) : v₀.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.ifThenElse_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {s : SymbolId}
    {b : Bool} {v₀ : Value} {τ_i_0 τ : BC.Value}
    (h : Value.InitsKept Γ X (.ifThenElse s b v₀ τ_i_0 τ)) : v₀.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.activatedResBorrow_inv {Γ : BC.LftCtx} {X : Finset Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (h : Value.InitsKept Γ X (.activatedResBorrow α τ_p β τ_f v_b)) : v_b.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.activatedResLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v_l : Value}
    (h : Value.InitsKept Γ X (.activatedResLoan α τ_p τ_c β τ_f v_l)) : v_l.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact h

theorem Value.InitsKept.mutBorrow_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : Value.InitsKept Γ X (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    α₀ ∈ Γ.frozen ∪ X ∧ v_c.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, h⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩
  exact ⟨hα, h⟩

theorem Value.InitsKept.mutLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.InitsKept Γ X (.mutLoan vis ℓ α₀ α τ_f τs)) : α₀ ∈ Γ.frozen ∪ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact hα

theorem Value.InitsKept.resLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {res vis : Bool}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.InitsKept Γ X (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) :
    α₀ ∈ Γ.frozen ∪ X ∧ β₀ ∈ Γ.frozen ∪ X ∧ v_c.InitsKept Γ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, hβ, h⟩
    | ⟨⟨⟩⟩
  exact ⟨hα, hβ, h⟩

theorem Value.InitsKept.virtualMutLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime}
    {α₀ α : Lifetime} {v₀ : Value} {τ_f : BC.Value} {τs : List BC.Value}
    (h : Value.InitsKept Γ X (.virtualMutLoan α₀ α v₀ τ_f τs)) :
    α₀ ∈ Γ.frozen ∪ X ∧ α ∈ Γ.frozen ∪ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα₀, hα⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact ⟨hα₀, hα⟩

theorem Value.InitsKept.resBorrow_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {res : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Value} {τs : List BC.Value} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f : BC.Value}
    (h : Value.InitsKept Γ X (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    α₀ ∈ Γ.frozen ∪ X ∧ β₀ ∈ Γ.frozen ∪ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩, hα, hβ⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  exact ⟨hα, hβ⟩

theorem Value.InitsKept.cyclicResLoan_inv {Γ : BC.LftCtx} {X : Finset Lifetime} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (h : Value.InitsKept Γ X (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c)) :
    β₀ ∈ Γ.frozen ∪ X := by
  rcases h with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    | ⟨⟨⟩, hβ⟩
  exact hβ

/-- `inits_kept` descends along an `InitsPath` with the same set `X` (an `InitsPath` enters no
    folded ADT). -/
theorem Value.InitsKept.initsPath {Γ : BC.LftCtx} {X : Finset Lifetime} {v w : Value}
    {P : PathElems} (h : v.InitsKept Γ X) (hp : Value.InitsPath v P w) :
    w.InitsKept Γ X := by
  induction hp with
  | base _ hw => subst hw; exact h
  | derefBox hv _ _ ih => subst hv; exact ih h.box_inv
  | derefMutBorrow hv _ _ ih => subst hv; exact ih h.mutBorrow_inv.2
  | fakeMutLoan hv _ _ ih => subst hv; exact ih h.fakeMutLoan_inv
  | shrLoan hv _ _ ih => subst hv; exact ih h.shrLoan_inv
  | ifThenElse hv _ _ ih => subst hv; exact ih h.ifThenElse_inv
  | resLoan hv _ _ ih => subst hv; exact ih h.resLoan_inv.2.2
  | fieldTuple hv hget _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (h.tuple_inv _ hi)
  | fieldAdt hv hget _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      exact ih (h.adt_inv _ hi)

/-- The detachment fact `hdet` of `callee_entry_outerFramesView` from `inits_kept`: a borrow on
    an `InitsPath` with a hidden, unfrozen initial lifetime has it in `X`. -/
theorem Value.InitsKept.det {Γ : BC.LftCtx} {X H : Finset Lifetime} {v : Value}
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c : Value} (h : v.InitsKept Γ X)
    (hp : Value.InitsPath v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hα : α₀ ∈ H) (hdis : H ∩ Γ.frozen = ∅) : α₀ ∈ X := by
  rcases Finset.mem_union.mp (h.initsPath hp).mutBorrow_inv.1 with hf | hx
  · have hm : α₀ ∈ H ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hα, hf⟩
    rw [hdis] at hm
    exact absurd hm (Finset.notMem_empty _)
  · exact hx

/-! ### Paths that `inits_kept` descends along -/

/-- Proof-only: `P` reads `w` in `v` through the children that `inits_kept` descends into
    (box, mutable-borrow content, fake mutable loan, shared loan, if-then-else, reserved-loan
    content, activated reserved borrow and loan, tuple fields, ADT fields, folded or not).
    It has every step of `Value.InitsPath`. -/
inductive Value.KeptPath : Value → PathElems → Value → Prop where
  | base : ∀ {v w : Value} {P : PathElems}, P = [] → w = v → KeptPath v P w
  | derefBox : ∀ {v w : Value} {P : PathElems} {v₀ : Value} {Q : PathElems},
      v = .box v₀ → P = .deref :: Q → KeptPath v₀ Q w → KeptPath v P w
  | derefMutBorrow : ∀ {v w : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value} {Q : PathElems},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c → P = .deref :: Q → KeptPath v_c Q w →
      KeptPath v P w
  | fakeMutLoan : ∀ {v w : Value} {P : PathElems} {α : Option Lifetime} {v₀ : Value}
      {Q : PathElems},
      v = .fakeMutLoan α v₀ → P = .loan :: Q → KeptPath v₀ Q w → KeptPath v P w
  | shrLoan : ∀ {v w : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
      {v₀ : Value} {Q : PathElems},
      v = .shrLoan vis ℓ α v₀ → P = .loan :: Q → KeptPath v₀ Q w → KeptPath v P w
  | ifThenElse : ∀ {v w : Value} {P : PathElems} {s : SymbolId} {b : Bool} {v₀ : Value}
      {τ_i_0 τ : BC.Value} {Q : PathElems},
      v = .ifThenElse s b v₀ τ_i_0 τ → P = .ifThenElse :: Q → KeptPath v₀ Q w →
      KeptPath v P w
  | resLoan : ∀ {v w : Value} {P : PathElems} {res vis : Bool} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {β₀ : Lifetime}
      {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {Q : PathElems},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs → P = .loan :: Q →
      KeptPath v_c Q w → KeptPath v P w
  | activatedResBorrow : ∀ {v w : Value} {P : PathElems} {α β : Option Lifetime}
      {τ_p τ_f : BC.Value} {v_b : Value} {Q : PathElems},
      v = .activatedResBorrow α τ_p β τ_f v_b → P = .loan :: Q → KeptPath v_b Q w →
      KeptPath v P w
  | activatedResLoan : ∀ {v w : Value} {P : PathElems} {α β : Option Lifetime}
      {τ_p τ_c τ_f : BC.Value} {v_l : Value} {Q : PathElems},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l → P = .loan :: Q → KeptPath v_l Q w →
      KeptPath v P w
  | fieldTuple : ∀ {v w : Value} {P : PathElems} {vs : List Value} {i : Nat} {v_i : Value}
      {Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i → P = .field i :: Q → KeptPath v_i Q w →
      KeptPath v P w
  | fieldAdt : ∀ {v w : Value} {P : PathElems} {T : String} {n : Nat} {cons : Bool}
      {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {υs : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value} {f : Nat} {υ_f : Value} {Q : PathElems},
      v = .adt T n cons αs? τs υs ηs τ_h_0? → υs[f]? = some υ_f → P = .field f :: Q →
      KeptPath υ_f Q w → KeptPath v P w

/-- Proof-only: the entries `inits_kept` does not descend into, with their child: the
    contents of `var`, `⊥`, a virtual mutable loan, a cyclic mutable borrow and a cyclic
    reserved loan. -/
inductive Value.UnkeptChild : Value → PathElem → Value → Prop where
  | var : ∀ {v c : Value} {e : PathElem} {a : String},
      v = .var a c → e = .var → UnkeptChild v e c
  | bot : ∀ {v c : Value} {e : PathElem} {τ : BC.Value},
      v = .bot (some c) τ → e = .bot → UnkeptChild v e c
  | virtualMutLoan : ∀ {v c : Value} {e : PathElem} {α₀ α : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      v = .virtualMutLoan α₀ α c τ_f τs → e = .loan → UnkeptChild v e c
  | cyclicMutBorrow : ∀ {v c : Value} {e : PathElem} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c → e = .cycle → UnkeptChild v e c
  | cyclicResLoan : ∀ {v c : Value} {e : PathElem} {vis : Bool} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c → e = .loan → UnkeptChild v e c

private theorem subset_union_of_childAt {X Y : Finset Lifetime} {v c : Value} (e : PathElem)
    (hc : v.childAt e = some c) (h : Y ⊆ X ∪ c.hiddenLists) : Y ⊆ X ∪ v.hiddenLists :=
  h.trans (Finset.union_subset_union (subset_refl _) (Value.hiddenLists_childAt hc))

/-- **`inits_kept` descends along a `KeptPath`**, up to the hidden lists of the folded ADTs
    crossed, which are lists of the root. -/
theorem Value.InitsKept.keptPath {Γ : BC.LftCtx} {X : Finset Lifetime} {v w : Value}
    {P : PathElems} (h : v.InitsKept Γ X) (hp : Value.KeptPath v P w) :
    ∃ Y, w.InitsKept Γ Y ∧ Y ⊆ X ∪ v.hiddenLists := by
  induction hp generalizing X with
  | base _ hw =>
      subst hw
      exact ⟨X, h, Finset.subset_union_left⟩
  | derefBox hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.box_inv
      exact ⟨Y, hY, subset_union_of_childAt .deref rfl hsub⟩
  | derefMutBorrow hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.mutBorrow_inv.2
      exact ⟨Y, hY, subset_union_of_childAt .deref rfl hsub⟩
  | fakeMutLoan hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.fakeMutLoan_inv
      exact ⟨Y, hY, subset_union_of_childAt .loan rfl hsub⟩
  | shrLoan hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.shrLoan_inv
      exact ⟨Y, hY, subset_union_of_childAt .loan rfl hsub⟩
  | ifThenElse hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.ifThenElse_inv
      exact ⟨Y, hY, subset_union_of_childAt .ifThenElse rfl hsub⟩
  | resLoan hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.resLoan_inv.2.2
      exact ⟨Y, hY, subset_union_of_childAt .loan rfl hsub⟩
  | activatedResBorrow hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.activatedResBorrow_inv
      exact ⟨Y, hY, subset_union_of_childAt .loan rfl hsub⟩
  | activatedResLoan hv _ _ ih =>
      subst hv
      obtain ⟨Y, hY, hsub⟩ := ih h.activatedResLoan_inv
      exact ⟨Y, hY, subset_union_of_childAt .loan rfl hsub⟩
  | fieldTuple hv hget _ _ ih =>
      subst hv
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨Y, hY, hsub⟩ := ih (h.tuple_inv _ hi)
      exact ⟨Y, hY, subset_union_of_childAt (.field _) hget hsub⟩
  | @fieldAdt v w P T n cons αs? τs υs ηs τ_h_0? f υ_f Q hv hget _ _ ih =>
      subst hv
      have hget' := hget
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget'
      cases cons with
      | true =>
          obtain ⟨Y, hY, hsub⟩ := ih (h.adt_inv _ hi)
          exact ⟨Y, hY, subset_union_of_childAt (.field f) hget hsub⟩
      | false =>
          obtain ⟨Y, hY, hsub⟩ := ih (h.adtFolded_inv _ hi)
          refine ⟨Y, hY, fun η hη => ?_⟩
          rcases Finset.mem_union.mp (hsub hη) with h₁ | h₁
          · rcases Finset.mem_union.mp h₁ with h₂ | h₂
            · exact Finset.mem_union_left _ h₂
            · exact Finset.mem_union_right _
                (Value.mem_hiddenLists_adt (List.mem_toFinset.mp h₂))
          · exact Finset.mem_union_right _ (Value.hiddenLists_childAt
              (v := .adt T n false αs? τs υs ηs τ_h_0?) (e := .field f) hget h₁)

/-- **A read is a kept path, or crosses an entry `inits_kept` does not descend into.** -/
theorem Read.keptPath_or_unkept {v w : Value} {P : PathElems} (h : Read v P w) :
    Value.KeptPath v P w ∨
      ∃ (Q R : PathElems) (e : PathElem) (u c : Value),
        P = Q ++ e :: R ∧ Value.KeptPath v Q u ∧ Value.UnkeptChild u e c ∧ Read c R w := by
  induction h with
  | base hP hw => exact Or.inl (.base hP hw)
  | var hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .var, _, _, rfl, .base rfl rfl, .var hv rfl, hr⟩
  | derefBox hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.derefBox hv rfl hk)
      · exact Or.inr ⟨.deref :: Q, R, e, u, c, rfl, .derefBox hv rfl hk, hu, hr⟩
  | derefMutBorrow hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.derefMutBorrow hv rfl hk)
      · exact Or.inr ⟨.deref :: Q, R, e, u, c, rfl, .derefMutBorrow hv rfl hk, hu, hr⟩
  | cyclicMutBorrow hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .cycle, _, _, rfl, .base rfl rfl, .cyclicMutBorrow hv rfl, hr⟩
  | virtualMutLoan hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .virtualMutLoan hv rfl, hr⟩
  | fakeMutLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.fakeMutLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .fakeMutLoan hv rfl hk, hu, hr⟩
  | bot hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .bot, _, _, rfl, .base rfl rfl, .bot hv rfl, hr⟩
  | shrLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.shrLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .shrLoan hv rfl hk, hu, hr⟩
  | activatedResBorrow hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.activatedResBorrow hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .activatedResBorrow hv rfl hk, hu, hr⟩
  | resLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.resLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .resLoan hv rfl hk, hu, hr⟩
  | activatedResLoan hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.activatedResLoan hv rfl hk)
      · exact Or.inr ⟨.loan :: Q, R, e, u, c, rfl, .activatedResLoan hv rfl hk, hu, hr⟩
  | cyclicResLoan hv hP hr =>
      subst hP
      exact Or.inr ⟨[], _, .loan, _, _, rfl, .base rfl rfl, .cyclicResLoan hv rfl, hr⟩
  | fieldTuple hv hget hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.fieldTuple hv hget rfl hk)
      · exact Or.inr ⟨.field _ :: Q, R, e, u, c, rfl, .fieldTuple hv hget rfl hk, hu, hr⟩
  | fieldAdt hv hget hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.fieldAdt hv hget rfl hk)
      · exact Or.inr ⟨.field _ :: Q, R, e, u, c, rfl, .fieldAdt hv hget rfl hk, hu, hr⟩
  | ifThenElse hv hP _ ih =>
      subst hP
      rcases ih with hk | ⟨Q, R, e, u, c, rfl, hk, hu, hr⟩
      · exact Or.inl (.ifThenElse hv rfl hk)
      · exact Or.inr ⟨.ifThenElse :: Q, R, e, u, c, rfl, .ifThenElse hv rfl hk, hu, hr⟩

/-- A kept path is a read. -/
theorem Value.KeptPath.read {v w : Value} {P : PathElems} (h : Value.KeptPath v P w) :
    Read v P w := by
  induction h with
  | base hP hw => exact .base hP hw
  | derefBox hv hP _ ih => exact .derefBox hv hP ih
  | derefMutBorrow hv hP _ ih => exact .derefMutBorrow hv hP ih
  | fakeMutLoan hv hP _ ih => exact .fakeMutLoan hv hP ih
  | shrLoan hv hP _ ih => exact .shrLoan hv hP ih
  | ifThenElse hv hP _ ih => exact .ifThenElse hv hP ih
  | resLoan hv hP _ ih => exact .resLoan hv hP ih
  | activatedResBorrow hv hP _ ih => exact .activatedResBorrow hv hP ih
  | activatedResLoan hv hP _ ih => exact .activatedResLoan hv hP ih
  | fieldTuple hv hget hP _ ih => exact .fieldTuple hv hget hP ih
  | fieldAdt hv hget hP _ ih => exact .fieldAdt hv hget hP ih

/-- The child of an entry `inits_kept` does not descend into is read in one step. -/
theorem Value.UnkeptChild.read {u c : Value} {e : PathElem} (h : Value.UnkeptChild u e c) :
    Read u [e] c := by
  cases h with
  | var hv he => exact .var hv (by rw [he]) (.base rfl rfl)
  | bot hv he => exact .bot hv (by rw [he]) (.base rfl rfl)
  | virtualMutLoan hv he => exact .virtualMutLoan hv (by rw [he]) (.base rfl rfl)
  | cyclicMutBorrow hv he => exact .cyclicMutBorrow hv (by rw [he]) (.base rfl rfl)
  | cyclicResLoan hv he => exact .cyclicResLoan hv (by rw [he]) (.base rfl rfl)

/-- Whether the edge `e` of `v` leads to a `Value.UnkeptChild`: it depends on the head of `v`
    only, not on its children. -/
def Value.unkeptEdge : Value → PathElem → Bool
  | .var _ _, .var => true
  | .bot _ _, .bot => true
  | .virtualMutLoan .., .loan => true
  | .cyclicMutBorrow .., .cycle => true
  | .cyclicResLoan .., .loan => true
  | _, _ => false

theorem Value.UnkeptChild.unkeptEdge {v c : Value} {e : PathElem}
    (h : Value.UnkeptChild v e c) : v.unkeptEdge e = true := by
  cases h with
  | var hv he => subst hv he; rfl
  | bot hv he => subst hv he; rfl
  | virtualMutLoan hv he => subst hv he; rfl
  | cyclicMutBorrow hv he => subst hv he; rfl
  | cyclicResLoan hv he => subst hv he; rfl

theorem Value.UnkeptChild.of_unkeptEdge {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (hu : v.unkeptEdge e = true) : Value.UnkeptChild v e c := by
  cases v with
  | var a w =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact .var (by rw [hc]) rfl
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.unkeptEdge] at hu
  | bot w τ =>
      cases e with
      | bot =>
          cases w with
          | none => simp [Value.childAt] at hc
          | some w =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact .bot (by rw [hc]) rfl
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.unkeptEdge] at hu
  | virtualMutLoan α₀ α w τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact .virtualMutLoan (by rw [hc]) rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.unkeptEdge] at hu
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c w =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact .cyclicMutBorrow (by rw [hc]) rfl
      | var | deref | loan | bot | field | ifThenElse => simp [Value.unkeptEdge] at hu
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact .cyclicResLoan (by rw [hc]) rfl
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.unkeptEdge] at hu
  | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | fakeMutLoan | shrLoan
  | shrBorrow | deadShrBorrow | resLoan | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResBorrow | box | adt | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.unkeptEdge] at hu

/-- Two nodes with the same unkept edges have the same unkept children, up to the child. -/
theorem Value.UnkeptChild.transfer {n n' c₁ c₂ : Value} {e : PathElem}
    (hedge : n.unkeptEdge e = n'.unkeptEdge e) (hc : n'.childAt e = some c₁)
    (hu : Value.UnkeptChild n e c₂) : Value.UnkeptChild n' e c₁ :=
  .of_unkeptEdge hc (hedge ▸ hu.unkeptEdge)

/-- A write below an entry `inits_kept` does not descend into keeps `inits_kept` of the
    entry: its clause does not mention the child. -/
theorem Value.InitsKept.write_unkeptChild {Γ : BC.LftCtx} {X : Finset Lifetime}
    {u c new out : Value} {e : PathElem} {R : PathElems}
    (h : u.InitsKept Γ X) (hu : Value.UnkeptChild u e c) (hw : Write u (e :: R) new out) :
    out.InitsKept Γ X := by
  cases hu with
  | var hv he =>
      subst hv he
      cases hw with
      | var _ _ hout _ => exact .var hout
      | _ => simp only [reduceCtorEq] at *
  | bot hv he =>
      subst hv he
      cases hw with
      | bot _ _ hout _ => exact .bot hout
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv he =>
      subst hv he
      obtain ⟨hα₀, hα⟩ := h.virtualMutLoan_inv
      cases hw with
      | virtualMutLoan hv' _ hout _ =>
          cases hv'
          exact .virtualMutLoan hout hα₀ hα
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv he =>
      subst hv he
      cases hw with
      | cyclicMutBorrow _ _ hout _ => exact .cyclicMutBorrow hout
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv he =>
      subst hv he
      have hβ₀ := h.cyclicResLoan_inv
      cases hw with
      | cyclicResLoan hv' _ hout _ =>
          cases hv'
          exact .cyclicResLoan hout hβ₀
      | _ => simp only [reduceCtorEq] at *

/-- **A write that leaves the descent of `inits_kept` keeps `inits_kept`.** The written
    path follows a kept path `Q` to an entry `u` that `inits_kept` does not descend into, then
    goes below it. -/
theorem Value.InitsKept.write_keptPath_unkept {Γ : BC.LftCtx} {root u c new : Value}
    {Q R : PathElems} {e : PathElem}
    (hp : Value.KeptPath root Q u) (hu : Value.UnkeptChild u e c) :
    ∀ {X : Finset Lifetime} {out : Value}, root.InitsKept Γ X →
      Write root (Q ++ e :: R) new out → out.InitsKept Γ X := by
  induction hp with
  | base hP hw =>
      subst hP hw
      intro X out h hwr
      exact h.write_unkeptChild hu hwr
  | derefBox hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | derefBox hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .box hout (ih hu h.box_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hc⟩ := h.mutBorrow_inv
      cases hwr with
      | derefMutBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .mutBorrow hout hα₀ (ih hu hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fakeMutLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .fakeMutLoan hout (ih hu h.fakeMutLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | shrLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | shrLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .shrLoan hout (ih hu h.shrLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | ifThenElse hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | ifThenElse hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .ifThenElse hout (ih hu h.ifThenElse_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | resLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hβ₀, hc⟩ := h.resLoan_inv
      cases hwr with
      | resLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .resLoan hout hα₀ hβ₀ (ih hu hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .activatedResBorrow hout (ih hu h.activatedResBorrow_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .activatedResLoan hout (ih hu h.activatedResLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fieldTuple hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldTuple hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple hout (fun k hk => ?_)
          rw [List.getElem_set]
          split
          · exact ih hu (h.tuple_inv _ hi) hw'
          · exact h.tuple_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | @fieldAdt v w P T n cons αs? τs υs ηs τ_h_0? f υ_f Q' hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldAdt hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          cases cons with
          | true =>
              refine .adt hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hu (h.adt_inv _ hi) hw'
              · exact h.adt_inv k (by simpa using hk)
          | false =>
              refine .adtFolded hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hu (h.adtFolded_inv _ hi) hw'
              · exact h.adtFolded_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *

/-- `Value.InitsKept.write_unkeptChild` for `inits_frozen`. -/
theorem Value.InitsFrozen.write_unkeptChild {Γ : BC.LftCtx} {X : Finset Lifetime}
    {u c new out : Value} {e : PathElem} {R : PathElems}
    (h : u.InitsFrozen Γ X) (hu : Value.UnkeptChild u e c) (hw : Write u (e :: R) new out) :
    out.InitsFrozen Γ X := by
  cases hu with
  | var hv he =>
      subst hv he
      cases hw with
      | var _ _ hout _ => exact .var hout
      | _ => simp only [reduceCtorEq] at *
  | bot hv he =>
      subst hv he
      cases hw with
      | bot _ _ hout _ => exact .bot hout
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv he =>
      subst hv he
      have hα₀ := h.virtualMutLoan_inv
      cases hw with
      | virtualMutLoan hv' _ hout _ =>
          cases hv'
          exact .virtualMutLoan hout hα₀
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv he =>
      subst hv he
      cases hw with
      | cyclicMutBorrow _ _ hout _ => exact .cyclicMutBorrow hout
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv he =>
      subst hv he
      have hβ₀ := h.cyclicResLoan_inv
      cases hw with
      | cyclicResLoan hv' _ hout _ =>
          cases hv'
          exact .cyclicResLoan hout hβ₀
      | _ => simp only [reduceCtorEq] at *

/-- `Value.InitsKept.write_keptPath_unkept` for `inits_frozen`: `inits_frozen` descends along
    fewer steps than `inits_kept` (not into activated reserved borrows and loans, folded ADTs,
    and reserved loans with `res = false`), so such a write keeps it too. -/
theorem Value.InitsFrozen.write_keptPath_unkept {Γ : BC.LftCtx} {root u c new : Value}
    {Q R : PathElems} {e : PathElem}
    (hp : Value.KeptPath root Q u) (hu : Value.UnkeptChild u e c) :
    ∀ {X : Finset Lifetime} {out : Value}, root.InitsFrozen Γ X →
      Write root (Q ++ e :: R) new out → out.InitsFrozen Γ X := by
  induction hp with
  | base hP hw =>
      subst hP hw
      intro X out h hwr
      exact h.write_unkeptChild hu hwr
  | derefBox hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | derefBox hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .box hout (ih hu h.box_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hc⟩ := h.mutBorrow_inv
      cases hwr with
      | derefMutBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .mutBorrow hout hα₀ (ih hu hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fakeMutLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .fakeMutLoan hout (ih hu h.fakeMutLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | shrLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | shrLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .shrLoan hout (ih hu h.shrLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | ifThenElse hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | ifThenElse hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .ifThenElse hout (ih hu h.ifThenElse_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | resLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hβ₀, hc⟩ := h.resLoan_inv
      cases hwr with
      | resLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .resLoan hout hα₀ hβ₀ (fun hres => ih hu (hc hres) hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResBorrow _ _ hout _ => exact .activatedResBorrow hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResLoan _ _ hout _ => exact .activatedResLoan hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fieldTuple hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldTuple hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple hout (fun k hk => ?_)
          rw [List.getElem_set]
          split
          · exact ih hu (h.tuple_inv _ hi) hw'
          · exact h.tuple_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | @fieldAdt v w P T n cons αs? τs υs ηs τ_h_0? f υ_f Q' hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldAdt hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          cases cons with
          | true =>
              refine .adt hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hu (h.adt_inv _ hi) hw'
              · exact h.adt_inv k (by simpa using hk)
          | false => exact .adtFolded hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *

/-- `inits_kept` along a kept path, from the same property for the rewritten node. -/
theorem Value.InitsKept.write_keptPath {Γ : BC.LftCtx} {root u new : Value}
    {Q R : PathElems} (hp : Value.KeptPath root Q u)
    (hbase : ∀ {Y : Finset Lifetime} {out' : Value}, u.InitsKept Γ Y →
      Write u R new out' → out'.InitsKept Γ Y) :
    ∀ {X : Finset Lifetime} {out : Value}, root.InitsKept Γ X →
      Write root (Q ++ R) new out → out.InitsKept Γ X := by
  induction hp with
  | base hP hw =>
      subst hP hw
      intro X out h hwr
      exact hbase h hwr
  | derefBox hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | derefBox hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .box hout (ih hbase h.box_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hc⟩ := h.mutBorrow_inv
      cases hwr with
      | derefMutBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .mutBorrow hout hα₀ (ih hbase hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fakeMutLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .fakeMutLoan hout (ih hbase h.fakeMutLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | shrLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | shrLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .shrLoan hout (ih hbase h.shrLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | ifThenElse hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | ifThenElse hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .ifThenElse hout (ih hbase h.ifThenElse_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | resLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hβ₀, hc⟩ := h.resLoan_inv
      cases hwr with
      | resLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .resLoan hout hα₀ hβ₀ (ih hbase hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .activatedResBorrow hout (ih hbase h.activatedResBorrow_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .activatedResLoan hout (ih hbase h.activatedResLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fieldTuple hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldTuple hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple hout (fun k hk => ?_)
          rw [List.getElem_set]
          split
          · exact ih hbase (h.tuple_inv _ hi) hw'
          · exact h.tuple_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | @fieldAdt v w P T n cons αs? τs υs ηs τ_h_0? f υ_f Q' hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldAdt hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          cases cons with
          | true =>
              refine .adt hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hbase (h.adt_inv _ hi) hw'
              · exact h.adt_inv k (by simpa using hk)
          | false =>
              refine .adtFolded hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hbase (h.adtFolded_inv _ hi) hw'
              · exact h.adtFolded_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *

/-- `inits_frozen` along a kept path, from the same property for the rewritten node. -/
theorem Value.InitsFrozen.write_keptPath {Γ : BC.LftCtx} {root u new : Value}
    {Q R : PathElems} (hp : Value.KeptPath root Q u)
    (hbase : ∀ {Y : Finset Lifetime} {out' : Value}, u.InitsFrozen Γ Y →
      Write u R new out' → out'.InitsFrozen Γ Y) :
    ∀ {X : Finset Lifetime} {out : Value}, root.InitsFrozen Γ X →
      Write root (Q ++ R) new out → out.InitsFrozen Γ X := by
  induction hp with
  | base hP hw =>
      subst hP hw
      intro X out h hwr
      exact hbase h hwr
  | derefBox hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | derefBox hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .box hout (ih hbase h.box_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hc⟩ := h.mutBorrow_inv
      cases hwr with
      | derefMutBorrow hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .mutBorrow hout hα₀ (ih hbase hc hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fakeMutLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .fakeMutLoan hout (ih hbase h.fakeMutLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | shrLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | shrLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .shrLoan hout (ih hbase h.shrLoan_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | ifThenElse hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | ifThenElse hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .ifThenElse hout (ih hbase h.ifThenElse_inv hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | resLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      obtain ⟨hα₀, hβ₀, hc⟩ := h.resLoan_inv
      cases hwr with
      | resLoan hv' hP' hout hw' =>
          cases hv'
          cases hP'
          exact .resLoan hout hα₀ hβ₀ (fun hres => ih hbase (hc hres) hw')
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResBorrow hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResBorrow _ _ hout _ => exact .activatedResBorrow hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | activatedResLoan hv hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | activatedResLoan _ _ hout _ => exact .activatedResLoan hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | fieldTuple hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldTuple hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          refine .tuple hout (fun k hk => ?_)
          rw [List.getElem_set]
          split
          · exact ih hbase (h.tuple_inv _ hi) hw'
          · exact h.tuple_inv k (by simpa using hk)
      | _ => simp only [reduceCtorEq, List.cons_append] at *
  | @fieldAdt v w P T n cons αs? τs υs ηs τ_h_0? f υ_f Q' hv hget hP _ ih =>
      subst hv hP
      intro X out h hwr
      cases hwr with
      | fieldAdt hv' hget' hP' hout hw' =>
          cases hv'
          cases hP'
          rw [hget] at hget'
          cases hget'
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
          cases cons with
          | true =>
              refine .adt hout (fun k hk => ?_)
              rw [List.getElem_set]
              split
              · exact ih hbase (h.adt_inv _ hi) hw'
              · exact h.adt_inv k (by simpa using hk)
          | false => exact .adtFolded hout
      | _ => simp only [reduceCtorEq, List.cons_append] at *

/-- **A write keeps `inits_kept`** when the written node keeps it at every set `X`. -/
theorem Value.InitsKept.write_node {Γ : BC.LftCtx} {X : Finset Lifetime} {root ov nv out : Value}
    {P : PathElems} (h : root.InitsKept Γ X) (hr : Read root P ov) (hw : Write root P nv out)
    (hn : ∀ {Y : Finset Lifetime}, ov.InitsKept Γ Y → nv.InitsKept Γ Y) : out.InitsKept Γ X := by
  rcases Read.keptPath_or_unkept hr with hk | ⟨Q, R, e, u, c, rfl, hk, hu, -⟩
  · have hw' : Write root (P ++ []) nv out := by simpa using hw
    refine Value.InitsKept.write_keptPath hk (fun hY hwr => ?_) h hw'
    have he := hwr.det (.base rfl rfl)
    subst he
    exact hn hY
  · exact Value.InitsKept.write_keptPath_unkept hk hu h hw

/-- **A write keeps `inits_frozen`** when the written node keeps it at every set `X`. -/
theorem Value.InitsFrozen.write_node {Γ : BC.LftCtx} {X : Finset Lifetime}
    {root ov nv out : Value} {P : PathElems} (h : root.InitsFrozen Γ X) (hr : Read root P ov)
    (hw : Write root P nv out)
    (hn : ∀ {Y : Finset Lifetime}, ov.InitsFrozen Γ Y → nv.InitsFrozen Γ Y) :
    out.InitsFrozen Γ X := by
  rcases Read.keptPath_or_unkept hr with hk | ⟨Q, R, e, u, c, rfl, hk, hu, -⟩
  · have hw' : Write root (P ++ []) nv out := by simpa using hw
    refine Value.InitsFrozen.write_keptPath hk (fun hY hwr => ?_) h hw'
    have he := hwr.det (.base rfl rfl)
    subst he
    exact hn hY
  · exact Value.InitsFrozen.write_keptPath_unkept hk hu h hw

private theorem mem_foldl_lifetimes_set {vs : List Value} {i : Nat} {c : Value} {z : Lifetime}
    (hi : i < vs.length) (hc : c.toBC.lifetimes ⊆ vs[i].toBC.lifetimes)
    (hz : z ∈ ((vs.set i c).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    z ∈ (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  obtain ⟨τ, hτ, hzτ⟩ := (BC.Values.mem_foldl_lifetimes_iff.mp hz).resolve_left
    (Finset.notMem_empty z)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  rw [List.getElem_set] at hzτ
  split at hzτ
  · rename_i hik
    subst hik
    exact BC.Values.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, hc hzτ⟩)
  · exact BC.Values.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem (by simpa using hk), rfl⟩, hzτ⟩)

/-- **A write shrinking the lifetimes of the BC view of the written node shrinks those of the
    root.** -/
theorem Write.toBC_lifetimes_mono {src nv out : Value} {P : PathElems}
    (hw : Write src P nv out) :
    ∀ {ov : Value}, Read src P ov → nv.toBC.lifetimes ⊆ ov.toBC.lifetimes →
      out.toBC.lifetimes ⊆ src.toBC.lifetimes := by
  induction hw with
  | base hP hout =>
      intro ov hr hn
      subst hP hout
      rw [hr.det (.base rfl rfl)] at hn
      exact hn
  | var hv hP hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | derefBox hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, BC.Value.lifetimes]
      exact ih hrc hn
  | derefMutBorrow hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (subset_refl _) (ih hrc hn)
  | cyclicMutBorrow hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | virtualMutLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | fakeMutLoan hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC, BC.Value.lifetimes]
      exact Finset.union_subset_union (subset_refl _) (ih hrc hn)
  | bot hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | @shrLoan v v_n out v_inner out' vis ℓ α projs Pi hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases vis with
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (subset_refl _) (ih hrc hn)
      | false =>
          simp only [Value.toBC]
          exact ih hrc hn
  | activatedResBorrow hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases res with
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          exact Finset.union_subset_union (Finset.union_subset_union
            (Finset.union_subset_union (subset_refl _) (ih hrc hn)) (subset_refl _))
            (subset_refl _)
      | false =>
          cases vis with
          | true => simp only [Value.toBC, subset_refl]
          | false => simp only [Value.toBC, subset_refl]
  | activatedResLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.toBC, subset_refl]
  | @cyclicResLoan v v_n out v_c v'_c vis ℓ Α_c β₀ β τ_f τs projs Pi hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      cases vis with
      | true => simp only [Value.toBC, subset_refl]
      | false => simp only [Value.toBC, subset_refl]
  | fieldTuple hv hget hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hget] at hc
      cases hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.toBC, BC.Value.lifetimes]
      intro z hz
      exact mem_foldl_lifetimes_set hi (ih hrc hn) hz
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs τ_h_0? f projs Pi hv hget hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hget] at hc
      cases hc
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hget
      cases cons with
      | true =>
          simp only [Value.toBC, BC.Value.lifetimes]
          intro z hz
          exact mem_foldl_lifetimes_set hi (ih hrc hn) hz
      | false =>
          cases αs? with
          | none => simp only [Value.toBC, subset_refl]
          | some a => simp only [Value.toBC, subset_refl]
  | @ifThenElse source v_n target v v' s b τ_i_0 τ projs Pi hv hP hout _ ih =>
      intro ov hr hn
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases b with
      | true =>
          simp only [Value.toBC, if_true, BC.Value.lifetimes]
          exact Finset.union_subset_union (ih hrc hn) (subset_refl _)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false, BC.Value.lifetimes]
          exact Finset.union_subset_union (subset_refl _) (ih hrc hn)

private theorem Value.toBC_cyclicResLoan_retained {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {x y : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs x).toBC =
      (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs y).toBC := by
  cases vis with
  | true => simp only [Value.toBC]
  | false => simp only [Value.toBC]

/-- The BC view of the entry is independent of the child `inits_kept` does not descend
    into. -/
theorem Value.toBC_write_unkeptChild {u c new out : Value} {e : PathElem} {R : PathElems}
    (hu : Value.UnkeptChild u e c) (hw : Write u (e :: R) new out) :
    out.toBC = u.toBC := by
  cases hu with
  | var hv he =>
      subst hv he
      cases hw with
      | var hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | bot hv he =>
      subst hv he
      cases hw with
      | bot hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv he =>
      subst hv he
      cases hw with
      | virtualMutLoan hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv he =>
      subst hv he
      cases hw with
      | cyclicMutBorrow hv' _ hout _ =>
          cases hv'
          subst hout
          simp only [Value.toBC]
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv he =>
      subst hv he
      cases hw with
      | cyclicResLoan hv' _ hout _ =>
          cases hv'
          subst hout
          exact Value.toBC_cyclicResLoan_retained
      | _ => simp only [reduceCtorEq] at *

/-- **A write that leaves the descent of `inits_kept` keeps the BC view.** -/
theorem Value.toBC_write_keptPath_unkept {root u c new out : Value}
    {Q R : PathElems} {e : PathElem}
    (hp : Value.KeptPath root Q u) (hu : Value.UnkeptChild u e c)
    (hw : Write root (Q ++ e :: R) new out) : out.toBC = root.toBC := by
  obtain ⟨v₁, v₁', hr, hw₁, hw₀⟩ := hw.split
  have hv₁ : v₁ = u := hr.det hp.read
  subst hv₁
  exact hw₀.toBC_congr hr (Value.toBC_write_unkeptChild hu hw₁)

/-! ### Transports of the third conjunct of the framing rule -/

/-- `Env.OuterFramesViewFrozen.envWrite_of_lt` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.envWrite_of_lt {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesInitsKept Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length)
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ Ω' := by
  have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
  cases hwrite with
  | base _ _ hΩ =>
      subst hΩ
      exact h.update_of_lt hlt hsub

/-- `Env.OuterFramesViewFrozen.envWrite` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.envWrite {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesInitsKept Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists)
    (hnew : ∀ {root out : Value} (x : String), Ω.lookup π.pos = some root →
      Write root π.projs new out →
      (.named x, root) ∈ Ω.outFrames.bindings →
      root.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists) →
      out.InitsKept Γ.toLftCtx (Γ.hidden \ Ω.hiddenLists)) :
    Env.OuterFramesInitsKept Γ Ω' := by
  have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
  cases hwrite with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      exact h.update hlook hsub (fun x hx hinits => hnew x hlook hwr hx hinits)

/-- **The framing rule across a write of a node** whose BC view has fewer lifetimes and which
    keeps `inits_frozen`, listing only listed lifetimes; the write may be in any frame. -/
theorem Env.OuterFramesViewFrozen.envWrite_node {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {ov nv : Value} (h : Env.OuterFramesViewFrozen Γ Ω) (hr : EnvRead Ω π ov)
    (hw : EnvWrite Ω π nv Ω') (hlists : nv.hiddenLists ⊆ Ω.hiddenLists)
    (hview : nv.toBC.lifetimes ⊆ ov.toBC.lifetimes)
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsFrozen Γ.toLftCtx Y → nv.InitsFrozen Γ.toLftCtx Y) :
    Env.OuterFramesViewFrozen Γ Ω' := by
  refine h.envWrite hw hlists (fun x hlook hwr _ hv hi => ?_)
  cases hr with
  | base hl hrr =>
      rw [hlook] at hl
      cases hl
      exact ⟨(hwr.toBC_lifetimes_mono hrr hview).trans hv, hi.write_node hrr hwr hin⟩

/-- `Env.OuterFramesViewFrozen.envWrite_node` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.envWrite_node {Γ : LftCtx} {Ω Ω' : Env} {π : Path}
    {ov nv : Value} (h : Env.OuterFramesInitsKept Γ Ω) (hr : EnvRead Ω π ov)
    (hw : EnvWrite Ω π nv Ω') (hlists : nv.hiddenLists ⊆ Ω.hiddenLists)
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsKept Γ.toLftCtx Y → nv.InitsKept Γ.toLftCtx Y) :
    Env.OuterFramesInitsKept Γ Ω' := by
  refine h.envWrite hw hlists (fun x hlook hwr _ hi => ?_)
  cases hr with
  | base hl hrr =>
      rw [hlook] at hl
      cases hl
      exact hi.write_node hrr hwr hin

/-- Updating an outer position `i` replaces exactly one binding of the outer frames. -/
theorem Env.mem_outFrames_bindings_update_of_ge {Ω : Env} {i : Nat} {v w : Value} {b : Binder}
    (hget : Ω.bindings[i]? = some (b, w)) (hge : ¬ i < Ω.curFrame.bindings.length)
    {p : Binder × Value} (hp : p ∈ (Ω.update i v).outFrames.bindings) :
    p ∈ Ω.outFrames.bindings ∨ p = (b, v) := by
  have hall := Env.bindings_update Ω i v hget
  rw [Env.bindings_eq_curFrame_append, Env.bindings_eq_curFrame_append (Ω := Ω),
    List.set_append_right _ _ (by omega)] at hall
  have hlen := Env.curFrame_bindings_length_update Ω i v
  have hafter := (List.append_inj hall hlen).2
  rw [Env.outFrames_bindings, hafter] at hp
  rw [Env.outFrames_bindings]
  exact List.mem_or_eq_of_mem_set hp

/-- **The framing-rule cases of a write position**: the current frame, an outer anonymous
    binding, or an outer named binding below an entry `inits_kept` does not descend into (the
    positions `Env.dyingTarget_cases_*` leave for a dying target). -/
def Env.FramingWritePos (Ω : Env) (π : Path) : Prop :=
  π.pos < Ω.curFrame.bindings.length ∨
    ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
      (b = .anon ∨ ∃ (Q R : PathElems) (e : PathElem) (u c : Value),
        π.projs = Q ++ e :: R ∧ Value.KeptPath root Q u ∧ Value.UnkeptChild u e c)

/-- `Env.OuterFramesInitsKept` is kept by a write at a framing-rule write position. -/
theorem Env.OuterFramesInitsKept.envWrite_framing {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesInitsKept Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists)
    (hpos : Env.FramingWritePos Ω π) :
    Env.OuterFramesInitsKept Γ Ω' := by
  rcases hpos with hcur | ⟨b, root, hget, hb⟩
  · exact h.envWrite_of_lt hwrite hcur hlists
  · have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
    have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ Ω'.hiddenLists :=
      Finset.sdiff_subset_sdiff (subset_refl _) hsub
    by_cases hcur : π.pos < Ω.curFrame.bindings.length
    · exact h.envWrite_of_lt hwrite hcur hlists
    · cases hwrite with
      | @base root' out hlook hwr hΩ =>
          subst hΩ
          have hlook' : Ω.lookup π.pos = some root := by
            simp only [Env.lookup, hget, Option.map_some]
          rw [hlook'] at hlook
          injection hlook with hroot
          subst root'
          intro x v hmem
          rcases Env.mem_outFrames_bindings_update_of_ge hget hcur hmem with hold | heq
          · exact (h x v hold).mono (subset_refl _) hX
          · injection heq with hbx hv
            subst hv
            rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
            · rw [hanon] at hbx
              cases hbx
            · subst hbx
              have hrootMem : (.named x, root) ∈ Ω.outFrames.bindings := by
                have hget' := hget
                rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hget'
                rw [Ω.outFrames_bindings]
                exact List.mem_of_getElem? hget'
              rw [hP] at hwr
              exact (Value.InitsKept.write_keptPath_unkept hk hu (h x root hrootMem) hwr).mono
                (subset_refl _) hX

/-- `Env.OuterFramesViewFrozen` is kept by a write at a framing-rule write position. -/
theorem Env.OuterFramesViewFrozen.envWrite_framing {Γ : LftCtx} {Ω Ω' : Env}
    {π : Path} {new : Value}
    (h : Env.OuterFramesViewFrozen Γ Ω)
    (hwrite : EnvWrite Ω π new Ω')
    (hlists : new.hiddenLists ⊆ Ω.hiddenLists)
    (hpos : Env.FramingWritePos Ω π) :
    Env.OuterFramesViewFrozen Γ Ω' := by
  rcases hpos with hcur | ⟨b, root, hget, hb⟩
  · exact h.envWrite_of_lt hwrite hcur hlists
  · have hsub : Ω'.hiddenLists ⊆ Ω.hiddenLists := hwrite.hiddenLists_subset_of hlists
    have hX : Γ.hidden \ Ω.hiddenLists ⊆ Γ.hidden \ Ω'.hiddenLists :=
      Finset.sdiff_subset_sdiff (subset_refl _) hsub
    by_cases hcur : π.pos < Ω.curFrame.bindings.length
    · exact h.envWrite_of_lt hwrite hcur hlists
    · cases hwrite with
      | @base root' out hlook hwr hΩ =>
          subst hΩ
          have hlook' : Ω.lookup π.pos = some root := by
            simp only [Env.lookup, hget, Option.map_some]
          rw [hlook'] at hlook
          injection hlook with hroot
          subst root'
          intro x v hmem
          rcases Env.mem_outFrames_bindings_update_of_ge hget hcur hmem with hold | heq
          · obtain ⟨hview, hinits⟩ := h x v hold
            exact ⟨hview, hinits.mono (subset_refl _) hX⟩
          · injection heq with hbx hv
            subst hv
            rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
            · rw [hanon] at hbx
              cases hbx
            · subst hbx
              have hrootMem : (.named x, root) ∈ Ω.outFrames.bindings := by
                have hget' := hget
                rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hget'
                rw [Ω.outFrames_bindings]
                exact List.mem_of_getElem? hget'
              obtain ⟨hview, hinits⟩ := h x root hrootMem
              rw [hP] at hwr
              refine ⟨?_, ?_⟩
              · rw [Value.toBC_write_keptPath_unkept hk hu hwr]
                exact hview
              · exact (Value.InitsFrozen.write_keptPath_unkept hk hu hinits hwr).mono
                  (subset_refl _) hX

/-- The framing rule's first two conjuncts at a fixed set `X` (proof-only). -/
def Env.OuterFramesViewAt (Γ : LftCtx) (X : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
    v.toBC.lifetimes ⊆ Γ.frozen ∧ v.InitsFrozen Γ.toLftCtx X

/-- The framing rule's third conjunct at a fixed set `X` (proof-only). -/
def Env.OuterFramesKeptAt (Γ : LftCtx) (X : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
    v.InitsKept Γ.toLftCtx X

private theorem Env.outFrames_write_cases {Ω Ω' : Env} {π : Path} {new : Value}
    (hwrite : EnvWrite Ω π new Ω') (hpos : Env.FramingWritePos Ω π)
    {x : String} {v : Value} (hmem : (.named x, v) ∈ Ω'.outFrames.bindings) :
    (.named x, v) ∈ Ω.outFrames.bindings ∨
      ∃ root Q R e u c, (.named x, root) ∈ Ω.outFrames.bindings ∧
        Value.KeptPath root Q u ∧ Value.UnkeptChild u e c ∧
        Write root (Q ++ e :: R) new v := by
  cases hwrite with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      by_cases hcur : π.pos < Ω.curFrame.bindings.length
      · rw [Env.outFrames_bindings_update_of_lt Ω _ _ hcur] at hmem
        exact Or.inl hmem
      · rcases hpos with hcur' | ⟨b, root', hget, hb⟩
        · exact absurd hcur' hcur
        · have hlook' : Ω.lookup π.pos = some root' := by
            simp only [Env.lookup, hget, Option.map_some]
          rw [hlook'] at hlook
          injection hlook with hroot
          subst root'
          rcases Env.mem_outFrames_bindings_update_of_ge hget hcur hmem with hold | heq
          · exact Or.inl hold
          · injection heq with hbx hv
            subst hv
            rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
            · rw [hanon] at hbx
              cases hbx
            · subst hbx
              have hrootMem : (.named x, root) ∈ Ω.outFrames.bindings := by
                have hget' := hget
                rw [Ω.bindings_eq_curFrame_append,
                  List.getElem?_append_right (by omega)] at hget'
                rw [Ω.outFrames_bindings]
                exact List.mem_of_getElem? hget'
              rw [hP] at hwr
              exact Or.inr ⟨root, Q, R, e, u, c, hrootMem, hk, hu, hwr⟩

/-- `Env.OuterFramesViewAt` is kept by a write at a framing-rule write position, whatever
    the written value. -/
theorem Env.OuterFramesViewAt.envWrite_framing {Γ : LftCtx} {X : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {new : Value} (h : Env.OuterFramesViewAt Γ X Ω)
    (hwrite : EnvWrite Ω π new Ω') (hpos : Env.FramingWritePos Ω π) :
    Env.OuterFramesViewAt Γ X Ω' := by
  intro x v hmem
  rcases Env.outFrames_write_cases hwrite hpos hmem with hold | ⟨root, Q, R, e, u, c, hm, hk, hu, hwr⟩
  · exact h x v hold
  · obtain ⟨hview, hinits⟩ := h x root hm
    exact ⟨(Value.toBC_write_keptPath_unkept hk hu hwr) ▸ hview,
      Value.InitsFrozen.write_keptPath_unkept hk hu hinits hwr⟩

/-- `Env.OuterFramesKeptAt` is kept by a write at a framing-rule write position. -/
theorem Env.OuterFramesKeptAt.envWrite_framing {Γ : LftCtx} {X : Finset Lifetime}
    {Ω Ω' : Env} {π : Path} {new : Value} (h : Env.OuterFramesKeptAt Γ X Ω)
    (hwrite : EnvWrite Ω π new Ω') (hpos : Env.FramingWritePos Ω π) :
    Env.OuterFramesKeptAt Γ X Ω' := by
  intro x v hmem
  rcases Env.outFrames_write_cases hwrite hpos hmem with hold | ⟨root, Q, R, e, u, c, hm, hk, hu, hwr⟩
  · exact h x v hold
  · exact Value.InitsKept.write_keptPath_unkept hk hu (h x root hm) hwr

/-- **The framing rule across two writes at framing-rule write positions** whose result lists
    no new hidden lifetime (a give-back: the intermediate environment may list fewer). -/
theorem Env.OuterFramesViewFrozen.envWrite₂_framing {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π₁ π₂ : Path} {n₁ n₂ : Value} (h : Env.OuterFramesViewFrozen Γ Ω)
    (hw₁ : EnvWrite Ω π₁ n₁ Ω₁) (hpos₁ : Env.FramingWritePos Ω π₁)
    (hw₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) (hpos₂ : Env.FramingWritePos Ω₁ π₂)
    (hlists : Ω₂.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ Ω₂ := by
  have h₂ : Env.OuterFramesViewAt Γ (Γ.hidden \ Ω.hiddenLists) Ω₂ :=
    ((show Env.OuterFramesViewAt Γ (Γ.hidden \ Ω.hiddenLists) Ω from h).envWrite_framing
      hw₁ hpos₁).envWrite_framing hw₂ hpos₂
  intro x v hmem
  obtain ⟨hview, hinits⟩ := h₂ x v hmem
  exact ⟨hview, hinits.mono (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)⟩

/-- `Env.OuterFramesViewFrozen.envWrite₂_framing` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.envWrite₂_framing {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π₁ π₂ : Path} {n₁ n₂ : Value} (h : Env.OuterFramesInitsKept Γ Ω)
    (hw₁ : EnvWrite Ω π₁ n₁ Ω₁) (hpos₁ : Env.FramingWritePos Ω π₁)
    (hw₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) (hpos₂ : Env.FramingWritePos Ω₁ π₂)
    (hlists : Ω₂.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ Ω₂ := by
  have h₂ : Env.OuterFramesKeptAt Γ (Γ.hidden \ Ω.hiddenLists) Ω₂ :=
    ((show Env.OuterFramesKeptAt Γ (Γ.hidden \ Ω.hiddenLists) Ω from h).envWrite_framing
      hw₁ hpos₁).envWrite_framing hw₂ hpos₂
  intro x v hmem
  exact (h₂ x v hmem).mono (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)

/-- A property of the named bindings of the outer frames across a write: only the written
    root, when it is a named binding of the outer frames, changes. -/
theorem Env.outerNamed_envWrite {Q : Value → Prop} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings → Q v)
    (hw : EnvWrite Ω π new Ω')
    (hroot : ∀ (x : String) {root out : Value}, Ω.bindings[π.pos]? = some (.named x, root) →
      ¬ π.pos < Ω.curFrame.bindings.length → Write root π.projs new out → Q root → Q out) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω'.outFrames.bindings → Q v := by
  cases hw with
  | @base root out hlook hwr hΩ =>
      subst hΩ
      intro x v hmem
      by_cases hcur : π.pos < Ω.curFrame.bindings.length
      · rw [Env.outFrames_bindings_update_of_lt Ω _ _ hcur] at hmem
        exact h x v hmem
      · obtain ⟨⟨b, root'⟩, hget, hroot'⟩ := Option.map_eq_some_iff.mp hlook
        simp only at hroot'
        subst hroot'
        rcases Env.mem_outFrames_bindings_update_of_ge hget hcur hmem with hold | heq
        · exact h x v hold
        · injection heq with hbx hv
          subst hv hbx
          have hrootMem : (.named x, root') ∈ Ω.outFrames.bindings := by
            have hget' := hget
            rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hget'
            rw [Ω.outFrames_bindings]
            exact List.mem_of_getElem? hget'
          exact hroot x hget hcur hwr (h x root' hrootMem)

/-- `Env.OuterFramesViewAt` across the write of a node whose BC view has fewer lifetimes and
    which keeps `inits_frozen`, in any frame. -/
theorem Env.OuterFramesViewAt.envWrite_node {Γ : LftCtx} {X : Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {ov nv : Value} (h : Env.OuterFramesViewAt Γ X Ω) (hr : EnvRead Ω π ov)
    (hw : EnvWrite Ω π nv Ω') (hview : nv.toBC.lifetimes ⊆ ov.toBC.lifetimes)
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsFrozen Γ.toLftCtx Y → nv.InitsFrozen Γ.toLftCtx Y) :
    Env.OuterFramesViewAt Γ X Ω' := by
  refine Env.outerNamed_envWrite
    (Q := fun v => v.toBC.lifetimes ⊆ Γ.frozen ∧ v.InitsFrozen Γ.toLftCtx X) h hw
    (fun x root out hget _ hwr hroot => ?_)
  cases hr with
  | base hl hrr =>
      have hl' : Ω.lookup π.pos = some root := by
        simp only [Env.lookup, hget, Option.map_some]
      rw [hl'] at hl
      cases hl
      exact ⟨(hwr.toBC_lifetimes_mono hrr hview).trans hroot.1, hroot.2.write_node hrr hwr hin⟩

/-- `Env.OuterFramesKeptAt` across the write of a node which keeps `inits_kept`, in any
    frame. -/
theorem Env.OuterFramesKeptAt.envWrite_node {Γ : LftCtx} {X : Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {ov nv : Value} (h : Env.OuterFramesKeptAt Γ X Ω) (hr : EnvRead Ω π ov)
    (hw : EnvWrite Ω π nv Ω')
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsKept Γ.toLftCtx Y → nv.InitsKept Γ.toLftCtx Y) :
    Env.OuterFramesKeptAt Γ X Ω' := by
  refine Env.outerNamed_envWrite (Q := fun v => v.InitsKept Γ.toLftCtx X) h hw
    (fun x root out hget _ hwr hroot => ?_)
  cases hr with
  | base hl hrr =>
      have hl' : Ω.lookup π.pos = some root := by
        simp only [Env.lookup, hget, Option.map_some]
      rw [hl'] at hl
      cases hl
      exact hroot.write_node hrr hwr hin

/-- **The framing rule across a node write then a framing-rule write** (ReorgEnd-CyclicMutableBorrow,
    the resolution of a cyclic reservation): the first write rewrites the owner of a cycle in
    place, possibly on a kept path, into a node with fewer view lifetimes keeping
    `inits_frozen`; the second writes at the target's place, a framing-rule write position; the
    result lists no new hidden lifetime. -/
theorem Env.OuterFramesViewFrozen.envWrite_node_framing {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π₁ π₂ : Path} {ov n₁ n₂ : Value} (h : Env.OuterFramesViewFrozen Γ Ω)
    (hr₁ : EnvRead Ω π₁ ov) (hw₁ : EnvWrite Ω π₁ n₁ Ω₁)
    (hview : n₁.toBC.lifetimes ⊆ ov.toBC.lifetimes)
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsFrozen Γ.toLftCtx Y → n₁.InitsFrozen Γ.toLftCtx Y)
    (hw₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) (hpos₂ : Env.FramingWritePos Ω₁ π₂)
    (hlists : Ω₂.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesViewFrozen Γ Ω₂ := by
  have h₂ : Env.OuterFramesViewAt Γ (Γ.hidden \ Ω.hiddenLists) Ω₂ :=
    (((show Env.OuterFramesViewAt Γ (Γ.hidden \ Ω.hiddenLists) Ω from h).envWrite_node
      hr₁ hw₁ hview hin).envWrite_framing hw₂ hpos₂)
  intro x v hmem
  obtain ⟨hv, hi⟩ := h₂ x v hmem
  exact ⟨hv, hi.mono (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)⟩

/-- `Env.OuterFramesViewFrozen.envWrite_node_framing` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.envWrite_node_framing {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π₁ π₂ : Path} {ov n₁ n₂ : Value} (h : Env.OuterFramesInitsKept Γ Ω)
    (hr₁ : EnvRead Ω π₁ ov) (hw₁ : EnvWrite Ω π₁ n₁ Ω₁)
    (hin : ∀ {Y : Finset Lifetime}, ov.InitsKept Γ.toLftCtx Y → n₁.InitsKept Γ.toLftCtx Y)
    (hw₂ : EnvWrite Ω₁ π₂ n₂ Ω₂) (hpos₂ : Env.FramingWritePos Ω₁ π₂)
    (hlists : Ω₂.hiddenLists ⊆ Ω.hiddenLists) :
    Env.OuterFramesInitsKept Γ Ω₂ := by
  have h₂ : Env.OuterFramesKeptAt Γ (Γ.hidden \ Ω.hiddenLists) Ω₂ :=
    (((show Env.OuterFramesKeptAt Γ (Γ.hidden \ Ω.hiddenLists) Ω from h).envWrite_node
      hr₁ hw₁ hin).envWrite_framing hw₂ hpos₂)
  intro x v hmem
  exact (h₂ x v hmem).mono (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)

/-- `Env.OuterFramesViewFrozen.consAnonList` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.consAnonList {Γ : LftCtx} {held held' : List Value}
    {Ω Ω' : Env}
    (h : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω))
    (hout : Ω'.outFrames = Ω.outFrames)
    (hlists : (Env.consAnonList held' Ω').hiddenLists ⊆
      (Env.consAnonList held Ω).hiddenLists) :
    Env.OuterFramesInitsKept Γ (Env.consAnonList held' Ω') :=
  h.of_subset (subset_refl _) (Finset.sdiff_subset_sdiff (subset_refl _) hlists)
    (fun x v hmem => by
      rw [Env.outFrames_consAnonList, hout] at hmem
      rwa [Env.outFrames_consAnonList])

/-- Dropping the held values keeps the framing rule: it lists less. -/
theorem Env.OuterFramesViewFrozen.dropHeld {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesViewFrozen Γ (Env.consAnonList held Ω)) :
    Env.OuterFramesViewFrozen Γ Ω := by
  have h' := h.consAnonList (held' := []) (Ω' := Ω) rfl
    (Env.hiddenLists_consAnonList_mono (by simp))
  simpa only [Env.consAnonList_nil] using h'

/-- `Env.OuterFramesViewFrozen.dropHeld` for the third conjunct. -/
theorem Env.OuterFramesInitsKept.dropHeld {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω)) :
    Env.OuterFramesInitsKept Γ Ω := by
  have h' := h.consAnonList (held' := []) (Ω' := Ω) rfl
    (Env.hiddenLists_consAnonList_mono (by simp))
  simpa only [Env.consAnonList_nil] using h'

/-! ### Meets of the initial-lifetime checks -/

/-- **Meet of two `inits_frozen` checks**: an initial lifetime `inits_frozen(F₁, X₁, v)` allows
    through `X₁` is not frozen in `F₂`, so `inits_frozen(F₂, X₂, v)` allows it through `X₂`. -/
theorem Value.InitsFrozen.meet {F₁ F₂ : BC.LftCtx} {X₁ X₂ : Finset Lifetime} {v : Value}
    (h₁ : v.InitsFrozen F₁ X₁) (hdis : X₁ ∩ F₂.frozen = ∅) :
    v.InitsFrozen F₂ X₂ → v.InitsFrozen F₁ X₂ := by
  have hnot : ∀ {a}, a ∈ X₁ → a ∉ F₂.frozen := fun {a} ha hf => by
    have hm : a ∈ X₁ ∩ F₂.frozen := Finset.mem_inter.mpr ⟨ha, hf⟩
    rw [hdis] at hm
    exact Finset.notMem_empty a hm
  induction h₁ with
  | lit hv => intro _; exact .lit hv
  | var hv => intro _; exact .var hv
  | bot hv => intro _; exact .bot hv
  | fnPtr hv => intro _; exact .fnPtr hv
  | deadMutBorrow hv => intro _; exact .deadMutBorrow hv
  | deadShrBorrow hv => intro _; exact .deadShrBorrow hv
  | cyclicMutLoan hv => intro _; exact .cyclicMutLoan hv
  | cyclicMutBorrow hv => intro _; exact .cyclicMutBorrow hv
  | cyclicResBorrow hv => intro _; exact .cyclicResBorrow hv
  | activatedResBorrow hv => intro _; exact .activatedResBorrow hv
  | activatedResLoan hv => intro _; exact .activatedResLoan hv
  | adtFolded hv => intro _; exact .adtFolded hv
  | tuple hv _ ih =>
      intro h₂; subst hv
      exact .tuple rfl fun i hi => ih i hi (h₂.tuple_inv i hi)
  | adt hv _ ih =>
      intro h₂; subst hv
      exact .adt rfl fun k hk => ih k hk (h₂.adt_inv k hk)
  | box hv _ ih => intro h₂; subst hv; exact .box rfl (ih h₂.box_inv)
  | fakeMutLoan hv _ ih => intro h₂; subst hv; exact .fakeMutLoan rfl (ih h₂.fakeMutLoan_inv)
  | shrLoan hv _ ih => intro h₂; subst hv; exact .shrLoan rfl (ih h₂.shrLoan_inv)
  | ifThenElse hv _ ih => intro h₂; subst hv; exact .ifThenElse rfl (ih h₂.ifThenElse_inv)
  | mutBorrow hv hα _ ih =>
      intro h₂; subst hv
      obtain ⟨hα₂, hc⟩ := h₂.mutBorrow_inv
      refine .mutBorrow rfl ?_ (ih hc)
      rcases hα with hα | ⟨-, hα⟩
      · exact Or.inl hα
      · exact Or.inr (hα₂.resolve_left (hnot hα))
  | shrBorrow hv hα => intro _; exact .shrBorrow hv hα
  | mutLoan hv hα => intro _; exact .mutLoan hv hα
  | virtualMutLoan hv hα => intro _; exact .virtualMutLoan hv hα
  | resBorrow hv hα hβ => intro _; exact .resBorrow hv hα hβ
  | resLoan hv hα hβ _ ih =>
      intro h₂; subst hv
      exact .resLoan rfl hα hβ fun hres => ih hres (h₂.resLoan_inv.2.2 hres)
  | cyclicResLoan hv hβ => intro _; exact .cyclicResLoan hv hβ

/-- **Meet of two `inits_kept` checks** (`Value.InitsFrozen.meet`); the hidden lists of `v`,
    which `inits_kept` adds below a folded ADT, are not frozen in `F₂` either. -/
theorem Value.InitsKept.meet {F₁ F₂ : BC.LftCtx} {X₁ : Finset Lifetime} {v : Value}
    (h₁ : v.InitsKept F₁ X₁) :
    ∀ {X₂ : Finset Lifetime}, (X₁ ∪ v.hiddenLists) ∩ F₂.frozen = ∅ →
      v.InitsKept F₂ X₂ → v.InitsKept F₁ X₂ := by
  have hnot : ∀ {S : Finset Lifetime} {a}, S ∩ F₂.frozen = ∅ → a ∈ S → a ∉ F₂.frozen :=
    fun hdis ha hf => by
      have hm := Finset.mem_inter.mpr ⟨ha, hf⟩
      rw [hdis] at hm
      exact Finset.notMem_empty _ hm
  have hsub : ∀ {S T : Finset Lifetime}, S ⊆ T → T ∩ F₂.frozen = ∅ → S ∩ F₂.frozen = ∅ :=
    fun hST hT => Finset.subset_empty.mp (hT ▸ Finset.inter_subset_inter_right hST)
  have hstep : ∀ {X₁ X₂ : Finset Lifetime} {S : Finset Lifetime} {a : Lifetime},
      (X₁ ∪ S) ∩ F₂.frozen = ∅ → a ∈ F₁.frozen ∪ X₁ → a ∈ F₂.frozen ∪ X₂ →
        a ∈ F₁.frozen ∪ X₂ := by
    intro X₁ X₂ S a hdis h₁ h₂
    rcases Finset.mem_union.mp h₁ with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((Finset.mem_union.mp h₂).resolve_left
        (hnot hdis (Finset.mem_union_left _ h)))
  induction h₁ with
  | lit hv => intro _ _ _; exact .lit hv
  | var hv => intro _ _ _; exact .var hv
  | bot hv => intro _ _ _; exact .bot hv
  | fnPtr hv => intro _ _ _; exact .fnPtr hv
  | deadMutBorrow hv => intro _ _ _; exact .deadMutBorrow hv
  | deadShrBorrow hv => intro _ _ _; exact .deadShrBorrow hv
  | cyclicMutLoan hv => intro _ _ _; exact .cyclicMutLoan hv
  | cyclicMutBorrow hv => intro _ _ _; exact .cyclicMutBorrow hv
  | cyclicResBorrow hv => intro _ _ _; exact .cyclicResBorrow hv
  | shrBorrow hv => intro _ _ _; exact .shrBorrow hv
  | tuple hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .tuple rfl fun i hi => ih i hi
        (hsub (Finset.union_subset_union (subset_refl _) (Value.hiddenLists_tuple_get i hi)) hdis)
        (h₂.tuple_inv i hi)
  | adt hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .adt rfl fun k hk => ih k hk
        (hsub (Finset.union_subset_union (subset_refl _) (Value.hiddenLists_adt_get k hk)) hdis)
        (h₂.adt_inv k hk)
  | adtFolded hv _ ih =>
      intro X₂ hdis h₂; subst hv
      refine .adtFolded rfl fun k hk => ih k hk (hsub ?_ hdis) (h₂.adtFolded_inv k hk)
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_union_left _ ha
        · exact Finset.mem_union_right _ (Value.mem_hiddenLists_adt (List.mem_toFinset.mp ha))
      · exact Finset.mem_union_right _ (Value.hiddenLists_adt_get k hk ha)
  | box hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .box rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_box.ge) hdis) h₂.box_inv)
  | fakeMutLoan hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .fakeMutLoan rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_fakeMutLoan.ge) hdis) h₂.fakeMutLoan_inv)
  | shrLoan hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .shrLoan rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_shrLoan.ge) hdis) h₂.shrLoan_inv)
  | ifThenElse hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .ifThenElse rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_ifThenElse.ge) hdis) h₂.ifThenElse_inv)
  | activatedResBorrow hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .activatedResBorrow rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_activatedResBorrow.ge) hdis) h₂.activatedResBorrow_inv)
  | activatedResLoan hv _ ih =>
      intro X₂ hdis h₂; subst hv
      exact .activatedResLoan rfl (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_activatedResLoan.ge) hdis) h₂.activatedResLoan_inv)
  | mutBorrow hv hα _ ih =>
      intro X₂ hdis h₂; subst hv
      obtain ⟨hα₂, hc⟩ := h₂.mutBorrow_inv
      exact .mutBorrow rfl (hstep hdis hα hα₂) (ih (hsub (Finset.union_subset_union (subset_refl _)
        Value.hiddenLists_mutBorrow.ge) hdis) hc)
  | mutLoan hv hα =>
      intro X₂ hdis h₂; subst hv
      exact .mutLoan rfl (hstep hdis hα h₂.mutLoan_inv)
  | virtualMutLoan hv hα₀ hα =>
      intro X₂ hdis h₂; subst hv
      obtain ⟨hα₀₂, hα₂⟩ := h₂.virtualMutLoan_inv
      exact .virtualMutLoan rfl (hstep hdis hα₀ hα₀₂) (hstep hdis hα hα₂)
  | resBorrow hv hα hβ =>
      intro X₂ hdis h₂; subst hv
      obtain ⟨hα₂, hβ₂⟩ := h₂.resBorrow_inv
      exact .resBorrow rfl (hstep hdis hα hα₂) (hstep hdis hβ hβ₂)
  | resLoan hv hα hβ _ ih =>
      intro X₂ hdis h₂; subst hv
      obtain ⟨hα₂, hβ₂, hc⟩ := h₂.resLoan_inv
      exact .resLoan rfl (hstep hdis hα hα₂) (hstep hdis hβ hβ₂)
        (ih (hsub (Finset.union_subset_union (subset_refl _)
          Value.hiddenLists_resLoan.ge) hdis) hc)
  | cyclicResLoan hv hβ =>
      intro X₂ hdis h₂; subst hv
      exact .cyclicResLoan rfl (hstep hdis hβ h₂.cyclicResLoan_inv)

/-! ### Cyclic targets off the kept paths of the outer frames -/

/-- Proof-only: the cyclic mutable loans and cyclic reserved borrows (the *targets* of the
    cycles, `Value.notCycleTarget`) of the named bindings of the outer frames lie below an entry
    `inits_kept` does not descend into (`Value.UnkeptChild`), so that an outer-frame write at
    their place is a framing-rule write position (`Env.FramingWritePos`). It holds whenever
    `Env.ClosedCycles` does (a target lies below the retained value of its owner, a
    `Value.UnkeptChild`), and is the cycle-placement fact of the invariant of
    Reorg-EndLifetimes: a give-back across frames may move a target into an outer frame while
    its owner stays in the current frame, but always to a framing-rule write position. -/
def Env.OuterCycleTargetsUnkept (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.outFrames.bindings →
    ∀ (P : PathElems) (w : Value), Value.KeptPath v P w → w.notCycleTarget

/-- No value reached along a kept path of `v` is a cycle target (proof-only): the clause of
    `Env.OuterCycleTargetsUnkept` for one binding. -/
def Value.KeptTargetsFree (v : Value) : Prop :=
  ∀ (P : PathElems) (w : Value), Value.KeptPath v P w → w.notCycleTarget

theorem Value.KeptPath.nil_inv {v w : Value} (h : Value.KeptPath v [] w) : w = v := by
  cases h with
  | base _ hw => exact hw
  | _ => simp only [reduceCtorEq] at *

theorem Value.KeptPath.cons_inv {v w : Value} {e : PathElem} {P : PathElems}
    (h : Value.KeptPath v (e :: P) w) : ∃ c, v.childAt e = some c ∧ Value.KeptPath c P w := by
  cases h with
  | base hP _ => cases hP
  | derefBox hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | derefMutBorrow hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | fakeMutLoan hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | shrLoan hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | ifThenElse hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | resLoan hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | activatedResBorrow hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | activatedResLoan hv hP hk => subst hv; cases hP; exact ⟨_, rfl, hk⟩
  | fieldTuple hv hget hP hk => subst hv; cases hP; exact ⟨_, hget, hk⟩
  | fieldAdt hv hget hP hk => subst hv; cases hP; exact ⟨_, hget, hk⟩

/-- No kept path crosses an entry `inits_kept` does not descend into. -/
theorem Value.UnkeptChild.not_keptPath {u c w : Value} {e : PathElem} {R : PathElems}
    (hu : Value.UnkeptChild u e c) (hk : Value.KeptPath u (e :: R) w) : False := by
  cases hu with
  | var hv he =>
      subst hv he
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | bot hv he =>
      subst hv he
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv he =>
      subst hv he
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv he =>
      subst hv he
      cases hk with
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv he =>
      subst hv he
      cases hk with
      | _ => simp only [reduceCtorEq] at *

/-- A kept path never goes below an entry `inits_kept` does not descend into. -/
theorem Value.KeptPath.not_unkept {root w u c : Value} {Q R : PathElems} {e : PathElem}
    (hk : Value.KeptPath root (Q ++ e :: R) w) (hq : Read root Q u)
    (hu : Value.UnkeptChild u e c) : False := by
  induction Q generalizing root with
  | nil =>
      have hu' : u = root := Read.det hq (.base rfl rfl)
      subst hu'
      exact hu.not_keptPath hk
  | cons q Q ih =>
      rw [List.cons_append] at hk
      obtain ⟨c₁, hc₁, hk₁⟩ := hk.cons_inv
      exact ih hk₁ (hq.after_child hc₁)

theorem Value.KeptPath.append {v u w : Value} {P R : PathElems} (h : Value.KeptPath v P u)
    (h' : Value.KeptPath u R w) : Value.KeptPath v (P ++ R) w := by
  induction h with
  | base hP hw => subst hP hw; exact h'
  | derefBox hv hP _ ih => subst hP; exact .derefBox hv rfl (ih h')
  | derefMutBorrow hv hP _ ih => subst hP; exact .derefMutBorrow hv rfl (ih h')
  | fakeMutLoan hv hP _ ih => subst hP; exact .fakeMutLoan hv rfl (ih h')
  | shrLoan hv hP _ ih => subst hP; exact .shrLoan hv rfl (ih h')
  | ifThenElse hv hP _ ih => subst hP; exact .ifThenElse hv rfl (ih h')
  | resLoan hv hP _ ih => subst hP; exact .resLoan hv rfl (ih h')
  | activatedResBorrow hv hP _ ih => subst hP; exact .activatedResBorrow hv rfl (ih h')
  | activatedResLoan hv hP _ ih => subst hP; exact .activatedResLoan hv rfl (ih h')
  | fieldTuple hv hget hP _ ih => subst hP; exact .fieldTuple hv hget rfl (ih h')
  | fieldAdt hv hget hP _ ih => subst hP; exact .fieldAdt hv hget rfl (ih h')

/-- A value with a child is not a cycle target. -/
theorem Value.notCycleTarget_of_childAt {w c : Value} {e : PathElem} (h : w.childAt e = some c) :
    w.notCycleTarget := by
  cases w with
  | cyclicMutLoan => simp [Value.childAt] at h
  | cyclicResBorrow => simp [Value.childAt] at h
  | _ => simp

/-- **A kept path after a write** is a kept path before it (off the written path), a kept
    path of the written value below the written path (which was itself a kept path), or a
    strict prefix of the written path. -/
theorem Value.KeptPath.of_write {root nv out : Value} {P : PathElems}
    (hw : Write root P nv out) :
    ∀ {P' : PathElems} {w : Value}, Value.KeptPath out P' w →
      Value.KeptPath root P' w ∨
      (∃ R, P' = P ++ R ∧ Value.KeptPath nv R w ∧
        ∀ ov, Read root P ov → Value.KeptPath root P ov) ∨
      (∃ e R, P = P' ++ e :: R) := by
  induction hw with
  | base hP hout =>
      subst hP hout
      intro P' w hk
      refine Or.inr (Or.inl ⟨P', rfl, hk, fun ov hr => ?_⟩)
      have hov := Read.det hr (.base rfl rfl)
      subst hov
      exact .base rfl rfl
  | var hv hP hout _ _ =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.var, _, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.deref, _, rfl⟩)
      | derefBox hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.derefBox rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .derefBox rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.deref, _, rfl⟩)
      | derefMutBorrow hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.derefMutBorrow rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .derefMutBorrow rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout _ _ =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.cycle, _, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout _ _ =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | fakeMutLoan hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.fakeMutLoan rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .fakeMutLoan rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout _ _ =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.bot, _, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | shrLoan hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | shrLoan hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.shrLoan rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .shrLoan rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | activatedResBorrow hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.activatedResBorrow rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .activatedResBorrow rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | resLoan hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.resLoan rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .resLoan rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | activatedResLoan hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.activatedResLoan rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .activatedResLoan rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout _ _ =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.loan, _, rfl⟩)
      | _ => simp only [reduceCtorEq] at *
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.field _, _, rfl⟩)
      | @fieldTuple _ _ _ vs' j v_j Q hv' hget' hP' hk' =>
          cases hv'
          subst hP'
          by_cases hij : i = j
          · subst hij
            have hlt : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
            rw [List.getElem?_set_self hlt] at hget'
            cases hget'
            rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
            · exact Or.inl (.fieldTuple rfl hget rfl h)
            · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
                .fieldTuple rfl hget rfl (hkp ov (hr.after_child hget))⟩)
            · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
          · rw [List.getElem?_set_ne hij] at hget'
            exact Or.inl (.fieldTuple rfl hget' rfl hk')
      | _ => simp only [reduceCtorEq] at *
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs τ_h_0? f projs Pi hv hget hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.field _, _, rfl⟩)
      | @fieldAdt _ _ _ _ _ _ _ _ υs' _ _ g υ_g Q hv' hget' hP' hk' =>
          cases hv'
          subst hP'
          by_cases hfg : f = g
          · subst hfg
            have hlt : f < υs.length := (List.getElem?_eq_some_iff.mp hget).1
            rw [List.getElem?_set_self hlt] at hget'
            cases hget'
            rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
            · exact Or.inl (.fieldAdt rfl hget rfl h)
            · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
                .fieldAdt rfl hget rfl (hkp ov (hr.after_child hget))⟩)
            · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
          · rw [List.getElem?_set_ne hfg] at hget'
            exact Or.inl (.fieldAdt rfl hget' rfl hk')
      | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout _ ih =>
      subst hv hP hout
      intro P' w hk
      cases hk with
      | base hP' hw' => subst hP' hw'; exact Or.inr (Or.inr ⟨.ifThenElse, _, rfl⟩)
      | ifThenElse hv' hP' hk' =>
          cases hv'
          subst hP'
          rcases ih hk' with h | ⟨R, rfl, hR, hkp⟩ | ⟨e, R, rfl⟩
          · exact Or.inl (.ifThenElse rfl rfl h)
          · exact Or.inr (Or.inl ⟨R, rfl, hR, fun ov hr =>
              .ifThenElse rfl rfl (hkp ov (hr.after_child rfl))⟩)
          · exact Or.inr (Or.inr ⟨e, R, rfl⟩)
      | _ => simp only [reduceCtorEq] at *

/-- **No cycle target appears on a kept path after a write** whose written value has none
    when the written path is itself a kept path. -/
theorem Value.KeptTargetsFree.write {root nv out ov : Value} {P : PathElems}
    (h : root.KeptTargetsFree) (hr : Read root P ov) (hw : Write root P nv out)
    (hn : Value.KeptPath root P ov → nv.KeptTargetsFree) : out.KeptTargetsFree := by
  intro P' w hk
  rcases Value.KeptPath.of_write hw hk with h₁ | ⟨R, -, hR, hkp⟩ | ⟨e, R, hP⟩
  · exact h P' w h₁
  · exact hn (hkp ov hr) R w hR
  · have hro := hw.readback
    rw [hP] at hro
    obtain ⟨w', hw', hrest⟩ := Read.split hro
    have hww : w = w' := Read.det hk.read hw'
    subst hww
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
    exact Value.notCycleTarget_of_childAt hc

/-- A write below an entry `inits_kept` does not descend into keeps the cycle targets off the
    kept paths, whatever the written value. -/
theorem Value.KeptTargetsFree.write_unkept {root u c nv out : Value} {Q R : PathElems}
    {e : PathElem} (h : root.KeptTargetsFree) (hq : Read root Q u) (hu : Value.UnkeptChild u e c)
    (hw : Write root (Q ++ e :: R) nv out) : out.KeptTargetsFree := by
  obtain ⟨ov, -, hr, -, -⟩ := Write.split (π₀ := Q ++ e :: R) (π₁ := [])
    (by rw [List.append_nil]; exact hw)
  exact h.write hr hw (fun hk => (hk.not_unkept hq hu).elim)

/-- A write of a node that keeps the cycle targets off its kept paths. -/
theorem Value.KeptTargetsFree.write_node {root nv out ov : Value} {P : PathElems}
    (h : root.KeptTargetsFree) (hr : Read root P ov) (hw : Write root P nv out)
    (hn : ov.KeptTargetsFree → nv.KeptTargetsFree) : out.KeptTargetsFree :=
  h.write hr hw (fun hk => hn (fun _ w hR => h _ w (hk.append hR)))

/-- A node rewritten in place, whose kept paths below it are kept paths of the old node,
    keeps the cycle targets off its kept paths. -/
theorem Value.KeptTargetsFree.of_sameShape {ov nv : Value} (h : ov.KeptTargetsFree)
    (ht : nv.notCycleTarget)
    (hs : ∀ (e : PathElem) (P : PathElems) (w : Value),
      Value.KeptPath nv (e :: P) w → Value.KeptPath ov (e :: P) w) :
    nv.KeptTargetsFree := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      exact ht
  | cons e P => exact h _ w (hs e P w hk)

/-- A cycle target is not free of cycle targets. -/
theorem Value.KeptTargetsFree.not_target {v : Value} (h : v.KeptTargetsFree) :
    v.notCycleTarget :=
  h [] v (.base rfl rfl)

/-- A value without children which is not a cycle target. -/
theorem Value.KeptTargetsFree.of_leaf {v : Value} (hleaf : ∀ e, v.childAt e = none)
    (ht : v.notCycleTarget) : v.KeptTargetsFree := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      exact ht
  | cons e P =>
      obtain ⟨c, hc, -⟩ := hk.cons_inv
      rw [hleaf e] at hc
      cases hc

/-- `Env.OuterCycleTargetsUnkept` across the write of a node keeping the cycle targets off its
    kept paths, in any frame. -/
theorem Env.OuterCycleTargetsUnkept.envWrite_node {Ω Ω' : Env} {π : Path} {ov nv : Value}
    (h : Env.OuterCycleTargetsUnkept Ω) (hr : EnvRead Ω π ov) (hw : EnvWrite Ω π nv Ω')
    (hn : ov.KeptTargetsFree → nv.KeptTargetsFree) : Env.OuterCycleTargetsUnkept Ω' := by
  refine Env.outerNamed_envWrite (Q := Value.KeptTargetsFree) h hw
    (fun x root out hget _ hwr hroot => ?_)
  cases hr with
  | base hl hrr =>
      have hl' : Ω.lookup π.pos = some root := by
        simp only [Env.lookup, hget, Option.map_some]
      rw [hl'] at hl
      cases hl
      exact hroot.write_node hrr hwr hn

/-- `Env.OuterCycleTargetsUnkept` across a write at a framing-rule write position. -/
theorem Env.OuterCycleTargetsUnkept.envWrite_framing {Ω Ω' : Env} {π : Path} {nv : Value}
    (h : Env.OuterCycleTargetsUnkept Ω) (hw : EnvWrite Ω π nv Ω')
    (hpos : Env.FramingWritePos Ω π) : Env.OuterCycleTargetsUnkept Ω' := by
  refine Env.outerNamed_envWrite (Q := Value.KeptTargetsFree) h hw
    (fun x root out hget hcur hwr hroot => ?_)
  rcases hpos with hlt | ⟨b, root', hget', hb⟩
  · exact absurd hlt hcur
  · rw [hget] at hget'
    injection hget' with hpair
    injection hpair with hbx hrr
    subst hbx hrr
    rcases hb with hanon | ⟨Q, R, e, u, c, hP, hk, hu⟩
    · cases hanon
    · rw [hP] at hwr
      exact hroot.write_unkept hk.read hu hwr

/-- `Env.OuterCycleTargetsUnkept` across a write in the current frame. -/
theorem Env.OuterCycleTargetsUnkept.envWrite_of_lt {Ω Ω' : Env} {π : Path} {nv : Value}
    (h : Env.OuterCycleTargetsUnkept Ω) (hw : EnvWrite Ω π nv Ω')
    (hlt : π.pos < Ω.curFrame.bindings.length) : Env.OuterCycleTargetsUnkept Ω' :=
  h.envWrite_framing hw (Or.inl hlt)

/-- **The place of a cycle target is a framing-rule write position.** -/
theorem Env.OuterCycleTargetsUnkept.framingWritePos {Ω : Env} {π : Path} {w : Value}
    (h : Env.OuterCycleTargetsUnkept Ω) (hr : EnvRead Ω π w) (ht : ¬ w.notCycleTarget) :
    Env.FramingWritePos Ω π := by
  by_cases hcur : π.pos < Ω.curFrame.bindings.length
  · exact Or.inl hcur
  · cases hr with
    | base hl hrr =>
        obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
        simp only at hroot
        subst hroot
        refine Or.inr ⟨b, root', hget, ?_⟩
        cases b with
        | anon => exact Or.inl rfl
        | named x =>
            right
            rcases Read.keptPath_or_unkept hrr with hk | ⟨Q, R, e, u, c, hP, hk, hu, -⟩
            · have hrootMem : (.named x, root') ∈ Ω.outFrames.bindings := by
                have hget' := hget
                rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)] at hget'
                rw [Ω.outFrames_bindings]
                exact List.mem_of_getElem? hget'
              exact absurd (h x root' hrootMem _ _ hk) ht
            · exact ⟨Q, R, e, u, c, hP, hk, hu⟩

/-- **`Env.OuterCycleTargetsUnkept` holds under `Env.ClosedCycles`**: a cycle target lies below
    the retained value of its owner, an entry `inits_kept` does not descend into. -/
theorem Env.OuterCycleTargetsUnkept.of_closedCycles {Ω : Env} (h : Env.ClosedCycles Ω) :
    Env.OuterCycleTargetsUnkept Ω := by
  intro x v hmem P w hk
  rw [Ω.outFrames_bindings] at hmem
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hget : Ω.bindings[Ω.curFrame.bindings.length + j]? = some (.named x, v) := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right (by omega)]
    simpa using hj
  have hlook : Ω.lookup (Ω.curFrame.bindings.length + j) = some v := by
    simp only [Env.lookup, hget, Option.map_some]
  have hrd : EnvRead Ω ⟨Ω.curFrame.bindings.length + j, P⟩ w := .base hlook hk.read
  cases w with
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpos, t, ht⟩ := h.1 hrd
      cases hb with
      | base hl hrb =>
          simp at hpos ht
          rw [hpos, hlook] at hl
          cases hl
          subst ht
          exact (Value.KeptPath.not_unkept (R := t) (by simpa using hk) hrb
            (.cyclicMutBorrow rfl rfl)).elim
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      obtain ⟨π_l, vis, β_l, τ_l, τ_l_s, v_c, hl', hpos, t, ht⟩ := h.2 hrd
      cases hl' with
      | base hl hrl =>
          simp at hpos ht
          rw [hpos, hlook] at hl
          cases hl
          subst ht
          exact (Value.KeptPath.not_unkept (R := t) (by simpa using hk) hrl
            (.cyclicResLoan rfl rfl)).elim
  | _ => simp
/-! ### The residual premise of the call simulation -/

/-- **The residual premise of the call simulation**: every named binding of the current frame
    of the caller satisfies `inits_kept(freeze(Γ), hidden(Γ) ∖ lists(Ω), v)`, `Ω` with the held
    arguments. Proof-only: it is the current-frame requirement of `doc/Proofs/llbca.typ`,
    § Environments (`Env.CurFrameInitsKept`), at the call (`Env.CurFrameInitsKept.callResidual`).
    In `freeze(Γ)` every live lifetime visible in `toBC(Γ)` is frozen, so only a dead or a
    listed hidden initial lifetime can fail. -/
def Env.CallResidual (Γ : LftCtx) (held : List Value) (Ω : Env) : Prop :=
  ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.curFrame.bindings →
    v.InitsKept Γ.freeze.toLftCtx (Γ.hidden \ (Env.consAnonList held Ω).hiddenLists)

/-- The named bindings of the current frame are those of the environment below its held
    prefix. -/
theorem Env.mem_curFrame_consAnonList_named {held : List Value} {Ω : Env} {x : String}
    {v : Value} :
    (.named x, v) ∈ (Env.consAnonList held Ω).curFrame.bindings ↔
      (.named x, v) ∈ Ω.curFrame.bindings := by
  induction held with
  | nil => rfl
  | cons w ws ih =>
      simp only [Env.consAnonList, Env.curFrame_consAnon, Env.bindings_consAnon,
        List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or]
      exact ih

/-- The current-frame requirement of § Environments (`Env.CurFrameInitsKept`), on the
    environment with the held arguments, is the residual premise of the call simulation. -/
theorem Env.CurFrameInitsKept.callResidual {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.CurFrameInitsKept Γ (Env.consAnonList held Ω)) : Env.CallResidual Γ held Ω :=
  fun x v hm => h x v (Env.mem_curFrame_consAnonList_named.mpr hm)

/-- With the third conjunct of the framing rule on the outer frames, the residual premise gives
    `inits_kept` in `freeze(Γ)` for every named binding of the caller: the `hkept` premise of
    `callee_entry_outerFramesInitsKept`. -/
theorem Env.CallResidual.kept {Γ : LftCtx} {held : List Value} {Ω : Env}
    (hres : Env.CallResidual Γ held Ω)
    (hout : Env.OuterFramesInitsKept Γ (Env.consAnonList held Ω)) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.InitsKept Γ.freeze.toLftCtx (Γ.hidden \ (Env.consAnonList held Ω).hiddenLists) := by
  intro x v hm
  rw [Ω.bindings_eq_curFrame_append] at hm
  rcases List.mem_append.mp hm with hc | ho
  · exact hres x v hc
  · refine (hout x v ?_).mono Finset.subset_union_right (subset_refl _)
    rw [Env.outFrames_consAnonList, Ω.outFrames_bindings]
    exact ho

/-- The detachment fact `hdet` of `callee_entry_outerFramesView`, from `inits_kept` in
    `freeze(Γ)` on every named binding: a hidden initial lifetime of a borrow on an
    `InitsPath` is listed by no value. -/
theorem Env.det_of_kept {Γ : LftCtx} {Ω₀ Ω : Env}
    (hdis : Γ.freeze.hidden ∩ Γ.freeze.frozen = ∅)
    (hkept : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.InitsKept Γ.freeze.toLftCtx (Γ.hidden \ Ω₀.hiddenLists)) :
    ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
        Value.InitsPath v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → α₀ ∈ Γ.hidden →
          α₀ ∉ Ω₀.hiddenLists := by
  intro x v hm P ℓ α₀ τ_p_0 τ_p v_c hp hα
  exact (Finset.mem_sdiff.mp ((hkept x v hm).det (H := Γ.freeze.hidden) hp hα hdis)).2

/-! ### Head lifetimes along the kept paths

The lifetimes of the head of a node that `Value.HardHeadLive` checks, and the proof-only
transport of "every head lifetime met along a kept path is in `S`" across the steps of a
callee (`InitsTransport`). -/

/-- The lifetimes of the head of `v` that `Value.HardHeadLive` checks (proof-only). -/
def Value.headLifetimes : Value → List Lifetime
  | .mutLoan _ _ α₀ α _ _ => [α₀, α]
  | .mutBorrow _ α₀ _ _ _ _ => [α₀]
  | .cyclicMutLoan _ _ _ α _ _ => α.toList
  | .virtualMutLoan α₀ α _ _ _ => [α₀, α]
  | .shrBorrow _ α₀ _ _ _ => [α₀]
  | .resLoan _ _ α₀ _ _ _ _ β₀ _ _ _ => [α₀, β₀]
  | .resBorrow _ _ α₀ α _ _ β₀ _ _ _ => [α₀, α, β₀]
  | .cyclicResLoan _ _ _ β₀ β _ _ _ => [β₀, β]
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _ => [β₀]
  | _ => []

/-- The head lifetimes of `v` are in `S` (proof-only). -/
def Value.HeadsIn (S : Set Lifetime) (v : Value) : Prop :=
  ∀ x ∈ v.headLifetimes, x ∈ S

/-- Every head lifetime met along a kept path of `v` is in `S` (proof-only). -/
def Value.KeptHeadsIn (S : Set Lifetime) (v : Value) : Prop :=
  ∀ (P : PathElems) (w : Value), Value.KeptPath v P w → w.HeadsIn S

/-- A write strictly below a node keeps its head lifetimes and its unkept edges. -/
theorem Write.cons_head {v nv out : Value} {e : PathElem} {R : PathElems}
    (h : Write v (e :: R) nv out) :
    out.headLifetimes = v.headLifetimes ∧ out.unkeptEdge = v.unkeptEdge := by
  cases h with
  | base hp _ => cases hp
  | ifThenElse he _ ho _ =>
      subst he ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | var hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | derefBox hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | derefMutBorrow hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | cyclicMutBorrow hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | virtualMutLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | fakeMutLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | resLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | activatedResLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | activatedResBorrow hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | cyclicResLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | bot hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | shrLoan hv _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | fieldAdt hv _ _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  | fieldTuple hv _ _ ho _ =>
      subst hv ho
      exact ⟨rfl, by
        funext e'
        cases e' with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩

/-- A node on a kept path strictly above a write is, before the write, a node on the same
    kept path with the same head lifetimes. -/
theorem Value.KeptPath.of_write_prefix {root nv out w : Value} {P : PathElems} {e : PathElem}
    {R : PathElems} (hw : Write root (P ++ e :: R) nv out) (hk : Value.KeptPath out P w) :
    ∃ w₀, Value.KeptPath root P w₀ ∧ w.headLifetimes = w₀.headLifetimes := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₁'⟩ := Write.split hw
  have hwv : w = v₁' := Read.det hk.read hw₁'.readback
  subst hwv
  refine ⟨v₁, ?_, (Write.cons_head hw₁).1⟩
  rcases Read.keptPath_or_unkept hr₁ with hk₁ | ⟨Q, R', e', u, c, hP, hkQ, hu, -⟩
  · exact hk₁
  · exfalso
    subst hP
    have hwQ : Write root (Q ++ (e' :: (R' ++ e :: R))) nv out := by
      simpa only [List.append_assoc, List.cons_append] using hw
    obtain ⟨u₀, u', hru, hwu, hwu'⟩ := Write.split hwQ
    have hu₀ : u₀ = u := Read.det hru hkQ.read
    subst hu₀
    obtain ⟨c', hc', -⟩ := Read.cons_iff.mp hwu.readback
    have hu' : Value.UnkeptChild u' e' c' :=
      .of_unkeptEdge hc' ((Write.cons_head hwu).2 ▸ hu.unkeptEdge)
    exact hk.not_unkept hwu'.readback hu'

/-- **Head lifetimes along the kept paths after a write**: those of the written value matter
    only when the written path is itself a kept path. -/
theorem Value.KeptHeadsIn.write {S : Set Lifetime} {root nv out ov : Value} {P : PathElems}
    (h : root.KeptHeadsIn S) (hr : Read root P ov) (hw : Write root P nv out)
    (hn : Value.KeptPath root P ov → nv.KeptHeadsIn S) : out.KeptHeadsIn S := by
  intro P' w hk
  rcases Value.KeptPath.of_write hw hk with h₁ | ⟨R, -, hR, hkp⟩ | ⟨e, R, hP⟩
  · exact h P' w h₁
  · exact hn (hkp ov hr) R w hR
  · subst hP
    obtain ⟨w₀, hk₀, hh⟩ := Value.KeptPath.of_write_prefix hw hk
    intro x hx
    exact h P' w₀ hk₀ x (hh ▸ hx)

/-- A write below an unkept child keeps the head lifetimes along the kept paths. -/
theorem Value.KeptHeadsIn.write_unkept {S : Set Lifetime} {root u c nv out : Value}
    {Q R : PathElems} {e : PathElem} (h : root.KeptHeadsIn S) (hq : Read root Q u)
    (hu : Value.UnkeptChild u e c) (hw : Write root (Q ++ e :: R) nv out) :
    out.KeptHeadsIn S := by
  obtain ⟨ov, -, hr, -, -⟩ := Write.split (π₀ := Q ++ e :: R) (π₁ := [])
    (by rw [List.append_nil]; exact hw)
  exact h.write hr hw (fun hk => (hk.not_unkept hq hu).elim)

/-- A write of a node keeping the head lifetimes along its kept paths. -/
theorem Value.KeptHeadsIn.write_node {S : Set Lifetime} {root nv out ov : Value}
    {P : PathElems} (h : root.KeptHeadsIn S) (hr : Read root P ov) (hw : Write root P nv out)
    (hn : ov.KeptHeadsIn S → nv.KeptHeadsIn S) : out.KeptHeadsIn S :=
  h.write hr hw (fun hk => hn (fun _ w hR => h _ w (hk.append hR)))

/-- A node rewritten in place whose head lifetimes are among the old ones and whose kept
    paths below it are kept paths of the old node. -/
theorem Value.KeptHeadsIn.of_node {S : Set Lifetime} {ov nv : Value} (h : ov.KeptHeadsIn S)
    (hhead : ∀ x ∈ nv.headLifetimes, x ∈ ov.headLifetimes)
    (hs : ∀ (e : PathElem) (P : PathElems) (w : Value),
      Value.KeptPath nv (e :: P) w → Value.KeptPath ov (e :: P) w) :
    nv.KeptHeadsIn S := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      exact fun x hx => h [] ov (.base rfl rfl) x (hhead x hx)
  | cons e P => exact h _ w (hs e P w hk)

/-- A value without children whose head lifetimes are in `S`. -/
theorem Value.KeptHeadsIn.of_leaf {S : Set Lifetime} {v : Value}
    (hleaf : ∀ e, v.childAt e = none) (hh : v.HeadsIn S) : v.KeptHeadsIn S := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      exact hh
  | cons e P =>
      obtain ⟨c, hc, -⟩ := hk.cons_inv
      rw [hleaf e] at hc
      cases hc

/-- A child reached through an edge that is not unkept is reached along a kept path. -/
theorem Value.KeptPath.single {v c : Value} {e : PathElem} (hc : v.childAt e = some c)
    (hnu : ¬ Value.UnkeptChild v e c) : Value.KeptPath v [e] c := by
  rcases Read.keptPath_or_unkept (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) with
    hk | ⟨Q, R, e', u, c', hP, hkQ, hu, hr⟩
  · exact hk
  · exfalso
    cases Q with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        have hu' : u = v := hkQ.nil_inv
        subst hu'
        have hcc : c = c' := Read.det hr (.base rfl rfl)
        subst hcc
        exact hnu hu
    | cons a Q => simp at hP

/-- **Head lifetimes along the kept paths of a rebuilt node**: a node whose head lifetimes
    are in `S`, with the unkept edges of `v`, and whose kept children come from children of
    `v` reached along kept edges by a transport of the bound. -/
theorem Value.KeptHeadsIn.of_children {S : Set Lifetime} {v v' : Value}
    (hhead : v'.HeadsIn S) (hedge : v'.unkeptEdge = v.unkeptEdge)
    (hch : ∀ e c', v'.childAt e = some c' → ¬ Value.UnkeptChild v' e c' →
      ∃ c, v.childAt e = some c ∧ (Value.KeptPath v [e] c → c'.KeptHeadsIn S)) :
    v'.KeptHeadsIn S := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      exact hhead
  | cons e P =>
      obtain ⟨c', hc', hk'⟩ := hk.cons_inv
      have hnu' : ¬ Value.UnkeptChild v' e c' := fun hu => hu.not_keptPath hk
      obtain ⟨c, hc, hcs⟩ := hch e c' hc' hnu'
      have hnu : ¬ Value.UnkeptChild v e c := fun hu =>
        hnu' (hu.transfer (congrFun hedge.symm e) hc')
      exact hcs (Value.KeptPath.single hc hnu) P w hk'

/-- `Value.KeptHeadsIn.of_children` stated over the children of the old node. -/
theorem Value.KeptHeadsIn.of_children_fwd {S : Set Lifetime} {v v' : Value}
    (hhead : v'.HeadsIn S) (hedge : v'.unkeptEdge = v.unkeptEdge)
    (hnone : ∀ e, v.childAt e = none → v'.childAt e = none)
    (hch : ∀ e c, v.childAt e = some c → Value.KeptPath v [e] c →
      ∀ c', v'.childAt e = some c' → c'.KeptHeadsIn S) :
    v'.KeptHeadsIn S := by
  apply Value.KeptHeadsIn.of_children hhead hedge
  intro e c' hc' _
  cases hce : v.childAt e with
  | none =>
      rw [hnone e hce] at hc'
      cases hc'
  | some c => exact ⟨c, rfl, fun hk => hch e c hce hk c' hc'⟩

theorem Value.KeptHeadsIn.shrLoan {S : Set Lifetime} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} (h : v.KeptHeadsIn S) :
    (Value.shrLoan vis ℓ α v).KeptHeadsIn S := by
  intro P w hk
  cases P with
  | nil =>
      rw [hk.nil_inv]
      intro x hx
      simp [Value.headLifetimes] at hx
  | cons e P =>
      obtain ⟨c, hc, hk'⟩ := hk.cons_inv
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h P w hk'
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A node all of whose children are unkept, with head lifetimes in `S`. -/
theorem Value.KeptHeadsIn.of_unkept_children {S : Set Lifetime} {v : Value}
    (hhead : v.HeadsIn S) (hall : ∀ e c, v.childAt e = some c → Value.UnkeptChild v e c) :
    v.KeptHeadsIn S :=
  Value.KeptHeadsIn.of_children (v := v) hhead rfl
    fun e c' hc' hnu => (hnu (hall e c' hc')).elim

theorem Value.KeptHeadsIn.mono {S T : Set Lifetime} {v : Value} (h : v.KeptHeadsIn S)
    (hST : S ⊆ T) : v.KeptHeadsIn T :=
  fun P w hk x hx => hST (h P w hk x hx)


private theorem Values.FrozenIn.set {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {v : Value}
    (h : Values.FrozenIn Γ vs) (hi : i < vs.length) (hv : v.FrozenIn Γ) :
    Values.FrozenIn Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i => exact ⟨h.1, ih h.2 (by simpa using hi)⟩

private theorem Values.FrozenIn.getElem {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.FrozenIn Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].FrozenIn Γ := by
  induction vs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ n => exact ih h.2 n (by simpa using hi)

/-- A write keeps `frozen_in` when the written node keeps it. -/
theorem Value.FrozenIn.write_node {F : BC.LftCtx} {source old new target : Value}
    {P : PathElems} (hread : Read source P old) (hwrite : Write source P new target)
    (hnew : old.FrozenIn F → new.FrozenIn F) :
    source.FrozenIn F → target.FrozenIn F := by
  induction hwrite generalizing old with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      intro hsource
      exact ⟨ih (hread.after_child rfl) hnew hsource.1, hsource.2⟩
  | resLoan hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      intro hsource
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        ih (hread.after_child rfl) hnew hsource.2.2.2.2.1, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih
  | cyclicResLoan hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      intro hsource
      exact ⟨hsource.1, hsource.2.1, ih (hread.after_child rfl) hnew hsource.2.2.1,
        hsource.2.2.2⟩
  | base hP htarget =>
      subst htarget
      have hold := Read.det hread (.base hP rfl)
      subst old
      intro hsource
      exact hnew hsource
  | var hsourceEq hP htarget hinner ih | derefBox hsourceEq hP htarget hinner ih
  | bot hsourceEq hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      exact ih (hread.after_child rfl) hnew hsource
  | derefMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        ih (hread.after_child rfl) hnew hsource.2.2.2.2⟩
  | cyclicMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1, hsource.2.2.2.2.1,
        ih (hread.after_child rfl) hnew hsource.2.2.2.2.2⟩
  | virtualMutLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      exact ⟨hsource.1, hsource.2.1, ih (hread.after_child rfl) hnew hsource.2.2.1,
        hsource.2.2.2.1, hsource.2.2.2.2⟩
  | fakeMutLoan hsourceEq hP htarget hinner ih | shrLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      exact ⟨hsource.1, ih (hread.after_child rfl) hnew hsource.2⟩
  | @fieldTuple _ _ _ _ _ vs index _ _ hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      have hreadInner := hread.after_child (show Value.childAt _ (.field index) = some _ by
        simp only [Value.childAt]; exact hlookup)
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.FrozenIn.getElem hsource index hi
      rw [hget] at hcomponent
      exact Values.FrozenIn.set hsource hi (ih hreadInner hnew hcomponent)
  | @fieldAdt _ _ _ _ _ _ _ cons _ _ vs _ _ index _ _ hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq; subst hP; subst htarget
      intro hsource
      have hreadInner := hread.after_child (show Value.childAt _ (.field index) = some _ by
        simp only [Value.childAt]; exact hlookup)
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hcomponent := Values.FrozenIn.getElem hsource.1 index hi
      rw [hget] at hcomponent
      exact ⟨Values.FrozenIn.set hsource.1 hi (ih hreadInner hnew hcomponent), hsource.2⟩

private theorem frozenDeep_set_toBC {F : BC.LftCtx} {vs : List Value} {i : Nat}
    {old new : Value} (hget : vs[i]? = some old)
    (hnew : BCValueAllFrozenDeep F old.toBC → BCValueAllFrozenDeep F new.toBC)
    (h : ∀ τ ∈ vs.map Value.toBC, BCValueAllFrozenDeep F τ) :
    ∀ τ ∈ (vs.set i new).map Value.toBC, BCValueAllFrozenDeep F τ := by
  intro τ hτ
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
  rcases List.mem_or_eq_of_mem_set hw with hw | rfl
  · exact h _ (List.mem_map_of_mem hw)
  · exact hnew (h _ (List.mem_map_of_mem (List.mem_of_getElem? hget)))

/-- A write keeps the deep frozenness of the BC view when the written node keeps it. -/
theorem Write.toBC_frozenDeep {F : BC.LftCtx} {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (hnew : BCValueAllFrozenDeep F old.toBC → BCValueAllFrozenDeep F new.toBC) :
    BCValueAllFrozenDeep F source.toBC → BCValueAllFrozenDeep F target.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst hold
      exact hnew
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      intro h
      simpa only [Value.toBC] using h
  | derefBox hv hP hout hinner ih =>
      subst_vars
      intro h
      simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
      exact ih (hread.after_child rfl) hnew h
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      intro h
      simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, ih (hread.after_child rfl) hnew h.2.2⟩
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      intro h
      simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, ih (hread.after_child rfl) hnew h.2⟩
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      intro h
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BCValueAllFrozenDeep] at h ⊢
          exact ⟨ih (hread.after_child rfl) hnew h.1, h.2⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, ih (hread.after_child rfl) hnew h.2⟩
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      intro h
      cases vis with
      | false =>
          simp only [Value.toBC] at h ⊢
          exact ih (hread.after_child rfl) hnew h
      | true =>
          simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, ih (hread.after_child rfl) hnew h.2⟩
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      intro h
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using h
          | true => simpa only [Value.toBC] using h
      | true =>
          simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
          exact ⟨h.1, h.2.1, h.2.2.1, ih (hread.after_child rfl) hnew h.2.2.2.1, h.2.2.2.2⟩
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      intro h
      cases vis with
      | false => simpa only [Value.toBC] using h
      | true => simpa only [Value.toBC] using h
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      intro h
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
      exact frozenDeep_set_toBC hget hb h
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      intro h
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) hnew
      cases cons with
      | false =>
          cases αs with
          | none => simpa only [Value.toBC] using h
          | some αs => simpa only [Value.toBC] using h
      | true =>
          simp only [Value.toBC, BCValueAllFrozenDeep] at h ⊢
          exact frozenDeep_set_toBC hget hb h

/-- **A write keeps `valuefrozen`** when the written node keeps the deep frozenness of its BC
    view, `frozen_in` and `inits_frozen`, and has no hidden list that the replaced node lacks. -/
theorem Value.FrozenValue.write_node {Γ : LftCtx} {root ov nv out : Value} {P : PathElems}
    (h : root.FrozenValue Γ) (hr : Read root P ov) (hw : Write root P nv out)
    (hview : BCValueAllFrozenDeep Γ.toLftCtx ov.toBC → BCValueAllFrozenDeep Γ.toLftCtx nv.toBC)
    (hloc : ov.FrozenIn Γ.toLftCtx → nv.FrozenIn Γ.toLftCtx)
    (hinits : ∀ {F : BC.LftCtx} {Y : Finset Lifetime}, ov.InitsFrozen F Y → nv.InitsFrozen F Y)
    (hlists : nv.hiddenLists ⊆ ov.hiddenLists) :
    out.FrozenValue Γ := by
  refine ⟨Write.toBC_frozenDeep hw hr hview h.1, Value.InitsFrozen.write_node h.2.1 hr hw hinits,
    ?_, Value.FrozenIn.write_node hr hw hloc h.2.2.2⟩
  have hov : ov.hiddenLists ⊆ root.hiddenLists := hr.hiddenLists_subset
  refine Finset.subset_empty.mp ((hw.hiddenLists_subset).trans ?_)
  rw [Finset.union_subset_iff]
  exact ⟨h.2.2.1.subset, (hlists.trans hov).trans h.2.2.1.subset⟩

/-- **A write keeps `valuefrozen`** when the written node keeps `frozen_in` and has no hidden
    list that the replaced node lacks (the view conjuncts follow from `frozen_in`). -/
theorem Value.FrozenValue.write_of_frozenIn {Γ : LftCtx} {root ov nv out : Value}
    {P : PathElems} (h : root.FrozenValue Γ) (hr : Read root P ov) (hw : Write root P nv out)
    (hloc : ov.FrozenIn Γ.toLftCtx → nv.FrozenIn Γ.toLftCtx)
    (hlists : nv.hiddenLists ⊆ ov.hiddenLists) :
    out.FrozenValue Γ := by
  refine Value.FrozenValue.of_frozenIn ?_ (Value.FrozenIn.write_node hr hw hloc h.2.2.2)
  have hov : ov.hiddenLists ⊆ root.hiddenLists := hr.hiddenLists_subset
  refine Finset.subset_empty.mp ((hw.hiddenLists_subset).trans ?_)
  rw [Finset.union_subset_iff]
  exact ⟨h.2.2.1.subset, (hlists.trans hov).trans h.2.2.1.subset⟩

end BorrowCheck.LLBCA

end
