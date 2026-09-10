module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Moveable
public import BorrowCheck.BC.Proofs.Frozen
public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.WellFormed
public import BorrowCheck.LLBCA.Proofs.HasNoVariable

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The type-variable context invariant from `doc/Proofs/llbca.typ`,
    "Well-formed type-variable contexts". It covers every concretization,
    including entries not used by the runtime environment. -/
structure TyVarCtx.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) : Prop where
  /-- Every concretization contains no type variables. -/
  concrete : ∀ {name : String} {τ : BC.Value},
    Δ.types name = some τ → τ.hasNoVariable
  /-- BC well-formedness also checks bottom layout annotations. -/
  typesWf : ∀ {name : String} {τ : BC.Value},
    Δ.types name = some τ → τ.WellFormed D BC.TyVarCtx.empty
  /-- Every non-layout lifetime in a concretization is nonempty and frozen. -/
  frozen : ∀ {name : String} {τ : BC.Value},
    Δ.types name = some τ → τ.AllFrozen Γ
  /-- Copy constraints agree with their concretizations. -/
  copy : ∀ {name : String},
    TyVarCopy Δ name →
    ∃ τ, Δ.types name = some τ ∧ BC.Copyable BC.TyVarCtx.empty τ
  /-- Move constraints agree with their concretizations. -/
  move : ∀ {name : String},
    TyVarMove Δ name →
    ∃ τ, Δ.types name = some τ ∧ τ.isMoveable D BC.TyVarCtx.empty
  /-- Forget constraints agree at their indirection level in the frozen context. -/
  forget : ∀ {name : String} {inside : Bool},
    TyVarForget Δ name inside →
    ∃ τ, Δ.types name = some τ ∧
      BC.Forgettable D BC.TyVarCtx.empty Γ.frozenOnly ∅ inside τ

theorem TyVarCtx.WellFormed.empty (D : BC.DeclCtx) (Γ : BC.LftCtx) :
    TyVarCtx.WellFormed D TyVarCtx.empty Γ where
  concrete := fun h => by cases h
  typesWf := fun h => by cases h
  frozen := fun h => by cases h
  copy := fun h => h.elim
  move := fun h => h.elim
  forget := fun h => h.elim

/-- Only the frozen and forget clauses depend on the lifetime context. -/
theorem TyVarCtx.WellFormed.withLifetimes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    (h : TyVarCtx.WellFormed D Δ Γ)
    (hfrozen : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.AllFrozen Γ')
    (hforget : ∀ {name : String} {inside : Bool},
      TyVarForget Δ name inside →
      ∃ τ, Δ.types name = some τ ∧
        BC.Forgettable D BC.TyVarCtx.empty Γ'.frozenOnly ∅ inside τ) :
    TyVarCtx.WellFormed D Δ Γ' where
  concrete := h.concrete
  typesWf := h.typesWf
  frozen := hfrozen
  copy := h.copy
  move := h.move
  forget := hforget

end BorrowCheck.LLBCA

end
