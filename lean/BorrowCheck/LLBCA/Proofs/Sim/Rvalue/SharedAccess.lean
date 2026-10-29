module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSatLoans
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessExt

@[expose] public section

/-! # The shared-access simulation: the relations

The relations preserved along a shared access (`SharedSubtypeVTAny`, `SharedSubtypeVTSat`). The
access itself (`placeEval_shared_subtype`, `access_shared`) is in `SharedAccessB.lean`: it runs
on the bounded views of the contents of the shared loans. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


/-- Shared typing in some shared mode whose lifetime, if any, is not dead: the
    relation `placeEval_shared_subtype` preserves along a place evaluation
    (dereferencing a shared borrow continues in the mode of its stored view). -/
def SharedSubtypeVTAny (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value)
    (τ : BC.Value) : Prop :=
  ∃ m : BC.ExtSubtypeMode, ExtModeLive Γ m ∧ SharedSubtypeVT D Δ Γ m v τ

theorem SharedSubtypeVTAny.of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVTAny D Δ Γ v τ :=
  ⟨_, ExtModeLive.sharedStrict Γ, h⟩

/-- `SharedSubtypeVTAny` with the provenance of the mode (Lean-only): in `shared-exists(ρ)`, the
    value is saturated below `ρ` (`Value.ShcProv`), as `SharedSubtypeVT.trans` needs. -/
def SharedSubtypeVTSat (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (v : Value)
    (τ : BC.Value) : Prop :=
  ∃ m : BC.ExtSubtypeMode, ExtModeLive Γ m ∧ SharedSubtypeVT D Δ Γ m v τ ∧ Value.ShcProv Γ Ω m v

theorem SharedSubtypeVTSat.of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVTSat D Δ Γ Ω v τ :=
  ⟨_, ExtModeLive.sharedStrict Γ, h, Value.ShcProv.sharedStrict⟩

end BorrowCheck.LLBCA

end
