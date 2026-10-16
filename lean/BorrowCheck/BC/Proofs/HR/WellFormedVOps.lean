/-
  BorrowCheck.BC.Proofs.HR.WellFormedVOps — the operations on
  `Value.WellFormedV` mirroring those of `Value.WellFormed`.
-/
module

public import BorrowCheck.BC.Proofs.HR.WellFormedV
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.BC.Proofs.SymbolsCompat
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.LayoutRename

@[expose] public section

namespace BorrowCheck.BC

theorem Value.WellFormedV.substSymbols {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    (hw : v.WellFormedV D Δ) (σ : SymbolId → SymbolId) :
    (v.substSymbols σ).WellFormedV D Δ :=
  ⟨hw.1.substSymbols σ, hw.2.substSymbols hw.1 σ⟩

theorem Value.WellFormedV.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedV D Δ) : τ.ArityOk D :=
  Value.WellFormedL.arityOk h.2

theorem Value.WellFormedV.compat_substSymbols {D : DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hw : v.WellFormedV D Δ) (σ : SymbolId → SymbolId) :
    Compat D v (v.substSymbols σ) :=
  hw.2.compat_substSymbols hw.1 σ

theorem Value.WellFormedV.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormedV D Δ) {τ : Value}
    (h : τ.WellFormedV D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedV D Δ :=
  ⟨Value.LCv_substDecl τ [] (αs.map LftVar.ofOpt) τs h.1
      (fun α hα => by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
        exact LftVar.LC_ofOpt [] a)
      (Values.LCv_iff.mpr (fun v hv => (hargs v hv).1)),
    Value.WellFormedL.substDecl hD τ αs τs hlen (fun v hv => (hargs v hv).2) h.2 ha⟩

end BorrowCheck.BC

end
