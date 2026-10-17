/-
  BorrowCheck.BC.Proofs.CompatClosed — compatibility and shared subtyping relate
  closed types to closed types: their rules only relate free lifetimes.
-/
module

public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

/-! ### Well-formedness along compatibility and subtyping

Compatibility and (shared) subtyping between a well-formed type and another type
relate closed types to closed types, so they preserve `Value.WellFormed` (closedness
included), in both directions. -/

theorem Compat.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨(h.closed_iff hD).mp hw.closed, (Compat.wellFormedL_iff hD h).mp hw.toL⟩

theorem Compat.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  h.symm.wf_fwd hD hw

theorem Subtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.toCompatRec hD hw.toL).wf_fwd hD hw

theorem Subtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  (h.toCompatRec_target hD hw.toL).wf_bwd hD hw

theorem Subtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

theorem SharedSubtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.toCompatRec hD hw.toL).wf_fwd hD hw

theorem SharedSubtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  (h.toCompatRec_target hD hw.toL).wf_bwd hD hw

theorem SharedSubtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

end BorrowCheck.BC

end
