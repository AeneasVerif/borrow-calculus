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
relate closed types to closed types, so they preserve `Value.WellFormedLayout`
(closedness included), in both directions (`Compat.wfLayout_fwd`). -/

theorem Compat.wfLayout_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormedLayout D Δ) : τ'.WellFormedLayout D Δ :=
  Value.WellFormedLayout.iff_closed_L.mpr
    ⟨(h.closed_iff hD).mp (hw.closed _), (Compat.wellFormedL_iff hD h (hw.closed _)).mp hw.toL⟩

theorem Compat.wfLayout_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormedLayout D Δ) : τ.WellFormedLayout D Δ :=
  h.symm.wfLayout_fwd hD hw

/-- Well-formedness along compatibility. -/
theorem Compat.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.wfLayout_fwd hD hw.toLayout).toWF

theorem Compat.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Value} (h : Compat D τ τ')
    (hD : D.WellFormed) (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  h.symm.wf_fwd hD hw

theorem SubtypeM.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  ((h.toCompatRec hD hw.toL).wfLayout_fwd hD hw.toLayout).toWF

theorem Subtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  SubtypeM.wf_fwd h hD hw

/-- Well-formedness of a subtyping source from its target. -/
theorem SubtypeM.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  ((h.toCompatRec_target hD hw.toL).wfLayout_bwd hD hw.toLayout).toWF

/-- Well-formedness of a subtyping source from its target. -/
theorem Subtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  SubtypeM.wf_bwd h hD hw

theorem SubtypeM.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ τ' : Value} (h : SubtypeM D Δ Γ Α m τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

theorem Subtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

theorem SharedSubtype.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  SubtypeM.wf_fwd h hD hw

/-- `Subtype.wf_bwd` for shared subtyping. -/
theorem SharedSubtype.wf_bwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ'.WellFormed D Δ) : τ.WellFormed D Δ :=
  SubtypeM.wf_bwd h hD hw

theorem SharedSubtype.wf_compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) : Compat D τ τ' :=
  h.toCompatRec hD hw.toL

end BorrowCheck.BC

end
