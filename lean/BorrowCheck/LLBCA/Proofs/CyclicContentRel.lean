/- The content relation of cyclic mutable borrows across `Subtype` steps
   (`Value.SubtypeContentRel`, RC-12 item 7): weak facts it transports. -/
module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeWeak

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A chain of `Subtype` steps keeps weak well-formedness and BC compatibility of the image
    (`Subtype.weak_compat`, step by step). -/
theorem Value.SubtypeContentRel.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {a b : Value}
    (h : Value.SubtypeContentRel D Δ a b) (hD : D.WellFormed)
    (hw : a.WeakWellFormed D Δ) :
    b.WeakWellFormed D Δ ∧ BC.Compat D a.toBC b.toBC := by
  induction h with
  | refl => exact ⟨hw, BC.Compat.refl rfl⟩
  | tail _ hstep ih =>
      obtain ⟨Γ, Α, Λ, hsub⟩ := hstep
      obtain ⟨hwb, hcb⟩ := ih
      obtain ⟨hwc, hcc⟩ := hsub.weak_compat hD hwb
      exact ⟨hwc, hcb.trans hcc⟩

/-- Compatibility of a retained value with a BC type moves forward along the content
    relation. -/
theorem Value.SubtypeContentRel.compatType {D : BC.DeclCtx} {Δ : TyVarCtx} {a b : Value}
    {τ : BC.Value} (h : Value.SubtypeContentRel D Δ a b) (hD : D.WellFormed)
    (hw : a.WeakWellFormed D Δ) (hc : CompatType D a τ) :
    CompatType D b τ :=
  (h.weak_compat hD hw).2.symm.trans hc

end BorrowCheck.LLBCA

end
