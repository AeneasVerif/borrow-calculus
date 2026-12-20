module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Lift
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGECore531

@[expose] public section

/-! # VGE and the relaxed rider (round m123D)

Proof-only (`reports/bc3-wD-m123.md`). A VGE keeps every node's position: the children of
related nodes are related (`Value.VGE_m123D.childRel`), so reads correspond in both directions
(`Value.VGE_m123D.read_back`, `.read_fwd`). The target of a VGE at a live mutable borrow is the
same borrow with a VGE'd content, at a variable node the same node, and at a folded ADT hiding a
lifetime the same ADT. Hence `Value.VGERider_m123D` reduces to the transport of the content
typings at `∅` along a VGE (`Value.VGEContentDown_m123D`, false as stated for unfolds; the row
asks the realization form `Value.VGERealRider_m123D`).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}


/-- Proof-only (round m123D): **the content typings at `∅` are transported along every VGE**, in
    every context: the only piece of `Value.VGERider_m123D` not kept by every VGE
    (`Value.vgeRider_of_contentDown_m123D`). Verdict: FALSE-as-stated (argued): it asks no
    well-formedness and quantifies over every VGE, and an in-place unfold whose fields are left
    unchanged turns a folded view `T⟨αs, τs⟩` into `T.C⟨τs⟩ (field views)`, which is below
    `T⟨αs, τs⟩` only through the field typings of the folded value (at its index, in the
    state's context). TRUE-argued for a VGE with no in-place unfold (the view goes down in every
    context and at every index). Kept as the statement of what remains of the rider; the row asks
    `Value.VGERealRider_m123D` (only the realizing VGE, see `reports/bc3-wD-m123.md`). -/
def Value.VGEContentDown_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (A : BC.LftSet) (w w' : Value), Value.VGE_m123D D Δ Γ A w w' →
    ∀ (Γk : BC.LftCtx) (τ : BC.Ty), HasType D Δ Γk ∅ w τ → HasType D Δ Γk ∅ w' τ

/-- **The rider from the content transport** (round m123D, proved): positions, headers,
    variable nodes and hiding folds are kept by every VGE; only the content typings are asked. -/
theorem Value.vgeRider_of_contentDown_m123D {Δ : TyVarCtx}
    (hC : Value.VGEContentDown_m123D D Δ) : Value.VGERider_m123D D Δ := by
  intro Γ A v v' h _ _
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    refine ⟨R, w, hrx, hC Γ A'' w w' hvw, fun μ ch hin => ?_⟩
    obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := hin
    have hne : ηs ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    obtain ⟨A₁, y, hry, hvy⟩ := Value.VGE_m123D.read_fwd Q_f h hrf
    rw [Value.VGE_m123D.inv_hiding hne hvy] at hry
    exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hry, hη⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    exact ⟨R, by rw [← Value.VGE_m123D.inv_var hvx]; exact hrx⟩

end BorrowCheck.LLBCA

end
