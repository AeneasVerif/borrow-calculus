module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFold87b
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIndex87

@[expose] public section

/-! # The residual obligation from the index lemma (round m87D, task H1b)

Proof-only (`reports/bc3-wD-m87.md`). The plain form `Env.NoCoveredTyped_m81D` of the residual
obligation of "hide, then unfold" follows from the index lemma `BC.SubtypeTF.replayAll_m87D`
(H1a) once the fields' views have no covered index reader (`BC.Ty.Unc_m87D`) at the node's value
index: the node's own field typing (well-formedness, at `Value.alphaAt … ∅ root Q`) replays at
every index. The value side is the hypothesis `Env.FieldsUnc_m87D`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- Proof-only (round m87D): **the value side of H1b** (a definition; not proved): at a folded
    structure read on a folded spine of a binding with no covered visible shared loan in its
    fields (`Env.CoveredShrIn_m81D`), the view of every field has no covered index reader with
    respect to the node's value index.

    Verdict: TRUE-argued for the visible content of the fields (the visible content of a value's
    view is what its loan spines reach; the index `B` of `BC.Ty.Unc_m87D` is covered by
    `Value.alphaAt` along the path: a visible shared loan inserts into `alphaAt`, and below a
    borrow `MB(α₀, α)` the filter at the current lifetime `α ≤ α₀` is below the value-side filter
    at `α₀`); **UNKNOWN in the two corners of round m81D**, which `BC.Ty.Unc_m87D` reads but the
    loan spines do not reach: (c2) shared-loan types inside a type stored in a value (the future
    of a loan or a promise, the current type of a pinned, cyclic or dead borrow or of an activated
    reservation, the inactive branch of a conditional); (c3) the declared field types of a deeper
    nested fold (`BC.Ty.ReachShr_m87D` enters them at every constructor). Below a dead borrow the
    filtered set has no live member, so nothing there is covered. -/
def Env.FieldsUnc_m87D (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool),
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q →
    Read root Q (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) →
    ¬ Env.CoveredShrIn_m81D Γ Ω root Q ws →
    ∀ j (hj : j < ws.length),
      BC.Ty.Unc_m87D D (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ws[j].toBC

/-- **H1b — the plain form of the residual obligation** (proved, from the index lemma's two BC
    replay hypotheses and the value side): the node's own field typing, at its value index, is
    trans-free (well-formed source), and replays at every index (`BC.SubtypeTF.replayAll_m87D`). -/
theorem Env.noCoveredTyped_m87D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hF : BC.ForgetReplay_m87D D Δ.toBC)
    (hS : BC.CoreReplay_m87D D Δ.toBC) (hU : Env.FieldsUnc_m87D D Γ Ω) :
    Env.NoCoveredTyped_m81D D Δ Γ Ω := by
  intro i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Α' hget hsp hrd hT₂ _ hcov j hj hj'
  have hD : D.WellFormed := hs.1.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hnwf := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hnwf
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have he : T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
      T_d₂.fieldTypes 0 αs₂ τs₂ := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  have hj'' : j < (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some)).length := by
    rw [he]
    exact hj'
  have hwj : (ws[j]'hj).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs j hj).weak hD).toBCWF
  have h1 : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (ws[j]'hj).toBC (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some))[j] :=
    hty trivial j hj hj''
  simp only [he] at h1
  exact ((BC.Subtype.toTransFree hD hwj h1).replayAll_m87D hF hS
    (hU i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ hget hsp hrd hcov j hj) Α').toSubtype

/-- **The residual obligation `Env.HideNt_m81D` from H1** (proved, from the same hypotheses):
    `Env.hideNt_of_noCoveredTyped_m81D` after `Env.noCoveredTyped_m87D`. -/
theorem Env.hideNt_m87D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hF : BC.ForgetReplay_m87D D Δ.toBC)
    (hS : BC.CoreReplay_m87D D Δ.toBC) (hU : Env.FieldsUnc_m87D D Γ Ω) :
    Env.HideNt_m81D D Δ Γ Ω :=
  Env.hideNt_of_noCoveredTyped_m81D hs (Env.noCoveredTyped_m87D hs hF hS hU)

end BorrowCheck.LLBCA

end
