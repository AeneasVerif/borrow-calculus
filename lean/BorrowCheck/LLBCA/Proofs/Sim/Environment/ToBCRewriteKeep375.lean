module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ToBCRewrite363

@[expose] public section

/-! # V1-R1: F‴ₕ and the variable payloads across a toBC-preserving node rewrite (round m375B)

Proof-only. The two per-class facts the REAL keep theorem reads
(`Env.RealStepClass_m75D.fksViewHid_m119D`, `.varBack_m119D`, `HidingShapesKeepAll.lean`) for the
class `toBCRewrite` (`Env.ToBCRewriteAt_m363I`, `ToBCRewrite363.lean`):

* `Env.ToBCRewriteAt_m363I.fksViewHid_m375B`: F‴ₕ across the rewrite, given the rider at the
  inner node — round m119D's argument (`Env.FksViewHidUnprot_m112D.rewriteNV_m375B`) at the
  folded-spine path `Q ++ P` of the inner node (strict ancestors, inside the activated content
  too, are pinnable, hence protected); the borrows of the inner node are not visible (the class's
  own conjunct), which is all the argument reads of the position's visibility.
* `Env.ToBCRewriteAt_m363I.spine_m375B`: the rewrite has the shape of a REAL step
  (`Env.SpineRewrite_m119D`), so the variable nodes are kept (`Env.VarBack_m119D.of_spine`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **F‴ₕ across a toBC-preserving node rewrite** (class `toBCRewrite`), given the rider. -/
theorem Env.ToBCRewriteAt_m363I.fksViewHid_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N₀ u₀ : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N₀ u₀) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, N, u, P, hcur, hget, hQ, hrN, hwN, hNP, hrP, hwP, -, hnvN, -, -, -,
    rfl⟩ := h
  have hwf := hI.realState_m68D.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
  have hp2 : Env.HiddenPinned2 Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
  have hp2V : Env.CurHiddenPinned2V Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.curHiddenPinned2V
  exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
    hcur hget hH hA ((Value.FoldedSpineAlong.append_iff_tuD hrN).mpr ⟨hQ, hNP⟩) hnvN (hrN.append hrP)
    (Write.append hrN hwP hwN) hmb

/-- A toBC-preserving node rewrite has the shape of a REAL step. -/
theorem Env.ToBCRewriteAt_m363I.spine_m375B {Δ : TyVarCtx} {Γ : BC.LftCtx} {N₀ u₀ : Value}
    {Ω Ω' : Env} (h : Env.ToBCRewriteAt_m363I D Δ Γ N₀ u₀ Ω Ω') :
    Env.SpineRewrite_m119D N₀ u₀ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, N, u, P, -, hget, hQ, hrN, hwN, hNP, hrP, hwP, -, -, -, -, -,
    rfl⟩ := h
  exact ⟨i, .named x, root, out, Q ++ P, hget,
    (Value.FoldedSpineAlong.append_iff_tuD hrN).mpr ⟨hQ, hNP⟩, hrN.append hrP,
    Write.append hrN hwP hwN, rfl⟩

end BorrowCheck.LLBCA

end
