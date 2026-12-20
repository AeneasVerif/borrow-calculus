module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence

/-!
# The G19 forms at a regular End (round m384A)

`ReorgEnd.G19RunIfHard_m384A` (`Core/FksExit.lean`) is read by the TC-K residual only at a phase
start with a named current-frame root that is not endable in the phase context. At a regular End
(BC's `endable(kill(Γ, Α), Ω)`, hence LLBCα's `Endable` in `kill(Γ, Α)`) every named root is
endable there, so it is vacuous (`Endable.g19RunIfHard_m384A`). At the relaxed CallPtr `End {γ}` it
is produced at the call (`Call.callPtr_g19RunForms_TODO`, `Call/Frame/G19CallPtr384.lean`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Endability of a named current-frame root lifts from `kill(Γ, Α)` to the phase context**
    `kill(Γ, Α)^Ω` (round m384A; one binding of `Env.EndableOrNoHard.lift_hctx`, its first case). -/
theorem Env.SimInvariant.endable_hctx_m384A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) {x : String} {v : Value}
    (hmem : (BC.Binder.named x, v) ∈ Ω.curFrame.bindings) (h : v.Endable D Δ (Γ.kill Alpha)) :
    v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.not_live
  have hupΩ : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hhw : Env.HiddenWfEnd Γ Alpha Ω :=
    (by simpa [Env.consAnonList] using hinv.hiddenWf : Env.HiddenWf Γ Ω).toEnd Alpha
      (hinv.anchorsContained_end hX hupΩ Alpha hup_live)
  have hmemΩ : (BC.Binder.named x, v) ∈ Ω.bindings := by
    rw [Env.bindings_eq_curFrame_append]
    exact List.mem_append_left _ hmem
  have hwfv := (hinv.wellFormed_killSet hgroup hup_live).bindingsWf _ hmemΩ
  have hfree : ∀ a ∈ Ω.hidden, a ∉ v.toBC.lifetimes := fun a ha hm => by
    have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hm⟩
    rw [hhw.2.2.1 x v hmemΩ] at hin
    simp at hin
  have hbc := BC.Ty.Endable.hctx_of_not_mem (Ω := Ω) hD
    (Value.Endable.toBC hwfv h) hfree
    (hwfv.weak hD).toBCWF.toL (hwfv.weak hD).toBC_closed
  have h' := Value.Endable.of_toBC (Γ := Env.hctx (Γ.kill Alpha) Ω) (Alpha := ∅)
    rfl (subset_refl _) hwfv
    (fun α hα => by
      rw [BC.LftCtx.killSet_empty]
      exact (Env.hctx (Γ.kill Alpha) Ω).frozenLive hα)
    (by rw [BC.LftCtx.killSet_empty]; exact hbc)
  rw [BC.LftCtx.killSet_empty] at h'
  exact h'

/-- **At a regular End the G19 forms are vacuous** (round m384A): every named current-frame root
    is endable in `kill(Γ, Α)`, hence in the phase context (`Env.SimInvariant.endable_hctx_m384A`),
    so `ReorgEnd.NonEndableCurRoot_m376A` fails. -/
theorem Endable.g19RunIfHard_m384A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : Endable D Δ (Γ.kill Alpha) Ω) : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω := by
  rintro ⟨pos, x, r₀, hget, hne⟩
  have hmem : (BC.Binder.named x, r₀) ∈ Ω.curFrame.bindings := List.mem_of_getElem? hget
  exfalso
  exact hne (hinv.endable_hctx_m384A hgroup hup_live hmem (h hmem))

end BorrowCheck.LLBCA
