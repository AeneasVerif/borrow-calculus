module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedSource96

/-!
# The two NORM arms of the End exit's cascade carry the caller kill-steps (round m105A)

`reports/bc3-wA-m105.md`, task 1. The NORM at depth of the cascade (`Env.NormStepAtDepthFN`) and
the NORM through an activated node (`Env.ActNormStep`) record, in an outer frame, `M`'s full form
and that no node strictly above `M` on its loan spine has a hard initial lifetime (round m105A),
so the generic NORM kit `Call.Env.KillCarry.of_norm_m105A` applies:
- `Env.NormStepAtDepthFN.killCarry_m105A`: for every tracked family (F-N: no mutable borrow is
  crossed inside the folded value's field);
- `Env.ActNormStep.killCarry_m105A`: under ACT-TU⁺ (`Env.TrackedActUnimaged_m96C`, through the
  step's visibility and image clauses, `Env.TrackedActUnimaged_m96C.innerCross_m100A`: no crossed
  borrow is tracked); the crossing fact of the dead-view crossed borrows with a hidden initial
  lifetime (`Env.NormCrossHAt_m105A`, read by the outer forms) is a clause of the step since
  round m118A (`reports/bc3-wI-m115.md` Checkpoint 1; the former hypothesis
  `Env.ActNormCrossH_m105A` is deleted);
- `Env.ActNormStep.outerForms_m118A` (round m118A): its outer forms for every family, with no
  trackedness premise.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The NORM at depth of the End exit's cascade carries the caller kill-steps**, for every
    tracked family (round m105A; formerly part (A) of `Env.exitStep_outerKillCarry_TODO`). When
    the step keeps the outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise its
    outer-frame clause gives F-N (no mutable borrow crossed inside the field: the crossing facts are
    vacuous), the loan spine without activated node, `M`'s full form and the hard-free spine, and
    `Call.Env.KillCarry.of_norm_m105A` applies at the folded value's field. -/
theorem Env.NormStepAtDepthFN.killCarry_m105A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.NormStepAtDepthFN D Δ Γ i Ω Ω')
    (L Φ : Nat → Finset Lifetime) : Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, -, -, hhid, hanc⟩ := h.toF.simInvariantCore_outer hinv
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha => by rw [hhid] at ha; exact ha)
      (fun q hq => by rw [hanc]; exact hq)
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, hwfK, -, -, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hnc, hPf, hfull, hfree⟩ := hcl hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hct : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by
    simp [Value.childAt, hk]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) [.field k] f'
      (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)
  exact Call.Env.KillCarry.of_norm_m105A hD hl hrK hct hKc hwK₁ hwK
    ((hwfK.foldedField hk).1.weak hD) hPf hrc hwP hhid hanc
    (HasType.mono (Env.hctx_le_thaw Γ Ω) hfull) hfree
    (fun _ _ P₁ P₂ ℓ' β₀ β σ_0 σ u hPe hr => absurd hr (hnc P₁ P₂ ℓ' β₀ β σ_0 σ u hPe))
    (Env.NormCrossHAt_m105A.of_noCross fun P₁ P₂ ℓ' β₀ β σ_0 σ u hPe =>
      hnc P₁ P₂ ℓ' β₀ β σ_0 σ u hPe)

/-- **The NORM through an activated node carries the caller kill-steps under ACT-TU⁺** (round
    m105A; formerly part (A) of
    `Env.exitStep_outerKillCarry_TODO`). When the step keeps the outer frames,
    `Call.Env.KillCarry.of_outFrames_eq`; otherwise its outer-frame clause gives the visibility of
    a crossed anchor and the images of the crossed currents, so under ACT-TU⁺ no crossed borrow is
    tracked (`Env.TrackedActUnimaged_m96C.innerCross_m100A`), `M`'s full form and the hard-free
    spine and (round m118A) the crossing fact of the dead-view crossed borrows with a hidden
    initial lifetime, so `Call.Env.KillCarry.of_norm_m105A` applies at the activated node's
    content. -/
theorem Env.ActNormStep.killCarry_m105A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActNormStep D Δ Γ i Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hT : Env.TrackedActUnimaged_m96C D L Φ Ω) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, -, -, hhid, hanc⟩ := h.simInvariantCore_outer hinv
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha => by rw [hhid] at ha; exact ha)
      (fun q hq => by rw [hanc]; exact hq)
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, hwfK, hP, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hvisX, himg, hfull, hfree, hcrossH⟩ := hcl hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Call.Env.KillCarry.of_norm_m105A hD hl hrK (Value.actStored_contentContainer hs c').1 hc
    (Value.actStored_write hs c') hwK ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc
    hwP hhid hanc (HasType.mono (Env.hctx_le_thaw Γ Ω) hfull) hfree
    (hT.innerCross_m100A hget hrK hs hc hP hvisX himg) hcrossH

/-- **The NORM through an activated node keeps the outer forms, for every family** (round m118A,
    `reports/bc3-wI-m115.md` Checkpoint 3.1: the `outer` field needs no trackedness). When the step
    keeps the outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise its outer-frame clause
    gives `M`'s full form and the dead-view crossing fact, and
    `Call.Env.OuterFormsCarry.of_norm_m105A` applies at the activated node's content. -/
theorem Env.ActNormStep.outerForms_m118A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActNormStep D Δ Γ i Ω Ω')
    (L : Nat → Finset Lifetime) : Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, hhid, hanc⟩ := h.simInvariantCore_outer hinv
  by_cases hout : Ω'.outFrames = Ω.outFrames
  · exact (Call.Env.KillCarry.of_outFrames_eq (L := L) (Φ := L) hout
      (fun a ha => by rw [hhid] at ha; exact ha) (fun q hq => by rw [hanc]; exact hq)).outer
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, -, -, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨-, -, hfull, -, hcrossH⟩ := hcl hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Call.Env.OuterFormsCarry.of_norm_m105A hl hrK (Value.actStored_contentContainer hs c').1 hc
    hrc hwP (Value.actStored_write hs c') hwK hhid hanc
    (HasType.mono (Env.hctx_le_thaw Γ Ω) hfull) hcrossH

end BorrowCheck.LLBCA

end
