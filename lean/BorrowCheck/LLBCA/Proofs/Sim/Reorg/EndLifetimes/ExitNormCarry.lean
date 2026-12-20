module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade

/-!
# The two NORM arms of the End exit's cascade carry the caller kill-steps (round m105A)

`reports/bc3-wA-m105.md`, task 1. The NORM at depth of the cascade (`Env.NormStepAtDepthFN`) and
the NORM through an activated node (`Env.ActNormStep`) record, in an outer frame, `M`'s full form
and that no node strictly above `M` on its loan spine has a hard initial lifetime (round m105A),
so the generic NORM kit `Call.Env.KillCarry.of_norm_m105A` applies:
- `Env.NormStepAtDepthFN.killCarry_m105A`: for every tracked family (F-N: no mutable borrow is
  crossed inside the folded value's field);
- `Env.ActNormStep.killCarry_m105A`: round m133A (design KEEP, `reports/bc3-wA-m131.md`
  Checkpoint 5), for every family of frozen lifetimes with P3-X at the source, through the step's
  crossing clause (since round m213A the kept form `Env.ActCrossKeptT_m131A`; before, the gap
  form and the deleted residue row `crossGapTracked_m131A`) (ACT-HF, round m128C, and ACT-TU⁺ before, are no
  longer threaded); the crossing fact of the dead-view crossed borrows with a hidden initial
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
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, hwfK, -, -, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  by_cases hout : (Ω.update i out).outFrames = Ω.outFrames
  · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha => by rw [hhid] at ha; exact ha)
      (fun q hq => by rw [hanc]; exact hq)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hhid]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hhid] at h'; exact h')⟩))
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hnc, hPf, hfull, hfree⟩ := hcl.1 hi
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
    (fun _ _ => Env.ActCrossKeptT_m131A.of_untracked fun P₁ P₂ ℓ' β₀ β σ_0 σ u hPe hr =>
      absurd hr (hnc P₁ P₂ ℓ' β₀ β σ_0 σ u hPe))
    (Env.NormCrossHAt_m105A.of_noCross fun P₁ P₂ ℓ' β₀ β σ_0 σ u hPe =>
      hnc P₁ P₂ ℓ' β₀ β σ_0 σ u hPe)

/-- **The NORM through an activated node carries the caller kill-steps** (round m105A under
    ACT-TU⁺, round m128C under ACT-HF; round m133A, design KEEP of `reports/bc3-wA-m131.md`
    Checkpoint 5: no threaded fact, for every family of frozen lifetimes `hL` (round m183A: the dead
    P3-X premise `hP3` dropped); formerly part (A) of `Env.exitStep_outerKillCarry_TODO`). When the step keeps the
    outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise its outer-frame clause gives
    `M`'s full form, the hard-free spine, the crossing fact of the dead-view crossed borrows with a
    hidden initial lifetime (round m118A) and the crossing clause (round m133A: every crossed borrow
    keeps its typings in every killed context of `Γ^Ω`; since round m213A the kept form, the gap
    and the row `crossGapTracked_m131A` deleted) gives `Env.ActCrossKeptT_m131A` at every depth
    whose frames contain the binding (`Env.ActCrossKeptT_m131A.thaw_m147D`); `Call.Env.KillCarry.of_norm_m105A` applies at
    the activated node's content. -/
theorem Env.ActNormStep.killCarry_m105A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActNormStep D Δ Γ i Ω Ω')
    (L Φ : Nat → Finset Lifetime) :
    Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨-, -, -, hhid, hanc⟩ := h.simInvariantCore_outer hinv
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, hwfK, hP, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  by_cases hout : (Ω.update i out).outFrames = Ω.outFrames
  · exact Call.Env.KillCarry.of_outFrames_eq hout (fun a ha => by rw [hhid] at ha; exact ha)
      (fun q hq => by rw [hanc]; exact hq)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hhid]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hhid] at h'; exact h')⟩))
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hfull, hfree, hcrossH, hkT⟩ := hcl.1 hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  /- the step's kept form (round m213A: its crossing clause) gives the typings kept by every
     tracked crossed borrow, with no row (`Env.ActCrossKeptT_m131A.thaw_m147D`) -/
  have hkept : ∀ k, Call.Env.outOffset (k + 1) Ω ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ.thaw Ω) (Env.TrackedAt_m133A L Φ k) c c' P :=
    fun k _ => hkT.thaw_m147D hinv.hiddenWf (Env.TrackedAt_m133A L Φ k)
  exact Call.Env.KillCarry.of_norm_m105A hD hl hrK (Value.actStored_contentContainer hs c').1 hc
    (Value.actStored_write hs c') hwK ((Value.actStored_wellFormed hs hc hwfK).weak hD) hP hrc
    hwP hhid hanc (HasType.mono (Env.hctx_le_thaw Γ Ω) hfull) hfree hkept hcrossH

/-- **The NORM through an activated node keeps the outer forms, for every family** (round m118A,
    `reports/bc3-wI-m115.md` Checkpoint 3.1: the `outer` field needs no trackedness). When the step
    keeps the outer frames, `Call.Env.KillCarry.of_outFrames_eq`; otherwise its outer-frame clause
    gives `M`'s full form and the dead-view crossing fact, and
    `Call.Env.OuterFormsCarry.of_norm_m105A` applies at the activated node's content. -/
theorem Env.ActNormStep.outerForms_m118A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (h : Env.ActNormStep D Δ Γ i Ω Ω')
    (L : Nat → Finset Lifetime) : Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  obtain ⟨-, -, -, hhid, hanc⟩ := h.simInvariantCore_outer hinv
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, -, -, hrc, hwP, -, -, -, hcl, rfl⟩ := h
  by_cases hout : (Ω.update i out).outFrames = Ω.outFrames
  · exact (Call.Env.KillCarry.of_outFrames_eq (L := L) (Φ := L) hout
      (fun a ha => by rw [hhid] at ha; exact ha) (fun q hq => by rw [hanc]; exact hq)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rw [hhid]; exact ha'))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rw [hhid] at h'; exact h')⟩))).outer
  have hi : Ω.curFrame.bindings.length ≤ i := by
    by_contra hlt
    exact hout (Env.outFrames_update_of_lt Ω i out (Nat.lt_of_not_le hlt))
  obtain ⟨hfull, -, hcrossH, -⟩ := hcl.1 hi
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Call.Env.OuterFormsCarry.of_norm_m105A hl hrK (Value.actStored_contentContainer hs c').1 hc
    hrc hwP (Value.actStored_write hs c') hwK hhid hanc
    (HasType.mono (Env.hctx_le_thaw Γ Ω) hfull) hcrossH

end BorrowCheck.LLBCA

end
