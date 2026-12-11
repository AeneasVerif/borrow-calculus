module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CurAnchStepF
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkStepQ183

/-!
# Step F of plan 7c′: the current frame's anchor form along the post-phase walk (round m211B)

Every step of the post-phase walk (`Env.PostWalkStep`: a write `Env.PostWalkStepW`, a gated
DEAD-RIGHT-F `Env.PostWalkStepDRG`, an ARL-LIFT `Env.PostWalkStepAL_m140D`) rewrites a folded value
at a folded spine of a named binding into a folded value: a leaf for the visible paths, so part
`mb` of the current frame's anchor form is kept (`Env.CurAnchHard_m205B.write_leaf_m211B`); the
anchor pairs are kept by the walk's carry (`Env.PostWalkStep.carry`). The ARL-LIFT's new anchor
lies below the folded value, at no visible path.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **A step of the post-phase walk keeps the current frame's form** (field `walk` of the step-F
    residue). -/
theorem Env.PostWalkStep.curAnchHard_m211B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {E : String → Prop} {Ω Ω' : Env}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.CurAnchHard_m205B Γ E Ω) :
    Env.CurAnchHard_m205B Γ E Ω' := by
  obtain ⟨-, -, -, -, -, ha, -⟩ := Env.PostWalkStep.carry hinv hfks hs
  have hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, -,
      -, -, -, -, -, -, -, hwK, rfl, -⟩ := hW
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, -, -, -, -,
      rfl⟩ := hDR.anchor_m191A
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p',
      τ_c', X, f', -, hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ := hAL
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · /- round m332A: an AW step writes a dead borrow retaining the node (round m458B: or a VML over
       it, or its de-reservation; round m507A: or the SLR-W leaf, which has a visible child — the
       write is read at the activated reserved borrow above it, `EnvWrite.awcArb_m507A`) -/
    obtain ⟨-, π, n, d, -, hw, -, -, -, -, -, harb⟩ := hAW
    obtain ⟨Q, a, τ_p, β, τ_f, c, c', hr, hw'⟩ := hw.awcArb_m507A harb
    exact h.write_leaf_m211B hr hw' (fun e => by simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he) hanc
  · /- round m391A: a RAISE-DR step rewrites the anchor (round m428B: a fold or an activated
       reserved borrow, without visible children, no activated reserved loan) -/
    obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, -, hrK, hwK, hrw, -, rfl, -⟩ := hRD
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl) hrw.ends.2.1
      hrw.not_arl_m428B hanc
  · /- round m605B: an FF-NORM step rewrites a fold's fields (a fold leaf) -/
    obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, -, hrK, hwK, -, -, -, -,
      -, -, -, -, rfl⟩ := hFF
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    exact h.write_leaf_m211B (π := ⟨i, Q⟩) (.base hl hrK) (.base hl hwK rfl)
      Value.adt_folded_leaf_m211B.1 Value.adt_folded_leaf_m211B.2 hanc
  · /- round m620A: an RC-W step keeps part `mb` of the peeled per-root form at its root (its
       conjunct, at `Γ.live ∪ prot(Γ, Ω)`; round m625A: the weakened form, ANCH-N) -/
    obtain ⟨i, x, root, out, hget, hA, rfl⟩ := hRC.anchData
    refine h.update_m211B (Env.prot_congr_perm rfl fun p => (hanc p).symm).subset
      fun x' root' hget' hroot => ?_
    have hlt : i < Ω.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget').1
    rw [Env.curFrame_bindings_getElem? hlt, hget] at hget'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
    exact hA hroot

end BorrowCheck.LLBCA
