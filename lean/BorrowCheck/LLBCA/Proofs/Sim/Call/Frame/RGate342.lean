module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RDepth342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsEntry297

/-!
# The gate of the reach-tracked forms removed (round m342B)

`Env.RFormsG_m297A.toS_m297A` (round m297A, moved here from `Call/Frame/RWalk297.lean`, which B8
imports: it reads `RFormsEntry297.lean`, downstream of B8): at a state with the stored WF facts, a
subject inside a fold hiding its chain is below a forgettable blocker, so its kill-step at its view
holds. `Env.RCarryG_m342.toR_m342`: B8's gated End carry is the reach-tracked carry
`Env.RCarry_m297A` at a target of the invariant whose hidden lifetimes are the source's.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The gate removed at a state with the stored WF facts** (round m297A): a subject inside a fold
    hiding its chain, its initial lifetime reached from non-hidden lifetimes, is below a forgettable
    blocker (`Env.ifhc_killStep_of_reach_m297A`): the kill-step at its view, hence at `α₀`. -/
theorem Env.RFormsG_m297A.toS_m297A {k : Nat} {Γ : LftCtx} {Ω : Env} {S H : Finset Lifetime}
    {Θ : LftCtx}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hac : Env.AnchorsContained Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {F : Finset Lifetime} (hFh : ∀ z ∈ F, z ∉ Ω.hidden)
    (hS : S ⊆ Ω.reach F) (hΘ : BC.Ctx.Le (Env.hctx Γ Ω) Θ)
    (h : Env.RFormsG_m297A D Δ k S H Θ Ω) : Env.RFormsSK_m342 D Δ k S H Θ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs
  by_cases hc : Ω.InsideFoldedHidingChain π α₀
  · have hv := Env.ifhc_killStep_of_reach_m297A hwf hhw hac hvf hpmb hFh hr (hS hs) hc
    by_cases ha : a ∈ H
    · rw [Env.rSel_of_mem_m297A ha]
      exact HasType.mono (hΘ.kill _) hv
    · rw [Env.rSel_of_not_mem_m297A ha]
      exact HasType.mono (hΘ.kill _)
        ((Env.estPair_of_killStep_m107B (hwf.toWellFormed.viewLe_m107B hr) hv).2
          (Option.some_ne_none _))
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hs hc


/-- **The End's gated carry is the reach-tracked carry** (round m342B): at a target of the
    invariant with the source's hidden lifetimes, the gate is removed (`toS_m297A`) and the forms
    of the frames below depth `k` read back as the clause family (`Env.RFormsSK_m342.toS_m342`,
    `Env.RFormsS_m297A.toX`, the views below their initial lifetimes by well-formedness). -/
theorem Env.RCarryG_m342.toR_m342 {L : Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.RCarryG_m342 D Δ L Ξ Ω Ξ' Ω') (hinv' : Env.SimInvariant D Δ Ξ' [] Ω')
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hLl : ∀ a ∈ L, a ∈ Ξ'.live) :
    Env.RCarry_m297A D Δ L Ξ Ω Ξ' Ω' := by
  intro Φ hΦ hR k F hF hx
  have hG := h Φ hΦ hR k F hF hx
  have hwf : Env.WellFormedAndLive D Δ Ξ' Ω' := by
    simpa [Env.consAnonList] using hinv'.core.wellFormedAndLive
  have hhw : Env.HiddenWf Ξ' Ω' := by simpa [Env.consAnonList] using hinv'.hiddenWf
  have hSK := Env.RFormsG_m297A.toS_m297A hwf hhw
    (by simpa [Env.consAnonList] using hinv'.anchorsContained)
    (by simpa [Env.consAnonList] using hinv'.varFrozen)
    (by simpa [Env.consAnonList] using hinv'.pmbAnchorsHidden)
    (F := F) (fun z hz hzh => hhw.not_live z hzh (hLl z (Finset.mem_sdiff.mp (hF hz)).1))
    subset_rfl (BC.Ctx.Le.refl _) hG
  have hvl : ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead (Env.outFrames^[k] Ω') π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      BC.LftLe (Env.hctx Ξ' Ω') (some a) (some α₀) :=
    fun hr => Env.viewLe_iterate_m342 (fun hr' => hwf.toWellFormed.viewLe_m107B hr') hr
  refine (hSK.toS_m342.toX hvl).mono subset_rfl (fun a ha => ?_) (Env.hctx_le_thaw _ _)
  exact List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp ha))

end BorrowCheck.LLBCA

end
