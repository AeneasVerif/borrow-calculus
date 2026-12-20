module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

/-!
# The fold-sealed start class (round m19)

E3's hybrid trace (`ReorgEnd.hybridStartForms_run_m15`) for the class of the positions that are
fold-sealed at the phase start (`Env.FoldSealAtM18` read in `Ω₀`): its entry is the fold seal in
the simulation state's context, lifted to the phase context (`ReorgEnd.foldSealClass_entry_m19`),
so a subject of TCK-OPEN at such a position has its kill-form given only the moving kit's rest for
the class (`ReorgEnd.foldSealClass_killForm_m19`, an instance of the exclusion `hE3`). This is the
start class for OUT (ii) and RB inside anchorless folds of the phase start. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (m19): **the fold-sealed start class**: positions fold-sealed at `Ω₀`. -/
def ReorgEnd.FoldSealClassM19 (D : BC.DeclCtx) (Ω₀ : Env) : Path → Lifetime → Prop :=
  fun π _ => Env.FoldSealAtM18 D Ω₀ π

/-- **The fold-sealed start class is kill-formed at the phase start** (m19). -/
theorem ReorgEnd.foldSealClass_entry_m19 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.CoverOrKillM15 D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω)
      (fun _ π α₀ _ => ReorgEnd.FoldSealClassM19 D Ω π α₀) Ω := by
  classical
  intro π ℓ α₀ α τ_p_0 τ_p w hr _ hc
  refine .inr ?_
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  have h := Env.foldSeal_killForm_read_m19 (Ξ := Env.hctx Γ Ω) hwf.toWellFormed.declsWf
    (fun h' => hwf.toWellFormed.readValue_hctx h') hc hr
  unfold HasType at h ⊢
  exact h.mono (hle.kill α)

/-- **A subject at a position fold-sealed at the phase start has its kill-form**, given the
    moving kit's rest for the class (m19; the instance of TCK-OPEN's `hE3`). -/
theorem ReorgEnd.foldSealClass_killForm_m19 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b u : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ _ => ReorgEnd.FoldSealClassM19 D Ω π α₀)
      (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s))
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ u.VisiblePath π)
    (hc : Env.FoldSealAtM18 D Ω π) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  exact ReorgEnd.hybridStartForms_run_m15 hwf.toWellFormed.declsWf hinv hgroup hup_live hbatch hu₀
    (ReorgEnd.foldSealClass_entry_m19 hinv hup_live) hSl hrest π ℓ α₀ α τ_p_0 τ_p w hr (.inl hnv) hc

end BorrowCheck.LLBCA

end
