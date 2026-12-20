module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins

/-!
# G-V's hidden part at live views (round m19)

A member of KSClass's hidden part (initial lifetime `α₀` hidden and unprotected at the phase
start) never has a view `a` live in `Γ`: its well-formedness gives `a ≤ α₀` in `Γ^Ω`, and a hidden
lifetime above a live one is protected (`Env.prot_of_liveLe`). So G-V's open part,
`ReorgEnd.EntryViewFormsH_m19`, is owed only at views that are not live lifetimes of `Γ`, i.e.
hidden lifetimes of the anchor chain (`ReorgEnd.EntryViewFormsH_m19.of_nonLive_m19`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **G-V's hidden part from its non-live views** (m19). -/
theorem ReorgEnd.EntryViewFormsH_m19.of_nonLive_m19 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
      ReorgEnd.KSClass Γ Ω Ω π α₀ (some a) → a ≠ α₀ → α₀ ∈ Ω.hidden.toFinset → a ∉ Γ.live →
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p) :
    ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω := by
  classical
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh
  by_cases hal : a ∈ Γ.live
  · exfalso
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    have hp := Env.prot_of_liveLe hhw hal (List.mem_toFinset.mp hh) hv.1
    rcases hc.1 with hc₁ | ⟨-, hnf⟩
    · exact (Finset.mem_sdiff.mp hc₁).2 hp
    · exact hnf.1 (Finset.mem_union_right _ hh)
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh hal

/-- **G-V's hidden part from its anchor views** (m20): a member of KSClass's hidden part at a view
    `a ≠ α₀` that is not live in `Γ` has a **hidden** view reaching `α₀` along anchor pairs: the
    view is valid at the simulation state (`all_valid`), so live in `Γ^Ω`, i.e. hidden; and
    `a ≤ α₀` in `Γ^Ω` runs through anchor pairs (`Env.liveLe_hidden_cases`), `α₀` being
    unprotected. So G-V is owed only at the anchor views of the hidden lifetime's folds. -/
theorem ReorgEnd.EntryViewFormsH_m19.of_anchorView_m20 {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
      ReorgEnd.KSClass Γ Ω Ω π α₀ (some a) → a ≠ α₀ → α₀ ∈ Ω.hidden.toFinset →
      a ∈ Ω.hidden → Relation.TransGen (Env.AnchorStep Ω) a α₀ →
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p) :
    ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω := by
  classical
  refine ReorgEnd.EntryViewFormsH_m19.of_nonLive_m19 hinv ?_
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh hal
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
  have hval := (hwf.allLive.read hr).2.1
  have haH : a ∈ Ω.hidden := by
    rcases hval with h0 | hl
    · cases h0
    · rcases BC.LftCtx.mem_extend_live hl with h1 | h1
      · exact absurd h1 hal
      · exact h1
  have hprot : α₀ ∉ Env.prot Γ Ω := by
    rcases hc.1 with hc₁ | ⟨-, hnf⟩
    · exact (Finset.mem_sdiff.mp hc₁).2
    · exact absurd (Finset.mem_union_right _ hh) hnf.1
  rcases Env.liveLe_hidden_cases hhw (List.mem_toFinset.mp hh) hv.1 with hd | hp | ⟨ζ, hζ, -, hch⟩
  · exact absurd ((Env.hctx_live_mem_iff Γ Ω a).mpr (.inr haH)) hd.not_live
  · exact absurd hp hprot
  · cases hζ
    rcases Relation.ReflTransGen.cases_head hch with hrefl | ⟨c, hst, hrest⟩
    · exact absurd hrefl ha
    · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh haH
        (Relation.TransGen.head' hst hrest)

end BorrowCheck.LLBCA

end
