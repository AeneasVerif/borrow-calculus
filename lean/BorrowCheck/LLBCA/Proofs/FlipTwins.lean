module

public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstExtend

/-!
# Lemmas on `Γ^Ω` (`Env.hctx`)

Proof-only: `Γ^Ω` for an environment without hidden lifetimes, and across a lifetime substitution.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `Γ^Ω = Γ` when `Ω` hides no lifetime: no lifetime is added, no anchor pair ends at a hidden
    lifetime, and `frz(Γ, Ω)` is empty. -/
theorem Env.hctx_of_hidden_nil {Γ : LftCtx} {Ω : Env} (h : Ω.hidden = []) : Env.hctx Γ Ω = Γ := by
  have hfrz : Env.frz Γ Ω = ∅ :=
    Finset.subset_empty.mp fun x hx => by simpa [h] using Env.frz_subset_hidden Γ Ω hx
  apply BC.LftCtx.ext
  · simp [Env.hctx_live, h]
  · simp [Env.hctx_frozen, hfrz]
  · ext c
    rw [Env.mem_hctx_constraints]
    refine ⟨fun hc => hc.resolve_right fun h' => ?_, .inl⟩
    rcases h' with ⟨ha, _⟩ | ⟨-, hsh, -⟩
    · simpa [h] using Env.mem_hidden_of_mem_anchors ha
    · simp [h] at hsh

open Classical in
/-- A substitution compatible with `Γ ∪ {hidden(Ω), ∅}` maps `Γ^Ω` into `σ(Γ)^σ(Ω)`: compatibly,
    below its constraints, with fewer frozen lifetimes and the same live ones (twin of
    `Env.hctxSubst_of_extend` and `Env.hctx_subst_of_extend`; the same facts as
    `LftSubstCompat.hctx` and `Env.hctx_tight_{le,frozen,live}`, which sit above
    `Sim/Reorg/Substitution.lean`). -/
theorem Env.hctxSubst_of_compat {σ : Lifetime → Lifetime} {Γ : LftCtx} {Ω : Env}
    [hcΓ : LftSubstCompat σ Γ] (hcX : LftSubstCompat σ (Γ.extend Ω.hidden []))
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden) :
    ∃ hc : LftSubstCompat σ (Env.hctx Γ Ω),
      BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc)
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).frozen ⊆
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.hctx Γ Ω) hc).live =
        (Env.hctx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).live := by
  let hc : LftSubstCompat σ (Env.hctx Γ Ω) :=
    { live := fun a b hab hb => (Env.hctx_live_iff Γ Ω a).mpr
        (hcX.live a b hab ((Env.hctx_live_iff Γ Ω b).mp hb))
      lftLe := fun a b hab => (Env.extend_le_hctx Γ Ω).lftLe (hcX.lftLe a b hab) }
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [hc.tight_eq, hcΓ.tight_eq]
    exact Env.hctx_substLifetimes_le σ Γ Ω hnh
  · rw [hc.tight_eq, hcΓ.tight_eq]
    intro x hx
    change x ∈ (Γ.frozen ∪ Env.frz Γ Ω).image σ at hx
    change x ∈ Γ.frozen.image σ ∪ Env.frz (Γ.substLifetimes σ) (Ω.substLifetimes σ)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_union.mp hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem σ hy)
    · refine Finset.mem_union_right _ (Env.mem_reach.mpr ?_)
      obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy
      refine ⟨σ ζ, Finset.mem_image_of_mem σ hζ, transGen_map_of (fun a b hab => ?_) ht⟩
      rw [Env.anchorStep_iff, ha]
      exact List.mem_map_of_mem (Env.anchorStep_iff.mp hab)
  · rw [hc.tight_eq, hcΓ.tight_eq]
    ext x
    change x ∈ (Γ.live ∪ Ω.hidden.toFinset).image σ ↔
      x ∈ Γ.live.image σ ∪ (Ω.substLifetimes σ).hidden.toFinset
    rw [(Env.hidden_anchors_substLifetimes σ Ω).1, Finset.image_union, Finset.mem_union,
      Finset.mem_union, List.mem_toFinset, List.mem_map]
    simp only [Finset.mem_image, List.mem_toFinset]

end BorrowCheck.LLBCA

end
