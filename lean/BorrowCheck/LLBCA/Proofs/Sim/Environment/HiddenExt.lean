module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverBC


/-!
# Basic facts on anchors, reachability and the hidden extension `Γ^Ω`

Proof-only (`reports/bc3-hcs-design-v16.md` §3.1–§3.3, §11.2 (4a), P6). The swap of
`Γ.extend Ω.hidden []` to `Env.hctx Γ Ω` is not performed here.

* The anchors and hidden lifetimes are read off `Value.folds` (`Env.hidden_eq_folds`); every
  anchored lifetime is hidden (`Env.mem_hidden_of_mem_anchors`).
* `Γ^Ω` weakens `Γ ∪ {hidden(Ω), ∅}` with the same live lifetimes (`Env.extend_le_hctx`,
  `Env.hctx_live_iff`); its frozen set adds only hidden lifetimes (`Env.frz_subset_hidden`) and
  is closed upwards along its constraints when `Γ`'s is (`Env.hctx_frozen_up`); it depends only
  on the sets of hidden lifetimes and anchors (`Env.hctx_congr`).
* **P6** (equivariance): `HiddenExtMaps.lean`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The reveal-free set of a revealed hidden lifetime in `Γ^Ω` (stage 5a, §5.11) -/

/-- The up-closure of `a` along the anchor pairs of `Ω`: `a` and the hidden lifetimes reached
    from it (§3.1's `reach` from `{a}`). -/
noncomputable def Env.upClosure (Ω : Env) (a : Lifetime) : Finset Lifetime :=
  insert a (Ω.reach {a})

/-- **A hidden lifetime with no incoming constraint heads a reveal-free set in `Γ^Ω`**
    (`reports/bc3-hcs-design-v16.md` §5.11, step (1)): the constraints of `Γ` mention no hidden
    lifetime, and the anchor pairs leaving a member of the up-closure end in it. -/
theorem Env.HiddenWf.revealFree {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {a : Lifetime}
    (ha : a ∈ Ω.hidden) (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    (Env.hctx Γ Ω).RevealFree a (Ω.upClosure a) ∧ ∀ u ∈ Ω.upClosure a, u ∈ Ω.hidden := by
  have hU : ∀ u ∈ Ω.upClosure a, u ∈ Ω.hidden := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ha
    · exact (Env.mem_reach.mp hu).mem_hidden
  refine ⟨⟨⟨fun u hu => Finset.mem_union_right _ (List.mem_toFinset.mpr (hU u hu)), ?_⟩,
    Finset.mem_insert_self a _, hunanch⟩, hU⟩
  intro c hc hs
  rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, -⟩
  · exact absurd (Γ.liveValid c hc).1 (hhw.not_live _ (hU _ hs))
  · refine Finset.mem_insert_of_mem (Env.mem_reach.mpr ?_)
    rcases Finset.mem_insert.mp hs with hs | hs
    · exact ⟨a, Finset.mem_singleton_self a, .single (Env.anchorStep_iff.mpr (hs ▸ hp))⟩
    · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hs
      exact ⟨ζ, hζ, .tail hr (Env.anchorStep_iff.mpr hp)⟩

/-! `Env.hctx_extend_hidden` and `Env.hctx_idem` are in `Proofs/WfCtx.lean`. -/

end BorrowCheck.LLBCA

end
