module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenExtMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RevealCoverBC

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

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

/-! ### `Γ^Ω` of an already extended context -/

/-- Extending first with the hidden lifetimes of `Ω` does not change `Γ^Ω`: the same live
    lifetimes, frozen lifetimes and constraints. -/
theorem Env.hctx_extend_hidden (Γ : BC.LftCtx) (Ω : Env) :
    Env.hctx (Γ.extend Ω.hidden []) Ω = Env.hctx Γ Ω := by
  have hlive : ∀ x, x ∈ (Γ.extend Ω.hidden []).live ∨ x ∈ Ω.hidden ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden :=
    fun x => by rw [BC.LftCtx.extend_nil_live]; tauto
  apply BC.LftCtx.ext
  · ext x
    simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
    exact hlive x
  · rw [Env.hctx_frozen, Env.hctx_frozen, Env.frz, Env.frz, BC.LftCtx.extend_nil_frozen]
  · ext c
    simp only [Env.mem_hctx_constraints, BC.LftCtx.mem_extend_nil_constraints', hlive]

/-- **`Γ^Ω` is idempotent** (`reports/bc3-stage6-classification.md`, F2): the hidden lifetimes are
    already live, the anchor pairs already constraints, and `frz` is a closure. -/
theorem Env.hctx_idem (Γ : BC.LftCtx) (Ω : Env) : Env.hctx (Env.hctx Γ Ω) Ω = Env.hctx Γ Ω := by
  have hlive : ∀ x, x ∈ (Env.hctx Γ Ω).live ∨ x ∈ Ω.hidden ↔ x ∈ Γ.live ∨ x ∈ Ω.hidden :=
    fun x => by
      simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
      tauto
  apply BC.LftCtx.ext
  · ext x
    simp only [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
    tauto
  · ext x
    rw [Env.hctx_frozen, Env.hctx_frozen]
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hx
      · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hx
        rcases Finset.mem_union.mp hζ with hζ | hζ
        · exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, hζ, hr⟩)
        · obtain ⟨ζ₀, hζ₀, hr₀⟩ := Env.mem_reach.mp hζ
          exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ₀, hζ₀, hr₀.trans hr⟩)
    · intro hx
      exact Finset.mem_union_left _ hx
  · ext c
    simp only [Env.mem_hctx_constraints, hlive]
    tauto

end BorrowCheck.LLBCA

end
