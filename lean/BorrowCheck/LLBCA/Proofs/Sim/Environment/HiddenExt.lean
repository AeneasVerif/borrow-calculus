module

public import BorrowCheck.LLBCA.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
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

open Classical in
/-- The up-closure of `a` in `Γ^Ω`: all live lifetimes of `Γ^Ω` at or above `a`. -/
noncomputable def Env.upClosure (Γ : BC.LftCtx) (Ω : Env) (a : Lifetime) : Finset Lifetime :=
  (Env.hctx Γ Ω).live.filter (fun u => BC.LftLe (Env.hctx Γ Ω) (some a) (some u))

open Classical in
/-- **A hidden lifetime with no incoming constraint heads a reveal-free set in `Γ^Ω`**
    (`reports/bc3-hcs-design-v16.md` §5.11, step (1)): the full upward cone `Env.upClosure Γ Ω a`
    is live and upward-closed along every constraint of `Γ^Ω`, and every member is either hidden or
    above an upward hidden constraint target in `Γ`. -/
theorem Env.HiddenWf.revealFree {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {a : Lifetime} (ha : a ∈ Ω.hidden)
    (hunanch : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer ≠ a) :
    (Env.hctx Γ Ω).RevealFree a (Env.upClosure Γ Ω a) ∧
      ∀ u ∈ Env.upClosure Γ Ω a,
        u ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe Γ (some c.longer) (some u) := by
  refine ⟨⟨⟨fun u hu => (Finset.mem_filter.mp hu).1, fun c hc hs => ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr ha), .reflOld rfl⟩,
      hunanch⟩, fun u hu => ?_⟩
  · exact Finset.mem_filter.mpr ⟨((Env.hctx Γ Ω).liveValid c hc).2,
      .trans (Finset.mem_filter.mp hs).2 (.assum hc)⟩
  · rcases Env.hctx_lftLe_hidden hhw.not_live hup (Finset.mem_filter.mp hu).2 a rfl ha with
      ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
    · cases hy
      exact .inl hym
    · cases hy
      exact .inr ⟨c, hcu, hcy⟩

/-! `Env.hctx_extend_hidden` and `Env.hctx_idem` are in `Proofs/WfCtx.lean`. -/

end BorrowCheck.LLBCA

end
