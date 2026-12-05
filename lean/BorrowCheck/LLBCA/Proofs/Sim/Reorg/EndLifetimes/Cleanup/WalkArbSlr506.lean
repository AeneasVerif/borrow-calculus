module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRes458
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrDemote453

/-!
# The walk-side SLR-DEMOTE (SLR-W): the producer from data (round m507A; superseded in round m531A)

Design `reports/bc3-wI-m506.md` cp. 2–4 (crate RLS-A‴ of `reports/bc3-wC-m505.md`), report
`reports/bc3-wA-m507.md`. At a live reservation `n = RL(true, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs)`
on a loan spine of an activated reserved borrow's content, the AWc step writes the fourth leaf of
`Value.ActLeaf_m452I`:

  `shrWrap L (RL(false, ℓ, α₀, ∅, τ_p, v'_c, true, β₀, β, τ_f, τs))`

with `L` one fresh visible shared loan per member of a set `Ι` of lifetimes (in the dispatch, the
filtered index of a focused activation of `n`) and `v'_c` the current with covered visible shared
loans hidden (`Value.HidesCov_m453B`, covers at the current's index ENLARGED by `Ι`). The LLBCα leaf
subtyping is `Subtype.shrWrap_m117C` (Subtype-SharedLoan-Right per inserted loan) over
Subtype-ReservedLoan with `res' = false` whose current subtyping is the hides
(`Value.HidesCov_m453B.facts`) — at the actual loan set `Ω.loanSet` (the ids are fresh). The data:
a focused activation of `n` (the core `v_c.toBC ≤ e` at some index, the guard
`Forgettable ∅ false (&∅ mut (τ_p | e))`), the hidden current below its image, `v'_c.toBC ≤ e` at `∅`
— whence (D2) `v'_c.toBC ≤ τ_p` and `v'_c` forgettable inside (`BC.x2_slr_m507A`) —, the open
borrow `n` holds, the re-check of the written content and its crossing fact (both asked for every
stack `L` with the lifetimes of `Ι`). Proof-only; no rule or invariant is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **(D2) from a focused activation once the current is below the activation's image at `∅`**
    (round m507A; the guard part of `x2_demote_m458B`): `τ_c ≤ e` at `∅` and the activation guard
    `Forgettable ∅ false (&∅ mut (τ_p | e))` give `τ_c ≤ τ_p` at `∅` and `τ_c` forgettable inside. -/
theorem x2_slr_m507A (hD : D.WellFormed) {Γ : LftCtx} {τ_p τ_c e : Ty}
    (hs : Subtype D Δ Γ ∅ τ_c e) (hg : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))
    (hw : (Ty.mutBorrow none τ_p τ_c).WellFormed D Δ) :
    Subtype D Δ Γ ∅ τ_c τ_p ∧ Forgettable D Δ Γ ∅ true τ_c := by
  have hle : Subtype D Δ Γ ∅ (.mutBorrow none τ_p τ_c) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl .refl .refl (by
      have h0 : LftSet.filterLe Γ none ∅ = ∅ := rfl
      rw [h0]; exact hs)
  have hf : Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p τ_c) := .subtype hle hg
  exact Forgettable.mutBorrow_inv (β := none) hD hw hf

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The value index below the wraps is the index above with the lifetimes of `L` added. -/
theorem shrWrapIdx_eq_m507A : ∀ (L : List (LoanId × Option Lifetime)) (Α : BC.LftSet),
    shrWrapIdx_m117C L Α = Α ∪ (L.map Prod.snd).toFinset
  | [], Α => by simp [shrWrapIdx_m117C]
  | (ℓ, γ) :: L, Α => by
      rw [shrWrapIdx_m117C, shrWrapIdx_eq_m507A L]
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, List.map_cons, List.toFinset_cons]
      tauto

/- Round m531A (`reports/bc3-wA-m531.md`): the hides producer `of_slrW_m507A` of round m507A is
   superseded by the walk-side ACT-LIFT leaf (`Env.ExitWrapDRStepActC_m419I.of_actLift_m531A`,
   `Cleanup/WalkArbActLift531.lean`), which writes the same leaf shape from X2's data alone with a
   value-level guided erasure as content; the fourth leaf of `Value.ActLeaf_m452I` now carries the
   content interface `Value.LeafRel_m531A`, which a VGE gives. Deleted. -/

end BorrowCheck.LLBCA

end
