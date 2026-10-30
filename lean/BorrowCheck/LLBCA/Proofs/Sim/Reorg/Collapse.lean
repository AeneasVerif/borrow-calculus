/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.Collapse — `Reorg-CollapseLifetimes` of two lifetimes which
  are not hidden preserves the simulation invariant.

  The simulation of BC's `Reorg-CollapseLifetimes` (`Reorg/Step.lean`) first renames the hidden
  lifetimes among the two collapsed ones away (`Reorg-RenameHidden`), so the LLBCα collapse
  never identifies a hidden lifetime: the hidden lifetimes, and with them the hidden lists of
  the folded ADT values, are fixed by the collapse.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`Reorg-CollapseLifetimes` preserves the simulation invariant** when neither collapsed
    lifetime is hidden: `σ` collapses `α` onto `β` (`Γ ⊢ α = β`, `α` not frozen) and fixes every
    other lifetime, in particular every hidden lifetime. -/
theorem Env.SimInvariant.collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    {σ : Lifetime → Lifetime} {α β : Lifetime}
    (hmap : σ α = β) (heq : BC.LftEq Γ (some α) (some β)) (hfrozen : α ∉ Γ.frozen)
    (hfixed : ∀ α' ≠ α, σ α' = α') (hαh : α ∉ Γ.hidden) (hβh : β ∉ Γ.hidden)
    (hΓ' : LftCtx.IsSubst σ Γ Γ') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ' [] (Ω.substLifetimes σ) := by
  -- TODO(exadt-w3): the collapse counterpart of `Env.SimInvariant.substLifetimes`, whose
  -- injectivity is only used through: `BC.ExtSubtype.substLifetimes_ext` (all modes, needs an
  -- extended-subtyping collapse along `LftSubstCompat σ Γ` — `LftSubstCompat.of_collapse` —,
  -- of which only `BC.ExtSubtype.collapse_fnptr` exists), `pinnedView_substLifetimes`,
  -- `subtypeSequence.substLifetimes`, `relatedMutb.substLifetimes`,
  -- `Value.WellFormed.fnPtr_substLifetimes`, and, for `hidden_wf`, `hidden_constraints_valid`
  -- and `cyclic_sets_covered`, injectivity on the hidden lifetimes (here `σ` fixes them and
  -- maps no other lifetime to one).
  sorry

end BorrowCheck.LLBCA

end
