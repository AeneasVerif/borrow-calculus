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
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ExtSubstCompat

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
  -- TODO(exadt-w3): the pinned views (`pin` conjuncts of the DMB, CMB and ITE clauses of
  -- `well_formed`) are carried by aliases (91d1d0b1, proposal P1): rename the collapsed
  -- lifetime to a fresh alias of the other one along the whole chain, weaken into the
  -- collapsed context (`mono_gen`, shared-strict), and reconnect the endpoints by
  -- `ExtSubtype.of_mapOpt_equiv` (plan in `reports/exadt-par-w2.md`, Session 41; not yet
  -- written; `Pin.mono_sharedStrict` still needs pairwise distinct aliases). The other parts
  -- are the collapse counterpart of
  -- `Env.SimInvariant.substLifetimes` with `Function.Injective σ` replaced by the collapse
  -- data. Extended subtyping in every mode is `BC.ExtSubtype.substCompat_ext` and
  -- `BC.ExtForgettable.substCompat_ext` (`ExtSubstCompat.lean`, cofinite by `hfixed`). Still
  -- to transport: `Value.WellFormed.fnPtr_substLifetimes`, `has_type` and LLBCα
  -- forgettability (TODO for the injective case too), and the shared views. For
  -- `hidden_wf` and `hidden_constraints_valid`, `σ` fixes the hidden lifetimes and maps no
  -- other lifetime onto one. For `cyclic_sets_covered`, both members of a cyclic pair store
  -- the same `Α_c`/`β₀` by `Env.ClosedCycles` and the uniqueness of the cyclic borrow
  -- identifiers.
  sorry

end BorrowCheck.LLBCA

end
