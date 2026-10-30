/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.Collapse — `Reorg-CollapseLifetimes` of two lifetimes which
  are not hidden preserves the simulation invariant.

  The simulation of BC's `Reorg-CollapseLifetimes` (`Reorg/Step.lean`) first renames the hidden
  lifetimes among the two collapsed ones away (`Reorg-RenameHidden`), so the LLBCα collapse
  never identifies a hidden lifetime: the hidden lifetimes, and with them the hidden lists of
  the folded ADT values, are fixed by the collapse. The invariant is then carried by
  `Env.SimInvariant.substLifetimes_gen`; the pinned views by `Pin.collapse_sharedStrict`.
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
  /- `Env.SimInvariant.substLifetimes_gen` for the collapse: no lifetime is identified with a
     hidden one, since `α` and `β` are not hidden and `σ` fixes every other lifetime. -/
  refine Env.SimInvariant.substLifetimes_gen σ (Or.inr ⟨α, hfixed, hmap ▸ heq⟩) ?_
    (LftSubstCompat.of_collapse hmap heq hfixed) ?_ hΓ' hinv
  case refine_1 =>
    intro x y hy hxy
    have hyα : y ≠ α := fun he => hαh (he ▸ hy)
    rw [hfixed y hyα] at hxy
    by_cases hx : x = α
    case pos =>
      subst hx
      rw [hmap] at hxy
      exact absurd (hxy ▸ hy) hβh
    case neg =>
      rwa [hfixed x hx] at hxy
  case refine_2 =>
    intro a ha
    exact hfixed a (fun he => hfrozen (he ▸ ha))

end BorrowCheck.LLBCA

end
