module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapInvariant

@[expose] public section

/-! # Typing judgements along a layout map

The BC and LLBCα judgements stored by the simulation invariant, along `L_φ` in a fixed
lifetime context. Extended subtyping is not transported along `L_φ` in general (an ill-formed
constructor application under a `⊥` breaks it, `reports/exadt-par-w2.md`, Session 24); every
stored judgement is instead re-derived by adding layout steps (`ExtSubtype.of_layout`) in a
context binding nothing: by ExtSubtype-Trans for the sealed facts, at the ends of the chains
and pins, and by HasType-Tail for the positional typing, which keeps its type. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

/-- The well-formedness conjuncts of the simulation invariant along `L_φ`. -/
theorem Env.WellFormed.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormed D Δ Γ Ω) :
    Env.WellFormed D Δ Γ (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): every BC and LLBCα judgement stored by `Env.WellFormed` along `L_φ`, `Γ`
  -- fixed (`Value.WellFormed`, `HasType`, `SharedSubtypeVT.UpToSat`, `relatedMutb`, the
  -- sealed `ExtSubtype` facts of the reserved and cyclic pairs, `Compat`). The pairing,
  -- unicity and symbolic conjuncts transfer through `EnvRead.layoutMap(_inv)` and the
  -- inversion lemmas `Value.layoutMap_eq_*`. Sealed `ext(Γ)` facts: `τ` and `L_φ(τ)` are
  -- layout-equivalent for closed well-formed `τ` (as `Value.layoutEquivalent_mapOptLifetimes`,
  -- with `BCValue.layoutMap_openLft` / `BCValue.layoutMap_congr` for function pointers), so
  -- ExtSubtype-Trans with `ExtSubtype.of_layout` re-derives them; the LLBCα judgements need a
  -- congruence induction (the chains of HasType-Tail bind lifetimes, so not every BC premise
  -- is sealed). Avoid the proof cases of the rules under change (shared variance premise of
  -- ExtSubtype-Shared-Adt-Struct-View / Eval-Match-Adt, SharedSubtype-Lower,
  -- InstExists-Reveal).
  sorry

theorem Env.WellFormedAndLive.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ (Ω.layoutMap φ) :=
  { toWellFormed := h.toWellFormed.layoutMap φ hφ
    allLive := Env.AllValidLifetimes.layoutMap φ h.toWellFormed h.allLive }

theorem Env.AnonDroppable.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (h : Env.AnonDroppable D Δ Γ Ω) :
    Env.AnonDroppable D Δ Γ (Ω.layoutMap φ) := by
  -- TODO(exadt-w3): LLBCα forgettability (`Forgettable₀`, `ForgettableU`) along `L_φ`, `Γ`
  -- fixed: a congruence induction on `ForgettableU` (its BC premises are extended
  -- forgettability / subtyping, possibly in contexts binding lifetimes; Compat premises
  -- are shape-invariant).
  sorry

/-- **The simulation invariant ignores the lifetimes of the layout annotations**: renaming them
    (`L_φ`) in a fixed lifetime context keeps it. Layout annotations are not validated, are
    compared with each other only by equality (both renamed by `L_φ`), and with non-layout
    types only up to compatibility (`Compat`, which only depends on the shapes), except in
    ExtSubtype-Shared-Adt-Struct-View (`adt(T, α⃗, τ⃗) ≤ cons(T, 0, τ⃗, τ⃗_f)`). `φ` has finite
    support, so that fresh lifetimes of a derivation (ExtSubtype-FnPtr) can be re-picked outside
    it. -/
theorem Env.SimInvariant.layoutMap {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (φ : Lifetime → Lifetime) (hφ : ∃ S : Finset Lifetime, ∀ x ∉ S, φ x = x)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.SimInvariant D Δ Γ [] (Ω.layoutMap φ) :=
  hinv.layoutMap_of_core φ
    ⟨Env.WellFormedAndLive.layoutMap φ hφ hinv.core.wellFormedAndLive,
      Env.AnonDroppable.layoutMap φ hφ hinv.core.anonDroppable,
      Env.OuterFramesFrozen.layoutMap φ
        (fun p hp => (hinv.core.wellFormedAndLive.bindingsWf p
          (Env.mem_bindings_of_mem_outFrames hp)).unfoldedArgsFree
            hinv.core.wellFormedAndLive.declsWf)
        hinv.core.outerFrozen⟩

end BorrowCheck.LLBCA

end
