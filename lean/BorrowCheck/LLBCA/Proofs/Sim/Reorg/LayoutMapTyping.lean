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

/-! ### Well-formedness of BC types along `L_φ` -/

/-- `L_φ` only renames free lifetimes, which the erasure forgets. -/
theorem BCValue.eraseFree_layoutMap (φ : Lifetime → Lifetime) :
    ∀ τ : BC.Value, (BCL φ τ).eraseFree = τ.eraseFree := by
  have hsub : ∀ τ : BC.Value, (τ.substLifetimes φ).eraseFree = τ.eraseFree := fun τ => by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.eraseFree_mapOptLifetimes _ τ
  intro τ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => simp only [BCValue.layoutMap]
  | tuple τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ⊢
      rw [ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | mutLoan α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | shrLoan α τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | box τ ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | bot τ _ =>
      have h := hsub τ
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at h ⊢
      rw [h]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihf ⊢
      rw [ihp, ihf]
  | adt T αs τs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs _ ihυ =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left fun τ _ => hsub τ
      · exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes,
        List.map_map] at ih ⊢
      rw [ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BCValue.layoutMap, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]

theorem BCValue.closed_layoutMap (φ : Lifetime → Lifetime) {τ : BC.Value} (hc : τ.Closed) :
    (BCL φ τ).Closed :=
  BC.Value.closed_of_eraseFree_eq (BCValue.eraseFree_layoutMap φ τ) hc

theorem BCValue.wellFormed_layoutMap (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    (φ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormed D Δ) :
    (BCL φ τ).WellFormed D Δ :=
  (h.toLayout.of_eraseFree hD (BCValue.eraseFree_layoutMap φ τ)).toWF

/-- **A layout step**: `τ` and `L_φ(τ)` are related both ways by extended subtyping in a
    context binding nothing, for a well-formed `τ` whose lifetimes are not forbidden. -/
theorem BCValue.extSubtype_layoutMap (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} (hX : Γ.exists = ∅) (Α : BC.LftSet) (m : BC.ExtSubtypeMode)
    (φ : Lifetime → Lifetime) {τ : BC.Value} (hw : τ.WellFormed D Δ) (hnf : Γ.NoForbidden τ) :
    BC.ExtSubtype D Δ Γ Α m τ (BCL φ τ) ∧ BC.ExtSubtype D Δ Γ Α m (BCL φ τ) τ := by
  have hw' := BCValue.wellFormed_layoutMap hD φ hw
  have hc := BC.Value.WellFormed.closed τ hw
  exact BC.ExtSubtype.of_layout hD (BCValue.layoutEquivalent_layoutMap hD τ φ hw.toL hc) hc
    (BC.Value.WellFormed.closed _ hw') hw.toL hw'.toL Α m hX hnf
    (by unfold BC.ExtLftCtx.NoForbidden; rw [BCValue.lifetimes_layoutMap]; exact hnf)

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
