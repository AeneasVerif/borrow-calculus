import BorrowCheck.BC.Proofs.Transitivity.Scratch.FallThrough

/-!
# §WIRE — ⭐⭐ THE CONSUMER END: the cover, wired to `Subtype.trans`

This module owns everything **above the gap** in the live route to the `sorry`
(`SubtypeTCompose.lean` `composeFuel`'s fall-through):

```
blocks_exhaustive → covered_of_blocks → coverageProviderN_of_blocks
        → [ THE GAP: four serving lemmas h1 h2 h3 h4 ] →
   coverageProviderN_of_blocks ⇒ GlobalCoverageProvider ⇒ Subtype.transOfComposeC ⇒ Subtype.trans
```

`FallThrough.coverageProviderN_of_blocks` (`:929`) had **zero consumers**: it produced a
`CoverageProviderN D Δ` at *fixed* `D Δ`, while `GlobalCoverageProvider` (`:491`) quantifies
over `D Δ`, and `Subtype.transOfComposeC` (`:514`) consumes the *global* form.  This module
crosses that quantifier and hands the three sibling lanes an exact, machine-checked target
signature for `h1 h2 h3 h4`.

⛔ **This module is UNREGISTERED** (not in `Scratch.lean`) — instrument-defect (9): an
unregistered module is never compiled and `lake build Scratch` reports green over it.  It is
verified with `lean-lsp-mcp` and an explicit `lake build …Scratch.WireToTrans`.

⭐ **Parametricity in the block predicate (laneGB defect).**  The block-shape-*dependent*
work is confined to a single term, `globalCoverage_of_serving`, whose body is one call to
`coverageProviderN_of_blocks`.  When `laneGB` lands the repaired cover
(`coverageProviderN_of_blocks'`, re-based on the covariant halves), swapping it is a
**one-line change to that one definition**.  Everything else here — the quantifier crossing,
the application of `transOfComposeC`, and the entire non-vacuity development — depends only on
`GlobalCoverageProvider` / `CoverageProviderN` and survives the swap untouched.
-/

namespace BorrowCheck.BC

/-! ## §WIRE.1 — the quantifier crossing, isolated

`coverageProviderN_of_blocks` is stated at fixed `D Δ`; `GlobalCoverageProvider` quantifies
over them.  The four serving lemmas are therefore taken with `D Δ` **implicitly universally
quantified** (`∀ {D Δ}, …`), and the crossing is a single `fun D Δ => …`.

⭐ **This is the ONE block-shape-dependent definition.**  Its body mentions `GateBlock` and
`IsSingle` only through `coverageProviderN_of_blocks`; a repaired cover changes only the head
of the call. -/
theorem globalCoverage_of_serving
    (V : ∀ {D : DeclCtx} {Δ : TyVarCtx}, AdmittedState D Δ → Prop)
    (h1 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ), ¬ V s → s.Covered)
    (h2 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateBlock → s.IsSingle → s.Covered)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → ¬ s.GateBlock → s.Covered) :
    GlobalCoverageProvider :=
  fun D Δ => coverageProviderN_of_blocks (@V D Δ) (@h1 D Δ) (@h2 D Δ) (@h3 D Δ) (@h4 D Δ)

/-! ## §WIRE.1b — ⭐ THE FULLY BLOCK-INVARIANT CORE

`GlobalCoverageProvider` is *definitionally* `∀ D Δ, CoverageProviderN D Δ`, so this is
`Subtype.transOfComposeC` under an explicit name.  ⭐ It mentions **no** block predicate, so it
is 100 % invariant under `laneGB`'s repair: whatever `CoverageProviderN`-builder the cover
route ends up producing (`coverageProviderN_of_blocks` today, `…_of_blocks'` after the repair),
this consumes it unchanged.  Everything on the critical wiring path except the single builder
`globalCoverage_of_serving` factors through this. -/
theorem Subtype.trans_of_coverageBuilder
    (build : ∀ (D : DeclCtx) (Δ : TyVarCtx), CoverageProviderN D Δ)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.transOfComposeC build hD hwa h₀ h₁

/-! ## §WIRE.2 — ⭐⭐ THE CONDITIONAL END-TO-END THEOREM

The whole point: after this lands, the endgame is literally *"supply `h1 h2 h3 h4`; apply
this"*.  Its conclusion is **the full statement of `Subtype.trans`** (identical to
`Subtype.transOfComposeC`'s, minus the coverage input).  ⛔ It discharges nothing on its own —
`h1 h2 h3 h4` are hypotheses, three of them open. -/
theorem trans_of_serving_lemmas
    (V : ∀ {D : DeclCtx} {Δ : TyVarCtx}, AdmittedState D Δ → Prop)
    (h1 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ), ¬ V s → s.Covered)
    (h2 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateBlock → s.IsSingle → s.Covered)
    (h3 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
    (h4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → ¬ s.GateBlock → s.Covered)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  Subtype.trans_of_coverageBuilder (globalCoverage_of_serving V h1 h2 h3 h4) hD hwa h₀ h₁

/-! ## §WIRE.3 — ⭐⭐ NON-VACUITY.  The hypothesis set is NOT jointly unsatisfiable.

The failure mode that killed the previous cut (`globalCoverageA`'s eight residual/state
binders were **provably jointly false**) must not recur.  Two machine-checked artefacts rule
it out.

### (a) The bundle is EXACTLY the coverage obligation — no extra strength, no hidden vacuity.

The four serving lemmas, for **any** viewing predicate `V`, are logically equivalent to
`∀ s, s.Covered`, which is `CoverageProviderN D Δ` (`coverageProviderN_iff_forall_covered`,
`:673`).  ⇒ the bundle is jointly satisfiable **iff** coverage holds.  Coverage is *open*, not
refuted (verified at source: `CoverageProviderN` / `GlobalCoverageProvider` carry no live
refutation; the old ones are retired obituaries in `QuantRecProbe.lean`).  Contrast
`globalCoverageA`, whose residuals carried a *theorem* asserting their joint falsity. -/
theorem serving_bundle_iff_coverage {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop) :
    ((∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → s.GateBlock → s.IsSingle → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → ¬ s.GateBlock → s.Covered))
    ↔ (∀ s : AdmittedState D Δ, s.Covered) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ s
    exact AdmittedState.covered_of_blocks V h1 h2 h3 h4 s
  · intro h
    exact ⟨fun s _ => h s, fun s _ _ _ => h s, fun s _ _ _ => h s, fun s _ _ => h s⟩

/-- The same fact restated against `CoverageProviderN` directly: the bundle is
    inter-derivable with the shipped coverage obligation.  ⭐ So the wiring introduces
    **nothing** beyond `CoverageProviderN` — it cannot be vacuous in any way `CoverageProviderN`
    is not, and `CoverageProviderN` is the honest domain-indexed target. -/
theorem serving_bundle_iff_coverageProviderN {D : DeclCtx} {Δ : TyVarCtx}
    (V : AdmittedState D Δ → Prop) :
    ((∀ s : AdmittedState D Δ, ¬ V s → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → s.GateBlock → s.IsSingle → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → s.GateBlock → ¬ s.IsSingle → s.Covered)
      ∧ (∀ s : AdmittedState D Δ, V s → ¬ s.GateBlock → s.Covered))
    ↔ CoverageProviderN D Δ := by
  rw [serving_bundle_iff_coverage V, coverageProviderN_iff_forall_covered]

/-! ### (b) A concrete `V` for which one serving lemma is **already provable**.

With the top view `V := fun _ => True`, block 1 (`¬ V s`) is empty, so `h1` is discharged
outright.  This exhibits a point of the hypothesis set that is inhabited *today*, and (with
(a)) that the remaining three are exactly coverage restricted to the gate blocks — open, not
contradictory. -/
theorem serving_h1_provable_topView {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ s : AdmittedState D Δ, ¬ (fun _ : AdmittedState D Δ => True) s → s.Covered :=
  fun _s h => absurd trivial h

/-- ⭐ Non-vacuity, packaged as an existence: there is a viewing predicate together with a
    proof of the block-1 serving lemma.  ⛔ This does **not** prove the other three (that is the
    sibling lanes' open work, and doing so here would close the whole problem); it certifies
    the set is inhabited at at least one coordinate under a natural `V`. -/
theorem serving_h1_satisfiable {D : DeclCtx} {Δ : TyVarCtx} :
    ∃ V : AdmittedState D Δ → Prop, ∀ s : AdmittedState D Δ, ¬ V s → s.Covered :=
  ⟨fun _ => True, serving_h1_provable_topView⟩

end BorrowCheck.BC
