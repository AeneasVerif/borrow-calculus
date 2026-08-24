import BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RReduce

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.PinParametric — `laneIntegrate`.

  ⭐⭐ **THE PIN IS SWAPPABLE — machine-checked.**  Responding to the supervisor's
  retraction that `V := Block1Empty.blockView` is now *under test* (the mixed
  `both(base(specialized-loan), subst)` sliver may make `HevQuantN` false at the
  pin).

  ⭐ **Nothing structural depends on the pin.**  The entire sharpened route —
  block-2 discharge (`block2_served`, `V`-agnostic), the `GapHeadStructural` peels
  (`V`-agnostic), the `D Δ` crossing (`trans_of_serving_lemmas`, `V`-parametric) —
  is proved here **for an arbitrary viewing predicate `V`**.  The pin enters
  **only** at the final instantiation `V := blockView`, and **only** through the
  four residual obligations' own `V`-hypotheses.

  ⇒ ⭐⭐ **If the pin widens to some `V'`, the blast radius is exactly: re-state the
  four residual obligations against `V'` and re-instantiate `trans_of_sharpened_serving`
  at `V'`.  The spine — this theorem, the refinement chain's structure, the
  crossing, and every pin-independent module (`GateBlockRepair`,
  `GateBlockContraFix`, `Block2Seam`, `H4RRoute`) — is untouched.**

  Additive, `Scratch/` only.  No `sorry`, no `axiom`, no `native_decide`.
-/

namespace BorrowCheck.BC
namespace PinParametric

/-! ## §1 — THE `V`-PARAMETRIC SHARPENED HEADLINE -/

/-- ⭐⭐⭐ **THE SHARPENED ROUTE, FOR ANY `V`.**  Given, at an **arbitrary** viewing
    predicate `V`:
    * `h1` — block-1 emptiness at `V` (`¬ V s → Covered`);
    * `Hserve` — block 3 (`V`, gate, ≥2 ⇒ arm 15 ∨ 19);
    * `HR4` — block-4 residue (`V`, gate-free, no structural arm ⇒ Covered);
    * `HRI` — gated-difference residue (`V`, `GateDiff`, no structural arm ⇒ arm 17 ∨ 19),

    the full `Subtype.trans` follows.  Block 2 is discharged internally
    (`block2_served`, no `V`), and both block-4 obligations peel `GapHeadStructural`
    internally (no `V`).  ⭐ **The pin appears nowhere except the four hypotheses'
    own `V` — so any `V` works, and `V := blockView` is one instantiation.** -/
theorem trans_of_sharpened_serving
    (V : ∀ {D : DeclCtx} {Δ : TyVarCtx}, AdmittedState D Δ → Prop)
    (h1 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ), ¬ V s → s.Covered)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → ¬ s.GateBlockR → ¬ Block1Arm.GapHeadStructural s → s.Covered)
    (HRI : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        V s → s.GateDiff → ¬ Block1Arm.GapHeadStructural s →
        (composeForgetGateInv s.hD s.hwa s.hwb s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  trans_of_serving_lemmas (fun {_ _} => V)
    (fun {_ _} s => h1 s)
    (fun {_ _} s _ hg hs => GateBlockServe.block2_served s hg hs)
    (fun {_ _} s hv hg hns => GateBlockServe.covered_of_arm15_or_arm19 s (Hserve s hv hg hns))
    (fun {_ _} s hv hg =>
      h4_old_of_h4R_of_diff (fun s => V s)
        (fun s hv hR => by
          by_cases hstr : Block1Arm.GapHeadStructural s
          · exact Block1Arm.covered_of_gapHeadStructural s hstr
          · exact HR4 s hv hR hstr)
        (fun s hv hd => by
          by_cases hstr : Block1Arm.GapHeadStructural s
          · exact Block1Arm.covered_of_gapHeadStructural s hstr
          · rcases HRI s hv hd hstr with h17 | h19
            · exact s.covered_of_composeForgetGateInv_isSome h17
            · exact s.covered_of_composeLoanCancel_isSome h19)
        s hv hg)
    hD hwa h₀ h₁

/-! ## §2 — THE PIN AS ONE INSTANTIATION

`H4RReduce.trans_of_current_residual_peeled` is this theorem at `V := blockView`
(with block-1 emptiness routed through `HevQuantN`).  Recorded here so the
dependence is explicit: swap `blockView` for any `V'` and re-supply the four
obligations. -/

/-- ✅ **The pinned headline is a special case of the parametric one** — block-1
    emptiness at `blockView` comes from `HevQuantN` via
    `Block1Empty.covered_of_not_blockView_of_hevQuantN`. -/
theorem trans_of_current_residual_peeled_of_parametric
    (HQ : ∀ {D : DeclCtx} {Δ : TyVarCtx}, QuantProvider.HevQuantN D Δ)
    (Hserve : ∀ {D : DeclCtx} {Δ : TyVarCtx} (s : AdmittedState D Δ),
        Block1Empty.blockView s → s.GateBlock → ¬ s.IsSingle →
        (composeForgetGate s.hD s.hwa s.c s.w s.recur).isSome = true
        ∨ (composeLoanCancel s.hwa s.hwb s.c s.hr s.hf s.w s.recur).isSome = true)
    (HR4 : H4RReduce.H4RResidue) (HRI : GapInvConsReduce.GapInvConsResidue)
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b c : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : Subtype D Δ Γ a b) (h₁ : Subtype D Δ Γ b c) : Subtype D Δ Γ a c :=
  trans_of_sharpened_serving (fun {_ _} => Block1Empty.blockView)
    (fun s hnv => Block1Empty.covered_of_not_blockView_of_hevQuantN HQ s hnv)
    (fun s => Hserve s) (fun s => HR4 s) (fun s => HRI s) hD hwa h₀ h₁

end PinParametric
end BorrowCheck.BC

/-! ## §3 — GENERATED AUDIT — scope BY FILE PATH; wrapping control. -/

section Audit
#print axioms BorrowCheck.BC.PinParametric.trans_of_sharpened_serving
#print axioms BorrowCheck.BC.PinParametric.trans_of_current_residual_peeled_of_parametric
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
