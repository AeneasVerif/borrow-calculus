module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepFks

@[expose] public section

/-! # Every REAL step keeps the EC `sim_inv` (round m77B, assembly)

Proof-only (`reports/bc3-wB-m77.md`). The corrected replacement of round m72D's over-general
`Env.RealStepKeeps_m72D` (whose class `rewrite` has no side condition, `reports/bc3-wD-m75.md`
cp. 3 (A)):

* `Env.RealStepKeeps_m77B`: the obligation over round m75D's restricted classes
  `Env.RealStepClass_m75D`; `Env.realStepKeeps_of_fksViewAll_m77B` proves it from `fks_view_all` of
  the target of every step (the shape of the existing residue row `Env.SimKitOpen.fksVA`, read at the
  target), and `Env.RealStepKeeps_m77B.toM72D_of_rewrite` relates it to the m72 form.
* `Env.RealStepClass_m77B`: the same classes with `rewriteK` narrowed to `rewriteS` — the rewritten
  node keeps its children (the nested retarget and the nested unfold of round m75D:
  `Env.RealStepClass_m77B.ofNestedRetarget`, `.ofNestedUnfold`); `Env.RealStepKeepsS_m77B` holds
  modulo the single residue `Env.FksVAChanged_m77B` (`fks_view_all` for the live mutable borrows
  whose content's BC view the step changed: the ancestors of the rewritten node inside the folded
  field): `Env.realStepKeepsS_m77B`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **Every restricted step class keeps the EC `sim_inv`, given `fks_view_all` of the target**
    (all classes of `Env.RealStepClass_m75D` at once). -/
theorem Env.RealStepClass_m75D.keepsEC_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω')
    (hfva : Env.FksViewAll D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  cases h with
  | dr h =>
      obtain ⟨hr, hI', hrel, -⟩ := h.keepsEC_m77B hI hfva
      exact ⟨hr, hI', hrel⟩
  | dres h => exact h.keepsEC_m75D hI hfva
  | arl h => exact h.keepsEC_m75D hI hfva
  | wrapV h => exact Env.FoldWrapVStepM.keepsEC_m77B hI h hfva
  | wrapEC h => exact h.keepsEC_m77B hI hfva
  | rewriteK h hxr hanc hkept => exact h.keepsEC_m75D hI hxr hanc hkept hfva

/-- Proof-only (round m77B): **what each REAL step owes the pass, over the restricted classes**
    (`Env.RealStepClass_m75D`; the corrected `Env.RealStepKeeps_m72D`). -/
def Env.RealStepKeeps_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- **`Env.RealStepKeeps_m77B` from `fks_view_all` across every step** (hypothesis `hfva`: the
    shape of the existing residue row `Env.SimKitOpen.fksVA` at the target of a step). -/
theorem Env.realStepKeeps_of_fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hfva : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' →
      Env.FksViewAll D Δ Γ Ω') :
    Env.RealStepKeeps_m77B D Δ Γ :=
  fun Ω Ω' hI h => h.keepsEC_m77B hI (hfva Ω Ω' hI h)

/-- The m72 obligation is the m77 one plus the unrestricted rewrites. -/
theorem Env.RealStepKeeps_m77B.toM72D_of_rewrite {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : Env.RealStepKeeps_m77B D Δ Γ)
    (hrw : ∀ Ω Ω' N u, Env.SimInvariantEC_m68D D Δ Γ [] Ω →
      Env.FoldFieldRewrite D Δ Γ N u Ω Ω' →
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω') :
    Env.RealStepKeeps_m72D D Δ Γ := by
  intro Ω Ω' hI hs
  cases hs with
  | wrapEC h' => exact h Ω Ω' hI (.wrapEC h')
  | old h' =>
      cases h' with
      | wrapV h'' => exact h Ω Ω' hI (.wrapV h'')
      | old h'' =>
          cases h'' with
          | dr h₃ => exact h Ω Ω' hI (.dr h₃)
          | dres h₃ => exact h Ω Ω' hI (.dres h₃)
          | arl h₃ => exact h Ω Ω' hI (.arl h₃)
          | rewrite h₃ => exact hrw Ω Ω' _ _ hI h₃

/-! ## The classes with the rewrite keeping the children -/

/-- Proof-only (round m77B): **the REAL step classes with the restricted rewrite narrowed to one
    keeping the node's children** (no mutable borrow at the node, a folded node that hides
    something stays folded with the same hidden lifetimes). The producers in use, the nested
    retarget and the nested unfold of round m75D, are of this form
    (`Env.RealStepClass_m77B.ofNestedRetarget`, `.ofNestedUnfold`). -/
inductive Env.RealStepClass_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop
  | dr {Ω Ω' : Env} : Env.FoldDeadRightStep D Δ Γ Ω Ω' → Env.RealStepClass_m77B D Δ Γ Ω Ω'
  | dres {Ω Ω' : Env} : Env.FoldResFlipStep D Δ Γ Ω Ω' → Env.RealStepClass_m77B D Δ Γ Ω Ω'
  | arl {Ω Ω' : Env} : Env.FoldArlWrapStep D Δ Γ Ω Ω' → Env.RealStepClass_m77B D Δ Γ Ω Ω'
  | wrapV {Ω Ω' : Env} : Env.FoldWrapVStep₀ D Δ Γ Ω Ω' → Env.RealStepClass_m77B D Δ Γ Ω Ω'
  | wrapEC {Ω Ω' : Env} : Env.FoldWrapVStepEC_m72D (fun _ => True) D Δ Γ Ω Ω' →
      Env.RealStepClass_m77B D Δ Γ Ω Ω'
  | rewriteS {Ω Ω' : Env} {N u : Value} : Env.FoldFieldRewrite D Δ Γ N u Ω Ω' →
      (∀ {R : PathElems} {y : Value}, Read u R y →
        ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
          (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) →
      (∀ {Γa : BC.LftCtx},
        (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧
          (N.AnchorsContained Γa → u.AnchorsContained Γa)) →
      N.ResKept u →
      (∀ e, u.childAt e = N.childAt e) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
        ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', u = .adt T' n' false h' τs' vs' ηs ζ' φ') →
      Env.RealStepClass_m77B D Δ Γ Ω Ω'

/-- The narrowed classes are restricted classes. -/
theorem Env.RealStepClass_m77B.toM75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.RealStepClass_m77B D Δ Γ Ω Ω') : Env.RealStepClass_m75D D Δ Γ Ω Ω' := by
  cases h with
  | dr h => exact .dr h
  | dres h => exact .dres h
  | arl h => exact .arl h
  | wrapV h => exact .wrapV h
  | wrapEC h => exact .wrapEC h
  | rewriteS h hxr hanc hkept _ _ _ => exact .rewriteK h hxr hanc hkept

/-- **`fks_view_all` across every narrowed step, modulo `Env.FksVAChanged_m77B`.** -/
theorem Env.RealStepClass_m77B.fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  cases h with
  | dr h => exact h.fksViewAll_m77B hI hres
  | dres h => exact h.fksViewAll_m77B hI hres
  | arl h => exact h.fksViewAll_m77B hI hres
  | wrapV h => exact Env.FoldWrapVStepM.fksViewAll_m77B hI h hres
  | wrapEC h => exact h.fksViewAll_m77B hI hres
  | rewriteS h hxr hanc _ hch hnt hfold =>
      exact h.fksViewAll_same_m77B hI hxr hanc hch hnt hfold hres

/-- **Every narrowed REAL step keeps the EC `sim_inv`, modulo `Env.FksVAChanged_m77B`.** -/
theorem Env.RealStepClass_m77B.keepsEC_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  h.toM75D.keepsEC_m77B hI (h.fksViewAll_m77B hI hres)

/-- Proof-only (round m77B): **what each narrowed REAL step owes the pass**. -/
def Env.RealStepKeepsS_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m77B D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- **`Env.RealStepKeepsS_m77B` modulo the one named residue** `Env.FksVAChanged_m77B` (at every
    narrowed step from an EC state). -/
theorem Env.realStepKeepsS_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hres : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m77B D Δ Γ Ω Ω' →
      Env.FksVAChanged_m77B D Δ Γ Ω Ω') :
    Env.RealStepKeepsS_m77B D Δ Γ :=
  fun Ω Ω' hI h => h.keepsEC_m77B hI (hres Ω Ω' hI h)

/-- A composite narrowed REAL step keeps what a single one keeps. -/
theorem Env.RealStepKeepsS_m77B.transGen {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hkeep : Env.RealStepKeepsS_m77B D Δ Γ) {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m77B D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  induction h with
  | single hs => exact hkeep _ _ hI hs
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂⟩ := hkeep _ _ hI₁ hs
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂⟩

/-! ## The producers of the narrowed rewrite -/

/-- Two ADT values with the same fields have the same children. -/
theorem Value.childAt_sameFields_m77B {T T' : String} {n n' : Nat} {c c' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {ws : List Value} {ηs ηs' : List Lifetime}
    {ζ ζ' : Option Lifetime} {φ φ' : Bool} (e : PathElem) :
    (Value.adt T' n' c' h' τs' ws ηs' ζ' φ').childAt e = (Value.adt T n c h τs ws ηs ζ φ).childAt e := by
  cases e with
  | field f => rfl
  | var | deref | loan | cycle | bot | ifThenElse => rfl

/-- **The nested header retarget is a narrowed step** (`Env.realNestedRetargetL_m75D`'s
    `Env.FoldFieldRewrite`). -/
theorem Env.RealStepClass_m77B.ofNestedRetarget {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {T₂ : String} {n₂ : Nat} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {ζ₂ : Option Lifetime}
    {φ₂ : Bool}
    (h : Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂)
      (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) Ω Ω') :
    Env.RealStepClass_m77B D Δ Γ Ω Ω' :=
  .rewriteS h (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.childAt_sameFields_m77B (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by
      cases he
      exact .inr ⟨T₂, n₂, some (αs₂', θ₂), τs₂', ws, ζ₂, φ₂, rfl⟩)

/-- **The nested unfold is a narrowed step** (`Env.realNestedUnfold_m75D`'s
    `Env.FoldFieldRewrite`; the folded node hides nothing). -/
theorem Env.RealStepClass_m77B.ofNestedUnfold {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (h : Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂)
      (.adt T₂ n₂ true none τs₂' ws [] none false) Ω Ω') :
    Env.RealStepClass_m77B D Δ Γ Ω Ω' :=
  .rewriteS h (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.childAt_sameFields_m77B (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by
      cases he
      exact .inl rfl)

end BorrowCheck.LLBCA

end
