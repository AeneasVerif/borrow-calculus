module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepHid119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ToBCRewriteKeep375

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

Round m119D: with the EC field F‴ₕ, `Env.RealStepClass_m75D.fksViewHid_m119D` gives it at the
target of every step (no residue), hence `Env.realStepKeeps_m119D` and
`Env.realStepKeeps_m76D_m119D` (`HidingShapesIdx119Pass.lean`) are theorems, and
`Env.realStepKeepsS_m77B` has no hypothesis; `Env.RealStepClass_m75D.varBack_m119D`: every step
keeps the variable nodes (the realization row's `hvar`).

Round m375B (V1-R1): the class `toBCRewrite` (`Env.ToBCRewriteAt_m363I`, the in-content rewrite of
an activated node) in the three case splits, by `Env.ToBCRewriteAt_m363I.keepsEC`,
`.fksViewHid_m375B`, `.spine_m375B`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **Every restricted step class keeps the EC `sim_inv`, given `fks_view_all` of the target**
    (all classes of `Env.RealStepClass_m75D` at once). -/
theorem Env.RealStepClass_m75D.keepsEC_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  cases h with
  | dr h =>
      obtain ⟨hr, hI', hrel, -⟩ := h.keepsEC_m77B hI hfva
      exact ⟨hr, hI', hrel⟩
  | dres h => exact h.keepsEC_m75D hI hfva
  | arl h => exact h.keepsEC_m75D hI hfva
  | wrapV h => exact Env.FoldWrapVStepM.keepsEC_m77B hI h hfva
  | wrapEC h => exact h.keepsEC_m77B hI hfva
  | rewriteK h hxr hanc hkept _ => exact h.keepsEC_m75D hI hxr hanc hkept hfva
  | rewriteAt h hanc hkept hmb =>
      exact h.keepsEC hI hanc hkept
        (fun R ℓ α₀ a τ_p_0 τ_p w' hr => by
          obtain ⟨R', w, hR', -⟩ := hmb.1 R ℓ α₀ a τ_p_0 τ_p w' hr
          exact ⟨R', w, hR'⟩)
        hfva
  | toBCRewrite h hanc hkept hmb =>
      exact h.keepsEC hI hanc hkept
        (fun R ℓ α₀ a τ_p_0 τ_p w' hr => by
          obtain ⟨R', w, hR', -⟩ := hmb.1 R ℓ α₀ a τ_p_0 τ_p w' hr
          exact ⟨R', w, hR'⟩)
        hfva

/-- **F‴ₕ across every step of the restricted classes, with no residue** (round m119D): the
    wrap and same-children classes by their own shape, the two rewrite classes by the rider
    `Value.MbFoldBack_m119D` they carry. -/
theorem Env.RealStepClass_m75D.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  cases h with
  | dr h => exact h.fksViewHid_m119D hI
  | dres h => exact h.fksViewHid_m119D hI
  | arl h => exact h.fksViewHid_m119D hI
  | wrapV h => exact Env.FoldWrapVStepM.fksViewHid_m119D hI h
  | wrapEC h => exact h.fksViewHid_m119D hI
  | rewriteK h hxr hanc _ hmb =>
      obtain ⟨-, -, -, -, -, -, hhid, hanc'⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc
      exact h.fksViewHid_m119D hI hhid hanc' hmb
  | rewriteAt h hanc _ hmb =>
      obtain ⟨-, -, -, -, -, -, hhid, hanc'⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc
      exact h.fksViewHid_m119D hI hhid hanc' hmb
  | toBCRewrite h hanc _ hmb =>
      obtain ⟨-, -, -, -, -, -, hhid, hanc'⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc
      exact h.fksViewHid_m375B hI hhid hanc' hmb

/-- **Every step of the restricted classes keeps the variable payloads** (round m119D, the
    per-step content of the realization row's hypothesis `hvar`): every variable node of the
    target is one of the source. -/
theorem Env.RealStepClass_m75D.varBack_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.RealStepClass_m75D D Δ Γ Ω Ω') : Env.VarBack_m119D Ω Ω' := by
  cases h with
  | dr h =>
      obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
      exact Env.VarBack_m119D.of_spine h.spine_m119D (Value.MbFoldBack_m119D.dmbWrap_m119D).2
  | dres h =>
      obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
      exact Env.VarBack_m119D.of_spine h.spine_m119D (Value.MbFoldBack_m119D.resFlip_m119D).2
  | arl h =>
      obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
      exact Env.VarBack_m119D.of_spine h.spine_m119D (Value.MbFoldBack_m119D.arlWrap_m119D).2
  | wrapV h =>
      obtain ⟨N, u, hsp, hmb⟩ := (Env.FoldWrapVStepM.toEC_m72D h).spine_m119D
      exact Env.VarBack_m119D.of_spine hsp hmb.2
  | wrapEC h =>
      obtain ⟨N, u, hsp, hmb⟩ := h.spine_m119D
      exact Env.VarBack_m119D.of_spine hsp hmb.2
  | rewriteK h _ _ _ hmb => exact Env.VarBack_m119D.of_spine h.spine_m119D hmb.2
  | rewriteAt h _ _ hmb => exact Env.VarBack_m119D.of_spine h.spine_m119D hmb.2
  | toBCRewrite h _ _ hmb => exact Env.VarBack_m119D.of_spine h.spine_m375B hmb.2

/-- Proof-only (round m77B): **what each REAL step owes the pass, over the restricted classes**
    (`Env.RealStepClass_m75D`; the corrected `Env.RealStepKeeps_m72D`). -/
def Env.RealStepKeeps_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- **`Env.RealStepKeeps_m77B` holds** (round m119D, proved: every step of the restricted
    classes keeps the EC `sim_inv` and the relation, with no residue). -/
theorem Env.realStepKeeps_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} : Env.RealStepKeeps_m77B D Δ Γ :=
  fun Ω Ω' hI h => Env.RealStepClass_m75D.keepsEC_m77B (Ω := Ω) (Ω' := Ω') hI h
    (h.fksViewHid_m119D hI)

/-- **`Env.RealStepKeeps_m77B` from `fks_view_all` across every step** (hypothesis `hfva`: the
    shape of the existing residue row `Env.SimKitOpen.fksVA` at the target of a step). -/
theorem Env.realStepKeeps_of_fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hfva : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' →
      Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Env.RealStepKeeps_m77B D Δ Γ :=
  fun Ω Ω' hI h => h.keepsEC_m77B hI (hfva Ω Ω' hI h)

/-- The m72 obligation is the m77 one plus the unrestricted rewrites. Round m493B: the m72
    steps carry no R10.3 data, which the restricted classes ask (`hFF`; no caller). -/
theorem Env.RealStepKeeps_m77B.toM72D_of_rewrite {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (h : Env.RealStepKeeps_m77B D Δ Γ)
    (hrw : ∀ Ω Ω' N u, Env.SimInvariantEC_m68D D Δ Γ [] Ω →
      Env.FoldFieldRewrite D Δ Γ N u Ω Ω' →
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω')
    (hFF : ∀ Ω Ω', Env.RealStepClass_m72D D Δ Γ Ω Ω' →
      Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') :
    Env.RealStepKeeps_m72D D Δ Γ := by
  intro Ω Ω' hI hs
  have hF := hFF Ω Ω' hs
  cases hs with
  | wrapEC h' => exact h Ω Ω' hI (.wrapEC h' hF)
  | old h' =>
      cases h' with
      | wrapV h'' => exact h Ω Ω' hI (.wrapV h'' hF)
      | old h'' =>
          cases h'' with
          | dr h₃ => exact h Ω Ω' hI (.dr h₃ hF)
          | dres h₃ => exact h Ω Ω' hI (.dres h₃ hF)
          | arl h₃ => exact h Ω Ω' hI (.arl h₃ hF)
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
      /- round m119D: the new node is no variable node -/
      (∀ x w, u ≠ .var x w) →
      Env.RealStepClass_m77B D Δ Γ Ω Ω'

/-- The narrowed classes are restricted classes, given the step's R10.3 data under R10.3
    (round m493B: the restricted classes ask it, the narrowed ones do not carry it; no caller). -/
theorem Env.RealStepClass_m77B.toM75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hF : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') :
    Env.RealStepClass_m75D D Δ Γ Ω Ω' := by
  cases h with
  | dr h => exact .dr h hF
  | dres h => exact .dres h hF
  | arl h => exact .arl h hF
  | wrapV h => exact .wrapV h hF
  | wrapEC h => exact .wrapEC h hF
  | rewriteS h hxr hanc hkept hch hnt hfold hnv =>
      exact .rewriteK h hxr hanc hkept (Value.MbFoldBack_m119D.same hch hnt hfold hnv) hF

/-- **`fks_view_all` across every narrowed step, modulo `Env.FksVAChanged_m77B`**, from the
    source's `fks_view_all` (round m119D: an explicit hypothesis, no longer a field of the EC
    `sim_inv`). -/
theorem Env.RealStepClass_m77B.fksViewAll_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω')
    (hfva : Env.FksViewAll D Δ Γ Ω)
    (hres : Env.FksVAChanged_m77B D Δ Γ Ω Ω') : Env.FksViewAll D Δ Γ Ω' := by
  cases h with
  | dr h => exact h.fksViewAll_m77B hI hfva hres
  | dres h => exact h.fksViewAll_m77B hI hfva hres
  | arl h => exact h.fksViewAll_m77B hI hfva hres
  | wrapV h => exact Env.FoldWrapVStepM.fksViewAll_m77B hI h hfva hres
  | wrapEC h => exact h.fksViewAll_m77B hI hfva hres
  | rewriteS h hxr hanc _ hch hnt hfold _ =>
      exact h.fksViewAll_same_m77B hI hxr hanc hch hnt hfold hfva hres

/-- **F‴ₕ across every narrowed step, with no residue** (round m119D; the narrowed rewrite keeps
    the children, `Value.MbFoldBack_m119D.same`). -/
theorem Env.RealStepClass_m77B.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  cases h with
  | dr h => exact h.fksViewHid_m119D hI
  | dres h => exact h.fksViewHid_m119D hI
  | arl h => exact h.fksViewHid_m119D hI
  | wrapV h => exact Env.FoldWrapVStepM.fksViewHid_m119D hI h
  | wrapEC h => exact h.fksViewHid_m119D hI
  | rewriteS h hxr hanc _ hch hnt hfold hnv =>
      have hs := hI.realState_m68D
      obtain ⟨-, -, -, -, -, -, hhid, hanc'⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc
      exact h.fksViewHid_m119D hI hhid hanc' (Value.MbFoldBack_m119D.same hch hnt hfold hnv)

/-- **Every narrowed REAL step keeps the EC `sim_inv`** (round m119D: no residue; before, modulo
    `Env.FksVAChanged_m77B`). Round m493B: by cases on the narrowed class (the restricted classes
    now ask the step's R10.3 data, which the narrowed ones do not carry). -/
theorem Env.RealStepClass_m77B.keepsEC_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.RealStepClass_m77B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hfva := h.fksViewHid_m119D hI
  cases h with
  | dr h =>
      obtain ⟨hr, hI', hrel, -⟩ := h.keepsEC_m77B hI hfva
      exact ⟨hr, hI', hrel⟩
  | dres h => exact h.keepsEC_m75D hI hfva
  | arl h => exact h.keepsEC_m75D hI hfva
  | wrapV h => exact Env.FoldWrapVStepM.keepsEC_m77B hI h hfva
  | wrapEC h => exact h.keepsEC_m77B hI hfva
  | rewriteS h hxr hanc hkept _ _ _ _ => exact h.keepsEC_m75D hI hxr hanc hkept hfva

/-- Proof-only (round m77B): **what each narrowed REAL step owes the pass**. -/
def Env.RealStepKeepsS_m77B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m77B D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- **`Env.RealStepKeepsS_m77B` holds** (round m119D: proved, no residue; before, modulo
    `Env.FksVAChanged_m77B`). -/
theorem Env.realStepKeepsS_m77B {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RealStepKeepsS_m77B D Δ Γ :=
  fun Ω Ω' hI h => Env.RealStepClass_m77B.keepsEC_m77B (Ω := Ω) (Ω' := Ω') hI h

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
    (fun _ _ he => by cases he)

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
    (fun _ _ he => by cases he)

end BorrowCheck.LLBCA

end
