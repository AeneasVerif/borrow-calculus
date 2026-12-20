module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRewriteLow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepFks

@[expose] public section

/-! # F‴ₕ across the REAL step classes (round m119D, port G3)

Proof-only (`reports/bc3-wD-m119.md`; G3 of `reports/bc3-wD-m114.md`). Since round m114D the
conjunct of `Env.SimInvariant` is F‴ₕ (`Env.FksViewHidUnprot_m112D`), and so is the field of the EC
copy `Env.SimInvariantEC_m68D`. This file proves that every REAL step keeps it, **with no residue**
for the wrap and same-children classes:

* `Env.FksViewHidUnprot_m112D.rewrite_m119D`: F‴ₕ across a rewrite of a node of a named binding
  at a folded-spine position `π` that is not visible. A subject of the target is (i) the source's
  own borrow (other bindings, positions off `π`), (ii) a **strict ancestor** of the rewritten node
  (its content may have changed: round m77B's residue `Env.FksVAChanged_m77B`): it lies on the
  folded spine, so its position is pinnable (`Value.FoldedSpineAlong.blocker_ownHidden_m112D`;
  the only blockers on a folded spine are folds hiding the chain, which F‴ₕ exempts, and a
  constructed ADT hides nothing) and `hidden_pinned` (2) makes its initial lifetime protected:
  it is not a subject — the argument of `Env.FksVAChangedUnprot_m112D.of_pinnable`, used here
  directly; (iii) a borrow of the new node: by the value-level rider `Value.MbFoldBack_m119D` it
  is a borrow of the old node, same content, and the folds hiding a chain above it are kept.
* the rider for a wrap with one child (`Value.MbFoldBack_m119D.wrap`: DEAD-RIGHT-F, ARL-WRAP,
  WRAP-V-F, the `⊥` wrap, the materialization of a shared loan — round m109's rider R1: the
  inserted `.loan` step is a wrap with one child) and for a rewrite keeping the children
  (`Value.MbFoldBack_m119D.same`: D-RES, nested retarget, nested unfold);
* per class: `Env.FoldDeadRightStep.fksViewHid_m119D`, `Env.FoldArlWrapStep.fksViewHid_m119D`,
  `Env.FoldResFlipStep.fksViewHid_m119D`, `Env.FoldWrapVStepEC_m72D.fksViewHid_m119D`,
  `Env.FoldWrapVStepM.fksViewHid_m119D`, `Env.FoldFieldRewrite.fksViewHid_m119D`,
  `Env.FoldFieldRewriteAt_m109C.fksViewHid_m119D` (the two rewrites: given the rider).

Round m203A: `rewrite_m119D` and its three helpers moved, unchanged, to
`HidingShapesRewriteLow.lean` (importable by `Reorg/RetargetOne.lean`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/- `Value.FoldedSpineAlong.pinBlocks_fold_m112D`, `Value.FoldedSpineAlong.blocker_ownHidden_m112D`,
   `Value.InsideFoldedHidingIn.back_ext_m119D` and `Env.FksViewHidUnprot_m112D.rewrite_m119D` are in
   `Environment/HidingShapesRewriteLow.lean` (round m203A: moved, unchanged, below
   `Reorg/RetargetOne.lean`). -/

/-- **F‴ₕ across a rewrite of a node of a folded field** (the shape of every REAL step: a named
    current-frame binding, a folded spine `Q` to a fold, its field `k`, a loan spine `P`), from the
    EC `sim_inv` of the source: `Env.FksViewHidUnprot_m112D.rewrite_m119D` with the folded spine
    `Q ++ .field k :: P` (`Value.LoanSpineAlong.foldedSpine`). -/
theorem Env.FksViewHidUnprot_m112D.field_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {N u f' : Value} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (hi : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false αs τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i out) := by
  have hwf := hI.realState_m68D.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hsK : (Value.adt T n false αs τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: P) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
  have hp2 : Env.HiddenPinned2 Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
  have hp2V : Env.CurHiddenPinned2V Γ Ω := by
    simpa only [Env.consAnonList_nil] using hI.curHiddenPinned2V
  exact hsrc.rewrite_m119D hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem)) hi
    hget hH hA hsp (Value.not_visibleAlong_foldField_m77B hrK) hrAll hwAll hmb

/-! ## Per class -/

/-- **F‴ₕ across a rewrite of a folded field** (`Env.FoldFieldRewrite`), given the rider. -/
theorem Env.FoldFieldRewrite.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Value.MbFoldBack_m119D N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hi, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.FksViewHidUnprot_m112D.field_m119D hk hI hi hget hQ hrK hwK hP hrN hwP hhid hanc
    (hmb.toK_m126D _)

/-- **F‴ₕ across a rewrite at the actual loan set** (`Env.FoldFieldRewriteAt_m109C`, class
    `rewriteAt`), given the rider. -/
theorem Env.FoldFieldRewriteAt_m109C.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (hmb : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u) :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hi, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.FksViewHidUnprot_m112D.field_m119D hk hI hi hget hQ hrK hwK hP hrN hwP hhid hanc hmb

/-- **F‴ₕ across DEAD-RIGHT-F** (class `dr`; no residue): a wrap at `.bot`. -/
theorem Env.FoldDeadRightStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldDeadRightStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he))
  cases e with
  | bot => simp [Value.childAt, eq_comm]
  | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across ARL-WRAP** (class `arl`; no residue): a wrap at `.loan`. -/
theorem Env.FoldArlWrapStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ he => by cases he))
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across D-RES** (class `dres`; no residue): the children are kept. -/
theorem Env.FoldResFlipStep.fksViewHid_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω') :
    Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  refine h.fksViewHid_m119D hI hhid hanc
    (Value.MbFoldBack_m119D.same (fun e => ?_) (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he))
  cases e with
  | loan => rfl
  | var | deref | bot | cycle | field | ifThenElse => rfl

/-- **F‴ₕ across WRAP-V-F, EC form** (class `wrapEC`; no residue): a wrap at `.loan`. -/
theorem Env.FoldWrapVStepEC_m72D.fksViewHid_m119D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') : Env.FksViewHidUnprot_m112D D Δ Γ Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨-, -, -, -, -, -, hhid, hanc⟩ := h.reorg_m72D hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, hi,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  refine Env.FksViewHidUnprot_m112D.field_m119D hk hI hi hget hQ hrK hwK hP hrN hwP hhid hanc
    (Value.MbFoldBack_m119D.toK_m126D (Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => ?_)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)) _)
  cases e with
  | loan => simp [Value.childAt, eq_comm]
  | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt]

/-- **F‴ₕ across WRAP-V-F** (class `wrapV`; no residue). -/
theorem Env.FoldWrapVStepM.fksViewHid_m119D {Mb : Value → Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldWrapVStepM Mb D Δ Γ Ω Ω') : Env.FksViewHidUnprot_m112D D Δ Γ Ω' :=
  h.toEC_m72D.fksViewHid_m119D hI

/-! ## Variable payloads across a rewrite (round m119D, `hvar`) -/

/-- Proof-only (round m119D): **every variable node of `Ω'` is one of `Ω`** (same name and
    payload, at some position of some binding). -/
def Env.VarBack_m119D (Ω Ω' : Env) : Prop :=
  ∀ q ∈ Ω'.bindings, ∀ {P : PathElems} {name : String} {w : Value},
    Read q.2 P (.var name w) → ∃ q₀ ∈ Ω.bindings, ∃ P₀, Read q₀.2 P₀ (.var name w)

theorem Env.VarBack_m119D.refl (Ω : Env) : Env.VarBack_m119D Ω Ω :=
  by
    intro q hq P _ _ h
    exact ⟨q, hq, P, h⟩

theorem Env.VarBack_m119D.trans {Ω₁ Ω₂ Ω₃ : Env} (h₁ : Env.VarBack_m119D Ω₁ Ω₂)
    (h₂ : Env.VarBack_m119D Ω₂ Ω₃) : Env.VarBack_m119D Ω₁ Ω₃ := by
  intro q hq _ _ _ h
  obtain ⟨q₂, hq₂, P₂, h₂'⟩ := h₂ q hq h
  exact h₁ q₂ hq₂ (P := P₂) h₂'

/-- **The variable payloads stay frozen** in every base context in which those of the source
    are (the form of the hypothesis `hvar` of the realization row). -/
theorem Env.VarBack_m119D.frozen {Ω Ω' : Env} (h : Env.VarBack_m119D Ω Ω') (Γ₀ : BC.LftCtx)
    (hΩ : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ :=
  by
    intro q hq _ _ _ hr
    obtain ⟨q₀, hq₀, P₀, h₀⟩ := h q hq hr
    exact hΩ q₀ hq₀ (P := P₀) h₀

/-- A write strictly above a variable node enters it at `.var` (round m118's
    `Write.var_head`, restated here). -/
theorem Write.var_head_m119D {u n : Value} {e : PathElem} {S : PathElems} {name : String}
    {w : Value} (h : Write u (e :: S) n (.var name w)) : e = .var := by
  cases h with
  | var _ hP _ _ => injection hP
  | _ => simp_all

/-- Proof-only (round m119D): **the shape of a REAL step**: one binding updated by a write at a
    folded-spine position. -/
def Env.SpineRewrite_m119D (N u : Value) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (b : BC.Binder) (root out : Value) (π : PathElems),
    Ω.bindings[i]? = some (b, root) ∧ root.FoldedSpineAlong π ∧ Read root π N ∧
      Write root π u out ∧ Ω' = Ω.update i out

/-- A rewrite of a node of a folded field has the shape of a REAL step. -/
theorem Env.SpineRewrite_m119D.of_field {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false αs τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false αs τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f') :
    Env.SpineRewrite_m119D N u Ω (Ω.update i out) := by
  have hsK : (Value.adt T n false αs τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    show ∃ v, vs[k]? = some v ∧ v.FoldedSpineAlong P from
      ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  exact ⟨i, b, root, out, Q ++ .field k :: P, hget,
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hsK⟩,
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK, rfl⟩

theorem Env.FoldFieldRewrite.spine_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') : Env.SpineRewrite_m119D N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP

theorem Env.FoldFieldRewriteAt_m109C.spine_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω') :
    Env.SpineRewrite_m119D N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  exact Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP

/-- WRAP-V-F (EC form) has the shape of a REAL step, with the rider. -/
theorem Env.FoldWrapVStepEC_m72D.spine_m119D {Mb : Value → Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.FoldWrapVStepEC_m72D Mb D Δ Γ Ω Ω') :
    ∃ N u, Env.SpineRewrite_m119D N u Ω Ω' ∧ Value.MbFoldBack_m119D N u := by
  obtain ⟨i, π, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, -, -,
    hget, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨N, _, Env.SpineRewrite_m119D.of_field hk hget hQ hrK hwK hP hrN hwP,
    Value.MbFoldBack_m119D.vmlWrap_m119D⟩

/-- **The variable nodes across a REAL-shaped step** (no residue): a variable node of the new
    binding off the rewritten subtree is the old binding's (a write strictly below a variable
    node would enter it at `.var`, which no folded spine crosses); one of the new node is one of
    the old node (the rider). -/
theorem Env.VarBack_m119D.of_spine {N u : Value} {Ω Ω' : Env}
    (h : Env.SpineRewrite_m119D N u Ω Ω')
    (hmb : ∀ (R : PathElems) (name : String) (w : Value), Read u R (.var name w) →
      ∃ R', Read N R' (.var name w)) :
    Env.VarBack_m119D Ω Ω' := by
  obtain ⟨i, b, root, out, π, hget, hsp, hr, hW, rfl⟩ := h
  have hbind := Env.bindings_update Ω i out hget
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  intro q hq P name w hrd
  rw [hbind] at hq
  rcases List.mem_or_eq_of_mem_set hq with hq | rfl
  · exact ⟨q, hq, P, hrd⟩
  · have hrd' : Read out P (.var name w) := hrd
    by_cases hS : ∀ T, P ≠ π ++ T
    · obtain ⟨r, hrd0, hrel⟩ := hW.read_back_nonext hr hS hrd'
      rcases hrel with hrr | ⟨T, hπ, hwr, -⟩
      · subst hrr
        exact ⟨(b, root), hmem, P, hrd0⟩
      · exfalso
        cases T with
        | nil => exact hS [] (by simpa using hπ.symm)
        | cons e T' =>
            have he := Write.var_head_m119D hwr
            subst he
            exact hsp.var_bot_not_mem.1 (by rw [hπ]; simp)
    · push Not at hS
      obtain ⟨T, rfl⟩ := hS
      obtain ⟨m, hm, hmT⟩ := Read.split hrd'
      rw [Read.det hm hW.readback] at hmT
      obtain ⟨R', hR'⟩ := hmb T name w hmT
      exact ⟨(b, root), hmem, π ++ R', hr.append hR'⟩

end BorrowCheck.LLBCA

end
