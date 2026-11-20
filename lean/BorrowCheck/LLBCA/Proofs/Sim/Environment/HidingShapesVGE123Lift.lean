module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Real
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Wf
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActRealizedVGE269

@[expose] public section

/-! # VGE for ACT-LIFT: the relaxed content (round m123D)

Proof-only (`reports/bc3-wD-m123.md`). The content lift of ACT-LIFT (`Env.actLift_m121D`) is a
VGE of the reservation's content, guided by the activation guard
(`Value.vgeGuided_m123D`): `Value.ActLiftContentKept_m121D` holds as soon as VGE meets the
relaxed rider of the class step (`Value.VGERealRider_m123D`); every other clause (LLBCα subtyping at
the content index, view below the guard at `∅`, strict well-formedness, validity, LLBCα
forgettability at `∅`, unreserved loans, fold anchors, `openMbCount`, `rlTrueCount`) is proved.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Forgettability of a VGE result** (round m123D, proved): at `inside = true` the index is
    inert, so `Forgettable.of_toBC` at the VGE's own index applies. -/
theorem Value.VGE_m123D.forgettable (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (hwf : v.WellFormed D Δ Γ A) (hval : v.AllValidLifetimes Γ) (hHL : v.HiddenLive Γ)
    (hAD : v.AnchorsDead Γ) (hf : BC.Forgettable D Δ.toBC Γ ∅ true v'.toBC) :
    Forgettable D Δ Γ ∅ true v' :=
  (Forgettable.of_toBC hD (h.wf hD hwf hHL) (h.valid hval) rfl hf.change_alpha_inside
    (h.hiddenLive hHL) ((h.anchors Γ).1 hAD)).change_alpha_inside

/-- Proof-only (round m123D): **every VGE meets the relaxed rider of the class step**: every live
    mutable borrow of the result is one of the source at a corresponding path, with the same
    header, its content's typings at `∅` transported (any context, any type), and the folds
    hiding a chain above it kept; every variable node of the result is one of the source.
    Verdict: FALSE-as-stated (argued, not crated): it quantifies over EVERY VGE, and a VGE may
    unfold, below a live mutable borrow, a folded value whose field holds a visible shared loan
    subsumed at the content's index while leaving that field unchanged; the content's typing
    `T⟨αs, τs⟩ ≤ T⟨αs, τs⟩` at `∅` is then not transported (the unfolded view needs the loan
    subsumed at `∅`). Positions, headers, variable nodes and hiding folds ARE kept by every VGE
    (`Value.vgeRider_of_contentDown_m123D`). The row asks the weaker
    `Value.VGERealRider_m123D` instead. Round m126D: kernel-checked false for round m123D's
    constructor `unfold`, even in the VGE's own context (`Tests/M126DRiderCrateScratch.lean`);
    with round m126D's constructor (the unfolded view below the folded one at `∅` in the VGE's
    context) still false in a context lacking the field typings' constraints [A]. Superseded by
    the rider at F‴ₕ's contexts, which every VGE meets (`Value.VGE_m123D.riderK_m126D`). -/
def Value.VGERider_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (A : BC.LftSet) (v v' : Value), Value.VGE_m123D D Δ Γ A v v' →
    v.WellFormed D Δ Γ A → v.HiddenLive Γ → Value.MbFoldBackLe_m121D D Δ v v'

/-- Proof-only (round m123D): **SOME VGE realizing the guided erasure of a well-formed value
    meets the relaxed rider** — the one hypothesis left of the content lift of ACT-LIFT.
    `Value.vgeGuided_m123D` gives a VGE below the target at `∅`; what is asked in addition is the
    rider `Value.MbFoldBackLe_m121D`. Verdict: positions, headers, variable nodes and hiding folds
    are kept by every VGE [K, `Value.vgeRider_of_contentDown_m123D`]; the content typings at `∅`
    are transported in EVERY context when the realization performs no in-place unfold below a
    live mutable borrow (the view goes down: hides, stored views by `BC.SnapErasure.le`) —
    TRUE-argued there; with such an unfold the realization's view goes down in the STATE's
    context only (fields realized below the erased declared field types, `BC.SnapErasure.le`),
    while the rider asks every context: UNKNOWN. Expected repair: restrict the rider's contexts
    to those `Env.FksViewHidUnprot_m112D` reads (`(Env.hctx Γ Ω).killOpt (some a)`). Round m126D:
    done — the restricted form is the theorem `Value.vgeGuidedK_m126D`; this every-context form
    is no longer asked by anything. -/
def Value.VGERealRider_m123D (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : BC.LftCtx) (A : BC.LftSet) (v : Value) (t : BC.Ty), D.WellFormed →
    v.WellFormed D Δ Γ A → v.HiddenLive Γ → BC.Subtype D Δ.toBC Γ A v.toBC t →
    ∃ v', Value.VGE_m123D D Δ Γ A v v' ∧ BC.Subtype D Δ.toBC Γ ∅ v'.toBC t ∧
      Value.MbFoldBackLe_m121D D Δ v v'

/-- The rider for every VGE gives it for the realization. -/
theorem Value.VGERider_m123D.toReal {Δ : TyVarCtx} (h : Value.VGERider_m123D D Δ) :
    Value.VGERealRider_m123D D Δ := by
  intro Γ A v t hD hwf hHL hsub
  obtain ⟨v', hv, hle⟩ := Value.vgeGuided_m123D hD hwf hHL hsub
  exact ⟨v', hv, hle, h Γ A v v' hv hwf hHL⟩

/-- **The content lift of ACT-LIFT from VGE** (round m123D, proved up to the rider): the relaxed
    content is a VGE of the content realizing the guided erasure of its view toward the
    activation guard (at the content index `A`, to which the guard's index retargets). -/
theorem Value.actLiftContentKept_m123D {Δ : TyVarCtx} (hR : Value.VGERealRider_m123D D Δ) :
    Value.ActLiftContentKept_m121D D Δ := by
  intro Γ Α' A Λ v_c e hD _ hwf hval hsub hre hHL hAD
  obtain ⟨v', hv, hle, hrider⟩ := hR Γ A v_c e hD hwf hHL (hsub.retarget_alpha hre)
  have hsix := hv.sixLe
  exact ⟨v', v'.toBC, hv.subtype Λ, rfl, hv.wf hD hwf hHL, hv.valid hval, hle,
    fun hf => hv.forgettable hD hwf hval hHL hAD hf,
    ⟨hv.resKept, fun {Γa} => hv.anchors Γa, hsix.openMb.le, hsix.rlTrue.le,
      hrider.toK_m126D Γ⟩, hv.actRealized0_m269A⟩

/-- **The realization pass before a call, round m123D** (proved): `Env.callRealize_m121D` with
    the value-level content hypothesis discharged by VGE up to the rider. Hypotheses: `hR` —
    `Value.VGERealRider_m123D` (value-level; verdict there); `hO` — `Env.FoldOpenNA_m121D`
    (`hideNt`: `Env.HideNtUnc_m116C`; `botStruct`: `Env.BotStructUnc_m116C`, both kinds). -/
theorem Env.callRealize_m123D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hR : Value.VGERealRider_m123D D Δ)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenNA_m121D D Δ Γ Ω) :
    Env.CallRealizeECI_m119D D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ :=
  Env.callRealize_m121D (Value.actLiftContentKept_m123D hR) hO

/-- **The row `Env.SimKitOpen.callRealize_m106I` from the pass of round m123D** (round m123D,
    proved; superseded in round m126D by the hypothesis-free `Env.SimInvariant.callRealize_m106I`,
    `HidingShapesUE126Row.lean`, the row being deleted). Its hypothesis list: `hR` —
    `Value.VGERealRider_m123D` (value-level);
    `hO` — `Env.FoldOpenNA_m121D` (`hideNt`: `Env.HideNtUnc_m116C`; `botStruct`:
    `Env.BotStructUnc_m116C`, both kinds), asked at the EC states of the run related to the
    start. Supersedes `Env.SimInvariant.callRealize_of_m121D_m121D` (whose
    `Value.ActLiftContentKept_m121D` is now `Value.actLiftContentKept_m123D`). -/
theorem Env.SimInvariant.callRealize_of_m123D_m123D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hR : Value.VGERealRider_m123D D Δ)
    (hO : ∀ Ω₁, Env.SimInvariantEC_m68D D Δ Γ [] Ω₁ → Env.RealRel_m68D Ω Ω₁ →
      Env.FoldOpenNA_m121D D Δ Γ Ω₁)
    (h : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Env.LoansLanded D Γ Ω' ∧ Env.PromiseLandedInv D Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ Γ₀ : BC.LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ :=
  Env.SimInvariant.callRealize_of_m121D_m121D (Value.actLiftContentKept_m123D hR) hO h

end BorrowCheck.LLBCA

end
