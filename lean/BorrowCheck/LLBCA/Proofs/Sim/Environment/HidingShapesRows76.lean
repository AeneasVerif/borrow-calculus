module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip

@[expose] public section

/-! # The rows and the pass over the restricted step classes (round m76D, F0)

Proof-only (`reports/bc3-wD-m76.md`). Round m75D found that the preservation obligation
`Env.RealStepKeeps_m72D` is unprovable as stated: its class `rewrite` takes every
`Env.FoldFieldRewrite`, with no side condition. Here the pass is restated over the restricted
classes `Env.RealStepClass_m75D` (the rewrite carries the side conditions of
`Env.FoldFieldRewrite.reorg` and `Value.ResKept`):

* `Env.RealStepKeeps_m76D` (the preservation obligation over the restricted classes; implied by
  round m72D's), `Env.RealCover_m76D`, `Env.hiddenPhase_of_cover_m76D`;
* **neutral steps** `Env.NeutralStep_m76D` (a restricted rewrite keeping the three components of
  `Env.realLt3_m72D`) and the **composite row** `Env.RowAt_m76D`: a chain of neutral steps, then a
  row of round m72D (`Env.RowAt_m73D`); `Env.RowAt_m76D.step` (proved: a composite REAL step
  over the restricted classes lowering the measure). The row `ta` of `Env.DropRow_m70D` now
  carries the same side conditions (it had no producer), so every row of round m72D is a step
  over the restricted classes (`Env.DropRow_m72D.step_m76D`);
* **the innermost drop**: `Value.NoDropBelow_m76D` (every folded node strictly below the drop's
  field on the subject's path has its on-path declared field type reflecting the subject),
  `Value.FoldDropIn_m76D`, `SpineTo_m62D.seesOrDropIn_m76D`, `Env.unrealized_innerDrop_m76D`;
* the selection `Env.DropSelect_m76D` (on innermost drops, rows `Env.RowAt_m76D`), and the
  hidden phase from the open fields of round m74D carried over
  (`Env.DropOpenR_m76D`, `Env.dropSelect_of_openR_m76D`, `Env.hiddenPhase_of_openR_m76D`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The pass over the restricted classes -/

/-- Proof-only (round m76D): **what each restricted REAL step class owes the pass** (the
    `Reorg`, the EC `sim_inv` and the relation). Round m119D: **a theorem**,
    `Env.realStepKeeps_m76D_m119D` (`HidingShapesIdx119Pass.lean`; the EC field is F‴ₕ and every
    class keeps it with no residue). -/
def Env.RealStepKeeps_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' →
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω'

/-- A composite restricted step keeps what a single one keeps. -/
theorem Env.RealStepKeeps_m76D.transGen {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ) {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  induction h with
  | single hs => exact hkeep _ _ hI hs
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂⟩ := hkeep _ _ hI₁ hs
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂⟩

/-- Proof-only (round m76D): **the coverage obligation over the restricted classes**. -/
def Env.RealCover_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.HiddenRealized_m65D D Ω →
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ lt Ω' Ω

/-- **The hidden phase of REAL from the coverage over the restricted classes** (proved). -/
theorem Env.hiddenPhase_of_cover_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (lt : Env → Env → Prop) (hlt : WellFounded lt)
    (hcov : Env.RealCover_m76D D Δ Γ lt Ω₀) (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) lt hlt
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hl⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep.transGen hst hI.1
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hl⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-! ## Neutral steps -/

/-- Proof-only (round m76D): **a neutral step**: a restricted rewrite of a node of a
    current-frame folded field (class `rewriteK` of `Env.RealStepClass_m75D`) keeping the three
    components of the measure `Env.realLt3_m72D`. The nested-fold retarget and the in-place unfold
    of a structure (`Env.realNestedRetargetL_m75D`, `Env.realNestedUnfold_m75D`) keep the fields,
    hence the counts. Round m493B: with its R10.3 data under R10.3 (`Env.StepFF_m490B`). -/
def Env.NeutralStep_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (N u : Value), Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧
    (∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) ∧
    (∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) ∧
    N.ResKept u ∧ Value.MbFoldBack_m119D N u ∧
    Ω'.openMbCount = Ω.openMbCount ∧ Ω'.rlTrueCount = Ω.rlTrueCount ∧
    Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')

/-- A neutral step is a restricted step. -/
theorem Env.NeutralStep_m76D.toClass {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.NeutralStep_m76D D Δ Γ Ω Ω') : Env.RealStepClass_m75D D Δ Γ Ω Ω' := by
  obtain ⟨N, u, hfr, hxr, hanc, hk, hmb, -, -, -, hF⟩ := h
  exact .rewriteK hfr hxr hanc hk hmb hF

/-- **A chain of neutral steps** keeps `Env.RealState_m68D` and the three counts, and is empty or
    a composite restricted step. -/
theorem Env.neutralChain_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Relation.ReflTransGen (Env.NeutralStep_m76D D Δ Γ) Ω Ω₁) :
    Env.RealState_m68D D Δ Γ Ω₁ ∧
      (Ω₁ = Ω ∨ Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω₁) ∧
      Ω₁.openMbCount = Ω.openMbCount ∧ Ω₁.rlTrueCount = Ω.rlTrueCount ∧
      Env.openNodes_m72D Ω₁ = Env.openNodes_m72D Ω := by
  induction h with
  | refl => exact ⟨hs, .inl rfl, rfl, rfl, rfl⟩
  | tail _ hst ih =>
      obtain ⟨hs₁, hor, h1, h2, h3⟩ := ih
      have hcl := hst.toClass
      obtain ⟨-, -, -, -, -, -, -, e1, e2, e3, -⟩ := hst
      refine ⟨(hcl.realStep hs₁).2.1, ?_, e1.trans h1, e2.trans h2, e3.trans h3⟩
      rcases hor with rfl | htg
      · exact .inr (.single hcl)
      · exact .inr (.tail htg hcl)

/-! ## Round m72D's rows as steps over the restricted classes -/

/-- **Round m70D's rows (at `μ₂ = rlTrueCount`) give a composite restricted step lowering
    `Env.realLt3_m72D`** (proved; the row `ta` uses its side conditions). -/
theorem Env.DropRow_m70D.step_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DropRow_m70D D Δ Γ Env.rlTrueCount Ω i) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLt3_m72D Ω' Ω := by
  classical
  rcases h with ⟨N, hN⟩ | ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hk', hget, hQ,
      hrK, hP, hT, hdr, hdrF⟩ |
      ⟨N, u, Ω₁, hfr, -, hs₁, -, heq, hxr, hanc, hkept, hmb, hF, N', hN'⟩ |
      ⟨Ω', hst, hlt, hF⟩ | ⟨Ω', hst, hlt, hF⟩
  · obtain ⟨Ω', hst, hF, -, -, -, hlt, -⟩ := hN.step hs hcur
    exact ⟨Ω', .single (.dr hst hF), Env.realLt3_m72D.of_openMb hlt⟩
  · by_cases hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω
    · obtain ⟨Ω', hst, hF⟩ := hdrF hff
      obtain ⟨-, -, -, hlt⟩ := hst.realStep_m68D hs
      exact ⟨Ω', .single (.dr hst fun _ => hF), Env.realLt3_m72D.of_openMb hlt⟩
    · obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_deadRightAlong hs.1 hs.2.1 hget hQ hrK hk hP
        hT hk' hdr
      have hst := hat.toStep hcur
      obtain ⟨-, -, -, hlt⟩ := hst.realStep_m68D hs
      exact ⟨_, .single (.dr hst fun h => absurd h hff), Env.realLt3_m72D.of_openMb hlt⟩
  · have hcnt := hfr.openMbCount_eq_m70D heq
    have hcur₁ : i < Ω₁.curFrame.bindings.length := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, rfl⟩ := hfr
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    obtain ⟨Ω₂, hst, hF₂, -, -, -, hlt, -⟩ := hN'.step hs₁ hcur₁
    exact ⟨Ω₂, .tail (.single (.rewriteK hfr hxr hanc hkept hmb hF)) (.dr hst hF₂),
      Env.realLt3_m72D.of_openMb (by omega)⟩
  · exact ⟨Ω', .single (.dres hst hF), hlt.toLt3_m72D⟩
  · exact ⟨Ω', .single (.arl hst hF), hlt.toLt3_m72D⟩

/-- **Every row of round m72D gives a composite restricted step lowering the measure**
    (proved). -/
theorem Env.DropRow_m72D.step_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DropRow_m72D D Δ Γ Ω i) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLt3_m72D Ω' Ω := by
  rcases h with h | ⟨Ω', hst, hF⟩ | ⟨Ω', j, π, hst, hop, hF⟩ | ⟨Ω', j, π, hst, hop, hF⟩
  · exact h.step_m76D hs hcur
  · obtain ⟨j, π, hat⟩ := hst
    exact ⟨Ω', .single (.wrapEC ⟨j, π, hat.mono fun _ _ => trivial⟩ hF),
      Env.realLt3_m72D.of_openMb (Env.FoldWrapVStepEC_m72D.openMbCount_lt_m72D ⟨j, π, hat⟩)⟩
  · exact ⟨Ω', .single (.wrapEC ⟨j, π, hst⟩ hF), hst.realLt3_m72D hop⟩
  · exact ⟨Ω', .single (.arl hst.toStep hF), hst.realLt3_m72D hop⟩

/-! ## The composite row -/

/-- Proof-only (round m76D): **a composite row**: a chain of neutral steps (`Env.NeutralStep_m76D`)
    to a state with a row of round m72D at some current-frame binding (`Env.RowAt_m73D`). The
    first halves of the nested-fold rows (crate TA's retarget, the round trip's retarget, the
    Adt-Struct unfold) are neutral steps; round m70D's row `ta` is the case of one neutral step
    followed by a DEAD-RIGHT-F instance. -/
def Env.RowAt_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ Ω₁, Relation.ReflTransGen (Env.NeutralStep_m76D D Δ Γ) Ω Ω₁ ∧ Env.RowAt_m73D D Δ Γ Ω₁

/-- A row is a composite row (empty chain). -/
theorem Env.RowAt_m73D.toM76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAt_m73D D Δ Γ Ω) : Env.RowAt_m76D D Δ Γ Ω :=
  ⟨Ω, .refl, h⟩

/-- A neutral step before a composite row gives a composite row. -/
theorem Env.RowAt_m76D.head {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hst : Env.NeutralStep_m76D D Δ Γ Ω Ω₁) (h : Env.RowAt_m76D D Δ Γ Ω₁) :
    Env.RowAt_m76D D Δ Γ Ω := by
  obtain ⟨Ω₂, hch, hrow⟩ := h
  exact ⟨Ω₂, .head hst hch, hrow⟩

/-- **Every composite row gives a composite restricted step lowering the measure** (proved: the
    neutral chain keeps the three counts, the row lowers them). -/
theorem Env.RowAt_m76D.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RowAt_m76D D Δ Γ Ω) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLt3_m72D Ω' Ω := by
  obtain ⟨Ω₁, hch, j, hj, hrow⟩ := h
  obtain ⟨hs₁, hor, h1, h2, h3⟩ := Env.neutralChain_m76D hs hch
  obtain ⟨Ω', hst, hlt⟩ := hrow.step_m76D hs₁ hj
  refine ⟨Ω', ?_, ?_⟩
  · rcases hor with rfl | htg
    · exact hst
    · exact htg.trans hst
  · rw [Env.realLt3_m72D.iff] at hlt ⊢
    rw [h1, h2, h3] at hlt
    exact hlt

/-! ## The innermost drop -/

/-- Proof-only (round m76D): **no fold drop below**: along the spine path `R` of `v` to the
    landing node `u`, every folded ADT node (read at a prefix `Q₁`, the path going on into its
    field `j`, rest `R₂` with type path `π₂`) has its declared field type `j` reflecting the
    subject's lifetime `a` along `π₂` in some walk context above `Γw`. -/
def Value.NoDropBelow_m76D (D : BC.DeclCtx) (Γw : BC.LftCtx) (v : Value) (R : PathElems)
    (u : Value) (a : Lifetime) : Prop :=
  ∀ (Q₁ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (j : Nat) (w : Value)
    (R₂ : PathElems) (π₂ : List HStep_m61D) (T_d : BC.TypeDecl)
    (hj : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    R = Q₁ ++ .field j :: R₂ → Read v Q₁ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
    vs[j]? = some w → SpineTo_m62D w R₂ π₂ u → D.HasTypeDecl T T_d →
    ∃ Γ', BC.Ctx.Le Γw Γ' ∧
      Sees_m61D D Γ' (T_d.fieldTypesExists n αs τs (ηs.map some))[j] π₂ (some a)

/-- At the end of the path there is no folded node below. -/
theorem Value.NoDropBelow_m76D.nil {Γw : BC.LftCtx} {u : Value} {a : Lifetime} :
    Value.NoDropBelow_m76D D Γw u [] u a := by
  intro Q₁ T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj hR
  exact absurd hR (by simp)

/-- A larger walk context can be lowered. -/
theorem Value.NoDropBelow_m76D.weak {Γw Γw' : BC.LftCtx} {v u : Value} {R : PathElems}
    {a : Lifetime} (h : Value.NoDropBelow_m76D D Γw' v R u a) (hle : BC.Ctx.Le Γw Γw') :
    Value.NoDropBelow_m76D D Γw v R u a := by
  intro Q₁ T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj hR hr hw hsp hT
  obtain ⟨Γ', hle', hse⟩ := h Q₁ T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj hR hr hw hsp hT
  exact ⟨Γ', hle.trans hle', hse⟩

/-- **No drop below moves to the parent** through the step `e` (child `c`, walk context `Γc`
    above `Γw`), given the parent's own case (`hroot`: the parent is the folded node). -/
theorem Value.NoDropBelow_m76D.cons {Γw Γc : BC.LftCtx} {v c u : Value} {e : PathElem}
    {R : PathElems} {a : Lifetime} (h : Value.NoDropBelow_m76D D Γc c R u a)
    (hc : v.childAt e = some c) (hle : BC.Ctx.Le Γw Γc)
    (hroot : ∀ (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (j : Nat) (w : Value)
      (R₂ : PathElems) (π₂ : List HStep_m61D) (T_d : BC.TypeDecl)
      (hj : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ = v → e :: R = .field j :: R₂ →
      vs[j]? = some w → SpineTo_m62D w R₂ π₂ u → D.HasTypeDecl T T_d →
      ∃ Γ', BC.Ctx.Le Γw Γ' ∧
        Sees_m61D D Γ' (T_d.fieldTypesExists n αs τs (ηs.map some))[j] π₂ (some a)) :
    Value.NoDropBelow_m76D D Γw v (e :: R) u a := by
  intro Q₁ T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj hR hr hw hsp hT
  cases Q₁ with
  | nil =>
      exact hroot T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj (Read.det hr (.base rfl rfl))
        (by simpa using hR) hw hsp hT
  | cons e' Q₁ =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      obtain ⟨Γ', hle', hse⟩ := h Q₁ T n αs θ₀ τs vs ηs φ j w R₂ π₂ T_d hj rfl hrc hw hsp hT
      exact ⟨Γ', hle.trans hle', hse⟩

/-- **Spine paths are deterministic** in their type path. -/
theorem SpineTo_m62D.det_m76D {v u u' : Value} {R : PathElems} {π π' : List HStep_m61D}
    (h : SpineTo_m62D v R π u) (h' : SpineTo_m62D v R π' u') : π = π' := by
  induction h generalizing π' u' with
  | nil =>
      cases h'
      rfl
  | box _ ih =>
      cases h' with
      | box h'' => rw [ih h'']
  | mutBorrow _ ih =>
      cases h' with
      | mutBorrow h'' => rw [ih h'']
  | tuple hget _ ih =>
      cases h' with
      | tuple hget' h'' =>
          rw [hget] at hget'
          cases hget'
          rw [ih h'']
  | adt hget _ ih =>
      cases h' with
      | adt hget' h'' =>
          rw [hget] at hget'
          cases hget'
          rw [ih h'']
  | variants hget _ ih =>
      cases h' with
      | variants hget' h'' =>
          rw [hget] at hget'
          cases hget'
          rw [ih h'']
  | fakeMutLoan _ ih =>
      cases h' with
      | fakeMutLoan h'' => exact ih h''
  | shrLoan _ ih =>
      cases h' with
      | shrLoan h'' => exact ih h''
  | resLoan _ ih =>
      cases h' with
      | resLoan h'' => rw [ih h'']
  | ite _ ih =>
      cases h' with
      | ite h'' => rw [ih h'']

/-- Proof-only (round m76D): **an innermost fold drop**: a fold drop (`Value.FoldDrop_m70D`, same
    data) whose field has no fold drop below (`Value.NoDropBelow_m76D` in the drop's walk
    context). -/
def Value.FoldDropIn_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (R : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (R' : PathElems) (π' : List HStep_m61D) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (Γk : BC.LftCtx)
    (Α' : BC.LftSet),
    R = Q₀ ++ .field k :: R' ∧
    Read v Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    SpineTo_m62D vs[k] R' π' u ∧ D.HasTypeDecl T T_d ∧
    BC.Ctx.Le Γ Γk ∧ BC.Ctx.Le Γw Γk ∧
    BC.Subtype D Δ.toBC Γ Α' vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
    Sees_m61D D Γk vs[k].toBC π' (some a) ∧
    ¬ Sees_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a) ∧
    HidAt_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' ∧
    Value.NoDropBelow_m76D D Γk vs[k] R' u a

/-- An innermost fold drop is a fold drop. -/
theorem Value.FoldDropIn_m76D.toFoldDrop {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (h : Value.FoldDropIn_m76D D Δ Γ Γw v R u a) :
    Value.FoldDrop_m70D D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh, -⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩

/-- An innermost fold drop below a child is one below the parent. -/
theorem Value.FoldDropIn_m76D.cons {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {e : PathElem} {R : PathElems} {a : Lifetime} (hc : v.childAt e = some w)
    (h : Value.FoldDropIn_m76D D Δ Γ Γw w R u a) :
    Value.FoldDropIn_m76D D Δ Γ Γw v (e :: R) u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh, hnb⟩ := h
  exact ⟨e :: Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', by simp [hR],
    Read.cons_iff.mpr ⟨w, hc, hr⟩, hsp, hT, hΓ, hΓw, hty, hs, hns, hh, hnb⟩

/-- An innermost fold drop found from a weakened walk context is one from the original. -/
theorem Value.FoldDropIn_m76D.weak {Δ : TyVarCtx} {Γ Γw Γw' : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (hle : BC.Ctx.Le Γw Γw')
    (h : Value.FoldDropIn_m76D D Δ Γ Γw' v R u a) : Value.FoldDropIn_m76D D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh, hnb⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hle.trans hΓw, hty, hs, hns, hh, hnb⟩

/-- **The selection returns the innermost drop** (proved; round m70D's
    `SpineTo_m62D.seesOrDrop_m70D` with the absence of drops below recorded). Along a spine path,
    either the view reflects the subject and no folded node on the path drops it, or there is an
    innermost fold drop: the selection checks the folds below a field before the field's own
    fold, so at the drop every deeper folded node's declared field type reflects the subject (in
    the walk context the selection used there). -/
theorem SpineTo_m62D.seesOrDropIn_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) {a : Lifetime} (hn : u.LandNode_m62D a) :
    ∀ {Α : BC.LftSet} {ad : Bool} {Γw : BC.LftCtx}, v.WellFormed D Δ Γ Α ad → v.AnchorsHidden →
      BC.Ctx.Le Γ Γw →
        (Sees_m61D D Γw v.toBC π (some a) ∧ Value.NoDropBelow_m76D D Γw v R u a) ∨
          Value.FoldDropIn_m76D D Δ Γ Γw v R u a := by
  induction h with
  | nil =>
      rintro Α ad Γw hwf - hΓ
      exact .inl ⟨Value.sees_landNode_m62D hwf hn hΓ, Value.NoDropBelow_m76D.nil⟩
  | @box w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      rcases ih hn hwf hah hΓ with ⟨⟨Γe, τe, hw, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .box hw, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt]) hdrop)
  | @mutBorrow ℓ α₀ α τp0 τp w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨⟨Γe, τe, hw, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .mutBorrow hw, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt]) hdrop)
  | @tuple ws i w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hwf i hi
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
      have hk : (ws.map Value.toBC)[i]? = some w.toBC := by simp [hget]
      rcases ih hn hwfw hahw hΓ with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt, hget]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .tuple hk hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt, hget]) hdrop)
  | @variants T n τs vs V k w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      have hnV : n < V.length := Value.WellFormed.variants_lt_length_ksb hwf
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, hvs⟩ := hwf
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah k hk
      have hl : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
          some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
      have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      rcases ih hn hwfw hahw hΓ with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt, hget]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .variants hl hk' hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt, hget]) hdrop)
  | @adt T n c hd τs vs ηs φ k w u R π hget hsp ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hahs⟩ := hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwf₀ := hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨T_d, hT, hch, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hahs k hk
      have hc : (Value.adt T n c hd τs vs ηs none φ).childAt (.field k) = some w := by
        simp [Value.childAt, hget]
      rcases ih hn hwfw hahw hΓ with ⟨hs, hnb⟩ | hdrop
      · cases c with
        | true =>
            obtain ⟨Γe, τe, hwk, hdd⟩ := hs
            refine .inl ⟨?_, hnb.cons hc (BC.Ctx.Le.refl _)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
            simp only [Value.toBC]
            have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
            exact ⟨Γe, τe, .cons hk' hwk, hdd⟩
        | false =>
            cases hd with
            | none => exact absurd (hch.mpr rfl) (by simp)
            | some p =>
                obtain ⟨αs, θ₀⟩ := p
                simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
                  forall_const] at hlen hty
                have hkf : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
                have hsub : BC.Subtype D Δ.toBC Γ Α w.toBC
                    (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                  have h1 := hty k hk hkf
                  simp only [hw] at h1
                  exact h1
                have hfk : (T_d.fieldTypesExists n αs τs
                    (if false = true then [] else ηs.map some))[k]? =
                    some (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                  simp only [Bool.false_eq_true, if_false]
                  exact List.getElem?_eq_getElem hkf
                have hbc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC =
                    .adt T (αs.map BC.LftVar.ofOpt) τs := by
                  simp only [Value.toBC, adt_args_coe_m62D]
                have hwbc : w.toBC.WellFormed D Δ.toBC := hwfw.toBC.toWF hwfw.toBC_closed
                by_cases hst : Sees_m61D D Γw (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π
                    (some a)
                · have hroot : Value.NoDropBelow_m76D D Γw
                      (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ) (.field k :: R) u a :=
                    hnb.cons hc (BC.Ctx.Le.refl _)
                      (fun T' n' αs' θ' τs' vs' ηs' φ' j w' R₂ π₂ T_d' hj hv hR hw' hsp' hT' => by
                        cases hv
                        simp only [List.cons.injEq, PathElem.field.injEq] at hR
                        obtain ⟨rfl, rfl⟩ := hR
                        rw [hget] at hw'
                        cases hw'
                        cases SpineTo_m62D.det_m76D hsp hsp'
                        cases hT.unique hT'
                        exact ⟨Γw, BC.Ctx.Le.refl _, hst⟩)
                  obtain ⟨Γe, τe, hwk, hdd⟩ := hst
                  refine .inl ⟨?_, hroot⟩
                  rw [hbc]
                  exact ⟨Γe, τe, .adt rfl hT hfk hwk, hdd⟩
                · have hhid : HidAt_m61D D Γw (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                      π := by
                    rcases reflects_subtype_m61D hD π Γ Α _ _ hsub hwbc Γw (some a) hΓ hs with
                      hs' | hh
                    · exact absurd hs' hst
                    · exact hh
                  have hvk : vs[k] = w := hw
                  refine .inr ⟨[], T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, π, T_d, hkf, Γw, Α,
                    rfl, .base rfl rfl, hvk ▸ hsp, hT, hΓ, BC.Ctx.Le.refl _, hvk ▸ hsub,
                    hvk ▸ hs, hst, hhid, hvk ▸ hnb⟩
      · exact .inr (Value.FoldDropIn_m76D.cons hc hdrop)
  | @fakeMutLoan α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      have hk : BC.Ctx.Le Γ (Γw.killOpt α) := hΓ.trans (BC.Ctx.Le.kill_self Γw α)
      rcases ih hn hwf hah hk with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.kill_self Γw α)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt])
          (hdrop.weak (BC.Ctx.Le.kill_self Γw α)))
  | @shrLoan vis ℓ α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hwc⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        cases vis with
        | true =>
            simp only [Value.toBC]
            exact ⟨Γe, τe, .shrLoanL hwk, hd⟩
        | false =>
            simp only [Value.toBC]
            exact ⟨Γe, τe, hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt]) hdrop)
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        exact ⟨Γe, τe, .resCur (BC.LftVar.monadLift_eq_ofOpt β) .refl hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt]) hdrop)
  | @ite s b w τ₀ τ u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨⟨Γe, τe, hwk, hd⟩, hnb⟩ | hdrop
      · refine .inl ⟨?_, hnb.cons (by simp [Value.childAt]) (BC.Ctx.Le.refl _)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)⟩
        simp only [Value.toBC]
        cases b with
        | true => exact ⟨Γe, τe, .ite hwk, hd⟩
        | false => exact ⟨Γe, τe, .ite hwk, hd⟩
      · exact .inr (Value.FoldDropIn_m76D.cons (by simp [Value.childAt]) hdrop)

/-- **Every unrealized hidden subject lies below an innermost fold drop** (proved; round m70D's
    `Env.unrealized_foldDrop_m70D` with the innermost selection). -/
theorem Env.unrealized_innerDrop_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hnl : ¬ root.LandedAt D Ω P a) :
    root.FoldedSpineAlong P ∧ ∃ u, u.LandNode_m62D a ∧
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hsp : root.FoldedSpineAlong P := by
    by_contra hns
    exact hnl (.inl hns)
  have harl : ¬ root.InArlArbContent P := fun h => hnl (.inr (.inr (.inl h)))
  have hah : root.AnchorsHidden := hhw.2.2.2 _ root hmem
  obtain ⟨u, hr, hn⟩ := hsub.node_m62D
  obtain ⟨π, hπ⟩ := SpineTo_m62D.of_spine hr hsp harl hah
  refine ⟨hsp, u, hn, ?_⟩
  rcases hπ.seesOrDropIn_m76D hwf.declsWf hn (hwf.bindingsWf _ hmem) hah (BC.Ctx.Le.refl _) with
    ⟨hs, -⟩ | hdrop
  · exact absurd (.inr (.inr (.inr
      (Env.seesHiddenLanded_m67D (D := D) hhw hup i x root u P π a hb hπ hn ha hs)))) hnl
  · exact hdrop

/-! ## The selection on innermost drops, and the hidden phase -/

/-- Proof-only (round m76D): **the selection obligation on innermost drops with composite rows**:
    every innermost fold drop of an unrealized hidden subject of a current-frame binding has a
    composite row (`Env.RowAt_m76D`). Weaker than `Env.DropSelect_m72D` (more rows, a stronger
    premise). -/
def Env.DropSelect_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    Ω.bindings[i]? = some (.named x, root) → i < Ω.curFrame.bindings.length →
    root.LandSubjectAt P a → a ∈ Ω.hidden → ¬ root.LandedAt D Ω P a → u.LandNode_m62D a →
    root.FoldedSpineAlong P →
    Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
    Env.RowAt_m76D D Δ Γ Ω

/-- Round m72D's selection is an instance. -/
theorem Env.DropSelect_m72D.toM76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.DropSelect_m72D D Δ Γ Ω) : Env.DropSelect_m76D D Δ Γ Ω :=
  fun i x root P a u hb hi hl ha hla hun hsp hdrop =>
    Env.RowAt_m73D.toM76D (h i x root P a u hb hi hl ha hla hun hsp hdrop.toFoldDrop)

/-- **Assembly: the coverage over the restricted classes from the selection** (proved). -/
theorem Env.realCover_of_dropSelect_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m76D D Δ Γ Ω) :
    Env.RealCover_m76D D Δ Γ Env.realLt3_m72D Ω₀ := by
  intro Ω hI hrel hn
  have hs := hI.realState_m68D
  have hex : ∃ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
      Ω.bindings[i]? = some (.named x, root) ∧ root.LandSubjectAt P a ∧
      i < Ω.curFrame.bindings.length ∧ a ∈ Ω.hidden ∧ ¬ root.LandedAt D Ω P a := by
    by_contra hno
    exact hn fun i x root P a hb hl hi ha => by
      by_contra hla
      exact hno ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩
  obtain ⟨i, x, root, P, a, hb, hl, hi, ha, hla⟩ := hex
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_innerDrop_m76D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  exact (hsel Ω hI hrel hn i x root P a u hb hi hl ha hla hun hsp hdrop).step hs

/-- **The hidden phase of REAL from the selection on innermost drops** (proved; the open parts
    are `Env.DropSelect_m76D` along the run and `Env.RealStepKeeps_m76D`). -/
theorem Env.hiddenPhase_of_dropSelect_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m76D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_cover_m76D Env.realLt3_m72D Env.realLt3_m72D.wf
    (Env.realCover_of_dropSelect_m76D hsel) hkeep h₀

/-- **The descent's seed at an innermost drop** (round m73D's `Env.descSeed_m73D`, also giving
    the absence of drops below the field in the seed's walk context). -/
theorem Env.descSeedIn_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hla : ¬ root.LandedAt D Ω P a)
    (hsp : root.FoldedSpineAlong P)
    (hdrop : Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    ∃ (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γw : BC.LftCtx), F.root = root ∧
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γw ∧
      Value.NoDropBelow_m76D D Γw F.fld Rrest u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d₀, hk'₀, Γk, Α', hR, hr, hsp',
    hT₀, hΓ, -, -, hse, hns, -, hnb⟩ := hdrop
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hQ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D (hR ▸ hsp)
  have hwfK := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hT₀.unique hT
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  /- round m490B: the seed is the chosen provider's typing, at `∅` when R10.3 holds -/
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Env.foldIdx_m490B D Δ Γ Ω root Q₀)
      vs[k].toBC (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] :=
    Env.foldTyping_idx_m490B hs i x root Q₀ T n αs θ₀ τs vs ηs φ T_d₀ hb hQ hr hT₀ k hk hk'₀
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hb hQ hr hT hk'₀ .nil
  have hread : Read root (Q₀ ++ [.field k]) vs[k] :=
    hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  refine ⟨⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d₀, hi, hb, hQ, hr, hk, hT, hk'₀⟩,
    R', π', Γk, rfl, ⟨.nil, .base rfl rfl, by simp [hR], hsp', hsubBC.toTransFree hD hfwf,
    fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, fun A S hst hpre => ?_⟩, hnb⟩
  · rw [hrep.nil_inv_m73D]
    exact hw
  · obtain ⟨rest, hrest⟩ := hpre
    refine hla (.inr (.inl ⟨Q₀ ++ [.field k], vs[k], _, S, rest, A, ?_, ⟨Q₀, hQ, hread,
      .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d₀, rfl, hr, hT,
        List.getElem?_eq_getElem hk'₀⟩⟩, hst⟩))
    rw [hR, ← hrest]
    simp

/-- Proof-only (round m76D): **the open cases of round m74D with composite rows** (fields as in
    `Env.DropOpenR_m74D`, conclusion `Env.RowAt_m76D`): `fold` (nested folded ADT on the path),
    `resHold`, `resNode`. Verdicts: `reports/bc3-wD-m74.md`, `reports/bc3-wD-m75.md`. -/
structure Env.DropOpenR_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.RowAt_m76D D Δ Γ Ω
  resHold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    ¬ N.IsLiveRes → Env.RowAt_m76D D Δ Γ Ω
  resNode : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.IsLiveRes →
    ¬ Env.ResLeftReady_m74D D Δ Γ Ω N t Αn → Env.RowAt_m76D D Δ Γ Ω

/-- Proof-only (round m76D): the open cases at every fold site and hidden, unlanded subject
    **whose field has no drop below** (in the walk context `Γk` of the seed). -/
def Env.DropOpenAllR_m76D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Γk : BC.LftCtx) (Rf : PathElems),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    P = F.Q₀ ++ .field F.k :: Rf → Value.NoDropBelow_m76D D Γk F.fld Rf u a →
    Env.DropOpenR_m76D D Δ Γ Ω i F P a u

/-- Round m74D's open cases are an instance. -/
theorem Env.DropOpenAllR_m74D.toM76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.DropOpenAllR_m74D D Δ Γ Ω) : Env.DropOpenAllR_m76D D Δ Γ Ω :=
  fun i F P a u _ _ ha hla hun _ _ =>
    ⟨fun R R' N Rrest π t Αn Γw hst hN =>
      ((h i F P a u ha hla hun).fold R R' N Rrest π t Αn Γw hst hN).toM76D,
     fun R R' N Rrest π t Αn Γw hst hh hl =>
      ((h i F P a u ha hla hun).resHold R R' N Rrest π t Αn Γw hst hh hl).toM76D,
     fun R R' N Rrest π t Αn Γw hst hl hr =>
      ((h i F P a u ha hla hun).resNode R R' N Rrest π t Αn Γw hst hl hr).toM76D⟩

/-- **The selection on innermost drops from the open cases** (proved). The descent of round m73D
    runs at the seed; its open cases are discharged by the open fields, by contradiction with the
    absence of a composite row (a composite row does not depend on the descent's position):
    `vmlSelf` and `drOther` by round m74D's proofs, a live reservation with the D-RES data by
    `Env.descRowDRes_m74D`. -/
theorem Env.dropSelect_of_openR_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hopen : Env.DropOpenAllR_m76D D Δ Γ Ω) :
    Env.DropSelect_m76D D Δ Γ Ω := by
  intro i x root P a u hb hi hl ha hla hun hsp hdrop
  obtain ⟨F, Rrest, π, Γw, hroot, hst, hnb⟩ := Env.descSeedIn_m76D hs hb hi hla hsp hdrop
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hP : P = F.Q₀ ++ .field F.k :: Rrest := by
    obtain ⟨-, -, hP, -⟩ := hst
    simpa using hP
  have hrd : Read F.root P u := by
    obtain ⟨-, -, -, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  have hO := hopen i F P a u Γw Rrest ha hla hun hP hnb
  by_contra hno
  have h73 : Env.DropOpen_m73D D Δ Γ Ω i F P a u :=
    ⟨fun R R' N Rr π' t Αn Γw' hst' hN => (hno (hO.fold R R' N Rr π' t Αn Γw' hst' hN)).elim,
     fun R R' N Rr π' t Αn Γw' hst' hh => by
       by_cases hlr : N.IsLiveRes
       · by_cases hrr : Env.ResLeftReady_m74D D Δ Γ Ω N t Αn
         · exact Env.descRowDRes_m74D hs F hst' hrr
         · exact (hno (hO.resNode R R' N Rr π' t Αn Γw' hst' hlr hrr)).elim
       · exact (hno (hO.resHold R R' N Rr π' t Αn Γw' hst' hh hlr)).elim,
     Env.vmlSelf_m74D hs F hla hun, Env.drOther_m74D hs F ha hla hun⟩
  exact hno (Env.descend_m73D hs F h73 hla hun (fun hnr => Value.endNode_m73D hwfu hun hnr) _
    Rrest rfl _ F.τk rfl [] [] F.fld π (F.ΑD Δ Γ) Γw hst).toM76D

/-- **The hidden phase of REAL over the restricted classes from the open cases** (proved; the
    open parts are `Env.DropOpenAllR_m76D` at every unrealized EC state of the run and
    `Env.RealStepKeeps_m76D`). Round m74D's `Env.hiddenPhase_of_openR_m74D` with the unprovable
    `Env.RealStepKeeps_m72D` replaced by the restricted obligation, the rows by composite rows,
    and the drop by the innermost one. -/
theorem Env.hiddenPhase_of_openR_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropOpenAllR_m76D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_dropSelect_m76D
    (fun Ω hI hrel hn => Env.dropSelect_of_openR_m76D hI.realState_m68D (hopen Ω hI hrel hn))
    hkeep h₀

end BorrowCheck.LLBCA

end
