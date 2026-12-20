module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesExist
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119

@[expose] public section

/-! # The selection lemma of REAL (round m70D)

`reports/bc3-wD-m70.md`. REAL (`Env.CallRealizeEC_m68D`) reduces to the coverage obligation
`Env.RealCover_m68D` and the per-class preservation `Env.RealStepKeeps_m68D` (round m68D); the five
existence lemmas are proved (round m69D). Here:

* **Task 1 (proved).** `Env.RealCover_m70D`: the coverage obligation restated so that a REAL step
  may be *composite* (`Relation.TransGen` of `Env.RealStepClass_m68D`: crate TA needs a nested-fold
  retarget, then DEAD-RIGHT-F) and the measure may be any well-founded relation (a lexicographic
  measure, `Env.lexLt_m70D`). `Env.RealCover_m68D.toM70D` (the old form is an instance),
  `Env.hiddenPhase_of_cover_m70D` and `Env.callRealizeEC_of_cover_m70D` (the reduction of the
  full REAL, re-proved for it), on top of `reorgPassWf_m70D` (the pass by well-founded induction).
* **Task 2(d) (proved).** The step from "the root's view does not see the subject" to "some
  fold's field typing drops it": `SpineTo_m62D.seesOrDrop_m70D` (the inverse reading of
  `SpineTo_m62D.seesOrHid`: along a spine path either the own view reflects the subject, or there
  is an *innermost* folded value on the path whose field reflects it while the field's declared
  type does not; that type then passes a hiding shape, `reflects_subtype_m61D`), and its
  invariant form `Env.unrealized_foldDrop_m70D` (an unrealized hidden subject of a current-frame
  binding has such a drop; the other branch is excluded by `Env.seesHiddenLanded_m67D`).
* **Tasks 2/3 (proved).** The realization rows `Env.DropRow_m70D` (DEAD-RIGHT-F instance,
  structural Dead-Right — the S-b producer —, nested retarget then DEAD-RIGHT-F, D-RES, ARL-WRAP)
  and `Env.DropRow_m70D.step` (each row is a composite REAL step lowering
  `Env.realLt_m70D μ₂ = (openMbCount, μ₂)` lexicographically); the open selection
  `Env.DropSelect_m70D` (every fold drop has a row); the assembly
  `Env.realCover_of_dropSelect_m70D` and `Env.hiddenPhase_of_dropSelect_m70D` (the hidden phase of
  REAL from `Env.DropSelect_m70D` and `Env.RealStepKeeps_m68D`).
* **Task 2(c) (proved).** D-RES and ARL-WRAP at a loan path (`Env.FoldResFlipStep.of_loanPath_m70D`,
  `Env.FoldArlWrapStep.of_loanPath_m70D`), and D-RES's measure (`Env.FoldResFlipStep.realLt_m70D`,
  `μ₂ = rlTrueCount`).
* **Verdict found (`reports/bc3-wD-m70.md` cp. 3).** The premise `hfn` of
  `Env.realRightForget_m69D` is FALSE in general (crate RFX, `Tests/WD70HfnScratch.lean`,
  kernel-checked BC facts), and at RFX no REAL step realizes the subject (argued): the selection
  and REAL are FALSE-argued on states of that shape.

Additive; nothing here is used by the build.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Task 1: composite steps and a well-founded measure -/

/-- **The pass by well-founded induction** (generalizes `reorgPass_m68D` from a `Nat` measure to
    any well-founded relation `lt`). -/
theorem reorgPassWf_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} (Goal I : Env → Prop)
    (lt : Env → Env → Prop) (hwf : WellFounded lt)
    (hstep : ∀ Ω, I Ω → ¬ Goal Ω → ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ lt Ω' Ω) :
    ∀ Ω, I Ω → ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ I Ω' ∧ Goal Ω' := by
  intro Ω
  induction Ω using hwf.induction with
  | _ Ω ih =>
      intro hI
      by_cases hg : Goal Ω
      · exact ⟨Ω, .refl, hI, hg⟩
      · obtain ⟨Ω₁, hr, hI₁, hlt⟩ := hstep Ω hI hg
        obtain ⟨Ω₂, hr₂, hI₂, hg₂⟩ := ih Ω₁ hlt hI₁
        exact ⟨Ω₂, hr.trans hr₂, hI₂, hg₂⟩

/-- The lexicographic order on two `Nat` measures (first `μ₁`, then `μ₂`). -/
def Env.lexLt_m70D (μ₁ μ₂ : Env → Nat) (Ω' Ω : Env) : Prop :=
  μ₁ Ω' < μ₁ Ω ∨ (μ₁ Ω' = μ₁ Ω ∧ μ₂ Ω' < μ₂ Ω)

/-- The lexicographic order is well founded. -/
theorem Env.lexLt_m70D.wf (μ₁ μ₂ : Env → Nat) : WellFounded (Env.lexLt_m70D μ₁ μ₂) := by
  have hw : WellFounded (fun (p q : Nat × Nat) => Prod.Lex (· < ·) (· < ·) p q) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine Subrelation.wf (r := InvImage (fun (p q : Nat × Nat) => Prod.Lex (· < ·) (· < ·) p q)
    (fun Ω => (μ₁ Ω, μ₂ Ω))) ?_ (InvImage.wf _ hw)
  intro Ω' Ω h
  rcases h with h | ⟨he, h⟩
  · exact Prod.Lex.left _ _ h
  · simp only [InvImage]
    rw [he]
    exact Prod.Lex.right _ h

/-- A `Nat` measure as a well-founded relation. -/
theorem Env.measureLt_m70D.wf (μ : Env → Nat) : WellFounded (fun Ω' Ω : Env => μ Ω' < μ Ω) :=
  InvImage.wf μ Nat.lt_wfRel.wf

/-- **The coverage obligation of REAL's hidden phase, restated (round m70D).** Every EC state
    related to the start that misses the hidden half has a **composite** REAL step (a non-empty
    chain of steps of `Env.RealStepClass_m68D`) ending lower in a well-founded relation `lt`.
    The composite is needed by crate TA (`reports/bc3-wD-m69.md` cp. 4: the nested-fold retarget
    keeps `openMbCount`; only the DEAD-RIGHT-F after it lowers it); `lt` may be lexicographic
    (`Env.lexLt_m70D`: ARL-WRAP keeps `openMbCount` and `rlTrueCount`, m68D cp. 3). Verdict:
    **FALSE-argued** in general (crate RFX, `Tests/WD70HfnScratch.lean`, `reports/bc3-wD-m70.md`
    cp. 3: a Dead-Right leaf below RightForget with a mutable borrow crossed between the loan and
    the leaf whose promise keeps a live lifetime; its BC facts are kernel-checked, reachability is
    argued; no field value re-checking against the field type lands the subject, so no REAL step
    exists); UNKNOWN on states without that shape (`Env.DropSelect_m70D`).
    **Round m71D (`reports/bc3-wD-m71.md`): that verdict is withdrawn.** At RFX a step of the class
    `rewrite` exists: WRAP-V-F wraps the node typed by RightForget in a virtual mutable loan
    (`Env.realRightForget_wrapV_struct_m71D`, `Tests/WD71RFXLLScratch.lean`). Verdict: UNKNOWN. -/
def Env.RealCover_m70D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (lt : Env → Env → Prop) (Ω₀ : Env) : Prop :=
  ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
    ¬ Env.HiddenRealized_m65D D Ω →
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m68D D Δ Γ) Ω Ω' ∧ lt Ω' Ω

/-- The single-step `Nat`-measure form of round m68D is an instance. -/
theorem Env.RealCover_m68D.toM70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ : Env → Nat} {Ω₀ : Env}
    (h : Env.RealCover_m68D D Δ Γ μ Ω₀) :
    Env.RealCover_m70D D Δ Γ (fun Ω' Ω => μ Ω' < μ Ω) Ω₀ := by
  intro Ω hI hrel hn
  obtain ⟨Ω', hst, hlt⟩ := h Ω hI hrel hn
  exact ⟨Ω', .single hst, hlt⟩

/-- **A composite REAL step keeps what a single one keeps** (from the per-class preservation
    `Env.RealStepKeeps_m68D`, by induction on the chain). -/
theorem Env.RealStepKeeps_m68D.transGen_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hkeep : Env.RealStepKeeps_m68D D Δ Γ) {Ω Ω' : Env}
    (h : Relation.TransGen (Env.RealStepClass_m68D D Δ Γ) Ω Ω')
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  induction h with
  | single hs => exact hkeep _ _ hI hs
  | tail _ hs ih =>
      obtain ⟨hr₁, hI₁, hrel₁⟩ := ih
      obtain ⟨hr₂, hI₂, hrel₂⟩ := hkeep _ _ hI₁ hs
      exact ⟨hr₁.trans hr₂, hI₂, hrel₁.trans hrel₂⟩

/-- **The hidden phase of the full REAL from the restated coverage** (proved): with
    `Env.RealCover_m70D` (composite steps, well-founded `lt`) and `Env.RealStepKeeps_m68D`, the
    hidden phase runs to a realized EC state related to the start. -/
theorem Env.hiddenPhase_of_cover_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (lt : Env → Env → Prop) (hlt : WellFounded lt)
    (hcov : Env.RealCover_m70D D Δ Γ lt Ω₀) (hkeep : Env.RealStepKeeps_m68D D Δ Γ)
    (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' := by
  obtain ⟨Ω', hr, ⟨hs, hrel⟩, hh⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (Env.HiddenRealized_m65D D)
    (fun Ω => Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) lt hlt
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hl⟩ := hcov Ω hI.1 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep.transGen_m70D hst hI.1
      exact ⟨Ω', hr, ⟨hs', hI.2.trans hrel'⟩, hl⟩)
    Ω₀ ⟨h₀, Env.RealRel_m68D.refl Ω₀⟩
  exact ⟨Ω', hr, hs, hrel, hh⟩

/-- **The full REAL from the restated coverage** (proved; the reduction
    `Env.callRealizeEC_of_cover_m68D` re-proved for composite steps and well-founded measures):
    the hidden phase by `Env.RealCover_m70D` and `Env.RealStepKeeps_m68D`; the promise phase
    (`hP`: at an EC state with the hidden half realized and the promise half not, a composite step
    keeping the hidden half and lowering `lt₂`) as in round m68D. -/
theorem Env.callRealizeEC_of_cover_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (lt₁ lt₂ : Env → Env → Prop) (hlt₁ : WellFounded lt₁) (hlt₂ : WellFounded lt₂)
    (hcov : Env.RealCover_m70D D Δ Γ lt₁ Ω₀) (hkeep : Env.RealStepKeeps_m68D D Δ Γ)
    (hP : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.HiddenRealized_m65D D Ω → ¬ Env.PromiseRealized_m65D D Ω →
      ∃ Ω', Relation.TransGen (Env.RealStepClass_m68D D Δ Γ) Ω Ω' ∧
        Env.HiddenRealized_m65D D Ω' ∧ lt₂ Ω' Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ := by
  intro hinv
  obtain ⟨Ω₁, hr₁, hinv₁, hrel₁, hh₁⟩ := Env.hiddenPhase_of_cover_m70D lt₁ hlt₁ hcov hkeep hinv
  obtain ⟨Ω', hr₂, ⟨⟨hinv', hrel⟩, hh⟩, hp⟩ := reorgPassWf_m70D (Δ := Δ) (Γ := Γ)
    (Env.PromiseRealized_m65D D)
    (fun Ω => (Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ Env.RealRel_m68D Ω₀ Ω) ∧
      Env.HiddenRealized_m65D D Ω) lt₂ hlt₂
    (fun Ω hI hn => by
      obtain ⟨Ω', hst, hh', hl⟩ := hP Ω hI.1.1 hI.1.2 hI.2 hn
      obtain ⟨hr, hs', hrel'⟩ := hkeep.transGen_m70D hst hI.1.1
      exact ⟨Ω', hr, ⟨⟨hs', hI.1.2.trans hrel'⟩, hh'⟩, hl⟩)
    Ω₁ ⟨⟨hinv₁, hrel₁⟩, hh₁⟩
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr₁.trans hr₂, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout⟩

/-! ## Task 2(d): from "the root does not see the subject" to a fold whose field typing drops it -/

/-- Proof-only (round m70D): **a fold drop of the subject below `v`**. The spine path `R` of `v`
    to the landing node `u` enters, at `Q₀`, the field `k` of a folded value
    `K = adt T n false (some (αs, θ₀)) τs vs ηs none φ` (no fold anchor); the rest `R'` of the
    path is a spine path of the field `vs[k]` with type path `π'`; in the walk context `Γk` reached
    at `K` (a weakening of the well-formedness context `Γ` and of the walk context `Γw` started at
    `v`), the field's own view reflects the subject's lifetime `a` along `π'`, the field's declared
    type `τ_k` does **not**, and `τ_k` passes a hiding shape along `π'`. The field typing
    `vs[k].toBC ≤ τ_k` (in `Γ`, at some index) is recorded. -/
def Value.FoldDrop_m70D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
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
    HidAt_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π'

/-- A fold drop below a child is a fold drop below the parent. -/
theorem Value.FoldDrop_m70D.cons {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {e : PathElem} {R : PathElems} {a : Lifetime} (hc : v.childAt e = some w)
    (h : Value.FoldDrop_m70D D Δ Γ Γw w R u a) : Value.FoldDrop_m70D D Δ Γ Γw v (e :: R) u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨e :: Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', by simp [hR],
    Read.cons_iff.mpr ⟨w, hc, hr⟩, hsp, hT, hΓ, hΓw, hty, hs, hns, hh⟩

/-- A fold drop found from a weakened walk context is one from the original context. -/
theorem Value.FoldDrop_m70D.weak {Δ : TyVarCtx} {Γ Γw Γw' : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (hle : BC.Ctx.Le Γw Γw')
    (h : Value.FoldDrop_m70D D Δ Γ Γw' v R u a) : Value.FoldDrop_m70D D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hle.trans hΓw, hty, hs, hns, hh⟩

/-- **(d), value level: the own view reflects the subject, or an innermost fold drops it**
    (proved). Along a spine path `R` (type path `π`) of a well-formed value with hidden fold
    anchors to a landing node of lifetime `a`, in every walk context `Γw` weakening the
    well-formedness context `Γ`: either `v.toBC` reflects `a` along `π` (`Sees_m61D`), or there is a
    fold drop (`Value.FoldDrop_m70D`). Same induction as `SpineTo_m62D.seesOrHid`; at a folded ADT
    whose field reflects `a`, the declared field type either reflects it (then so does the ADT's
    view) or not (a drop, whose hiding shape comes from `reflects_subtype_m61D`). -/
theorem SpineTo_m62D.seesOrDrop_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) {a : Lifetime} (hn : u.LandNode_m62D a) :
    ∀ {Α : BC.LftSet} {ad : Bool} {Γw : BC.LftCtx}, v.WellFormed D Δ Γ Α ad → v.AnchorsHidden →
      BC.Ctx.Le Γ Γw →
        Sees_m61D D Γw v.toBC π (some a) ∨ Value.FoldDrop_m70D D Δ Γ Γw v R u a := by
  induction h with
  | nil =>
      rintro Α ad Γw hwf - hΓ
      exact .inl (Value.sees_landNode_m62D hwf hn hΓ)
  | @box w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      rcases ih hn hwf hah hΓ with ⟨Γe, τe, hw, hd⟩ | hdrop
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .box hw, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt]) hdrop)
  | @mutBorrow ℓ α₀ α τp0 τp w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hw, hd⟩ | hdrop
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .mutBorrow hw, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt]) hdrop)
  | @tuple ws i w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hwf i hi
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
      have hk : (ws.map Value.toBC)[i]? = some w.toBC := by simp [hget]
      rcases ih hn hwfw hahw hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .tuple hk hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt, hget]) hdrop)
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
      rcases ih hn hwfw hahw hΓ with hs | hdrop
      · cases c with
        | true =>
            obtain ⟨Γe, τe, hwk, hdd⟩ := hs
            simp only [Value.toBC]
            have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
            exact .inl ⟨Γe, τe, .cons hk' hwk, hdd⟩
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
                · obtain ⟨Γe, τe, hwk, hdd⟩ := hst
                  rw [hbc]
                  exact .inl ⟨Γe, τe, .adt rfl hT hfk hwk, hdd⟩
                · have hhid : HidAt_m61D D Γw (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                      π := by
                    rcases reflects_subtype_m61D hD π Γ Α _ _ hsub hwbc Γw (some a) hΓ hs with
                      hs' | hh
                    · exact absurd hs' hst
                    · exact hh
                  have hvk : vs[k] = w := hw
                  refine .inr ⟨[], T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, π, T_d, hkf, Γw, Α,
                    rfl, .base rfl rfl, hvk ▸ hsp, hT, hΓ, BC.Ctx.Le.refl _, hvk ▸ hsub,
                    hvk ▸ hs, hst, hhid⟩
      · exact .inr (Value.FoldDrop_m70D.cons hc hdrop)
  | @variants T n τs vs V k w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      have hnV : n < V.length := hwf.variants_lt_length_ksb
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hvs⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah k hk
      have hc : (Value.variants T n τs vs V).childAt (.field k) = some w := by
        simp [Value.childAt, hget]
      rcases ih hn hwfw hahw hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · simp only [Value.toBC]
        have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
        exact .inl ⟨Γe, τe, .variants (BC.Variants.lookup_set_self hnV) hk' hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons hc hdrop)
  | @fakeMutLoan α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      have hk : BC.Ctx.Le Γ (Γw.killOpt α) := hΓ.trans (BC.Ctx.Le.kill_self Γw α)
      rcases ih hn hwf hah hk with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt])
          (hdrop.weak (BC.Ctx.Le.kill_self Γw α)))
  | @shrLoan vis ℓ α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hwc⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · cases vis with
        | true =>
            simp only [Value.toBC]
            exact .inl ⟨Γe, τe, .shrLoanL hwk, hd⟩
        | false =>
            simp only [Value.toBC]
            exact .inl ⟨Γe, τe, hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt]) hdrop)
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .resCur (BC.LftVar.monadLift_eq_ofOpt β) .refl hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt]) hdrop)
  | @ite s b w τ₀ τ u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop
      · simp only [Value.toBC]
        cases b with
        | true => exact .inl ⟨Γe, τe, .ite hwk, hd⟩
        | false => exact .inl ⟨Γe, τe, .ite hwk, hd⟩
      · exact .inr (Value.FoldDrop_m70D.cons (by simp [Value.childAt]) hdrop)

/-- **(d), at the invariant** (proved). In a well-formed environment with `hidden_wf`, a hidden
    landing subject of a named binding that `Value.LandedAt` does not land lies below a fold drop
    of the binding's value (walk context `Γ^Ω`): the root's view cannot reflect it, since a
    reflected hidden lifetime is hidden by a fold on the path (`Env.seesHiddenLanded_m67D`), which
    would land the subject. So **every unrealized hidden subject is dropped by the field typing of
    some fold on its path**: the inverse of m61's closure starts there. -/
theorem Env.unrealized_foldDrop_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String}
    {root : Value} {P : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hnl : ¬ root.LandedAt D Ω P a) :
    root.FoldedSpineAlong P ∧ ∃ u, u.LandNode_m62D a ∧
      Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hsp : root.FoldedSpineAlong P := by
    by_contra hns
    exact hnl (.inl hns)
  have harl : ¬ root.InArlArbContent P := fun h => hnl (.inr (.inr (.inl h)))
  have hah : root.AnchorsHidden := hhw.2.2.2 _ root hmem
  obtain ⟨u, hr, hn⟩ := hsub.node_m62D
  obtain ⟨π, hπ⟩ := SpineTo_m62D.of_spine hr hsp harl hah
  refine ⟨hsp, u, hn, ?_⟩
  rcases hπ.seesOrDrop_m70D hwf.declsWf hn (hwf.bindingsWf _ hmem) hah (BC.Ctx.Le.refl _) with
    hs | hdrop
  · exact absurd (.inr (.inr (.inr
      (Env.seesHiddenLanded_m67D (D := D) hhw hup i x root u P π a hb hπ hn ha hs)))) hnl
  · exact hdrop

/-! ## Task 2/3: the instance rows, their steps, and the assembly -/

/-- The REAL measure: `openMbCount` first, then a second component `μ₂` (for the reservation
    classes, whose measure is not mechanized: D-RES lowers `rlTrueCount` [A], ARL-WRAP needs its own
    component, m68D cp. 3). -/
def Env.realLt_m70D (μ₂ : Env → Nat) : Env → Env → Prop := Env.lexLt_m70D Env.openMbCount μ₂

theorem Env.realLt_m70D.wf (μ₂ : Env → Nat) : WellFounded (Env.realLt_m70D μ₂) :=
  Env.lexLt_m70D.wf Env.openMbCount μ₂

/-- **A folded-field rewrite whose new node has the old node's `openMbCount` keeps `openMbCount`**
    (proved; the nested-fold retarget keeps the fields, so its node count is unchanged). -/
theorem Env.FoldFieldRewrite.openMbCount_eq_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (heq : u.openMbCount = N.openMbCount) : Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have hbP : PathElem.bot ∉ P := hPf.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwP.openMbCount_add hrN hbP (Value.FoldedSpineAlong.noVml hPf)
  have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount] at h1 h2
  exact Env.openMbCount_update_eq hget (by omega)

/-- Proof-only (round m70D): **the realization rows** at the binding `i` of an EC state (each one
    a proved way to get a REAL step, `Env.DropRow_m70D.step`):
    * `dr` — a DEAD-RIGHT-F instance (`Env.DRInstance_m69D`; producers for the m69 cases S-c
      `.of_loanO`, S-d `.of_rf`, S-f `.of_res`);
    * `drs` — a structural Dead-Right crossing (S-b; the hypotheses of
      `Env.realDeadMut_struct_m68D`);
    * `ta` — a nested-fold retarget (S-g) to a state with a DEAD-RIGHT-F instance (the composite of
      crate TA): a folded-field rewrite keeping `openMbCount` (`Env.realNestedRetarget_m69D` gives
      the rewrite, `Env.FoldFieldRewrite.openMbCount_eq_m70D` the count); round m76D: the
      rewrite also carries the side conditions of `Env.FoldFieldRewrite.reorg` and `Value.ResKept`
      (the class `rewriteK` of `Env.RealStepClass_m75D`; no producer of this row existed, the
      nested retarget producers meet them);
    * `dres` / `arl` — a D-RES / ARL-WRAP step lowering the measure (S-h; existence only at
      structural paths, `Env.FoldResFlipStep.of_activation` / `Env.FoldArlWrapStep.of_resLoanRight`;
      the measure is part of the row).
    Round m493B (R10.3 round I-b): every row carries the R10.3 data of its step(s) under R10.3
    (`Env.StepFF_m490B`; for `drs`, a DEAD-RIGHT-F step with its data), as the step classes of
    `Env.RealStepClass_m75D` ask. -/
def Env.DropRow_m70D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (μ₂ : Env → Nat)
    (Ω : Env) (i : Nat) : Prop :=
  (∃ N, Env.DRInstance_m69D D Δ Γ Ω i N) ∨
  (∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems)
      (T_d : BC.TypeDecl) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    vs[k].StructAlong P ∧ D.HasTypeDecl T T_d ∧
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω →
      ∃ Ω', Env.FoldDeadRightStep D Δ Γ Ω Ω' ∧ Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ (N u : Value) (Ω₁ : Env), Env.FoldFieldRewrite D Δ Γ N u Ω Ω₁ ∧
    Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.RealState_m68D D Δ Γ Ω₁ ∧ Env.RealRel_m68D Ω Ω₁ ∧
    u.openMbCount = N.openMbCount ∧
    (∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) ∧
    (∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) ∧
    N.ResKept u ∧ Value.MbFoldBack_m119D N u ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω₁) ∧
    ∃ N', Env.DRInstance_m69D D Δ Γ Ω₁ i N') ∨
  (∃ Ω', Env.FoldResFlipStep D Δ Γ Ω Ω' ∧ Env.realLt_m70D μ₂ Ω' Ω ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')) ∨
  (∃ Ω', Env.FoldArlWrapStep D Δ Γ Ω Ω' ∧ Env.realLt_m70D μ₂ Ω' Ω ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω'))

/-- **Every row gives a composite REAL step lowering the measure** (proved). -/
theorem Env.DropRow_m70D.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (hcur : i < Ω.curFrame.bindings.length)
    (h : Env.DropRow_m70D D Δ Γ μ₂ Ω i) :
    ∃ Ω', Relation.TransGen (Env.RealStepClass_m68D D Δ Γ) Ω Ω' ∧ Env.realLt_m70D μ₂ Ω' Ω := by
  rcases h with ⟨N, hN⟩ | ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, T_d, hk', hget, hQ,
      hrK, hP, hT, hdr, -⟩ | ⟨N, u, Ω₁, hfr, -, hs₁, -, heq, -, -, -, -, -, N', hN'⟩ |
      ⟨Ω', hst, hlt, -⟩ | ⟨Ω', hst, hlt, -⟩
  · obtain ⟨Ω', hst, -, -, -, -, hlt, -⟩ := hN.step hs hcur
    exact ⟨Ω', .single (.dr hst), .inl hlt⟩
  · obtain ⟨out, hat, -⟩ := Env.FoldDeadRightAt.of_deadRightAlong hs.1 hs.2.1 hget hQ hrK hk hP hT
      hk' hdr
    have hst := hat.toStep hcur
    obtain ⟨-, -, -, hlt⟩ := hst.realStep_m68D hs
    exact ⟨_, .single (.dr hst), .inl hlt⟩
  · have hcnt := hfr.openMbCount_eq_m70D heq
    have hcur₁ : i < Ω₁.curFrame.bindings.length := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        -, rfl⟩ := hfr
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    obtain ⟨Ω₂, hst, -, -, -, -, hlt, -⟩ := hN'.step hs₁ hcur₁
    exact ⟨Ω₂, .tail (.single (.rewrite hfr)) (.dr hst), .inl (by omega)⟩
  · exact ⟨Ω', .single (.dres hst), hlt⟩
  · exact ⟨Ω', .single (.arl hst), hlt⟩

/-- **The selection obligation, restated on fold drops (round m70D; open).** At an EC state, every
    fold drop (`Value.FoldDrop_m70D`) of an unrealized hidden subject of a current-frame binding
    has a realization row (`Env.DropRow_m70D`) at some current-frame binding. With
    `Env.unrealized_foldDrop_m70D` (proved) every unrealized subject has a fold drop, so this is
    the whole of the coverage obligation (`Env.realCover_of_dropSelect_m70D`).

    Verdict: **FALSE-argued** as stated (crate RFX, `reports/bc3-wD-m70.md` cp. 3: S-d with a
    mutable borrow crossed between RightForget's loan and the leaf; `hfn` of
    `SubtypeTF.RFLeaf_m69D` fails there for every target view, kernel-checked, and no other row
    applies, argued). **UNKNOWN** restricted to states without that shape: per row of the case
    split of `reports/bc3-wD-m69.md` cp. 5, re-checked in `reports/bc3-wD-m70.md`, the
    decomposition of the field typing `vs[k].toBC ≤ τ_k` along the subject's path `R'` (from
    `Sees` of the field to `¬ Sees` of `τ_k`) into the rows is not mechanized.
    Round m71D: with the WRAP-V-F rows (`Env.DropRow_m71D`, `Env.DropSelect_m71D`) crate RFX has a
    row; this statement, with round m70D's rows only, stays FALSE-argued. -/
def Env.DropSelect_m70D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (μ₂ : Env → Nat)
    (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    Ω.bindings[i]? = some (.named x, root) → i < Ω.curFrame.bindings.length →
    root.LandSubjectAt P a → a ∈ Ω.hidden → ¬ root.LandedAt D Ω P a → u.LandNode_m62D a →
    root.FoldedSpineAlong P →
    Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
    ∃ j, j < Ω.curFrame.bindings.length ∧ Env.DropRow_m70D D Δ Γ μ₂ Ω j

/-- **Assembly: the restated coverage from the selection on fold drops** (proved). -/
theorem Env.realCover_of_dropSelect_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat}
    {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m70D D Δ Γ μ₂ Ω) :
    Env.RealCover_m70D D Δ Γ (Env.realLt_m70D μ₂) Ω₀ := by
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
  obtain ⟨hsp, u, hun, hdrop⟩ := Env.unrealized_foldDrop_m70D hs.1.toWellFormed hs.2.1
    hs.2.2.2.2.2.2.2 hb hl ha hla
  obtain ⟨j, hj, hrow⟩ := hsel Ω hI hrel hn i x root P a u hb hi hl ha hla hun hsp hdrop
  exact hrow.step hs hj

/-- **The hidden phase of REAL from the selection on fold drops** (proved; the open parts are the
    two named obligations `Env.DropSelect_m70D` and `Env.RealStepKeeps_m68D`). -/
theorem Env.hiddenPhase_of_dropSelect_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {μ₂ : Env → Nat}
    {Ω₀ : Env}
    (hsel : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropSelect_m70D D Δ Γ μ₂ Ω)
    (hkeep : Env.RealStepKeeps_m68D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_cover_m70D (Env.realLt_m70D μ₂) (Env.realLt_m70D.wf μ₂)
    (Env.realCover_of_dropSelect_m70D hsel) hkeep h₀

/-! ## Task 2(c): D-RES and ARL-WRAP at a loan path, and D-RES's measure -/

/-- **D-RES from the activation guard and the rebuild, with its located write** (round m493B,
    R10.3 round I-b): `Env.FoldResFlipStep.of_activationRebuild` (`Reorg/FoldResFlip.lean`, proof
    copied verbatim so that the Reorg layer is not touched), also returning the write of the
    deactivated reservation at the whole path (the data `Env.stepFF_of_write_m493B` reads). -/
theorem Env.FoldResFlipStep.of_activationRebuildW_m493B {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hreb : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (f' : Value),
        Write vs[k] P (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) f' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldResFlipStep D Δ Γ Ω (Ω.update i out) ∧
      Write root (Q ++ .field k :: P) (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  -- the reservation's well-formedness, validity and its content's facts
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: P)
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hrC : Read root ((Q ++ .field k :: P) ++ [.loan]) v_c :=
    hrAll.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hal : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  obtain ⟨ha₁, -, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩ := hal
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrC).hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ .field k :: P) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.mem_nil_iff,
      or_false]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hancC : v_c.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrC hbot
  unfold Value.WellFormed at hnwf
  obtain ⟨-, h₂, h₃, hvc, hct, hcpf, hseq, -, hvis, hwp, hwff, hws⟩ := hnwf
  have hfc : BC.Forgettable D Δ.toBC Γh ∅ true v_c.toBC → Forgettable D Δ Γh ∅ true v_c :=
    fun hb => (Forgettable.of_toBC hD hvc halc rfl hb.change_alpha_inside hHLc
      hancC).change_alpha_inside
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hf
  have hep' : BC.Subtype D Δ.toBC Γh ∅ e τ_p := hep
  have hxwf : (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨BC.LftLe.deadLe (.emptyDead rfl), h₂, h₃, hvc, hct, hcpf, hseq,
      fun _ => ⟨(.emptyDead rfl), hs.trans hep', hfc (.subtype hs hfe.change_alpha_inside)⟩, hvis, hwp,
      hwff, hws⟩
  -- the write
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  exact ⟨out, ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, i, x, root, out, Q, T, n, αs, θ₀, τs, vs,
    ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK, hP, hrN, hwP,
    fun _ => Subtype.resLoan_flip_of_activation_frf hD hs hwm hcl hf hfc hseq hvis, hxwf,
    ⟨ha₁, BC.LftValid_none, ha₃, ha₄, halc, ha₆, ha₇, ha₈⟩,
    fun T_d hT hk' => hreb T_d hT hk' f' hwP, rfl⟩,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK⟩

/-- **D-RES at a loan path** (proved; task 2(c)). A live reservation at an `SLPathFP` path `P`
    (BC path `Q'`) of a current-binding folded field, with the activation guard (`hs`, `hwm`,
    `hcl`, `hf`) and the BC re-check of the field with the reservation's image replaced by the
    deactivated one's (`hre`, as `Env.FoldDeadRightAt.of_recheck_m69D`'s), has a D-RES step:
    `Env.FoldResFlipStep.of_activationRebuild` with the re-check transported by
    `Value.SLPathFP.write_toBC`. -/
theorem Env.FoldResFlipStep.of_loanPath_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {Q' : BC.PathElems}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty}
    {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP P Q')
    (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldResFlipStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldResFlipStep.of_activationRebuild hwf hhw hcur hget hQ₀ hrK hk hsQ.loanSpine hrN hs hwm
    hcl hf fun T_d hT hk' f' hwP => hre f'.toBC (hsQ.write_toBC hrN hwP) T_d hT hk'

/-- **ARL-WRAP at a loan path** (proved; task 2(c)): `Env.FoldArlWrapStep.of_resLoanRightRebuild`
    with the re-check given on the BC side along the loan path. -/
theorem Env.FoldArlWrapStep.of_loanPath_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {Q' : BC.PathElems} {N : Value}
    {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP P Q') (hrN : Read vs[k] P N)
    (hdead : BC.LftDead (Env.hctx Γ Ω) α') (hpc : BC.Compat D τ_p' τ_c')
    (hcf : BC.Compat D τ_c' X) (hwp : BC.Ty.WellFormed D Δ.toBC τ_p')
    (hwc : BC.Ty.WellFormed D Δ.toBC τ_c') (hwX : BC.Ty.WellFormed D Δ.toBC X)
    (hN' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) N.toBC
      (.mutLoan β' X))
    (hval : BC.LftValid (Env.hctx Γ Ω) α' ∧ BC.LftValid (Env.hctx Γ Ω) β' ∧
      τ_p'.ValidLifetimes (Env.hctx Γ Ω) ∧ τ_c'.ValidLifetimes (Env.hctx Γ Ω) ∧
      X.ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC
        (Value.activatedResLoan α' τ_p' τ_c' β' X N).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ out, Env.FoldArlWrapStep D Δ Γ Ω (Ω.update i out) :=
  Env.FoldArlWrapStep.of_resLoanRightRebuild hwf hcur hget hQ₀ hrK hk hsQ.loanSpine hrN hdead hpc
    hcf hwp hwc hwX hN' hval (fun T_d hT hk' f' hwP => hre f'.toBC (hsQ.write_toBC hrN hwP) T_d hT hk')

/-- **D-RES lowers the REAL measure with `μ₂ = rlTrueCount`** (proved): it keeps `openMbCount`
    (same content) and lowers `rlTrueCount` (one live reservation deactivated). So the `dres` row of
    `Env.DropRow_m70D` is met by any D-RES step at `μ₂ = Env.rlTrueCount`. -/
theorem Env.FoldResFlipStep.realLt_m70D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.FoldResFlipStep D Δ Γ Ω Ω') : Env.realLt_m70D Env.rlTrueCount Ω' Ω := by
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  have hcnt := h.openMbCount_eq_m70D (by simp [Value.openMbCount])
  refine .inr ⟨hcnt, ?_⟩
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrP, hwP, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  simp only [Value.rlTrueCount] at hf
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

end BorrowCheck.LLBCA

end
