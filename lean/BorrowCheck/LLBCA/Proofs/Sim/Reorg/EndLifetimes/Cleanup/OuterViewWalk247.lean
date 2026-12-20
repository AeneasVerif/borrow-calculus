module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCarry191
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.O1Class239
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover

/-!
# (O) at the unhidden views from the End's exit to every walk state (round m247A, W2 of `reports/bc3-wI-m234.md`)

`ReorgEnd.outerCurKillStepsU_exit_m234I` (`Call/Frame/O1Class239.lean`) gives (O) at the UNHIDDEN views
(`Call.Env.OuterCurKillStepsU_m234I`) at the last state of the checked End run. This file carries it
to every state of the post-phase walk:

* across the metadata End (`Env.ReorgInvariant.outerCurKillStepsU_endLifetimes_m247A`, the U-form
  twin of `Env.ReorgInvariant.outerCurKillSteps_endLifetimes`) and the closing drop
  (`Env.OuterCurKillStepsU_m234I.dropDeadHidden_m247A`, twin of `Env.OuterCurKillSteps.dropDeadHidden`):
  both keep the hidden lifetimes, so the proofs are the full-class ones with the view clause passed
  along;
* across one walk step (`Call.Env.OuterCurKillStepsU_m234I.postWalkStep_m247A`), for every kind (W,
  gated DEAD-RIGHT-F, ARL-LIFT): the step rewrites a fold anchor of binding `i` keeping its BC view;
  a borrow above the anchor keeps its BC content (`Env.CallerKillStepsV.write_le_below`), a borrow
  below it is one of the source (`EnvWrite.anchorBack_m183A` / `EnvWrite.fieldInsert_back_m163B`
  through `Env.CallerKillStepsVBelow.of_anchor_m191A` / `.of_fieldInsert_m163B`), retyped by the
  step's crossing fact when crossed: an outer crossed borrow of the class is selected by the walk
  gate's disjunct `Env.OClass` (both lifetimes unhidden, one not frozen). The chain step
  (`Value.RaiseWrap.step`) is not destructured: its borrows correspond by `Value.RaiseWrap.mbCorr` /
  `.visBack_m183A`, read off the relation as a whole, so no "keeps buried" clause is needed.

Assembled for the walk in `Call.Env.OuterCurKillStepsU_m234I.postWalk_m247A`; read by B8
(`Call/Framing/Refinement/MetadataChoice.lean`) to fill the hypothesis `hUW` of
`Env.postPhaseWalk_kit` / `Env.postPhaseWalk_walk`, whose former row
`Env.ProgressOpen.fksOuterView_m138D` owed the hidden-view half only (deleted in round m320B: that
half is vacuous, `Env.fksOuterView_of_premises_m317I`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- (O) at the unhidden views through the closing End (as
    `Env.ReorgInvariant.outerCurKillSteps_endLifetimes`; the End keeps the hidden lifetimes). -/
theorem Env.ReorgInvariant.outerCurKillStepsU_endLifetimes_m247A {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (h : Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.kill Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  rintro π_b ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hnv, hout, hα₀, hα, hαf⟩
  simp only [hK]
  rw [hhid] at hα₀ hα
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hend.visiblePath_iff π_b).mpr h)
  have hty := h π_b ℓ α₀ α σ_p_0 σ_p w
    ⟨hsrc, hnv₀, (hend.outsideCurFrame_iff π_b).mp hout, hα₀, hα, hαf⟩
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  have hctx := (BC.EndCtx.refl Ξ).kill (some α)
  have hk : BC.Ctx.Le (Ξ.killOpt (Ξ.endLft (some α))) (Ξ.killOpt (some α)) := by
    by_cases hd : BC.LftDead Ξ (some α)
    · rw [show Ξ.endLft (some α) = none from if_pos hd]
      exact BC.Ctx.Le.kill_self Ξ (some α)
    · rw [show Ξ.endLft (some α) = some α from if_neg hd]
      exact BC.Ctx.Le.refl _
  exact BC.Subtype.trans (hsubw.mono (BC.Ctx.Le.kill_self Ξ (some α)))
    ((BC.Subtype.endLifetimesCtx hD hctx hty hcbw hendw hendp hpw.closed).mono hk)
/-- (O) at the unhidden views through the closing drop of the hidden shared loans at `∅` (as
    `Env.OuterCurKillSteps.dropDeadHidden`; the drop keeps the hidden lifetimes). -/
theorem Env.OuterCurKillStepsU_m234I.dropDeadHidden_m247A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Call.Env.OuterCurKillStepsU_m234I D Δ Γ Ω) :
    Call.Env.OuterCurKillStepsU_m234I D Δ Γ Ω.dropDeadHidden := by
  rintro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c ⟨hr, hnv, hout, hα₀, hα, hαf⟩
  simp only [Env.hidden_dropDeadHidden] at hα₀ hα
  simp only [Env.hctx_dropDeadHidden]
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p c' ∧
      c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hk := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' ⟨.base hlr hr', hnv₀, hout₀, hα₀, hα, hαf⟩
  unfold HasType at hk ⊢
  rwa [hcc]
namespace Call

variable {Δ : TyVarCtx}

/-- The pairs `(α₀, a)` of (O) at the unhidden views (`Env.OuterCurKillStepsU_m234I`): both
    lifetimes unhidden, one of them not frozen. -/
def Env.OUPairs_m247A (Γ : BC.LftCtx) (Ω : Env) (α₀ a : Lifetime) : Prop :=
  α₀ ∉ Ω.hidden.toFinset ∧ a ∉ Ω.hidden.toFinset ∧ (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen)

/-- (O) at the unhidden views is `Env.CallerKillStepsV` at its pairs, in `Γ^Ω`. -/
theorem Env.OuterCurKillStepsU_m234I.toV_m247A {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterCurKillStepsU_m234I D Δ Γ Ω) :
    Env.CallerKillStepsV D Δ (Env.OUPairs_m247A Γ Ω) (LLBCA.Env.hctx Γ Ω) Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP =>
    h π_b ℓ α₀ a τ_p_0 τ_p w ⟨hr, hnv, hout, hP.1, hP.2.1, hP.2.2⟩

/-- **The walk gate selects the pairs of (O) at the unhidden views at an outer anchor** (its
    disjunct `Env.OClass`). -/
theorem Env.OUPairs_m247A.gate {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat}
    {root : Value} {Q : PathElems} {α₀ a : Lifetime} (hi : Ω.curFrame.bindings.length ≤ i)
    (h : Env.OUPairs_m247A Γ Ω α₀ a) : LLBCA.Env.WalkGate D Γ Tr Ω i root Q α₀ (some a) :=
  .inr (.inr (.inr (.inl ⟨hi, fun hm => h.1 (List.mem_toFinset.mpr hm), a, rfl,
    fun hm => h.2.1 (List.mem_toFinset.mpr hm), h.2.2⟩)))

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **(O) at the unhidden views across the rewrite of a fold anchor of binding `i`** (same header
    and type arguments, hidden lifetimes and anchor pairs kept), given the clauses below the anchor
    when it is in an outer frame: above the anchor the contents lower
    (`Env.CallerKillStepsV.write_le_below`, the anchor's BC view does not read its fields); in the
    current frame the clauses below it are vacuous. -/
theorem Env.OuterCurKillStepsU_m234I.anchorWrite_m247A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root out : Value} {Q : PathElems} (hU : Env.OuterCurKillStepsU_m234I D Δ Γ Ω)
    (hl : Ω.lookup i = some root) (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs vs' ηs ζ φ) out)
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors)
    (hin : Ω.curFrame.bindings.length ≤ i →
      Env.CallerKillStepsVBelow D Δ (Env.OUPairs_m247A Γ Ω) (LLBCA.Env.hctx Γ Ω) (Ω.update i out)
        ⟨i, Q⟩) :
    Env.OuterCurKillStepsU_m234I D Δ Γ (Ω.update i out) := by
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false h τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false h τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hV := hU.toV_m247A.write_le_below hrE hwE
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content h vs])) (by
      by_cases hlt : i < Ω.curFrame.bindings.length
      · exact Env.CallerKillStepsVBelow.of_lt_curFrame
          (by rw [EnvWrite.curFrame_length_eq hwE]; exact hlt)
      · exact hin (by omega))
  have hctx : LLBCA.Env.hctx Γ (Ω.update i out) = LLBCA.Env.hctx Γ Ω :=
    LLBCA.Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
  rw [hh] at hα₀ hα
  rw [hctx]
  exact hV π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout ⟨hα₀, hα, hfz⟩

/-- **(O) at the unhidden views across a step of the post-phase walk** (any gate `Tr`): the write
    step (any leaf, any chain: the raise's borrows correspond, `Value.RaiseWrap.mbCorr`, and its
    visible borrows stay in place, `Value.RaiseWrap.visBack_m183A`), the gated DEAD-RIGHT-F step
    (`Env.PostWalkStepDRG.anchor_m191A`) and the ARL-LIFT step (insertion kit of m163B); a crossed
    borrow of the class at an outer anchor is selected by the gate (`Env.OUPairs_m247A.gate`) and
    retyped by the step's crossing fact at `kill(a) ≥ Γ^Ω`. -/
theorem Env.OuterCurKillStepsU_m234I.postWalkStep_m247A {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : LLBCA.Env.SimInvariantCore D Δ Γ Ω)
    (hfks : LLBCA.Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hs : LLBCA.Env.PostWalkStep D Δ Γ Tr Ω Ω') (hU : Env.OuterCurKillStepsU_m234I D Δ Γ Ω) :
    Env.OuterCurKillStepsU_m234I D Δ Γ Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := LLBCA.Env.PostWalkStep.carry hinv hfks hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
      hcr, -, -, -, -, -, -, hwK, rfl, -⟩ := hs
    have hl : Ω.lookup i = some root := by simp [LLBCA.Env.lookup, hget]
    exact hU.anchorWrite_m247A hl hrK hwK hh ha fun hi =>
      Env.CallerKillStepsVBelow.of_anchor_m191A hU.toV_m247A (.base hl hrK) (.base hl hwK rfl)
        hrw.mbCorr hrw.visBack_m183A hcr (fun _ _ hP => hP.gate hi) (BC.Ctx.Le.refl _)
  · obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, -,
      hcr, rfl⟩ := hs.anchor_m191A
    have hl : Ω.lookup i = some root := by simp [LLBCA.Env.lookup, hget]
    exact hU.anchorWrite_m247A hl hrK hwK hh ha fun hi =>
      Env.CallerKillStepsVBelow.of_anchor_m191A hU.toV_m247A (.base hl hrK) (.base hl hwK rfl)
        hmc hvb hcr (fun _ _ hP => hP.gate hi) (BC.Ctx.Le.refl _)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
      X, f', hcr, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, -, -, -, rfl, -⟩ := hs
    have hl : Ω.lookup i = some root := by simp [LLBCA.Env.lookup, hget]
    exact hU.anchorWrite_m247A hl hrK hwK hh ha fun hi =>
      Env.CallerKillStepsVBelow.of_fieldInsert_m163B hk hU.toV_m247A (.base hl hrK)
        (.base hl hwK rfl) hrN hwP (Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N)
        (fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS)
        (Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N) hcr
        (fun _ _ hP => hP.gate hi) (BC.Ctx.Le.refl _)
  · /- round m332A: an AW step touches no position outside the current frame -/
    intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
    obtain ⟨hout₀, hrd, hvis, -, -, -⟩ := hs.outside_m332A hout
    have hW : LLBCA.Env.hctx Γ Ω' = LLBCA.Env.hctx Γ Ω :=
      LLBCA.Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
        (by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs.rootData; rfl)
    rw [hW]
    rw [hh] at hα₀ hα
    exact hU π_b ℓ α₀ α τ_p_0 τ_p w ⟨(hrd _).mp hr, fun hv => hnv (hvis.mpr hv), hout₀, hα₀, hα,
      hfz⟩
  · /- round m391A: a RAISE-DR step touches no position outside the current frame -/
    intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
    obtain ⟨hout₀, hrd, hvis, -, -, -⟩ := hs.outside hout
    have hW : LLBCA.Env.hctx Γ Ω' = LLBCA.Env.hctx Γ Ω :=
      LLBCA.Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
        (by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs.rootData; rfl)
    rw [hW]
    rw [hh] at hα₀ hα
    exact hU π_b ℓ α₀ α τ_p_0 τ_p w ⟨(hrd _).mp hr, fun hv => hnv (hvis.mpr hv), hout₀, hα₀, hα,
      hfz⟩
  · /- round m605B: an FF-NORM step touches no position outside the current frame -/
    intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
    obtain ⟨hout₀, hrd, hvis, -, -, -⟩ := hs.outside hout
    have hW : LLBCA.Env.hctx Γ Ω' = LLBCA.Env.hctx Γ Ω :=
      LLBCA.Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
        (by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs.rootData; rfl)
    rw [hW]
    rw [hh] at hα₀ hα
    exact hU π_b ℓ α₀ α τ_p_0 τ_p w ⟨(hrd _).mp hr, fun hv => hnv (hvis.mpr hv), hout₀, hα₀, hα,
      hfz⟩
  · /- round m620A: an RC-W step touches no position outside the current frame -/
    intro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hout, hα₀, hα, hfz⟩
    obtain ⟨hout₀, hrd, hvis, -, -, -⟩ := hs.outside hout
    have hW : LLBCA.Env.hctx Γ Ω' = LLBCA.Env.hctx Γ Ω :=
      LLBCA.Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
        (by obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hs.rootData; rfl)
    rw [hW]
    rw [hh] at hα₀ hα
    exact hU π_b ℓ α₀ α τ_p_0 τ_p w ⟨(hrd _).mp hr, fun hv => hnv (hvis.mpr hv), hout₀, hα₀, hα,
      hfz⟩

/-- **(O) at the unhidden views along the post-phase walk** (any gate). -/
theorem Env.OuterCurKillStepsU_m234I.postWalk_m247A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_w : Env} (hwalk : Relation.ReflTransGen (LLBCA.Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : LLBCA.Env.SimInvariantCore D Δ Γ Ω) (hfks : LLBCA.Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hU : Env.OuterCurKillStepsU_m234I D Δ Γ Ω) : Env.OuterCurKillStepsU_m234I D Δ Γ Ω_w := by
  induction hwalk with
  | refl => exact hU
  | tail hr hs ih =>
      obtain ⟨-, hc, hf, -⟩ := LLBCA.Env.postWalk_carry hr hinv hfks
      exact ih.postWalkStep_m247A hc hf hs

/-- **(O) at the unhidden views at the walk's first state** (after the closing End and the drop of
    the hidden shared loans at `∅`): `ReorgEnd.outerCurKillStepsU_exit_m234I` at the run's last
    state (with `Env.slotForms_m44`), then the End and the drop. No `Env.OuterViewMovingKept`. -/
theorem ReorgEnd.outerCurKillStepsU_dropExit_m247A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b Ω_f Ω' : Env} {Ω'_r : BC.Env} (hinv : LLBCA.Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (LLBCA.Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (LLBCA.Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : LLBCA.Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : LLBCA.Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  LLBCA.Env.OuterCurKillStepsU_m234I.dropDeadHidden_m247A
    (hinvf.outerCurKillStepsU_endLifetimes_m247A
      (ReorgEnd.outerCurKillStepsU_exit_m234I hinv hgroup hbatch hsteps hinvf
        LLBCA.Env.slotForms_m44) hend)

end Call

end BorrowCheck.LLBCA

end
