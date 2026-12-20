module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbActLift531
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.SubtypeAtLoanSet
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRewriteLow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldedFieldsAtEmpty

/-!
# FF-NORM: the R10.3 node fact at ONE fold, on demand (round m574B, FN-0)

`reports/bc3-wB-m574.md`; design `reports/bc3-wI-m563.md` (FF-NORM), adopted corrected by
`reports/bc3-wC-m564.md` (C1: with the F‴ₕ K-rider; C5: the scope). At an existential-free
(`ηs = []`), unanchored, headed fold `K` read along a folded spine `Q` of a current-frame named
binding, every field of `K` is rewritten by a VGE guided to `∅` (`Value.vgeGuided_m123D`): the
rewrite is one LLBCα Subtype-Adt (folded → folded, header kept) at `K`'s index, BC-invisible (a
fold's view is its header), and the new fold `K'` satisfies the R10.3 node fact
`Value.FoldedFieldsLocal` (fields typed at `∅`).

* node level: `Value.ffNorm_m574B` (m564C's kernel-checked `M564C.ffNormLR`, the flag `φ` general:
  the walk interface `Value.LeafRel_m531A` only when `φ = false`, m564C's `leafRel_flag_fails`);
* `Env.FFNormStep_m564` — the environment step (m564C's statement, plus the fields' VGE, `K'`'s
  well-formedness, and a general flag);
* `Env.ffNormStep_exists_m574B` — the step exists at every such `K`;
* `Env.FFNormStep_m564.facts_m574B` — its environment facts: a Reorg-Subtype, `sim_inv`
  (`Env.RetargetFacts.updateCur` + `simInvariantCur_m144A`, F‴ₕ by `rewriteNV_m375B` with the
  rider), BC view, hidden lifetimes, anchors, caller frames, the visible dead pins;
* `Env.FFNormStep_m564.foldPassStep_m574B` — it is a step of the fold pass (`Env.FoldPassMove.cur`).

Placed below `EndLifetimes/ExitLive.lean` in the import order (no dependency on it), so that the End
exit's FN-X can import it: the rider of a VGE (`Value.VGE_m123D.riderK_m126D`) lives above
`ExitLive`, so it is re-proved here (`Value.VGE_m123D.riderK_m574B`, same proof). Proof-only; no
rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## Node level -/

theorem Value.childAt_adt_tuple_m574B {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) :
    (Value.adt T n c hd τs vs ηs ζ φ).childAt e = (Value.tuple vs).childAt e := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

theorem Value.read_adt_tuple_m574B {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {R : PathElems} {x : Value} :
    Read (Value.adt T n c hd τs vs ηs ζ φ) (e :: R) x ↔ Read (Value.tuple vs) (e :: R) x := by
  rw [Read.cons_iff, Read.cons_iff, Value.childAt_adt_tuple_m574B]

/-- **The walk interface lifts from the fields (as a tuple) to an unflagged, unanchored fold hiding
    nothing, header kept** (m564C's `leafRel_adt_of_tuple`). -/
theorem Value.LeafRel_m531A.adt_of_tuple_m574B {Δ : TyVarCtx} {Γh : BC.LftCtx} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    (h : Value.LeafRel_m531A D Δ Γh (.tuple vs) (.tuple vs')) :
    Value.LeafRel_m531A D Δ Γh (.adt T n false hd τs vs [] none false)
      (.adt T n false hd τs vs' [] none false) where
  mb := fun R ℓ α₀ α τ_p_0 τ_p w' hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨w, hrw, ht⟩ := h.mb (e :: R) ℓ α₀ α τ_p_0 τ_p w'
          (Value.read_adt_tuple_m574B.mp hr)
        exact ⟨w, Value.read_adt_tuple_m574B.mpr hrw, ht⟩
  sb := fun R ℓ α₀ τ₀ α τ hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        exact Value.read_adt_tuple_m574B.mpr
          (h.sb (e :: R) ℓ α₀ τ₀ α τ (Value.read_adt_tuple_m574B.mp hr))
  var := fun R name w hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        exact Value.read_adt_tuple_m574B.mpr (h.var (e :: R) name w (Value.read_adt_tuple_m574B.mp hr))
  rb := fun R res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨τs₀, hr₀⟩ := h.rb (e :: R) res ℓ α₀ α τ_p τs₁ β₀ β τ_f_0 τ_f
          (Value.read_adt_tuple_m574B.mp hr)
        exact ⟨τs₀, Value.read_adt_tuple_m574B.mpr hr₀⟩
  pmb := fun R ℓ α₀ β τ_p_0 τ_p τ_c u hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨τ_c₀, hr₀⟩ := h.pmb (e :: R) ℓ α₀ β τ_p_0 τ_p τ_c u
          (Value.read_adt_tuple_m574B.mp hr)
        exact ⟨τ_c₀, Value.read_adt_tuple_m574B.mpr hr₀⟩
  phi := fun R T' n' cons hdr τs' vs'' ηs ζ hr => by
    cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        exact Value.read_adt_tuple_m574B.mpr
          (h.phi (e :: R) T' n' cons hdr τs' vs'' ηs ζ (Value.read_adt_tuple_m574B.mp hr))
  hide := fun R T' n' hdr τs' vs'' ηs ζ φ hr hη => by
    cases R with
    | nil =>
        cases hr.det (.base rfl rfl)
        exact absurd rfl hη
    | cons e R =>
        exact Value.read_adt_tuple_m574B.mpr
          (h.hide (e :: R) T' n' hdr τs' vs'' ηs ζ φ (Value.read_adt_tuple_m574B.mp hr) hη)
  res := fun r hr => by
    have h' := h.res r (by simpa [Value.resFalseLoans] using hr)
    simpa [Value.resFalseLoans] using h'
  anchors := fun Γa => by
    have ha := h.anchors Γa
    simp only [Value.AnchorsDead, Value.AnchorsContained] at ha ⊢
    exact ⟨fun hd => ⟨hd.1, ha.1 hd.2⟩, ha.2⟩
  folds := by
    obtain ⟨L, L', M, h1, h2, h3, h4⟩ := h.folds
    refine ⟨([], none) :: L, ([], none) :: L', M, ?_, ?_, ?_, ?_⟩
    · simp only [Value.folds] at h1 ⊢
      exact h1.cons _
    · simp only [Value.folds] at h2 ⊢
      exact h2.cons _
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rfl
      · exact h3 f hf
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rfl
      · exact h4 f hf
  counts := by
    have hc := h.counts
    simp only [Value.openMbCount, Value.rlFreeCount] at hc ⊢
    exact hc

/-- **The F‴ₕ K-rider lifts from the fields (as a tuple) to an unanchored fold hiding nothing**
    (m564C's `riderK_adt_of_tuple`; any flag). -/
theorem Value.MbFoldBackLeK_m126D.adt_of_tuple_m574B {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {φ φ' : Bool} (h : Value.MbFoldBackLeK_m126D D Δ Γh (.tuple vs) (.tuple vs')) :
    Value.MbFoldBackLeK_m126D D Δ Γh (.adt T n false hd τs vs [] none φ)
      (.adt T n false hd τs vs' [] none φ') := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨R', w, hR', htr, hb⟩ := h.1 (e :: R) ℓ α₀ a τ_p_0 τ_p w'
          (Value.read_adt_tuple_m574B.mp hr)
        cases R' with
        | nil => cases hR'.det (.base rfl rfl)
        | cons e' R' =>
            refine ⟨e' :: R', w, Value.read_adt_tuple_m574B.mpr hR', htr, fun x ch hin => ?_⟩
            obtain ⟨Qf, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hrf, hmem⟩ := hin
            have hin' : (Value.tuple vs).InsideFoldedHidingIn x ch (e' :: R') := by
              cases Qf with
              | nil =>
                  cases hrf.det (.base rfl rfl)
                  simp at hmem
              | cons e₂ Qf =>
                  exact ⟨e₂ :: Qf, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
                    Value.read_adt_tuple_m574B.mp hrf, hmem⟩
            obtain ⟨Qf, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hrf, hmem⟩ := hb x ch hin'
            cases Qf with
            | nil => cases hrf.det (.base rfl rfl)
            | cons e₂ Qf =>
                exact ⟨e₂ :: Qf, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
                  Value.read_adt_tuple_m574B.mpr hrf, hmem⟩
  · cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨R', hR'⟩ := h.2 (e :: R) name w (Value.read_adt_tuple_m574B.mp hr)
        cases R' with
        | nil => cases hR'.det (.base rfl rfl)
        | cons e' R' => exact ⟨e' :: R', Value.read_adt_tuple_m574B.mpr hR'⟩

/-- **Every VGE of a well-formed value meets the F‴ₕ K-rider** (round m574B: round m126D's
    `Value.VGE_m123D.riderK_m126D`, re-proved verbatim below `ExitLive` in the import order; it
    reads only the VGE core lemmas of `HidingShapesVGECore531.lean`). -/
theorem Value.VGE_m123D.riderK_m574B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    (hwf : v.WellFormed D Δ Γ A) : Value.MbFoldBackLeK_m126D D Δ Γ v v' := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => ?_, fun R name w hr => ?_⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    obtain ⟨A'', w, rfl, hvw⟩ := Value.VGE_m123D.inv_mutBorrow hvx
    obtain ⟨Αx, hxwf⟩ := hwf.read hrx hD
    have hxw := (hxwf.weak hD).toBCWF
    simp only [Value.toBC] at hxw
    have hdown := hvw.viewDown hD (BC.Ty.WellFormed.mutBorrow_iff.mp hxw).2.2.1
    refine ⟨R, w, hrx, fun τ hτ => .trans (BC.Subtype.kill_mono (some a) hdown) hτ,
      fun _ _ hin => ?_⟩
    obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hrf, hη⟩ := hin
    have hne : ηs ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    obtain ⟨A₁, y, hry, hvy⟩ := Value.VGE_m123D.read_fwd Q_f h hrf
    rw [Value.VGE_m123D.inv_hiding hne hvy] at hry
    exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hR, hry, hη⟩
  · obtain ⟨A', x, hrx, hvx⟩ := Value.VGE_m123D.read_back R h hr
    exact ⟨R, by rw [← Value.VGE_m123D.inv_var hvx]; exact hrx⟩

/-- **Pointwise VGE of a list of values guided to `∅`** against a list of targets (m563I's
    `vgeList`). -/
theorem Values.vgeList_m574B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {W : BC.LftSet} :
    ∀ (vs : List Value) (Fs : List BC.Ty), vs.length = Fs.length →
      (∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ W) →
      (∀ k (hk : k < vs.length), vs[k].HiddenLive Γ) →
      (∀ k (hk : k < vs.length) (hk' : k < Fs.length),
        BC.Subtype D Δ.toBC Γ W vs[k].toBC Fs[k]) →
      ∃ vs' : List Value, vs'.length = vs.length ∧
        (∀ k (hk : k < vs.length) (hk' : k < vs'.length), Value.VGE_m123D D Δ Γ W vs[k] vs'[k]) ∧
        (∀ k (hk' : k < vs'.length) (hkF : k < Fs.length),
          BC.Subtype D Δ.toBC Γ ∅ vs'[k].toBC Fs[k])
  | [], _, _, _, _, _ => ⟨[], rfl, fun k hk => by simp at hk, fun k hk => by simp at hk⟩
  | v :: vs, [], h, _, _, _ => by simp at h
  | v :: vs, F :: Fs, hlen, hwf, hhl, hsub => by
      have hwf0 : v.WellFormed D Δ Γ W := hwf 0 (by simp)
      obtain ⟨v', hv, hle⟩ := Value.vgeGuided_m123D hD hwf0 (hhl 0 (by simp))
        (hsub 0 (by simp) (by simp))
      obtain ⟨vs', hl', hvs, hles⟩ := Values.vgeList_m574B hD vs Fs (by simpa using hlen)
        (fun k hk => hwf (k + 1) (by simpa using hk))
        (fun k hk => hhl (k + 1) (by simpa using hk))
        (fun k hk hk' => hsub (k + 1) (by simpa using hk) (by simpa using hk'))
      refine ⟨v' :: vs', by simp [hl'], fun k hk hk' => ?_, fun k hk' hkF => ?_⟩
      · cases k with
        | zero => simpa using hv
        | succ k => simpa using hvs k (by simpa using hk) (by simpa using hk')
      · cases k with
        | zero => simpa using hle
        | succ k => simpa using hles k (by simpa using hk') (by simpa using hkF)

/-- **FF-NORM at one fold** (round m574B; m563I's `ffNorm` with m564C's interface `ffNormLR`, the
    flag general): at an existential-free (`ηs = []`), unanchored, headed fold well formed at `W`
    whose fields' hidden lifetimes are live, the fields are rewritten by a VGE guided to `∅`
    (`vs ↦ vs'`, as a tuple VGE at `W`); the new fold is LLBCα-below the old one at `W` for every loan
    set (Subtype-Adt folded → folded, header kept), has the same BC view, the R10.3 node fact
    `Value.FoldedFieldsLocal`, is well formed at `W`, meets the F‴ₕ K-rider, and — when unflagged —
    the walk interface `Value.LeafRel_m531A`. -/
theorem Value.ffNorm_m574B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} {W : BC.LftSet}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).WellFormed D Δ Γ W)
    (hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive Γ) :
    ∃ vs' : List Value,
      Value.VGE_m123D D Δ Γ W (.tuple vs) (.tuple vs') ∧
      (∀ Λ, Subtype D Δ Γ W Λ (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
        (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)) ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).toBC =
        (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).toBC ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).FoldedFieldsLocal D Δ Γ ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).WellFormed D Δ Γ W ∧
      (φ = false → Value.LeafRel_m531A D Δ Γ (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
        (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)) ∧
      Value.MbFoldBackLeK_m126D D Δ Γ (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
        (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) := by
  have hwf' := hwf
  obtain ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hfold := hc2 rfl
  obtain ⟨vs', hl', hvge, hle⟩ := Values.vgeList_m574B (Δ := Δ) (Γ := Γ) hD vs
    (T_d.fieldTypesExists n αs τs ([].map some)) hlen
    (fun k hk => (hwf.foldedField hk).1)
    hHL
    (fun k hk hk' => by
      simpa [HasType, BC.LftCtx.killOpt] using ((hwf.foldedField hk).2 T_d hT hk').2)
  have htup : Value.VGE_m123D D Δ Γ W (.tuple vs) (.tuple vs') :=
    .tuple hl'.symm fun i hi => hvge i hi (hl' ▸ hi)
  have hwfT : (Value.tuple vs).WellFormed D Δ Γ W :=
    Values.WellFormed.of_getElem fun i hi => (hwf.foldedField hi).1
  have hlen' : vs'.length = (T_d.fieldTypesExists n αs τs ([].map some)).length := by
    rw [hl']; exact hlen
  refine ⟨vs', htup, fun Λ => ?_, by simp [Value.toBC], ?_, ?_, fun hφ => ?_,
    Value.MbFoldBackLeK_m126D.adt_of_tuple_m574B (htup.riderK_m574B hD hwfT)⟩
  · refine .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
      (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
      hl'.symm (fun j hj => (hvge j hj (hl' ▸ hj)).subtype _)
      (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn, hfold.1,
        fieldsσ_of_fieldTypesExists (fun τf hτf j hj hj' => by
          subst hτf
          simpa [BC.LftCtx.killOpt] using BC.Subtype.of_empty_alpha (hle j hj hj'))⟩)
    · cases h; cases h'
      exact ⟨rfl, .reflOld rfl⟩
  · intro T' n' αs' θ' τs' vs'' ηs' ζ' φ' T_d' heq hT' k hk hk'
    cases heq
    obtain rfl := hT.unique hT'
    simpa [HasType, BC.LftCtx.killOpt] using hle k hk hk'
  · refine ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, ?_, ?_, ?_, ?_, hτwf⟩
    · simpa using hlen'
    · intro k hk hk'
      have hk₀ : k < vs.length := hl' ▸ hk
      have hc := hcompat k hk₀ (by simpa using hk')
      have hcv := (hvge k hk₀ hk).compat hD (hwf.foldedField hk₀).1
      simp only [CompatType] at hc ⊢
      exact BC.Compat.trans (BC.Compat.symm hcv) hc
    · intro _ k hk hk'
      simpa [HasType, BC.LftCtx.killOpt] using BC.Subtype.of_empty_alpha (Α := W)
        (hle k hk (by simpa using hk'))
    · exact Values.WellFormed.of_getElem fun k hk =>
        (hvge k (hl' ▸ hk) hk).wf hD (hwf.foldedField (hl' ▸ hk)).1 (hHL k (hl' ▸ hk))
  · subst hφ
    exact Value.LeafRel_m531A.adt_of_tuple_m574B (Value.VGE_m123D.leafRel_m531A hD htup hwfT)

/-! ## The environment step -/

/-- Proof-only (round m574B, FN-0; m564C's `Env.FFNormStep_m564`, with the fields' VGE, the new
    fold's well-formedness and a general flag — the walk interface `Value.LeafRel_m531A` only when
    unflagged): **FF-NORM at the fold `K` read at the folded spine `Q` of the current-frame named
    binding `i`**: `K` existential-free (`ηs = []`), unanchored, headed; its fields `vs` rewritten
    by a VGE at `K`'s index (as a tuple) into `vs'`, the new fold `K'` Subtype-below `K` at that
    index for every loan set, with `K`'s BC view, the R10.3 node fact, well formed at the index, the
    F‴ₕ K-rider; the binding updated. -/
def Env.FFNormStep_m564 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat) (Ω Ω' : Env) :
    Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs vs' : List Value) (φ : Bool),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs [] none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) out ∧
    Value.VGE_m123D D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.tuple vs) (.tuple vs') ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ
      (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).toBC ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).FoldedFieldsLocal D Δ (Env.hctx Γ Ω) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    (φ = false → Value.LeafRel_m531A D Δ (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)) ∧
    Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) ∧
    Ω' = Ω.update i out

/-- **FF-NORM exists at every existential-free, unanchored, headed fold on a folded spine of a
    current-frame named binding** (round m574B, FN-0): `Value.ffNorm_m574B` at the fold's index
    (well-formedness by `Value.WellFormed.read_at_spine`, the fields' hidden lifetimes live in
    `Env.hctx`). The new fold, its write and its facts are returned with the step. -/
theorem Env.ffNormStep_exists_m574B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {φ : Bool} (hcur : i < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs [] none φ)) :
    ∃ (vs' : List Value) (out : Value),
      Write root Q (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) out ∧
      Value.VGE_m123D D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.tuple vs) (.tuple vs') ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).FoldedFieldsLocal D Δ
        (Env.hctx Γ Ω) ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      Env.FFNormStep_m564 D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive (Env.hctx Γ Ω) := fun k hk η hη => by
    have hEk : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
      .base hl (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl)))
    exact (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEk.hidden_subset η hη))
  obtain ⟨vs', htup, hsub, hto, hloc, hwf', hlr, hrider⟩ := Value.ffNorm_m574B hD hwfK hHL
  obtain ⟨out, hwK⟩ := read_write_exists hrK (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)
  exact ⟨vs', out, hwK, htup, hloc, hwf', x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', φ, hcur, hget,
    hQ, hrK, hwK, htup, hsub, hto, hloc, hwf', hlr, hrider, rfl⟩

/-- **The environment facts of FF-NORM** (round m574B, FN-0): one Reorg-Subtype (the fold's
    Subtype-Adt lifted to the binding by `Subtype.congr_of_toBC_eq_at_m109C`, every other binding
    by reflexivity), `sim_inv` of the target (`Env.RetargetFacts.updateCur`,
    `Env.RetargetFacts.simInvariantCur_m144A`; F‴ₕ by `Env.FksViewHidUnprot_m112D.rewriteNV_m375B`
    with the K-rider — nothing below a fold is visible), the BC view, the hidden lifetimes and
    anchors, the caller-frame facts (`Call.Env.FoldPassFramed`, the outer frames), and the visible
    dead pins of the fold pass. -/
theorem Env.FFNormStep_m564.facts_m574B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (h : Env.FFNormStep_m564 D Δ Γ₀ i Ω Ω') :
    Reorg D Δ Γ₀ Ω Γ₀ Ω' ∧ Env.SimInvariant D Δ Γ₀ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧ Call.Env.FoldPassFramed Ω Ω' ∧
      Ω'.outFrames = Ω.outFrames ∧
      ∀ A : Lifetime → Prop, Env.DeadVisiblePinnedP A Ω → Env.DeadVisiblePinnedP A Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', φ, hcur, hget, hQ, hrK, hwK, htup, hsub, hto,
    -, hwfK', -, hrider, rfl⟩ := h
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ₀ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs [] none φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' [] none φ)
      (Ω.update i out) := .base hl hwK rfl
  /- the Reorg-Subtype at the fold, lifted to the binding -/
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset (hsub Ω.loanSet)
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK := halRoot.read hrK
  have halK' : (Value.adt T n false (some (αs, θ₀)) τs vs' [] none φ).AllValidLifetimes Γh := by
    have h0 := halK
    simp only [Value.AllValidLifetimes] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
      htup.valid (Γ' := Γh) (show (Value.tuple vs).AllValidLifetimes Γh from h0.2.2.2.2)⟩
  have halOut := halRoot.write hwK halK'
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hacK : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).ACKept
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) := fun {Γa} hd => by
    have ha := htup.anchors Γa
    simp only [Value.AnchorsDead, Value.AnchorsContained] at ha hd ⊢
    exact ⟨⟨hd.1, ha.1 hd.2⟩, ha.2⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwK.acKept hrK hQ.bot_not_mem hacK)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancE : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update i out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto'
  have hresK : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).ResKept
      (.adt T n false (some (αs, θ₀)) τs vs' [] none φ) := fun r hr => by
    have h' := htup.resKept r (by simpa [Value.resFalseLoans] using hr)
    simpa [Value.resFalseLoans] using h'
  have hres : root.ResKept out := Write.resKept_of_kept hwK hrK hresK
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- nothing below the fold is visible -/
  have hnvK : ∀ (e : PathElem) (S : PathElems), ¬ root.VisibleAlong (Q ++ e :: S) := fun e S hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    simp [Value.visibleChildAt] at hd
  /- F‴ₕ of the target -/
  have hp2V₀ : Env.CurHiddenPinned2V Γ₀ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2
    refine hsrc.rewriteNV_m375B hp2 hp2V₀ (Value.WellFormed.cons_hidden hD hwfRoot) hcur hget
      (fun a => by rw [hhid]) (fun p => by rw [hancE]) hQ ?_ hrK hwK hrider
    intro R' ℓ α₀ α τ_p_0 τ_p w hr
    cases R' with
    | nil => cases hr.det (.base rfl rfl)
    | cons e S => exact hnvK e S
  have hpin2V : Env.CurHiddenPinned2V Γ₀ (Ω.update i out) := by
    have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length := hf.curLen
    have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
      rw [Env.bindings_update Ω i out hget]
      exact List.getElem?_set_ne (Ne.symm hj)
    have hrev := Write.reverse_tuD hwK hrK
    refine hp2V₀.transport ?_ (fun a ha => hhid ▸ ha)
      (Env.prot_congr rfl hhid.symm hancE.symm).subset
    rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x', root', hb', hal'⟩ ha'
    have hrd : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
      cases hr with
      | base hl' hrd =>
          have hlk : (Ω.update i out).lookup pos = some root' := by simp [Env.lookup, hb']
          rw [Option.some.inj (hl'.symm.trans hlk)] at hrd
          exact hrd
    obtain ⟨⟨b₀, v⟩, hsb, hb₀, -, hsub, -⟩ :=
      List.Forall₂.exists_of_getElem?_right hb.forall₂ hb'
    simp only at hb₀
    subst hb₀
    have hvl : v.VmlLive (Env.hctx Γ₀ Ω) :=
      VmlLive.of_allValidLifetimes (hwf.allLive _ (List.mem_of_getElem? hsb))
    have hc : Ω.chain a = (Ω.update i out).chain a := Env.chain_congr hhid.symm hancE.symm a
    obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
      by_cases hpos : pos = i
      · subst hpos
        obtain rfl : root = v := by
          rw [hget] at hsb
          exact (Prod.mk.inj (Option.some.inj hsb)).2
        obtain rfl : out = root' := by
          rw [Env.bindings_update Ω pos out hget,
            List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
          exact (Prod.mk.inj (Option.some.inj hb')).2
        by_cases hpre : Q <+: P'
        · obtain ⟨R, rfl⟩ := hpre
          obtain ⟨R', w₁, hrN', -⟩ := hrider.1 R ℓ α₀ a τ_p_0 τ_p w' (Read.down_m18 hwK.readback hrd)
          exact ⟨Q ++ R', w₁, hrK.append hrN'⟩
        · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrd hpre
          rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
          · exact ⟨P', w', hrn'⟩
          · obtain ⟨w₁, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
            exact ⟨P', w₁, hrn'⟩
      · rw [hrest pos hpos, hsb] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨P', w', hrd⟩
    obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
      (hsub.pinOriginW (fun η => η = a ∨ η ∈ (Ω.update i out).chain a) hvl).2
        P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd
        (fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => hal' Q₁ e₁ Q₂ u₁ hP hu₁ hblk.1)
    have hkeep := hb.keep_of_resKept hinv.toNoP3 hf.res pos _ v root' hsb hb'
    have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
      refine ⟨x', v, hsb, fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => ?_⟩
      rw [hc] at hblk
      by_cases hid : u₁.resLoanId = none
      · exact hpP₂ Q₁ e₁ Q₂ u₁ hP hu₁ ⟨hblk, hid⟩
      · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
        obtain ⟨R₁, e', R₂, u'', hR, hu', hr'⟩ := hrl r ⟨Q₁, e₁, Q₂, u₁, hP, hu₁, hr⟩
        exact hkeep r Q₁ R₁ u₁ u'' hu₁ (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
          (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u'' hR hu'))
    have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
      .base (by simp [Env.lookup, hsb]) hrP₁
    have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
      .base (by simp [Env.lookup, hsb]) hrP₂
    have hpath := hwf.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl
    have hPeq : P₁ = P₂ := (congrArg Path.projs hpath).symm
    subst hPeq
    have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
      intro hout
      apply hnotcur
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [hlen]
    cases EnvRead.det hr₁ hr₂
    exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva) (hpin2V := hpin2V)
  /- the caller-frame facts: the write is below nothing visible above the fold, current frame -/
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrK hwK (fun h => absurd h (Nat.not_le.mpr hcur))
      hQ.var_bot_not_mem.1 hrider.2
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  refine ⟨hreorg, hinv', htoE, hhid, hancE, hfr, hout, fun A hdvp => ?_⟩
  exact hdvp.write_noVisibleBelow hwE (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      simp [Value.visibleChildAt] at hd)
    (fun _ _ _ _ _ he => by cases he)

/-- **FF-NORM is a step of the fold pass** (round m574B, FN-0; `Env.FoldPassMove.cur`): the facts of
    `Env.FFNormStep_m564.facts_m574B`; the pass's caller-frame carry by the outer frames; the R10.3
    conjunct from the target's invariant (`Env.ffOrBS_m533B`). -/
theorem Env.FFNormStep_m564.foldPassStep_m574B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.FFNormStep_m564 D Δ Γ₀ i Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' := by
  obtain ⟨hreorg, hinv', htoE, hhid, hancE, hfr, hout, hdv⟩ := h.facts_m574B hinv
  have hdvp' := hdv A hdvp
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω Ω' :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr⟩
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
    rfl
  exact ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE]) hu).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩

end BorrowCheck.LLBCA

end
