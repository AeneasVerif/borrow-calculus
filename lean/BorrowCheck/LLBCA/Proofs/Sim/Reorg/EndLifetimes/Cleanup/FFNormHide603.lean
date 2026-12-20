module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FFNorm574

/-!
# FF-NORM at a HIDING fold: the node step and its weaker walk interface (round m603B, FN-W)

`reports/bc3-wB-m603.md` (cp. 4). Round m574B's node step `Value.ffNorm_m574B` is stated at an
existential-free fold (`ηs = []`): there the walk interface `Value.LeafRel_m531A` lifts from the fields
to the fold. At a fold that HIDES lifetimes (`ηs ≠ []`; a flagged fold always hides, `Value.PhiFoldExists`)
the interface is FALSE at the fold itself (m564C's kernel-checked `leafRel_hiding_fails` /
`leafRel_flag_fails`: its `hide` / `phi` clauses want the hiding node verbatim at the root).
This file gives the step at ANY unanchored headed fold, with the weaker interface m564C's C4 asked for:

* `Value.MbFoldBackLeK_m126D.adtH_of_tuple_m603B` — the F‴ₕ K-rider lifts from the fields (as a tuple) to
  the fold for any hidden list (the fold's own hiding is the same before and after);
* `Value.ffNormH_m603B` — FF-NORM at any `ηs` and flag: VGE of the fields guided to `∅` (as a tuple), one
  Subtype-Adt (folded → folded, header, hidden list, anchor and flag kept), same BC view, the R10.3 node
  fact `Value.FoldedFieldsLocal`, well formed at the index, the K-rider, and the WEAK walk interface: the
  walk relation `Value.LeafRel_m531A` between the field TUPLES (every clause below the root; the root keeps
  its header, `ηs`, anchor and flag).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The F‴ₕ K-rider lifts from the fields (as a tuple) to an unanchored fold with ANY hidden list**
    (round m603B; `Value.MbFoldBackLeK_m126D.adt_of_tuple_m574B` at `ηs = []`): a hiding of the fold itself
    above a mutable borrow is the same hiding after the rewrite. -/
theorem Value.MbFoldBackLeK_m126D.adtH_of_tuple_m603B {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {ηs : List Lifetime} {φ φ' : Bool}
    (h : Value.MbFoldBackLeK_m126D D Δ Γh (.tuple vs) (.tuple vs')) :
    Value.MbFoldBackLeK_m126D D Δ Γh (.adt T n false hd τs vs ηs none φ)
      (.adt T n false hd τs vs' ηs none φ') := by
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
            cases Qf with
            | nil =>
                /- the fold itself hides: the same hiding after the rewrite -/
                obtain ⟨-, -, -, -, -, -, hη, -, -⟩ := Value.adt.inj (hrf.det (.base rfl rfl))
                exact ⟨[], e, R, T, n, hd, τs, vs', ηs, none, φ', rfl, .base rfl rfl, hη ▸ hmem⟩
            | cons e₂ Qf =>
                have hin' : (Value.tuple vs).InsideFoldedHidingIn x ch (e' :: R') :=
                  ⟨e₂ :: Qf, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ,
                    Value.read_adt_tuple_m574B.mp hrf, hmem⟩
                obtain ⟨Qf', e₃, S', Tau', n₂, αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hQ', hrf', hmem'⟩ :=
                  hb x ch hin'
                cases Qf' with
                | nil => cases hrf'.det (.base rfl rfl)
                | cons e₄ Qf' =>
                    exact ⟨e₄ :: Qf', e₃, S', Tau', n₂, αs₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hQ',
                      Value.read_adt_tuple_m574B.mpr hrf', hmem'⟩
  · cases R with
    | nil => cases hr.det (.base rfl rfl)
    | cons e R =>
        obtain ⟨R', hR'⟩ := h.2 (e :: R) name w (Value.read_adt_tuple_m574B.mp hr)
        cases R' with
        | nil => cases hR'.det (.base rfl rfl)
        | cons e' R' => exact ⟨e' :: R', Value.read_adt_tuple_m574B.mpr hR'⟩

/-- **FF-NORM at any unanchored headed fold** (round m603B; `Value.ffNorm_m574B` with the hidden list `ηs`
    general): the fields are rewritten by a VGE guided to `∅` (`vs ↦ vs'`, as a tuple VGE at `W`); the new
    fold is LLBCα-below the old one at `W` for every loan set (Subtype-Adt folded → folded: header, hidden
    list, anchor and flag kept), has the same BC view, the R10.3 node fact `Value.FoldedFieldsLocal`, is
    well formed at `W`, meets the F‴ₕ K-rider, and its fields are related by the walk interface
    `Value.LeafRel_m531A` as tuples — the weak interface at a hiding fold, where the interface between the
    folds themselves is false (m564C). -/
theorem Value.ffNormH_m603B (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} {W : BC.LftSet}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γ W)
    (hHL : ∀ k (hk : k < vs.length), vs[k].HiddenLive Γ) :
    ∃ vs' : List Value,
      Value.VGE_m123D D Δ Γ W (.tuple vs) (.tuple vs') ∧
      (∀ Λ, Subtype D Δ Γ W Λ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)) ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).toBC =
        (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).FoldedFieldsLocal D Δ Γ ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).WellFormed D Δ Γ W ∧
      Value.LeafRel_m531A D Δ Γ (.tuple vs) (.tuple vs') ∧
      Value.MbFoldBackLeK_m126D D Δ Γ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) := by
  have hwf' := hwf
  obtain ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf'
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hfold := hc2 rfl
  obtain ⟨vs', hl', hvge, hle⟩ := Values.vgeList_m574B (Δ := Δ) (Γ := Γ) hD vs
    (T_d.fieldTypesExists n αs τs (ηs.map some)) hlen
    (fun k hk => (hwf.foldedField hk).1)
    hHL
    (fun k hk hk' => by
      simpa [HasType, BC.LftCtx.killOpt] using ((hwf.foldedField hk).2 T_d hT hk').2)
  have htup : Value.VGE_m123D D Δ Γ W (.tuple vs) (.tuple vs') :=
    .tuple hl'.symm fun i hi => hvge i hi (hl' ▸ hi)
  have hwfT : (Value.tuple vs).WellFormed D Δ Γ W :=
    Values.WellFormed.of_getElem fun i hi => (hwf.foldedField hi).1
  have hlen' : vs'.length = (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
    rw [hl']; exact hlen
  refine ⟨vs', htup, fun Λ => ?_, by simp [Value.toBC], ?_, ?_,
    Value.VGE_m123D.leafRel_m531A hD htup hwfT,
    Value.MbFoldBackLeK_m126D.adtH_of_tuple_m603B (htup.riderK_m574B hD hwfT)⟩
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

end BorrowCheck.LLBCA
