module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Form transfer across a hiding Fold (S1, R27.26 §1.2)

`reports/bc3-hcs-design-v17.md` R27.26 §1.2. At a hiding Fold, the S1 subjects (`α₀ ∈ γ⃗`, or
anchored through `γ⃗`) are E2 subjects *before* the Fold. Their form, read there from BC's Fold
premise `endable(Γ, Ω)` (route (P)), is moved to the post-Fold context by
`Env.form_fold_transfer`:

* `Env.hctx_fold_le`: `Γ₀^Ω ≤ kill(Γ, γ⃗)^Ω'` for `Γ₀ = hideBase(Γ, γ⃗)`, when `Ω'` hides
  `hidden(Ω) ⧺ γ⃗` and keeps the anchor pairs of `Ω`. The plain Fold adds no anchor constraint, and
  `HideCtx` leaves `γ⃗` only reflexively constrained, so no constraint is dropped: residue
  **R-S1-XFER** (a form needing a dropped constraint between a `γ ∈ γ⃗` and a non-hidden lifetime)
  is empty at Reorg-Fold.
* `Env.form_fold_transfer`: the form transfers along it.
(Round m215B: the pre-Fold form `Env.SimInvariant.form_fold_atStep`, read from the state-local
derivation of `dead_forms`, was not reached from the top theorem and is deleted with it.) -/

/-- **Exact hidden extension equality across `Reorg-Fold`**: when `Ω'` hides `hidden(Ω) ⧺ γ⃗`,
    keeps the anchor pairs of `Ω`, and sets `Ω'.up = Ω.up ∪ upOut(Γ, γ⃗)`, the hidden extension
    is unchanged: `Env.hctx (kill(Γ, γ⃗)) Ω' = Env.hctx (hideBase Γ γ⃗) Ω`. -/
theorem Env.hctx_fold_eq {Γ : LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω Ω' : Env}
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ.live)
    (hup_sh : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hanch : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hup : Ω'.upConstraints = Ω.upConstraints ∪ HideCtx.upOut Γ γs)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) :
    Env.hctx (Γ.kill γs.toFinset) Ω' = Env.hctx (hideBase Γ γs) Ω := by
  have hlive : ∀ x, x ∈ (Γ.kill γs.toFinset).live ∨ x ∈ Ω'.hidden ↔
      x ∈ (hideBase Γ γs).live ∨ x ∈ Ω.hidden := fun x => by
    have h := congrArg (fun S => x ∈ S) (hh.kill_extend_live hmemH)
    simp only [BC.LftCtx.extend_nil_live] at h
    exact iff_of_eq h
  have hstep : ∀ a b, Env.AnchorStep Ω' a b ↔ Env.AnchorStep Ω a b := fun a b => by
    constructor
    · rintro ⟨ha, _⟩
      have ha' := (hanch _).mp ha
      exact ⟨ha', Env.mem_hidden_of_mem_anchors ha'⟩
    · rintro ⟨ha, hb⟩
      exact ⟨(hanch _).mpr ha, (hmemH _).mpr (.inl hb)⟩
  apply BC.LftCtx.ext
  · ext x
    rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff]
    exact hlive x
  · ext x
    simp only [Env.hctx_frozen, Finset.mem_union, hh.kill_frozen, hh.base_frozen, Env.frz,
      Env.reach, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro (hf | ⟨_, ζ, hζ, ht⟩)
      · exact .inl hf
      · have ht' : Relation.TransGen (Env.AnchorStep Ω) ζ x :=
          Relation.TransGen.mono (fun a b h => (hstep a b).mp h) ζ x ht
        have hxΩ : x ∈ Ω.hidden := by
          cases ht' with
          | single hs => exact hs.2
          | tail _ hs => exact hs.2
        exact .inr ⟨hxΩ, ζ, hζ, ht'⟩
    · rintro (hf | ⟨hxΩ, ζ, hζ, ht⟩)
      · exact .inl hf
      · exact .inr ⟨(hmemH x).mpr (.inl hxΩ), ζ, hζ,
          Relation.TransGen.mono (fun a b h => (hstep a b).mpr h) ζ x ht⟩
  · ext c
    rw [Env.mem_hctx_constraints, Env.mem_hctx_constraints]
    constructor
    · rintro (hc | ⟨hpa, hs⟩ | ⟨hcu, _, hlg, hnh⟩)
      · exact .inl (hh.mem_base_constraints.mpr
          ⟨(hh.mem_kill_constraints.mp hc).1, (hh.mem_kill_constraints.mp hc).2.2⟩)
      · exact .inr (.inl ⟨(hanch _).mp hpa, (hlive c.shorter).mp hs⟩)
      · rw [hup, Finset.mem_union] at hcu
        rcases hcu with hΩ | hU
        · exact .inr (.inr ⟨hΩ, hup_sh c hΩ,
            hh.base_live.mpr (hh.mem_kill_live.mp hlg).1, fun hm => hnh ((hmemH _).mpr (.inl hm))⟩)
        · obtain ⟨hcΓ, _, hne⟩ := Finset.mem_filter.mp hU
          exact .inl (hh.mem_base_constraints.mpr
            ⟨hcΓ, fun hl => hh.noIn c hcΓ (Ne.symm hne) (List.mem_toFinset.mpr hl)⟩)
    · rintro (hc | ⟨hpa, hs⟩ | ⟨hcu, hsh, hlg, hnh⟩)
      · obtain ⟨hcΓ, hlg⟩ := hh.mem_base_constraints.mp hc
        by_cases hsh : c.shorter ∈ γs
        · have hne : c.longer ≠ c.shorter := fun he => hlg (he ▸ hsh)
          have hU : c ∈ HideCtx.upOut Γ γs :=
            Finset.mem_filter.mpr ⟨hcΓ, List.mem_toFinset.mpr hsh, hne⟩
          have hlg_live : c.longer ∈ Γ.live := (Γ.liveValid c hcΓ).2
          refine .inr (.inr ⟨by rw [hup]; exact Finset.mem_union_right _ hU,
            (hmemH _).mpr (.inr hsh), hh.mem_kill_live.mpr ⟨hlg_live, hlg⟩, fun hm => ?_⟩)
          rcases (hmemH _).mp hm with hm | hm
          · exact hX c.longer hm hlg_live
          · exact hlg hm
        · exact .inl (hh.mem_kill_constraints.mpr ⟨hcΓ, hsh, hlg⟩)
      · exact .inr (.inl ⟨(hanch _).mpr hpa, (hlive c.shorter).mpr hs⟩)
      · exact .inr (.inr ⟨by rw [hup]; exact Finset.mem_union_left _ hcu,
          (hmemH _).mpr (.inl hsh), hh.mem_kill_live.mpr ⟨hh.base_live.mp hlg, hup_disj c hcu⟩,
          fun hm => ((hmemH _).mp hm).elim hnh (hup_disj c hcu)⟩)

/-- **The hidden extension only weakens across a hiding Fold / Forget-MB**: hiding `γ⃗` from
    `Γ₀ = hideBase(Γ, γ⃗)` moves `Γ₀^Ω` to a weakening `kill(Γ, γ⃗)^Ω'`, when `Ω'` hides
    `hidden(Ω) ⧺ γ⃗`, keeps the anchor pairs of `Ω`, and keeps both `Ω.up` and `upOut(Γ, γ⃗)`. -/
theorem Env.hctx_fold_le {Γ : LftCtx} {γs : List Lifetime} (hh : HideCtx Γ γs) {Ω Ω' : Env}
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ.live)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors)
    (hup : Ω.upConstraints ⊆ Ω'.upConstraints)
    (hU : HideCtx.upOut Γ γs ⊆ Ω'.upConstraints)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs) :
    BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω) (Env.hctx (Γ.kill γs.toFinset) Ω') := by
  have hlive : ∀ x, x ∈ (Γ.kill γs.toFinset).live ∨ x ∈ Ω'.hidden ↔
      x ∈ (hideBase Γ γs).live ∨ x ∈ Ω.hidden := fun x => by
    have h := congrArg (fun S => x ∈ S) (hh.kill_extend_live hmemH)
    simp only [BC.LftCtx.extend_nil_live] at h
    exact iff_of_eq h
  refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hl => hx ?_⟩
  · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hpa, hs⟩ | ⟨hcu, hsh, hlg, hnh⟩
    · obtain ⟨hcΓ, hlg⟩ := hh.mem_base_constraints.mp hc
      by_cases hsh : c.shorter ∈ γs
      · have hne : c.longer ≠ c.shorter := fun he => hlg (he ▸ hsh)
        have hUc : c ∈ HideCtx.upOut Γ γs :=
          Finset.mem_filter.mpr ⟨hcΓ, List.mem_toFinset.mpr hsh, hne⟩
        have hlg_live : c.longer ∈ Γ.live := (Γ.liveValid c hcΓ).2
        refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
          ⟨hU hUc, (hmemH _).mpr (.inr hsh), hh.mem_kill_live.mpr ⟨hlg_live, hlg⟩, fun hm => ?_⟩)))
        rcases (hmemH _).mp hm with hm | hm
        · exact hX c.longer hm hlg_live
        · exact hlg hm
      · exact .assum (Env.mem_hctx_constraints.mpr (.inl (hh.mem_kill_constraints.mpr ⟨hcΓ, hsh, hlg⟩)))
    · exact .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨hanch _ hpa, (hlive c.shorter).mpr hs⟩)))
    · exact .assum (Env.mem_hctx_constraints.mpr (.inr (.inr
        ⟨hup hcu, (hmemH _).mpr (.inl hsh),
          hh.mem_kill_live.mpr ⟨hh.base_live.mp hlg, hup_disj c hcu⟩,
          fun hm => ((hmemH _).mp hm).elim hnh (hup_disj c hcu)⟩)))
  · change x ∈ (Env.hctx (hideBase Γ γs) Ω).live
    rw [Env.hctx_live_mem_iff] at hl ⊢
    exact (hlive x).mp hl

/-- **`Env.form_fold_transfer`** (R27.26 §1.2): a form in the pre-Fold context `Γ₀^Ω` holds in the
    post-Fold context `kill(Γ, γ⃗)^Ω'`. -/
theorem Env.form_fold_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {Ω Ω' : Env}
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ.live)
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hanch : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors)
    (hup : Ω.upConstraints ⊆ Ω'.upConstraints)
    (hU : HideCtx.upOut Γ γs ⊆ Ω'.upConstraints)
    (hup_disj : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {Α : BC.LftSet} {w : Value} {τ : BC.Ty}
    (h : HasType D Δ (Env.hctx (hideBase Γ γs) Ω) Α w τ) :
    HasType D Δ (Env.hctx (Γ.kill γs.toFinset) Ω') Α w τ :=
  HasType.mono (Env.hctx_fold_le hh hX hmemH hanch hup hU hup_disj) h

end BorrowCheck.LLBCA

end
