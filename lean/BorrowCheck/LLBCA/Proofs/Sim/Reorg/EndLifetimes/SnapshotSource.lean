module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FoldPassBad
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndPins

/-!
# The snapshot regions are outside `γs ∪ hidden` (R0′ item 3)

The snapshot route bounds a crossed promise's region at `M`'s image by a region `y` of a BC type
read off a header-ful ancestor (its field type, composed with `BC.SubtypeTF.loan_snapshot` down
the spine). This file proves the part that does not depend on that chain: a lifetime that a named
binding shows to BC (`Value.toBC`) is outside `γs ∪ hidden` (`Env.FoldHidden`) at the fold pass,
so it is a snapshot bound (`Env.SnapBelow`):

* in an outer frame, by `outer_frozen` (`Env.OuterFrozen`) and `hidden_wf`: it is frozen in `Γ`,
  and `γs` is not frozen (`HideCtx`) — `Env.not_foldHidden_of_outer`;
* in the current frame, by `hval` (`AllValidLifetimes (kill(Γ, γs))` of the binding's view) and
  `hidden_wf` — `Env.not_foldHidden_of_valid`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {Γ : LftCtx} {γs : List Lifetime} {Ω : Env}

/-- **Outer frames**: a lifetime BC sees in an outer-frame binding is neither in `γs` nor hidden. -/
theorem Env.not_foldHidden_of_outer (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hof : Env.OuterFrozen (hideBase Γ γs) Ω) {x : String} {v : Value}
    (hm : (BC.Binder.named x, v) ∈ Ω.outFrames.bindings) {y : Lifetime}
    (hy : y ∈ v.toBC.lifetimes) : ¬ Env.FoldHidden γs Ω y := by
  have hfz := hof x v hm (Finset.mem_union_left _ hy)
  obtain ⟨i, -, hget⟩ := Env.mem_outFrames_bindings_iff.mp hm
  have hnh : y ∉ Ω.hidden := fun hh' => by
    have h' : y ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh', hy⟩
    rw [hhw.2.2.1 x v (List.mem_of_getElem? hget)] at h'
    simp at h'
  rw [Env.hctx_frozen, Finset.mem_union, hh.base_frozen] at hfz
  rintro (hγ | hhid)
  · rcases hfz with hfz | hfz
    · have h' : y ∈ γs.toFinset ∩ Γ.frozen := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hfz⟩
      rw [hh.notFrozen] at h'
      simp at h'
    · exact hnh (List.mem_toFinset.mp (Env.frz_subset_hidden _ Ω hfz))
  · exact hnh hhid

/-- **Current frame**: a lifetime BC sees in a binding whose view is valid in `kill(Γ, γs)`
    (`hval`) is neither in `γs` nor hidden. -/
theorem Env.not_foldHidden_of_valid (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    {x : String} {v : Value} (hm : (BC.Binder.named x, v) ∈ Ω.bindings)
    (hval : v.toBC.ValidLifetimes (Γ.kill γs.toFinset)) {y : Lifetime}
    (hy : y ∈ v.toBC.lifetimes) : ¬ Env.FoldHidden γs Ω y := by
  have hl := BC.Ty.ValidLifetimes.live_of_mem _ hval hy
  obtain ⟨-, hnγ⟩ := hh.mem_kill_live.mp hl
  rintro (hγ | hhid)
  · exact hnγ hγ
  · have h' : y ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hhid, hy⟩
    rw [hhw.2.2.1 x v hm] at h'
    simp at h'

/-- **A region below a snapshot region is a snapshot bound.** -/
theorem Env.snapBelow_of_le {Θ : LftCtx} {Sh : Lifetime → Prop} {x : Lifetime}
    {y : Option Lifetime} (hle : BC.LftLe Θ (some x) y) (hy : ∀ y', y = some y' → ¬ Sh y') :
    Env.SnapBelow Θ Sh x :=
  ⟨y, hle, hy⟩

/-- A target outside every fold hiding `α₀`'s chain: the existentials of a fold above it are
    neither `α₀` nor in its chain. -/
theorem Env.existential_not_chain {π π_f : Path} {α₀ : Lifetime} {e : PathElem} {S : PathElems}
    {Tau : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hpos : π_f.pos = π.pos)
    (hprojs : π.projs = π_f.projs ++ e :: S)
    (hK : EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ))
    (hnot : ¬ Ω.InsideFoldedHidingChain π α₀) {η : Lifetime} (hη : η ∈ ηs) :
    η ≠ α₀ ∧ η ∉ Ω.chain α₀ :=
  ⟨fun he => hnot ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hK, .inl (he ▸ hη)⟩,
    fun hc => hnot ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hK, .inr ⟨η, hη, hc⟩⟩⟩

/-- **`existentialRegion_not_bad`** (R27.8.2): a region below a hidden lifetime `η` that no
    anchor pair reaches (an existential of an unanchored fold), and which is neither the target's
    `α₀` nor in its chain (the target is not `InsideFoldedHidingChain`,
    `Env.existential_not_chain`), is not bad for the NORM of `MB(α₀, some a)` (`a ≤ α₀`).
    A live lower bound of `η` is `η` itself (`Env.liveLe_hidden_cases`), and `η ≤ a ≤ α₀` puts `η`
    in `{α₀} ∪ chain(α₀)` (`Env.hidden_le_chain`). -/
theorem Env.existentialRegion_not_bad {Γ : LftCtx} (hhw : Env.HiddenWf Γ Ω) {η α₀ a : Lifetime}
    (hη : η ∈ Ω.hidden) (hna : ∀ z, (z, η) ∉ Ω.anchors)
    (hα₀_up : ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some α₀))
    (haα : BC.LftLe (Env.hctx Γ Ω) (some a) (some α₀)) (hnot : η ≠ α₀ ∧ η ∉ Ω.chain α₀)
    {x : Option Lifetime} (hx : BC.LftLe (Env.hctx Γ Ω) x (some η)) :
    ¬ BC.NormBad (Env.hctx Γ Ω) a x := by
  rintro ⟨γ, hγ, hγa, hγx⟩
  have hlast : ∀ {z : Lifetime}, Relation.TransGen (Env.AnchorStep Ω) z η → False := by
    intro z hz
    cases hz with
    | single h => exact hna z h.1
    | tail _ h => exact hna _ h.1
  have hγη : γ = η := by
    rcases Env.liveLe_hidden_cases hhw hη (hγx.trans hx) with hd | hp | ⟨ζ, hζ, -, hr⟩
    · cases hd with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact absurd hγ hn
    · obtain ⟨z, -, hz⟩ := Env.mem_reach.mp hp
      exact (hlast hz).elim
    · cases hζ
      rcases Relation.ReflTransGen.cases_tail hr with he | ⟨w, -, hw⟩
      · exact he.symm
      · exact (hna w hw.1).elim
  subst hγη
  have hnh : ∀ ζ ∈ Γ.lifetimes, ζ ∉ Ω.hidden := fun ζ hζ hh => by
    have h' : ζ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hζ⟩
    rw [hhw.2.1] at h'
    simp at h'
  have key : ∀ {u v : Option Lifetime}, BC.LftLe (Env.hctx Γ Ω) u v →
      BC.LftLe (Env.hctx Γ Ω) v (some α₀) →
      ∀ ζ, u = some ζ → ζ ∈ Ω.hidden →
        ∃ θ, v = some θ ∧ θ ∈ Ω.hidden ∧ Relation.ReflTransGen (Env.ChainStep Ω) ζ θ := by
    intro u v h
    induction h with
    | refl he =>
        intro _ ζ hζ hζh
        exact ⟨ζ, he ▸ hζ, hζh, .refl⟩
    | @assum c₁ c₂ hc =>
        intro hrest ζ hζ hζh
        cases hζ
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact absurd hζh (hnh _ (Finset.mem_union_left _ (Γ.liveValid _ hc).1))
          · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
            obtain ⟨⟨p, hp, hpe⟩, -⟩ := hc
            have hanc : (c₁, c₂) ∈ Ω.anchors := by
              have := (List.mem_filter.mp hp).1
              cases hpe
              exact this
            exact ⟨c₂, rfl, Env.mem_hidden_of_mem_anchors hanc, .single ⟨hanc, hζh⟩⟩
        · exact absurd hrest (hα₀_up ⟨c₁, c₂⟩ (Env.mem_hctxUp.mp hc).1)
    | @trans u m v h₁ h₂ ih₁ ih₂ =>
        intro hvα ζ hζ hζh
        obtain ⟨θ₁, hθ₁, hθ₁h, hr₁⟩ := ih₁ (h₂.trans hvα) ζ hζ hζh
        obtain ⟨θ₂, hθ₂, hθ₂h, hr₂⟩ := ih₂ hvα θ₁ hθ₁ hθ₁h
        exact ⟨θ₂, hθ₂, hθ₂h, hr₁.trans hr₂⟩
    | deadLe hd =>
        intro _ ζ hζ hζh
        subst hζ
        cases hd with
        | dead he hn =>
            cases he
            exact absurd ((Env.hctx_live_mem_iff Γ Ω ζ).mpr (.inr hζh)) hn
        | emptyDead he => cases he
  obtain ⟨θ, hθ, -, hr⟩ := key (hγa.trans haα) (.reflOld rfl) γ rfl hη
  cases hθ
  rcases Relation.ReflTransGen.cases_head hr with he | ⟨c, hc, hcr⟩
  · exact hnot.1 he
  · exact hnot.2 (Env.mem_chain.mpr (Relation.TransGen.head' hc hcr))

/-- **A fold-pass snapshot region** `y` for a region `x ≤ y` at `M`'s image (R27.8.2): `∅`, a
    lifetime outside `γs ∪ hidden` (a BC-visible header lifetime: `Env.not_foldHidden_of_outer`,
    `Env.not_foldHidden_of_valid`), or an existential of an unanchored fold that neither is `α₀`
    nor lies in its chain (`Env.existential_not_chain`). -/
def Env.FoldSnapRegion (Γ : BC.LftCtx) (γs : List Lifetime) (Ω : Env) (α₀ : Lifetime)
    (y : Option Lifetime) : Prop :=
  ∀ y', y = some y' →
    ¬ Env.FoldHiddenUp Γ γs Ω y' ∨
      (y' ∈ Ω.hidden ∧ (∀ z, (z, y') ∉ Ω.anchors) ∧ y' ≠ α₀ ∧ y' ∉ Ω.chain α₀)

/-- **The snapshot discharge at the fold pass, both region kinds** (R27.8.2): a region below a
    fold-pass snapshot region is not bad for the pass's NORM of `MB(α₀, some a)`. -/
theorem Env.foldPass_not_normBad_of_snapshot (hh : HideCtx Γ γs)
    (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime}
    (hα₀_up : ∀ c ∈ Ω.upConstraints,
      ¬ BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some c.longer) (some α₀))
    (hα₀ : Env.FoldHidden γs Ω α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀)) {x : Lifetime}
    {y : Option Lifetime} (hxy : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some x) y)
    (hy : Env.FoldSnapRegion Γ γs Ω α₀ y) :
    ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some x) := by
  cases y with
  | none =>
      exact Env.foldPass_not_normBad_of_le hh hhw hup hγ_up hα₀ hnp haα
        ⟨none, hxy, fun _ h => by cases h⟩
  | some y' =>
      rcases hy y' rfl with hout | ⟨hhid, hna, hne, hnc⟩
      · exact Env.foldPass_not_normBad_of_le hh hhw hup hγ_up hα₀ hnp haα
          ⟨some y', hxy, fun _ h => by cases h; exact hout⟩
      · exact Env.existentialRegion_not_bad hhw hhid hna hα₀_up haα ⟨hne, hnc⟩ hxy

end BorrowCheck.LLBCA

end
