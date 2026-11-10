module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors

/-!
# `outer_revealed_covered` across a cyclic representation

A cyclic-representation refinement (`LLBCA.CyclicRepr`) relates a binding node by node, lowers
the BC views (`CyclicRepr.toBC_subtype`), and may unfold a folded value without existential
lifetimes. A typed container of the target at a visible path is then either visible in the source
or below the outermost folded value the target exposes, itself a typed container at a visible path
of the source. The source cover below that container is lowered to the target; when it lies at or
above the target container, the forgettability of its BC view descends along the visible path
(`BC.Forgettable.forgetHead`) to the container's view, and from there to its content: the stored
current type of a pinned or cyclic mutable borrow, or the declared field types of a folded value
(no anchor at a visible path, `Value.AnchorsHidden`), bound the content's view, and
Forgettable-Subtype carries the forgettability down. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Backwards, a visible path of the target is visible in the source, or crosses the outermost
    folded value the target exposes, a typed container at a visible path of the source. -/
theorem CyclicRepr.visibleAlong_back_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {S : PathElems} :
    ∀ {v w : Value}, CyclicRepr D Δ Γ v w → w.VisibleAlong S →
      v.VisibleAlong S ∨ ∃ (S₁ : PathElems) (k : Nat) (S₂ : PathElems) (z : Value),
        S = S₁ ++ .field k :: S₂ ∧ v.VisibleAlong S₁ ∧ Read v S₁ z ∧ z.IsContentContainer := by
  induction S with
  | nil => exact fun _ _ => .inl (Value.visibleAlong_nil _)
  | cons e S ih =>
      intro v w h hw
      obtain ⟨d, hd, hdS⟩ := Value.visibleAlong_cons.mp hw
      rcases h.visibleChildAt_back hd with ⟨c, hc, hcd⟩ |
        ⟨T, n, αs, τs, cs, ηs, ζ, φ, k, c, T_d, rfl, rfl, -⟩
      · have hch := Value.childAt_of_visibleChildAt hc
        rcases ih hcd hdS with hv | ⟨S₁, k, S₂, z, rfl, hv₁, hr₁, hz⟩
        · exact .inl (Value.visibleAlong_cons.mpr ⟨c, hc, hv⟩)
        · exact .inr ⟨e :: S₁, k, S₂, z, rfl, Value.visibleAlong_cons.mpr ⟨c, hc, hv₁⟩,
            Read.cons_iff.mpr ⟨c, hch, hr₁⟩, hz⟩
      · exact .inr ⟨[], k, S, _, rfl, Value.visibleAlong_nil _, .base rfl rfl,
          by simp [Value.IsContentContainer]⟩

/-- A cyclic representation keeps the hard initial lifetimes. -/
theorem CyclicRepr.hardInitLfts_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) : w.hardInitLfts = v.hardInitLfts := by
  unfold CyclicRepr at h
  split at h <;> simp_all [Value.hardInitLfts]

/-- Backwards, a cyclic representation adds no forgettability source. -/
theorem CyclicRepr.forgetSourceAt_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) {e : PathElem} (hw : w.forgetSourceAt e = none) :
    v.forgetSourceAt e = none := by
  cases v with
  | bot o τ =>
      obtain ⟨d, rfl, hd⟩ := h.invert
      cases o with
      | none => cases e <;> rfl
      | some c =>
          cases d with
          | none => simp [CyclicReprOpt] at hd
          | some d => cases e <;> simp_all [Value.forgetSourceAt]
  | deadMutBorrow _ _ _ _ _ o =>
      obtain ⟨d, rfl, hd⟩ := h.invert
      cases o with
      | none => cases e with | _ => rfl
      | some c =>
          cases d with
          | none => simp [CyclicReprOpt] at hd
          | some d => cases e with | _ => simp_all [Value.forgetSourceAt]
  | deadShrBorrow _ _ _ o =>
      obtain ⟨d, rfl, hd⟩ := h.invert
      cases o with
      | none => cases e with | _ => rfl
      | some c =>
          cases d with
          | none => simp [CyclicReprOpt] at hd
          | some d => cases e with | _ => simp_all [Value.forgetSourceAt]
  | resLoan res =>
      obtain ⟨d, ts', rfl, -, -⟩ := h.invert
      cases res <;> cases e <;> simp_all [Value.forgetSourceAt]
  | cyclicResLoan =>
      obtain ⟨d, ts', rfl, -, -⟩ := h.invert
      cases e <;> simp_all [Value.forgetSourceAt]
  | virtualMutLoan =>
      obtain ⟨d, ts', rfl, -, -⟩ := h.invert
      cases e <;> simp_all [Value.forgetSourceAt]
  | _ => cases e <;> rfl

/-- A cyclic representation of a node other than a mutable borrow is not a mutable borrow. -/
theorem CyclicRepr.not_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w)
    (hw : ∀ ℓ α₀ α τ_p_0 τ_p c, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p c) :
    ∀ ℓ α₀ α τ_p_0 τ_p c, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  rintro ℓ α₀ α τ_p_0 τ_p c rfl
  obtain ⟨d, rfl, -⟩ := h.invert
  exact hw _ _ _ _ _ _ rfl

/-- Backwards, a typed container of the target comes from one of the source. -/
theorem CyclicRepr.isContentContainer_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) (hw : w.IsContentContainer) :
    v.IsContentContainer := by
  cases w with
  | pinnedMutBorrow =>
      obtain ⟨c, rfl, -⟩ := h.invert_back
      simp [Value.IsContentContainer]
  | cyclicMutBorrow =>
      obtain ⟨c, rfl, -⟩ := h.invert_back
      simp [Value.IsContentContainer]
  | activatedResLoan =>
      obtain ⟨d, f₀, rfl, -⟩ := h.invert_back
      simp [Value.IsContentContainer]
  | activatedResBorrow =>
      obtain ⟨d, p₀, rfl, -⟩ := h.invert_back
      simp [Value.IsContentContainer]
  | adt T n q' αs τs ds ηs ζ' φ' =>
      obtain ⟨q, αs₀, cs, ζ, φ, rfl, hq, -⟩ := h.invert_back
      cases q' with
      | true => simp [Value.IsContentContainer] at hw
      | false =>
          rcases hq with ⟨rfl, -⟩ | ⟨-, h', -⟩
          · simp [Value.IsContentContainer]
          · cases h'
  | _ => simp [Value.IsContentContainer] at hw

/-- The visible children of a value whose anchors are hidden have hidden anchors. -/
theorem Value.AnchorsHidden.visibleChildAt {v c : Value} {e : PathElem} (h : v.AnchorsHidden)
    (hc : v.visibleChildAt e = some c) : c.AnchorsHidden := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h i hi
      | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              exact Values.AnchorsHidden.get h.2 i hi
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              exact h
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow | fakeMutLoan | shrLoan | box | ifThenElse =>
      cases e <;> simp only [Value.visibleChildAt, Option.some.injEq, reduceCtorEq] at hc
      subst hc
      exact h
  | _ => cases e with | _ => simp [Value.visibleChildAt] at hc

/-- Anchors stay hidden along a visible path. -/
theorem Value.AnchorsHidden.read_visible {v y : Value} {Q : PathElems} (h : v.AnchorsHidden)
    (hv : v.VisibleAlong Q) (hr : Read v Q y) : y.AnchorsHidden := by
  induction Q generalizing v with
  | nil =>
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact h
  | cons e Q ih =>
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      exact ih (h.visibleChildAt hc) hcQ hr'

/-- **Forgettability descends to a visible child**: the BC view of a visible child of a
    well-formed value whose BC view is forgettable is forgettable (`BC.Forgettable.forgetHead`). -/
theorem Value.toBC_forgettable_visibleChild {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v c : Value} {e : PathElem} {Α : BC.LftSet} {inside : Bool}
    (hw : v.toBC.WellFormed D Δ.toBC) (hc : v.visibleChildAt e = some c)
    (hf : BC.Forgettable D Δ.toBC Γ Α inside v.toBC) :
    ∃ Α' inside', BC.Forgettable D Δ.toBC Γ Α' inside' c.toBC := by
  have hh := hf.forgetHead hD hw
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh _ (List.mem_map_of_mem (List.getElem_mem hi))⟩
      | _ => simp [Value.visibleChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh _ (List.mem_map_of_mem (List.getElem_mem hi))⟩
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh.2⟩
      | _ => simp [Value.visibleChildAt] at hc
  | fakeMutLoan α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh.2.1⟩
      | _ => simp [Value.visibleChildAt] at hc
  | shrLoan vis ℓ α d =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases vis with
          | true =>
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh.2.1⟩
          | false =>
              simp only [Value.toBC] at hf
              exact ⟨_, _, hf⟩
      | _ => simp [Value.visibleChildAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, BC.ForgetHead] at hh
              exact ⟨_, _, hh.1.2⟩
          | _ => simp [Value.visibleChildAt] at hc
      | false => cases e with | _ => simp [Value.visibleChildAt] at hc
  | box d =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.toBC, BC.ForgetHead] at hh
          exact ⟨_, _, hh⟩
      | _ => simp [Value.visibleChildAt] at hc
  | ifThenElse s b d τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          cases b with
          | true =>
              simp only [Value.toBC, if_true, BC.ForgetHead] at hh
              exact ⟨_, _, hh.1⟩
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false, BC.ForgetHead] at hh
              exact ⟨_, _, hh.2⟩
      | _ => simp [Value.visibleChildAt] at hc
  | _ => cases e with | _ => simp [Value.visibleChildAt] at hc

/-- `Value.toBC_forgettable_visibleChild` along a visible path. -/
theorem Value.toBC_forgettable_visibleAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    (hD : D.WellFormed) {Q : PathElems} :
    ∀ {v y : Value} {Α : BC.LftSet} {inside : Bool},
      (∃ Α' a, v.WellFormed D Δ Γw Α' a) → v.VisibleAlong Q → Read v Q y →
      BC.Forgettable D Δ.toBC Γ Α inside v.toBC →
      ∃ Α' inside', BC.Forgettable D Δ.toBC Γ Α' inside' y.toBC := by
  induction Q with
  | nil =>
      intro v y Α inside _ _ hr hf
      obtain rfl : y = v := Read.det hr (.base rfl rfl)
      exact ⟨_, _, hf⟩
  | cons e Q ih =>
      intro v y Α inside hwf hv hr hf
      obtain ⟨Α₀, a, hw⟩ := hwf
      obtain ⟨c, hc, hcQ⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c :=
        Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      obtain ⟨Α₁, inside₁, hf₁⟩ :=
        Value.toBC_forgettable_visibleChild hD (hw.weak hD).toBCWF hc hf
      exact ih ⟨_, _, hw.read_at (Read.cons_iff.mpr ⟨c', hc', .base rfl rfl⟩) hD⟩ hcQ hr' hf₁

/-- **The content of a typed container whose BC view is forgettable is forgettable**: the stored
    current type of a pinned or cyclic mutable borrow, and the declared field types of a folded
    value without anchor, bound the BC view of the content (local well-formedness), and are
    forgettable when the view of the container is (`BC.Forgettable.forgetHead`);
    Forgettable-Subtype carries it down. -/
theorem Value.IsContentContainer.forgettable_child {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {y c : Value} {e : PathElem} {Α Αw : BC.LftSet}
    {inside a : Bool} (hct : y.IsContentContainer) (hwf : y.WellFormed D Δ Γ Αw a)
    (hanc : y.AnchorsHidden) (hyc : y.childAt e = some c)
    (hf : BC.Forgettable D Δ.toBC Γ Α inside y.toBC) :
    ∃ Α' inside', BC.Forgettable D Δ.toBC Γ Α' inside' c.toBC := by
  have hh := hf.forgetHead hD (hwf.weak hD).toBCWF
  cases y with
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c d =>
      have hdc : d = c := by cases e <;> simp_all [Value.childAt]
      subst hdc
      simp only [Value.toBC, BC.ForgetHead] at hh
      obtain ⟨-, -, hty, -⟩ := hwf
      exact ⟨_, _, BC.Forgettable.of_subtypeRecCS hty hh.2.change_alpha_inside⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c d =>
      have hdc : d = c := by cases e <;> simp_all [Value.childAt]
      subst hdc
      simp only [Value.toBC, BC.ForgetHead] at hh
      obtain ⟨-, -, hty, -⟩ := hwf
      exact ⟨_, _, BC.Forgettable.of_subtypeRecCS hty hh.2.change_alpha_inside⟩
  | activatedResLoan α τ_p τ_c β τ_f d =>
      have hdc : d = c := by cases e <;> simp_all [Value.childAt]
      subst hdc
      simp only [Value.toBC, BC.ForgetHead] at hh
      obtain ⟨-, -, -, hty⟩ := hwf
      have hft : BC.Forgettable D Δ.toBC Γ Αw true τ_f := by
        cases inside with
        | false => exact (hh.2.2.1.to_inside (inside := true)).change_alpha_inside
        | true => exact hh.2.2.1.change_alpha_inside
      exact ⟨Αw, true, BC.Forgettable.of_subtypeRecCS hty (.mutLoan rfl hft (.inl rfl))⟩
  | activatedResBorrow α τ_p β τ_f d =>
      have hdc : d = c := by cases e <;> simp_all [Value.childAt]
      subst hdc
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨-, -, hty⟩ := hwf
      exact ⟨Αw, true, BC.Forgettable.of_subtypeRecCS hty
        (BC.Forgettable.mutBorrow rfl hh.1 hh.2.change_alpha_inside)⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true => simp [Value.IsContentContainer] at hct
      | false =>
          cases e with
          | field k =>
              obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp
                (by simpa only [Value.childAt] using hyc)
              obtain ⟨rfl, -⟩ := hanc
              obtain ⟨T_d, hT, hcn, -, -, -, -, -, hlen, -, hty, -⟩ := hwf
              cases αs with
              | none => exact absurd (hcn.mpr rfl) Bool.false_ne_true
              | some hdr =>
                  obtain ⟨αs, θ₀⟩ := hdr
                  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                    at hlen hty
                  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
                  have hfield := hty trivial k hk hk'
                  simp only [Value.toBC, BC.ForgetHead] at hh
                  have hft := hh T_d hT n (ηs.map some) _
                    (by
                      have hαs : List.map BC.LftVar.toFree? (αs.map BC.LftVar.ofOpt) = αs := by
                        simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
                      rw [coeLft_eq_map, hαs]
                      exact List.getElem_mem hk')
                  have hft' : BC.Forgettable D Δ.toBC Γ Αw true
                      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                    cases inside with
                    | false => exact (hft.to_inside (inside := true)).change_alpha_inside
                    | true => exact hft.change_alpha_inside
                  exact ⟨Αw, true, BC.Forgettable.of_subtypeRecCS hfield hft'⟩
          | _ => simp [Value.childAt] at hyc
  | _ => simp [Value.IsContentContainer] at hct

/-- Replacing a binding by a value with the same anchor pairs keeps the anchor pairs of the
    environment (as `Env.anchors_update_iff`, which sits above this file). -/
private theorem anchors_update_of_iff {Ω : Env} {i : Nat} {v v' : Value}
    (hlook : Ω.lookup i = some v) (h : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList) :
    ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors := by
  have hsub : ∀ {Ω₀ : Env} {w : Value}, Ω₀.lookup i = some w →
      ∀ p ∈ w.anchorList, p ∈ Ω₀.anchors := by
    intro Ω₀ w hl p hp
    obtain ⟨⟨b, w'⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
    change w' = w at hw
    subst hw
    rw [Env.anchors_eq_flatMap]
    exact List.mem_flatMap.mpr ⟨(b, w'), List.mem_of_getElem? hget, hp⟩
  have hperm := Env.anchors_update_perm (v' := v') hlook
  intro p
  constructor
  · intro hp
    rcases List.mem_append.mp (hperm.mem_iff.mp (List.mem_append_left _ hp)) with hp | hp
    · exact hp
    · exact hsub hlook p ((h p).mp hp)
  · intro hp
    rcases List.mem_append.mp (hperm.mem_iff.mpr (List.mem_append_left _ hp)) with hp | hp
    · exact hp
    · exact hsub (Env.lookup_update_self hlook) p ((h p).mpr hp)

/-- **`outer_revealed_covered` across a cyclic representation** of a binding
    (`reports/bc3-assess-outer-bot.md` §3). A typed container `y'` of the target at a visible path
    lies below a typed container `z` of the source at a visible path (`y` itself, or the outermost
    folded value the target exposes, `CyclicRepr.visibleAlong_back_outer`). The source cover below
    `z` is lowered to the target (`CyclicRepr.toBC_subtype`, Forgettable-Subtype). If it lies below
    `y'`, it covers; otherwise it lies at or above `y'` on the visible path, and its forgettability
    descends to the content of `y'` (`Value.toBC_forgettable_visibleAlong`,
    `Value.IsContentContainer.forgettable_child`). -/
theorem Env.OuterRevealedCovered.cyclicRepr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v v' : Value} (h : Env.OuterRevealedCovered D Δ Γ Ω)
    (hD : D.WellFormed) (hl : Ω.lookup i = some v)
    (hwf : ∃ Α a, v.WellFormed D Δ (Env.hctx Γ Ω) Α a)
    (hwf' : ∃ Α a, v'.WellFormed D Δ (Env.hctx Γ Ω) Α a)
    (hanc : v'.AnchorsHidden)
    (hrel : LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) v v')
    (hob : LLBCA.CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v')
    (hhid : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden) :
    Env.OuterRevealedCovered D Δ Γ (Ω.update i v') := by
  intro x r' Q₀ e R y' c' u' hmem hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh⟩
  have hh₀ : a ∉ Ω.hidden := fun h' => hh ((hhid a).mpr h')
  have hancL : ∀ p, p ∈ v'.anchorList ↔ p ∈ v.anchorList := by
    obtain ⟨Α', a', hw'⟩ := hwf'
    exact fun p => ⟨hrel.anchorList_sup (Value.WellFormed.cons_hidden hD hw') p,
      hrel.anchorList_sub (Value.WellFormed.cons_hidden hD hw') p⟩
  rw [id (Env.hctx_congr hhid (anchors_update_of_iff hl hancL))]
  rcases Env.mem_outFrames_bindings_update Ω i v' _ hmem with hmem₀ | ⟨hr', w₀, hmem₀, hlw⟩
  · exact h x r' Q₀ e R y' c' u' hmem₀ hvis hy' hct' hyc' hu' hfree' hmb' ⟨a, ha, hfz, hh₀⟩
  have hw₀ : w₀ = v := Option.some.inj (hlw.symm.trans hl)
  subst w₀
  have hr'' : r' = v' := hr'
  subst r'
  obtain ⟨Αv, av, hwv⟩ := hwf
  obtain ⟨Αv', av', hwv'⟩ := hwf'
  have hchild' : ∀ {p p' : Value} {e : PathElem} {q : Value},
      LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) p p' → p.childAt e = some q →
      ∃ q', p'.childAt e = some q' ∧ LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) q q' := by
    intro p p' e q hpp hq
    have hr := hpp.childAt e
    rw [hq] at hr
    cases hd : p'.childAt e with
    | none =>
        rw [hd] at hr
        cases hr
    | some d =>
        rw [hd] at hr
        cases hr with
        | some hrel => exact ⟨d, rfl, hrel⟩
  have hP' : Read v' (Q₀ ++ e :: R) u' := hy'.append (Read.cons_iff.mpr ⟨c', hyc', hu'⟩)
  obtain ⟨u, hu, huu⟩ := hrel.read_back hP'
  have hfree : v.ForgetFreeAlong (Q₀ ++ e :: R) :=
    Value.rel_forgetFreeAlong_back (Rel := LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω)) hchild'
      (fun hpp hf => hpp.forgetSourceAt_none hf) hrel hfree'
  have hmbu := huu.not_mutBorrow hmb'
  have hau : a ∈ u.hardInitLfts := by
    rw [← huu.hardInitLfts_eq]
    exact ha
  -- the source container: `y` itself, or the outermost folded value the target exposes
  obtain ⟨Z₀, ez, Rz, z, hPZ, hZvis, hz, hzct⟩ : ∃ Z₀ ez Rz z,
      Q₀ ++ e :: R = Z₀ ++ ez :: Rz ∧ v.VisibleAlong Z₀ ∧ Read v Z₀ z ∧
        z.IsContentContainer := by
    rcases LLBCA.CyclicRepr.visibleAlong_back_outer hrel hvis with hv |
      ⟨S₁, k, S₂, z, rfl, hv₁, hz, hzct⟩
    · obtain ⟨y, hy, hyy⟩ := hrel.read_back hy'
      exact ⟨Q₀, e, R, y, rfl, hv, hy, hyy.isContentContainer_back hct'⟩
    · exact ⟨S₁, .field k, S₂ ++ e :: R, z, by simp, hv₁, hz, hzct⟩
  rw [hPZ] at hu hfree
  obtain ⟨z₁, hz₁, hzu⟩ := hu.split
  have hzz : z₁ = z := Read.det hz₁ hz
  subst z₁
  obtain ⟨cz, hzc, hcz⟩ := Read.cons_iff.mp hzu
  obtain ⟨R₁, R₂, w, hRz, hw, Α, inside, hf⟩ :=
    h x v Z₀ ez Rz z cz u hmem₀ hZvis hz hzct hzc hcz hfree hmbu ⟨a, hau, hfz, hh₀⟩
  -- the source cover, lowered to the target
  have hW : Read v (Z₀ ++ ez :: R₁) w := hz.append (Read.cons_iff.mpr ⟨cz, hzc, hw⟩)
  obtain ⟨w', hw', hww⟩ := hrel.read hW
  have hf' : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w'.toBC :=
    BC.Forgettable.of_subtypeRecCS
      (hww.toBC_subtype (hob.subread hW hw') ((hwv.read_at hW hD).weak hD)) hf
  have hfull : Q₀ ++ e :: R = (Z₀ ++ ez :: R₁) ++ R₂ := by
    rw [hPZ, hRz]
    simp
  have hbelow : ∀ R₁', Z₀ ++ ez :: R₁ = Q₀ ++ e :: R₁' →
      ∃ R₁ R₂ w, R = R₁ ++ R₂ ∧ Read c' R₁ w ∧
        ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α inside w.toBC := by
    intro R₁' hW'
    rw [hW'] at hfull hw'
    have hR : R = R₁' ++ R₂ := by simpa using hfull
    obtain ⟨y₂, hy₂, hy₂w⟩ := hw'.split
    obtain rfl : y₂ = y' := Read.det hy₂ hy'
    obtain ⟨c₂, hc₂, hcw⟩ := Read.cons_iff.mp hy₂w
    obtain rfl : c₂ = c' := Option.some.inj (hc₂.symm.trans hyc')
    exact ⟨R₁', R₂, w', hR, hcw, Α, inside, hf'⟩
  rcases List.prefix_or_prefix_of_prefix (l₂ := Q₀ ++ [e]) (l₃ := Q₀ ++ e :: R)
      ⟨R₂, hfull.symm⟩
      ⟨R, by simp⟩ with hle | hle
  · rcases List.prefix_concat_iff.mp hle with heq | ⟨Dp, hQ⟩
    · exact hbelow [] (by simpa using heq)
    -- the cover lies at or above `y'`: its forgettability descends to the content of `y'`
    rw [← hQ] at hvis hy'
    have hvisw : w'.VisibleAlong Dp := Value.visibleAlong_append_read hvis hw'
    obtain ⟨y₂, hy₂, hwy⟩ := hy'.split
    obtain rfl : y₂ = w' := Read.det hy₂ hw'
    obtain ⟨Α₁, inside₁, hf₁⟩ := Value.toBC_forgettable_visibleAlong hD
      ⟨_, _, hwv'.read_at hw' hD⟩ hvisw hwy hf'
    have hancy : y'.AnchorsHidden := hanc.read_visible hvis hy'
    obtain ⟨Α₂, inside₂, hf₂⟩ :=
      hct'.forgettable_child hD (hwv'.read_at hy' hD) hancy hyc' hf₁
    exact ⟨[], R, c', by simp, .base rfl rfl, Α₂, inside₂, hf₂⟩
  · obtain ⟨R₁', hR₁'⟩ := hle
    exact hbelow R₁' (by rw [← hR₁']; simp)

end BorrowCheck.LLBCA

end
