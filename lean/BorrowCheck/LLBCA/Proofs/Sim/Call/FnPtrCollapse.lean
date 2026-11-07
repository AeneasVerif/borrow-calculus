module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnPtrEnd
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable

/-!
# Lemma FPB before the hidden extension (`reports/bc3-hcs-design-v16.md` §5.6, P26)

Eval-CallPtr instantiates the type arguments `τ⃗_j` of the held function pointer through a
visible-anchor collapse `ρ` (LLBCα change L6): `replace_dead(Γ_0, γ, ρ(τ_j))`. The invariant gives
the pointer well formed in `Γ_0 ∪ {X, ∅}`, where the hidden lifetimes `X` are live and
unconstrained. `ρ` moves only hidden lifetimes, onto live lifetimes of `Γ_0`; adding the
equivalences `η ≡ ρ(η)` to `Γ_0 ∪ {X, ∅}` makes `ρ` a collapse of equivalent lifetimes
(`LftSubstCompat`), whose image lies below `Γ_0`, so the whole function-pointer clause transports
(`Value.WellFormed.fnPtr_substLifetimes`) and is then erased to `Γ_0` as by EndValue-FnPtr. The
visible type `τ_fn`, valid in `Γ_0`, is changed by `ρ` only in its layout annotations, and is
kept. The instance of the hidden extension `Γ^Ω` (anchor constraints, the modified collapse `c′`
between the `freshBelow` contexts) is stage 4.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-- `Ξ` extended by the equivalences `η ≡ ρ(η)` for the moved lifetimes `η ∈ X`. -/
noncomputable def BC.LftCtx.withCollapse (Ξ : BC.LftCtx) (X : List Lifetime)
    (ρ : Lifetime → Lifetime) (hX : ∀ η ∈ X, ρ η ≠ η → η ∈ Ξ.live)
    (hρ : ∀ η ∈ X, ρ η ≠ η → ρ η ∈ Ξ.live) : BC.LftCtx where
  live := Ξ.live
  frozen := Ξ.frozen
  constraints := Ξ.constraints ∪ (X.toFinset.filter (fun η => ρ η ≠ η)).biUnion
    (fun η => {⟨η, ρ η⟩, ⟨ρ η, η⟩})
  frozenLive := Ξ.frozenLive
  liveValid := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact Ξ.liveValid c hc
    · obtain ⟨η, hη, hc⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨hηX, hne⟩ := Finset.mem_filter.mp hη
      have hηX := List.mem_toFinset.mp hηX
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ⟨hX η hηX hne, hρ η hηX hne⟩
      · rw [Finset.mem_singleton.mp hc]
        exact ⟨hρ η hηX hne, hX η hηX hne⟩

theorem BC.LftCtx.withCollapse_le {Ξ : BC.LftCtx} {X : List Lifetime}
    {ρ : Lifetime → Lifetime} {hX hρ} {η : Lifetime} (hηX : η ∈ X) (hne : ρ η ≠ η) :
    BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some η) (some (ρ η)) ∧
      BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some (ρ η)) (some η) := by
  have hmem : η ∈ (X.toFinset.filter (fun η => ρ η ≠ η)) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hηX, hne⟩
  refine ⟨.assum (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨η, hmem, ?_⟩)),
    .assum (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨η, hmem, ?_⟩))⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- `ρ` identifies only equivalent lifetimes of `Ξ` extended by the equivalences. -/
theorem BC.LftCtx.withCollapse_compat {Ξ : BC.LftCtx} {X : List Lifetime}
    {ρ : Lifetime → Lifetime} {hX hρ} (hmv : ∀ η, ρ η ≠ η → η ∈ X) :
    LftSubstCompat ρ (BC.LftCtx.withCollapse Ξ X ρ hX hρ) where
  live := by
    intro a b hab hb
    change b ∈ Ξ.live at hb
    change a ∈ Ξ.live
    by_cases ha : ρ a = a
    · by_cases hbm : ρ b = b
      · rw [← ha, hab, hbm]
        exact hb
      · rw [← ha, hab]
        exact hρ b (hmv b hbm) hbm
    · exact hX a (hmv a ha) ha
  lftLe := by
    intro a b hab
    have up : ∀ x, BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some x) (some (ρ x)) := by
      intro x
      by_cases hx : ρ x = x
      · exact .refl (by rw [hx])
      · exact (BC.LftCtx.withCollapse_le (hmv x hx) hx).1
    have down : ∀ x, BC.LftLe (BC.LftCtx.withCollapse Ξ X ρ hX hρ) (some (ρ x)) (some x) := by
      intro x
      by_cases hx : ρ x = x
      · exact .refl (by rw [hx])
      · exact (BC.LftCtx.withCollapse_le (hmv x hx) hx).2
    exact .trans (up a) (hab ▸ down b)

/-- The image of `Γ_0 ∪ {X, ∅}` extended by the equivalences, along `ρ`, is below `Γ_0`, `ρ`
    fixing the live lifetimes of `Γ_0`. -/
theorem BC.LftCtx.withCollapse_image_le {Γ₀ : BC.LftCtx} {X : List Lifetime}
    {ρ : Lifetime → Lifetime} {hX hρ} (hfix : ∀ x ∈ Γ₀.live, ρ x = x)
    (hρΓ : ∀ η ∈ X, ρ η ≠ η → ρ η ∈ Γ₀.live) :
    BC.Ctx.Le ((BC.LftCtx.withCollapse (Γ₀.extend X []) X ρ hX hρ).substLifetimes ρ) Γ₀ := by
  refine ⟨fun c hc => ?_, fun x hx => .mem fun hl => hx ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp hc₀ with hc₀ | hc₀
    · have hc₁ := BC.LftCtx.mem_extend_nil_constraints.mp hc₀
      obtain ⟨hs, hl⟩ := Γ₀.liveValid c₀ hc₁
      simp only [BC.LftConstraint.substLifetimes, hfix _ hs, hfix _ hl]
      exact .assum hc₁
    · obtain ⟨η, hη, hc⟩ := Finset.mem_biUnion.mp hc₀
      obtain ⟨hηX, hne⟩ := Finset.mem_filter.mp hη
      have hρρ : ρ (ρ η) = ρ η := hfix _ (hρΓ η (List.mem_toFinset.mp hηX) hne)
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp only [BC.LftConstraint.substLifetimes, hρρ]
        exact .refl rfl
      · rw [Finset.mem_singleton.mp hc]
        simp only [BC.LftConstraint.substLifetimes, hρρ]
        exact .refl rfl
  · refine Finset.mem_image.mpr ⟨x, ?_, hfix x hl⟩
    exact (BC.LftCtx.extend_nil_live Γ₀ X x).2 (.inl hl)

/-- **Lemma FPB, before the hidden extension** (`reports/bc3-hcs-design-v16.md` §5.6): a function
    pointer well formed in `Γ_0 ∪ {X, ∅}`, its visible type valid in `Γ_0`, collapsed along a map
    `ρ` that moves only lifetimes of `X` (not live in `Γ_0`) onto live lifetimes of `Γ_0`, and then
    erased as by EndValue-FnPtr, is well formed and valid in `Γ_0`, with the same visible type. -/
theorem Value.WellFormed.fnPtr_collapse {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {X : List Lifetime} {ρ : Lifetime → Lifetime} {f : String} {τs : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value} (hD : D.WellFormed)
    (hmv : ∀ η, ρ η ≠ η → η ∈ X) (hρΓ : ∀ η, ρ η ≠ η → ρ η ∈ Γ₀.live)
    (hXΓ : ∀ x ∈ X, x ∉ Γ₀.live)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ (Γ₀.extend X []) ∅)
    (hvalid : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes (Γ₀.extend X []))
    (hτfn : τ_fn.AllValidLifetimes Γ₀) :
    (Value.fnPtr f ((τs.map (BC.Value.substLifetimes ρ)).map (BC.Value.endDeadLifetimes Γ₀))
        τ_fn ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).WellFormed D Δ Γ₀ ∅ ∧
      (Value.fnPtr f ((τs.map (BC.Value.substLifetimes ρ)).map (BC.Value.endDeadLifetimes Γ₀))
        τ_fn ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).AllValidLifetimes Γ₀ := by
  have hfix : ∀ x ∈ Γ₀.live, ρ x = x := fun x hx => by
    by_contra hne
    exact hXΓ x (hmv x hne) hx
  have hXl : ∀ η ∈ X, ρ η ≠ η → η ∈ (Γ₀.extend X []).live := fun η hη _ =>
    (BC.LftCtx.extend_nil_live Γ₀ X η).2 (.inr hη)
  have hρl : ∀ η ∈ X, ρ η ≠ η → ρ η ∈ (Γ₀.extend X []).live := fun η _ hne =>
    (BC.LftCtx.extend_nil_live Γ₀ X _).2 (.inl (hρΓ η hne))
  set Ξ := BC.LftCtx.withCollapse (Γ₀.extend X []) X ρ hXl hρl with hΞ
  have hc : LftSubstCompat ρ Ξ := BC.LftCtx.withCollapse_compat hmv
  -- the clause, in the context extended by the equivalences
  have hle : BC.Ctx.Le (Γ₀.extend X []) Ξ :=
    ⟨fun c hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .mem hx⟩
  have hwfΞ : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Ξ ∅ :=
    Value.WellFormed.fnPtr_mono hD hle (fun _ α hd => by
      cases hd with
      | mem hn => exact .mem hn
      | empty => exact .empty) hwf
  have hvalidΞ : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Ξ :=
    Value.AllValidLifetimes.monoLive (Γ := Γ₀.extend X []) (Γ' := Ξ) (fun _ h => h) hvalid
  -- collapsed along `ρ`
  have hwfρ := Value.WellFormed.fnPtr_substLifetimes hD ρ hc hwfΞ hvalidΞ
  rw [hc.tight_eq, Finset.image_empty] at hwfρ
  simp only [Value.substLifetimes] at hwfρ
  -- `ρ` changes `τ_fn` only in its layout annotations
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτfn, -⟩ := id hwf
  have hτρ : BC.Value.LayoutEquivalent D τ_fn (τ_fn.substLifetimes ρ) := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.layoutEquivalent_mapOptLifetimes hD rfl τ_fn hwτfn.toL hwτfn.closed
      fun x hx => by simp [hfix x (BC.Value.lifetimes_allLive hτfn x hx)]
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, -, hwfs, hsym, hvalidS, hmove, hforget,
    hγ, hpin, hw₀, -⟩ := hwfρ
  have hwρ : (τ_fn.substLifetimes ρ).WellFormed D Δ.toBC := by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.wellFormed_mapOptLifetimes hD _ hwτfn
  have hback : BC.SharedSubtype D Δ.toBC (Ξ.substLifetimes ρ) (τ_fn.substLifetimes ρ) τ_fn :=
    (hτρ.subtypeRecCS hD .shared Δ.toBC _ ∅ hwτfn.closed hwρ.closed hwτfn.toL hwρ.toL).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape⟩ := id hwf
  have hT : (Value.fnPtr f (τs.map (BC.Value.substLifetimes ρ)) τ_fn
      (τ_fn_0.substLifetimes ρ)).WellFormed D Δ (Ξ.substLifetimes ρ) ∅ :=
    ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτfn, hwfs, hsym, hvalidS, hmove, hforget,
      hγ, .transRule hpin hback, hw₀, hshape.2⟩
  -- erased in `Γ_0`, as by EndValue-FnPtr
  have hleT : BC.Ctx.Le (Ξ.substLifetimes ρ) Γ₀ :=
    BC.LftCtx.withCollapse_image_le hfix (fun η _ hne => hρΓ η hne)
  have hw₁ : (Value.fnPtr f (τs.map (BC.Value.substLifetimes ρ)) τ_fn
      (τ_fn_0.substLifetimes ρ)).WellFormed D Δ Γ₀ ∅ true :=
    (hT.to_allowDead hD).mono hD hleT
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        change y ∈ (Γ₀.extend X []).frozen at hy
        rw [BC.LftCtx.extend_nil_frozen] at hy
        rw [hfix y (Γ₀.frozenLive hy)]
        exact hy)
      (fun h => absurd h (by simp)) (fun η hη _ => by simp [Value.hidden] at hη)
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτ, hwfs₁, -, -, -, -, -, -, hw₀₁, -⟩ := id hw₁
  have hτ : BC.Value.EndLifetimes D Γ₀ τ_fn τ_fn := by
    have h := BC.Value.EndLifetimes.endDead hD Γ₀ hwτ
    rwa [endDead_self_of_valid hτfn] at h
  have hτ₀ := BC.Value.EndLifetimes.endDead hD Γ₀ hw₀₁
  have hall : (Value.fnPtr f ((τs.map (BC.Value.substLifetimes ρ)).map
      (BC.Value.endDeadLifetimes Γ₀)) τ_fn
      ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).AllValidLifetimes Γ₀ := by
    refine ⟨fun τ hτm => ?_, hτfn, hτ₀.allValid_right⟩
    obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτm
    exact (BC.Value.EndLifetimes.endDead hD Γ₀ (hwfs₁ τ' hτ')).allValid_right
  exact ⟨(hw₁.fnPtr_endDead hD hτ hτ₀).fnPtr_toStrict hD hall, hall⟩

/-- The lifetime a fold anchor relates its anchor to is hidden. -/
theorem Env.AnchorPair.mem_hidden {Ω : Env} {ζ η : Lifetime} (h : Env.AnchorPair Ω ζ η) :
    η ∈ Ω.hidden := by
  obtain ⟨π, T, n, αs, τs, vs, ηs, φ, hr, hη⟩ := h
  exact EnvRead.hidden_subset hr η (by simp [Value.hidden, hη])

theorem Env.anchorReach_mem_hidden {Ω : Env} {ζ η : Lifetime}
    (h : Relation.TransGen (Env.AnchorPair Ω) ζ η) : η ∈ Ω.hidden := by
  cases h with
  | single h => exact h.mem_hidden
  | tail _ h => exact h.mem_hidden

/-- **A visible-anchor collapse exists** when no live lifetime is hidden: a lifetime reached from
    a live lifetime is sent to one of them, every other lifetime to itself. It moves only hidden
    lifetimes, onto live ones. -/
theorem Env.visibleAnchorCollapse_exists {Γ : BC.LftCtx} {Ω : Env}
    (hΓ : ∀ x ∈ Γ.live, x ∉ Ω.hidden) :
    ∃ ρ, Env.VisibleAnchorCollapse ρ Γ Ω ∧ (∀ η, ρ η ≠ η → η ∈ Ω.hidden) ∧
      ∀ η, ρ η ≠ η → ρ η ∈ Γ.live := by
  refine ⟨fun η => if h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η then
    h.choose else η, fun η => ⟨fun h => ?_, fun h => ?_⟩, fun η hne => ?_, fun η hne => ?_⟩
  · simp only [dif_pos h]
    obtain ⟨hl, hr⟩ := h.choose_spec
    exact ⟨hl, hΓ _ hl, hr⟩
  · simp only [dif_neg h]
  · by_cases h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η
    · exact Env.anchorReach_mem_hidden h.choose_spec.2
    · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne
  · by_cases h : ∃ ζ ∈ Γ.live, Relation.TransGen (Env.AnchorPair Ω) ζ η
    · simp only [dif_pos h]
      exact h.choose_spec.1
    · simp only [dif_neg h, ne_eq, not_true_eq_false] at hne

/-- Evaluating an operand to a function pointer loses no hidden lifetime: a move overwrites the
    pointer, which hides none, with a bottom; a copy changes nothing. -/
theorem EvalOp.hidden_superset_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hv : v = .fnPtr f τs τ_fn τ_fn_0) : ∀ a ∈ Ω.hidden, a ∈ (Env.consAnon v Ω').hidden := by
  intro a ha
  rw [Env.hidden_consAnon]
  cases h with
  | move _ hp _ _ hw =>
      have hperm := hw.hidden_perm (place_envRead hp)
      rcases List.mem_append.mp (hperm.mem_iff.mpr (List.mem_append_left _ ha)) with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ h
  | copy _ _ _ hout =>
      subst hout
      exact List.mem_append_right _ ha
  | lit _ _ hout | literalValue _ _ hout =>
      subst hout
      exact List.mem_append_right _ ha
  | tuple _ hv' => rw [hv] at hv'; cases hv'
  | cons _ hv' => rw [hv] at hv'; cases hv'

end BorrowCheck.LLBCA

end
