module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.FnPtrCollapse
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicAnchors
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.WfCtxP1
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry

/-!
# Lemma FPB in the hidden extension (`reports/bc3-hcs-design-v16.md` §5.6, LLBCα change L6)

Lemma FPB with the function-pointer clause well formed in `Γ^Ω` (`Env.hctx`), and its
`Env.hctx` form. The equivalences `η ≡ ρ(η)` (`BC.LftCtx.withCollapse`) make the visible-anchor
collapse `ρ` tight, the clause is transported along `ρ`, and the
image is erased to `Γ_0`. `Γ^Ω` adds two things to the erasure: its anchor constraints `ζ ≤ η`,
which `ρ` maps to `ρ(ζ) = ρ(η)` or to a constraint with a dead shorter side, and its frozen hidden
lifetimes `frz(Γ_0, Ω)`, which `ρ` maps to their frozen root. Both read the **uniqueness of the
root** of an anchor chain (`Env.anchorRoot_unique`): a hidden lifetime is in the hidden list of
one fold only, so it has one anchor. The modified collapse `c′` and lemma R of the design are not
needed: the `replace_dead` paragraph is never transported between the `freshBelow` contexts, it
is rebuilt in `Γ_0` after `endDead` (`fnPtr_toStrict`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open scoped Classical

/-! ### Anchors are unique -/

/-- **A hidden lifetime has one anchor**: it is in the hidden list of a single fold. -/
theorem Env.anchor_unique {Ω : Env} (hnd : Ω.hidden.Nodup) {ζ ζ' η : Lifetime}
    (h : (ζ, η) ∈ Ω.anchors) (h' : (ζ', η) ∈ Ω.anchors) : ζ = ζ' := by
  have key : ∀ {ζ}, (ζ, η) ∈ Ω.anchors → ∃ f ∈ Ω.folds, f.2 = some ζ ∧ η ∈ f.1 := by
    intro ζ h
    obtain ⟨f, hf, hp⟩ := List.mem_flatMap.mp h
    simp only [foldAnchors, List.mem_flatMap, List.mem_map, Option.mem_toList] at hp
    obtain ⟨z, hz, x, hx, he⟩ := hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨f, hf, Option.mem_def.mp hz, hx⟩
  obtain ⟨f, hf, hz, hx⟩ := key h
  obtain ⟨f', hf', hz', hx'⟩ := key h'
  by_cases he : f = f'
  · subst he
    rw [hz] at hz'
    exact Option.some.inj hz'
  · rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
    have : Std.Symm (Function.onFun List.Disjoint fun x : List Lifetime × Option Lifetime => x.1) :=
      ⟨fun _ _ h => List.Disjoint.symm h⟩
    exact absurd hx' (List.disjoint_left.mp (hnd.2.forall hf hf' he) hx)

/-- **The root of an anchor chain is unique**: two lifetimes that are not hidden and reach `η`
    along the anchor pairs are equal (the backward chain from `η` is deterministic, and every
    lifetime on it but the root is hidden). -/
theorem Env.anchorRoot_unique {Ω : Env} (hnd : Ω.hidden.Nodup) {r r' η : Lifetime}
    (hr : r ∉ Ω.hidden) (hr' : r' ∉ Ω.hidden)
    (h : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) r η)
    (h' : Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) r' η) : r = r' := by
  have htgt : ∀ {a b}, Relation.TransGen (fun a b => (a, b) ∈ Ω.anchors) a b → b ∈ Ω.hidden := by
    intro a b h
    cases h with
    | single h => exact Env.mem_hidden_of_mem_anchors h
    | tail _ h => exact Env.mem_hidden_of_mem_anchors h
  induction h generalizing r' with
  | single hab =>
      cases h' with
      | single hab' => exact Env.anchor_unique hnd hab hab'
      | tail hx hxb =>
          obtain rfl := Env.anchor_unique hnd hab hxb
          exact absurd (htgt hx) hr
  | tail hab hbc ih =>
      cases h' with
      | single hab' =>
          obtain rfl := Env.anchor_unique hnd hbc hab'
          exact absurd (htgt hab) hr'
      | tail hx hxb =>
          obtain rfl := Env.anchor_unique hnd hbc hxb
          exact ih hr' hx

/-- A fold anchor of `Ω` is an anchor pair. -/
theorem Env.AnchorPair.mem_anchors {Ω : Env} {ζ η : Lifetime} (h : Env.AnchorPair Ω ζ η) :
    (ζ, η) ∈ Ω.anchors := by
  obtain ⟨π, T, n, αs, τs, vs, ηs, φ, ⟨hl, hr⟩, hη⟩ := h
  obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl
  change w = _ at hw
  subst hw
  rw [Env.anchors_eq_flatMap]
  refine List.mem_flatMap.mpr ⟨(b, w), List.mem_of_getElem? hget, hr.anchorList_sub _ ?_⟩
  simp [Value.anchorList, Value.folds, foldAnchors, hη]

/-- In a well-formed environment, every anchor pair is a fold anchor: a constructor application,
    the only ADT not read as folded, hides no lifetime. -/
theorem Env.anchorPair_of_mem_anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {Ω : Env} (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ Α ad) {ζ η : Lifetime}
    (h : (ζ, η) ∈ Ω.anchors) : Env.AnchorPair Ω ζ η := by
  rw [Env.anchors_eq_flatMap] at h
  obtain ⟨p, hp, hpa⟩ := List.mem_flatMap.mp h
  obtain ⟨P, T, n, q, αs, τs, vs, ηs, φ, hr, hη⟩ := Value.anchor_read hpa
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  cases q with
  | true =>
      rw [Value.WellFormed.cons_hidden hD (hwf p hp) P T n αs τs vs ηs (some ζ) φ hr] at hη
      simp at hη
  | false =>
      exact ⟨⟨i, P⟩, T, n, αs, τs, vs, ηs, φ, .base (by simp [Env.lookup, hi]) hr, hη⟩

/-- Evaluating an operand to a function pointer keeps the folds: a move overwrites the pointer,
    which has none, with a bottom; a copy changes nothing. -/
theorem EvalOp.folds_perm_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω')
    {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hv : v = .fnPtr f τs τ_fn τ_fn_0) : (Env.consAnon v Ω').folds.Perm Ω.folds := by
  rw [Env.folds_consAnon, hv]
  simp only [Value.folds, List.nil_append]
  cases h with
  | move _ hp _ _ hw =>
      exact Call.EnvWrite.folds_perm_of_eq hw (place_envRead hp) (by rw [hv]; rfl)
  | copy _ _ _ hout => subst hout; exact List.Perm.refl _
  | lit _ _ hout | literalValue _ _ hout => subst hout; exact List.Perm.refl _
  | tuple _ hv' => rw [hv] at hv'; cases hv'
  | cons _ hv' => rw [hv] at hv'; cases hv'

/-- The fold anchors of the environment of a function-pointer operand are the anchor pairs after
    its evaluation. -/
theorem EvalOp.anchorPair_iff_fnPtr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') {f : String} {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hv : v = .fnPtr f τs τ_fn τ_fn_0) (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γw Α ad) :
    ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ (Env.consAnon v Ω').anchors := by
  have hp : ((Env.consAnon v Ω').anchors).Perm Ω.anchors :=
    (EvalOp.folds_perm_fnPtr h hv).flatMap_right foldAnchors
  intro a b
  exact ⟨fun hab => hp.mem_iff.mpr hab.mem_anchors,
    fun hab => Env.anchorPair_of_mem_anchors hD hwf (hp.mem_iff.mp hab)⟩

/-! ### The visible-anchor collapse on `Γ^Ω` -/

section Collapse

variable {ρ : Lifetime → Lifetime} {Γ₀ : BC.LftCtx} {Ω Ω' : Env}

/-- A lifetime reached from a live lifetime `r` is collapsed onto `r`. -/
theorem Env.VisibleAnchorCollapse.eq_root (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors)
    (hnd : Ω'.hidden.Nodup) (hΓ : ∀ x ∈ Γ₀.live, x ∉ Ω'.hidden) {r x : Lifetime}
    (hr : r ∈ Γ₀.live) (hx : Relation.TransGen (fun a b => (a, b) ∈ Ω'.anchors) r x) :
    ρ x = r := by
  obtain ⟨hl, -, hrx⟩ :=
    (hvac x).1 ⟨r, hr, Relation.TransGen.mono (fun a b h => (hAP a b).mpr h) _ _ hx⟩
  exact Env.anchorRoot_unique hnd (hΓ _ hl) (hΓ _ hr)
    (Relation.TransGen.mono (fun a b h => (hAP a b).mp h) _ _ hrx) hx

/-- **The anchor constraints of `Γ^Ω` along the collapse**: an anchor pair `ζ ≤ η` with a live or
    hidden anchor maps to `ρ(ζ) = ρ(η)` (both are collapsed onto the root of the chain) or has a
    dead image of its anchor. -/
theorem Env.VisibleAnchorCollapse.anchor_lftLe (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors)
    (hnd : Ω'.hidden.Nodup) (hΓ : ∀ x ∈ Γ₀.live, x ∉ Ω'.hidden) {ζ η : Lifetime}
    (h : (ζ, η) ∈ Ω'.anchors) (hζ : ζ ∈ Γ₀.live ∨ ζ ∈ Ω'.hidden) :
    BC.LftLe Γ₀ (some (ρ ζ)) (some (ρ η)) := by
  by_cases hR : ∃ r ∈ Γ₀.live, Relation.TransGen (Env.AnchorPair Ω) r ζ
  · obtain ⟨r, hr, hrζ⟩ := hR
    have hrζ' := Relation.TransGen.mono (fun a b h => (hAP a b).mp h) _ _ hrζ
    rw [hvac.eq_root hAP hnd hΓ hr hrζ', hvac.eq_root hAP hnd hΓ hr (hrζ'.tail h)]
    exact .reflOld rfl
  · rw [(hvac ζ).2 hR]
    rcases hζ with hζ | hζ
    · rw [hvac.eq_root hAP hnd hΓ hζ (.single h)]
      exact .reflOld rfl
    · exact .deadLe (.dead rfl fun hl => hΓ ζ hl hζ)

/-- **The frozen hidden lifetimes along the collapse**: a hidden lifetime reached from a frozen
    lifetime is collapsed onto it. -/
theorem Env.VisibleAnchorCollapse.frz_mem (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors)
    (hnd : Ω'.hidden.Nodup) (hΓ : ∀ x ∈ Γ₀.live, x ∉ Ω'.hidden) {y : Lifetime}
    (hy : y ∈ Env.frz Γ₀ Ω') : ρ y ∈ Γ₀.frozen := by
  obtain ⟨f, hf, hfy⟩ := Env.mem_reach.mp hy
  rw [hvac.eq_root hAP hnd hΓ (Γ₀.frozenLive hf)
    (Relation.TransGen.mono (fun a b h => h.1) _ _ hfy)]
  exact hf

/-- The collapse moves only hidden lifetimes. -/
theorem Env.VisibleAnchorCollapse.moves_hidden (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors) {η : Lifetime} (hne : ρ η ≠ η) :
    η ∈ Ω'.hidden := by
  by_contra hη
  apply hne
  refine (hvac η).2 fun ⟨r, _, hr⟩ => hη ?_
  cases hr with
  | single h => exact Env.mem_hidden_of_mem_anchors ((hAP _ _).mp h)
  | tail _ h => exact Env.mem_hidden_of_mem_anchors ((hAP _ _).mp h)

/-- The collapse moves lifetimes onto live lifetimes. -/
theorem Env.VisibleAnchorCollapse.moves_live (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    {η : Lifetime} (hne : ρ η ≠ η) : ρ η ∈ Γ₀.live := by
  by_cases hR : ∃ r ∈ Γ₀.live, Relation.TransGen (Env.AnchorPair Ω) r η
  · exact ((hvac η).1 hR).1
  · exact absurd ((hvac η).2 hR) hne

/-- **The image of `Γ_0^Ω` extended by the equivalences, along the visible-anchor collapse, is
    below `Γ_0`** (the hidden-extension counterpart of `BC.LftCtx.withCollapse_image_le`). -/
theorem BC.LftCtx.withCollapse_image_le_hctx (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors)
    (hnd : Ω'.hidden.Nodup) (hΓ : ∀ x ∈ Γ₀.live, x ∉ Ω'.hidden) (hup : Env.UpWf Γ₀ Ω')
    {hX hρ} :
    BC.Ctx.Le ((BC.LftCtx.withCollapse (Env.hctx Γ₀ Ω') Ω'.hidden ρ hX hρ).substLifetimes ρ)
      Γ₀ := by
  have hfix : ∀ x ∈ Γ₀.live, ρ x = x := fun x hx => by
    by_contra hne
    exact hΓ x hx (hvac.moves_hidden hAP hne)
  refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hl => hx ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    rcases Finset.mem_union.mp hc₀ with hc₀ | hc₀
    · rcases Finset.mem_union.mp hc₀ with hc₁ | hc₁
      · rcases Finset.mem_union.mp hc₁ with hc₂ | hc₂
        · obtain ⟨hs, hl⟩ := Γ₀.liveValid c₀ hc₂
          simp only [BC.LftConstraint.substLifetimes, hfix _ hs, hfix _ hl]
          exact .assum hc₂
        · obtain ⟨hc₃, hs⟩ := Finset.mem_filter.mp hc₂
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc₃)
          obtain ⟨hp, -⟩ := List.mem_filter.mp hp
          simp only [BC.LftConstraint.substLifetimes]
          exact hvac.anchor_lftLe hAP hnd hΓ hp hs
      · obtain ⟨hc₂, hsh, hl, -⟩ := Env.mem_hctxUp.mp hc₁
        simp only [BC.LftConstraint.substLifetimes, hfix _ hl]
        by_cases hR : ∃ r ∈ Γ₀.live, Relation.TransGen (Env.AnchorPair Ω) r c₀.shorter
        · obtain ⟨hρl, -, hρr⟩ := (hvac c₀.shorter).1 hR
          have hreach : c₀.shorter ∈ Env.reach Ω' {ρ c₀.shorter} := by
            refine Env.mem_reach.mpr ⟨ρ c₀.shorter, Finset.mem_singleton_self _, ?_⟩
            exact Relation.TransGen.mono (fun a b h =>
              ⟨(hAP a b).mp h, Env.mem_hidden_of_mem_anchors ((hAP a b).mp h)⟩) _ _ hρr
          exact hup.2.2 (ρ c₀.shorter) hρl c₀ hc₂ hreach
        · rw [(hvac c₀.shorter).2 hR]
          exact .deadLe (.dead rfl fun hlive => hΓ c₀.shorter hlive hsh)
    · obtain ⟨η, hη, hc⟩ := Finset.mem_biUnion.mp hc₀
      obtain ⟨hηX, hne⟩ := Finset.mem_filter.mp hη
      have hρρ : ρ (ρ η) = ρ η := hfix _ (hvac.moves_live hne)
      rcases Finset.mem_insert.mp hc with rfl | hc
      · simp only [BC.LftConstraint.substLifetimes, hρρ]
        exact .reflOld rfl
      · rw [Finset.mem_singleton.mp hc]
        simp only [BC.LftConstraint.substLifetimes, hρρ]
        exact .reflOld rfl
  · refine Finset.mem_image.mpr ⟨x, ?_, hfix x hl⟩
    exact Finset.mem_union_left _ hl

end Collapse

/-- **Lemma FPB in the hidden extension** (`reports/bc3-hcs-design-v16.md` §5.6, LLBCα change
    L6): a function pointer well formed in `Γ_0^Ω`, its visible type valid in `Γ_0`, collapsed
    along a visible-anchor collapse `ρ` of `(Γ_0, Ω)` and then erased as by EndValue-FnPtr, is well
    formed and valid in `Γ_0`, with the same visible type. `Ω'` has the anchor pairs of `Ω`
    (`hAP`); the clause is read in `Γ_0^{Ω'}`. -/
theorem Value.WellFormed.fnPtr_collapse_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} {ρ : Lifetime → Lifetime} {f : String} {τs : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} (hD : D.WellFormed)
    (hvac : Env.VisibleAnchorCollapse ρ Γ₀ Ω)
    (hAP : ∀ a b, Env.AnchorPair Ω a b ↔ (a, b) ∈ Ω'.anchors)
    (hnd : Ω'.hidden.Nodup) (hΓ : ∀ x ∈ Γ₀.live, x ∉ Ω'.hidden) (hup : Env.UpWf Γ₀ Ω')
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ (Env.hctx Γ₀ Ω') ∅)
    (hvalid : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes (Γ₀.extend Ω'.hidden []))
    (hτfn : τ_fn.ValidLifetimes Γ₀) :
    (Value.fnPtr f ((τs.map (BC.Ty.substLifetimes ρ)).map (BC.Ty.endDeadLifetimes Γ₀))
        τ_fn ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).WellFormed D Δ Γ₀ ∅ ∧
      (Value.fnPtr f ((τs.map (BC.Ty.substLifetimes ρ)).map (BC.Ty.endDeadLifetimes Γ₀))
        τ_fn ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).AllValidLifetimes Γ₀ := by
  have hmv : ∀ η, ρ η ≠ η → η ∈ Ω'.hidden := fun η hne => hvac.moves_hidden hAP hne
  have hfix : ∀ x ∈ Γ₀.live, ρ x = x := fun x hx => by
    by_contra hne
    exact hΓ x hx (hmv x hne)
  have hXl : ∀ η ∈ Ω'.hidden, ρ η ≠ η → η ∈ (Env.hctx Γ₀ Ω').live := fun η hη _ =>
    Finset.mem_union_right _ (List.mem_toFinset.mpr hη)
  have hρl : ∀ η ∈ Ω'.hidden, ρ η ≠ η → ρ η ∈ (Env.hctx Γ₀ Ω').live := fun _ _ hne =>
    Finset.mem_union_left _ (hvac.moves_live hne)
  set Ξ := BC.LftCtx.withCollapse (Env.hctx Γ₀ Ω') Ω'.hidden ρ hXl hρl with hΞ
  have hc : LftSubstCompat ρ Ξ := BC.LftCtx.withCollapse_compat hmv
  -- the clause, in the context extended by the equivalences
  have hle : BC.Ctx.Le (Env.hctx Γ₀ Ω') Ξ :=
    ⟨fun c hc => .assum (Finset.mem_union_left _ hc), fun _ hx => .dead rfl hx⟩
  have hwfΞ : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Ξ ∅ :=
    Value.WellFormed.fnPtr_mono hD hle (fun _ α hd => by
      cases hd with
      | dead hdeq hn => cases hdeq; exact .dead rfl hn
      | emptyDead hdeq => cases hdeq; exact .emptyDead rfl) hwf
  have hvalidΞ : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Ξ :=
    Value.AllValidLifetimes.monoLive (Γ := Γ₀.extend Ω'.hidden []) (Γ' := Ξ)
      (fun x h => (Env.hctx_live_iff Γ₀ Ω' x).mpr h) hvalid
  -- collapsed along `ρ`
  have hwfρ := Value.WellFormed.fnPtr_substLifetimes hD ρ hc hwfΞ hvalidΞ
  rw [hc.tight_eq, Finset.image_empty] at hwfρ
  simp only [Value.substLifetimes] at hwfρ
  -- `ρ` changes `τ_fn` only in its layout annotations
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτfn, -⟩ := id hwf
  have hτρ : BC.Ty.LayoutEquivalent D τ_fn (τ_fn.substLifetimes ρ) := by
    rw [BC.Ty.substLifetimes_eq_mapOpt]
    exact BC.Ty.layoutEquivalent_mapOptLifetimes hD rfl τ_fn hwτfn.toL hwτfn.closed
      fun x hx => by simp [hfix x (BC.Ty.lifetimes_allLive hτfn x hx)]
  obtain ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, -, hwfs, hsym, hvalidS, hmove, hforget,
    hγ, hpin, hw₀, -⟩ := hwfρ
  have hwρ : (τ_fn.substLifetimes ρ).WellFormed D Δ.toBC := by
    rw [BC.Ty.substLifetimes_eq_mapOpt]
    exact BC.Ty.wellFormed_mapOptLifetimes hD _ hwτfn
  have hback : BC.SharedSubtype D Δ.toBC (Ξ.substLifetimes ρ) (τ_fn.substLifetimes ρ) τ_fn :=
    (hτρ.subtypeRecCS hD .shared Δ.toBC _ ∅ hwτfn.closed hwρ.closed hwτfn.toL hwρ.toL).2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape⟩ := id hwf
  have hT : (Value.fnPtr f (τs.map (BC.Ty.substLifetimes ρ)) τ_fn
      (τ_fn_0.substLifetimes ρ)).WellFormed D Δ (Ξ.substLifetimes ρ) ∅ :=
    ⟨f_d, hf, hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτfn, hwfs, hsym, hvalidS, hmove, hforget,
      hγ, BC.SubtypeM.trans hpin hback, hw₀, hshape.2⟩
  -- erased in `Γ_0`, as by EndValue-FnPtr
  have hleT : BC.Ctx.Le (Ξ.substLifetimes ρ) Γ₀ :=
    BC.LftCtx.withCollapse_image_le_hctx hvac hAP hnd hΓ hup
  have hw₁ : (Value.fnPtr f (τs.map (BC.Ty.substLifetimes ρ)) τ_fn
      (τ_fn_0.substLifetimes ρ)).WellFormed D Δ Γ₀ ∅ true :=
    (hT.to_allowDead hD).mono hD hleT
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        change y ∈ (Env.hctx Γ₀ Ω').frozen at hy
        rw [Env.hctx_frozen] at hy
        rcases Finset.mem_union.mp hy with hy | hy
        · rw [hfix y (Γ₀.frozenLive hy)]
          exact hy
        · exact hvac.frz_mem hAP hnd hΓ hy)
      (fun h => absurd h (by simp)) (fun η hη _ => by simp [Value.hidden] at hη)
  obtain ⟨-, -, -, -, -, -, -, -, -, hwτ, hwfs₁, -, -, -, -, -, -, hw₀₁, -⟩ := id hw₁
  have hτ : BC.Ty.EndLifetimes D Γ₀ τ_fn τ_fn := by
    have h := BC.Ty.EndLifetimes.endDead hD Γ₀ hwτ
    rwa [endDead_self_of_valid hτfn] at h
  have hτ₀ := BC.Ty.EndLifetimes.endDead hD Γ₀ hw₀₁
  have hall : (Value.fnPtr f ((τs.map (BC.Ty.substLifetimes ρ)).map
      (BC.Ty.endDeadLifetimes Γ₀)) τ_fn
      ((τ_fn_0.substLifetimes ρ).endDeadLifetimes Γ₀)).AllValidLifetimes Γ₀ := by
    refine ⟨fun τ hτm => ?_, hτfn, hτ₀.allValid_right⟩
    obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτm
    exact (BC.Ty.EndLifetimes.endDead hD Γ₀ (hwfs₁ τ' hτ')).allValid_right
  exact ⟨(hw₁.fnPtr_endDead hD hτ hτ₀).fnPtr_toStrict hD hall, hall⟩

end BorrowCheck.LLBCA

end
