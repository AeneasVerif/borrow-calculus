module

public import BorrowCheck.LLBCA.Anchors
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.BC.Proofs.EndCongr


/-!
# Basic facts on anchors, reachability and the hidden extension `Γ^Ω`

Proof-only. The anchors and hidden lifetimes are read off `Value.folds`
(`Env.hidden_eq_folds`); every anchored lifetime is hidden (`Env.mem_hidden_of_mem_anchors`).
`Γ^Ω` weakens `Γ ∪ {hidden(Ω), ∅}` with the same live lifetimes (`Env.extend_le_hctx`,
`Env.hctx_live_iff`), so the judgements that read only liveness agree in the two contexts
(`BC.LftLive.hctx_iff`, `BC.LftDead.hctx_iff`, `Value.AllValidLifetimes.hctx_iff`); its frozen set
adds only hidden lifetimes (`Env.frz_subset_hidden`) and is closed upwards along its constraints
when `Γ`'s is (`Env.hctx_frozen_up`); it depends only on the sets of hidden lifetimes and anchors
(`Env.hctx_congr`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

theorem BC.LftCtx.mem_extend_nil_constraints' {Γ : BC.LftCtx} {X : List Lifetime}
    {c : BC.LftConstraint} : c ∈ (Γ.extend X []).constraints ↔ c ∈ Γ.constraints := by
  simp [BC.LftCtx.extend, BC.LftCtx.kill]

/-! ### Folds, hidden lifetimes and anchors -/

mutual
theorem Value.hidden_eq_folds : ∀ v : Value, v.hidden = v.folds.flatMap (·.1)
  | .lit .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. | .bot none _ => by
      simp [Value.hidden, Value.folds]
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.hidden, Value.folds]
      exact Value.hidden_eq_folds v
  | .tuple vs => by
      simp only [Value.hidden, Value.folds]
      exact Values.hidden_eq_folds vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.hidden, Value.folds, List.flatMap_cons]
      rw [Values.hidden_eq_folds vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.hidden, Value.folds, List.flatMap_cons, List.nil_append]
      exact Values.hidden_eq_folds vs

theorem Values.hidden_eq_folds :
    ∀ vs : List Value, Values.hidden vs = (Values.folds vs).flatMap (·.1)
  | [] => rfl
  | v :: vs => by
      simp only [Values.hidden, Values.folds, List.flatMap_append]
      rw [Value.hidden_eq_folds v, Values.hidden_eq_folds vs]
end

theorem Env.hidden_eq_folds (Ω : Env) : Ω.hidden = Ω.folds.flatMap (·.1) := by
  simp only [Env.hidden, Env.folds, List.flatMap_assoc]
  exact congrArg (List.flatMap · Ω.bindings) (funext fun p => Value.hidden_eq_folds p.2)

theorem mem_foldAnchors {f : List Lifetime × Option Lifetime} {ζ η : Lifetime} :
    (ζ, η) ∈ foldAnchors f ↔ f.2 = some ζ ∧ η ∈ f.1 := by
  obtain ⟨ηs, ζ'⟩ := f
  cases ζ' with
  | none => simp [foldAnchors]
  | some ζ' => simp [foldAnchors, eq_comm, and_comm]

theorem Env.mem_anchors {Ω : Env} {ζ η : Lifetime} :
    (ζ, η) ∈ Ω.anchors ↔ ∃ ηs, (ηs, some ζ) ∈ Ω.folds ∧ η ∈ ηs := by
  simp only [Env.anchors, List.mem_flatMap, mem_foldAnchors]
  constructor
  · rintro ⟨⟨ηs, ζ'⟩, hf, rfl, hη⟩
    exact ⟨ηs, hf, hη⟩
  · rintro ⟨ηs, hf, hη⟩
    exact ⟨(ηs, some ζ), hf, rfl, hη⟩

/-- Every anchored lifetime is hidden. -/
theorem Env.mem_hidden_of_mem_anchors {Ω : Env} {ζ η : Lifetime} (h : (ζ, η) ∈ Ω.anchors) :
    η ∈ Ω.hidden := by
  obtain ⟨ηs, hf, hη⟩ := Env.mem_anchors.mp h
  rw [Env.hidden_eq_folds]
  exact List.mem_flatMap.mpr ⟨_, hf, hη⟩

theorem Env.anchorStep_iff {Ω : Env} {ζ η : Lifetime} :
    Env.AnchorStep Ω ζ η ↔ (ζ, η) ∈ Ω.anchors :=
  ⟨fun h => h.1, fun h => ⟨h, Env.mem_hidden_of_mem_anchors h⟩⟩

theorem Env.Reaches.mem_hidden {Ω : Env} {P : Lifetime → Prop} {η : Lifetime}
    (h : Env.Reaches Ω P η) : η ∈ Ω.hidden := by
  obtain ⟨_, _, h⟩ := h
  cases h with
  | single h => exact h.2
  | tail _ h => exact h.2

open Classical in
theorem Env.mem_reach {Ω : Env} {Z : Finset Lifetime} {η : Lifetime} :
    η ∈ Ω.reach Z ↔ Env.Reaches Ω (· ∈ Z) η := by
  unfold Env.reach
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mpr h.mem_hidden, h⟩⟩

theorem Env.reach_subset_hidden (Ω : Env) (Z : Finset Lifetime) :
    Ω.reach Z ⊆ Ω.hidden.toFinset := fun _ h =>
  List.mem_toFinset.mpr (Env.mem_reach.mp h).mem_hidden

theorem Env.reach_mono {Ω : Env} {Z Z' : Finset Lifetime} (h : Z ⊆ Z') :
    Ω.reach Z ⊆ Ω.reach Z' := fun _ hη => by
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  exact Env.mem_reach.mpr ⟨ζ, h hζ, hr⟩

open Classical in
theorem Env.mem_chain {Ω : Env} {α₀ ζ : Lifetime} :
    ζ ∈ Ω.chain α₀ ↔ Relation.TransGen (Env.ChainStep Ω) ζ α₀ := by
  unfold Env.chain
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mpr ?_, h⟩⟩
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.mp h
  exact hb.2

/-! ### The hidden extension `Γ^Ω` -/

theorem Env.frz_subset_hidden (Γ : BC.LftCtx) (Ω : Env) : Env.frz Γ Ω ⊆ Ω.hidden.toFinset :=
  Env.reach_subset_hidden Ω Γ.frozen

theorem Env.frz_subset_prot (Γ : BC.LftCtx) (Ω : Env) : Env.frz Γ Ω ⊆ Env.prot Γ Ω :=
  Env.reach_mono Γ.frozenLive

theorem Env.hctx_live (Γ : BC.LftCtx) (Ω : Env) :
    (Env.hctx Γ Ω).live = Γ.live ∪ Ω.hidden.toFinset := rfl

theorem Env.hctx_frozen (Γ : BC.LftCtx) (Ω : Env) :
    (Env.hctx Γ Ω).frozen = Γ.frozen ∪ Env.frz Γ Ω := rfl

open Classical in
theorem Env.mem_hctxAnchors {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint} :
    c ∈ Env.hctxAnchors Γ Ω ↔
      (c.shorter, c.longer) ∈ Ω.anchors ∧ (c.shorter ∈ Γ.live ∨ c.shorter ∈ Ω.hidden) := by
  unfold Env.hctxAnchors
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hs⟩
    exact ⟨(List.mem_filter.mp hp).1, hs⟩
  · rintro ⟨hp, hs⟩
    refine ⟨⟨(c.shorter, c.longer), List.mem_filter.mpr ⟨hp, ?_⟩, rfl⟩, hs⟩
    exact decide_eq_true (Env.mem_hidden_of_mem_anchors hp)

open Classical in
theorem Env.mem_hctxUp {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint} :
    c ∈ Env.hctxUp Γ Ω ↔
      c ∈ Ω.upConstraints ∧ c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧ c.longer ∉ Ω.hidden := by
  unfold Env.hctxUp
  rw [Finset.mem_filter]

theorem Env.mem_hctx_constraints {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint} :
    c ∈ (Env.hctx Γ Ω).constraints ↔ c ∈ Γ.constraints ∨
      ((c.shorter, c.longer) ∈ Ω.anchors ∧ (c.shorter ∈ Γ.live ∨ c.shorter ∈ Ω.hidden)) ∨
      (c ∈ Ω.upConstraints ∧ c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧ c.longer ∉ Ω.hidden) := by
  change c ∈ (Γ.constraints ∪ Env.hctxAnchors Γ Ω) ∪ Env.hctxUp Γ Ω ↔ _
  rw [Finset.mem_union, Finset.mem_union, Env.mem_hctxAnchors, Env.mem_hctxUp, or_assoc]

/-- `Γ^Ω` has the live lifetimes of `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.hctx_live_iff (Γ : BC.LftCtx) (Ω : Env) (x : Lifetime) :
    x ∈ (Env.hctx Γ Ω).live ↔ x ∈ (Γ.extend Ω.hidden []).live := by
  rw [BC.LftCtx.extend_nil_live, Env.hctx_live, Finset.mem_union, List.mem_toFinset]

/-- `Γ^Ω` weakens `Γ ∪ {hidden(Ω), ∅}`: the same live lifetimes, more constraints. -/
theorem Env.extend_le_hctx (Γ : BC.LftCtx) (Ω : Env) :
    BC.Ctx.Le (Γ.extend Ω.hidden []) (Env.hctx Γ Ω) := by
  refine ⟨fun c hc => .assum ?_, fun x hx => .dead rfl fun hl => hx ((Env.hctx_live_iff Γ Ω x).mp hl)⟩
  exact Env.mem_hctx_constraints.mpr (.inl (BC.LftCtx.mem_extend_nil_constraints'.mp hc))

/-- A derivation in `Γ` starting from a frozen lifetime stays frozen when `Γ.frozen` is
    upward-closed along `Γ.constraints`. -/
private theorem lftLe_frozen_up {Γ : BC.LftCtx}
    (hΓ : ∀ c ∈ Γ.constraints, c.shorter ∈ Γ.frozen → c.longer ∈ Γ.frozen)
    {a b : Option Lifetime} (h : BC.LftLe Γ a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ.frozen → y ∈ Γ.frozen := by
  induction h with
  | refl he =>
      intro x y hx hy hxf
      rw [hx, hy] at he
      cases he
      exact hxf
  | assum hc =>
      intro x y hx hy hxf
      cases hx
      cases hy
      exact hΓ _ hc hxf
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxf
      obtain ⟨z, hz, _⟩ := h₁.live_right x hx (Γ.frozenLive hxf)
      exact ih₂ z y hz hy (ih₁ x z hx hz hxf)
  | deadLe hd =>
      intro x _ hx _ hxf
      subst hx
      exact absurd (Γ.frozenLive hxf) (BC.LftDead.not_live hd)

/-- The frozen lifetimes of `Γ^Ω` are closed upwards along its constraints when `Γ`'s are, no
    hidden lifetime is live in `Γ`, and `up_wf(Γ, Ω)` holds (§3.2). -/
theorem Env.hctx_frozen_up {Γ : BC.LftCtx} {Ω : Env} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hΓ : ∀ c ∈ Γ.constraints, c.shorter ∈ Γ.frozen → c.longer ∈ Γ.frozen)
    (hup : Env.UpWf Γ Ω) :
    ∀ c ∈ (Env.hctx Γ Ω).constraints, c.shorter ∈ (Env.hctx Γ Ω).frozen →
      c.longer ∈ (Env.hctx Γ Ω).frozen := by
  intro c hc hs
  rw [Env.hctx_frozen] at hs ⊢
  rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu, hsh, _⟩
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact Finset.mem_union_left _ (hΓ c hc hs)
    · exact absurd (Γ.liveValid c hc).1
        (hX _ (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hs)))
  · refine Finset.mem_union_right _ (Env.mem_reach.mpr ?_)
    rcases Finset.mem_union.mp hs with hs | hs
    · exact ⟨c.shorter, hs, .single (Env.anchorStep_iff.mpr ha)⟩
    · obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hs
      exact ⟨ζ, hζ, .tail hr (Env.anchorStep_iff.mpr ha)⟩
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact absurd (Γ.frozenLive hs) (hX _ hsh)
    · obtain ⟨β, hβ, hr⟩ := Env.mem_reach.mp hs
      have hreach : c.shorter ∈ Ω.reach {β} :=
        Env.mem_reach.mpr ⟨β, Finset.mem_singleton_self β, hr⟩
      have hle : BC.LftLe Γ (some β) (some c.longer) :=
        hup.2.2 β (Γ.frozenLive hβ) c hcu hreach
      exact Finset.mem_union_left _ (lftLe_frozen_up hΓ hle β c.longer rfl rfl hβ)

/-- `Γ^Ω` depends only on the hidden lifetimes, anchors and upward hidden constraints of `Ω`. -/
theorem Env.hctx_congr {Γ : BC.LftCtx} {Ω₁ Ω₂ : Env}
    (hh : ∀ x, x ∈ Ω₁.hidden ↔ x ∈ Ω₂.hidden)
    (ha : ∀ p, p ∈ Ω₁.anchors ↔ p ∈ Ω₂.anchors)
    (hu : Ω₁.upConstraints = Ω₂.upConstraints := by rfl) : Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ := by
  have hstep : Env.AnchorStep Ω₁ = Env.AnchorStep Ω₂ := by
    funext ζ η
    simp only [Env.AnchorStep, ha, hh]
  have hreach : ∀ Z, Ω₁.reach Z = Ω₂.reach Z := fun Z => by
    ext η
    simp only [Env.mem_reach, Env.Reaches, hstep]
  have hanch : Env.hctxAnchors Γ Ω₁ = Env.hctxAnchors Γ Ω₂ := by
    ext c
    simp only [Env.mem_hctxAnchors, ha, hh]
  have hup : Env.hctxUp Γ Ω₁ = Env.hctxUp Γ Ω₂ := by
    ext c
    simp only [Env.mem_hctxUp, hu, hh]
  apply BC.LftCtx.ext
  · change Γ.live ∪ Ω₁.hidden.toFinset = Γ.live ∪ Ω₂.hidden.toFinset
    congr 1
    ext x
    simp only [List.mem_toFinset, hh]
  · change Γ.frozen ∪ Ω₁.reach Γ.frozen = Γ.frozen ∪ Ω₂.reach Γ.frozen
    rw [hreach]
  · change (Γ.constraints ∪ Env.hctxAnchors Γ Ω₁) ∪ Env.hctxUp Γ Ω₁ =
      (Γ.constraints ∪ Env.hctxAnchors Γ Ω₂) ∪ Env.hctxUp Γ Ω₂
    rw [hanch, hup]

/-- `Γ^Ω` depends only on the folds and upward hidden constraints of `Ω`. -/
theorem Env.hctx_eq_of_folds {Γ : BC.LftCtx} {Ω₁ Ω₂ : Env} (h : Ω₁.folds = Ω₂.folds)
    (hu : Ω₁.upConstraints = Ω₂.upConstraints := by rfl) :
    Env.hctx Γ Ω₁ = Env.hctx Γ Ω₂ :=
  Env.hctx_congr (fun x => by rw [Env.hidden_eq_folds, Env.hidden_eq_folds, h])
    (fun p => by simp only [Env.anchors, h]) hu

theorem BC.LftLive.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {x : Lifetime} :
    BC.LftLive (Env.hctx Γ Ω) x ↔ BC.LftLive (Γ.extend Ω.hidden []) x :=
  Env.hctx_live_iff Γ Ω x

theorem BC.LftValid.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {x : Option Lifetime} :
    BC.LftValid (Env.hctx Γ Ω) x ↔ BC.LftValid (Γ.extend Ω.hidden []) x := by
  cases x with
  | none => exact Iff.rfl
  | some x => simpa only [BC.LftValid_some, BC.LftLive] using Env.hctx_live_iff Γ Ω x

theorem BC.LftDead.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {x : Option Lifetime} :
    BC.LftDead (Env.hctx Γ Ω) x ↔ BC.LftDead (Γ.extend Ω.hidden []) x := by
  constructor
  · intro h
    cases h with
    | emptyDead hx => exact .emptyDead hx
    | dead hx hn => exact .dead hx fun hl => hn ((Env.hctx_live_iff Γ Ω _).mpr hl)
  · intro h
    cases h with
    | emptyDead hx => exact .emptyDead hx
    | dead hx hn => exact .dead hx fun hl => hn ((Env.hctx_live_iff Γ Ω _).mp hl)

theorem Value.AllValidLifetimes.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {v : Value} :
    v.AllValidLifetimes (Env.hctx Γ Ω) ↔ v.AllValidLifetimes (Γ.extend Ω.hidden []) :=
  ⟨Value.AllValidLifetimes.monoLive fun _ h => (Env.hctx_live_iff Γ Ω _).mp h,
    Value.AllValidLifetimes.monoLive fun _ h => (Env.hctx_live_iff Γ Ω _).mpr h⟩

private theorem BC.LftValid.mono_live {Γ Γ' : BC.LftCtx} (hl : ∀ x, x ∈ Γ.live → x ∈ Γ'.live) :
    ∀ {a : Option Lifetime}, BC.LftValid Γ a → BC.LftValid Γ' a
  | none, _ => BC.LftValid_none
  | some a, h => BC.LftValid_some.mpr (hl a (BC.LftValid_some.mp h))

mutual
/-- `no_lft` reads only liveness. -/
theorem Value.noLifetimeFor.mono_live {Γ Γ' : BC.LftCtx} (hl : ∀ x, x ∈ Γ.live → x ∈ Γ'.live) :
    ∀ {v : Value}, v.noLifetimeFor Γ → v.noLifetimeFor Γ'
  | .lit .., _ => by simp only [Value.noLifetimeFor]
  | .fnPtr .., _ => by simp only [Value.noLifetimeFor]
  | .bot none _, _ => by simp only [Value.noLifetimeFor]
  | .bot (some w) _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.mono_live hl (v := w) h
  | .var _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.mono_live hl (v := w) h
  | .box w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.mono_live hl (v := w) h
  | .ifThenElse _ _ w _ _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Value.noLifetimeFor.mono_live hl (v := w) h
  | .tuple vs, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.mono_live hl (vs := vs) h
  | .adt _ _ _ _ _ vs _ _ _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact Values.noLifetimeFor.mono_live hl (vs := vs) h
  | .variants _ _ _ vs _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact fun w hw => Value.noLifetimeFor.mono_live hl (h w hw)
  | .mutLoan .., h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, hl _ h.2⟩
  | .mutBorrow _ _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, BC.LftValid.mono_live hl h.2.1,
        Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact BC.LftValid.mono_live hl h
  | .deadMutBorrow _ _ _ _ _ (some w), h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, Value.noLifetimeFor.mono_live hl (v := w) h.2⟩
  | .cyclicMutLoan .., h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact BC.LftValid.mono_live hl h
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, Value.noLifetimeFor.mono_live hl (v := w) h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, BC.LftValid.mono_live hl h.2.1,
        Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩
  | .virtualMutLoan _ _ w _ _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, hl _ h.2.1, Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩
  | .fakeMutLoan _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, Value.noLifetimeFor.mono_live hl (v := w) h.2⟩
  | .shrLoan _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, Value.noLifetimeFor.mono_live hl (v := w) h.2⟩
  | .shrBorrow .., h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, BC.LftValid.mono_live hl h.2⟩
  | .deadShrBorrow _ _ _ none, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact BC.LftValid.mono_live hl h
  | .deadShrBorrow _ _ _ (some w), h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, Value.noLifetimeFor.mono_live hl (v := w) h.2⟩
  | .resBorrow .., h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, hl _ h.2.1, hl _ h.2.2.1, BC.LftValid.mono_live hl h.2.2.2⟩
  | .activatedResBorrow _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, BC.LftValid.mono_live hl h.2.1,
        Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩
  | .cyclicResBorrow .., h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, BC.LftValid.mono_live hl h.2⟩
  | .resLoan _ _ _ _ _ w _ _ _ _ _, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, BC.LftValid.mono_live hl h.2.1, hl _ h.2.2.1,
        BC.LftValid.mono_live hl h.2.2.2.1, Value.noLifetimeFor.mono_live hl (v := w) h.2.2.2.2⟩
  | .activatedResLoan _ _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨BC.LftValid.mono_live hl h.1, BC.LftValid.mono_live hl h.2.1,
        Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ _ w, h => by
      simp only [Value.noLifetimeFor] at h ⊢
      exact ⟨hl _ h.1, hl _ h.2.1, Value.noLifetimeFor.mono_live hl (v := w) h.2.2⟩

theorem Values.noLifetimeFor.mono_live {Γ Γ' : BC.LftCtx} (hl : ∀ x, x ∈ Γ.live → x ∈ Γ'.live) :
    ∀ {vs : List Value}, (∀ v ∈ vs, v.noLifetimeFor Γ) → ∀ v ∈ vs, v.noLifetimeFor Γ'
  | [], _ => fun _ hv => absurd hv List.not_mem_nil
  | v :: vs, h => fun w hw => by
      rcases List.mem_cons.mp hw with hwv | hw
      · exact hwv ▸ Value.noLifetimeFor.mono_live hl (v := v) (h v List.mem_cons_self)
      · exact Values.noLifetimeFor.mono_live hl (vs := vs)
          (fun u hu => h u (List.mem_cons_of_mem _ hu)) w hw
end

theorem Value.noLifetimeFor.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {v : Value} :
    v.noLifetimeFor (Env.hctx Γ Ω) ↔ v.noLifetimeFor (Γ.extend Ω.hidden []) :=
  ⟨Value.noLifetimeFor.mono_live fun _ h => (Env.hctx_live_iff Γ Ω _).mp h,
    Value.noLifetimeFor.mono_live fun _ h => (Env.hctx_live_iff Γ Ω _).mpr h⟩

/-- `Γ^Ω` and `Γ ∪ {hidden(Ω), ∅}` have the same live lifetimes. -/
theorem Env.hctx_live_eq (Γ : BC.LftCtx) (Ω : Env) :
    (Env.hctx Γ Ω).live = (Γ.extend Ω.hidden []).live := by
  ext x
  exact Env.hctx_live_iff Γ Ω x

/-- BC lifetime ending only reads the live lifetimes of its context (the lifetimes of a
    context are its live ones, frozen lifetimes being live). -/
theorem BC.Ty.EndLifetimes.congr_live {D : BC.DeclCtx} {Γ Γ₂ : BC.LftCtx}
    (hl : Γ.live = Γ₂.live) {τ τ' : BC.Ty} (h : BC.Ty.EndLifetimes D Γ τ τ') :
    BC.Ty.EndLifetimes D Γ₂ τ τ' := by
  have hlifetimes : ∀ {K K' : BC.LftCtx}, K.live = K'.live → K.lifetimes = K'.lifetimes := by
    intro K K' h
    rw [BC.LftCtx.lifetimes, BC.LftCtx.lifetimes,
      Finset.union_eq_left.mpr (fun _ ha => K.frozenLive ha),
      Finset.union_eq_left.mpr (fun _ ha => K'.frozenLive ha), h]
  have hdead : ∀ {K K' : BC.LftCtx}, K.live = K'.live → ∀ α, BC.LftDead K α ↔ BC.LftDead K' α := by
    intro K K' h α
    cases α with
    | none => exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    | some a => simp only [BC.LftDead.some_iff, BC.LftLive, h]
  have hliveOpt : ∀ {K K' : BC.LftCtx}, K.live = K'.live → ∀ α,
      BC.LftLiveOpt K α → BC.LftLiveOpt K' α := by
    intro K K' h α hα
    cases α with
    | none => exact hα
    | some a => simpa only [BC.LftLiveOpt, h] using hα
  have hendLft : ∀ {K K' : BC.LftCtx}, K.live = K'.live → K.endLft = K'.endLft := by
    intro K K' h
    funext α
    unfold BC.LftCtx.endLft
    simp only [hdead h]
  induction h generalizing Γ₂ with
  | lit h₀ h₁ => exact .lit h₀ h₁
  | var h₀ h₁ => exact .var h₀ h₁
  | box h₀ h₁ _ ih => exact .box h₀ h₁ (ih hl)
  | mutBorrowDead h₀ h₁ hd _ _ ihp ihc =>
      exact .mutBorrowDead h₀ h₁ ((hdead hl _).mp hd) (ihp hl) (ihc hl)
  | mutBorrowLive h₀ h₁ hα _ _ ihp ihc =>
      exact .mutBorrowLive h₀ h₁ (hliveOpt hl _ hα) (ihp hl) (ihc hl)
  | shrBorrowDead h₀ h₁ hd _ ih => exact .shrBorrowDead h₀ h₁ ((hdead hl _).mp hd) (ih hl)
  | shrBorrowLive h₀ h₁ hα _ ih => exact .shrBorrowLive h₀ h₁ (hliveOpt hl _ hα) (ih hl)
  | resBorrow h₀ h₁ hα hβ _ _ ihp ihf =>
      exact .resBorrow h₀ h₁ (hendLft hl ▸ hα) (hendLft hl ▸ hβ) (ihp hl) (ihf hl)
  | mutLoanDead h₀ h₁ hd _ ih => exact .mutLoanDead h₀ h₁ ((hdead hl _).mp hd) (ih hl)
  | mutLoanLive h₀ h₁ hα _ ih => exact .mutLoanLive h₀ h₁ (hliveOpt hl _ hα) (ih hl)
  | shrLoanDead h₀ h₁ hd _ ih => exact .shrLoanDead h₀ h₁ ((hdead hl _).mp hd) (ih hl)
  | shrLoanLive h₀ h₁ hα _ ih => exact .shrLoanLive h₀ h₁ (hliveOpt hl _ hα) (ih hl)
  | resLoan h₀ h₁ hα hβ _ _ _ ihp ihc ihf =>
      exact .resLoan h₀ h₁ (hendLft hl ▸ hα) (hendLft hl ▸ hβ) (ihp hl) (ihc hl) (ihf hl)
  | bot h₀ h₁ hc => exact .bot h₀ h₁ hc
  | @fnPtr Γ Γ' _ _ _ _ _ _ _ _ _ _ _ βs h₀ h₁ hfr hΓ' hlen hlen' _ hτs _ hτ' hC hC' ihs ih =>
      subst hΓ'
      have hl' : (Γ.addLives βs).live = (Γ₂.addLives βs).live := by
        rw [BC.LftCtx.addLives_live, BC.LftCtx.addLives_live, hl]
      refine .fnPtrOld h₀ h₁ (by rwa [← hlifetimes hl]) rfl hlen hlen'
        (fun k hk => ihs k hk hl') hτs (ih hl') hτ' hC ?_
      rw [hC', show BC.endConstraints (Γ.addLives βs) =
        BC.endConstraints (Γ₂.addLives βs) from by
          funext C
          simp only [BC.endConstraints, hendLft hl']]
  | tuple h₀ h₁ hlen _ ih => exact .tuple h₀ h₁ hlen fun i hi => ih i hi hl
  | adt h₀ h₁ hlenα hα hlen _ ih =>
      exact .adt h₀ h₁ hlenα (fun i hi => hendLft hl ▸ hα i hi) hlen fun j hj => ih j hj hl
  | cons h₀ h₁ hlenτ hτ hlenυ _ ih => exact .cons h₀ h₁ hlenτ hτ hlenυ fun k hk => ih k hk hl
  | symbolic h₀ h₁ => exact .symbolic h₀ h₁
  | ifThenElse h₀ h₁ _ _ ih₀ ih₁ => exact .ifThenElse h₀ h₁ (ih₀ hl) (ih₁ hl)
  | variants h₀ h₁ hlenτ hτ hlenV hnone hlens _ ih =>
      exact .variants h₀ h₁ hlenτ hτ hlenV hnone hlens fun n υs υs' h k hk hk' =>
        ih n υs υs' h k hk hk' hl

open Classical in
/-- The lifetime-ending judgement only reads the live lifetimes of its context. -/
theorem Value.EndLifetimes.congr_live {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx}
    (hl : Γ.live = Γ'.live) {v v' : Value} (h : Value.EndLifetimes D Γ v v') :
    Value.EndLifetimes D Γ' v v' := by
  have hdead : ∀ α, BC.LftDead Γ α ↔ BC.LftDead Γ' α := fun α => by
    cases α with
    | none => exact ⟨fun _ => .emptyDead rfl, fun _ => .emptyDead rfl⟩
    | some a =>
        simp only [BC.LftDead.some_iff, BC.LftLive, hl]
  have hendLft : Γ.endLft = Γ'.endLft := by
    funext α
    unfold BC.LftCtx.endLft
    simp only [hdead]
  have hvalid : ∀ A, BC.LftSet.validIn Γ A = BC.LftSet.validIn Γ' A := fun A => by
    have hlo : BC.LftValid Γ = BC.LftValid Γ' := by
      funext α
      cases α with
      | none => rfl
      | some a => exact propext (by simp only [BC.LftValid_some, BC.LftLive, hl])
    unfold BC.LftSet.validIn
    exact Finset.filter_congr fun x _ => by rw [hlo]
  have hendDead : ∀ τ : BC.Ty, τ.endDeadLifetimes Γ = τ.endDeadLifetimes Γ' := fun τ => by
    unfold BC.Ty.endDeadLifetimes
    simp only [hdead]
  have B : ∀ {τ τ' : BC.Ty}, BC.Ty.EndLifetimes D Γ τ τ' →
      BC.Ty.EndLifetimes D Γ' τ τ' := fun h =>
    BC.Ty.EndLifetimes.congr_live hl h
  induction h with
  | lit hv hv' => exact .lit hv hv'
  | var hv hv' _ ih => exact .var hv hv' ih
  | mutLoan hv hv' h₁ hlen hs => exact .mutLoan hv hv' (B h₁) hlen fun i hi => B (hs i hi)
  | cyclicMutLoan hv hv' h₁ hlen hs =>
      exact .cyclicMutLoan hv (hvalid _ ▸ hv') (B h₁) hlen fun i hi => B (hs i hi)
  | fakeMutLoan hv hv' _ ih => exact .fakeMutLoan hv hv' ih
  | shrLoan hv hv' _ ih => exact .shrLoan hv hv' ih
  | shrBorrow hv hv' h₁ h₂ => exact .shrBorrow hv hv' (B h₁) (B h₂)
  | deadShrBorrowNone hv hv' h₁ h₂ => exact .deadShrBorrowNone hv hv' (B h₁) (B h₂)
  | deadShrBorrowSome hv hv' h₁ h₂ _ ih => exact .deadShrBorrowSome hv hv' (B h₁) (B h₂) ih
  | resBorrow hv hv' h₁ hlen hs h₂ h₃ =>
      exact .resBorrow hv hv' (B h₁) hlen (fun i hi => B (hs i hi)) (B h₂) (B h₃)
  | activatedResBorrow hv hv' h₁ h₂ _ ih => exact .activatedResBorrow hv hv' (B h₁) (B h₂) ih
  | cyclicResBorrow hv hv' h₁ hlen hs h₂ h₃ =>
      exact .cyclicResBorrow hv (hvalid _ ▸ hv') (B h₁) hlen (fun i hi => B (hs i hi)) (B h₂)
        (B h₃)
  | resLoan hv hv' h₁ _ h₂ hlen hs ih =>
      exact .resLoan hv hv' (B h₁) ih (B h₂) hlen fun i hi => B (hs i hi)
  | activatedResLoan hv hv' h₁ h₂ h₃ _ ih =>
      exact .activatedResLoan hv hv' (B h₁) (B h₂) (B h₃) ih
  | cyclicResLoan hv hv' h₁ hlen hs _ ih =>
      exact .cyclicResLoan hv (hvalid _ ▸ hv') (B h₁) hlen (fun i hi => B (hs i hi)) ih
  | box hv hv' _ ih => exact .box hv hv' ih
  | botNone hv hv' hc => exact .botNone hv hv' hc
  | botSome hv hv' _ hc ih => exact .botSome hv hv' ih hc
  | tuple hv hv' hlen _ ih => exact .tuple hv hv' hlen ih
  | mutBorrow hv hv' h₁ h₂ _ ih => exact .mutBorrow hv hv' (B h₁) (B h₂) ih
  | deadMutBorrowNone hv hv' h₁ h₂ h₃ h₄ => exact .deadMutBorrowNone hv hv' (B h₁) (B h₂) (B h₃) (B h₄)
  | deadMutBorrowSome hv hv' h₁ h₂ h₃ h₄ _ ih =>
      exact .deadMutBorrowSome hv hv' (B h₁) (B h₂) (B h₃) (B h₄) ih
  | cyclicMutBorrow hv hv' h₁ h₂ h₃ h₄ _ ih =>
      exact .cyclicMutBorrow hv (hvalid _ ▸ hv') (B h₁) (B h₂) (B h₃) (B h₄) ih
  | pinnedMutBorrow hv hv' h₁ h₂ h₃ _ ih => exact .pinnedMutBorrow hv hv' (B h₁) (B h₂) (B h₃) ih
  | virtualMutLoan hv hv' _ h₁ hlen hs ih =>
      exact .virtualMutLoan hv hv' ih (B h₁) hlen fun i hi => B (hs i hi)
  | adt hv hv' hlenα hα hlenτ hτ hθ hlenυ _ hζ ih =>
      exact .adt hv hv' hlenα (fun i hi => hendLft ▸ hα i hi) hlenτ (fun j hj => B (hτ j hj))
        (B hθ) hlenυ ih (hendLft ▸ hζ)
  | cons hv hv' hlenτ hc hlenυ _ ih => exact .cons hv hv' hlenτ hc hlenυ ih
  | fnPtr hv hv' hlen hτs h₁ h₂ =>
      exact .fnPtr hv hv' hlen (fun j hj => hendDead _ ▸ hτs j hj) (B h₁) (B h₂)
  | ifThenElse hv hv' _ h₁ h₂ ih => exact .ifThenElse hv hv' ih (B h₁) (B h₂)
  | variants hv hv' hlen _ h₁ ih => exact .variants hv hv' hlen ih (B h₁)

/-- The lift of the lifetime-ending judgement, read in `Γ ∪ {hidden(Ω), ∅}`. -/
theorem Env.EndLifetimes.iff_extend {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} :
    Env.EndLifetimes D Γ Ω Ω' ↔ Ω.frames = Ω'.frames ∧
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧
        Value.EndLifetimes D (Γ.extend Ω.hidden []) p.2 p'.2) Ω.bindings Ω'.bindings ∧
      Ω'.upConstraints = Ω.upConstraints := by
  constructor
  · rintro ⟨hf, h, hu⟩
    exact ⟨hf, h.imp fun {_ _} hp => ⟨hp.1, hp.2.congr_live (Env.hctx_live_eq Γ Ω)⟩, hu⟩
  · rintro ⟨hf, h, hu⟩
    exact ⟨hf, h.imp fun {_ _} hp => ⟨hp.1, hp.2.congr_live (Env.hctx_live_eq Γ Ω).symm⟩, hu⟩

/-! ### Weakenings and kills of `Γ^Ω` -/

/-- An anchor pair of `Ω` is derivable in `Γ^Ω`: a constraint when its anchor is live or hidden,
    by Lft-Dead-Le otherwise. -/
theorem Env.lftLe_hctx_of_mem_anchors {Γ : BC.LftCtx} {Ω : Env} {ζ η : Lifetime}
    (h : (ζ, η) ∈ Ω.anchors) : BC.LftLe (Env.hctx Γ Ω) (some ζ) (some η) := by
  by_cases hl : ζ ∈ (Env.hctx Γ Ω).live
  · refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨h, ?_⟩)))
    rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset] at hl
    exact hl
  · exact .deadLe (.dead rfl hl)

/-- An upward hidden constraint of `Ω` is derivable in `Γ^Ω` when its source is hidden and its
    target is live in `Γ` and not hidden. -/
theorem Env.lftLe_hctx_of_mem_up {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hc : c ∈ Ω.upConstraints) (hsh : c.shorter ∈ Ω.hidden) (hl : c.longer ∈ Γ.live)
    (hnh : c.longer ∉ Ω.hidden) :
    BC.LftLe (Env.hctx Γ Ω) (some c.shorter) (some c.longer) :=
  .assum (Env.mem_hctx_constraints.mpr (.inr (.inr ⟨hc, hsh, hl, hnh⟩)))

/-- `Γ^Ω` follows a weakening of `Γ ∪ {hidden(Ω), ∅}` that keeps every anchor pair and upward
    hidden constraint whose source stays live. -/
theorem Env.hctx_le {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hle : BC.Ctx.Le (Γ.extend Ω.hidden []) (Γ'.extend Ω'.hidden []))
    (ha : ∀ ζ η, (ζ, η) ∈ Ω.anchors → ζ ∈ (Env.hctx Γ Ω).live →
      (ζ, η) ∈ Ω'.anchors ∨ ζ ∉ (Env.hctx Γ' Ω').live)
    (hu : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      BC.LftLe (Env.hctx Γ' Ω') (some c.shorter) (some c.longer)) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω') := by
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hc, hs⟩ | ⟨hcu, hsh, hl, hnh⟩
    · exact (Env.extend_le_hctx Γ' Ω').lftLe
        (hle.1 c (BC.LftCtx.mem_extend_nil_constraints'.mpr hc))
    · have hsl : c.shorter ∈ (Env.hctx Γ Ω).live := by
        rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset]
        exact hs
      rcases ha _ _ hc hsl with h | h
      · exact Env.lftLe_hctx_of_mem_anchors h
      · exact .deadLe (.dead rfl h)
    · exact hu c hcu hsh hl hnh
  · have hx' : ¬ BC.LftLive (Γ.extend Ω.hidden []) x :=
      fun h => hx ((Env.hctx_live_iff Γ Ω x).mpr h)
    exact BC.LftDead.hctx_iff.mpr (hle.2 x hx')

/-- Upward hidden constraint preservation for `Env.hctx_le` when `Ω.upConstraints ⊆ Ω'.upConstraints`,
    every hidden lifetime of `Ω` stays hidden or becomes dead in `Γ'^Ω'`, and every upward target
    stays live in `Γ'` and not hidden in `Ω'`. -/
theorem Env.hctx_up_of_sub {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (hsub : Ω.upConstraints ⊆ Ω'.upConstraints)
    (hsh : ∀ x ∈ Ω.hidden, x ∈ Ω'.hidden ∨ x ∉ (Env.hctx Γ' Ω').live)
    (hl : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      c.longer ∈ Γ'.live ∧ c.longer ∉ Ω'.hidden) :
    ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      BC.LftLe (Env.hctx Γ' Ω') (some c.shorter) (some c.longer) := by
  intro c hc hcs hcl hcnh
  rcases hsh c.shorter hcs with hcs' | hdead
  · obtain ⟨hl', hnh'⟩ := hl c hc hcl hcnh
    exact Env.lftLe_hctx_of_mem_up (hsub hc) hcs' hl' hnh'
  · exact .deadLe (.dead rfl hdead)

/-- `Γ^Ω` weakens to `Γ^Ω'` when `Ω'` has no more hidden lifetimes, at least the anchor pairs
    of `Ω`, and preserves every upward hidden constraint whose source stays live. -/
theorem Env.hctx_le_of_anchors {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hh : ∀ x, x ∈ Ω'.hidden → x ∈ Ω.hidden)
    (ha : ∀ p, p ∈ Ω.anchors → p ∈ Ω'.anchors)
    (hu : ∀ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden → c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      BC.LftLe (Env.hctx Γ Ω') (some c.shorter) (some c.longer)) :
    BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ Ω') := by
  refine Env.hctx_le ⟨fun c hc => .assum (BC.LftCtx.mem_extend_nil_constraints'.mpr
    (BC.LftCtx.mem_extend_nil_constraints'.mp hc)), fun x hx => .dead rfl fun hl => hx ?_⟩
    (fun _ _ h _ => .inl (ha _ h)) hu
  exact (BC.LftCtx.extend_nil_live _ _ x).mpr (((BC.LftCtx.extend_nil_live _ _ x).mp hl).imp id
    (hh x))

/-- A derivation from a live lifetime only uses stored constraints: it is a derivation of every
    context with more constraints. -/
theorem BC.LftLe.of_constraints_live {K K' : BC.LftCtx} (hc : K.constraints ⊆ K'.constraints)
    {a b : Option Lifetime} (h : BC.LftLe K a b) :
    ∀ x, a = some x → x ∈ K.live → BC.LftLe K' a b := by
  induction h with
  | refl heq => exact fun _ _ _ => .reflOld heq
  | assum h => exact fun _ _ _ => .assum (hc h)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (BC.LftDead.not_live hd)

/-- A derivation of `Γ` from a live lifetime is a derivation of `Γ^Ω`. -/
theorem Env.lftLe_hctx_of_live {Γ : BC.LftCtx} {Ω : Env} {a b : Option Lifetime}
    (h : BC.LftLe Γ a b) : ∀ x, a = some x → x ∈ Γ.live → BC.LftLe (Env.hctx Γ Ω) a b := by
  induction h with
  | refl heq => exact fun _ _ _ => .reflOld heq
  | assum hc => exact fun _ _ _ => .assum (Env.mem_hctx_constraints.mpr (.inl hc))
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (BC.LftDead.not_live hd)

theorem Env.reach_singleton_trans {Ω : Env} {x y z : Lifetime}
    (h₁ : y ∈ Ω.reach {x}) (h₂ : z ∈ Ω.reach {y}) : z ∈ Ω.reach {x} := by
  obtain ⟨x', hx', hr₁⟩ := Env.mem_reach.mp h₁
  obtain ⟨y', hy', hr₂⟩ := Env.mem_reach.mp h₂
  rw [Finset.mem_singleton.mp hx'] at hr₁
  rw [Finset.mem_singleton.mp hy'] at hr₂
  exact Env.mem_reach.mpr ⟨x, Finset.mem_singleton_self x, hr₁.trans hr₂⟩

theorem Env.reach_singleton_of_eq_or {Ω : Env} {x y z : Lifetime}
    (h₁ : y ∈ Ω.reach {x}) (h₂ : z = y ∨ z ∈ Ω.reach {y}) : z ∈ Ω.reach {x} :=
  h₂.elim (fun he => he ▸ h₁) (Env.reach_singleton_trans h₁)

theorem Env.eq_or_reach_trans {Ω : Env} {x y z : Lifetime}
    (h₁ : y = x ∨ y ∈ Ω.reach {x}) (h₂ : z = y ∨ z ∈ Ω.reach {y}) :
    z = x ∨ z ∈ Ω.reach {x} := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact .inr (Env.reach_singleton_of_eq_or h₁ h₂)

private theorem Env.hctx_lftLe_aux {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    (∀ x, a = some x → x ∈ Γ.live →
      (∃ x' ∈ Γ.live, BC.LftLe Γ (some x) (some x') ∧
        ∃ y, b = some y ∧ y ∈ Ω.reach {x'}) ∨
      BC.LftLe Γ a b) ∧
    (∀ x, a = some x → x ∈ Ω.hidden →
      (∃ y, b = some y ∧ y ∈ Ω.hidden ∧ (y = x ∨ y ∈ Ω.reach {x})) ∨
      (∃ c ∈ Ω.upConstraints, c.shorter ∈ Ω.hidden ∧ c.longer ∈ Γ.live ∧
        (c.shorter = x ∨ c.shorter ∈ Ω.reach {x}) ∧
        ((∃ w ∈ Γ.live, BC.LftLe Γ (some c.longer) (some w) ∧
            ∃ y, b = some y ∧ y ∈ Ω.reach {w}) ∨
          BC.LftLe Γ (some c.longer) b))) := by
  induction h with
  | refl heq =>
      refine ⟨fun _ _ _ => .inr (.reflOld heq), fun x hx hm => ?_⟩
      subst heq
      exact .inl ⟨x, hx, hm, .inl rfl⟩
  | @assum a₁ b₁ hc =>
      refine ⟨fun x hx hl => ?_, fun x hx hm => ?_⟩
      · cases hx
        rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨-, hsh, -⟩
        · exact .inr (.assum hc)
        · exact .inl ⟨a₁, hl, .reflOld rfl, b₁, rfl,
            Env.mem_reach.mpr ⟨a₁, Finset.mem_singleton_self a₁, .single (Env.anchorStep_iff.mpr ha)⟩⟩
        · exact absurd hl (hX _ hsh)
      · cases hx
        rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu, hsh, hll, -⟩
        · exact absurd (Γ.liveValid _ hc).1 (hX _ hm)
        · exact .inl ⟨b₁, rfl, Env.mem_hidden_of_mem_anchors ha,
            .inr (Env.mem_reach.mpr ⟨a₁, Finset.mem_singleton_self a₁,
              .single (Env.anchorStep_iff.mpr ha)⟩)⟩
        · exact .inr ⟨⟨a₁, b₁⟩, hcu, hsh, hll, .inl rfl, .inr (.reflOld rfl)⟩
  | trans _ _ ih₁ ih₂ =>
      refine ⟨fun x hx hl => ?_, fun x hx hm => ?_⟩
      · rcases ih₁.1 x hx hl with ⟨x', hx', hxx', z, hm, hzx'⟩ | h₁Γ
        · have hzh : z ∈ Ω.hidden := List.mem_toFinset.mp (Env.reach_subset_hidden Ω {x'} hzx')
          rcases ih₂.2 z hm hzh with ⟨y, hb, _, hyz⟩ | ⟨c, hcu, _, _, hcz, htail⟩
          · exact .inl ⟨x', hx', hxx', y, hb, Env.reach_singleton_of_eq_or hzx' hyz⟩
          · have hcx' : c.shorter ∈ Ω.reach {x'} := Env.reach_singleton_of_eq_or hzx' hcz
            have hxc : BC.LftLe Γ (some x) (some c.longer) :=
              .trans hxx' (hup.2.2 x' hx' c hcu hcx')
            rcases htail with ⟨w, hw, hcw, y, hb, hyw⟩ | hcb
            · exact .inl ⟨w, hw, .trans hxc hcw, y, hb, hyw⟩
            · rw [hx]
              exact .inr (.trans hxc hcb)
        · obtain ⟨z, hm, hzl⟩ := h₁Γ.live_right x hx hl
          rcases ih₂.1 z hm hzl with ⟨x', hx', hzx', y, hb, hyx'⟩ | h₂Γ
          · rw [hx, hm] at h₁Γ
            exact .inl ⟨x', hx', .trans h₁Γ hzx', y, hb, hyx'⟩
          · exact .inr (.trans h₁Γ h₂Γ)
      · rcases ih₁.2 x hx hm with ⟨z, hm, hzh, hzx⟩ | ⟨c, hcu, hsh, hll, hcx, hmid⟩
        · rcases ih₂.2 z hm hzh with ⟨y, hb, hyh, hyz⟩ | ⟨c, hcu, hsh, hll, hcz, htail⟩
          · exact .inl ⟨y, hb, hyh, Env.eq_or_reach_trans hzx hyz⟩
          · exact .inr ⟨c, hcu, hsh, hll, Env.eq_or_reach_trans hzx hcz, htail⟩
        · rcases hmid with ⟨w, hw, hcw, z, hm, hzw⟩ | hcm
          · have hzh : z ∈ Ω.hidden := List.mem_toFinset.mp (Env.reach_subset_hidden Ω {w} hzw)
            rcases ih₂.2 z hm hzh with ⟨y, hb, _, hyz⟩ | ⟨c', hc'u, _, _, hc'z, htail⟩
            · exact .inr ⟨c, hcu, hsh, hll, hcx,
                .inl ⟨w, hw, hcw, y, hb, Env.reach_singleton_of_eq_or hzw hyz⟩⟩
            · have hc'w : c'.shorter ∈ Ω.reach {w} := Env.reach_singleton_of_eq_or hzw hc'z
              have hcc' : BC.LftLe Γ (some c.longer) (some c'.longer) :=
                .trans hcw (hup.2.2 w hw c' hc'u hc'w)
              rcases htail with ⟨w', hw', hc'w', y, hb, hyw'⟩ | hc'b
              · exact .inr ⟨c, hcu, hsh, hll, hcx, .inl ⟨w', hw', .trans hcc' hc'w', y, hb, hyw'⟩⟩
              · exact .inr ⟨c, hcu, hsh, hll, hcx, .inr (.trans hcc' hc'b)⟩
          · obtain ⟨z, hm, hzl⟩ := hcm.live_right c.longer rfl hll
            rcases ih₂.1 z hm hzl with ⟨w, hw, hzw, y, hb, hyw⟩ | h₂Γ
            · rw [hm] at hcm
              exact .inr ⟨c, hcu, hsh, hll, hcx, .inl ⟨w, hw, .trans hcm hzw, y, hb, hyw⟩⟩
            · exact .inr ⟨c, hcu, hsh, hll, hcx, .inr (.trans hcm h₂Γ)⟩
  | deadLe hd =>
      refine ⟨fun x hx hl => ?_, fun x hx hm => ?_⟩
      · subst hx
        exact absurd (Finset.mem_union_left _ hl) (BC.LftDead.not_live hd)
      · subst hx
        exact absurd (Finset.mem_union_right _ (List.mem_toFinset.mpr hm)) (BC.LftDead.not_live hd)

/-- From a hidden lifetime, `Γ^Ω` reaches either a hidden lifetime or a lifetime above some
    upward hidden constraint target in `Γ`. -/
theorem Env.hctx_lftLe_hidden {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    ∀ x, a = some x → x ∈ Ω.hidden →
    (∃ y, b = some y ∧ y ∈ Ω.hidden) ∨
    (∃ c ∈ Ω.upConstraints, ∃ y, b = some y ∧ BC.LftLe Γ (some c.longer) (some y)) := by
  intro x hx hm
  rcases (Env.hctx_lftLe_aux hX hup h).2 x hx hm with ⟨y, hb, hyh, -⟩ | ⟨c, hcu, -, hll, -, htail⟩
  · exact .inl ⟨y, hb, hyh⟩
  · rcases htail with ⟨w, -, -, y, hb, hyw⟩ | hcb
    · exact .inl ⟨y, hb, List.mem_toFinset.mp (Env.reach_subset_hidden Ω {w} hyw)⟩
    · obtain ⟨y, hb, -⟩ := hcb.live_right c.longer rfl hll
      rw [hb] at hcb
      exact .inr ⟨c, hcu, y, hb, hcb⟩

/-- In `Γ^Ω`, any hidden lifetime strictly above a hidden lifetime `a` is anchored. -/
theorem Env.hctx_lftLe_hidden_anchored {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    {a u : Lifetime} (ha : a ∈ Ω.hidden) (hle : BC.LftLe (Env.hctx Γ Ω) (some a) (some u))
    (hu : u ∈ Ω.hidden) (hne : u ≠ a) : ∃ ζ, Env.AnchorStep Ω ζ u := by
  rcases (Env.hctx_lftLe_aux hX hup hle).2 a rfl ha with
    ⟨y, hy, _, hy'⟩ | ⟨c, -, -, hll, -, htail⟩
  · cases hy
    rcases hy' with rfl | hr
    · exact absurd rfl hne
    · obtain ⟨_, -, hr⟩ := Env.mem_reach.mp hr
      cases hr with
      | single hs => exact ⟨_, hs⟩
      | tail _ hs => exact ⟨_, hs⟩
  · rcases htail with ⟨w, -, -, y, hy, hr⟩ | hcb
    · cases hy
      obtain ⟨_, -, hr⟩ := Env.mem_reach.mp hr
      cases hr with
      | single hs => exact ⟨_, hs⟩
      | tail _ hs => exact ⟨_, hs⟩
    · exact absurd (hcb.live hll) (hX u hu)

/-- From a lifetime of `Γ`, `Γ^Ω` orders it below a hidden lifetime or as `Γ` does (by
    anchor-shortcut closure in `up_wf(Γ, Ω)`). -/
theorem Env.hctx_lftLe_reflect {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    ∀ x, a = some x → x ∈ Γ.live → (∃ y, b = some y ∧ y ∈ Ω.hidden) ∨ BC.LftLe Γ a b := by
  intro x hx hl
  rcases (Env.hctx_lftLe_aux hX hup h).1 x hx hl with ⟨x', -, -, y, hb, hyx'⟩ | hΓ
  · exact .inl ⟨y, hb, List.mem_toFinset.mp (Env.reach_subset_hidden Ω {x'} hyx')⟩
  · exact .inr hΓ

open Classical in
/-- **Kill commutation (P15).** Killing the visible members of `Α` in `Γ^Ω` weakens to
    `kill(Γ, Α)^Ω` whenever `up_wf(Γ, Ω)` holds and no upward target is killed by `Α`. -/
theorem Env.hctx_killSet_le {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω)
    (Alpha : Finset Lifetime)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    BC.Ctx.Le ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)))
      (Env.hctx (Γ.kill Alpha) Ω) := by
  have hkill : ∀ x, x ∈ Γ.live → (∃ γ ∈ Alpha, BC.LftLe Γ (some x) (some γ)) →
      ∃ γ ∈ Alpha.filter (· ∉ Ω.hidden), BC.LftLe (Env.hctx Γ Ω) (some x) (some γ) := by
    rintro x hx ⟨γ, hγ, hle⟩
    exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, fun hm => hX γ hm (hle.live hx)⟩,
      Env.lftLe_hctx_of_live hle x rfl hx⟩
  refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hxl => hx ?_⟩
  · obtain ⟨hc, hn⟩ := Finset.mem_filter.mp hc
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hc, hs⟩ | ⟨hcu, hsh, -, hnh⟩
    · refine .assum (Env.mem_hctx_constraints.mpr (.inl (Finset.mem_filter.mpr ⟨hc, ?_⟩)))
      rintro ⟨γ, hγ, h | h⟩
      · obtain ⟨γ', hγ', h'⟩ := hkill _ (Γ.liveValid c hc).1 ⟨γ, hγ, h⟩
        exact hn ⟨γ', hγ', .inl h'⟩
      · obtain ⟨γ', hγ', h'⟩ := hkill _ (Γ.liveValid c hc).2 ⟨γ, hγ, h⟩
        exact hn ⟨γ', hγ', .inr h'⟩
    · refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨hc, ?_⟩)))
      rcases hs with hs | hs
      · refine .inl (Finset.mem_filter.mpr ⟨hs, fun hk => ?_⟩)
        obtain ⟨γ', hγ', h'⟩ := hkill _ hs hk
        exact hn ⟨γ', hγ', .inl h'⟩
      · exact .inr hs
    · exact .assum (Env.mem_hctx_constraints.mpr (.inr (.inr ⟨hcu, hsh, hup_live c hcu, hnh⟩)))
  · change x ∈ (Env.hctx Γ Ω).live.filter _
    rw [Env.hctx_live, Finset.mem_union, List.mem_toFinset] at hxl
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rcases hxl with hxl | hxl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp hxl).1
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hxl)
    · rintro ⟨γ, hγ, hle⟩
      obtain ⟨hγA, hγh⟩ := Finset.mem_filter.mp hγ
      rcases hxl with hxl | hxl
      · obtain ⟨hxΓ, hxn⟩ := Finset.mem_filter.mp hxl
        rcases Env.hctx_lftLe_reflect hX hup hle x rfl hxΓ with ⟨y, hy, hym⟩ | h
        · cases hy
          exact hγh hym
        · exact hxn ⟨γ, hγA, h⟩
      · rcases Env.hctx_lftLe_hidden hX hup hle x rfl hxl with ⟨y, hy, hym⟩ | ⟨c, hcu, y, hy, hcy⟩
        · cases hy
          exact hγh hym
        · cases hy
          exact (Finset.mem_filter.mp (hup_live c hcu)).2 ⟨γ, hγA, hcy⟩

mutual
/-- Fold anchors dead in `Γ` are dead in every context killing more lifetimes. -/
theorem Value.AnchorsDead.mono {Γ Γ' : BC.LftCtx}
    (hd : ∀ ζ, BC.LftDead Γ ζ → BC.LftDead Γ' ζ) :
    ∀ {v : Value}, v.AnchorsDead Γ → v.AnchorsDead Γ'
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .tuple vs, h => Values.AnchorsDead.mono hd (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .virtualMutLoan _ _ v _ _, h => Value.AnchorsDead.mono hd (v := v) h
  | .fakeMutLoan _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h => Value.AnchorsDead.mono hd (v := v) h
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h => Value.AnchorsDead.mono hd (v := v) h
  | .box v, h => Value.AnchorsDead.mono hd (v := v) h
  | .adt _ _ _ _ _ vs _ ζ _, ⟨hζ, h⟩ => ⟨hd ζ hζ, Values.AnchorsDead.mono hd (vs := vs) h⟩
  | .bot _ _, _ => trivial
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsDead.mono hd (v := v) h
  | .variants _ _ _ vs _, h => Values.AnchorsDead.mono hd (vs := vs) h

theorem Values.AnchorsDead.mono {Γ Γ' : BC.LftCtx}
    (hd : ∀ ζ, BC.LftDead Γ ζ → BC.LftDead Γ' ζ) :
    ∀ {vs : List Value}, Values.AnchorsDead Γ vs → Values.AnchorsDead Γ' vs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ => ⟨Value.AnchorsDead.mono hd h, Values.AnchorsDead.mono hd hs⟩
end

/-- Dead fold anchors only read the live lifetimes: `Γ^Ω` and `Γ ∪ {hidden(Ω), ∅}` agree. -/
theorem Value.AnchorsDead.hctx_iff {Γ : BC.LftCtx} {Ω : Env} {v : Value} :
    v.AnchorsDead (Env.hctx Γ Ω) ↔ v.AnchorsDead (Γ.extend Ω.hidden []) :=
  ⟨Value.AnchorsDead.mono fun _ h => BC.LftDead.hctx_iff.mp h,
    Value.AnchorsDead.mono fun _ h => BC.LftDead.hctx_iff.mpr h⟩

/-! ### Basic preservation lemmas for `Env.UpWf` -/

theorem Env.UpWf.empty {Γ : BC.LftCtx} {Ω : Env} (h : Ω.upConstraints = ∅) : Env.UpWf Γ Ω := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun _ _ c hc => ?_⟩
  · simp [h] at hc
  · simp [h] at hc
  · simp [h] at hc

open Classical in
theorem Env.UpWf.killSet {Γ : BC.LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω)
    (Alpha : Finset Lifetime)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.UpWf (Γ.kill Alpha) Ω := by
  refine ⟨fun c hc => ⟨(h.1 c hc).1, hup_live c hc⟩, fun c hc β hle x v hb => ?_,
    fun β hβ c hc hr => ?_⟩
  · exact h.2.1 c hc β (BC.LftLe.killSet_live_inv hle (hup_live c hc)) x v hb
  · exact (h.2.2 β (Finset.mem_filter.mp hβ).1 c hc hr).killSet_mono Alpha

theorem Env.UpWf.congr {Γ : BC.LftCtx} {Ω₁ Ω₂ : Env} (h : Env.UpWf Γ Ω₁)
    (hu : Ω₂.upConstraints ⊆ Ω₁.upConstraints)
    (hh : ∀ x, x ∈ Ω₁.hidden → x ∈ Ω₂.hidden)
    (ha : ∀ p, p ∈ Ω₂.anchors → p ∈ Ω₁.anchors)
    (hnamed : ∀ x v₂, (BC.Binder.named x, v₂) ∈ Ω₂.bindings →
      ∀ β ∈ v₂.toBC.lifetimes, ∃ x' v₁, (BC.Binder.named x', v₁) ∈ Ω₁.bindings ∧
        β ∈ v₁.toBC.lifetimes) :
    Env.UpWf Γ Ω₂ := by
  refine ⟨fun c hc => ⟨List.mem_toFinset.mpr (hh _ (List.mem_toFinset.mp (h.1 c (hu hc)).1)),
      (h.1 c (hu hc)).2⟩,
    fun c hc β hle x v₂ hb hβ => ?_,
    fun β hβ c hc hr => ?_⟩
  · obtain ⟨x', v₁, hb₁, hβ₁⟩ := hnamed x v₂ hb β hβ
    exact h.2.1 c (hu hc) β hle x' v₁ hb₁ hβ₁
  · obtain ⟨β', hβ', htrans⟩ := Env.mem_reach.mp hr
    have htrans₁ : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω₂) a b →
        Relation.TransGen (Env.AnchorStep Ω₁) a b := by
      intro a b ht
      induction ht with
      | single hs =>
          exact .single (Env.anchorStep_iff.mpr (ha _ hs.1))
      | tail _ hs ih =>
          exact .tail ih (Env.anchorStep_iff.mpr (ha _ hs.1))
    exact h.2.2 β hβ c (hu hc) (Env.mem_reach.mpr ⟨β', hβ', htrans₁ htrans⟩)

end BorrowCheck.LLBCA

end
