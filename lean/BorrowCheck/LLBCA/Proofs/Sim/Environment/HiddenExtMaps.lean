module

public import BorrowCheck.LLBCA.Proofs.Anchors

@[expose] public section

/-! # `Γ^Ω` along lifetime maps (P6)

Proof-only (`reports/bc3-hcs-design-v16.md` §7, P6): the hidden lists, anchors, reachability and
`Γ^Ω` along the lifetime maps of the reference. -/

namespace BorrowCheck.LLBCA

/-! ### P6: equivariance (`reports/bc3-hcs-design-v16.md` §7, P6)

Every lifetime map of the reference (`lsubst`: Reorg-SubstLifetimes, Reorg-CollapseLifetimes;
`rename`: Reorg-RenameHidden and the reveal `ρ` of Reorg-Unfold / Eval-Match) maps the hidden list
and the fold anchor of every fold. -/

/-- The image of a fold along a lifetime map. -/
def foldMap (σ : Lifetime → Lifetime) (f : List Lifetime × Option Lifetime) :
    List Lifetime × Option Lifetime :=
  (f.1.map σ, f.2.map σ)

mutual
theorem Value.folds_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ v : Value, (v.substLifetimes σ).folds = v.folds.map (foldMap σ)
  | .lit .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. | .bot none _ => by
      simp [Value.substLifetimes, Value.folds]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.substLifetimes, Value.folds]
      exact Value.folds_substLifetimes σ v
  | .tuple vs => by
      simp only [Value.substLifetimes, Value.folds]
      exact Values.folds_substLifetimes σ vs
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.substLifetimes, Value.folds, List.map_cons]
      rw [Values.folds_substLifetimes σ vs]
      rfl
  | .variants _ _ _ vs _ => by
      simp only [Value.substLifetimes, Value.folds, List.map_cons]
      rw [Values.folds_substLifetimes σ vs]
      rfl

theorem Values.folds_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ vs : List Value,
      Values.folds (vs.map (Value.substLifetimes σ)) = (Values.folds vs).map (foldMap σ)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.folds, List.map_append]
      rw [Value.folds_substLifetimes σ v, Values.folds_substLifetimes σ vs]
end

mutual
theorem Value.folds_rename (ρ : Lifetime → Lifetime) :
    ∀ v : Value, (v.rename ρ).folds = v.folds.map (foldMap ρ)
  | .lit .. | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. | .bot none _ => by
      simp [Value.rename, Value.folds]
  | .var _ v | .mutBorrow _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v)
  | .bot (some v) _ | .ifThenElse _ _ v _ _ => by
      simp only [Value.rename, Value.folds]
      exact Value.folds_rename ρ v
  | .tuple vs => by
      simp only [Value.rename, Value.folds]
      exact Values.folds_rename ρ vs
  | .adt _ _ true none _ vs _ _ _ => by
      simp only [Value.rename, Value.folds, List.map_cons]
      rw [Values.folds_rename ρ vs]
      rfl
  | .adt _ _ true (some _) _ vs _ _ _ | .adt _ _ false _ _ vs _ _ _ => by
      simp only [Value.rename, Value.folds, List.map_cons]
      rw [Values.folds_rename ρ vs]
      rfl
  | .variants _ _ _ vs _ => by
      simp only [Value.rename, Value.folds, List.map_cons]
      rw [Values.folds_rename ρ vs]
      rfl

theorem Values.folds_rename (ρ : Lifetime → Lifetime) :
    ∀ vs : List Value, Values.folds (vs.map (Value.rename ρ)) = (Values.folds vs).map (foldMap ρ)
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Values.folds, List.map_append]
      rw [Value.folds_rename ρ v, Values.folds_rename ρ vs]
end

theorem Env.bindings_substLifetimes' (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).bindings = Ω.bindings.map (fun p => (p.1, p.2.substLifetimes σ)) := by
  obtain ⟨es, U⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.substLifetimes, Env.bindings] using ih
      | binding b v =>
          simpa [Env.substLifetimes, Env.bindings] using
            congrArg (List.cons (b, v.substLifetimes σ)) ih

private theorem Env.bindings_rename_maps (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).bindings = Ω.bindings.map (fun p => (p.1, p.2.rename ρ)) := by
  obtain ⟨es, U⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.rename, Env.bindings] using ih
      | binding b v =>
          simpa [Env.rename, Env.bindings] using congrArg (List.cons (b, v.rename ρ)) ih

theorem Env.folds_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).folds = Ω.folds.map (foldMap σ) := by
  simp only [Env.folds, Env.bindings_substLifetimes', List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · Ω.bindings) (funext fun p => Value.folds_substLifetimes σ p.2)

theorem Env.folds_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).folds = Ω.folds.map (foldMap ρ) := by
  simp only [Env.folds, Env.bindings_rename_maps, List.flatMap_map, List.map_flatMap]
  exact congrArg (List.flatMap · Ω.bindings) (funext fun p => Value.folds_rename ρ p.2)

theorem foldAnchors_foldMap (σ : Lifetime → Lifetime) (f : List Lifetime × Option Lifetime) :
    foldAnchors (foldMap σ f) = (foldAnchors f).map (Prod.map σ σ) := by
  obtain ⟨ηs, ζ⟩ := f
  cases ζ with
  | none => rfl
  | some ζ => simp [foldAnchors, foldMap, List.map_map, Function.comp_def]

/-- A map of the folds maps the hidden lifetimes and the anchors. -/
theorem Env.hidden_anchors_of_folds {σ : Lifetime → Lifetime} {Ω Ω' : Env}
    (h : Ω'.folds = Ω.folds.map (foldMap σ)) :
    Ω'.hidden = Ω.hidden.map σ ∧ Ω'.anchors = Ω.anchors.map (Prod.map σ σ) := by
  refine ⟨?_, ?_⟩
  · rw [Env.hidden_eq_folds, Env.hidden_eq_folds, h, List.flatMap_map, List.map_flatMap]
    rfl
  · rw [Env.anchors, Env.anchors, h, List.flatMap_map, List.map_flatMap]
    exact congrArg (List.flatMap · Ω.folds) (funext fun f => foldAnchors_foldMap σ f)

theorem Env.hidden_anchors_substLifetimes (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.substLifetimes σ).hidden = Ω.hidden.map σ ∧
      (Ω.substLifetimes σ).anchors = Ω.anchors.map (Prod.map σ σ) :=
  Env.hidden_anchors_of_folds (Env.folds_substLifetimes σ Ω)

theorem Env.hidden_anchors_rename (ρ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.rename ρ).hidden = Ω.hidden.map ρ ∧
      (Ω.rename ρ).anchors = Ω.anchors.map (Prod.map ρ ρ) :=
  Env.hidden_anchors_of_folds (Env.folds_rename ρ Ω)

/-! #### Injective maps: RenameHidden, the reveal `ρ`, injective Subst -/

/-- The transitive closure of the image of a relation along an injective map. -/
theorem transGen_map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {R R' : Lifetime → Lifetime → Prop} (hR : ∀ a b, R' a b ↔ ∃ x y, σ x = a ∧ σ y = b ∧ R x y) :
    ∀ {a b : Lifetime}, Relation.TransGen R' a b →
      ∃ x y, σ x = a ∧ σ y = b ∧ Relation.TransGen R x y := by
  intro a b h
  induction h with
  | single h =>
      obtain ⟨x, y, rfl, rfl, hr⟩ := (hR _ _).mp h
      exact ⟨x, y, rfl, rfl, .single hr⟩
  | tail _ h ih =>
      obtain ⟨x, y, rfl, hy, ht⟩ := ih
      obtain ⟨y', z, hy', rfl, hr⟩ := (hR _ _).mp h
      obtain rfl := hinj (hy'.trans hy.symm)
      exact ⟨x, z, rfl, rfl, .tail ht hr⟩

theorem transGen_map_of {σ : Lifetime → Lifetime} {R R' : Lifetime → Lifetime → Prop}
    (hR : ∀ x y, R x y → R' (σ x) (σ y)) :
    ∀ {x y : Lifetime}, Relation.TransGen R x y → Relation.TransGen R' (σ x) (σ y) := by
  intro x y h
  induction h with
  | single h => exact .single (hR _ _ h)
  | tail _ h ih => exact .tail ih (hR _ _ h)

/-- **Reachability along an injective map.** -/
theorem Env.Reaches.map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Ω Ω' : Env} (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) {P : Lifetime → Prop}
    {η : Lifetime} : Env.Reaches Ω' P (σ η) ↔ Env.Reaches Ω (fun ζ => P (σ ζ)) η := by
  have hR : ∀ a b, Env.AnchorStep Ω' a b ↔ ∃ x y, σ x = a ∧ σ y = b ∧ Env.AnchorStep Ω x y := by
    intro a b
    simp only [Env.anchorStep_iff, ha, List.mem_map, Prod.exists, Prod.map, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨x, y, rfl, rfl, h⟩
    · rintro ⟨x, y, rfl, rfl, h⟩
      exact ⟨x, y, h, rfl, rfl⟩
  constructor
  · rintro ⟨ζ', hP, h⟩
    obtain ⟨x, y, rfl, hy, ht⟩ := transGen_map_injective hinj hR h
    obtain rfl := hinj hy
    exact ⟨x, hP, ht⟩
  · rintro ⟨ζ, hP, h⟩
    exact ⟨σ ζ, hP, transGen_map_of (fun x y h => (hR _ _).mpr ⟨x, y, rfl, rfl, h⟩) h⟩

/-- `frz` maps along a substitution sending the frozen lifetimes of `Γ` to frozen lifetimes of
    `Γ'`. -/
theorem Env.frz_substLifetimes_of {σ : Lifetime → Lifetime} {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hfz : ∀ α ∈ Γ.frozen, σ α ∈ Γ'.frozen) {y : Lifetime} (hy : y ∈ Env.frz Γ Ω) :
    σ y ∈ Env.frz Γ' (Ω.substLifetimes σ) := by
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine Env.mem_reach.mpr ⟨σ ζ, hfz ζ hζ, transGen_map_of (fun a b hab => ?_) ht⟩
  rw [Env.anchorStep_iff, ha]
  exact List.mem_map_of_mem (Env.anchorStep_iff.mp hab)

/-- `reach` along an injective map (RenameHidden, the reveal, injective Subst). -/
theorem Env.reach_map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden.map σ)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) (Z : Finset Lifetime) :
    Ω'.reach (Z.image σ) = (Ω.reach Z).image σ := by
  ext η'
  rw [Env.mem_reach, Finset.mem_image]
  constructor
  · intro h
    have hm := h.mem_hidden
    rw [hh] at hm
    obtain ⟨η, -, rfl⟩ := List.mem_map.mp hm
    obtain ⟨ζ, hζ, ht⟩ := (Env.Reaches.map_injective hinj ha).mp h
    obtain ⟨z, hz, hzζ⟩ := Finset.mem_image.mp hζ
    obtain rfl := hinj hzζ
    exact ⟨η, Env.mem_reach.mpr ⟨z, hz, ht⟩, rfl⟩
  · rintro ⟨η, hη, rfl⟩
    obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hη
    exact (Env.Reaches.map_injective hinj ha).mpr ⟨ζ, Finset.mem_image_of_mem σ hζ, ht⟩

theorem Env.prot_map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden.map σ)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) :
    Env.prot (BC.LftCtx.substLifetimes σ Γ) Ω' = (Env.prot Γ Ω).image σ :=
  Env.reach_map_injective hinj hh ha Γ.live

theorem Env.frz_map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden.map σ)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) :
    Env.frz (BC.LftCtx.substLifetimes σ Γ) Ω' = (Env.frz Γ Ω).image σ :=
  Env.reach_map_injective hinj hh ha Γ.frozen

/-- `chain` along an injective map. -/
theorem Env.chain_map_injective {σ : Lifetime → Lifetime} (hinj : Function.Injective σ)
    {Ω Ω' : Env} (hh : Ω'.hidden = Ω.hidden.map σ)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) (α₀ : Lifetime) :
    Ω'.chain (σ α₀) = (Ω.chain α₀).image σ := by
  have hR : ∀ a b, Env.ChainStep Ω' a b ↔ ∃ x y, σ x = a ∧ σ y = b ∧ Env.ChainStep Ω x y := by
    intro a b
    simp only [Env.ChainStep, ha, hh, List.mem_map, Prod.exists, Prod.map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, y, h, rfl, rfl⟩, ⟨x', hx', hxx⟩⟩
      obtain rfl := hinj hxx
      exact ⟨x', y, rfl, rfl, h, hx'⟩
    · rintro ⟨x, y, rfl, rfl, h, hx⟩
      exact ⟨⟨x, y, h, rfl, rfl⟩, ⟨x, hx, rfl⟩⟩
  ext ζ'
  rw [Env.mem_chain, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨x, y, rfl, hy, ht⟩ := transGen_map_injective hinj hR h
    obtain rfl := hinj hy
    exact ⟨x, Env.mem_chain.mpr ht, rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact transGen_map_of (fun x y h => (hR _ _).mpr ⟨x, y, rfl, rfl, h⟩) (Env.mem_chain.mp hζ)

/-! #### Maps fixing the hidden lifetimes: Collapse, Subst of visible lifetimes -/

section fixHidden

variable {σ : Lifetime → Lifetime} {Ω Ω' : Env}

/-- **Reachability along a map fixing the hidden lifetimes and sending no other lifetime onto a
    hidden one** (Collapse, `σ = {α ↦ β}` with `α`, `β` not hidden): only the anchor of the first
    pair moves. -/
theorem Env.Reaches.map_fixHidden (hfix : ∀ x ∈ Ω.hidden, σ x = x)
    (hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) {P : Lifetime → Prop} {η : Lifetime} :
    Env.Reaches Ω' P η ↔ Env.Reaches Ω (fun ζ => P (σ ζ)) η := by
  have hstep : ∀ a b, Env.AnchorStep Ω' a b ↔ ∃ x, σ x = a ∧ Env.AnchorStep Ω x b := by
    intro a b
    simp only [Env.anchorStep_iff, ha, List.mem_map, Prod.exists, Prod.map, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨x, rfl, by rwa [hfix y (Env.mem_hidden_of_mem_anchors h)]⟩
    · rintro ⟨x, rfl, h⟩
      exact ⟨x, b, h, rfl, hfix b (Env.mem_hidden_of_mem_anchors h)⟩
  have htg : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω') a b →
      ∃ x, σ x = a ∧ Relation.TransGen (Env.AnchorStep Ω) x b := by
    intro a b h
    induction h with
    | single h =>
        obtain ⟨x, rfl, h'⟩ := (hstep _ _).mp h
        exact ⟨x, rfl, .single h'⟩
    | @tail c b _ h ih =>
        obtain ⟨x, rfl, ht⟩ := ih
        obtain ⟨x', hx', h'⟩ := (hstep _ _).mp h
        have hc : c ∈ Ω.hidden := by
          cases ht with
          | single h => exact Env.mem_hidden_of_mem_anchors h.1
          | tail _ h => exact Env.mem_hidden_of_mem_anchors h.1
        have hx'h : x' ∈ Ω.hidden := hpre x' (hx' ▸ hc)
        obtain rfl : x' = c := (hfix x' hx'h).symm.trans hx'
        exact ⟨x, rfl, .tail ht h'⟩
  have hback : ∀ {x b}, Relation.TransGen (Env.AnchorStep Ω) x b →
      Relation.TransGen (Env.AnchorStep Ω') (σ x) b := by
    intro x b h
    induction h with
    | single h => exact .single ((hstep _ _).mpr ⟨_, rfl, h⟩)
    | @tail c b ht h ih =>
        have hc : c ∈ Ω.hidden := by
          cases ht with
          | single h => exact Env.mem_hidden_of_mem_anchors h.1
          | tail _ h => exact Env.mem_hidden_of_mem_anchors h.1
        exact .tail ih ((hstep _ _).mpr ⟨c, hfix c hc, h⟩)
  constructor
  · rintro ⟨ζ', hP, h⟩
    obtain ⟨x, rfl, ht⟩ := htg h
    exact ⟨x, hP, ht⟩
  · rintro ⟨ζ, hP, h⟩
    exact ⟨σ ζ, hP, hback h⟩

/-- `reach` along a map fixing the hidden lifetimes, from a set saturated for the map. -/
theorem Env.reach_map_fixHidden (hfix : ∀ x ∈ Ω.hidden, σ x = x)
    (hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) {Z : Finset Lifetime}
    (hsat : ∀ x, σ x ∈ Z.image σ → x ∈ Z) : Ω'.reach (Z.image σ) = Ω.reach Z := by
  ext η
  rw [Env.mem_reach, Env.mem_reach, Env.Reaches.map_fixHidden hfix hpre ha]
  exact ⟨fun ⟨ζ, hζ, h⟩ => ⟨ζ, hsat ζ hζ, h⟩, fun ⟨ζ, hζ, h⟩ =>
    ⟨ζ, Finset.mem_image_of_mem σ hζ, h⟩⟩

/-- `chain` along a map fixing the hidden lifetimes: the chain steps start at hidden lifetimes,
    so they are unchanged. -/
theorem Env.chain_map_fixHidden (hfix : ∀ x ∈ Ω.hidden, σ x = x)
    (hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden) (hh : Ω'.hidden = Ω.hidden.map σ)
    (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ)) (α₀ : Lifetime) :
    Ω'.chain α₀ = Ω.chain α₀ := by
  have hmem : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden := by
    intro x
    rw [hh, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [hfix y hy]
    · intro hx
      exact ⟨x, hx, hfix x hx⟩
  have hstep : Env.ChainStep Ω' = Env.ChainStep Ω := by
    funext a b
    simp only [Env.ChainStep, ha, hmem, List.mem_map, Prod.exists, Prod.map, Prod.mk.injEq]
    apply propext
    constructor
    · rintro ⟨⟨x, y, h, rfl, rfl⟩, hxa⟩
      have hx := hpre x hxa
      rw [hfix x hx, hfix y (Env.mem_hidden_of_mem_anchors h)]
      exact ⟨h, hx⟩
    · rintro ⟨h, hx⟩
      exact ⟨⟨a, b, h, hfix a hx, hfix b (Env.mem_hidden_of_mem_anchors h)⟩, hx⟩
  ext ζ
  rw [Env.mem_chain, Env.mem_chain, hstep]

end fixHidden

/-- **`prot` is invariant under a Collapse** `σ = {α ↦ β}` of two lifetimes that are not hidden
    and are equally live (`Γ ⊢ α = β`). -/
theorem Env.prot_collapse {σ : Lifetime → Lifetime} {α β : Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hmap : σ α = β) (hfixσ : ∀ a ≠ α, σ a = a) (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden)
    (hlive : α ∈ Γ.live ↔ β ∈ Γ.live) :
    Env.prot (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) = Env.prot Γ Ω := by
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hfix : ∀ x ∈ Ω.hidden, σ x = x := fun x hx => hfixσ x fun he => hαH (he ▸ hx)
  have hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden := by
    intro x hx
    by_cases he : x = α
    · subst he
      exact absurd (hmap ▸ hx) hβH
    · rwa [hfixσ x he] at hx
  refine Env.reach_map_fixHidden hfix hpre ha fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
  by_cases hxα : x = α
  · subst hxα
    by_cases hyα : y = x
    · exact hyα ▸ hy
    · rw [hmap, hfixσ y hyα] at hxy
      exact hlive.mpr (hxy ▸ hy)
  · rw [hfixσ x hxα] at hxy
    by_cases hyα : y = α
    · subst hyα
      rw [hmap] at hxy
      exact hxy ▸ hlive.mp hy
    · rw [hfixσ y hyα] at hxy
      exact hxy ▸ hy

/-- **`frz` under a Collapse** `σ = {α ↦ β}`, `α` not frozen: it grows by at most the lifetimes
    reached from `α` (exactly those when `β` is frozen). -/
theorem Env.frz_collapse {σ : Lifetime → Lifetime} {α β : Lifetime} {Γ : BC.LftCtx} {Ω : Env}
    (hmap : σ α = β) (hfixσ : ∀ a ≠ α, σ a = a) (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden)
    (hnot : α ∉ Γ.frozen) :
    Env.frz Γ Ω ⊆ Env.frz (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) ∧
      Env.frz (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) ⊆
        Env.frz Γ Ω ∪ Ω.reach {α} := by
  obtain ⟨-, ha⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hfix : ∀ x ∈ Ω.hidden, σ x = x := fun x hx => hfixσ x fun he => hαH (he ▸ hx)
  have hpre : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden := by
    intro x hx
    by_cases he : x = α
    · subst he
      exact absurd (hmap ▸ hx) hβH
    · rwa [hfixσ x he] at hx
  have key : ∀ η, η ∈ Env.frz (BC.LftCtx.substLifetimes σ Γ) (Ω.substLifetimes σ) ↔
      Env.Reaches Ω (fun ζ => σ ζ ∈ Γ.frozen.image σ) η := by
    intro η
    exact (Env.mem_reach (Z := Γ.frozen.image σ)).trans (Env.Reaches.map_fixHidden hfix hpre ha)
  refine ⟨fun η hη => (key η).mpr ?_, fun η hη => ?_⟩
  · obtain ⟨ζ, hζ, h⟩ := Env.mem_reach.mp hη
    exact ⟨ζ, Finset.mem_image_of_mem σ hζ, h⟩
  · obtain ⟨ζ, hζ, h⟩ := (key η).mp hη
    obtain ⟨y, hy, hyζ⟩ := Finset.mem_image.mp hζ
    by_cases hζα : ζ = α
    · subst hζα
      exact Finset.mem_union_right _ (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self _, h⟩)
    · refine Finset.mem_union_left _ (Env.mem_reach.mpr ⟨ζ, ?_, h⟩)
      rw [hfixσ ζ hζα] at hyζ
      by_cases hyα : y = α
      · exact absurd (hyα ▸ hy) hnot
      · rw [hfixσ y hyα] at hyζ
        exact hyζ ▸ hy

/-- **`Γ^Ω` along any lifetime map**: the image of `Γ^Ω` weakens `σ(Γ)^σ(Ω)` (the same live
    lifetimes; the image of every constraint is a constraint), for a map that maps the folds of
    `Ω` (`lsubst`, `rename`). The frozen components may differ (Collapse onto a frozen lifetime);
    `BC.Ctx.Le` ignores them. -/
theorem Env.hctx_map_le {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hh : Ω'.hidden = Ω.hidden.map σ) (ha : Ω'.anchors = Ω.anchors.map (Prod.map σ σ))
    (hu : Ω'.upConstraints = Ω.upConstraints.image (BC.LftConstraint.substLifetimes σ))
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden → σ c.longer ∉ Ω'.hidden) :
    BC.Ctx.Le ((Env.hctx Γ Ω).substLifetimes σ) (Env.hctx (Γ.substLifetimes σ) Ω') := by
  have hlive : ∀ x, x ∈ ((Env.hctx Γ Ω).substLifetimes σ).live ↔
      x ∈ (Env.hctx (Γ.substLifetimes σ) Ω').live := by
    intro x
    change x ∈ (Γ.live ∪ Ω.hidden.toFinset).image σ ↔
      x ∈ Γ.live.image σ ∪ Ω'.hidden.toFinset
    rw [hh, Finset.image_union, Finset.mem_union, Finset.mem_union, List.mem_toFinset,
      List.mem_map]
    simp only [Finset.mem_image, List.mem_toFinset]
  refine ⟨fun c hc => .assum ?_, fun x hx => .dead rfl fun hl => hx ((hlive x).mpr hl)⟩
  obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
  rcases Env.mem_hctx_constraints.mp hc₀ with hc₀ | ⟨hp, hs⟩ | ⟨hcu, hsh, hll, hcnh⟩
  · exact Env.mem_hctx_constraints.mpr (.inl (Finset.mem_image_of_mem _ hc₀))
  · refine Env.mem_hctx_constraints.mpr (.inr (.inl ⟨?_, ?_⟩))
    · rw [ha]
      exact List.mem_map.mpr ⟨_, hp, rfl⟩
    · rcases hs with hs | hs
      · exact .inl (Finset.mem_image_of_mem σ hs)
      · exact .inr (hh ▸ List.mem_map_of_mem hs)
  · refine Env.mem_hctx_constraints.mpr (.inr (.inr ⟨?_, ?_, ?_, ?_⟩))
    · rw [hu]
      exact Finset.mem_image_of_mem _ hcu
    · exact hh ▸ List.mem_map_of_mem hsh
    · exact Finset.mem_image_of_mem σ hll
    · exact hnh c₀ hcu hll hcnh

theorem Env.hctx_substLifetimes_le (σ : Lifetime → Lifetime) (Γ : BC.LftCtx) (Ω : Env)
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      σ c.longer ∉ (Ω.substLifetimes σ).hidden) :
    BC.Ctx.Le ((Env.hctx Γ Ω).substLifetimes σ)
      (Env.hctx (Γ.substLifetimes σ) (Ω.substLifetimes σ)) :=
  Env.hctx_map_le (Env.hidden_anchors_substLifetimes σ Ω).1
    (Env.hidden_anchors_substLifetimes σ Ω).2 rfl hnh

theorem Env.hctx_rename_le (ρ : Lifetime → Lifetime) (Γ : BC.LftCtx) (Ω : Env)
    (hnh : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ.live → c.longer ∉ Ω.hidden →
      ρ c.longer ∉ (Ω.rename ρ).hidden) :
    BC.Ctx.Le ((Env.hctx Γ Ω).substLifetimes ρ) (Env.hctx (Γ.substLifetimes ρ) (Ω.rename ρ)) :=
  Env.hctx_map_le (Env.hidden_anchors_rename ρ Ω).1 (Env.hidden_anchors_rename ρ Ω).2 rfl hnh

end BorrowCheck.LLBCA

end
