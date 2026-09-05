/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat — what a lifetime substitution
  must satisfy for the substitution transport of `Reorg-SubstLifetimes` and
  `Reorg-CollapseLifetimes` to go through.
-/
module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Lifetime

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### The compatibility bundle

`Reorg-SubstLifetimes` renames lifetimes with an injective `σ`;
`Reorg-CollapseLifetimes` merges a set of `Γ`-equivalent lifetimes, so its `σ`
is *not* injective. Both proofs need exactly the same two facts about `σ`,
collected here. The only place injectivity was ever used to conclude `γ = δ`
was to order or compare `γ` and `δ`, and `Γ ⊢ γ ≤ δ` is enough for that.

Note that nothing about `Γ.frozen` is bundled here. A collapse may merge a
frozen lifetime `α₀` with non-frozen ones, so `σ` need *not* be injective on
the σ-preimage of a frozen lifetime; the frozen side is handled instead by the
guard `∀ α ∈ Γ.frozen, σ α = α`, which both rules state as a premise. -/

/-- What the substitution transport needs of `σ` at `Γ`.

    `lftLe` is the weakening of injectivity that a collapse still satisfies: two
    lifetimes identified by `σ` need not be equal, but they are ordered — for a
    collapse they are `Γ`-equivalent, and for a renaming they are equal.

    `lftWf` is not decoration: without it `Γ ⊢ α = α₀` can hold with `α` live
    and `α₀` dead (take `Γ.live = {α}` and `Γ.constraints = {α ≤ α₀}`, where
    `LftDead.mem` gives `dead(α₀)` and `LftLe.deadLe` supplies the missing
    direction), and collapsing `α` onto `α₀` would revive `α₀`. -/
structure LftSubstCompat (σ : Lifetime → Lifetime) (Γ : LftCtx) : Prop where
  /-- **No revival.** A lifetime whose `σ`-image is that of a live lifetime is
      live itself. This is the fact the whole transport rests on: without it,
      collapsing a live lifetime onto a dead one would make the dead one
      live again. -/
  live : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLive Γ δ → BC.LftLive Γ γ
  /-- Lifetimes identified by `σ` are ordered in `Γ` — hence, by symmetry,
      `Γ`-equivalent. -/
  lftLe : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLe Γ (some γ) (some δ)

/-! ### The tight image of a lifetime context -/

/-- The image of a set of lifetimes under `σ`, keeping only the lifetimes
    *all* of whose `σ`-preimages are in the set. -/
def BC.LftCtx.substSet (σ : Lifetime → Lifetime) (S : Set Lifetime) :
    Set Lifetime :=
  σ '' S ∩ {x | ∀ γ, σ γ = x → γ ∈ S}

/-- The **tight** `σ`-image of a lifetime context.

    `BC.LftCtx.substLifetimes` is what the reorganization rules use. The tight
    variant is a proof device: it takes the same constraints, but a lifetime is
    live in it only when *every* `σ`-preimage of it is live.

    Two properties are what make it worth introducing, and neither holds for
    the plain image when `σ` collapses lifetimes:

    * transporting `Γ ⊢ α ≤ β` and `Γ ⊢ dead(α)` into it needs **no** hypothesis
      on `σ` at all — `Lft-Dead` goes through because `σ α` live in the tight
      image forces `α` live;
    * it commutes with `LftCtx.kill` **unconditionally**
      (`substLifetimesTight_kill`), which is what lets the transport descend
      into `Subtype-MutableLoan-Right` and friends.

    The frozen component is the *plain* image intersected with the tight live
    set. Tightening `frozen` the way `live` is tightened would be wrong: a
    collapse merges the frozen `α₀` with non-frozen lifetimes of `Α`, so `α₀`
    has non-frozen `σ`-preimages and the tight frozen image would lose it.
    Intersecting with the tight live set is exactly what is needed to make the
    frozen component commute with `LftCtx.kill`, which removes the killed
    lifetime from `live` and `frozen` alike.

    Under `LftSubstCompat σ Γ` and `Γ.frozen ⊆ Γ.live` the tight image agrees
    with the plain one (`substLifetimesTight_eq`), which is how the top-level
    statements are recovered. -/
def BC.LftCtx.substLifetimesTight
    (σ : Lifetime → Lifetime) (Γ : LftCtx) : LftCtx :=
  { live := BC.LftCtx.substSet σ Γ.live
    frozen := σ '' Γ.frozen ∩ BC.LftCtx.substSet σ Γ.live
    constraints := BC.LftConstraint.substLifetimes σ '' Γ.constraints }

private theorem BC.LftCtx.substSet_sdiff (σ : Lifetime → Lifetime)
    (S : Set Lifetime) (α : Lifetime) :
    BC.LftCtx.substSet σ (S \ {α}) = BC.LftCtx.substSet σ S \ {σ α} := by
  ext x
  simp only [BC.LftCtx.substSet, Set.mem_inter_iff, Set.mem_image,
    Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨γ, ⟨hγ, hγα⟩, rfl⟩, hall⟩
    refine ⟨⟨⟨γ, hγ, rfl⟩, fun δ hδ => (hall δ hδ).1⟩, ?_⟩
    intro hx
    exact (hall α hx.symm).2 rfl
  · rintro ⟨⟨⟨γ, hγ, rfl⟩, hall⟩, hne⟩
    refine ⟨⟨γ, ⟨hγ, fun hγα => hne (by rw [hγα])⟩, rfl⟩, ?_⟩
    intro δ hδ
    exact ⟨hall δ hδ, fun hδα => hne (by rw [← hδ, hδα])⟩

/-- The frozen component of the tight image commutes with removing one
    lifetime. Purely set-theoretic: the image loses `x` exactly when every
    witness for `x` was `α`, and `x ∈ T \ {σ α}` already rules that out. -/
private theorem BC.LftCtx.image_sdiff_inter_sdiff (σ : Lifetime → Lifetime)
    (S T : Set Lifetime) (α : Lifetime) :
    σ '' (S \ {α}) ∩ (T \ {σ α}) = (σ '' S ∩ T) \ {σ α} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨γ, ⟨hγ, _⟩, rfl⟩, hT, hne⟩
    exact ⟨⟨⟨γ, hγ, rfl⟩, hT⟩, hne⟩
  · rintro ⟨⟨⟨γ, hγ, rfl⟩, hT⟩, hne⟩
    exact ⟨⟨γ, ⟨hγ, fun hγα => hne (by rw [hγα])⟩, rfl⟩, hT, hne⟩

/-- Under compatibility the tight image is the plain image: every `σ`-preimage
    of a live lifetime is live, and the frozen lifetimes are live. -/
private theorem BC.LftCtx.substSet_live_eq {σ : Lifetime → Lifetime} {Γ : LftCtx}
    (h : LftSubstCompat σ Γ) :
    BC.LftCtx.substSet σ Γ.live = σ '' Γ.live := by
  ext x
  simp only [BC.LftCtx.substSet, Set.mem_inter_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  refine ⟨fun hx => hx.1, ?_⟩
  rintro ⟨γ, hγ, rfl⟩
  exact ⟨⟨γ, hγ, rfl⟩, fun δ hδ => h.live _ _ hδ hγ⟩

/-- The frozen component of the tight image is the plain frozen image as soon
    as the frozen lifetimes are live: intersecting with the (then redundant)
    live image changes nothing. -/
private theorem BC.LftCtx.image_frozen_inter_live {σ : Lifetime → Lifetime}
    {Γ : LftCtx} (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    σ '' Γ.frozen ∩ σ '' Γ.live = σ '' Γ.frozen :=
  Set.inter_eq_left.mpr (Set.image_mono hfrozenLive)

theorem BC.LftCtx.substLifetimesTight_eq {σ : Lifetime → Lifetime}
    {Γ : LftCtx} (h : LftSubstCompat σ Γ) (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    BC.LftCtx.substLifetimesTight σ Γ = BC.LftCtx.substLifetimes σ Γ := by
  simp only [BC.LftCtx.substLifetimesTight, BC.LftCtx.substLifetimes,
    BC.LftCtx.substSet_live_eq h,
    BC.LftCtx.image_frozen_inter_live hfrozenLive]

theorem BC.LftCtx.substLifetimesTight_kill (σ : Lifetime → Lifetime)
    (Γ : LftCtx) (α : Option Lifetime) :
    BC.LftCtx.substLifetimesTight σ (Γ.kill α) =
      (BC.LftCtx.substLifetimesTight σ Γ).kill (α.map σ) := by
  cases α with
  | none => rfl
  | some α =>
      simp only [BC.LftCtx.substLifetimesTight, BC.LftCtx.kill,
        Option.map_some, BC.LftCtx.substSet_sdiff,
        BC.LftCtx.image_sdiff_inter_sdiff]

/-! ### Transport of the lifetime judgements into the tight image -/

private theorem BC.LftLive.substLifetimesTight_inv {σ : Lifetime → Lifetime}
    {Γ : LftCtx} {α : Lifetime}
    (h : BC.LftLive (BC.LftCtx.substLifetimesTight σ Γ) (σ α)) :
    BC.LftLive Γ α :=
  h.2 α rfl

theorem BC.LftLive.substLifetimesTight {σ : Lifetime → Lifetime}
    {Γ : LftCtx} {α : Lifetime} (hc : LftSubstCompat σ Γ)
    (h : BC.LftLive Γ α) :
    BC.LftLive (BC.LftCtx.substLifetimesTight σ Γ) (σ α) :=
  ⟨⟨α, h, rfl⟩, fun _ hγ => hc.live _ _ hγ h⟩

theorem BC.LftLe.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ) (β.map σ) :=
  BC.LftLe.rec
    (motive_1 := fun α β _ =>
      BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ) (β.map σ))
    (motive_2 := fun α _ =>
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ))
    (fun heq => .refl (congrArg (Option.map σ) heq))
    (fun hmem => .assum ⟨_, hmem, rfl⟩)
    (fun _ _ ih₀ ih₁ => .trans ih₀ ih₁)
    (fun _ ih => .deadLe ih)
    (fun hnot => .mem (fun hlive =>
      hnot (BC.LftLive.substLifetimesTight_inv hlive)))
    .empty
    (fun _ _ ihdead ihle => .leDead ihdead ihle)
    h

theorem BC.LftDead.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {α : Option Lifetime} (h : BC.LftDead Γ α) :
    BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ) :=
  BC.LftDead.rec
    (motive_1 := fun α β _ =>
      BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ) (β.map σ))
    (motive_2 := fun α _ =>
      BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ))
    (fun heq => .refl (congrArg (Option.map σ) heq))
    (fun hmem => .assum ⟨_, hmem, rfl⟩)
    (fun _ _ ih₀ ih₁ => .trans ih₀ ih₁)
    (fun _ ih => .deadLe ih)
    (fun hnot => .mem (fun hlive =>
      hnot (BC.LftLive.substLifetimesTight_inv hlive)))
    .empty
    (fun _ _ ihdead ihle => .leDead ihdead ihle)
    h

theorem BC.LftComp.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : LftCtx} {p : BC.Variance} {α β : Option Lifetime}
    (h : BC.LftComp Γ p α β) :
    BC.LftComp (BC.LftCtx.substLifetimesTight σ Γ) p (α.map σ) (β.map σ) := by
  cases p with
  | covariant => exact BC.LftLe.substLifetimesTight σ h
  | contravariant => exact BC.LftLe.substLifetimesTight σ h
  | invariant =>
      exact ⟨BC.LftLe.substLifetimesTight σ h.1,
        BC.LftLe.substLifetimesTight σ h.2⟩

/-- A frozen lifetime is frozen in the tight image: `σ` fixes it, so it is in
    the plain frozen image, and every `σ`-preimage of it is live because it is
    itself live. -/
theorem LftSubstCompat.mem_frozen {σ : Lifetime → Lifetime} {Γ : LftCtx}
    (hc : LftSubstCompat σ Γ) (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    {α : Lifetime} (hα : α ∈ Γ.frozen) :
    α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen :=
  ⟨⟨α, hα, hfixes α hα⟩,
    ⟨α, hfrozenLive hα, hfixes α hα⟩,
    fun γ hγ => hc.live γ α (by rw [hγ, hfixes α hα]) (hfrozenLive hα)⟩

/-- The converse, which needs no compatibility: a lifetime of the tight frozen
    image is the `σ`-image of a frozen lifetime, and `σ` fixes those. -/
theorem BC.LftCtx.mem_frozen_of_substLifetimesTight {σ : Lifetime → Lifetime}
    {Γ : LftCtx} (hfixes : ∀ α ∈ Γ.frozen, σ α = α) {α : Lifetime}
    (h : α ∈ (BC.LftCtx.substLifetimesTight σ Γ).frozen) :
    α ∈ Γ.frozen := by
  obtain ⟨⟨β, hβ, hσβ⟩, _⟩ := h
  rw [← hσβ, hfixes β hβ]
  exact hβ

/-! ### The two ways of obtaining the bundle -/

/-- `Reorg-SubstLifetimes`: an injective `σ` identifies only equal lifetimes. -/
theorem LftSubstCompat.of_injective {σ : Lifetime → Lifetime} {Γ : LftCtx}
    (hinjective : Function.Injective σ) :
    LftSubstCompat σ Γ where
  live := fun _ _ hσ hδ => hinjective hσ ▸ hδ
  lftLe := fun _ _ hσ => .refl (congrArg some (hinjective hσ))

/-- `Reorg-CollapseLifetimes`: a collapse identifies `γ` and `δ` only when both
    are in `Α`, and all of `Α` is `Γ`-equivalent. The premise `α₀ ∈ Α` is what
    rules out the mixed cases: if exactly one of `γ`, `δ` is in `Α`, then the
    other one *is* `α₀`, hence in `Α` after all.

    The frozen guard of the rule is not needed here: nothing in the bundle
    speaks about `Γ.frozen`. -/
theorem LftSubstCompat.of_collapse {σ : Lifetime → Lifetime} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {α₀ : Lifetime}
    (hwf : LftCtxWellFormed Γ)
    (hEq : ∀ α ∈ Alpha, ∀ β ∈ Alpha, BC.LftEq Γ (some α) (some β))
    (hmem : α₀ ∈ Alpha)
    (hin : ∀ α ∈ Alpha, σ α = α₀)
    (hout : ∀ α ∉ Alpha, σ α = α) :
    LftSubstCompat σ Γ := by
  /- Both lifetimes are in `Α`, or `σ` is the identity on both and they are
     equal. -/
  have hboth : ∀ γ δ : Lifetime, σ γ = σ δ →
      (γ ∈ Alpha ∧ δ ∈ Alpha) ∨ γ = δ := by
    intro γ δ hσ
    by_cases hγ : γ ∈ Alpha
    · by_cases hδ : δ ∈ Alpha
      · exact Or.inl ⟨hγ, hδ⟩
      · rw [hin γ hγ, hout δ hδ] at hσ
        exact Or.inl ⟨hγ, hσ ▸ hmem⟩
    · by_cases hδ : δ ∈ Alpha
      · rw [hout γ hγ, hin δ hδ] at hσ
        exact Or.inl ⟨hσ ▸ hmem, hδ⟩
      · rw [hout γ hγ, hout δ hδ] at hσ
        exact Or.inr hσ
  have hle : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLe Γ (some γ) (some δ) := by
    intro γ δ hσ
    rcases hboth γ δ hσ with ⟨hγ, hδ⟩ | heq
    · exact (hEq γ hγ δ hδ).1
    · exact .refl (congrArg some heq)
  exact ⟨fun γ δ hσ hδ => hwf.2 δ γ hδ (hle δ γ hσ.symm), hle⟩

end BorrowCheck.LLBCA

end
