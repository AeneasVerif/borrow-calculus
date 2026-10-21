module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.LLBCA.Proofs.Lifetime

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open scoped Classical

/-- A renaming or collapse identifies only semantically equivalent lifetimes.
    The live component records the no-revival consequence used by transport. -/
class LftSubstCompat (σ : Lifetime → Lifetime) (Γ : BC.LftCtx) : Prop where
  live : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLive Γ δ → BC.LftLive Γ γ
  lftLe : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLe Γ (some γ) (some δ)

theorem LftSubstCompat.liveValid_substLifetimes
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} (hc : LftSubstCompat σ Γ) :
    ∀ α β : Lifetime, α ∈ σ '' Γ.live →
      ⟨α, β⟩ ∈ BC.LftConstraint.substLifetimes σ '' Γ.constraints →
      β ∈ σ '' Γ.live := by
  intro α β hα hconstraint
  obtain ⟨γ, hγ, hσγ⟩ := hα
  obtain ⟨c, hcst, hσc⟩ := hconstraint
  have hshort : σ c.shorter = α := congrArg BC.LftConstraint.shorter hσc
  have hlong : σ c.longer = β := congrArg BC.LftConstraint.longer hσc
  have hsource := hc.live c.shorter γ (hshort.trans hσγ.symm) hγ
  exact ⟨c.longer, (BorrowCheck.BC.LftLe.assum hcst).live hsource, hlong⟩

/-- Compatibility survives cascading kill: equivalent lifetimes have the same
    predecessor relation to the killed lifetime. -/
instance LftSubstCompat.kill {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    [hc : LftSubstCompat σ Γ] (α : Option Lifetime) :
    LftSubstCompat σ (Γ.kill α) where
  live := by
    intro γ δ hσ hδ
    match α with
    | none => exact hc.live γ δ hσ hδ
    | some α =>
        obtain ⟨hδ, hnot⟩ := BC.LftLive.kill_some_iff.mp hδ
        exact BC.LftLive.kill_some_iff.mpr
          ⟨hc.live γ δ hσ hδ, fun hle => hnot (.trans (hc.lftLe δ γ hσ.symm) hle)⟩
  lftLe := fun γ δ hσ => (hc.lftLe γ δ hσ).kill_mono α

noncomputable def BC.LftCtx.substSet (σ : Lifetime → Lifetime) (S : Finset Lifetime) :
    Finset Lifetime :=
  (S.image σ).filter (fun x => ∀ γ, σ γ = x → γ ∈ S)

@[simp] theorem BC.LftCtx.mem_substSet (σ : Lifetime → Lifetime)
    (S : Finset Lifetime) (x : Lifetime) :
    x ∈ BC.LftCtx.substSet σ S ↔
      (∃ γ ∈ S, σ γ = x) ∧ ∀ γ, σ γ = x → γ ∈ S := by
  simp only [BC.LftCtx.substSet, Finset.mem_filter, Finset.mem_image]

/-- Compatibility makes every preimage of an imaged live endpoint live.
    Under this condition the tight image equals the unconditional ordinary image. -/
noncomputable def BC.LftCtx.substLifetimesTight
    (σ : Lifetime → Lifetime) (Γ : BC.LftCtx) [hc : LftSubstCompat σ Γ] : BC.LftCtx :=
  { live := BC.LftCtx.substSet σ Γ.live
    frozen := Γ.frozen.image σ ∩ BC.LftCtx.substSet σ Γ.live
    constraints := Γ.constraints.image (BC.LftConstraint.substLifetimes σ)
    frozenLive := fun _ h => (Finset.mem_inter.mp h).2
    liveValid := by
      simp only [Finset.mem_image, BC.LftCtx.mem_substSet]
      rintro c' ⟨c, hcst, rfl⟩
      obtain ⟨hshort, hlong⟩ := Γ.liveValid c hcst
      exact ⟨⟨⟨c.shorter, hshort, rfl⟩,
        fun γ hγ => hc.live γ c.shorter hγ hshort⟩,
        ⟨⟨c.longer, hlong, rfl⟩,
        fun γ hγ => hc.live γ c.longer hγ hlong⟩⟩ }

theorem BC.LftLive.substLifetimesTight {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} {α : Lifetime} (hc : LftSubstCompat σ Γ)
    (h : BC.LftLive Γ α) :
    BC.LftLive (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)) (σ α) :=
  (BC.LftCtx.mem_substSet _ _ _).mpr
    ⟨⟨α, h, rfl⟩, fun _ hγ => hc.live _ _ hγ h⟩

theorem BC.LftLive.substLifetimesTight_inv {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ] {α : Lifetime}
    (h : BC.LftLive (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)) (σ α)) :
    BC.LftLive Γ α :=
  ((BC.LftCtx.mem_substSet _ _ _).mp h).2 α rfl

theorem BC.LftLe.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ)
      (α.map σ) (β.map σ) := by
  induction h with
  | refl heq => exact .refl (congrArg (Option.map σ) heq)
  | assum hmem => exact .assum (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply BorrowCheck.BC.LftLe.deadLe
      cases hd with
      | mem hnot =>
          exact .mem (fun hlive => hnot (BC.LftLive.substLifetimesTight_inv hlive))
      | empty => exact .empty

theorem BC.LftDead.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {α : Option Lifetime} (h : BC.LftDead Γ α) :
    BC.LftDead (BC.LftCtx.substLifetimesTight σ Γ) (α.map σ) := by
  cases h with
  | mem hnot =>
      exact .mem (fun hlive => hnot (BC.LftLive.substLifetimesTight_inv hlive))
  | empty => exact .empty

theorem BC.LftComp.substLifetimesTight (σ : Lifetime → Lifetime)
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {p : BC.Variance} {α β : Option Lifetime} (h : BC.LftComp Γ p α β) :
    BC.LftComp (BC.LftCtx.substLifetimesTight σ Γ) p
      (α.map σ) (β.map σ) := by
  cases p with
  | covariant => exact BC.LftLe.substLifetimesTight σ h
  | contravariant => exact BC.LftLe.substLifetimesTight σ h
  | invariant =>
      exact ⟨BC.LftLe.substLifetimesTight σ h.1,
        BC.LftLe.substLifetimesTight σ h.2⟩

/-- A derivation from a live image lifetime can be lifted back to a live source
    endpoint. This also provides the reflection needed for cascading kill. -/
private theorem BC.LftLe.substLifetimesTight_live_inv
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {a b : Option Lifetime}
    (h : BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) a b) :
    ∀ γ, a = some (σ γ) → BC.LftLive Γ γ →
      ∃ δ, b = some (σ δ) ∧ BC.LftLe Γ (some γ) (some δ) ∧ BC.LftLive Γ δ := by
  induction h with
  | refl heq =>
      intro γ hγ hlive
      exact ⟨γ, heq ▸ hγ, .refl rfl, hlive⟩
  | assum hmem =>
      intro γ hγ hlive
      obtain ⟨c, hcst, heq⟩ := Finset.mem_image.mp hmem
      have hshort := congrArg BC.LftConstraint.shorter heq
      have hlong := congrArg BC.LftConstraint.longer heq
      have hle := hc.lftLe γ c.shorter
        ((Option.some.inj hγ).symm.trans hshort.symm)
      have htotal := BC.LftLe.trans hle (.assum hcst)
      exact ⟨c.longer, congrArg some hlong.symm, htotal, htotal.live hlive⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      intro γ hγ hlive
      obtain ⟨δ, hδ, hγδ, hδlive⟩ := ih₁ γ hγ hlive
      obtain ⟨ε, hε, hδε, hεlive⟩ := ih₂ δ hδ hδlive
      exact ⟨ε, hε, .trans hγδ hδε, hεlive⟩
  | deadLe hdead =>
      intro γ hγ hlive
      cases hγ
      exact (hdead.not_live (BC.LftLive.substLifetimesTight hc hlive)).elim

theorem BC.LftLe.substLifetimesTight_inv
    {σ : Lifetime → Lifetime} {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    {α β : Lifetime}
    (h : BC.LftLe (BC.LftCtx.substLifetimesTight σ Γ) (some (σ α)) (some (σ β))) :
    BC.LftLe Γ (some α) (some β) := by
  by_cases hlive : BC.LftLive Γ α
  · obtain ⟨δ, hδ, hαδ, _⟩ := BC.LftLe.substLifetimesTight_live_inv h α rfl hlive
    exact .trans hαδ (hc.lftLe δ β (Option.some.inj hδ).symm)
  · exact .deadLe (.mem hlive)

theorem BC.LftCtx.substLifetimesTight_eq {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} (h : LftSubstCompat σ Γ) (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    BC.LftCtx.substLifetimesTight σ Γ (hc := h) =
      BC.LftCtx.substLifetimes σ Γ := by
  apply BorrowCheck.BC.LftCtx.ext
  · ext x
    simp only [BC.LftCtx.substLifetimesTight, BorrowCheck.BC.LftCtx.substLifetimes,
      BC.LftCtx.mem_substSet, Finset.mem_image]
    exact ⟨And.left, fun ⟨γ, hγ, hσγ⟩ =>
      ⟨⟨γ, hγ, hσγ⟩, fun δ hδ => h.live δ γ (hδ.trans hσγ.symm) hγ⟩⟩
  · ext x
    simp only [BC.LftCtx.substLifetimesTight, BorrowCheck.BC.LftCtx.substLifetimes,
      Finset.mem_inter, BC.LftCtx.mem_substSet, Finset.mem_image]
    exact ⟨And.left, fun ⟨γ, hγ, hσγ⟩ =>
      ⟨⟨γ, hγ, hσγ⟩, ⟨γ, hfrozenLive hγ, hσγ⟩,
        fun δ hδ => h.live δ γ (hδ.trans hσγ.symm) (hfrozenLive hγ)⟩⟩
  · rfl

/-- `BC.LftCtx.substLifetimesTight`, lifted to LLBCα contexts: the ghosts are mapped by `σ`. -/
@[reducible]
noncomputable def LftCtx.substLifetimesTight
    (σ : Lifetime → Lifetime) (Γ : LftCtx) [hc : LftSubstCompat σ Γ.toLftCtx] : LftCtx :=
  { toLftCtx := BC.LftCtx.substLifetimesTight σ Γ.toLftCtx, ghosts := Γ.ghosts.image σ
    ghostsLive := by
      intro x hx
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      exact BC.LftLive.substLifetimesTight hc (Γ.ghostsLive hg)
    anchors := Γ.anchors.image (Prod.map σ σ)
    anchorsFrozen := by
      intro x hx
      obtain ⟨⟨g, a⟩, ha, rfl⟩ := Finset.mem_image.mp hx
      have hfr : ∀ a ∈ Γ.frozen, σ a ∈ (BC.LftCtx.substLifetimesTight σ Γ.toLftCtx).frozen :=
        fun a hf => by
          simp only [BC.LftCtx.substLifetimesTight, Finset.mem_inter, BC.LftCtx.mem_substSet,
            Finset.mem_image]
          exact ⟨⟨a, hf, rfl⟩, ⟨a, Γ.frozenLive hf, rfl⟩,
            fun δ hδ => hc.live δ a hδ (Γ.frozenLive hf)⟩
      exact ⟨hfr g (Γ.anchorsFrozen _ ha).1, hfr a (Γ.anchorsFrozen _ ha).2⟩ }

instance LftSubstCompat.killLift {σ : Lifetime → Lifetime} {Γ : LftCtx}
    [hc : LftSubstCompat σ Γ.toLftCtx] (α : Option Lifetime) :
    LftSubstCompat σ (Γ.kill α).toLftCtx :=
  LftSubstCompat.kill (Γ := Γ.toLftCtx) α

theorem LftCtx.substLifetimesTight_eq {σ : Lifetime → Lifetime}
    {Γ : LftCtx} (h : LftSubstCompat σ Γ.toLftCtx) (hfrozenLive : Γ.frozen ⊆ Γ.live) :
    LftCtx.substLifetimesTight σ Γ (hc := h) = LftCtx.substLifetimes σ Γ :=
  LftCtx.ext' (BC.LftCtx.substLifetimesTight_eq h hfrozenLive) rfl

theorem BC.LftCtx.substLifetimesTight_kill (σ : Lifetime → Lifetime)
    (Γ : BC.LftCtx) [hc : LftSubstCompat σ Γ] (α : Option Lifetime) :
    BC.LftCtx.substLifetimesTight σ (Γ.kill α) =
      (BC.LftCtx.substLifetimesTight σ Γ).kill (α.map σ) := by
  match α with
  | none => rfl
  | some α =>
      apply BorrowCheck.BC.LftCtx.ext
      · ext x
        change BC.LftLive (BC.LftCtx.substLifetimesTight σ (Γ.kill (some α))) x ↔
          BC.LftLive ((BC.LftCtx.substLifetimesTight σ Γ).kill (some (σ α))) x
        rw [BorrowCheck.BC.LftLive.kill_some_iff]
        simp only [BorrowCheck.BC.LftLive, BC.LftCtx.substLifetimesTight,
          BC.LftCtx.mem_substSet]
        constructor
        · rintro ⟨⟨γ, hγ, rfl⟩, _⟩
          obtain ⟨hγlive, hnot⟩ := BorrowCheck.BC.LftLive.kill_some_iff.mp hγ
          exact ⟨(BC.LftCtx.mem_substSet _ _ _).mp
              (BC.LftLive.substLifetimesTight hc hγlive),
            fun hle => hnot (BC.LftLe.substLifetimesTight_inv hle)⟩
        · rintro ⟨⟨⟨γ, hγ, rfl⟩, _⟩, hnot⟩
          exact (BC.LftCtx.mem_substSet _ _ _).mp
            (BC.LftLive.substLifetimesTight (inferInstance : LftSubstCompat σ _)
              (BorrowCheck.BC.LftLive.kill_some_iff.mpr
                ⟨hγ, fun hle => hnot (BC.LftLe.substLifetimesTight σ hle)⟩))
      · ext x
        simp only [Option.map_some]
        rw [BorrowCheck.BC.LftCtx.mem_frozen_kill_some]
        simp only [BC.LftCtx.substLifetimesTight, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨γ, hγ, rfl⟩, _⟩
          obtain ⟨hγfrozen, hnot⟩ := BorrowCheck.BC.LftCtx.mem_frozen_kill_some.mp hγ
          exact ⟨⟨⟨γ, hγfrozen, rfl⟩,
            BC.LftLive.substLifetimesTight hc (Γ.frozenLive hγfrozen)⟩,
            fun hle => hnot (BC.LftLe.substLifetimesTight_inv hle)⟩
        · rintro ⟨⟨⟨γ, hγ, rfl⟩, _⟩, hnot⟩
          have hfrozen : γ ∈ (Γ.kill (some α)).frozen :=
            BorrowCheck.BC.LftCtx.mem_frozen_kill_some.mpr
              ⟨hγ, fun hle => hnot (BC.LftLe.substLifetimesTight σ hle)⟩
          exact ⟨⟨γ, hfrozen, rfl⟩,
            BC.LftLive.substLifetimesTight (inferInstance : LftSubstCompat σ _)
              ((Γ.kill (some α)).frozenLive hfrozen)⟩
      · ext c'
        constructor
        · intro h
          obtain ⟨c, hcst, rfl⟩ := Finset.mem_image.mp h
          have hcst := Finset.mem_filter.mp hcst
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨c, hcst.1, rfl⟩, ?_⟩
          rintro ⟨γ, hγ, hpre⟩
          have heq : γ = σ α := Finset.mem_singleton.mp hγ
          subst γ
          apply hcst.2
          refine ⟨α, Finset.mem_singleton_self α, ?_⟩
          rcases hpre with hshort | hlong
          · exact Or.inl (BC.LftLe.substLifetimesTight_inv hshort)
          · exact Or.inr (BC.LftLe.substLifetimesTight_inv hlong)
        · intro h
          obtain ⟨himage, hnot⟩ := Finset.mem_filter.mp h
          obtain ⟨c, hcst, rfl⟩ := Finset.mem_image.mp himage
          refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcst, ?_⟩, rfl⟩
          rintro ⟨γ, hγ, hpre⟩
          have heq : γ = α := Finset.mem_singleton.mp hγ
          subst γ
          apply hnot
          refine ⟨σ α, Finset.mem_singleton_self (σ α), ?_⟩
          rcases hpre with hshort | hlong
          · exact Or.inl (BC.LftLe.substLifetimesTight σ hshort)
          · exact Or.inr (BC.LftLe.substLifetimesTight σ hlong)

theorem LftSubstCompat.mem_frozen {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hc : LftSubstCompat σ Γ) (hfixes : ∀ α ∈ Γ.frozen, σ α = α)
    (hfrozenLive : Γ.frozen ⊆ Γ.live)
    {α : Lifetime} (hα : α ∈ Γ.frozen) :
    α ∈ (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)).frozen := by
  simp only [BC.LftCtx.substLifetimesTight, Finset.mem_inter,
    Finset.mem_image, BC.LftCtx.mem_substSet]
  exact ⟨⟨α, hα, hfixes α hα⟩,
    ⟨α, hfrozenLive hα, hfixes α hα⟩,
    fun γ hγ => hc.live γ α (by rw [hγ, hfixes α hα]) (hfrozenLive hα)⟩

theorem BC.LftCtx.mem_frozen_of_substLifetimesTight {σ : Lifetime → Lifetime}
    {Γ : BC.LftCtx} [hc : LftSubstCompat σ Γ]
    (hfixes : ∀ α ∈ Γ.frozen, σ α = α) {α : Lifetime}
    (h : α ∈ (BC.LftCtx.substLifetimesTight σ Γ (hc := hc)).frozen) :
    α ∈ Γ.frozen := by
  obtain ⟨himage, _⟩ := Finset.mem_inter.mp h
  obtain ⟨β, hβ, hσβ⟩ := Finset.mem_image.mp himage
  rw [← hσβ, hfixes β hβ]
  exact hβ

theorem LftSubstCompat.of_injective {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    (hinjective : Function.Injective σ) : LftSubstCompat σ Γ where
  live := fun _ _ hσ hδ => hinjective hσ ▸ hδ
  lftLe := fun _ _ hσ => .refl (by rw [hinjective hσ])

theorem LftSubstCompat.of_collapse {σ : Lifetime → Lifetime} {Γ : BC.LftCtx}
    {α β : Lifetime}
    (hσ : σ α = β) (heq : BC.LftEq Γ (some α) (some β))
    (hfix : ∀ α' ≠ α, σ α' = α') : LftSubstCompat σ Γ := by
  have hle : ∀ γ δ : Lifetime, σ γ = σ δ → BC.LftLe Γ (some γ) (some δ) := by
    intro γ δ hσγδ
    by_cases hγ : γ = α
    · subst hγ
      by_cases hδ : δ = γ
      · exact .refl (congrArg some hδ.symm)
      · rw [hσ, hfix δ hδ] at hσγδ
        exact hσγδ ▸ heq.1
    · by_cases hδ : δ = α
      · subst hδ
        rw [hfix γ hγ, hσ] at hσγδ
        exact hσγδ ▸ heq.2
      · rw [hfix γ hγ, hfix δ hδ] at hσγδ
        exact .refl (congrArg some hσγδ)
  exact ⟨fun γ δ hσγδ hδ => (hle δ γ hσγδ.symm).live hδ, hle⟩

end BorrowCheck.LLBCA

end
