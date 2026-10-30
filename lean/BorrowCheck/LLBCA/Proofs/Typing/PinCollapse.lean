module

public import BorrowCheck.LLBCA.Proofs.Typing.PinAlias
public import BorrowCheck.BC.Proofs.ExtEquivTypes
public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.Rename
public import BorrowCheck.BC.Proofs.LftMapTransport

/-!
# Pinned relations along a collapse of lifetimes

`Reorg-CollapseLifetimes` collapses a lifetime `α` onto `β = σ(α)` with `Γ ⊢ α = β`. A pinned
relation in `shared-strict` survives it (`Pin.collapse_sharedStrict`). The collapsed lifetime
`α` no longer occurs in `σ(Γ)` nor in the collapsed endpoints, so, when it is live, it becomes
an alias of `β` (`doc/Proofs/llbca.typ`, § Basic, *pinned* relation). The steps of the chain are
then carried to the alias context by a one-way weakening (`Pin.steps_mono_sharedStrict`), and
the collapsed endpoints are related to the original ones in the alias context, where
`α ≡ β` (`BC.ExtSubtype.of_mapOpt_equiv`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

open BorrowCheck.BC (LftLe LftDead LftLive LftEq)

/-- The image of a lifetime under a collapse of `α` (`σ(α) ≠ α`) is never `α`. -/
theorem Pin.collapse_ne {σ : Lifetime → Lifetime} {α : Lifetime}
    (hfixed : ∀ α' ≠ α, σ α' = α') (hne : σ α ≠ α) (y : Lifetime) : σ y ≠ α := by
  by_cases hy : y = α
  case pos =>
    subst hy
    exact hne
  case neg =>
    rw [hfixed y hy]
    exact hy

/-- A lifetime of the image of `S` under a collapse of `α` is `σ(α)`, or is in `S` and is
    not `α`. -/
theorem Pin.collapse_mem_image {σ : Lifetime → Lifetime} {α : Lifetime}
    (hfixed : ∀ α' ≠ α, σ α' = α') {S : Finset Lifetime} {x : Lifetime}
    (hx : x ∈ S.image σ) : x = σ α ∨ (x ∈ S ∧ x ≠ α) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  by_cases hyα : y = α
  case pos =>
    subst hyα
    exact Or.inl rfl
  case neg =>
    rw [hfixed y hyα]
    exact Or.inr ⟨hy, hyα⟩

/-- The lifetimes of a renamed context are images. -/
theorem Pin.lifetimes_substLifetimes_subset (σ : Lifetime → Lifetime) (Γ₀ : BC.LftCtx) :
    (Γ₀.substLifetimes σ).lifetimes ⊆ Γ₀.lifetimes.image σ := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, BC.LftConstraint.lifetimes, BC.LftCtx.substLifetimes,
    Finset.mem_union, Finset.mem_image] at hx ⊢
  rcases hx with ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | (⟨c, ⟨c₀, hc₀, rfl⟩, rfl⟩ | ⟨c, ⟨c₀, hc₀, rfl⟩, rfl⟩))
  case inl.inl => exact ⟨y, Or.inl (Or.inl hy), rfl⟩
  case inl.inr => exact ⟨y, Or.inl (Or.inr hy), rfl⟩
  case inr.inl => exact ⟨c₀.shorter, Or.inr (Or.inl ⟨c₀, hc₀, rfl⟩), rfl⟩
  case inr.inr => exact ⟨c₀.longer, Or.inr (Or.inr ⟨c₀, hc₀, rfl⟩), rfl⟩

/-- The core of `Pin.collapse_sharedStrict`: a chain of `shared-strict` steps over `ext(Γ₀)`
    with the aliases `fs` of `κs` is carried to an alias context of `Γ₁` weakening its own, in
    which `α ≡ σ(α)`; the endpoints are then replaced by their collapsed images. -/
theorem Pin.collapse_core {Δ : TyVarCtx} (hD : D.WellFormed) {Γ₀ Γ₁ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfixed : ∀ α' ≠ α, σ α' = α')
    {fs κs fs' κs' : List Lifetime} {τ τ' : BC.Value}
    (hw : BC.Value.WellFormed D Δ.toBC τ) (hw' : BC.Value.WellFormed D Δ.toBC τ')
    (hc : Relation.ReflTransGen (Pin.Step D Δ (.ext Γ₀) (Pin.aliasCtx (.ext Γ₀) fs κs) ∅
      .sharedStrict) τ τ')
    (hA : Pin.Aliases (.ext Γ₁) fs' κs' (τ.substLifetimes σ) (τ'.substLifetimes σ))
    (hle : BC.Ctx.Le (Pin.aliasLft Γ₀ fs κs) (Pin.aliasLft Γ₁ fs' κs'))
    (hαβ : LftEq (Pin.aliasLft Γ₁ fs' κs') (some α) (some (σ α))) :
    Pin D Δ (.ext Γ₁) ∅ .sharedStrict (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  have hmid := Pin.steps_mono_sharedStrict hD hle hw' hc
  have hEq : ∀ (a : BC.Value) (g₁ g₂ : Option Lifetime → Option Lifetime),
      (g₁ = Option.map σ ∧ g₂ = fun x => x) ∨ (g₁ = (fun x => x) ∧ g₂ = Option.map σ) →
      (BC.ExtLftCtx.ext (Pin.aliasLft Γ₁ fs' κs')).EquivOn a.lifetimes g₁ g₂ := by
    intro a g₁ g₂ hg x _
    refine ⟨?_, BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
    have hx : LftEq (Pin.aliasLft Γ₁ fs' κs') (x.map σ) x := by
      rcases x with _ | y
      case none => exact ⟨.refl rfl, .refl rfl⟩
      case some =>
        by_cases hy : y = α
        case pos =>
          subst hy
          exact ⟨hαβ.2, hαβ.1⟩
        case neg =>
          simp only [Option.map_some, hfixed y hy]
          exact ⟨.refl rfl, .refl rfl⟩
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    case inl => exact hx
    case inr => exact ⟨hx.2, hx.1⟩
  have hto : ∀ a : BC.Value, BC.Value.WellFormed D Δ.toBC a →
      BC.ExtSubtype D Δ.toBC (.ext (Pin.aliasLft Γ₁ fs' κs')) ∅ .sharedStrict
        (a.substLifetimes σ) a := by
    intro a ha
    have h := BC.ExtSubtype.of_mapOpt_equiv hD a ha (.ext (Pin.aliasLft Γ₁ fs' κs')) ∅
      .sharedStrict (Option.map σ) (fun x => x) rfl (hEq a _ _ (Or.inl ⟨rfl, rfl⟩))
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at h
  have hfrom : ∀ a : BC.Value, BC.Value.WellFormed D Δ.toBC a →
      BC.ExtSubtype D Δ.toBC (.ext (Pin.aliasLft Γ₁ fs' κs')) ∅ .sharedStrict
        a (a.substLifetimes σ) := by
    intro a ha
    have h := BC.ExtSubtype.of_mapOpt_equiv hD a ha (.ext (Pin.aliasLft Γ₁ fs' κs')) ∅
      .sharedStrict (fun x => x) (Option.map σ) rfl (hEq a _ _ (Or.inr ⟨rfl, rfl⟩))
    rwa [BC.Value.mapOptLifetimes_id, ← BC.Value.substLifetimes_eq_mapOpt] at h
  refine Pin.intro hA (Relation.ReflTransGen.head ?_ (hmid.tail ?_))
  case refine_1 =>
    exact ⟨∅, .sharedStrict, .self, by rw [Pin.ext_ctx]; exact hto τ hw⟩
  case refine_2 =>
    exact ⟨∅, .sharedStrict, .self, by rw [Pin.ext_ctx]; exact hfrom τ' hw'⟩

/-- **A pinned relation in `shared-strict` survives a collapse** of `α` onto `σ(α) ≠ α`
    (`Γ ⊢ α = σ(α)`, every other lifetime fixed), for a well-formed target. The aliases are
    first renamed away from `α` and `σ(α)`; when `α` is live it becomes an alias of `σ(α)`,
    otherwise both are dead and equal. -/
theorem Pin.collapse_sharedStrict {Δ : TyVarCtx} (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {σ : Lifetime → Lifetime} {α : Lifetime} (hfixed : ∀ α' ≠ α, σ α' = α')
    (hne : σ α ≠ α) (heq : LftEq Γ₀ (some α) (some (σ α))) {τ τ' : BC.Value}
    (hw' : BC.Value.WellFormed D Δ.toBC τ')
    (h : Pin D Δ (.ext Γ₀) ∅ .sharedStrict τ τ') :
    Pin D Δ (.ext (Γ₀.substLifetimes σ)) ∅ .sharedStrict
      (τ.substLifetimes σ) (τ'.substLifetimes σ) := by
  have hw := h.wf_bwd hD hw'
  obtain ⟨fs, κs, hA, hS, hc⟩ := Pin.rename_away h {α, σ α}
  have hSα : ∀ f ∈ fs, f ≠ α := fun f hf he => hS f hf (by simp [he])
  have hSβ : ∀ f ∈ fs, f ≠ σ α := fun f hf he => hS f hf (by simp [he])
  have hfresh : ∀ f ∈ fs, f ∉ Γ₀.lifetimes ∧ f ∉ τ.allLifetimes ∧ f ∉ τ'.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hκ : ∀ κ ∈ κs, κ ∈ Γ₀.live := hA.2.2.2
  have hκσ : ∀ κ ∈ κs.map σ, κ ∈ (Γ₀.substLifetimes σ).live := by
    intro κ hm
    obtain ⟨κ₀, hκ₀, rfl⟩ := List.mem_map.mp hm
    exact Finset.mem_image_of_mem σ (hκ κ₀ hκ₀)
  have hmemimg : ∀ x, x ∈ (BC.ExtLftCtx.ext (Γ₀.substLifetimes σ)).lifetimes ∪
      (τ.substLifetimes σ).allLifetimes ∪ (τ'.substLifetimes σ).allLifetimes →
      x = σ α ∨ ((x ∈ Γ₀.lifetimes ∨ x ∈ τ.allLifetimes ∨ x ∈ τ'.allLifetimes) ∧ x ≠ α) := by
    intro x hm
    rw [BC.ExtLftCtx.lifetimes_ext, BC.Value.allLifetimes_substLifetimes,
      BC.Value.allLifetimes_substLifetimes] at hm
    replace hm : x ∈ (Γ₀.lifetimes ∪ τ.allLifetimes ∪ τ'.allLifetimes).image σ := by
      rw [Finset.image_union, Finset.image_union]
      simp only [Finset.mem_union] at hm ⊢
      rcases hm with (hm | hm) | hm
      case inl.inl => exact Or.inl (Or.inl (Pin.lifetimes_substLifetimes_subset σ Γ₀ hm))
      case inl.inr => exact Or.inl (Or.inr hm)
      case inr => exact Or.inr hm
    rcases Pin.collapse_mem_image hfixed hm with he | ⟨hm, hxα⟩
    case inl => exact Or.inl he
    case inr =>
      simp only [Finset.mem_union] at hm
      refine Or.inr ⟨?_, hxα⟩
      rcases hm with (hm | hm) | hm
      case inl.inl => exact Or.inl hm
      case inl.inr => exact Or.inr (Or.inl hm)
      case inr => exact Or.inr (Or.inr hm)
  have hfsfresh : ∀ f ∈ fs, f ∉ (BC.ExtLftCtx.ext (Γ₀.substLifetimes σ)).lifetimes ∪
      (τ.substLifetimes σ).allLifetimes ∪ (τ'.substLifetimes σ).allLifetimes := by
    intro f hf hm
    rcases hmemimg f hm with he | ⟨hm, -⟩
    case inl => exact hSβ f hf he
    case inr =>
      obtain ⟨h₁, h₂, h₃⟩ := hfresh f hf
      rcases hm with hm | hm | hm
      case inl => exact h₁ hm
      case inr.inl => exact h₂ hm
      case inr.inr => exact h₃ hm
  have hlive₀ := Pin.aliasLft_live (Γ₀ := Γ₀) (fs := fs) hκ
  have hzip : ∀ p ∈ fs.zip κs, (p.1, σ p.2) ∈ fs.zip (κs.map σ) := by
    intro p hp
    rw [List.zip_map_right]
    exact List.mem_map_of_mem hp
  by_cases hαl : α ∈ Γ₀.live
  case pos =>
    -- `α` becomes an alias of `σ(α)`
    have hβl : σ α ∈ Γ₀.live := heq.1.live hαl
    have hκ' : ∀ κ ∈ σ α :: κs.map σ, κ ∈ (Γ₀.substLifetimes σ).live := by
      intro κ hm
      rcases List.mem_cons.mp hm with rfl | hm
      case inl => exact Finset.mem_image_of_mem σ hαl
      case inr => exact hκσ κ hm
    have hlive' := Pin.aliasLft_live (Γ₀ := Γ₀.substLifetimes σ) (fs := α :: fs) hκ'
    have hαβ : LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
        (some α) (some (σ α)) := by
      have hp : (α, σ α) ∈ (α :: fs).zip (σ α :: κs.map σ) := by
        rw [List.zip_cons_cons]
        exact List.mem_cons_self
      exact ⟨.assum ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨_, hp, Or.inl rfl⟩)),
        .assum ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inr ⟨_, hp, Or.inr rfl⟩))⟩
    have hσeq : ∀ x, LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
        (some x) (some (σ x)) := by
      intro x
      by_cases hx : x = α
      case pos =>
        subst hx
        exact hαβ
      case neg =>
        rw [hfixed x hx]
        exact ⟨.refl rfl, .refl rfl⟩
    refine Pin.collapse_core hD hfixed hw hw' hc ⟨?_, ?_, ?_, hκ'⟩ ⟨?_, ?_⟩ hαβ
    case refine_1 => simp [hA.1]
    case refine_2 => exact List.nodup_cons.mpr ⟨fun hm => hSα α hm rfl, hA.2.1⟩
    case refine_3 =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      case inl =>
        intro hm
        rcases hmemimg f hm with he | ⟨-, hne'⟩
        case inl => exact hne he.symm
        case inr => exact hne' rfl
      case inr => exact hfsfresh f hf
    case refine_4 =>
      intro c hc
      rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, hcp⟩
      case inl =>
        have h₁ : LftLe (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ))
            (some (σ c.shorter)) (some (σ c.longer)) :=
          .assum (α := σ c.shorter) (β := σ c.longer)
            ((Pin.mem_aliasLft_constraints hκ').mpr (Or.inl (Finset.mem_image_of_mem _ hc)))
        exact ((hσeq _).1.trans h₁).trans (hσeq _).2
      case inr =>
        have hp' : (p.1, σ p.2) ∈ (α :: fs).zip (σ α :: κs.map σ) := by
          rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ (hzip p hp)
        rcases hcp with rfl | rfl
        case inl =>
          exact (LftLe.assum ((Pin.mem_aliasLft_constraints hκ').mpr
            (Or.inr ⟨_, hp', Or.inl rfl⟩))).trans (hσeq p.2).2
        case inr =>
          exact (hσeq p.2).1.trans (LftLe.assum ((Pin.mem_aliasLft_constraints hκ').mpr
            (Or.inr ⟨_, hp', Or.inr rfl⟩)))
    case refine_5 =>
      intro x hx
      refine .mem fun hl => hx ?_
      change x ∈ (Pin.aliasLft Γ₀ fs κs).live
      change x ∈ (Pin.aliasLft (Γ₀.substLifetimes σ) (α :: fs) (σ α :: κs.map σ)).live at hl
      rw [hlive', Finset.mem_union, List.mem_toFinset, List.mem_cons] at hl
      rw [hlive₀, Finset.mem_union, List.mem_toFinset]
      rcases hl with hl | hl | hl
      case inl =>
        rcases Pin.collapse_mem_image hfixed hl with rfl | ⟨hl, -⟩
        case inl => exact Or.inl hβl
        case inr => exact Or.inl hl
      case inr.inl =>
        subst hl
        exact Or.inl hαl
      case inr.inr => exact Or.inr hl
  case neg =>
    -- `α` and `σ(α)` are dead, and so equal
    have hβl : σ α ∉ Γ₀.live := fun h => hαl (heq.2.live h)
    have hfixL : ∀ x ∈ Γ₀.live, σ x = x := fun x hx => hfixed x (fun he => hαl (he ▸ hx))
    have hlimg : ∀ x ∈ (Γ₀.substLifetimes σ).live, x ∈ Γ₀.live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rw [hfixL y hy]
      exact hy
    have hlive' := Pin.aliasLft_live (Γ₀ := Γ₀.substLifetimes σ) (fs := fs) hκσ
    have hdead : ∀ x, x ∉ Γ₀.live → x ∉ fs →
        LftDead (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ)) (some x) := by
      intro x hx hxf
      refine .mem fun hl => ?_
      change x ∈ (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ)).live at hl
      rw [hlive', Finset.mem_union, List.mem_toFinset] at hl
      rcases hl with hl | hl
      case inl => exact hx (hlimg x hl)
      case inr => exact hxf hl
    have hαβ : LftEq (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ))
        (some α) (some (σ α)) :=
      ⟨.deadLe (hdead α hαl fun hm => hSα α hm rfl),
        .deadLe (hdead (σ α) hβl fun hm => hSβ (σ α) hm rfl)⟩
    refine Pin.collapse_core hD hfixed hw hw' hc ⟨?_, hA.2.1, hfsfresh, hκσ⟩ ⟨?_, ?_⟩ hαβ
    case refine_1 => simp [hA.1]
    case refine_2 =>
      intro c hc
      rcases (Pin.mem_aliasLft_constraints hκ).mp hc with hc | ⟨p, hp, hcp⟩
      case inl =>
        have hs := hfixL _ (Γ₀.liveValid c hc).1
        have hl := hfixL _ (Γ₀.liveValid c hc).2
        have h₁ : LftLe (Pin.aliasLft (Γ₀.substLifetimes σ) fs (κs.map σ))
            (some (σ c.shorter)) (some (σ c.longer)) :=
          .assum (α := σ c.shorter) (β := σ c.longer)
            ((Pin.mem_aliasLft_constraints hκσ).mpr (Or.inl (Finset.mem_image_of_mem _ hc)))
        rwa [hs, hl] at h₁
      case inr =>
        have hp' : (p.1, p.2) ∈ fs.zip (κs.map σ) := by
          have := hzip p hp
          rwa [hfixL _ (hκ _ (List.of_mem_zip hp).2)] at this
        exact .assum ((Pin.mem_aliasLft_constraints hκσ).mpr (Or.inr ⟨_, hp', hcp⟩))
    case refine_3 =>
      intro x hx
      refine hdead x (fun hl => hx ?_) fun hm => hx ?_
      case refine_1 =>
        change x ∈ (Pin.aliasLft Γ₀ fs κs).live
        rw [hlive₀]
        exact Finset.mem_union_left _ hl
      case refine_2 =>
        change x ∈ (Pin.aliasLft Γ₀ fs κs).live
        rw [hlive₀]
        exact Finset.mem_union_right _ (List.mem_toFinset.mpr hm)

end BorrowCheck.LLBCA

end
