module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

theorem NoOutliveFrozen.killSet_frozen {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : NoOutliveFrozen Γ Alpha) :
    (Γ.kill Alpha).frozen = Γ.frozen := by
  ext α
  change α ∈ Γ.frozen.filter _ ↔ α ∈ Γ.frozen
  rw [Finset.mem_filter]
  constructor
  · exact And.left
  · intro hα
    refine ⟨hα, ?_⟩
    intro hpre
    exact (Finset.mem_filter.mp (hctx α hα)).2 hpre

theorem NoOutliveFrozen.frozen_live {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : NoOutliveFrozen Γ Alpha) {α : Lifetime} (hα : α ∈ Γ.frozen) :
    LftLive (Γ.kill Alpha) α :=
  hctx α hα

@[simp] theorem LftCtx.endLft_none (Γ : LftCtx) : Γ.endLft none = none := by
  simp [LftCtx.endLft, LftDead.emptyDead]

theorem LftCtx.endLft_eq_self {Γ : LftCtx} {α : Option Lifetime}
    (h : LftValid Γ α) : Γ.endLft α = α := by
  rcases α with _ | α
  · exact LftCtx.endLft_none Γ
  · exact ite_eq_right (fun hd => hd.not_live (LftValid_some.mp h))

/-- A lifetime that is not dead is valid. -/
theorem LftValid.of_not_dead {Γ : LftCtx} {α : Option Lifetime}
    (h : ¬ LftDead Γ α) : LftValid Γ α := by
  rcases α with _ | α
  · exact absurd (.emptyDead rfl) h
  · exact LftValid_some.mpr (Classical.byContradiction fun hn => h (.dead rfl hn))

/-- A nonempty valid lifetime is not dead. -/
theorem LftValid.not_dead {Γ : LftCtx} {α : Lifetime}
    (h : LftValid Γ (some α)) : ¬ LftDead Γ (some α) :=
  fun hd => hd.not_live (LftValid_some.mp h)

/-- Ending a lifetime yields a valid lifetime. -/
theorem LftCtx.endLft_valid (Γ : LftCtx) (α : Option Lifetime) :
    LftValid Γ (Γ.endLft α) := by
  rcases α with _ | α
  · simp
  · by_cases hd : LftDead Γ (some α)
    · simp [LftCtx.endLft, hd]
    · rw [LftCtx.endLft, ite_eq_right hd]
      exact LftValid_some.mpr (Classical.byContradiction fun hn => hd (.dead rfl hn))

theorem LftEq.endLifetime (Γ : LftCtx) (α : Option Lifetime) :
    LftEq Γ α (LftCtx.endLft Γ α) := by
  by_cases hd : LftDead Γ α
  · rw [LftCtx.endLft, ite_eq_left hd]
    exact ⟨.deadLe hd, .deadLe (.emptyDead rfl)⟩
  · rw [LftCtx.endLft, ite_eq_right hd]
    exact ⟨.refl, .refl⟩

theorem LftLe.endLifetime {Γ : LftCtx} {α β : Option Lifetime}
    (h : LftLe Γ α β) :
    LftLe Γ (LftCtx.endLft Γ α) (LftCtx.endLft Γ β) :=
  .trans (LftEq.endLifetime Γ α).2 (.trans h (LftEq.endLifetime Γ β).1)

theorem LftDead.endLifetime {Γ : LftCtx} {α : Option Lifetime}
    (h : LftDead Γ α) : LftDead Γ (LftCtx.endLft Γ α) := by
  rw [LftCtx.endLft, ite_eq_left h]
  exact (.emptyDead rfl)

structure EndCtx (Γ Γ' Ξ : LftCtx) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Γ' (LftCtx.endLft Ξ α) (LftCtx.endLft Ξ β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Γ' (LftCtx.endLft Ξ α)

theorem EndCtx.refl (Γ : LftCtx) : EndCtx Γ Γ Γ :=
  ⟨LftLe.endLifetime, LftDead.endLifetime⟩

theorem EndCtx.of_killSet (Γ : LftCtx) (Alpha : Finset Lifetime) :
    EndCtx Γ (Γ.kill Alpha) (Γ.kill Alpha) :=
  ⟨fun h => (h.killSet_mono Alpha).endLifetime,
    fun h => (h.killSet_mono Alpha).endLifetime⟩

/-- Ending lifetimes maps the filter of `Α` into the filter of the ended `Α`,
    up to lifetimes that became dead. -/
theorem EndCtx.filterLe {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (LftCtx.endLft Ξ),
      β ∈ LftSet.filterLe Γ' (LftCtx.endLft Ξ μ) (Α.image (LftCtx.endLft Ξ)) ∨
        LftDead Γ' β :=
  LftSet.filterLe_image hctx.lftLe

theorem EndCtx.lftComp {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) :
    LftComp Γ' p (LftCtx.endLft Ξ α) (LftCtx.endLft Ξ β) := by
  cases p with
  | covariant => exact hctx.lftLe h
  | contravariant => exact hctx.lftLe h
  | invariant => exact ⟨hctx.lftLe h.1, hctx.lftLe h.2⟩

/-- `end_Γ(α?⃗)`: end the lifetimes of a list pointwise. -/
noncomputable def endLftArgs (Γ : LftCtx) (αs : List (Option Lifetime)) :
    List (Option Lifetime) :=
  αs.map Γ.endLft

theorem endLftArgs_eq_map {Γ : LftCtx} {αs : List (Option Lifetime)} :
    endLftArgs Γ αs = αs.map (LftCtx.endLft Γ) := rfl

/-- The pointwise premises of `End-Adt` determine the ended arguments. -/
theorem endLftArgs_of_pointwise {Γ : LftCtx} {αs αs' : List (Option Lifetime)}
    (hlen : αs.length = αs'.length) (h : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) :
    αs' = endLftArgs Γ αs := by
  apply List.ext_getElem
  · simp [endLftArgs, hlen]
  · intro i hi hi'
    simp [endLftArgs, h i (by omega)]

theorem endLftArgs_valid {Γ : LftCtx} {αs : List (Option Lifetime)} :
    ∀ α ∈ endLftArgs Γ αs, LftValid Γ α := by
  intro α hα
  obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
  exact LftCtx.endLft_valid Γ β

theorem endLftArgs_eq_self {Γ : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, LftValid Γ α) : endLftArgs Γ αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      change Γ.endLft α :: endLftArgs Γ αs = α :: αs
      rw [LftCtx.endLft_eq_self (h α (by simp)),
        ih (fun β hβ => h β (by simp [hβ]))]

/-- `endLftArgs_eq_self` for lifetimes that are not dead. -/
theorem endLftArgs_eq_self_of_not_dead {Γ : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, ¬LftDead Γ α) : endLftArgs Γ αs = αs := by
  rw [endLftArgs]
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left fun α hα => ite_eq_right (h α hα)

theorem EndCtx.kill {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) (γ : Option Lifetime) :
    EndCtx (Γ.killOpt γ) (Γ'.killOpt (LftCtx.endLft Ξ γ)) Ξ := by
  have hdead : ∀ {α}, LftDead (Γ.killOpt γ) α →
      LftDead (Γ'.killOpt (LftCtx.endLft Ξ γ)) (LftCtx.endLft Ξ α) := by
    intro α hd
    cases hd with
    | @dead α hα hnot =>
        subst hα
        by_cases hlive : LftLive Γ α
        · have hle := hctx.lftLe (LftLive.le_of_not_live_kill hlive hnot)
          rcases γ with _ | γ
          · exact (hnot hlive).elim
          · by_cases hγ : LftDead Ξ (some γ)
            · rw [show LftCtx.endLft Ξ (some γ) = none from ite_eq_left hγ] at hle ⊢
              exact LftDead.leDead (.emptyDead rfl) hle
            · rw [show LftCtx.endLft Ξ (some γ) = some γ from ite_eq_right hγ] at hle ⊢
              exact .leDead (LftDead.killed Γ' (some γ)) (hle.kill_mono _)
        · exact (hctx.lftDead (.dead rfl hlive)).kill_mono _
    | emptyDead hα =>
        subst hα
        rw [LftCtx.endLft_none]
        exact .emptyDead rfl
  refine ⟨?_, hdead⟩
  intro α β h
  induction h with
  | refl heq => exact .reflOld (congrArg (LftCtx.endLft Ξ) heq)
  | assum hc =>
      exact (hctx.lftLe (.assum (Γ.kill_constraints_subset γ hc))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

end BorrowCheck.BC

end
