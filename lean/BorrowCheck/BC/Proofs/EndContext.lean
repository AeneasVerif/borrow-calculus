module

public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

theorem EndableLifetimeCtx.killSet_frozen {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndableLifetimeCtx Γ Alpha) :
    (Γ.killSet Alpha).frozen = Γ.frozen := by
  ext α
  change α ∈ Γ.frozen.filter _ ↔ α ∈ Γ.frozen
  rw [Finset.mem_filter]
  constructor
  · exact And.left
  · intro hα
    refine ⟨hα, ?_⟩
    intro hpre
    apply hctx
    refine ⟨α, hα, .mem ?_⟩
    exact fun hlive => (Finset.mem_filter.mp hlive).2 hpre

theorem EndableLifetimeCtx.frozen_live {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hctx : EndableLifetimeCtx Γ Alpha) {α : Lifetime} (hα : α ∈ Γ.frozen) :
    LftLive (Γ.killSet Alpha) α := by
  by_contra hn
  exact hctx ⟨α, hα, .mem hn⟩

/-- Normalize optional lifetime metadata in the already selected context. -/
noncomputable def endLifetime (Γ : LftCtx) (α : Option Lifetime) : Option Lifetime :=
  if LftDead Γ α then none else α

@[simp] theorem endLifetime_none (Γ : LftCtx) : endLifetime Γ none = none := by
  simp [endLifetime, LftDead.empty]

theorem endLifetime_eq_self {Γ : LftCtx} {α : Option Lifetime}
    (h : LftLiveOpt Γ α) : endLifetime Γ α = α := by
  cases α with
  | none => exact endLifetime_none Γ
  | some α => exact if_neg (fun hd => hd.not_live h)

theorem endLifetime_valid (Γ : LftCtx) (α : Option Lifetime) :
    LftLiveOpt Γ (endLifetime Γ α) := by
  by_cases hd : LftDead Γ α
  · simp [endLifetime, hd, LftLiveOpt]
  · rw [endLifetime, if_neg hd]
    exact (LftLiveNonempty.of_not_dead hd).valid

theorem LftEq.endLifetime (Γ : LftCtx) (α : Option Lifetime) :
    LftEq Γ α (endLifetime Γ α) := by
  by_cases hd : LftDead Γ α
  · rw [BorrowCheck.BC.endLifetime, if_pos hd]
    exact ⟨.deadLe hd, .deadLe .empty⟩
  · rw [BorrowCheck.BC.endLifetime, if_neg hd]
    exact ⟨.refl rfl, .refl rfl⟩

theorem LftLe.endLifetime {Γ : LftCtx} {α β : Option Lifetime}
    (h : LftLe Γ α β) :
    LftLe Γ (endLifetime Γ α) (endLifetime Γ β) :=
  .trans (LftEq.endLifetime Γ α).2 (.trans h (LftEq.endLifetime Γ β).1)

theorem LftDead.endLifetime {Γ : LftCtx} {α : Option Lifetime}
    (h : LftDead Γ α) : LftDead Γ (endLifetime Γ α) := by
  rw [BorrowCheck.BC.endLifetime, if_pos h]
  exact .empty

structure EndCtx (Γ Γ' Ξ : LftCtx) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Γ' (endLifetime Ξ α) (endLifetime Ξ β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Γ' (endLifetime Ξ α)

theorem EndCtx.refl (Γ : LftCtx) : EndCtx Γ Γ Γ :=
  ⟨LftLe.endLifetime, LftDead.endLifetime⟩

theorem EndCtx.of_killSet (Γ : LftCtx) (Alpha : Finset Lifetime) :
    EndCtx Γ (Γ.killSet Alpha) (Γ.killSet Alpha) :=
  ⟨fun h => (h.killSet_mono Alpha).endLifetime,
    fun h => (h.killSet_mono Alpha).endLifetime⟩

/-- Ending lifetimes maps the filter of `Α` into the filter of the ended `Α`,
    up to lifetimes that became dead. -/
theorem EndCtx.filterLe {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (endLifetime Ξ),
      β ∈ LftSet.filterLe Γ' (endLifetime Ξ μ) (Α.image (endLifetime Ξ)) ∨
        LftDead Γ' β :=
  LftSet.filterLe_image hctx.lftLe

theorem EndCtx.lftComp {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) :
    LftComp Γ' p (endLifetime Ξ α) (endLifetime Ξ β) := by
  cases p with
  | covariant => exact hctx.lftLe h
  | contravariant => exact hctx.lftLe h
  | invariant => exact ⟨hctx.lftLe h.1, hctx.lftLe h.2⟩

theorem endLftArgs_eq_map {Γ : LftCtx} {αs : List (Option Lifetime)} :
    endLftArgs Γ αs = αs.map (endLifetime Γ) := rfl

theorem endLftArgs_valid {Γ : LftCtx} {αs : List (Option Lifetime)} :
    ∀ α ∈ endLftArgs Γ αs, LftLiveOpt Γ α := by
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
  exact endLifetime_valid Γ β

theorem endLftArgs_eq_self {Γ : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, LftLiveOpt Γ α) : endLftArgs Γ αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      change endLifetime Γ α :: endLftArgs Γ αs = α :: αs
      rw [endLifetime_eq_self (h α (by simp)),
        ih (fun β hβ => h β (by simp [hβ]))]

theorem EndCtx.kill {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) (γ : Option Lifetime) :
    EndCtx (Γ.kill γ) (Γ'.kill (endLifetime Ξ γ)) Ξ := by
  have hdead : ∀ {α}, LftDead (Γ.kill γ) α →
      LftDead (Γ'.kill (endLifetime Ξ γ)) (endLifetime Ξ α) := by
    intro α hd
    cases hd with
    | @mem α hnot =>
        by_cases hlive : LftLive Γ α
        · exact .leDead (LftDead.killed Γ' (endLifetime Ξ γ))
            ((hctx.lftLe (LftLive.le_of_not_live_kill hlive hnot)).kill_mono _)
        · exact (hctx.lftDead (.mem hlive)).kill_mono _
    | empty =>
        rw [endLifetime_none]
        exact .empty
  refine ⟨?_, hdead⟩
  intro α β h
  induction h with
  | refl heq => exact .refl (congrArg (endLifetime Ξ) heq)
  | assum hc =>
      exact (hctx.lftLe (.assum (Γ.kill_constraints_subset γ hc))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

end BorrowCheck.BC

end
