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

@[simp] theorem LftCtx.endLft_none (Γ : LftCtx) : Γ.endLft none = none := by
  simp [LftCtx.endLft, LftDead.empty]

theorem LftCtx.endLft_eq_self {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveOpt Γ α) : Γ.endLft α = α := by
  rcases α with _ | ⟨α⟩ | b
  · exact LftCtx.endLft_none Γ
  · exact if_neg (fun hd => hd.not_live h)
  · exact h.elim

/-- A bound lifetime is never dead, so ending lifetimes keeps it. -/
@[simp] theorem LftCtx.endLft_bound (Γ : LftCtx) (b : BoundLft) :
    Γ.endLft (some (.bound b)) = some (.bound b) :=
  if_neg (fun hd => by cases hd)

/-- Ending lifetimes never produces a bound lifetime from a free one. -/
theorem LftCtx.endLft_free_ne_bound (Γ : LftCtx) (γ : Lifetime) (b : BoundLft) :
    Γ.endLft (some (.free γ)) ≠ some (.bound b) := by
  by_cases hd : LftDead Γ (some (.free γ))
  · simp [LftCtx.endLft, hd]
  · simp [LftCtx.endLft, hd]

/-- A closed lifetime that is not dead is valid. -/
theorem LftLiveOpt.of_not_dead {Γ : LftCtx} {α : Option LftVar}
    (h : ¬ LftDead Γ α) (hlc : LftVar.ClosedIn [] α) : LftLiveOpt Γ α := by
  rcases α with _ | ⟨α⟩ | b
  · exact absurd .empty h
  · exact Classical.byContradiction fun hn => h (.mem hn)
  · exact (LftVar.LC_nil_iff.mp hlc b rfl).elim

/-- A nonempty valid lifetime is not dead. -/
theorem LftLiveOpt.not_dead {Γ : LftCtx} {α : LftVar}
    (h : LftLiveOpt Γ (some α)) : ¬ LftDead Γ (some α) := by
  rcases α with α | b
  · exact fun hd => hd.not_live h
  · exact h.elim

/-- Ending a closed lifetime yields a valid lifetime. -/
theorem LftCtx.endLft_valid (Γ : LftCtx) (α : Option LftVar)
    (hlc : LftVar.ClosedIn [] α) : LftLiveOpt Γ (Γ.endLft α) := by
  rcases α with _ | ⟨α⟩ | b
  · simp [LftLiveOpt]
  · by_cases hd : LftDead Γ (some (.free α))
    · simp [LftCtx.endLft, hd, LftLiveOpt]
    · rw [LftCtx.endLft, if_neg hd]
      exact Classical.byContradiction fun hn => hd (.mem hn)
  · exact (LftVar.LC_nil_iff.mp hlc b rfl).elim

/-- Ending a lifetime keeps it locally closed: it is kept or becomes `∅`. -/
theorem LftVar.LC_endLifetime {Γ : LftCtx} {A : List Nat} {α : Option LftVar}
    (h : LftVar.ClosedIn A α) : LftVar.ClosedIn A (LftCtx.endLft Γ α) := by
  simp only [LftCtx.endLft]
  split
  · trivial
  · exact h

/-- Ending constraints keeps them locally closed. -/
theorem endConstraints_LC {Γ : LftCtx} {A : List Nat} {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer) :
    ∀ c ∈ endConstraints Γ C, LftVar.ClosedIn A c.shorter ∧ LftVar.ClosedIn A c.longer := by
  intro c hc
  simp only [endConstraints, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨LftVar.LC_endLifetime (h c' hc').1, LftVar.LC_endLifetime (h c' hc').2⟩

theorem LftEq.endLifetime (Γ : LftCtx) (α : Option LftVar) :
    LftEq Γ α (LftCtx.endLft Γ α) := by
  by_cases hd : LftDead Γ α
  · rw [LftCtx.endLft, if_pos hd]
    exact ⟨.deadLe hd, .deadLe .empty⟩
  · rw [LftCtx.endLft, if_neg hd]
    exact ⟨.refl rfl, .refl rfl⟩

theorem LftLe.endLifetime {Γ : LftCtx} {α β : Option LftVar}
    (h : LftLe Γ α β) :
    LftLe Γ (LftCtx.endLft Γ α) (LftCtx.endLft Γ β) :=
  .trans (LftEq.endLifetime Γ α).2 (.trans h (LftEq.endLifetime Γ β).1)

theorem LftDead.endLifetime {Γ : LftCtx} {α : Option LftVar}
    (h : LftDead Γ α) : LftDead Γ (LftCtx.endLft Γ α) := by
  rw [LftCtx.endLft, if_pos h]
  exact .empty

structure EndCtx (Γ Γ' Ξ : LftCtx) : Prop where
  lftLe : ∀ {α β}, LftLe Γ α β →
    LftLe Γ' (LftCtx.endLft Ξ α) (LftCtx.endLft Ξ β)
  lftDead : ∀ {α}, LftDead Γ α →
    LftDead Γ' (LftCtx.endLft Ξ α)

theorem EndCtx.refl (Γ : LftCtx) : EndCtx Γ Γ Γ :=
  ⟨LftLe.endLifetime, LftDead.endLifetime⟩

theorem EndCtx.of_killSet (Γ : LftCtx) (Alpha : Finset Lifetime) :
    EndCtx Γ (Γ.killSet Alpha) (Γ.killSet Alpha) :=
  ⟨fun h => (h.killSet_mono Alpha).endLifetime,
    fun h => (h.killSet_mono Alpha).endLifetime⟩

/-- Ending lifetimes maps the filter of `Α` into the filter of the ended `Α`,
    up to lifetimes that became dead. -/
theorem EndCtx.filterLe {Γ Γ' Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (LftCtx.endLft Ξ),
      β ∈ LftSet.filterLe Γ' (LftCtx.endLft Ξ μ) (Α.image (LftCtx.endLft Ξ)) ∨
        LftDead Γ' β :=
  LftSet.filterLe_image hctx.lftLe (LftCtx.endLft_free_ne_bound Ξ)

theorem EndCtx.lftComp {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) {p : Variance} {α β : Option LftVar}
    (h : LftComp Γ p α β) :
    LftComp Γ' p (LftCtx.endLft Ξ α) (LftCtx.endLft Ξ β) := by
  cases p with
  | covariant => exact hctx.lftLe h
  | contravariant => exact hctx.lftLe h
  | invariant => exact ⟨hctx.lftLe h.1, hctx.lftLe h.2⟩

/-- `end_Γ(α?⃗)`: end the lifetimes of a list pointwise. -/
noncomputable def endLftArgs (Γ : LftCtx) (αs : List (Option LftVar)) :
    List (Option LftVar) :=
  αs.map Γ.endLft

theorem endLftArgs_eq_map {Γ : LftCtx} {αs : List (Option LftVar)} :
    endLftArgs Γ αs = αs.map (LftCtx.endLft Γ) := rfl

/-- The pointwise premises of `End-Adt` determine the ended arguments. -/
theorem endLftArgs_of_pointwise {Γ : LftCtx} {αs αs' : List (Option LftVar)}
    (hlen : αs.length = αs'.length) (h : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i]) :
    αs' = endLftArgs Γ αs := by
  apply List.ext_getElem
  · simp [endLftArgs, hlen]
  · intro i hi hi'
    simp [endLftArgs, h i (by omega)]

theorem endLftArgs_valid {Γ : LftCtx} {αs : List (Option LftVar)}
    (hlc : ∀ α ∈ αs, LftVar.ClosedIn [] α) :
    ∀ α ∈ endLftArgs Γ αs, LftLiveOpt Γ α := by
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
  exact LftCtx.endLft_valid Γ β (hlc β hβ)

theorem endLftArgs_eq_self {Γ : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftLiveOpt Γ α) : endLftArgs Γ αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      change Γ.endLft α :: endLftArgs Γ αs = α :: αs
      rw [LftCtx.endLft_eq_self (h α (by simp)),
        ih (fun β hβ => h β (by simp [hβ]))]

/-- `endLftArgs_eq_self` for lifetimes that are not dead. -/
theorem endLftArgs_eq_self_of_not_dead {Γ : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, ¬LftDead Γ α) : endLftArgs Γ αs = αs := by
  rw [endLftArgs]
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left fun α hα => if_neg (h α hα)

theorem EndCtx.kill {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) (γ : Option LftVar) :
    EndCtx (Γ.kill γ) (Γ'.kill (LftCtx.endLft Ξ γ)) Ξ := by
  have hdead : ∀ {α}, LftDead (Γ.kill γ) α →
      LftDead (Γ'.kill (LftCtx.endLft Ξ γ)) (LftCtx.endLft Ξ α) := by
    intro α hd
    cases hd with
    | @mem α hnot =>
        by_cases hlive : LftLive Γ α
        · have hle := hctx.lftLe (LftLive.le_of_not_live_kill hlive hnot)
          rcases γ with _ | ⟨γ⟩ | b
          · exact (hnot hlive).elim
          · by_cases hγ : LftDead Ξ (some (.free γ))
            · rw [show LftCtx.endLft Ξ (some (.free γ)) = none from if_pos hγ] at hle ⊢
              exact LftDead.leDead .empty hle
            · rw [show LftCtx.endLft Ξ (some (.free γ)) = some (.free γ) from if_neg hγ] at hle ⊢
              exact .leDead (LftDead.killed Γ' (some γ)) (hle.kill_mono _)
          · exact (hnot hlive).elim
        · exact (hctx.lftDead (.mem hlive)).kill_mono _
    | empty =>
        rw [LftCtx.endLft_none]
        exact .empty
  refine ⟨?_, hdead⟩
  intro α β h
  induction h with
  | refl heq => exact .refl (congrArg (LftCtx.endLft Ξ) heq)
  | assum hc =>
      exact (hctx.lftLe (.assum (Γ.kill_constraints_subset γ hc))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

end BorrowCheck.BC

end
