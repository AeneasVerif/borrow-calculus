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
noncomputable def endLifetime (Γ : LftCtx) (α : Option LftVar) : Option LftVar :=
  if LftDead Γ α then none else α

@[simp] theorem endLifetime_none (Γ : LftCtx) : endLifetime Γ none = none := by
  simp [endLifetime, LftDead.empty]

theorem endLifetime_eq_self {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveOpt Γ α) : endLifetime Γ α = α := by
  rcases α with _ | ⟨α⟩ | b
  · exact endLifetime_none Γ
  · exact if_neg (fun hd => hd.not_live h)
  · exact h.elim

/-- A bound lifetime is never dead, so ending lifetimes keeps it. -/
@[simp] theorem endLifetime_bound (Γ : LftCtx) (b : BoundLft) :
    endLifetime Γ (some (.bound b)) = some (.bound b) :=
  if_neg (fun hd => by cases hd)

/-- Ending lifetimes never produces a bound lifetime from a free one. -/
theorem endLifetime_free_ne_bound (Γ : LftCtx) (γ : Lifetime) (b : BoundLft) :
    endLifetime Γ (some (.free γ)) ≠ some (.bound b) := by
  by_cases hd : LftDead Γ (some (.free γ))
  · simp [endLifetime, hd]
  · simp [endLifetime, hd]

/-- A lifetime that is not dead and locally closed under `A` is valid under `A`
    (a bound lifetime is never dead). -/
theorem LftValidOrBound.of_not_dead {Γ : LftCtx} {α : Option LftVar} {A : List Nat}
    (h : ¬ LftDead Γ α) (hlc : LftVar.LC A α) : LftValidOrBound Γ α A := by
  rcases α with _ | ⟨α⟩ | b
  · exact absurd .empty h
  · exact Classical.byContradiction fun hn => h (.mem hn)
  · exact hlc

/-- A nonempty valid lifetime is not dead. -/
theorem LftValidOrBound.not_dead {Γ : LftCtx} {α : LftVar} {A : List Nat}
    (h : LftValidOrBound Γ (some α) A) : ¬ LftDead Γ (some α) := by
  rcases α with α | b
  · exact fun hd => hd.not_live h
  · exact fun hd => by cases hd

/-- `endLifetime_eq_self` for a lifetime that is valid or bound. -/
theorem endLifetime_eq_self_of_validOrBound {Γ : LftCtx} {α : Option LftVar}
    {A : List Nat} (h : LftValidOrBound Γ α A) : endLifetime Γ α = α := by
  rcases α with _ | ⟨α⟩ | b
  · exact endLifetime_none Γ
  · exact endLifetime_eq_self h
  · exact endLifetime_bound Γ b

/-- A valid-or-bound lifetime is locally closed. -/
theorem LftValidOrBound.lc {Γ : LftCtx} {A : List Nat} :
    ∀ {α : Option LftVar}, LftValidOrBound Γ α A → LftVar.LC A α
  | none, _ => trivial
  | some (.free _), _ => trivial
  | some (.bound _), h => h

theorem endLifetime_valid (Γ : LftCtx) (α : Option LftVar) {A : List Nat}
    (hlc : LftVar.LC A α) : LftValidOrBound Γ (endLifetime Γ α) A := by
  rcases α with _ | ⟨α⟩ | b
  · simp [LftValidOrBound, LftLiveOpt]
  · by_cases hd : LftDead Γ (some (.free α))
    · simp [endLifetime, hd, LftValidOrBound, LftLiveOpt]
    · rw [endLifetime, if_neg hd]
      exact Classical.byContradiction fun hn => hd (.mem hn)
  · rw [endLifetime_bound]
    exact hlc

/-- Ending a lifetime keeps it locally closed: it is kept or becomes `∅`. -/
theorem LftVar.LC_endLifetime {Γ : LftCtx} {A : List Nat} {α : Option LftVar}
    (h : LftVar.LC A α) : LftVar.LC A (endLifetime Γ α) := by
  simp only [endLifetime]
  split
  · trivial
  · exact h

/-- Ending constraints keeps them locally closed. -/
theorem endConstraints_LC {Γ : LftCtx} {A : List Nat} {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.LC A c.shorter ∧ LftVar.LC A c.longer) :
    ∀ c ∈ endConstraints Γ C, LftVar.LC A c.shorter ∧ LftVar.LC A c.longer := by
  intro c hc
  simp only [endConstraints, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨LftVar.LC_endLifetime (h c' hc').1, LftVar.LC_endLifetime (h c' hc').2⟩

theorem LftEq.endLifetime (Γ : LftCtx) (α : Option LftVar) :
    LftEq Γ α (endLifetime Γ α) := by
  by_cases hd : LftDead Γ α
  · rw [BorrowCheck.BC.endLifetime, if_pos hd]
    exact ⟨.deadLe hd, .deadLe .empty⟩
  · rw [BorrowCheck.BC.endLifetime, if_neg hd]
    exact ⟨.refl rfl, .refl rfl⟩

theorem LftLe.endLifetime {Γ : LftCtx} {α β : Option LftVar}
    (h : LftLe Γ α β) :
    LftLe Γ (endLifetime Γ α) (endLifetime Γ β) :=
  .trans (LftEq.endLifetime Γ α).2 (.trans h (LftEq.endLifetime Γ β).1)

theorem LftDead.endLifetime {Γ : LftCtx} {α : Option LftVar}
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
    {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image (endLifetime Ξ),
      β ∈ LftSet.filterLe Γ' (endLifetime Ξ μ) (Α.image (endLifetime Ξ)) ∨
        LftDead Γ' β :=
  LftSet.filterLe_image hctx.lftLe (endLifetime_free_ne_bound Ξ)

theorem EndCtx.lftComp {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) {p : Variance} {α β : Option LftVar}
    (h : LftComp Γ p α β) :
    LftComp Γ' p (endLifetime Ξ α) (endLifetime Ξ β) := by
  cases p with
  | covariant => exact hctx.lftLe h
  | contravariant => exact hctx.lftLe h
  | invariant => exact ⟨hctx.lftLe h.1, hctx.lftLe h.2⟩

theorem endLftArgs_eq_map {Γ : LftCtx} {αs : List (Option LftVar)} :
    endLftArgs Γ αs = αs.map (endLifetime Γ) := rfl

theorem endLftArgs_valid {Γ : LftCtx} {αs : List (Option LftVar)} {A : List Nat}
    (hlc : ∀ α ∈ αs, LftVar.LC A α) :
    ∀ α ∈ endLftArgs Γ αs, LftValidOrBound Γ α A := by
  intro α hα
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
  exact endLifetime_valid Γ β (hlc β hβ)

theorem endLftArgs_eq_self {Γ : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftLiveOpt Γ α) : endLftArgs Γ αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      change endLifetime Γ α :: endLftArgs Γ αs = α :: αs
      rw [endLifetime_eq_self (h α (by simp)),
        ih (fun β hβ => h β (by simp [hβ]))]

/-- `endLftArgs_eq_self` for lifetimes that are not dead. -/
theorem endLftArgs_eq_self_of_not_dead {Γ : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, ¬LftDead Γ α) : endLftArgs Γ αs = αs := by
  rw [endLftArgs]
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left fun α hα => if_neg (h α hα)

/-- `endLftArgs_eq_self` for lifetimes that are valid or bound. -/
theorem endLftArgs_eq_self_of_validOrBound {Γ : LftCtx} {αs : List (Option LftVar)}
    {A : List Nat} (h : ∀ α ∈ αs, LftValidOrBound Γ α A) : endLftArgs Γ αs = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      change endLifetime Γ α :: endLftArgs Γ αs = α :: αs
      rw [endLifetime_eq_self_of_validOrBound (h α (by simp)),
        ih (fun β hβ => h β (by simp [hβ]))]

theorem EndCtx.kill {Γ Γ' Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ) (γ : Option LftVar) :
    EndCtx (Γ.kill γ) (Γ'.kill (endLifetime Ξ γ)) Ξ := by
  have hdead : ∀ {α}, LftDead (Γ.kill γ) α →
      LftDead (Γ'.kill (endLifetime Ξ γ)) (endLifetime Ξ α) := by
    intro α hd
    cases hd with
    | @mem α hnot =>
        by_cases hlive : LftLive Γ α
        · have hle := hctx.lftLe (LftLive.le_of_not_live_kill hlive hnot)
          rcases γ with _ | ⟨γ⟩ | b
          · exact (hnot hlive).elim
          · by_cases hγ : LftDead Ξ (some (.free γ))
            · rw [show endLifetime Ξ (some (.free γ)) = none from if_pos hγ] at hle ⊢
              exact LftDead.leDead .empty hle
            · rw [show endLifetime Ξ (some (.free γ)) = some (.free γ) from if_neg hγ] at hle ⊢
              exact .leDead (LftDead.killed Γ' (some γ)) (hle.kill_mono _)
          · exact (hnot hlive).elim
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
