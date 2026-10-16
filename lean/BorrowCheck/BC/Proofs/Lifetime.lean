module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.BC.Proofs.LftVar

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

@[ext] theorem LftCtx.ext {Γ Γ' : LftCtx}
    (hlive : Γ.live = Γ'.live) (hfrozen : Γ.frozen = Γ'.frozen)
    (hconstraints : Γ.constraints = Γ'.constraints) : Γ = Γ' := by
  cases Γ
  cases Γ'
  cases hlive
  cases hfrozen
  cases hconstraints
  rfl

@[simp] theorem LftCtx.mem_constraints_frozenOnly {Γ : LftCtx} {c : LftConstraint} :
    c ∈ Γ.frozenOnly.constraints ↔
      c.shorter ∈ Γ.frozen ∧ c.longer ∈ Γ.frozen ∧
        LftLe Γ (some c.shorter) (some c.longer) := by
  simp only [LftCtx.frozenOnly, Finset.mem_filter,
    LftConstraint.mem_endpointPairs, and_assoc]

theorem LftDead.not_live {Γ : LftCtx} {α : Lifetime}
    (hdead : LftDead Γ (some α)) : ¬ LftLive Γ α := by
  cases hdead with
  | mem hnot => exact hnot

@[simp] theorem LftDead.some_iff {Γ : LftCtx} {α : Lifetime} :
    LftDead Γ (some α) ↔ ¬ LftLive Γ α :=
  ⟨LftDead.not_live, LftDead.mem⟩

theorem LftDead.iff_not_liveNonempty {Γ : LftCtx}
    {α : Option Lifetime} :
    LftDead Γ α ↔ ¬ LftLiveNonempty Γ α := by
  cases α with
  | none => simp [LftDead.empty, LftLiveNonempty]
  | some α => exact LftDead.some_iff

theorem LftLiveOpt.iff_none_or_liveNonempty {Γ : LftCtx}
    {α : Option LftVar} :
    LftLiveOpt Γ α ↔ α = none ∨ LftLiveNonempty Γ α := by
  rcases α with _ | ⟨α⟩ | b
  · simp [LftLiveOpt]
  · simp [LftLiveOpt, LftLiveNonempty]
  · simp [LftLiveOpt, LftLiveNonempty]

theorem LftLiveNonempty.iff_exists {Γ : LftCtx} {a : Option LftVar} :
    LftLiveNonempty Γ a ↔ ∃ α, a = some (.free α) ∧ LftLive Γ α := by
  rcases a with _ | ⟨α⟩ | b
  · simp [LftLiveNonempty]
  · simp [LftLiveNonempty]
  · simp [LftLiveNonempty]

theorem LftLiveNonempty.not_dead {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : ¬ LftDead Γ α := by
  intro hd
  cases hd with
  | mem hn => exact hn h
  | empty => exact h

theorem LftLiveNonempty.valid {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : LftLiveOpt Γ α :=
  LftLiveOpt.iff_none_or_liveNonempty.mpr (Or.inr h)

/-- A valid nonempty lifetime is live. -/
theorem LftLiveOpt.liveNonempty {Γ : LftCtx} {α : LftVar}
    (h : LftLiveOpt Γ (some α)) : LftLiveNonempty Γ (some α) := by
  rcases α with α | b
  · exact h
  · exact h.elim

/-- A lifetime which is valid and not dead is live. -/
theorem LftLiveOpt.liveNonempty_of_not_dead {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveOpt Γ α) (hd : ¬ LftDead Γ α) : LftLiveNonempty Γ α := by
  rcases α with _ | α
  · exact (hd .empty).elim
  · exact h.liveNonempty

/-- A live lifetime is not bound. -/
theorem LftLiveNonempty.ne_bound {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) (b : BoundLft) : α ≠ some (.bound b) := by
  rintro rfl
  exact h

/-- A lifetime which is not bound and not live is dead. -/
theorem LftDead.of_not_liveNonempty {Γ : LftCtx} {α : Option LftVar}
    (hb : ∀ b, α ≠ some (.bound b)) (h : ¬ LftLiveNonempty Γ α) : LftDead Γ α := by
  rcases α with _ | ⟨α⟩ | b
  · exact .empty
  · exact .mem h
  · exact (hb b rfl).elim

theorem LftLiveNonempty.of_not_dead {Γ : LftCtx} {α : Option Lifetime}
    (h : ¬ LftDead Γ α) : LftLiveNonempty Γ α := by
  by_contra hn
  exact h (LftDead.iff_not_liveNonempty.mpr hn)

/-- A derivable ordering carries a nonempty live source to a nonempty live
    target, by intrinsic stored-constraint closure. -/
theorem LftLe.live_right {Γ : LftCtx} {a b : Option LftVar}
    (h : LftLe Γ a b) :
    ∀ α, a = some (.free α) → LftLive Γ α →
      ∃ β, b = some (.free β) ∧ LftLive Γ β := by
  induction h with
  | refl heq =>
      intro α hα hlive
      subst heq
      exact ⟨α, hα, hlive⟩
  | assum hc =>
      intro α hα hlive
      exact ⟨_, rfl, (Γ.liveValid _ hc).2⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      intro α hα hlive
      obtain ⟨β, hβ, hlβ⟩ := ih₁ α hα hlive
      exact ih₂ β hβ hlβ
  | deadLe hd =>
      intro α hα hlive
      subst hα
      cases hd with
      | mem hn => exact (hn hlive).elim

/-- Liveness is upward closed along derivable orderings. -/
theorem LftLiveNonempty.of_le {Γ : LftCtx} {a b : Option LftVar}
    (hlive : LftLiveNonempty Γ a) (h : LftLe Γ a b) : LftLiveNonempty Γ b := by
  obtain ⟨α, rfl, hα⟩ := LftLiveNonempty.iff_exists.mp hlive
  obtain ⟨β, rfl, hβ⟩ := h.live_right α rfl hα
  exact hβ

theorem LftLe.live {Γ : LftCtx} {α β : Lifetime}
    (h : LftLe Γ (some α) (some β)) (hα : LftLive Γ α) : LftLive Γ β := by
  obtain ⟨γ, hγ, hlive⟩ := h.live_right α rfl hα
  cases hγ
  exact hlive

theorem LftLe.not_le_none {Γ : LftCtx} {α : Lifetime}
    (hlive : LftLive Γ α) (hle : LftLe Γ (some α) none) : False := by
  obtain ⟨β, hβ, _⟩ := hle.live_right α rfl hlive
  cases hβ

/-- A nonempty live lifetime is not below `∅`. -/
theorem LftLiveNonempty.not_le_none {Γ : LftCtx} {a : Option LftVar}
    (hlive : LftLiveNonempty Γ a) (hle : LftLe Γ a none) : False :=
  LftLiveNonempty.of_le hlive hle

/-- A nonempty live lifetime is not below a bound lifetime. -/
theorem LftLiveNonempty.not_le_bound {Γ : LftCtx} {a : Option LftVar}
    {b : BoundLft} (hlive : LftLiveNonempty Γ a)
    (hle : LftLe Γ a (some (.bound b))) : False :=
  LftLiveNonempty.of_le hlive hle

@[simp] theorem LftLive.kill_some_iff {Γ : LftCtx} {α β : Lifetime} :
    LftLive (Γ.kill (some α)) β ↔
      LftLive Γ β ∧ ¬ LftLe Γ (some β) (some α) := by
  simp [LftLive, LftCtx.kill, LftCtx.killSet]

@[simp] theorem LftCtx.mem_frozen_kill_some {Γ : LftCtx} {α β : Lifetime} :
    β ∈ (Γ.kill (some α)).frozen ↔
      β ∈ Γ.frozen ∧ ¬ LftLe Γ (some β) (some α) := by
  simp [LftCtx.kill, LftCtx.killSet]

theorem LftDead.killed (Γ : LftCtx) (α : Option Lifetime) :
    LftDead (Γ.kill α) α := by
  cases α with
  | none => exact .empty
  | some α =>
      exact .mem (fun h => (LftLive.kill_some_iff.mp h).2 (.refl rfl))

/-- After killing `α`, a lifetime below `α` that is not bound is dead. -/
theorem LftDead.of_le_kill {Γ : LftCtx} {α β : Option LftVar}
    (hβ : ∀ b, β ≠ some (.bound b)) (h : LftLe (Γ.kill α) β α) :
    LftDead (Γ.kill α) β := by
  refine LftDead.of_not_liveNonempty hβ (fun hl => ?_)
  have hα := LftLiveNonempty.of_le hl h
  rcases α with _ | ⟨α⟩ | b
  · exact hα
  · exact (LftLive.kill_some_iff.mp hα).2 (.refl rfl)
  · exact hα

theorem LftLive.le_of_not_live_kill {Γ : LftCtx} {α : Lifetime}
    {β : Option LftVar} (hlive : LftLive Γ α)
    (hnot : ¬ LftLive (Γ.kill β) α) : LftLe Γ (some α) β := by
  rcases β with _ | ⟨β⟩ | b
  · exact (hnot hlive).elim
  · exact Classical.byContradiction
      (fun hle => hnot (LftLive.kill_some_iff.mpr ⟨hlive, hle⟩))
  · exact (hnot hlive).elim

theorem LftCtx.kill_eq_of_dead {Γ : LftCtx} {α : Option LftVar}
    (hdead : LftDead Γ α) : Γ.kill α = Γ := by
  cases hdead with
  | empty => rfl
  | @mem α hα =>
      have hdead : LftDead Γ (some (.free α)) := .mem hα
      apply LftCtx.ext
      · ext β
        change LftLive (Γ.kill (some α)) β ↔ LftLive Γ β
        rw [LftLive.kill_some_iff]
        exact ⟨And.left, fun hβ =>
          ⟨hβ, fun hle => (LftDead.leDead hdead hle).not_live hβ⟩⟩
      · ext β
        rw [LftCtx.mem_frozen_kill_some]
        exact ⟨And.left, fun hβ =>
          ⟨hβ, fun hle => (LftDead.leDead hdead hle).not_live (Γ.frozenLive hβ)⟩⟩
      · ext c
        change c ∈ Γ.constraints.filter _ ↔ c ∈ Γ.constraints
        rw [Finset.mem_filter]
        constructor
        · exact And.left
        · intro hc
          refine ⟨hc, ?_⟩
          rintro ⟨γ, hγ, hle⟩
          have heq : γ = α := Finset.mem_singleton.mp hγ
          subst γ
          rcases hle with hshort | hlong
          · exact (LftDead.leDead hdead hshort).not_live (Γ.liveValid c hc).1
          · exact (LftDead.leDead hdead hlong).not_live (Γ.liveValid c hc).2

theorem LftDead.killSet_mem (Γ : LftCtx) {Alpha : Finset Lifetime}
    {α : Lifetime} (hα : α ∈ Alpha) : LftDead (Γ.killSet Alpha) (some α) :=
  .mem (fun hlive => (Finset.mem_filter.mp hlive).2 ⟨α, hα, .refl rfl⟩)

theorem LftDead.killSet_mono {Γ : LftCtx} {a : Option LftVar}
    (Alpha : Finset Lifetime) (h : LftDead Γ a) :
    LftDead (Γ.killSet Alpha) a := by
  cases h with
  | mem hnot => exact .mem (fun hlive => hnot (Finset.mem_filter.mp hlive).1)
  | empty => exact .empty

/-- A removed edge has a killed source; otherwise it remains stored. -/
theorem LftLe.killSet_mono {Γ : LftCtx} {a b : Option LftVar}
    (Alpha : Finset Lifetime) (h : LftLe Γ a b) :
    LftLe (Γ.killSet Alpha) a b := by
  induction h with
  | refl heq => exact .refl heq
  | @assum α β hc =>
      by_cases hd : LftDead (Γ.killSet Alpha) (some α)
      · exact .deadLe hd
      · refine .assum (Finset.mem_filter.mpr ⟨hc, ?_⟩)
        rintro ⟨γ, hγ, hpre⟩
        apply hd
        apply LftDead.mem
        intro hlive
        apply (Finset.mem_filter.mp hlive).2
        refine ⟨γ, hγ, ?_⟩
        rcases hpre with hshort | hlong
        · exact hshort
        · exact .trans (.assum hc) hlong
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hd.killSet_mono Alpha)

/-- On a surviving source, every target-context path lifts to the source
    context; filtered constraints contribute only original edges. -/
theorem LftLe.killSet_live_inv {Γ : LftCtx} {Alpha : Finset Lifetime}
    {a b : Option LftVar} (h : LftLe (Γ.killSet Alpha) a b) :
    LftLiveNonempty (Γ.killSet Alpha) a → LftLe Γ a b := by
  induction h with
  | refl heq =>
      intro hlive
      exact .refl heq
  | assum hc =>
      intro hlive
      exact .assum (Finset.mem_filter.mp hc).1
  | @trans a b c h₁ h₂ ih₁ ih₂ =>
      intro hlive
      exact .trans (ih₁ hlive) (ih₂ (hlive.of_le h₁))
  | deadLe hd =>
      intro hlive
      exact (hlive.not_dead hd).elim

theorem LftLe.eq_of_no_outgoing {Γ : LftCtx} {α : Lifetime}
    (hlive : LftLive Γ α)
    (hout : ∀ c ∈ Γ.constraints, c.shorter ≠ α)
    {a b : Option LftVar} (h : LftLe Γ a b) (ha : a = some (.free α)) :
    b = some (.free α) := by
  induction h with
  | refl heq => exact heq ▸ ha
  | assum hc =>
      cases ha
      exact (hout _ hc rfl).elim
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ ha)
  | deadLe hdead =>
      cases ha
      exact (hdead.not_live hlive).elim

/-! ### `filter_{Γ,μ}(Α)` -/

theorem LftSet.mem_filterLe {Γ : LftCtx} {μ β : Option LftVar} {Α : LftSet} :
    β ∈ LftSet.filterLe Γ μ Α ↔
      LftLiveNonempty Γ β ∧ LftLe Γ β μ ∧ ∃ γ ∈ Α, LftLe Γ β γ := by
  cases μ with
  | none =>
      simp only [LftSet.filterLe, Finset.notMem_empty, false_iff, not_and]
      intro hlive hle
      exact (hlive.not_le_none hle).elim
  | some μ =>
      simp only [LftSet.filterLe, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨γ, ⟨hl, hle, δ, hδ, hγδ⟩, rfl⟩
        exact ⟨hl, hle, some δ, hδ, hγδ⟩
      · rintro ⟨hl, hle, γ, hγ, hβγ⟩
        obtain ⟨b, rfl, hb⟩ := LftLiveNonempty.iff_exists.mp hl
        obtain ⟨δ, rfl, _⟩ := hβγ.live_right b rfl hb
        exact ⟨b, ⟨hb, hle, .free δ, hγ, hβγ⟩, rfl⟩

@[simp] theorem LftSet.filterLe_empty {Γ : LftCtx} {μ : Option LftVar} :
    LftSet.filterLe Γ μ ∅ = ∅ := by
  ext β
  simp [LftSet.mem_filterLe]

/-- Every member of the filter is below `μ`. -/
theorem LftSet.le_of_mem_filterLe {Γ : LftCtx} {μ β : Option LftVar} {Α : LftSet}
    (h : β ∈ LftSet.filterLe Γ μ Α) : LftLe Γ β μ :=
  (LftSet.mem_filterLe.mp h).2.1

/-- Below a dead lifetime, every member of the filter is dead. -/
theorem LftSet.dead_of_mem_filterLe {Γ : LftCtx} {μ β : Option LftVar} {Α : LftSet}
    (hd : LftDead Γ μ) (h : β ∈ LftSet.filterLe Γ μ Α) : LftDead Γ β :=
  hd.leDead (LftSet.le_of_mem_filterLe h)

/-- The filter is monotone in `Α`. -/
theorem LftSet.filterLe_mono {Γ : LftCtx} {μ : Option LftVar} {Α Α' : LftSet}
    (h : Α ⊆ Α') : LftSet.filterLe Γ μ Α ⊆ LftSet.filterLe Γ μ Α' := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  exact LftSet.mem_filterLe.mpr ⟨hv, hle, γ, h hγ, hβγ⟩

/-- Retargeting `Α` (every member kept or dead) retargets the filter. -/
theorem LftSet.filterLe_change {Γ : LftCtx} {μ : Option LftVar} {Α Α' : LftSet}
    (h : ∀ β ∈ Α, β ∈ Α' ∨ LftDead Γ β) :
    ∀ β ∈ LftSet.filterLe Γ μ Α, β ∈ LftSet.filterLe Γ μ Α' ∨ LftDead Γ β := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hmem | hdead
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hmem, hβγ⟩)
  · exact Or.inr (hdead.leDead hβγ)

/-- Relaxing `Α` upwards relaxes the filter: the members are kept. -/
theorem LftSet.filterLe_relax {Γ : LftCtx} {μ : Option LftVar} {Α Α' : LftSet}
    (h : ∀ β ∈ Α, ∃ β' ∈ Α', LftLe Γ β β') :
    ∀ β ∈ LftSet.filterLe Γ μ Α, ∃ β' ∈ LftSet.filterLe Γ μ Α', LftLe Γ β β' := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := LftSet.mem_filterLe.mp hβ
  obtain ⟨γ', hγ', hγγ'⟩ := h γ hγ
  exact ⟨β, LftSet.mem_filterLe.mpr ⟨hv, hle, γ', hγ', .trans hβγ hγγ'⟩, .refl rfl⟩

/-- A lifetime map preserving outlives maps the filter into the filter of the
    image, up to lifetimes that are not valid in the target context. -/
theorem LftSet.filterLe_image {Γ Γ' : LftCtx} {f : Option LftVar → Option LftVar}
    (hf : ∀ {α β : Option LftVar}, LftLe Γ α β → LftLe Γ' (f α) (f β))
    (hfree : ∀ (γ : Lifetime) (b : BoundLft), f (some (.free γ)) ≠ some (.bound b))
    {μ : Option LftVar} {Α : LftSet} :
    ∀ β ∈ (LftSet.filterLe Γ μ Α).image f,
      β ∈ LftSet.filterLe Γ' (f μ) (Α.image f) ∨ LftDead Γ' β := by
  intro β hβ
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hβ
  obtain ⟨hγl, hle, δ, hδ, hγδ⟩ := LftSet.mem_filterLe.mp hγ
  by_cases hv : LftLiveNonempty Γ' (f γ)
  · exact Or.inl (LftSet.mem_filterLe.mpr ⟨hv, hf hle, f δ,
      Finset.mem_image_of_mem _ hδ, hf hγδ⟩)
  · obtain ⟨γ', rfl, _⟩ := LftLiveNonempty.iff_exists.mp hγl
    exact Or.inr (LftDead.of_not_liveNonempty (hfree γ') hv)

/-! ### `valid_Γ(Α)` -/

theorem LftSet.mem_validIn {Γ : LftCtx} {Α : LftSet} {β : Option LftVar} :
    β ∈ LftSet.validIn Γ Α ↔ β ∈ Α ∧ LftLiveOpt Γ β := by
  unfold LftSet.validIn
  exact Finset.mem_filter

theorem LftSet.validIn_subset {Γ : LftCtx} {Α : LftSet} : LftSet.validIn Γ Α ⊆ Α :=
  fun _ h => (LftSet.mem_validIn.mp h).1

/-- Every member of `valid_Γ(Α)` is valid in `Γ`. -/
theorem LftSet.liveOpt_of_mem_validIn {Γ : LftCtx} {Α : LftSet} {β : Option LftVar}
    (h : β ∈ LftSet.validIn Γ Α) : LftLiveOpt Γ β :=
  (LftSet.mem_validIn.mp h).2

/-- A set whose members are all valid is its own valid part. -/
theorem LftSet.validIn_eq_self {Γ : LftCtx} {Α : LftSet}
    (h : ∀ γ ∈ Α, LftLiveOpt Γ γ) : LftSet.validIn Γ Α = Α := by
  unfold LftSet.validIn
  exact Finset.filter_true_of_mem h


theorem LftLiveNonempty.liveOpt {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : LftLiveOpt Γ α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact h
  · exact h.elim

end BorrowCheck.BC

end
