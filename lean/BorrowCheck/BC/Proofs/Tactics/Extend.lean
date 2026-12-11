module

public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Tactics.LftDecide

@[expose] public section

/-!
# A computable `Γ ∪ {β⃗, C}`

`LftCtx.extend` (and `LftCtx.extendConstraints`, `LftCtx.addLives`) decide
deadness classically; the tactics rewrite them into `extendB`, which tests
deadness and outlives with `lftLeB`, so that the contexts of the steps on
existential lifetimes (Reorg-Unfold, Eval-Match-Adt, the forgettable premise of
Reorg-Forget-MutableBorrow) can be computed.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- `LftCtx.extendPre` with decidable membership. -/
def extendPreB (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) : LftCtx :=
  let live₁ := Γ.live ∪ βs.toFinset
  let added : Finset LftConstraint :=
    (C.filterMap (fun c =>
      match c.shorter, c.longer with
      | some γ, some γ' => some (⟨γ, γ'⟩ : LftConstraint)
      | _, _ => none)).toFinset.filter (fun c => c.shorter ∈ live₁ ∧ c.longer ∈ live₁)
  { live := live₁
    frozen := Γ.frozen
    constraints := Γ.constraints ∪ added
    frozenLive := by
      intro α hα
      exact Finset.mem_union_left _ (Γ.frozenLive hα)
    liveValid := by
      intro c hc
      rcases Finset.mem_union.mp hc with hc | hc
      · exact ⟨Finset.mem_union_left _ (Γ.liveValid c hc).1,
          Finset.mem_union_left _ (Γ.liveValid c hc).2⟩
      · exact (Finset.mem_filter.mp hc).2 }

/-- `LftCtx.extendKilled` with a computable test of deadness. -/
def extendKilledB (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    Finset Lifetime :=
  (extendPreB Γ βs C).live.filter (fun γ =>
    ∃ c ∈ C, c.shorter = some γ ∧ (c.longer.all fun α => decide (α ∉ (extendPreB Γ βs C).live)))

/-- `Γ ∪ {β⃗, C}`, computably. -/
def extendB (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) : LftCtx :=
  killSetB (extendPreB Γ βs C) (extendKilledB Γ βs C)

theorem extendPre_eq_extendPreB (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    Γ.extendPre βs C = extendPreB Γ βs C := by
  apply lftCtx_ext
  · rfl
  · rfl
  · ext c
    simp only [LftCtx.extendPre, extendPreB, Finset.mem_union, Finset.mem_filter,
      List.mem_toFinset, List.mem_filterMap]
    refine or_congr Iff.rfl (and_congr (exists_congr fun a => and_congr Iff.rfl ?_) Iff.rfl)
    obtain ⟨s, l⟩ := a
    cases s with
    | none => rfl
    | some x =>
      cases l with
      | none => rfl
      | some y => rfl

theorem extendKilled_eq_extendKilledB (Γ : LftCtx) (βs : List Lifetime)
    (C : List LftOptConstraint) :
    Γ.extendKilled βs C = extendKilledB Γ βs C := by
  ext γ
  rw [LftCtx.mem_extendKilled, extendPre_eq_extendPreB]
  simp only [extendKilledB, Finset.mem_filter]
  refine and_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl (and_congr Iff.rfl ?_))
  rw [lftDead_iff]
  cases c.longer with
  | none => simp
  | some α => simp

theorem extend_eq_extendB (Γ : LftCtx) (βs : List Lifetime) (C : List LftOptConstraint) :
    Γ.extend βs C = extendB Γ βs C := by
  rw [LftCtx.extend_eq_killSet, killSet_eq_killSetB, extendKilled_eq_extendKilledB,
    extendPre_eq_extendPreB]
  rfl

/-- `Γ ∪ {β⃗, C}` depends on the constraints `C` through their elements only. -/
theorem extendB_congr {Γ : LftCtx} {βs : List Lifetime} {C C' : List LftOptConstraint}
    (h : ∀ c, c ∈ C ↔ c ∈ C') : extendB Γ βs C = extendB Γ βs C' := by
  have hpre : extendPreB Γ βs C = extendPreB Γ βs C' := by
    apply lftCtx_ext
    · rfl
    · rfl
    · ext c
      simp only [extendPreB, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
        List.mem_filterMap, h]
  have hk : extendKilledB Γ βs C = extendKilledB Γ βs C' := by
    ext γ
    simp only [extendKilledB, Finset.mem_filter, hpre, h]
  simp only [extendB, hpre, hk]

/-- `Γ ∪ C` for the image of the elements of a list: computably. -/
theorem extendConstraints_image_toFinset {α : Type} [DecidableEq α] (Γ : LftCtx)
    (l : List α) (f : α → LftConstraint) :
    Γ.extendConstraints ((l.toFinset).image f) =
      extendB Γ [] ((l.map f).map fun c => (⟨some c.shorter, some c.longer⟩ : LftOptConstraint)) := by
  rw [LftCtx.extendConstraints, extend_eq_extendB]
  apply extendB_congr
  intro c
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_image, List.mem_toFinset]

/-- `Γ ∪ {β⃗}`: computably. -/
theorem addLives_eq_extendB (Γ : LftCtx) (βs : List Lifetime) :
    Γ.addLives βs = extendB Γ βs [] := extend_eq_extendB Γ βs []

end BorrowCheck.BC.Tactics

end
