module

public import BorrowCheck.BC.Lifetime
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
public import BorrowCheck.BC.Reorganization

@[expose] public section

/-!
# Deciding lifetime constraints

`Γ ⊢ α? ≤ β?` (`LftLe`) is defined by rules, and `kill(Γ, Α)`
(`LftCtx.killSet`) filters with it classically. On a concrete context both are
computable: `β ≤ α` holds iff `β` is dead or `α` is reachable from `β` through the
constraints of `Γ`. This file defines the reachability closure (`reach`), proves
the characterization (`lftLe_iff_lftLeB`) and a computable version of
`kill(Γ, Α)` (`killSet_eq_killSetB`), so that the kernel can decide them.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- One step of the reachability closure: add the longer end of every
    constraint whose shorter end is in `S`. -/
def reachStep (cs : Finset LftConstraint) (S : Finset Lifetime) : Finset Lifetime :=
  S ∪ (cs.filter (fun c => c.shorter ∈ S)).image LftConstraint.longer

def reachIter (cs : Finset LftConstraint) : Nat → Finset Lifetime → Finset Lifetime
  | 0, S => S
  | n + 1, S => reachIter cs n (reachStep cs S)

/-- The lifetimes reachable from `β` through the constraints `cs`. -/
def reach (cs : Finset LftConstraint) (β : Lifetime) : Finset Lifetime :=
  reachIter cs (cs.card + 1) {β}

/-- The constraint relation of a set of constraints. -/
def ConstraintRel (cs : Finset LftConstraint) (a b : Lifetime) : Prop :=
  (⟨a, b⟩ : LftConstraint) ∈ cs

theorem subset_reachStep (cs : Finset LftConstraint) (S : Finset Lifetime) :
    S ⊆ reachStep cs S :=
  Finset.subset_union_left

theorem subset_reachIter (cs : Finset LftConstraint) :
    ∀ n S, S ⊆ reachIter cs n S := by
  intro n
  induction n with
  | zero => intro S; exact Finset.Subset.refl S
  | succ n ih =>
    intro S
    exact (subset_reachStep cs S).trans (ih _)

theorem reachIter_succ (cs : Finset LftConstraint) :
    ∀ n S, reachIter cs (n + 1) S = reachStep cs (reachIter cs n S) := by
  intro n
  induction n with
  | zero => intro S; rfl
  | succ n ih =>
    intro S
    show reachIter cs (n + 1) (reachStep cs S) = _
    rw [ih]
    rfl

/-- Every element of the closure is reachable from an element of the seed. -/
theorem reachIter_sound (cs : Finset LftConstraint) :
    ∀ n S x, x ∈ reachIter cs n S →
      ∃ s ∈ S, Relation.ReflTransGen (ConstraintRel cs) s x := by
  intro n
  induction n with
  | zero =>
    intro S x hx
    exact ⟨x, hx, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    intro S x hx
    obtain ⟨y, hy, hyx⟩ := ih _ x hx
    rcases Finset.mem_union.mp hy with hy | hy
    · exact ⟨y, hy, hyx⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
      have hc' := Finset.mem_filter.mp hc
      refine ⟨c.shorter, hc'.2, Relation.ReflTransGen.head ?_ hyx⟩
      show (⟨c.shorter, c.longer⟩ : LftConstraint) ∈ cs
      exact hc'.1

/-- The seed and the longer ends of the constraints bound the closure. -/
theorem reachIter_subset (cs : Finset LftConstraint) :
    ∀ n S, reachIter cs n S ⊆ S ∪ cs.image LftConstraint.longer := by
  intro n
  induction n with
  | zero => intro S; exact Finset.subset_union_left
  | succ n ih =>
    intro S x hx
    have := ih (reachStep cs S) hx
    rcases Finset.mem_union.mp this with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, rfl⟩)
    · exact Finset.mem_union_right _ h

theorem reachStep_mono (cs : Finset LftConstraint) {S T : Finset Lifetime} (h : S ⊆ T) :
    reachStep cs S ⊆ reachStep cs T := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_left _ (h hx)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    have hc' := Finset.mem_filter.mp hc
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc'.1, h hc'.2⟩, rfl⟩)

/-- Once a step adds nothing, the closure is a fixpoint. -/
theorem reachIter_fix (cs : Finset LftConstraint) :
    ∀ m n S, reachIter cs (n + 1) S = reachIter cs n S →
      reachIter cs (n + m) S = reachIter cs n S := by
  intro m
  induction m with
  | zero => intro n S _; rfl
  | succ m ih =>
    intro n S h
    rw [show n + (m + 1) = (n + m) + 1 by omega, reachIter_succ, ih n S h,
      ← reachIter_succ, h]

/-- The closure is reached after `card(cs) + 1` steps. -/
theorem reachIter_stable (cs : Finset LftConstraint) (β : Lifetime) :
    ∀ k, reachIter cs k {β} ⊆ reach cs β := by
  -- the closure grows strictly until it is a fixpoint, and it is bounded by
  -- `{β} ∪ longer(cs)`, of size at most `card(cs) + 1`
  have hbound : ∀ n, (reachIter cs n {β}).card ≤ cs.card + 1 := by
    intro n
    calc (reachIter cs n {β}).card
        ≤ ({β} ∪ cs.image LftConstraint.longer).card :=
          Finset.card_le_card (reachIter_subset cs n {β})
      _ ≤ ({β} : Finset Lifetime).card + (cs.image LftConstraint.longer).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + cs.card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_image_le 1
      _ = cs.card + 1 := by omega
  -- either a fixpoint is reached before `n`, or the size is at least `n + 1`
  have hgrow : ∀ n, (∃ j < n, reachIter cs (j + 1) {β} = reachIter cs j {β}) ∨
      n + 1 ≤ (reachIter cs n {β}).card := by
    intro n
    induction n with
    | zero => right; simp [reachIter]
    | succ n ih =>
      rcases ih with ⟨j, hj, hfix⟩ | hcard
      · left; exact ⟨j, by omega, hfix⟩
      · by_cases hfix : reachIter cs (n + 1) {β} = reachIter cs n {β}
        · left; exact ⟨n, by omega, hfix⟩
        · right
          have hsub : reachIter cs n {β} ⊆ reachIter cs (n + 1) {β} := by
            rw [reachIter_succ]
            exact subset_reachStep cs _
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun h => hfix h.symm⟩)
          omega
  have hfixpoint : ∃ j ≤ cs.card + 1, reachIter cs (j + 1) {β} = reachIter cs j {β} := by
    rcases hgrow (cs.card + 2) with ⟨j, hj, hfix⟩ | hcard
    · exact ⟨j, by omega, hfix⟩
    · have := hbound (cs.card + 2)
      omega
  obtain ⟨j, hj, hfix⟩ := hfixpoint
  have hreach : reach cs β = reachIter cs j {β} := by
    unfold reach
    rw [show cs.card + 1 = j + (cs.card + 1 - j) by omega]
    exact reachIter_fix cs _ j {β} hfix
  intro k
  rw [hreach]
  by_cases hk : k ≤ j
  · -- the closure only grows
    have : ∀ m, reachIter cs k {β} ⊆ reachIter cs (k + m) {β} := by
      intro m
      induction m with
      | zero => exact Finset.Subset.refl _
      | succ m ih =>
        rw [show k + (m + 1) = (k + m) + 1 by omega, reachIter_succ]
        exact ih.trans (subset_reachStep cs _)
    have h := this (j - k)
    rwa [show k + (j - k) = j by omega] at h
  · rw [show k = j + (k - j) by omega, reachIter_fix cs _ j {β} hfix]

/-- Everything reachable from `β` is in `reach cs β`. -/
theorem reach_complete (cs : Finset LftConstraint) (β : Lifetime) :
    ∀ x, Relation.ReflTransGen (ConstraintRel cs) β x → x ∈ reach cs β := by
  -- reachable in `k` steps ⇒ in the `k`-th iterate
  have hk : ∀ x, Relation.ReflTransGen (ConstraintRel cs) β x →
      ∃ k, x ∈ reachIter cs k {β} := by
    intro x h
    induction h with
    | refl => exact ⟨0, Finset.mem_singleton_self β⟩
    | tail _ hyz ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [reachIter_succ]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hyz, hk⟩, rfl⟩)
  intro x h
  obtain ⟨k, hx⟩ := hk x h
  exact reachIter_stable cs β k hx

theorem reach_sound (cs : Finset LftConstraint) (β x : Lifetime) (h : x ∈ reach cs β) :
    Relation.ReflTransGen (ConstraintRel cs) β x := by
  obtain ⟨s, hs, hsx⟩ := reachIter_sound cs _ {β} x h
  rw [Finset.mem_singleton.mp hs] at hsx
  exact hsx

/-! ### Characterization of `LftLe` -/

theorem lftLe_of_reflTransGen {Γ : LftCtx} {β α : Lifetime}
    (h : Relation.ReflTransGen (ConstraintRel Γ.constraints) β α) :
    LftLe Γ (some β) (some α) := by
  induction h with
  | refl => exact LftLe.refl
  | tail _ hyz ih => exact LftLe.trans ih (LftLe.assum hyz)

theorem live_of_reflTransGen {Γ : LftCtx} {β α : Lifetime} (hβ : β ∈ Γ.live)
    (h : Relation.ReflTransGen (ConstraintRel Γ.constraints) β α) : α ∈ Γ.live := by
  induction h with
  | refl => exact hβ
  | tail _ hyz _ => exact (Γ.liveValid _ hyz).2

theorem reflTransGen_of_lftLe {Γ : LftCtx} :
    ∀ {x y : Option Lifetime}, LftLe Γ x y →
      ∀ b, x = some b → b ∈ Γ.live →
        ∃ a, y = some a ∧ Relation.ReflTransGen (ConstraintRel Γ.constraints) b a := by
  intro x y h
  induction h with
  | refl =>
    intro b hx _
    exact ⟨b, hx, Relation.ReflTransGen.refl⟩
  | @assum α β hc =>
    intro b hx _
    have : α = b := Option.some.inj hx
    subst this
    exact ⟨β, rfl, Relation.ReflTransGen.single hc⟩
  | trans _ _ ih₁ ih₂ =>
    intro b hx hb
    obtain ⟨c, hc, hbc⟩ := ih₁ b hx hb
    obtain ⟨a, ha, hca⟩ := ih₂ c hc (live_of_reflTransGen hb hbc)
    exact ⟨a, ha, hbc.trans hca⟩
  | deadLe hdead =>
    intro b hx hb
    subst hx
    cases hdead with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hn =>
        cases hdeq
        exact absurd hb hn

open Classical in
/-- The computable counterpart of `Γ ⊢ α? ≤ β?`. -/
def lftLeB (Γ : LftCtx) : Option Lifetime → Option Lifetime → Bool
  | none, _ => true
  | some β, none => decide (β ∉ Γ.live)
  | some β, some α => decide (β ∉ Γ.live) || decide (α ∈ reach Γ.constraints β)

theorem lftLe_iff_lftLeB (Γ : LftCtx) (x y : Option Lifetime) :
    LftLe Γ x y ↔ lftLeB Γ x y = true := by
  constructor
  · intro h
    match x, y, h with
    | none, _, _ => rfl
    | some β, none, h =>
      simp only [lftLeB, decide_eq_true_eq]
      intro hβ
      obtain ⟨a, ha, _⟩ := reflTransGen_of_lftLe h β rfl hβ
      exact absurd ha (by simp)
    | some β, some α, h =>
      simp only [lftLeB, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hβ : β ∈ Γ.live
      · right
        obtain ⟨a, ha, hba⟩ := reflTransGen_of_lftLe h β rfl hβ
        rw [← Option.some.inj ha] at hba
        exact reach_complete _ _ _ hba
      · left; exact hβ
  · intro h
    match x, y, h with
    | none, _, _ => exact LftLe.deadLe (LftDead.emptyDead rfl)
    | some β, none, h =>
      simp only [lftLeB, decide_eq_true_eq] at h
      exact LftLe.deadLe (LftDead.dead rfl h)
    | some β, some α, h =>
      simp only [lftLeB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact LftLe.deadLe (LftDead.dead rfl h)
      · exact lftLe_of_reflTransGen (reach_sound _ _ _ h)

theorem lftDead_iff (Γ : LftCtx) (x : Option Lifetime) :
    LftDead Γ x ↔ (match x with | none => True | some α => α ∉ Γ.live) := by
  constructor
  · intro h
    cases h with
    | dead hα hn =>
        subst hα
        exact hn
    | emptyDead hα =>
        subst hα
        trivial
  · intro h
    match x, h with
    | none, _ => exact (LftDead.emptyDead rfl)
    | some α, h => exact LftDead.dead rfl h

/-! ### A computable `kill(Γ, Α)` -/

theorem lftCtx_ext {Γ Γ' : LftCtx} (hlive : Γ.live = Γ'.live) (hfrozen : Γ.frozen = Γ'.frozen)
    (hcs : Γ.constraints = Γ'.constraints) : Γ = Γ' := by
  cases Γ
  cases Γ'
  simp only at hlive hfrozen hcs
  subst hlive hfrozen hcs
  rfl

/-- `kill(Γ, Α)` with the computable test `lftLeB`. -/
def killSetB (Γ : LftCtx) (Alpha : Finset Lifetime) : LftCtx :=
  { live := Γ.live.filter (fun β => ¬ ∃ α ∈ Alpha, lftLeB Γ (some β) (some α) = true)
    frozen := Γ.frozen.filter (fun β => ¬ ∃ α ∈ Alpha, lftLeB Γ (some β) (some α) = true)
    constraints := Γ.constraints.filter (fun c => ¬ ∃ γ ∈ Alpha,
      lftLeB Γ (some c.shorter) (some γ) = true ∨ lftLeB Γ (some c.longer) (some γ) = true)
    frozenLive := by
      intro β hβ
      rw [Finset.mem_filter] at hβ ⊢
      exact ⟨Γ.frozenLive hβ.1, hβ.2⟩
    liveValid := by
      intro c hc
      rw [Finset.mem_filter] at hc
      have hv := Γ.liveValid c hc.1
      refine ⟨Finset.mem_filter.mpr ⟨hv.1, ?_⟩, Finset.mem_filter.mpr ⟨hv.2, ?_⟩⟩
      · rintro ⟨γ, hγ, h⟩
        exact hc.2 ⟨γ, hγ, Or.inl h⟩
      · rintro ⟨γ, hγ, h⟩
        exact hc.2 ⟨γ, hγ, Or.inr h⟩ }

theorem killSet_eq_killSetB (Γ : LftCtx) (Alpha : Finset Lifetime) :
    Γ.kill Alpha = killSetB Γ Alpha := by
  apply lftCtx_ext
  · ext β
    simp only [LftCtx.kill, killSetB, Finset.mem_filter, lftLe_iff_lftLeB]
  · ext β
    simp only [LftCtx.kill, killSetB, Finset.mem_filter, lftLe_iff_lftLeB]
  · ext c
    simp only [LftCtx.kill, killSetB, Finset.mem_filter, lftLe_iff_lftLeB]

/-! ### Lifetime contexts given by lists -/

/-- The lifetime context with the given live and frozen lifetimes and
    constraints: the normal form of the lifetime contexts in the tactics. -/
def LftCtx.ofLists (live frozen : List Lifetime) (cs : List LftConstraint)
    (hfrozen : ∀ α ∈ frozen, α ∈ live)
    (hcs : ∀ c ∈ cs, c.shorter ∈ live ∧ c.longer ∈ live) : LftCtx :=
  { live := live.toFinset
    frozen := frozen.toFinset
    constraints := cs.toFinset
    frozenLive := by
      intro α h
      rw [List.mem_toFinset] at h ⊢
      exact hfrozen α h
    liveValid := by
      intro c h
      rw [List.mem_toFinset] at h
      rw [List.mem_toFinset, List.mem_toFinset]
      exact hcs c h }

theorem lftCtx_eq_ofLists {Γ : LftCtx} {live frozen : List Lifetime} {cs : List LftConstraint}
    {hfrozen : ∀ α ∈ frozen, α ∈ live} {hcs : ∀ c ∈ cs, c.shorter ∈ live ∧ c.longer ∈ live}
    (hlive : Γ.live = live.toFinset) (hfr : Γ.frozen = frozen.toFinset)
    (hc : Γ.constraints = cs.toFinset) :
    Γ = LftCtx.ofLists live frozen cs hfrozen hcs :=
  lftCtx_ext hlive hfr hc

/-! ### A computable `end_Γ(α?)` -/

/-- `end_Γ(α?)` with a computable test of deadness. -/
def endLftB (Γ : LftCtx) : Option Lifetime → Option Lifetime
  | none => none
  | some α => if α ∈ Γ.live then some α else none

theorem endLft_eq_endLftB (Γ : LftCtx) (x : Option Lifetime) :
    Γ.endLft x = endLftB Γ x := by
  unfold LftCtx.endLft
  cases x with
  | none => simp [endLftB, LftDead.emptyDead]
  | some α =>
    by_cases h : α ∈ Γ.live
    · have hd : ¬ LftDead Γ (some α) := by
        rw [lftDead_iff]
        exact not_not.mpr h
      simp [endLftB, h, hd]
    · have hd : LftDead Γ (some α) := LftDead.dead rfl h
      simp [endLftB, h, hd]

/-! ### Closedness of bound lifetimes -/

/-- `closed_in(A, ℓ^?)` is decidable: `bc_decide` checks the constraints of a
    concrete function-pointer type. -/
instance LftVar.ClosedIn.decidable (A : List Nat) : ∀ α : Option LftVar,
    Decidable (LftVar.ClosedIn A α)
  | some (.bound ⟨d, i⟩) =>
    if h : d < A.length then
      decidable_of_iff (i < A[d]) ⟨fun hi => ⟨h, hi⟩, fun ⟨_, hi⟩ => hi⟩
    else isFalse fun ⟨hd, _⟩ => h hd
  | some (.free _) => isTrue (by simp [LftVar.ClosedIn])
  | none => isTrue (by simp [LftVar.ClosedIn])

end BorrowCheck.BC.Tactics

end
