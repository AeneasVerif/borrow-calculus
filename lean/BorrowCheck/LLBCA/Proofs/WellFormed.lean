module

public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.AnnotationEquivalence
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.NoLifetimeValid
public import BorrowCheck.BC.Proofs.FieldTypesExists

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Values.WellFormed.get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (i : Nat) (hi : i < vs.length) :
    vs[i].WellFormed D Δ Γ Α allowDead := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.mem_hidden_of_getElem {η : Lifetime} :
    ∀ {vs : List Value} {k : Nat} (hk : k < vs.length), η ∈ vs[k].hidden →
      η ∈ Values.hidden vs
  | v :: vs, 0, _, h => by
      simp only [Values.hidden, List.mem_append]
      exact Or.inl h
  | v :: vs, k + 1, hk, h => by
      simp only [Values.hidden, List.mem_append]
      exact Or.inr (Values.mem_hidden_of_getElem (by simpa using hk) h)

theorem Values.exists_of_mem_hidden {η : Lifetime} :
    ∀ {vs : List Value}, η ∈ Values.hidden vs → ∃ k, ∃ hk : k < vs.length, η ∈ vs[k].hidden
  | [], h => by simp [Values.hidden] at h
  | v :: vs, h => by
      simp only [Values.hidden, List.mem_append] at h
      rcases h with h | h
      · exact ⟨0, by simp, h⟩
      · obtain ⟨k, hk, hη⟩ := Values.exists_of_mem_hidden h
        exact ⟨k + 1, by simpa using hk, hη⟩

/-- The anchor constraints `{ζ ≤ η | η ∈ η⃗}` of Forgettable-Adt have their longer side
    among `η⃗`. -/
theorem BC.anchorConstraints_longer (ζ : Option Lifetime) (ηs : List Lifetime) :
    ∀ c ∈ (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint)), ∃ η ∈ ηs, c.longer = some η := by
  intro c hc
  simp only [List.mem_flatMap, List.mem_map, Option.mem_toList] at hc
  obtain ⟨_, _, η, hη, rfl⟩ := hc
  exact ⟨η, hη, rfl⟩

/-- Extending a context with lifetimes `η⃗` and constraints whose longer side is among them
    kills nothing. -/
theorem BC.LftCtx.extend_eq_extendPre_of_longer {Γ : LftCtx} {ηs : List Lifetime}
    {C : List BC.LftOptConstraint} (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η) :
    Γ.extend ηs C = Γ.extendPre ηs C := by
  have hk : Γ.extendKilled ηs C = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨-, c, hc, -, hd⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨η, hη', hl⟩ := hC c hc
    rw [hl] at hd
    exact BC.LftDead.not_live hd (BC.LftCtx.mem_extendPre_live.mpr (Or.inr hη'))
  rw [BC.LftCtx.extend_eq_killSet, hk]
  apply BorrowCheck.BC.LftCtx.ext
  · simp [BorrowCheck.BC.LftCtx.kill]
  · simp [BorrowCheck.BC.LftCtx.kill]
  · simp [BorrowCheck.BC.LftCtx.kill]

/-- The live lifetimes of an extension that kills nothing. -/
theorem BC.LftCtx.mem_extend_live_iff_of_longer {Γ : LftCtx} {ηs : List Lifetime}
    {C : List BC.LftOptConstraint} (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η)
    {x : Lifetime} : x ∈ (Γ.extend ηs C).live ↔ x ∈ Γ.live ∨ x ∈ ηs := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC, BC.LftCtx.mem_extendPre_live]

/-- An extension that kills nothing keeps the stored constraints. -/
theorem BC.LftCtx.constraints_subset_extend_of_longer {Γ : LftCtx} {ηs : List Lifetime}
    {C : List BC.LftOptConstraint} (hC : ∀ c ∈ C, ∃ η ∈ ηs, c.longer = some η) :
    Γ.constraints ⊆ (Γ.extend ηs C).constraints := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
  exact Finset.subset_union_left

/-- The side condition on `Α` of `Forgettable.change_alpha` moves from `Γ` to the field
    context `Γ_h = Γ ∪ {η⃗, ζ ≤ η⃗}` of a folded value, provided the lifetimes of `Α` among `η⃗`
    that are dead in `Γ` are kept in `Α'` (or the position is inside a mutable borrow). -/
theorem BC.LftSet.allowed_extend_anchor {Γ : LftCtx} {Α Α' : BC.LftSet} {inside : Bool}
    {ηs : List Lifetime} {ζ : Option Lifetime}
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hhid : ∀ η ∈ ηs, some η ∈ Α → η ∉ Γ.live → inside = true ∨ some η ∈ Α') :
    ∀ β ∈ Α, inside = true ∨
      BC.LftDead (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) β ∨
      ∃ γ ∈ Α', BC.LftLe (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) β γ := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hdead : ∀ β ∈ Α, BC.LftDead Γ β → inside = true ∨
      BC.LftDead (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) β ∨
      ∃ γ ∈ Α', BC.LftLe (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) β γ := by
    intro β hβ hd
    cases hd with
    | emptyDead hdeq => cases hdeq; exact Or.inr (Or.inl (.emptyDead rfl))
    | @dead x hdeq hx =>
        cases hdeq
        by_cases hxη : x ∈ ηs
        · rcases hhid x hxη hβ hx with hin | hmem
          · exact Or.inl hin
          · exact Or.inr (Or.inr ⟨some x, hmem, .reflOld rfl⟩)
        · refine Or.inr (Or.inl (.dead rfl fun hl => ?_))
          rcases (BC.LftCtx.mem_extend_live_iff_of_longer hC).mp hl with hl | hl
          · exact hx hl
          · exact hxη hl
  intro β hβ
  rcases hΑ β hβ with hin | hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hin
  · exact hdead β hβ hd
  · rcases BC.LftLe.dead_or_of_constraints_subset
        (BC.LftCtx.constraints_subset_extend_of_longer hC) hle with hd | hle'
    · exact hdead β hβ hd
    · exact Or.inr (Or.inr ⟨γ, hγ, hle'⟩)

/-- Weakening lifts to the field context `Γ ∪ {η⃗, ζ ≤ η⃗}` of a folded value when no `η ∈ η⃗`
    live in `Γ` dies in `Γ'` (no hidden lifetime is *revived* by the extension). -/
theorem BC.Ctx.Le.extend_anchor {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    {ηs : List Lifetime} {ζ : Option Lifetime}
    (hrev : ∀ η ∈ ηs, η ∈ Γ.live → η ∈ Γ'.live) :
    BC.Ctx.Le
      (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint)))
      (Γ'.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hdead : ∀ x, x ∉ Γ'.live → x ∉ ηs → BC.LftDead
      (Γ'.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) (some x) := fun x hx hxη =>
    .dead rfl fun hl => ((BC.LftCtx.mem_extend_live_iff_of_longer hC).mp hl).elim hx hxη
  refine ⟨fun c hc => ?_, fun x hx => ?_⟩
  · rw [BC.LftCtx.extend_eq_extendPre_of_longer hC] at hc
    obtain ⟨u, w⟩ := c
    rcases BC.LftCtx.mem_extendPre_constraints hc with hc | ⟨⟨c, hcC, hu, hw⟩, -, hwl⟩
    · rcases BC.LftLe.dead_or_of_constraints_subset
          (BC.LftCtx.constraints_subset_extend_of_longer hC) (hΓΓ'.1 _ hc) with hd | hle
      · refine .deadLe (hdead u ?_ ?_)
        · exact fun hl => BC.LftDead.not_live hd hl
        · intro huη
          cases hd with
          | emptyDead hdeq => cases hdeq
          | dead hdeq hn => cases hdeq; exact hn (hrev u huη (Γ.liveValid _ hc).1)
      · exact hle
    · by_cases hul : u ∈ (Γ'.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
          (⟨some ζ, some η⟩ : BC.LftOptConstraint))).live
      · refine .assum ?_
        rw [BC.LftCtx.extend_eq_extendPre_of_longer hC] at hul ⊢
        obtain ⟨η, hη, hl⟩ := hC c hcC
        rw [hw] at hl
        cases hl
        exact BC.LftCtx.mem_extendPre_constraints_of hcC hu hw hul
          (BC.LftCtx.mem_extendPre_live.mpr (Or.inr hη))
      · exact .deadLe (.dead rfl hul)
  · have hx' : x ∉ Γ.live ∧ x ∉ ηs := by
      simpa only [BC.LftLive, BC.LftCtx.mem_extend_live_iff_of_longer hC, not_or] using hx
    have hd := hΓΓ'.2 x hx'.1
    cases hd with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hn => cases hdeq; exact hdead x hn hx'.2

/-- `HiddenLive Γ v`: every hidden lifetime of `v` is live in `Γ`. A proof-side premise: it
    holds in every context extended by the hidden lifetimes of the environment `v` is read in
    (`Γ^Ω`), where no field context of a folded value revives a lifetime. -/
def Value.HiddenLive (Γ : LftCtx) (v : Value) : Prop := ∀ η ∈ v.hidden, η ∈ Γ.live

/-- The field context `Γ ∪ {η⃗, ζ ≤ η⃗}` of a folded value whose hidden lifetimes are live in `Γ`
    and whose anchor is dead in `Γ` is `Γ` itself. -/
theorem BC.LftCtx.extend_anchor_eq_of_live {Γ : LftCtx} {ηs : List Lifetime}
    {ζ : Option Lifetime} (hlive : ∀ η ∈ ηs, η ∈ Γ.live) (hζ : BC.LftDead Γ ζ) :
    Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hL : ∀ x, x ∈ Γ.live ∨ x ∈ ηs ↔ x ∈ Γ.live :=
    fun x => ⟨fun h => h.elim id (hlive x), Or.inl⟩
  rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
  apply BorrowCheck.BC.LftCtx.ext
  · ext x
    rw [BC.LftCtx.mem_extendPre_live, hL]
  · rfl
  · ext ⟨u, w⟩
    refine ⟨fun h => ?_, fun h => Finset.mem_union_left _ h⟩
    rcases BC.LftCtx.mem_extendPre_constraints h with h | ⟨⟨c, hc, hu, -⟩, hul, -⟩
    · exact h
    · simp only [List.mem_flatMap, List.mem_map, Option.mem_toList] at hc
      obtain ⟨z, rfl, η, -, rfl⟩ := hc
      cases hu
      rw [BC.LftCtx.mem_extendPre_live, hL] at hul
      cases hζ with
      | emptyDead hdeq => cases hdeq
      | dead hdeq hn => cases hdeq; exact absurd hul hn

/-- A weakening `Γ'` of `Γ` lifts to the field context `Γ' ∪ {η⃗, ζ ≤ η⃗}` of a folded value
    whose hidden lifetimes `η⃗` are live in `Γ'`: the extension revives nothing. -/
theorem BC.Ctx.Le.extend_anchor_of_live {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    {ηs : List Lifetime} {ζ : Option Lifetime} (hlive : ∀ η ∈ ηs, η ∈ Γ'.live) :
    BC.Ctx.Le Γ
      (Γ'.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) := by
  have hC := BC.anchorConstraints_longer ζ ηs
  have hdead : ∀ {a : Option Lifetime}, BC.LftDead Γ' a → BC.LftDead
      (Γ'.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
        (⟨some ζ, some η⟩ : BC.LftOptConstraint))) a := by
    intro a hd
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn =>
        cases hdeq
        exact .dead rfl fun hl => ((BC.LftCtx.mem_extend_live_iff_of_longer hC).mp hl).elim hn
          (fun hη => hn (hlive _ hη))
  refine ⟨fun c hc => ?_, fun x hx => hdead (hΓΓ'.2 x hx)⟩
  rcases BC.LftLe.dead_or_of_constraints_subset
      (BC.LftCtx.constraints_subset_extend_of_longer hC) (hΓΓ'.1 _ hc) with hd | hle
  · exact .deadLe (hdead hd)
  · exact hle

/-- **A subsumed hidden shared loan is justified without a liveness check.**

    The shared-loan clause of `Value.WellFormed` demands a *live* justifier, but
    that demand costs nothing: a dead justifier `γ` above `α` makes `α` itself
    dead (`Lft-Le-Dead`), which is the clause's other disjunct. So the plain
    subsumption `∃ γ ∈ Α, α ⊑ γ` — the form every LLBCα subtyping rule and every
    `Α`-retargeting hypothesis carries — always yields the clause's shape. -/
theorem hiddenJustifyLive {Γ : LftCtx} {Α : BC.LftSet} {α : Option Lifetime}
    (h : ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨γ, hγ, hle⟩ := h
  by_cases hdγ : BC.LftDead Γ γ
  · exact Or.inl (BC.LftDead.leDead hdγ hle)
  · exact Or.inr ⟨γ, hγ, hle, hdγ⟩

/-- The permissive-mode packaging of `hiddenJustifyLive`: at `allowDead = true`
    the shared-loan clause is *equivalent* to the liveness-free
    `LftDead Γ α ∨ ∃ γ ∈ Α, α ⊑ γ`, since the deadness disjunct absorbs a dead
    justifier. -/
theorem hiddenJustify {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} (hmode : allowDead = true)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    (allowDead = true ∧ BC.LftDead Γ α) ∨
      ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  rcases h with hd | hex
  · exact Or.inl ⟨hmode, hd⟩
  · exact (hiddenJustifyLive hex).imp (fun hd => ⟨hmode, hd⟩) id

theorem Values.AllValidLifetimes.get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat)
    (hi : i < vs.length) :
    Value.AllValidLifetimes Γ vs[i] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.MutLoansLive.get {Γ : LftCtx} {vs : List Value}
    (h : Values.MutLoansLive Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].MutLoansLive Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- Unfolding `Value.WellFormed` at a dead mutable borrow whose retained value
    is not known. -/
theorem Value.WellFormed.deadMutBorrow_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value} :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).WellFormed D Δ Γ Α allowDead ↔
      (BC.Compat D τ_p τ_c ∧ BC.LftDead Γ α ∧
        BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
        BC.Subtype D Δ.toBC Γ ∅ τ_p τ_p_0 ∧
        BC.SharedSubtype D Δ.toBC Γ τ_c_0 τ_c ∧
        BC.Ty.WellFormed D Δ.toBC τ_c_0 ∧
        (match v? with
         | none => True
         | some v =>
            Forgettable D Δ Γ Α false v ∧ CompatType D v (.mutBorrow α τ_p τ_c) ∧
            v.WellFormed D Δ Γ Α allowDead)) := by
  cases v? with
  | none => exact Iff.rfl
  | some v => exact Iff.rfl

/-- Unfolding `Value.WellFormed` at a dead shared borrow whose retained value
    is not known. -/
theorem Value.WellFormed.deadShrBorrow_iff {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value} :
    (Value.deadShrBorrow α τ₀ τ v?).WellFormed D Δ Γ Α allowDead ↔
      (BC.LftDead Γ α ∧ BC.Ty.WellFormed D Δ.toBC τ ∧
        BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀ ∧
        (match v? with
         | none => True
         | some v =>
            Forgettable D Δ Γ Α false v ∧ CompatType D v (.shrBorrow α τ) ∧
            v.WellFormed D Δ Γ Α allowDead)) := by
  cases v? with
  | none => exact Iff.rfl
  | some v => exact Iff.rfl

theorem Value.WellFormed.deadMutBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?)) :
    α = none := by
  have hlive : BC.LftValid Γ α := by
    cases v? with
    | none => exact hal.1
    | some v => exact hal.1
  cases α with
  | none => rfl
  | some α => exact ((Value.WellFormed.deadMutBorrow_iff.mp hwf).2.1.not_live
      (BC.LftValid_some.mp hlive)).elim

theorem Value.WellFormed.deadShrBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ₀ τ : BC.Ty} {v? : Option Value}
    (hwf : (Value.deadShrBorrow α τ₀ τ v?).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ (.deadShrBorrow α τ₀ τ v?)) :
    α = none := by
  have hlive : BC.LftValid Γ α := by
    cases v? with
    | none => exact hal.1
    | some v => exact hal.1
  cases α with
  | none => rfl
  | some α => exact ((Value.WellFormed.deadShrBorrow_iff.mp hwf).1.not_live
      (BC.LftValid_some.mp hlive)).elim

/-- The enclosing-shared-loan index the well-formedness descent reaches at the
    end of the path `P`, started from the ambient index `Α` at `v`.

    This mirrors, clause by clause, the way `Value.WellFormed` threads `Α` into
    its sub-values: the filter below `α₀` behind a mutable borrow and in a
    reserved loan's current value, the stored set `Α_c` behind a cyclic mutable
    borrow and in a cyclic reserved loan's current value,
    `insert α Α` under a *visible* shared
    loan, and `Α` unchanged through every wrapper (`.var`, `.fakeMutLoan`,
    `.bot`, `.deadMutBorrow`, `.deadShrBorrow`, a *hidden* shared loan) and
    through ADT and tuple fields. Off-shape steps (a path element that selects
    no child) are irrelevant — nothing is ever read along them — and answer the
    ambient index.

    It exists only to *state* `Value.WellFormed.read_at`, the deterministic
    companion of `Value.WellFormed.read`: a caller that reads at a path and a
    caller that writes at the same path then agree on the index syntactically,
    which an existentially quantified index can never provide. -/
noncomputable def Value.alphaAt (Γ : LftCtx) : BC.LftSet → Value → PathElems → BC.LftSet
  | Α, _, [] => Α
  | Α, .var _ v, .var :: P => Value.alphaAt Γ Α v P
  | Α, .box v, .deref :: P => Value.alphaAt Γ Α v P
  | Α, .ifThenElse _ _ v _ _, .ifThenElse :: P => Value.alphaAt Γ Α v P
  | Α, .mutBorrow _ α₀ _ _ _ v, .deref :: P =>
      Value.alphaAt Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | Α, .pinnedMutBorrow _ α₀ _ _ _ _ v, .deref :: P =>
      Value.alphaAt Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | _, .cyclicMutBorrow _ Α_c _ _ _ _ _ v, .cycle :: P => Value.alphaAt Γ Α_c v P
  | Α, .bot (some v) _, .bot :: P => Value.alphaAt Γ Α v P
  | Α, .deadMutBorrow _ _ _ _ _ (some v), .bot :: P => Value.alphaAt Γ Α v P
  | Α, .deadShrBorrow _ _ _ (some v), .bot :: P => Value.alphaAt Γ Α v P
  | Α, .virtualMutLoan _ _ v _ _, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .fakeMutLoan _ v, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .resLoan _ _ α₀ _ _ v _ _ _ _ _, .loan :: P =>
      Value.alphaAt Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | Α, .activatedResLoan _ _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .activatedResBorrow _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α v P
  | _, .cyclicResLoan _ _ Α_c _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α_c v P
  | Α, .shrLoan vis _ α v, .loan :: P =>
      Value.alphaAt Γ (if vis then insert α Α else Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, .adt _ _ _ _ _ vs _ _ _, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, .variants _ _ _ vs _, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, _, _ => Α

/-- The coverage conjunct of the cyclic clauses of `Value.WellFormed` (cyclic mutable
    loan, cyclic reserved borrow): every member of the stored set `Α_c` is dead (in
    the permissive mode) or below a live member of the index `Α`. It has exactly the
    shape of the hidden shared loan's justification, pointwise. -/
def CyclicCover (Γ : LftCtx) (Α Α_c : BC.LftSet) (allowDead : Bool) : Prop :=
  ∀ γ, some γ ∈ Α_c →
    (allowDead ∧ BC.LftDead Γ (some γ)) ∨
    ∃ x ∈ Α, BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x

theorem CyclicCover.mono_allowDead {Γ : LftCtx} {Α Α_c : BC.LftSet}
    {allowDead allowDead' : Bool} (h : CyclicCover Γ Α Α_c allowDead)
    (hAD : allowDead = true → allowDead' = true) :
    CyclicCover Γ Α Α_c allowDead' := by
  intro γ hγ
  rcases h γ hγ with hdead | hex
  · exact Or.inl ⟨hAD hdead.1, hdead.2⟩
  · exact Or.inr hex

/-- A nonempty lifetime that is live is not dead. -/
theorem liveOpt_some_not_dead {Γ : LftCtx} {α : Lifetime}
    (h : BC.LftValid Γ (some α)) : ¬ BC.LftDead Γ (some α) :=
  fun hd => hd.not_live (BC.LftValid_some.mp h)

/-- With all members of the stored set live, the deadness disjunct is never used, so
    the mode is irrelevant. -/
theorem CyclicCover.of_live {Γ : LftCtx} {Α Α_c : BC.LftSet}
    {allowDead allowDead' : Bool} (h : CyclicCover Γ Α Α_c allowDead)
    (hl : ∀ γ ∈ Α_c, BC.LftValid Γ γ) :
    CyclicCover Γ Α Α_c allowDead' := by
  intro γ hγ
  rcases h γ hγ with hdead | hex
  · exact absurd hdead.2 (liveOpt_some_not_dead (hl _ hγ))
  · exact Or.inr hex

/-- Retargeting the index of a coverage conjunct, as for the hidden shared loan in
    `Value.WellFormed.change_alpha`. -/
theorem CyclicCover.retarget {Γ : LftCtx} {Α Α' Α_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    CyclicCover Γ Α' Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl hdead
  · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
    · exact absurd hdeadγ hnd
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
        fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩

/-- Shrinking the stored set of a coverage conjunct. -/
theorem CyclicCover.subset {Γ : LftCtx} {Α Α_c Α'_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead) (hsub : Α'_c ⊆ Α_c) :
    CyclicCover Γ Α Α'_c allowDead :=
  fun γ hγ => h γ (hsub hγ)

/-- Lifetime-context weakening of a coverage conjunct, as for the hidden shared loan
    in `Value.WellFormed.mono`. -/
theorem CyclicCover.mono {Γ Γ' : LftCtx} {Α Α_c : BC.LftSet} {allowDead : Bool}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover Γ' Α Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
  · by_cases hdγ : BC.LftDead Γ' γ
    · by_cases hAD : allowDead = true
      · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
      · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
    · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩

/-- The visible type of a well-formed function pointer is a well-formed BC
    type. -/
theorem Value.WellFormed.fnPtr_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Ty.WellFormedL D Δ.toBC τ_fn := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact hwfn.toL

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed shared subtype of its visible type. -/
theorem Value.WellFormed.fnPtr_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ_fn ∧ BC.Ty.WellFormedL D Δ.toBC τ_fn_0 ∧
      ∃ n C τs_0 τ'_0, τ_fn_0 = .fnPtr n C τs_0 τ'_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact ⟨hss, hw₀.toL, n, C₀, τs_fn, τ', heq⟩

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed (closed) BC type. -/
theorem Value.WellFormed.fnPtr_pin_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Ty.WellFormed D Δ.toBC τ_fn_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact hw₀

/-- The visible type of a well-formed function pointer is a function-pointer
    type. -/
theorem Value.WellFormed.fnPtr_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ' := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact hshape

/-- The heads a function-pointer visible type cannot have: everything but a
    function-pointer type, a bottom, or a type variable. -/
def fnPtrForeignHead : BC.Ty → Bool
  | .fnPtr .. | .bot _ | .var _ => false
  | _ => true

/-- A well-formed function pointer is never seen by BC through a structural,
    borrow, loan, literal, symbolic or conditional type: its visible type is a
    function-pointer type. -/
theorem Value.WellFormed.fnPtr_visible_absurd {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hhead : fnPtrForeignHead τ_fn = true) : False := by
  obtain ⟨n, C, τs', τ', rfl⟩ := h.fnPtr_shape
  simp [fnPtrForeignHead] at hhead

/-- Ending the dead lifetimes of a type whose lifetimes are valid changes
    nothing (layout annotations are left alone). -/
theorem endDead_self_of_valid {Γ : LftCtx} {τ : BC.Ty}
    (h : τ.ValidLifetimes Γ) : τ.endDeadLifetimes Γ = τ := by
  have hg : ∀ α : Option Lifetime, BC.LftValid Γ α →
      (if BC.LftDead Γ α then none else α) = α := by
    intro α hα
    by_cases hd : BC.LftDead Γ α
    · cases α with
      | none => simp
      | some a => exact (hd.not_live (BC.LftValid_some.mp hα)).elim
    · rw [if_neg hd]
  exact BC.Ty.mapOptLifetimesNoLayout_eq_self hg τ h

/-- Ending the dead lifetimes only depends on the dead lifetimes of the context. -/
theorem endDead_congr {Γ Γ' : LftCtx} (h : ∀ a, BC.LftDead Γ a ↔ BC.LftDead Γ' a)
    (τ : BC.Ty) : τ.endDeadLifetimes Γ = τ.endDeadLifetimes Γ' := by
  simp only [BC.Ty.endDeadLifetimes, h]

/-- `replace_dead` only depends on the dead lifetimes of the context. -/
theorem replaceDead_congr {Γ Γ' : LftCtx} {γ : Lifetime}
    (h : ∀ a, BC.LftDead Γ a ↔ BC.LftDead Γ' a) (τ : BC.Ty) :
    BC.Ty.replaceDead Γ γ τ = BC.Ty.replaceDead Γ' γ τ := by
  have hs : Γ.replaceDead γ = Γ'.replaceDead γ :=
    funext fun a => by simp only [BC.LftCtx.replaceDead, h a]
  simp only [BC.Ty.replaceDead, hs]

/-- `Value.mapOptLifetimesNoLayout` on a list only depends on the non-layout lifetimes. -/
theorem mapOptNoLayouts_congr_lifetimes {f g : Option Lifetime → Option Lifetime}
    {τs : List BC.Ty}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, f (some x) = g (some x)) :
    τs.map (BC.Ty.mapOptLifetimesNoLayout f) = τs.map (BC.Ty.mapOptLifetimesNoLayout g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))))

/-- `Value.mapOptLifetimesNoLayout` only depends on the non-layout lifetimes of the
    value (`Value.lifetimes`). -/
theorem mapOptNoLayout_congr_lifetimes {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : BC.Ty, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g := by
  intro τ
  induction τ using BC.Ty.induct with
  | lit => intro; simp only [BC.Ty.mapOptLifetimesNoLayout]
  | var => intro; simp only [BC.Ty.mapOptLifetimesNoLayout]
  | symbolic => intro; simp only [BC.Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [BC.Ty.lifetimes] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout, mapOptNoLayouts_congr_lifetimes ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        BC.LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        BC.LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [BC.Ty.lifetimes] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout, ih h]
  | bot τ ih =>
      intro _
      simp only [BC.Ty.mapOptLifetimesNoLayout]
  | adt T αs τs ih =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      have hα : αs.map (BC.LftVar.mapFree f) = αs.map (BC.LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => BC.LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [BC.LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [BC.Ty.mapOptLifetimesNoLayout, hα,
        mapOptNoLayouts_congr_lifetimes ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Ty.lifetimes] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout, mapOptNoLayouts_congr_lifetimes ihυ h]
  | variants T τs V _ ihV =>
      intro h
      rw [BC.Ty.mapOptLifetimesNoLayout_variants, BC.Ty.mapOptLifetimesNoLayout_variants]
      refine congrArg _ (BC.Variants.map_optMap_congr fun υs hυs =>
        List.map_congr_left fun υ hυ => ihV υs hυs υ hυ fun x hx => h x ?_)
      exact BC.Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout,
        BC.LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        mapOptNoLayouts_congr_lifetimes ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Ty.lifetimes, Finset.mem_union] at h
      simp only [BC.Ty.mapOptLifetimesNoLayout, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- Ending the dead lifetimes only depends on the deadness of the non-layout
    lifetimes of the value. -/
theorem endDead_congr_lifetimes {Γ Γ' : LftCtx} {τ : BC.Ty}
    (h : ∀ x ∈ τ.lifetimes, BC.LftDead Γ (some x) ↔ BC.LftDead Γ' (some x)) :
    τ.endDeadLifetimes Γ = τ.endDeadLifetimes Γ' := by
  refine mapOptNoLayout_congr_lifetimes (by simp) τ (fun x hx => ?_)
  simp only [h x hx]

/-- `replace_dead` only depends on the deadness of the lifetimes of the type. -/
theorem replaceDead_congr_lifetimes {Γ Γ' : LftCtx} {γ : Lifetime} {τ : BC.Ty}
    (h : ∀ x ∈ τ.fullLifetimes, BC.LftDead Γ (some x) ↔ BC.LftDead Γ' (some x)) :
    BC.Ty.replaceDead Γ γ τ = BC.Ty.replaceDead Γ' γ τ := by
  refine BC.Ty.mapOptLifetimes_congr ?_ τ (fun x hx => ?_)
  · simp only [BC.LftCtx.replaceDead, if_pos (BC.LftDead.emptyDead rfl)]
  · simp only [BC.LftCtx.replaceDead, h x hx]

/-- **Forgettability ignores the lifetimes of the layout annotations.** Two lifetime
    maps which agree on the lifetimes of `τ` outside its layout annotations (the type
    carried by a bottom, the type arguments of a constructor application), and on `∅`
    unless `τ` has no `∅` there, give images of `τ` which are forgettable together. -/
theorem forgettable_mapOpt_agree {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : LftCtx} {τ : BC.Ty} {k₁ k₂ : Option Lifetime → Option Lifetime}
    (hw : τ.WellFormed D Δ)
    (hlft : ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x))
    (h0 : k₁ none = k₂ none ∨ ∃ Ξ' : LftCtx, τ.LiveLifetimes Ξ')
    (h : BC.Forgettable D Δ Ξ ∅ false (τ.mapOptLifetimes k₁)) :
    BC.Forgettable D Δ Ξ ∅ false (τ.mapOptLifetimes k₂) := by
  have hw₁ := BC.Ty.wellFormed_mapOptLifetimes hD k₁ hw
  have hw₂ := BC.Ty.wellFormed_mapOptLifetimes hD k₂ hw
  have he : BC.Ty.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂) := by
    rcases h0 with h0 | ⟨Ξ', hΞ'⟩
    · exact BC.Ty.layoutEquivalent_mapOptLifetimes_agree hD τ k₁ k₂ Ξ hw.toL hw.closed hlft
        (Or.inl h0)
    · exact BC.Ty.layoutEquivalent_mapOptLifetimes_agree hD τ k₁ k₂ Ξ' hw.toL hw.closed hlft
        (Or.inr hΞ')
  exact BC.Forgettable.of_subtypeRecCS (he.subtype hD Δ Ξ ∅ hw₁ hw₂).2 h

/-- **Re-choosing the opened lifetimes of a forget clause**, the opened lifetimes `β⃗`
    being fresh for the lifetimes of the well-formed `τ` outside its layout annotations
    only: the renaming may move lifetimes of the layout annotations of `τ`, which
    forgettability ignores (`forgettable_mapOpt_agree`). -/
theorem forgettable_extend_rechoose {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {n : Nat} {C : List BC.LftVarConstraint} {X : Finset Lifetime}
    (Z : Finset Lifetime) {τ : BC.Ty} {βs : List Lifetime} (hw : τ.WellFormed D Δ)
    (hτX : ∀ x ∈ τ.lifetimes, x ∈ X) (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ X))
    (h : BC.Forgettable D Δ (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
      ∅ false τ) :
    ∃ βs', BC.Fresh n βs' (Γ.lifetimes ∪ X ∪ Z) ∧
      BC.Forgettable D Δ (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C))
        ∅ false τ := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, -⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ X ∪ Z) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hρ := BC.Forgettable.substLifetimesR ρ h
  rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
    BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
    show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ,
    Finset.image_empty, BC.Ty.substLifetimes_eq_mapOpt] at hρ
  have hτ := forgettable_mapOpt_agree hD (k₂ := fun α => α) hw
    (fun x hx => by simp [hfixX x (hτX x hx)]) (Or.inl rfl) hρ
  rw [BC.Ty.mapOptLifetimes_id] at hτ
  exact ⟨βs', hfr', hτ⟩

/-- **Re-choosing the opened lifetimes of the `γ`-clause** of the function-pointer
    invariant. The source opened lifetimes `β⃗` are only fresh for the lifetimes of the
    instance `τ'` outside its layout annotations, so the instance at the new lifetimes
    `β⃗'` may differ from `τ'` there: it is `τ'` with `β⃗` sent to `γ`. It keeps the
    well-formedness, the capabilities and the forget clause of `τ'`
    (`forgettable_mapOpt_agree`), and its lifetimes are those of `τ'`. -/
theorem gammaClause_rechoose {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {γ : Lifetime}
    {n : Nat} {C : List BC.LftVarConstraint} {X : Finset Lifetime} (Z : Finset Lifetime)
    {τ τ' : BC.Ty} {βs : List Lifetime} {P Pm Pc : Prop}
    (hτ'X : ∀ x ∈ τ'.lifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ {γ} ∪ X))
    (hinst : τ' = BC.Ty.replaceDead
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) γ τ)
    (hw : τ'.WellFormed D Δ) (hmove : Pm → τ'.Moveable D Δ)
    (hcopy : Pc → BC.Copyable D Δ τ')
    (hF : P → BC.Forgettable D Δ
      ((Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false τ') :
    ∃ βs' τ'', BC.Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ X ∪ Z) ∧
      τ'' = BC.Ty.replaceDead
        (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) γ τ ∧
      (∀ x ∈ τ''.lifetimes, x ∈ τ'.lifetimes) ∧ τ''.WellFormed D Δ ∧
      (Pm → τ''.Moveable D Δ) ∧ (Pc → BC.Copyable D Δ τ'') ∧
      (P → BC.Forgettable D Δ
        ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ)
          ∅ false τ'') := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, hfixo⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ X ∪ Z ∪ τ.fullLifetimes) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx =>
    hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hfixγ : ρ γ = γ :=
    hfix γ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self γ)))
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hE : BC.LftCtx.substLifetimes ρ
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
      Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C) := by
    rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
      show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
  have hβ'τ : ∀ x ∈ τ.fullLifetimes, x ∉ βs' := fun x hx hm =>
    hfr'.not_mem hm (Finset.mem_union_right _ hx)
  have hγβ : γ ∉ βs := fun hm => hfr.not_mem hm
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self γ)))
  have hXβ : ∀ x ∈ X, x ∉ βs := fun x hx hm => hfr.not_mem hm (Finset.mem_union_right _ hx)
  have hXβ' : ∀ x ∈ X, x ∉ βs' := fun x hx hm =>
    hfr'.not_mem hm (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hx)))
  -- the source opened lifetimes are sent to `γ`
  let k : Lifetime → Lifetime := fun x => if x ∈ βs then γ else x
  have hkγ : k γ = γ := if_neg hγβ
  have hkX : ∀ x ∈ X, k x = x := fun x hx => if_neg (hXβ x hx)
  refine ⟨βs', τ'.mapOptLifetimes (Option.map k),
    hfr'.mono (fun x hx => Finset.mem_union_left _ hx), ?_, ?_,
    BC.Ty.wellFormed_mapOptLifetimes hD _ hw,
    fun hm => BC.Ty.Moveable.mapOpt rfl _ (hmove hm),
    fun hc => BC.Copyable.mapOpt (hcopy hc) (fun α _ => ⟨k α, rfl⟩), fun hP => ?_⟩
  · rw [hinst, BC.Ty.replaceDead, BC.Ty.replaceDead, BC.Ty.mapOptLifetimes_comp]
    refine BC.Ty.mapOptLifetimes_congr ?_ τ (fun x hx => ?_)
    · simp only [BC.LftCtx.replaceDead, if_pos (BC.LftDead.emptyDead rfl), Option.map_some, hkγ]
    by_cases hxβ : x ∈ βs
    · have hxΓ : x ∉ Γ.live := fun hl => hfr.not_mem hxβ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hl)))
      have hdE' : BC.LftDead (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C))
          (some x) := BC.LftDead.some_iff.mpr (BC.LftCtx.not_mem_extend_live hxΓ (hβ'τ x hx))
      have hkx : k x = γ := if_pos hxβ
      simp only [BC.LftCtx.replaceDead, if_pos hdE']
      split_ifs
      · simp only [Option.map_some, hkγ]
      · simp only [Option.map_some, hkx]
    · have hx : ρ x = x := hfixo x hxβ (hβ'τ x hx)
      have hkx : k x = x := if_neg hxβ
      have hiff : BC.LftDead (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
          (some x) ↔ BC.LftDead
            (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) (some x) := by
        rw [← hE]
        simp only [BC.LftDead.some_iff, BC.LftLive, BC.LftCtx.substLifetimes_live',
          Finset.mem_image]
        constructor
        · intro hn ⟨y, hy, hyx⟩
          rw [← hx] at hyx
          exact hn (ρ.injective hyx ▸ hy)
        · intro hn hl
          exact hn ⟨x, hl, hx⟩
      simp only [BC.LftCtx.replaceDead, hiff]
      split_ifs
      · simp only [Option.map_some, hkγ]
      · simp only [Option.map_some, hkx]
  · intro x hx
    rcases BC.lifetimes_mapOpt_preimage τ' hx with h | ⟨y, hy, hky⟩
    · simp at h
    · simp only [Option.map_some, Option.some.injEq] at hky
      rw [← hky, hkX y (hτ'X y hy)]
      exact hy
  · have hρ := BC.Forgettable.substLifetimesR ρ (hF hP)
    rw [BC.LftCtx.substLifetimes_freshBelow_comm, hE, hfixγ, Finset.image_empty,
      BC.Ty.substLifetimes_eq_mapOpt] at hρ
    refine forgettable_mapOpt_agree (k₁ := Option.map ρ) (k₂ := Option.map k) hD hw
      (fun x hx => ?_) (Or.inl rfl) hρ
    simp only [Option.map_some, hfixX x (hτ'X x hx), hkX x (hτ'X x hx)]

/-- Ending the dead lifetimes of the type arguments of a function pointer whose
    lifetimes are valid changes nothing (layout annotations are left alone). -/
theorem fnPtrArgs_endDead_self {Γ : LftCtx} {τs : List BC.Ty}
    (h : ∀ τ ∈ τs, τ.ValidLifetimes Γ) :
    τs.map (BC.Ty.endDeadLifetimes Γ) = τs :=
  (List.map_congr_left (fun τ hτ => endDead_self_of_valid (h τ hτ))).trans (List.map_id _)

/-- The signature condition of the function-pointer well-formedness
    (`doc/Proofs/llbca.typ`, "Function pointers"): the visible type `τ_fn` binds
    `n` lifetimes and is a shared supertype of the signature of `f_d` at some
    lifetime arguments `κ^?⃗`, the fresh lifetimes `β⃗` being bound by `τ_fn`, and
    the signature has valid lifetimes — in the permissive mode, once the dead lifetimes
    of its arguments are replaced by `∅`. -/
def FnPtrSig (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (allowDead : Bool)
    (f_d : BC.FunDecl) (τs : List BC.Ty) (τ_fn : BC.Ty) : Prop :=
  ∃ n C₀ τs_fn τ', τ_fn = .fnPtr n C₀ τs_fn τ' ∧
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) ∧
      κs.length = f_d.lifetimes.length ∧
      BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn ∧
      (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
        (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs)).ValidLifetimes Γ

/-- In the strict mode no lifetime dies, so a lifetime live in `Γ` is live in `Γ'`. -/
theorem live_of_deadBack {Γ Γ' : LftCtx}
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) :
    ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := by
  intro a ha
  by_contra hn
  exact BC.LftDead.some_iff.mp (hDeadBack _ (BC.LftDead.some_iff.mpr hn)) ha

/-- Ending the dead lifetimes keeps live lifetimes and drops the others. -/
theorem endLft_lftOptDrop (Γ : LftCtx) (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ) o (Γ.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos hd)
  · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
    rw [show Γ.endLft o = o from if_neg hd] at hx
    subst hx
    exact by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)

/-- Ending once more in a weaker context drops lifetimes. -/
theorem endLft_lftOptDrop_of_le {Γ Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ') (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ') (Γ.endLft o) (Γ'.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos (hle.lftDead hd))
  · rw [show Γ.endLft o = o from if_neg hd]
    exact endLft_lftOptDrop Γ' o

/-- Ending the dead lifetimes of a type, then those dead in a weaker context,
    drops lifetimes. -/
theorem endDead_lftDrop_of_le {Γ Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ') (τ : BC.Ty) :
    BC.Ty.LftDrop (BC.LftLive Γ') (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ') :=
  BC.Ty.lftDrop_mapOptNoLayout (fun o => endLft_lftOptDrop_of_le hle o) τ

/-- Ending the dead lifetimes of a type keeps only live lifetimes. -/
theorem endDead_lftDrop_self (Γ : LftCtx) (τ : BC.Ty) :
    BC.Ty.LftDrop (BC.LftLive Γ) (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ) :=
  endDead_lftDrop_of_le (BC.Ctx.Le.refl Γ) τ

/-- Ending the dead lifetimes of a type drops lifetimes, keeping live ones. -/
theorem self_lftDrop_endDead (Γ : LftCtx) (τ : BC.Ty) :
    BC.Ty.LftDrop (BC.LftLive Γ) τ (τ.endDeadLifetimes Γ) := by
  have h := BC.Ty.lftDrop_mapOptNoLayout (P := BC.LftLive Γ) (g := fun α => α)
    (g' := Γ.endLft) (fun o => endLft_lftOptDrop Γ o) τ
  rwa [BC.Ty.mapOptLifetimesNoLayout_id] at h

/-- Ending introduces no lifetime. -/
theorem not_mem_lifetimes_endDead {Γ : LftCtx} {x : Lifetime} {τ : BC.Ty}
    (h : x ∉ τ.lifetimes) : x ∉ (τ.endDeadLifetimes Γ).lifetimes :=
  BC.Ty.not_mem_lifetimes_mapOptNoLayout (fun o ho => by
    by_cases hd : BC.LftDead Γ o
    · rw [if_pos hd] at ho; cases ho
    · rwa [if_neg hd] at ho) τ h

/-- In the permissive mode the validity part of the signature condition holds for
    any lifetime arguments and closed type arguments, the bound lifetimes `β⃗` being
    fresh: ending makes every lifetime argument `∅` or live. -/
theorem FnPtrSig.permissive_allValid {D : BC.DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx} {βs : List BC.Lifetime}
    (κs : List (Option BC.Lifetime))
    {τs : List BC.Ty} (hτc : ∀ τ ∈ τs, τ.Closed) :
    (f_d.sig βs (κs.map Γ.endLft) (τs.map (BC.Ty.endDeadLifetimes Γ))).ValidLifetimes
      Γ := by
  refine BC.FunDecl.sig_allValid hD hf (fun κ hκ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
  · obtain ⟨κ₀, -, rfl⟩ := List.mem_map.mp hκ
    by_cases hd : BC.LftDead Γ κ₀
    · rw [show Γ.endLft κ₀ = none from if_pos hd]
      exact BC.LftValid_none
    · rw [show Γ.endLft κ₀ = κ₀ from if_neg hd]
      rcases κ₀ with _ | a
      · exact BC.LftValid_none
      · exact BC.LftValid_some.mpr (BC.LftLive.addLives_iff.mpr
          (Or.inl (by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn))))
  · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Ty.ValidLifetimes.endDead (fun _ _ h => h)
      (BC.Ty.allValid_own τ₀)
  · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Ty.LC_mapOptLifetimesNoLayout _ τ₀ (hτc τ₀ hτ₀)

/-- The signature condition of the strict mode gives that of the permissive mode,
    for closed type arguments (`FnPtrSig.permissive_allValid`). -/
theorem FnPtrSig.toPermissive {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    {τs : List BC.Ty} {τ_fn : BC.Ty}
    (hτc : ∀ τ ∈ τs, τ.Closed)
    (h : FnPtrSig D Δ Γ false f_d τs τ_fn) : FnPtrSig D Δ Γ true f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, -⟩ := h
  exact ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs,
    FnPtrSig.permissive_allValid hD hf κs hτc⟩

/-- **Re-choosing the bound lifetimes of the signature condition** fresh for every
    lifetime of the type arguments (layout annotations included) and for any `Y`. The
    renaming may move lifetimes of the layout annotations of the type arguments that the
    signature captures (`FunDecl.sig_layoutEquivalent_rename`). -/
theorem FnPtrSig.rechoose {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    {τs : List BC.Ty} {τ_fn : BC.Ty} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) (Y : Finset Lifetime)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) :
    ∃ n C₀ τs_fn τ', τ_fn = .fnPtr n C₀ τs_fn τ' ∧
      ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
        BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.fullLifetimes τs ∪ Y) ∧
        κs.length = f_d.lifetimes.length ∧
        BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn ∧
        (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
          (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs)).ValidLifetimes
            Γ := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hv⟩ := h
  let K : Finset BC.Lifetime := κs.toFinset.biUnion (fun κ => κ.toList.toFinset)
  obtain ⟨βs', ρ, hfr', hmap, -, -, hfix⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ BC.Tys.fullLifetimes τs ∪ Y ∪ K) hfr
  have hτβ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.lifetimes := fun x hx v hv hxv =>
    hfr.not_mem hx (Finset.mem_union_right _
      (BC.Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))
  have hτβ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.fullLifetimes := by
    intro x hx v hv hxv
    exact hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _
        (BC.Tys.mem_foldl_fullLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))))
  have hκβ' : ∀ x ∈ βs', some x ∉ κs := by
    intro x hx hκ
    exact hfr'.not_mem hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩))
  have hwL : ∀ τ ∈ τs, τ.WellFormedLayout D Δ.toBC := fun τ hτ => (hwτ τ hτ).toLayout
  have hLE := BC.FunDecl.sig_layoutEquivalent_rename hD hf ρ hmap hfix hκβ' hτβ' hτβ hlτ hwL
  have hw₁ := BC.FunDecl.sig_wellFormedLayout hD hf βs κs hlτ hwL
  have hw₂ := BC.FunDecl.sig_wellFormedLayout hD hf βs' (κs.map (Option.map ρ)) hlτ hwL
  have hback := (hLE.subtypeRecCS hD .shared Δ.toBC Γ ∅ (hw₁.closed _) (hw₂.closed _)
    hw₁.toL hw₂.toL).2
  refine ⟨n, C, τs_fn, τ', hτ, βs', κs.map (Option.map ρ),
    hfr'.mono Finset.subset_union_left, by simpa using hlen, BC.SubtypeM.trans hback hs, ?_⟩
  cases allowDead with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hv ⊢
      rw [← BC.Ty.allValid_eraseLayout_iff,
        ← f_d.sig_eraseLayout_rename ρ hmap hfix hκβ' hτβ' hτβ, BC.Ty.allValid_eraseLayout_iff]
      exact hv
  | true =>
      simp only [if_true]
      exact FnPtrSig.permissive_allValid hD hf _ fun τ hτ => (hwτ τ hτ).closed

/-- The signature condition is monotone in the context; in the strict mode no
    lifetime may die (`hDeadBack`). The lifetimes bound by the signature are
    chosen afresh for the weaker context (`FnPtrSig.rechoose`). -/
theorem FnPtrSig.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {allowDead : Bool} {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    {τs : List BC.Ty} {τ_fn : BC.Ty} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) : FnPtrSig D Δ Γ' allowDead f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hv⟩ :=
    FnPtrSig.rechoose hD hf hlτ hwτ Γ'.lifetimes h
  refine ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr.mono fun x hx => ?_, hlen, hs.mono hΓΓ', ?_⟩
  · rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (BC.Tys.lifetimes_subset_fullLifetimes τs hx))
  cases allowDead with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hv ⊢
      exact hv.mono (live_of_deadBack (hDeadBack rfl))
  | true =>
      simp only [if_true]
      exact FnPtrSig.permissive_allValid hD hf _ fun τ hτ => (hwτ τ hτ).closed

/-- The forget clause of a type argument of a function pointer: it is forgettable
    assuming the constraints `C₀` of the pointer, opened at lifetimes fresh for
    `Γ` and for the lifetimes `X`. -/
def FnPtrForget (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (C₀ : List BC.LftVarConstraint) (X : Finset BC.Lifetime) (τ : BC.Ty) : Prop :=
  ∃ βs' : List BC.Lifetime, BC.Fresh n βs' (Γ.lifetimes ∪ X) ∧
    BC.Forgettable D Δ.toBC (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀))
      ∅ false τ

/-- The forget clause survives context weakening. The opened lifetimes are chosen
    afresh for the weaker context; renaming them may change the layout annotations of
    the well-formed `τ`, which forgettability ignores (`forgettable_mapOpt_agree`). -/
theorem FnPtrForget.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {n : Nat} {C₀ : List BC.LftVarConstraint} {X : Finset BC.Lifetime} {τ : BC.Ty}
    (hle : BC.Ctx.Le Γ Γ') (hw : τ.WellFormed D Δ.toBC) (hτX : ∀ x ∈ τ.lifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ X)
    (h : FnPtrForget D Δ Γ n C₀ X τ) : FnPtrForget D Δ Γ' n C₀ X τ := by
  obtain ⟨βs, hfr, hF⟩ := h
  obtain ⟨βs', hfr', hτ⟩ := forgettable_extend_rechoose hD Γ'.lifetimes hw hτX hCX hfr hF
  have hβΓ : ∀ β ∈ βs', β ∉ Γ.live := by
    intro β hβ hl
    have hΓ : β ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl
    exact hfr'.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ hΓ))
  refine ⟨βs', hfr'.mono (fun x hx => ?_), hτ.mono (hle.extend hβΓ _)⟩
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_right _ hx
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)

/-- The forget clause survives a change between two contexts deriving the same
    orderings, which have the same lifetimes. -/
theorem FnPtrForget.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {n : Nat} {C₀ : List BC.LftVarConstraint} {X : Finset BC.Lifetime} {τ : BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrForget D Δ Γ n C₀ X τ) : FnPtrForget D Δ Γ' n C₀ X τ := by
  obtain ⟨βs, hfr, hF⟩ := h
  have liveOf : ∀ {A B : LftCtx}, BC.Ctx.Le B A → ∀ a, BC.LftLive A a → BC.LftLive B a := by
    intro A B hBA a ha
    by_contra hn
    cases hBA.2 a hn with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hd =>
        cases hdeq
        exact hd ha
  have hlfts : Γ'.lifetimes = Γ.lifetimes := by
    ext x
    rw [BC.LftCtx.mem_lifetimes_iff_live, BC.LftCtx.mem_lifetimes_iff_live]
    exact ⟨liveOf hΓΓ' x, liveOf hΓ'Γ x⟩
  have hβΓ : ∀ β ∈ βs, β ∉ Γ.live := by
    intro β hβ hl
    have hΓ : β ∈ Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl hl
    exact hfr.not_mem hβ (Finset.mem_union_left _ hΓ)
  exact ⟨βs, by rwa [hlfts], hF.mono (hΓΓ'.extend hβΓ _)⟩

/-- The conditions marked (*) of the function-pointer well-formedness on the
    type arguments `τs`, for a given type instantiation, the pinned initial
    visible type being `τ_fn_0`. -/
def FnPtrStar (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (f_d : BC.FunDecl)
    (τ_fn_0 : BC.Ty) (τs : List BC.Ty) : Prop :=
  (∀ τ_j ∈ τs, τ_j.ValidLifetimes Γ) ∧
  ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
    ∀ γ, γ ∉ Γ → ∀ j τ_j, τs[j]? = some τ_j →
      ∃ (βs' : List BC.Lifetime) (τ'_j : BC.Ty),
        BC.Fresh n βs'
          (Γ.lifetimes ∪ {γ} ∪ τ_fn_0.lifetimes ∪ τ'_j.lifetimes) ∧
        τ'_j = BC.Ty.replaceDead
          (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)) γ τ_j ∧
        BC.Ty.WellFormed D Δ.toBC τ'_j ∧
        (f_d.varIsMove j = true → τ'_j.Moveable D Δ.toBC) ∧
        (f_d.varIsCopy j = true → BC.Copyable D Δ.toBC τ'_j) ∧
        (f_d.varIsForget j = true →
          BC.Forgettable D Δ.toBC
            ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)).freshBelow γ)
            ∅ false τ'_j)

/-- For valid instantiations the mode of the (*) conditions is irrelevant. -/
theorem FnPtrStar.ofValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {allowDead : Bool}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Ty} {τs : List BC.Ty}
    (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ) :
    FnPtrStar D Δ Γ f_d τ_fn_0
        (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs) =
      FnPtrStar D Δ Γ f_d τ_fn_0 τs := by
  cases allowDead with
  | false => rfl
  | true => simp only [if_true, fnPtrArgs_endDead_self hτs]

/-- The signature condition on the pinned initial visible type, read off a
    well-formed function pointer. -/
theorem Value.WellFormed.fnPtr_sig0 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    FnPtrSig D Δ Γ allowDead f_d τs τ_fn_0 := by
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, hsig, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  exact ⟨n, C₀, τs_fn, τ', heq, hsig⟩

/-- The (*) conditions read off a well-formed function pointer, for the
    instantiation of its mode. -/
theorem Value.WellFormed.fnPtr_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    FnPtrStar D Δ Γ f_d τ_fn_0
      (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs) := by
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, -, -, -, -, hvalid, -, -, hfresh, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  refine ⟨hvalid, fun n' C' τs' τ'' heq' => ?_⟩
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  exact hfresh

/-- The forget clauses read off a well-formed function pointer. -/
theorem Value.WellFormed.fnPtr_forget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    {n : Nat} {C₀ : List BC.LftVarConstraint} {τs_fn : List BC.Ty} {τ' : BC.Ty}
    (heq : τ_fn_0 = .fnPtr n C₀ τs_fn τ') :
    ∀ j τ_j, τs[j]? = some τ_j → f_d.varIsForget j = true →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.lifetimes ∪ BC.Tys.lifetimes τs) τ_j := by
  obtain ⟨f_d', hf', -, n', C', τs', τ'', heq', -, -, -, -, -, -, hforget, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  intro j τ_j hj hc
  obtain ⟨βs, hfr, hF⟩ := hforget j τ_j hj hc
  exact ⟨βs, by rwa [← Finset.union_assoc], hF⟩

/-- Rebuild a function-pointer well-formedness from its components that do not
    depend on the context, the signature condition, the forget clauses and the (*)
    conditions of the instantiation of the target mode. -/
theorem Value.WellFormed.fnPtr_of_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α Α' : BC.LftSet} {allowDead allowDead' : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} {f_d : BC.FunDecl}
    (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hsig : FnPtrSig D Δ Γ' allowDead' f_d τs τ_fn_0)
    (hforget : ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
      ∀ (j : Nat) (τ_j : BC.Ty), τs[j]? = some τ_j →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.lifetimes ∪ BC.Tys.lifetimes τs) τ_j →
      FnPtrForget D Δ Γ' n C₀ (τ_fn_0.lifetimes ∪ BC.Tys.lifetimes τs) τ_j)
    (hstar : FnPtrStar D Δ Γ' f_d τ_fn_0
      (if allowDead' then τs.map (BC.Ty.endDeadLifetimes Γ') else τs))
    (hpin : BC.SharedSubtype D Δ.toBC Γ' τ_fn_0 τ_fn) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α' allowDead' := by
  have hforget₀ := @Value.WellFormed.fnPtr_forget _ _ _ _ _ _ _ _ _ _ hf h
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, -, hwτ, hwfs, hsym, -, hmove, -, -, -, hw₀,
    hshape⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  obtain ⟨n', C', τs', τ'', heq', hsigP⟩ := hsig
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  obtain ⟨hvalid, hfresh⟩ := hstar
  refine ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove,
    fun j τ_j hj hc => ?_, hfresh n C₀ τs_fn τ' heq, hpin, hw₀, hshape⟩
  obtain ⟨βs, hfr, hF⟩ := hforget n C₀ τs_fn τ' heq j τ_j hj (hforget₀ heq j τ_j hj hc)
  exact ⟨βs, by rwa [Finset.union_assoc], hF⟩

/-- **Valid signature arguments.** For type arguments and a pinned type with valid
    lifetimes, the signature condition (of either mode) has a strict witness whose
    lifetime arguments are valid, the bound lifetimes `β⃗` being live: it keeps `β⃗` and
    ends the other dead arguments. It is the ending of the original instantiation
    (hence still a shared subtype of `τ_fn,0`, whose lifetimes are valid). -/
theorem FnPtrSig.validArgs {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {f : String} {f_d : BC.FunDecl} {τs : List BC.Ty}
    {τ_fn_0 : BC.Ty} (hf : D.HasFunDecl f f_d)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn_0)
    (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hw₀ : BC.Ty.WellFormed D Δ.toBC τ_fn_0) (hv₀ : τ_fn_0.ValidLifetimes Γ) :
    ∃ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' ∧
      ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
        BC.Fresh n βs (Γ.lifetimes ∪ BC.Tys.lifetimes τs) ∧
        κs.length = f_d.lifetimes.length ∧
        BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn_0 ∧
        (f_d.sig βs κs τs).ValidLifetimes Γ ∧
        ∀ κ ∈ κs, BC.LftValid (Γ.addLives βs) κ := by
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, -⟩ := h
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
  have hwsig := BC.FunDecl.sig_wellFormedLayout hD hf (Δ := Δ.toBC) βs κs hlτ (fun τ hτ => (hwfs τ hτ).toLayout)
  have hlτ' : f_d.binders.typeVars.length = τs.length := by
    simp [BC.FunDecl.binders, hlτ]
  have hend := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs)
    (hok := ⟨hD, hlτ', hlτ', fun v hv => (hwfs v hv).toL,
      fun v hv => (hwfs v hv).toL, rfl, hτc, hτc⟩) hwfs rfl
    (fun j hj => BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _
        ((hτs _ (List.getElem_mem hj)).mono fun a ha => BC.LftLive.addLives_iff.mpr (Or.inl ha))
        (hτc _ (List.getElem_mem hj))) (hwfs _ (List.getElem_mem hj)))
  have hκ' : ∀ κ ∈ BC.endLftArgs (Γ.addLives βs) κs, BC.LftValid (Γ.addLives βs) κ := by
    intro κ hκ
    obtain ⟨κ₀, -, rfl⟩ := List.mem_map.mp hκ
    exact BC.LftCtx.liveOpt_endLft _ _
  refine ⟨n, C₀, τs_fn, τ', heq, βs, BC.endLftArgs (Γ.addLives βs) κs, hfr,
    by simp [BC.endLftArgs, hlenκ], ?_, BC.FunDecl.sig_allValid hD hf hκ' hτs hτc, hκ'⟩
  exact BC.SharedSubtype.endLifetimesRec hD (BC.EndCtx.refl Γ) hsub hwsig.toL hend
    (BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _ hv₀ hw₀.closed) hw₀)
    (hwsig.closed _) hw₀.closed

/-- A well-formed function pointer whose lifetimes are valid is strictly well
    formed: the conditions (*) of the permissive mode are stated for the
    instantiation whose dead lifetimes are replaced by `∅`, which is the
    instantiation itself when its lifetimes are valid; the signature condition has
    a strict witness (`FnPtrSig.validArgs`). -/
theorem Value.WellFormed.fnPtr_toStrict {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool} {f : String} {τs : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α' false := by
  have hτs : ∀ τ ∈ τs, τ.ValidLifetimes Γ := hall.1
  obtain ⟨f_d, hf, -⟩ := id h
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτs] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h ?_ (fun _ _ _ _ _ _ _ _ hF => hF)
    (by rw [FnPtrStar.ofValid hτs]; exact hstar) h.fnPtr_pin.1
  obtain ⟨f_d', hf', hlτ, -, -, -, -, -, -, -, hwfs, -, -, -, -, -, -, hwτ, -⟩ := id h
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hvs, -⟩ :=
    (h.fnPtr_sig0 hf).validArgs hD hf hlτ hwfs hτs hwτ hall.2.2
  exact ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hvs⟩

/-- A well-formed function pointer may be re-annotated with any well-formed
    type satisfying the signature condition. -/
theorem Value.WellFormed.fnPtr_retype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ'_fn τ_fn_0 : BC.Ty} {f_d : BC.FunDecl}
    (_hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hwτ : BC.Ty.WellFormed D Δ.toBC τ'_fn)
    (hpin : BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ'_fn)
    (hshape : ∃ n C τs' τ', τ'_fn = .fnPtr n C τs' τ') :
    (Value.fnPtr f τs τ'_fn τ_fn_0).WellFormed D Δ Γ Α allowDead := by
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, -, hwfs, hsym, hvalid, hmove, hforget,
    hfresh, -, hw₀, -⟩ := h
  exact ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hfresh, hpin, hw₀, hshape⟩

/-- The visible type of a well-formed function pointer is one of its shared
    views (`SharedSubtype-FnPtr` at the witness of the invariant). -/
theorem Value.WellFormed.fnPtr_selfView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  have hpin := h.fnPtr_pin.1
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  exact .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ hpin


/-- A function pointer that is well formed in either mode is well formed in the
    permissive mode. -/
theorem Value.WellFormed.fnPtr_toPermissive {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true := by
  cases allowDead with
  | true => exact h
  | false =>
      obtain ⟨f_d, hf, -⟩ := id h
      have hstar := Value.WellFormed.fnPtr_star hf h
      simp only [Bool.false_eq_true, if_false] at hstar
      refine Value.WellFormed.fnPtr_of_star hf h ?_ (fun _ _ _ _ _ _ _ _ hF => hF)
        (by rw [FnPtrStar.ofValid hstar.1]; exact hstar) h.fnPtr_pin.1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id h
      exact (h.fnPtr_sig0 hf).toPermissive hD hf fun τ hτ => (hwfs τ hτ).closed

/-- The fields of a well-formed ADT value are well formed. -/
theorem Value.WellFormed.adt_values {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons αs? τs vs ηs ζ φ).WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := h
  exact hvs

/-- The pinned initial header of a well-formed folded value is a folded type of its own
    type identifier. -/
theorem Value.WellFormed.pinnedHeader_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α allowDead) :
    ∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
      θ₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ := by
  obtain ⟨T_d, -, -, hα, -⟩ := h
  obtain ⟨-, ⟨αs₀, τs₀, hθ, -⟩, -⟩ := hα αs θ₀ rfl
  exact ⟨αs₀, τs₀, hθ⟩

/-- A well-formed folded ADT value without hidden lifetimes uses a constructor without
    existential lifetimes: its hidden list instantiates them. -/
theorem Value.WellFormed.adt_ctorExists_nil {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n false αs? τs vs [] ζ φ).WellFormed D Δ Γ Α allowDead)
    (hd : D.HasTypeDecl T T_d) : T_d.ctorExists n = [] := by
  obtain ⟨T_d', hd', _, _, _, _, _, hnc, _⟩ := h
  obtain rfl := hd.unique hd'
  exact List.eq_nil_of_length_eq_zero (hnc rfl).1.symm

/-- A constructor application has no hidden lifetime, no fold anchor and no fold flag, so the
    flag premises of Subtype-Adt and EqModComp-Adt hold between a value and itself. -/
theorem adt_cons_flags_refl {cons φ : Bool} {ηs : List Lifetime} {ζ : Option Lifetime}
    (hc : cons = true → ηs = [] ∧ ζ = none ∧ φ = false) :
    (ηs ≠ [] → cons = false ∧ cons = false) ∧ φ = (φ && !cons) ∧
      ζ = (if cons then none else ζ) := by
  cases cons with
  | false => exact ⟨fun _ => ⟨rfl, rfl⟩, by simp, by simp⟩
  | true =>
    obtain ⟨hη, hζ, hφ⟩ := hc rfl
    exact ⟨fun hne => absurd hη hne, by simp [hφ], by simp [hζ]⟩

/-- The type arguments of a well-formed ADT value are well formed. -/
theorem Value.WellFormed.adt_args {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n cons αs? τs vs ηs ζ φ).WellFormed D Δ Γ Α allowDead) :
    ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hargs⟩ := h
  exact hargs

/-- **The permissive mode is weaker.** `allowDead` occurs only positively — it
    guards the deadness disjunct of the hidden shared loan's justification, and
    nowhere else — so strict well-formedness implies permissive
    well-formedness. This is the step `Reorg-EndLifetimes` takes on entry, when
    it moves from the simulation invariant to `Env.ReorgInvariant`. -/
theorem Value.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (h : v.WellFormed D Δ Γ Α false)
    (hD : D.WellFormed := by assumption) :
    v.WellFormed D Δ Γ Α true := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α false → sizeOf v < n → v.WellFormed D Δ Γ Α true := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | lit q lv => trivial
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup, hwfInner,
              htype, hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ => exact hwf
        | fnPtr _ _ _ _ => exact hwf.fnPtr_toPermissive hD
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, ih hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hw⟩ := hwf
                exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct,
                  ih hw (by simp at hsize; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.mono_allowDead hwf.2.1 (fun _ => rfl), hwf.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | pinnedMutBorrow _ _ _ _ _ _ w => exact hwf
        | virtualMutLoan α₀ α w τ_f τs =>
            exact ⟨ih hwf.1 (by simp_all; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 hwSize⟩
            rcases hwf.1 hvis with hdead | hex
            · exact Or.inl ⟨rfl, hdead.2⟩
            · exact Or.inr hex
        | shrBorrow _ _ _ _ _ => exact hwf
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, ih hc (by simp at hsize; omega),
              hcp, hpf, hs, hh, hvis, hp, hf, hts⟩
        | resBorrow => exact hwf
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 (by simp at hsize; omega), hwf.2.2⟩
        | cyclicResLoan =>
            exact hwf
        | cyclicResBorrow =>
            exact ⟨hwf.1, CyclicCover.mono_allowDead hwf.2.1 (fun _ => rfl), hwf.2.2⟩
        | deadShrBorrow _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hw⟩ := hwf
                exact ⟨h₁, h₂, h₃, h₄, hf, hct, ih hw (by simp at hsize; omega)⟩
        | box w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp_all; omega),
                  hwf.2.2.2⟩
        | adt T index cons αs τs vs ηs ζ φ =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat, htyped, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat, htyped,
              listKey vs hvs hvsSize, hwfa⟩
        | variants T index τs vs V =>
            obtain ⟨hnone, hfields, hvs⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            exact ⟨hnone, hfields, listKey vs hvs hvsSize⟩
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- The list counterpart of `Value.WellFormed.mono_allowDead`. -/
theorem Values.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs false) (hD : D.WellFormed := by assumption) :
    Values.WellFormed D Δ Γ Α vs true := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_allowDead hD, ih h.2⟩

/-- `Value.WellFormed.mono_allowDead` with the source mode left open: the
    permissive mode is implied by *either* mode. -/
theorem Value.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    v.WellFormed D Δ Γ Α true := by
  cases allowDead with
  | false => exact h.mono_allowDead hD
  | true => exact h

/-- The list counterpart of `Value.WellFormed.to_allowDead`. -/
theorem Values.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed := by assumption) :
    Values.WellFormed D Δ Γ Α vs true := by
  cases allowDead with
  | false => exact h.mono_allowDead hD
  | true => exact h

/-- Every value reachable inside a well-formed value is well-formed, at the
    index the descent reaches — `Value.alphaAt`.

    The enclosing shared-loan set of the reached value is *not* the ambient one:
    descending through a visible shared loan grows it, descending through a
    borrow resets it to `∅`. -/
private theorem Value.WellFormed.read_at_true {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α true)
    (hread : Read v P r) :
    r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) true := by
  induction hread generalizing Α with
  | ifThenElse hv hP hr ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.1
  | base hP hv =>
      subst hv
      subst hP
      exact hwf
  | var hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨_, _, hwfInner, _, _⟩ := hwf
      simpa only [Value.alphaAt] using ih hwfInner
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | derefMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | pinnedMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | cyclicMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | virtualMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.1
  | fakeMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | resLoan hv hP _ ih | cyclicResLoan hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | activatedResLoan hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | activatedResBorrow hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.1
  | bot hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | shrLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2
  | deadMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.2.2.2.2.2.2
  | deadShrBorrow hv hP _ ih =>
      subst hv
      subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.2.2.2
  | fieldTuple hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hwf
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hvs _ hi)
  | fieldVariants hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf.2.2 _ hi)

/-- Every value reachable inside a well-formed value is well-formed, at the
    *permissive* mode.

    The mode cannot be `allowDead`: a read may descend into the retained value
    of a dead mutable borrow, of a dead shared borrow or of a cyclic mutable
    borrow, and `Value.WellFormed` checks those at the permissive mode
    unconditionally — no subtyping rule can repair them, so nothing stronger is
    preserved there (see the clause comments). -/
theorem Value.WellFormed.read_at {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) (hD : D.WellFormed := by assumption) :
    r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) true :=
  Value.WellFormed.read_at_true hwf.to_allowDead hread

/-- Every value reachable inside a well-formed value is well-formed.

    Only the existence of a set is claimed, which is everything the
    index-insensitive consequences of well-formedness need; consumers that must
    *name* the index use `Value.WellFormed.read_at` instead. -/
theorem Value.WellFormed.read {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) (hD : D.WellFormed := by assumption) :
    ∃ Α', r.WellFormed D Δ Γ Α' true :=
  ⟨_, hwf.read_at hread⟩

/-- `Value.alphaAt` composes along a read: descending to `r` along `P` and then
    continuing along `Q` reaches the same index as descending `P ++ Q` in one
    go.

    Only the *reached* value is fixed by the read; the continuation `Q` is
    arbitrary, and an off-shape `Q` answers the index reached at `r`, on both
    sides. -/
theorem Value.alphaAt_append {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {Q : PathElems},
      Value.alphaAt Γ Α v (P ++ Q) = Value.alphaAt Γ (Value.alphaAt Γ Α v P) r Q := by
  induction hread with
  | ifThenElse hv hP hr ih =>
      intro Α Q
      subst hv; subst hP
      exact ih
  | base hP hv =>
      intro Α Q
      subst hv
      subst hP
      rfl
  | var hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefBox hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | pinnedMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | cyclicMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | virtualMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fakeMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | resLoan hv hP _ ih | activatedResLoan hv hP _ ih
  | activatedResBorrow hv hP _ ih | cyclicResLoan hv hP _ ih =>
      intro Α Q
      subst hv; subst hP
      exact ih
  | bot hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | deadMutBorrow hv hP _ ih | deadShrBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | shrLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih
  | fieldAdt hv hlookup hP _ ih | fieldVariants hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih


/-- A write leaves the index along its own path unchanged (every node above the written subtree
    is rebuilt with the same head). -/
theorem Value.alphaAt_write_self {Γ : LftCtx} {Α : BC.LftSet}
    {w new out : Value} {P : PathElems} (hwrite : Write w P new out) :
    Value.alphaAt Γ Α out P = Value.alphaAt Γ Α w P := by
  induction hwrite generalizing Α with
  | base hP _ => subst hP; rfl
  | ifThenElse hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | resLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | activatedResLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | activatedResBorrow hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | cyclicResLoan hv hp ho _ ih => subst hv; subst hp; subst ho; exact ih
  | var hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | derefBox hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | derefMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | cyclicMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | pinnedMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | virtualMutLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | fakeMutLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | bot hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | deadMutBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | deadShrBorrow hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | shrLoan hv hP hout _ ih => subst hv; subst hP; subst hout; exact ih
  | @fieldTuple _ _ _ vi vi' vs i _ _ hv hlookup hP hout _ ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hset : (vs.set i vi')[i]? = some vi' := by simp [hi]
      simp only [Value.alphaAt, hlookup, hset]
      exact ih
  | @fieldAdt _ _ _ vi vi' T n? cons αs τs vs _ _ _ i _ _
      hv hlookup hP hout _ ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hset : (vs.set i vi')[i]? = some vi' := by simp [hi]
      simp only [Value.alphaAt, hlookup, hset]
      exact ih
  | @fieldVariants _ _ _ vi vi' T n τs vs V i _ _ hv hlookup hP hout _ ih =>
      subst hv; subst hP; subst hout
      obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hset : (vs.set i vi')[i]? = some vi' := by simp [hi]
      simp only [Value.alphaAt, hlookup, hset]
      exact ih

/-- Every component of a frozen list of values is frozen. -/
theorem Values.Frozen.get {Γ : LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    (vs[i]'hi).Frozen Γ := by
  induction vs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ n => exact ih h.2 n (by simpa using hi)

/-- Frozenness is inherited by every value a read reaches: `Value.Frozen`
    descends into every child a path element can select. -/
theorem Value.Frozen.read {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hfrozen : v.Frozen Γ) (hread : Read v P r) : r.Frozen Γ := by
  induction hread with
  | ifThenElse hv hp hr ih =>
      subst hv
      exact ih hfrozen.1
  | base _ hv =>
      subst hv
      exact hfrozen
  | var hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefBox hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2.2)
  | pinnedMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2.2)
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2.2.2)
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.1)
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | resLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.2.2.1
  | activatedResLoan hv _ _ ih | activatedResBorrow hv _ _ ih | cyclicResLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.1
  | bot hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | deadMutBorrow hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.2.2.2
  | deadShrBorrow hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.2
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | fieldTuple hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen) _ hi)
  | fieldAdt hv hlookup _ _ ih | fieldVariants hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen.1) _ hi)

/-- The environment-level descent index: the index `Value.alphaAt` reaches at
    `π.projs` inside the binding `π.pos` names, started from `∅` — the index at
    which `Env.WellFormed.bindingsWf` states a root's well-formedness. -/
noncomputable def Env.alphaAt (Ω : Env) (Γ : LftCtx) (π : Path) : BC.LftSet :=
  match Ω.lookup π.pos with
  | some v => Value.alphaAt Γ ∅ v π.projs
  | none => ∅

/-- The deterministic companion of `Env.wellFormed_read_of_bindings`. -/
theorem Env.wellFormed_read_at {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) (hD : D.WellFormed := by assumption) :
    v.WellFormed D Δ Γ (Ω.alphaAt Γ π) true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b, _) hmem
      simpa only [Env.alphaAt, hlook] using hroot.read_at hinner

/-- `Env.alphaAt` composes with a further descent, exactly as `Value.alphaAt`
    does. -/
theorem Env.alphaAt_append {Γ : LftCtx} {Ω : Env} {π : Path} {v : Value} {Q : PathElems}
    (hread : EnvRead Ω π v) :
    Ω.alphaAt Γ (π ++ Q) = Value.alphaAt Γ (Ω.alphaAt Γ π) v Q := by
  cases hread with
  | base hlook hroot =>
      have hpos : (π ++ Q).pos = π.pos := rfl
      have hprojs : (π ++ Q).projs = π.projs ++ Q := rfl
      simp only [Env.alphaAt, hpos, hprojs, hlook]
      exact Value.alphaAt_append hroot


theorem Value.AllValidLifetimes.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllValidLifetimes Γ w)
    (hr : Read w P r) : Value.AllValidLifetimes Γ r := by
  induction hr with
  | ifThenElse he hp hr ih =>
      subst he
      exact ih hal.1
  | base _ hv =>
      subst hv
      exact hal
  | var he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefBox he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2.2
  | pinnedMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2.2.2
  | cyclicMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2.2.2.2
  | virtualMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.1
  | fakeMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | resLoan hv _ _ ih =>
      subst hv
      exact ih hal.2.2.2.2.1
  | activatedResLoan hv _ _ ih | activatedResBorrow hv _ _ ih =>
      subst hv
      exact ih hal.2.2.1
  | cyclicResLoan hv _ _ ih =>
      subst hv
      exact ih hal.2.2.2.1
  | bot he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | shrLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | deadMutBorrow he0 _ _ ih =>
      subst he0
      exact ih hal.2.2.2.2.2
  | deadShrBorrow he0 _ _ ih =>
      subst he0
      exact ih hal.2.2.2
  | fieldTuple he0 hlookup _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.AllValidLifetimes.get hal _ hi)
  | @fieldAdt v v' child T n cons αs? τs vs _ _ _ i projs tail he0 hlookup hprojs hread ih =>
      subst he0
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      cases αs? with
      | none => exact ih (Values.AllValidLifetimes.get hal.2 _ hi)
      | some αs => exact ih (Values.AllValidLifetimes.get hal.2.2.2.2 _ hi)
  | fieldVariants he0 hlookup _ _ ih =>
      subst he0
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.AllValidLifetimes.get hal.1 _ hi)

/-- Future-view sequences are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty}
    {τs : List BC.Ty} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h.1.mono hΓΓ', ih h.2⟩

/-- Every future view in a well-formed sequence is a well-formed BC type:
    subtyping preserves BC well-formedness along the chain. -/
theorem subtypeSequence.wellFormedL {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Ty} {τs : List BC.Ty}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Ty.WellFormedL D Δ.toBC τ_f) (hc : τ_f.Closed := by lcv_close) :
    ∀ τ ∈ τs, BC.Ty.WellFormedL D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Ty.WellFormedL D Δ.toBC τ₀ := (hseq.1.wellFormedL_iff hD hc).mp hwf
      have hc₀ : τ₀.Closed := (hseq.1.closed_iff hD).mp hc
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ hc₀ τ hmem

/-- **Retargeting the enclosing shared-loan set of a future-view sequence.**
    Each step of the chain is a BC subtyping derivation at the ambient `Α`, so
    the sequence retargets exactly as a BC derivation does. -/
theorem subtypeSequence.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.retarget_alpha h.1 hΑ, ih h.2⟩

/-- **Relaxing the enclosing shared-loan set of a future-view sequence upwards.**
    The special case of `subtypeSequence.retarget_alpha` in which no lifetime is
    dropped. -/
theorem subtypeSequence.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- LLBCα typing is preserved by lifetime-context weakening. -/
theorem HasType.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ' Α v τ := by
  exact BC.Subtype.mono hΓΓ' h

/-- **Retargeting the enclosing shared-loan set of a typing.** `HasType` is a
    single BC subtyping derivation at `Α`, so it retargets with it. -/
theorem HasType.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Ty}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ := by
  exact BC.Subtype.retarget_alpha h hΑ

/-- **Relaxing the enclosing shared-loan set of a typing upwards.** The special
    case of `HasType.retarget_alpha` in which no lifetime is dropped. -/
theorem HasType.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Ty}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Typing descends along a BC subtyping step into the *source*: if `target`'s
    BC image is below `source`'s and `source` is typed at `τ`, then so is
    `target`. This is the shape every end-transform takes — the rewritten value
    is a BC subtype of the value it replaces — so it is what carries
    `Value.WellFormed`'s `HasType` conjuncts through a write. -/
theorem HasType.ofSubtypeBack {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {source target : Value} {τ : BC.Ty}
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ :=
  BC.Subtype.trans hback.of_empty_alpha h

/-- **Retargeting the enclosing shared-loan set** for LLBCα forgettability: the
    exact counterpart of `BC.Forgettable.change_alpha`, and the primitive from
    which both weakening in `Α` and collapsing to `∅` follow.

    The only LLBCα rule that reads `Α` is `Forgettable-SharedLoan`, and its side
    condition composes: a lifetime subsumed by some `β ∈ Α` is itself dead as
    soon as `β` is, and otherwise subsumed by whatever subsumes `β` in `Α'`.
    Every other rule either threads `Α` into a BC premise -- retargeted by
    `BC.Forgettable.change_alpha` under the very same hypothesis -- or resets it
    to `∅`.

    The fields of a folded value are checked in `Γ_h = Γ ∪ {η⃗, ζ ≤ η⃗}`, where the hidden
    lifetimes `η⃗` are live: a lifetime of `Α` justified in `Γ` by being dead may be one of
    them. `hhid` keeps such lifetimes in `Α'` (or the position inside a mutable borrow). -/
theorem Forgettable.change_alpha_of_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hhid : ∀ η ∈ v.hidden, some η ∈ Α → η ∉ Γ.live → inside = true ∨ some η ∈ Α') :
    Forgettable D Δ Γ Α' inside v := by
  induction h generalizing Α' with
  | var hv hconstraint => exact .var hv hconstraint
  | lit hv => exact .lit hv
  | deadMutBorrow hv hsub => exact .deadMutBorrow hv hsub
  | mutLoan hv hbc => exact .mutLoan hv (hbc.change_alpha_of_inside hΑ)
  | cyclicMutLoan hv hbc => exact .cyclicMutLoan hv (hbc.change_alpha_of_inside hΑ)
  | cyclicMutBorrow hv hsub _ ih =>
      -- the inner premise sits at `inside = true`, where the index is inert
      exact .cyclicMutBorrow hv hsub (ih (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl))
  | pinnedMutBorrow hv hsub _ ih =>
      -- the inner premise sits at `inside = true`, where the index is inert
      exact .pinnedMutBorrow hv hsub (ih (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl))
  | virtualMutLoan hv hbc _ ih =>
      subst hv
      exact .virtualMutLoan rfl (hbc.change_alpha_of_inside hΑ) (ih hΑ hhid)
  | fakeMutLoan hv hallow _ ih =>
      subst hv
      exact .fakeMutLoan rfl hallow (ih hΑ hhid)
  | @shrLoan Γ Α inside v v_inner vis ℓ β hv hvis _ ih =>
      subst hv
      have hallow : vis = true →
          inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ := fun hvistrue => by
        rcases hvis hvistrue with hin | hdead | ⟨γ, hγ, hle⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl hdead)
        · rcases hΑ γ hγ with hin | hdead | ⟨δ, hδ, hle'⟩
          · exact Or.inl hin
          · exact Or.inr (Or.inl (BC.LftDead.leDead hdead hle))
          · exact Or.inr (Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩)
      refine .shrLoan rfl hallow (ih (fun b hb => ?_) (fun η hη hmem hlive => ?_))
      · by_cases hvt : vis = true
        case pos =>
          rw [if_pos hvt] at hb ⊢
          rcases Finset.mem_insert.mp hb with hbeq | hbΑ
          case inl =>
            subst hbeq
            exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl⟩)
          case inr => exact BC.LftSet.allowed_insert (hΑ b hbΑ)
        case neg =>
          rw [if_neg hvt] at hb ⊢
          exact hΑ b hb
      · by_cases hvt : vis = true
        case pos =>
          rw [if_pos hvt] at hmem ⊢
          rcases Finset.mem_insert.mp hmem with hbeq | hbΑ
          case inl => exact Or.inr (hbeq ▸ Finset.mem_insert_self _ _)
          case inr =>
            exact (hhid η hη hbΑ hlive).imp_right Finset.mem_insert_of_mem
        case neg =>
          rw [if_neg hvt] at hmem ⊢
          exact hhid η hη hmem hlive
  | shrBorrow hv => exact .shrBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | resLoan hv ht _ hbc ih =>
      exact .resLoan hv ht (ih (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl))
        (hbc.change_alpha_of_inside hΑ)
  | resBorrow hv hf => exact .resBorrow hv (hf.change_alpha_of_inside hΑ)
  | activatedResLoan hv hf _ ih =>
      subst hv
      exact .activatedResLoan rfl hf (ih hΑ hhid)
  | activatedResBorrow hv hf _ ih =>
      subst hv
      exact .activatedResBorrow rfl (hf.change_alpha_of_inside hΑ) (ih hΑ hhid)
  | cyclicResLoan hv hf => exact .cyclicResLoan hv (hf.change_alpha_of_inside hΑ)
  | cyclicResBorrow hv hf => exact .cyclicResBorrow hv (hf.change_alpha_of_inside hΑ)
  | box hv _ ih =>
      -- the inner premise sits at `inside = true`, where the index is inert
      exact .box hv (ih (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl))
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih =>
      subst hv
      exact .tuple rfl (fun i hi => ih i hi hΑ (fun η hη =>
        hhid η (Values.mem_hidden_of_getElem hi hη)))
  | mutBorrow hv hsub _ ih =>
      -- the inner premise sits at `inside = true`, where the index is inert
      exact .mutBorrow hv hsub (ih (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl))
  | @adt Γ Α inside v T T_d n cons αs? τs vs ηs ζ φ Γ_h hv hd hshape hlenτ hm hlenvs hclause
      hΓh _ ih =>
      subst hv hΓh
      simp only [Value.hidden, List.mem_append] at hhid
      exact .adt rfl hd hshape hlenτ hm hlenvs
        (fun hc => by
          obtain ⟨αs, θ₀, hsome, hlenα, hforget⟩ := hclause hc
          exact ⟨αs, θ₀, hsome, hlenα, hforget.change_alpha_of_inside hΑ⟩)
        rfl
        (fun k hk => ih k hk
          (BC.LftSet.allowed_extend_anchor hΑ
            (fun η hη => hhid η (Or.inl hη)))
          (fun η hη hmem hlive => hhid η (Or.inr (Values.mem_hidden_of_getElem hk hη)) hmem
            (fun hl => hlive ((BC.LftCtx.mem_extend_live_iff_of_longer
              (BC.anchorConstraints_longer ζ ηs)).mpr (Or.inl hl)))))
  | ifThenElse he _ ht ih =>
      subst he
      exact .ifThenElse rfl (ih hΑ hhid) (ht.change_alpha_of_inside hΑ)
  | variants hv _ hbc ih =>
      subst hv
      exact .variants rfl (fun i hi => ih i hi hΑ (fun η hη =>
        hhid η (Values.mem_hidden_of_getElem hi hη))) (hbc.change_alpha_of_inside hΑ)

/-- `Forgettable.change_alpha_of_hidden` for a value whose hidden lifetimes are live: no
    lifetime of `Α` dropped as dead is one of them. -/
theorem Forgettable.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : v.HiddenLive Γ) :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha_of_hidden hΑ (fun η hη _ hn => absurd (hHL η hη) hn)

/-- Forgettability only weakens as the enclosing shared-loan set grows. -/
theorem Forgettable.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) (hsub : Α ⊆ Α') :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha_of_hidden (fun β hβ => Or.inr (Or.inr ⟨β, hsub hβ, BC.LftLe.reflOld rfl⟩))
    (fun _ _ hm _ => Or.inr (hsub hm))

/-- Inside a mutable borrow the index is **inert**: the first disjunct of
    `Forgettable-SharedLoan` always fires, so `Α` may be replaced by anything. -/
theorem Forgettable.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {v : Value}
    (h : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α' true v :=
  h.change_alpha_of_hidden (fun _ _ => Or.inl rfl) (fun _ _ _ _ => Or.inl rfl)

/-- The lifetime that `Forgettable-SharedLoan` adds to the enclosing set can be
    removed again when the loan's own side condition holds. -/
theorem Forgettable.of_shrLoan_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ (if vis = true then insert β Α else Α) inside v)
    (hguard : vis = true → inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ)
    (hHL : v.HiddenLive Γ) :
    Forgettable D Δ Γ Α inside v :=
  (h.change_alpha · hHL) (fun b hb => by
    by_cases hvt : vis = true
    case pos =>
      rw [if_pos hvt] at hb
      rcases Finset.mem_insert.mp hb with hbeq | hbΑ
      case inl =>
        subst hbeq
        exact hguard hvt
      case inr => exact Or.inr (Or.inr ⟨b, hbΑ, BC.LftLe.refl⟩)
    case neg =>
      rw [if_neg hvt] at hb
      exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.refl⟩))

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ ∅ inside v) :
    Forgettable D Δ Γ Α inside v :=
  h.change_alpha_of_hidden (fun β hβ => absurd hβ (Finset.notMem_empty β))
    (fun _ _ hmem => absurd hmem (Finset.notMem_empty _))

/-- The `BC.AlphaRetarget`-shaped special case of `Forgettable.change_alpha`:
    every lifetime of `Α` is either dead or subsumed by one of `Α'`, whatever
    `inside` is. -/
theorem Forgettable.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : v.HiddenLive Γ) :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ)) hHL

/-- Retargeting `Α` retargets its filter below `μ`. -/
theorem BC.LftSet.filterLe_retarget {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet}
    (h : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ μ Α', BC.LftLe Γ β γ := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hdead | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hdead.leDead hβγ)
  · exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, .trans hβγ hγδ⟩,
      BC.LftLe.refl⟩

/-- Weakening the context retargets the filter. -/
theorem BC.LftSet.filterLe_ctxLe_retarget {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Α, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl⟩
  · exact Or.inl hdead

/-- The filter below `μ` retargets to the set it filters. -/
theorem BC.LftSet.filterLe_retarget_self {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ := by
  intro β hβ
  obtain ⟨-, -, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  exact Or.inr ⟨γ, hγ, hβγ⟩

/-- **Retargeting the enclosing shared-loan set** for LLBCα well-formedness: the
    counterpart of `BC.Subtype.change_alpha` and `BC.Subtype.relax_alpha` taken
    together, and the primitive from which weakening in `Α`, lifting from `∅`
    and collapsing to `∅` all follow.

    `Α` occurs only *positively* in `Value.WellFormed`. The sole clause that
    reads it is the hidden shared loan's
    `dead(α?) ∨ ∃ γ ∈ Α, α? ≤ γ?`, whose two disjuncts compose with `hΑ` —
    the first is already the conclusion, and the second either inherits `hΑ`'s
    deadness downwards (`BC.LftDead.leDead`) or its subsumption by
    transitivity. Every other occurrence is either `insert α? Α` — which
    retargets pointwise, the head by reflexivity — or a `HasType` /
    `subtypeSequence` / `Forgettable` premise at `Α`, retargeted under the very
    same hypothesis.

    The `LftDead Γ β` disjunct is exactly what
    `Subtype-SharedLoan-Dead-Left` needs: dropping an enclosing shared loan of a
    dead lifetime moves the payload from `insert α Α` back to `Α`. It carries
    **no** `allowDead` condition, and that is the point of the clause's liveness
    requirement on the justifier: a *dead* `β` is never anybody's justifier, so
    removing it from `Α` cannot strand a hidden loan, whatever the mode. -/
theorem Value.WellFormed.change_alpha_of_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hhid : ∀ η ∈ v.hidden, some η ∈ Α → η ∉ Γ.live → some η ∈ Α') :
    v.WellFormed D Δ Γ Α' allowDead := by
  have hfilt : ∀ {μ : Option Lifetime} {Α₀ Α₁ : BC.LftSet} {η : Lifetime},
      some η ∈ BC.LftSet.filterLe Γ μ Α₀ → η ∉ Γ.live →
      some η ∈ BC.LftSet.filterLe Γ μ Α₁ := by
    intro μ Α₀ Α₁ η hm hn
    obtain ⟨hl, -⟩ := BC.LftSet.mem_filterLe.mp hm
    exact absurd hl hn
  have key : ∀ n, ∀ {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      (∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      (∀ η ∈ v.hidden, some η ∈ Α → η ∉ Γ.live → some η ∈ Α') →
      sizeOf v < n → v.WellFormed D Δ Γ Α' allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α Α' allowDead hwf hΑ hhid hsize
        omega
    | succ n ih =>
        intro v Α Α' allowDead hwf hΑ hhid hsize
        have hΑ' : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ := hΑ
        cases v with
        | lit q lv => trivial
        | fnPtr _ _ _ _ => exact hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 hΑ hhid (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih hwfInner hΑ hhid (by simp_all; omega),
              htype.retarget_alpha hΑ', hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                (∀ η ∈ Values.hidden vs, some η ∈ Α → η ∉ Γ.live → some η ∈ Α') →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf hhid (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (BC.LftSet.filterLe_retarget hΑ) (fun _ _ hm hn => hfilt hm hn)
                (by simp at hsize; omega),
              hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab,
              ih hc (BC.LftSet.filterLe_retarget hΑ) (fun _ _ hm hn => hfilt hm hn)
                (by simp at hsize; omega),
              hcp, hpf, hs.retarget_alpha hΑ',
              hh, hvis, hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, hres,
              hs.retarget_alpha (BC.LftSet.filterLe_retarget hΑ), hc, hpin, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1,
              ih hwf.2.2.1 hΑ hhid (by simp at hsize; omega), hwf.2.2.2.retarget_alpha hΑ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 hΑ hhid (by simp at hsize; omega),
              hwf.2.2.retarget_alpha hΑ'⟩
        | cyclicResLoan =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ', hwf.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hwf.1,
              CyclicCover.retarget hwf.2.1 (BC.LftSet.filterLe_retarget hΑ), hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1.retarget_alpha (BC.LftSet.filterLe_retarget hΑ),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hw⟩ := hwf
                exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇,
                  hf.change_alpha_of_hidden (fun β hβ => Or.inr (hΑ' β hβ))
                    (fun η hη hm hn => Or.inr (hhid η hη hm hn)), hct,
                  ih hw hΑ hhid (by simp at hsize; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.retarget hwf.2.1 hΑ,
              hwf.2.2.1.retarget_alpha hΑ', hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w => exact hwf
        | pinnedMutBorrow _ _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (BC.LftSet.filterLe_retarget hΑ) (fun _ _ hm hn => hfilt hm hn)
                (by simp at hsize; omega),
              hwf.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            refine ⟨ih hwf.1 hΑ hhid (by simp_all; omega), hwf.2.1,
              hwf.2.2.1.retarget_alpha ?_, hwf.2.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
            intro β hβ
            rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
            · exact Or.inl ((BC.Ctx.Le.kill_self Γ (some α₀)).lftDead hdead)
            · exact Or.inr ⟨γ, hγ, (BC.Ctx.Le.kill_self Γ (some α₀)).lftLe hle⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hhid hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 ?_ ?_ hwSize⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl hdead
              · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
                · exact absurd hdeadγ hnd
                · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
                    fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩
            · cases vis with
              | false => exact hΑ
              | true =>
                  intro β hβ
                  rcases Finset.mem_insert.mp hβ with rfl | hβ
                  · exact Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl⟩
                  · rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
                    · exact Or.inl hdead
                    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩
            · intro η hη hm hn
              cases vis with
              | false => exact hhid η hη hm hn
              | true =>
                  rcases Finset.mem_insert.mp hm with heq | hm
                  · exact heq ▸ Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hhid η hη hm hn)
        | shrBorrow _ _ _ _ _ => exact hwf
        | deadShrBorrow _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hw⟩ := hwf
                exact ⟨h₁, h₂, h₃, h₄,
                  hf.change_alpha_of_hidden (fun β hβ => Or.inr (hΑ' β hβ))
                    (fun η hη hm hn => Or.inr (hhid η hη hm hn)), hct,
                  ih hw hΑ hhid (by simp at hsize; omega)⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hhid hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1.change_alpha_of_hidden (fun β hβ => Or.inr (hΑ' β hβ))
                    (fun η hη hm hn => Or.inr (hhid η hη hm hn)), hwf.2.1,
                  ih hwf.2.2.1 hΑ hhid (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs ζ φ =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat, htype, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                (∀ η ∈ Values.hidden vs, some η ∈ Α → η ∉ Γ.live → some η ∈ Α') →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat,
              fun hc' k hk hk' => (htype hc' k hk hk').retarget_alpha (fun β hβ =>
                (hΑ' β hβ).imp (BC.LftDead.kill_mono ζ)
                  (fun ⟨γ, hγ, hle⟩ => ⟨γ, hγ, BC.LftLe.kill_mono ζ hle⟩)),
              listKey vs hvs (fun η hη => hhid η (List.mem_append_right _ hη)) hvsSize,
              hwfa⟩
        | variants T idx τs vs V =>
            obtain ⟨hnone, hfields, hvs⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                (∀ η ∈ Values.hidden vs, some η ∈ Α → η ∉ Γ.live → some η ∈ Α') →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            exact ⟨hnone, hfields, listKey vs hvs hhid hvsSize⟩
  exact key (sizeOf v + 1) h hΑ hhid (Nat.lt_succ_self _)

/-- `Value.WellFormed.change_alpha_of_hidden` for a value whose hidden lifetimes are live:
    no lifetime of `Α` dropped as dead is one of them. -/
theorem Value.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha_of_hidden hΑ (fun η hη _ hn => absurd (hHL η hη) hn)


/-- The filter below `μ` of `Α` retargets to `Α` whatever the hidden lifetimes of the value:
    it only drops live lifetimes. -/
theorem Value.WellFormed.of_filterLe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ (BC.LftSet.filterLe Γ μ Α) allowDead) :
    v.WellFormed D Δ Γ Α allowDead :=
  h.change_alpha_of_hidden BC.LftSet.filterLe_retarget_self
    (fun _ _ hm hn => absurd (BC.LftSet.mem_filterLe.mp hm).1 hn)

/-- **Relaxing the enclosing shared-loan set upwards.** The special case of
    `Value.WellFormed.change_alpha` in which no lifetime is dropped: every
    lifetime of `Α` is replaced by one above it in `Α'`. -/
theorem Value.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ)) hHL

/-- Well-formedness only ever *weakens* as the enclosing shared-loan set grows:
    the set is tested positively, by the hidden shared loan's subsumption side
    condition. -/
theorem Value.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hsub : Α ⊆ Α') :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha_of_hidden (fun β hβ => Or.inr ⟨β, hsub hβ, BC.LftLe.refl⟩)
    (fun _ _ hm _ => hsub hm)

/-- A value well formed with no enclosing shared loan is well formed at any
    `Α`. -/
theorem Value.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ ∅ allowDead) :
    v.WellFormed D Δ Γ Α allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A value all of whose enclosing shared loans are dead is well formed at `∅`,
    **at either mode**: since the clause demands a *live* justifier, a dead
    enclosing loan justifies nothing, so deleting it costs nothing. -/
theorem Value.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β)
    (hHL : v.HiddenLive Γ) :
    v.WellFormed D Δ Γ ∅ allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ)) hHL

/-- The list counterpart of `Value.WellFormed.change_alpha`. -/
theorem Values.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : ∀ η ∈ Values.hidden vs, η ∈ Γ.live) :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih =>
      exact ⟨h.1.change_alpha hΑ fun η hη => hHL η (List.mem_append_left _ hη),
        ih h.2 fun η hη => hHL η (List.mem_append_right _ hη)⟩

/-- The list counterpart of `Value.WellFormed.relax_alpha`. -/
theorem Values.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hHL : ∀ η ∈ Values.hidden vs, η ∈ Γ.live) :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ)) hHL

/-- The list counterpart of `Value.WellFormed.mono_alpha`. -/
theorem Values.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hsub : Α ⊆ Α') :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_alpha hsub, ih h.2⟩

/-- The list counterpart of `Value.WellFormed.of_empty_alpha`. -/
theorem Values.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ ∅ vs allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- The list counterpart of `Value.WellFormed.to_empty_alpha`. -/
theorem Values.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β)
    (hHL : ∀ η ∈ Values.hidden vs, η ∈ Γ.live) :
    Values.WellFormed D Δ Γ ∅ vs allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ)) hHL


/-- LLBCα forgettability is preserved by lifetime-context weakening, provided the weakening
    kills no hidden lifetime of the value that is live in `Γ`: the fields of a folded value are
    checked in `Γ ∪ {η⃗, ζ ≤ η⃗}`, where a hidden lifetime killed by the weakening would be
    revived without its constraints. -/
theorem Forgettable.mono_of_hidden {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hrev : ∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  induction h generalizing Γ' with
  | var hv hconstraint => exact .var hv hconstraint
  | lit hv => exact .lit hv
  | deadMutBorrow hv hsub => exact .deadMutBorrow hv (hsub.mono (hΓΓ'.kill _))
  | mutLoan hv hbc => exact .mutLoan hv (hbc.mono hΓΓ')
  | cyclicMutLoan hv hbc => exact .cyclicMutLoan hv (hbc.mono hΓΓ')
  | cyclicMutBorrow hv hsub _ ih =>
      subst hv
      exact .cyclicMutBorrow rfl (hsub.mono hΓΓ') (ih hΓΓ' hrev).change_alpha_inside
  | pinnedMutBorrow hv hsub _ ih =>
      subst hv
      exact .pinnedMutBorrow rfl (hsub.mono (hΓΓ'.kill _)) (ih hΓΓ' hrev).change_alpha_inside
  | virtualMutLoan hv hbc _ ih =>
      subst hv
      exact .virtualMutLoan rfl (hbc.mono hΓΓ') (ih hΓΓ' hrev)
  | fakeMutLoan hv hallow _ ih =>
      subst hv
      exact .fakeMutLoan rfl (hallow.imp_right hΓΓ'.lftDead) (ih hΓΓ' hrev)
  | shrLoan hv hvis _ ih =>
      subst hv
      refine .shrLoan rfl (fun hv => ?_) (ih hΓΓ' hrev)
      rcases hvis hv with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (hΓΓ'.lftDead hdead))
      · exact Or.inr (Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle⟩)
  | shrBorrow hv => exact .shrBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | resLoan hv ht _ hf ih =>
      subst hv
      exact .resLoan rfl (ht.mono (hΓΓ'.kill _)) (ih hΓΓ' hrev).change_alpha_inside
        (hf.mono hΓΓ')
  | resBorrow hv hf => exact .resBorrow hv (hf.mono hΓΓ')
  | activatedResLoan hv hf _ ih =>
      subst hv
      exact .activatedResLoan rfl (hf.mono (hΓΓ'.kill _)) (ih hΓΓ' hrev)
  | activatedResBorrow hv hf _ ih =>
      subst hv
      exact .activatedResBorrow rfl (hf.mono hΓΓ') (ih hΓΓ' hrev)
  | cyclicResLoan hv hf => exact .cyclicResLoan hv (hf.mono hΓΓ')
  | cyclicResBorrow hv hf => exact .cyclicResBorrow hv (hf.mono hΓΓ')
  | box hv _ ih =>
      subst hv
      exact .box rfl (ih hΓΓ' hrev)
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih =>
      subst hv
      exact .tuple rfl (fun i hi => ih i hi hΓΓ' (fun η hη =>
        hrev η (Values.mem_hidden_of_getElem hi hη)))
  | mutBorrow hv hsub _ ih =>
      subst hv
      exact .mutBorrow rfl (hsub.mono (hΓΓ'.kill _)) (ih hΓΓ' hrev).change_alpha_inside
  | @adt Γ Α inside v T T_d n cons αs? τs vs ηs ζ φ Γ_h hv hd hshape hlenτ hm hlenvs hclause
      hΓh _ ih =>
      subst hv hΓh
      simp only [Value.hidden, List.mem_append] at hrev
      have hC := BC.anchorConstraints_longer ζ ηs
      exact .adt rfl hd hshape hlenτ hm hlenvs
        (fun hc => by
          obtain ⟨αs, θ₀, hsome, hlenα, hforget⟩ := hclause hc
          exact ⟨αs, θ₀, hsome, hlenα, hforget.mono hΓΓ'⟩)
        rfl
        (fun k hk => ih k hk
          (BC.Ctx.Le.extend_anchor hΓΓ' (fun η hη => hrev η (Or.inl hη)))
          (fun η hη hlive => by
            rw [BC.LftCtx.mem_extend_live_iff_of_longer hC] at hlive ⊢
            rcases hlive with hlive | hlive
            · exact Or.inl (hrev η (Or.inr (Values.mem_hidden_of_getElem hk hη)) hlive)
            · exact Or.inr hlive))
  | ifThenElse he _ ht ih =>
      subst he
      exact .ifThenElse rfl (ih hΓΓ' hrev) (ht.mono hΓΓ')
  | variants hv _ hbc ih =>
      subst hv
      exact .variants rfl (fun i hi => ih i hi hΓΓ' (fun η hη =>
        hrev η (Values.mem_hidden_of_getElem hi hη))) (hbc.mono hΓΓ')

theorem Values.AnchorsDead.get {Γ : LftCtx} {vs : List Value} (h : Values.AnchorsDead Γ vs) :
    ∀ k (hk : k < vs.length), vs[k].AnchorsDead Γ := by
  induction vs with
  | nil => intro k hk; simp at hk
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hk)

/-- `Forgettable.mono_of_hidden` with the no-revival premise last. -/
theorem Forgettable.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v)
    (hrev : ∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) :
    Forgettable D Δ Γ' Α inside v :=
  h.mono_of_hidden hΓΓ' hrev

/-- Forgettability in `Γ ∪ {hidden(Ω), ∅}` gives forgettability in `Γ^Ω`. -/
theorem Forgettable.hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet}
    {inside : Bool} {v : Value} (h : Forgettable D Δ (Γ.extend Ω.hidden []) Α inside v) :
    Forgettable D Δ (Env.hctx Γ Ω) Α inside v :=
  h.mono (Env.extend_le_hctx Γ Ω) fun η _ hη => (Env.hctx_live_iff Γ Ω η).mpr hη

/-- **Lowering forgettability.** A forgettability derivation in `S` moves to any context `T`
    with fewer live lifetimes and more stored constraints (e.g. `S = Γ ∪ {X, ∅}`, `T = Γ`),
    provided the hidden lifetimes of `v` are live in `S` and its fold anchors are dead in `S`
    (outside bottoms, where Forgettable does not enter): the field context of a folded value
    is then `S` itself, and the corresponding field context of `T` only gains lifetimes of
    `S` and constraints. -/
theorem Forgettable.lower {Δ : TyVarCtx} {S T : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (h : Forgettable D Δ S Α inside v) (hHL : v.HiddenLive S) (hanc : v.AnchorsDead S)
    (hc : S.constraints ⊆ T.constraints) (hl : T.live ⊆ S.live) :
    Forgettable D Δ T Α inside v := by
  induction h generalizing T with
  | var hv hconstraint => exact .var hv hconstraint
  | lit hv => exact .lit hv
  | deadMutBorrow hv hsub =>
      exact .deadMutBorrow hv
        (hsub.mono ((BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)).kill _))
  | mutLoan hv hbc =>
      exact .mutLoan hv (hbc.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | cyclicMutLoan hv hbc =>
      exact .cyclicMutLoan hv
        (hbc.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | cyclicMutBorrow hv hsub _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .cyclicMutBorrow rfl (hsub.mono hle) (ih hHL hanc hc hl).change_alpha_inside
  | pinnedMutBorrow hv hsub _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .pinnedMutBorrow rfl (hsub.mono (hle.kill _)) (ih hHL hanc hc hl).change_alpha_inside
  | virtualMutLoan hv hbc _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .virtualMutLoan rfl (hbc.mono hle) (ih hHL hanc hc hl)
  | fakeMutLoan hv hallow _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .fakeMutLoan rfl (hallow.imp_right hle.lftDead) (ih hHL hanc hc hl)
  | shrLoan hv hvis _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      refine .shrLoan rfl (fun hv => ?_) (ih hHL hanc hc hl)
      rcases hvis hv with hin | hdead | ⟨γ, hγ, hle'⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (hle.lftDead hdead))
      · exact Or.inr (Or.inr ⟨γ, hγ, hle.lftLe hle'⟩)
  | shrBorrow hv => exact .shrBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | resLoan hv ht _ hf ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .resLoan rfl (ht.mono (hle.kill _)) (ih hHL hanc hc hl).change_alpha_inside
        (hf.mono hle)
  | resBorrow hv hf =>
      exact .resBorrow hv (hf.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | activatedResLoan hv hf _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .activatedResLoan rfl (hf.mono (hle.kill _)) (ih hHL hanc hc hl)
  | activatedResBorrow hv hf _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .activatedResBorrow rfl (hf.mono hle) (ih hHL hanc hc hl)
  | cyclicResLoan hv hf =>
      exact .cyclicResLoan hv
        (hf.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | cyclicResBorrow hv hf =>
      exact .cyclicResBorrow hv
        (hf.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | box hv _ ih =>
      subst hv
      exact .box rfl (ih hHL hanc hc hl)
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih =>
      subst hv
      exact .tuple rfl (fun i hi => ih i hi
        (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
        (Values.AnchorsDead.get hanc i hi) hc hl)
  | mutBorrow hv hsub _ ih =>
      subst hv
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      exact .mutBorrow rfl (hsub.mono (hle.kill _)) (ih hHL hanc hc hl).change_alpha_inside
  | @adt Γ Α inside v T' T_d n cons αs? τs vs ηs ζ φ Γ_h hv hd hshape hlenτ hm hlenvs hclause
      hΓh _ ih =>
      subst hv hΓh
      have hle : BC.Ctx.Le _ T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
      have hηs : ∀ η ∈ ηs, η ∈ Γ.live := fun η hη => hHL η (List.mem_append_left _ hη)
      have hS := BC.LftCtx.extend_anchor_eq_of_live hηs hanc.1
      have hC := BC.anchorConstraints_longer ζ ηs
      exact .adt rfl hd hshape hlenτ hm hlenvs
        (fun hc' => by
          obtain ⟨αs, θ₀, hsome, hlenα, hforget⟩ := hclause hc'
          exact ⟨αs, θ₀, hsome, hlenα, hforget.mono hle⟩)
        rfl
        (fun k hk => ih k hk
          (by
            rw [hS]
            exact fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
          (by
            rw [hS]
            exact Values.AnchorsDead.get hanc.2 k hk)
          (by
            rw [hS]
            exact fun c hc' => BC.LftCtx.constraints_subset_extend_of_longer hC (hc hc'))
          (fun x hx => by
            rw [hS]
            rcases (BC.LftCtx.mem_extend_live_iff_of_longer hC).mp hx with hx | hx
            · exact hl hx
            · exact hηs x hx))
  | ifThenElse he _ ht ih =>
      subst he
      exact .ifThenElse rfl (ih hHL hanc hc hl)
        (ht.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))
  | variants hv _ hbc ih =>
      subst hv
      exact .variants rfl (fun i hi => ih i hi
        (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
        (Values.AnchorsDead.get hanc i hi) hc hl)
        (hbc.mono (BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)))

/-- The (*) conditions survive a change between two contexts deriving the same
    orderings (each a weakening of the other): both contexts have the same live
    lifetimes, and so do their extensions by the opened constraints `C₀`. -/
theorem FnPtrStar.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Ty} {τs : List BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) : FnPtrStar D Δ Γ' f_d τ_fn_0 τs := by
  obtain ⟨hval, hfresh⟩ := h
  have liveOf : ∀ {A B : LftCtx}, BC.Ctx.Le B A → ∀ a, BC.LftLive A a → BC.LftLive B a := by
    intro A B hBA a ha
    by_contra hn
    cases hBA.2 a hn with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hd =>
        cases hdeq
        exact hd ha
  have hlive := liveOf hΓ'Γ
  have hlive' := liveOf hΓΓ'
  have hlfts : Γ'.lifetimes = Γ.lifetimes := by
    ext x
    rw [BC.LftCtx.mem_lifetimes_iff_live, BC.LftCtx.mem_lifetimes_iff_live]
    exact ⟨hlive' x, hlive x⟩
  refine ⟨fun τ hτ => (hval τ hτ).mono hlive, ?_⟩
  intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
  have hγ₀ : γ ∉ Γ := fun h => hγ (hlive γ h)
  obtain ⟨βs, τ'_j, hfr, hinst, hw, hmove, hcopy, hforget⟩ :=
    hfresh n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
  have hβ : ∀ {A : LftCtx}, A.lifetimes = Γ.lifetimes → ∀ β ∈ βs, β ∉ A.live := by
    intro A hA β hβ hl
    refine hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ?_)))
    rw [← hA, BC.LftCtx.mem_lifetimes_iff_live]
    exact hl
  have hext := hΓΓ'.extend (hβ rfl) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hext' := hΓ'Γ.extend (hβ hlfts) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hend := replaceDead_congr (γ := γ) (fun a => ⟨hext'.lftDead, hext.lftDead⟩) τ_j
  exact ⟨βs, τ'_j, by rwa [hlfts], hinst.trans hend.symm, hw, hmove, hcopy,
    fun hc => (hforget hc).mono (BC.Ctx.Le.freshBelow hext (liveOf hext') γ)⟩

/-- The signature condition survives a change between two contexts deriving the
    same orderings: they have the same lifetimes and the same dead lifetimes. -/
theorem FnPtrSig.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {allowDead : Bool} {f_d : BC.FunDecl} {τs : List BC.Ty} {τ_fn : BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) : FnPtrSig D Δ Γ' allowDead f_d τs τ_fn := by
  have liveOf : ∀ {A B : LftCtx}, BC.Ctx.Le B A → ∀ a, BC.LftLive A a → BC.LftLive B a := by
    intro A B hBA a ha
    by_contra hn
    cases hBA.2 a hn with
    | emptyDead hdeq => cases hdeq
    | dead hdeq hd =>
        cases hdeq
        exact hd ha
  have hlfts : Γ'.lifetimes = Γ.lifetimes := by
    ext x
    rw [BC.LftCtx.mem_lifetimes_iff_live, BC.LftCtx.mem_lifetimes_iff_live]
    exact ⟨liveOf hΓΓ' x, liveOf hΓ'Γ x⟩
  have hdead : ∀ α : Option Lifetime, BC.LftDead Γ' α ↔ BC.LftDead Γ α := by
    intro α
    constructor
    · intro hd
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact hΓ'Γ.2 _ hn
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
    · intro hd
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact hΓΓ'.2 _ hn
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
  have hendLft : Γ'.endLft = Γ.endLft := by
    funext α
    simp only [BC.LftCtx.endLft, hdead]
  have hend : BC.Ty.endDeadLifetimes Γ' = BC.Ty.endDeadLifetimes Γ := by
    funext τ
    simp only [BC.Ty.endDeadLifetimes, hdead]
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hv⟩ := h
  refine ⟨n, C, τs_fn, τ', hτ, βs, κs, by rwa [hlfts], hlen, hs.mono hΓΓ', ?_⟩
  rw [hendLft, hend]
  exact hv.mono (liveOf hΓ'Γ)

/-- Context change between two contexts deriving the same orderings preserves the
    well-formedness of a function pointer, in both modes. -/
theorem Value.WellFormed.fnPtr_mono_equiv {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hdead : ∀ α : Option Lifetime, BC.LftDead Γ' α ↔ BC.LftDead Γ α := by
    intro α
    constructor
    · intro hd
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact hΓ'Γ.2 _ hn
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
    · intro hd
      cases hd with
      | dead hdeq hn =>
          cases hdeq
          exact hΓΓ'.2 _ hn
      | emptyDead hdeq =>
          cases hdeq
          exact (.emptyDead rfl)
  have hend : BC.Ty.endDeadLifetimes Γ' = BC.Ty.endDeadLifetimes Γ := by
    funext τ
    simp only [BC.Ty.endDeadLifetimes, hdead]
  refine Value.WellFormed.fnPtr_of_star hf hwf
    ((hwf.fnPtr_sig0 hf).mono_equiv hΓΓ' hΓ'Γ)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono_equiv hΓΓ' hΓ'Γ) ?_
    (hwf.fnPtr_pin.1.mono hΓΓ')
  rw [hend]
  exact hstar.mono_equiv hΓΓ' hΓ'Γ

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included). -/
theorem not_mem_lifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : BC.Ty)
    (h : x ∉ τ.lifetimes) : x ∉ (τ.mapOptLifetimes g).lifetimes := by
  have hv : ∀ a : Option BC.LftVar, x ∉ BC.LftVar.freeLifetimes a →
      x ∉ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  have hC : ∀ C : List BC.LftVarConstraint, x ∉ BC.LftVarConstraint.lifetimes C →
      x ∉ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [BC.LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (BC.LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (BC.LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List BC.Ty), (∀ τ ∈ τs, x ∉ τ.lifetimes →
      x ∉ (τ.mapOptLifetimes g).lifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ →
      x ∉ (τs.map (BC.Ty.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (BC.Tys.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using BC.Ty.induct with
  | lit | var | symbolic => simp [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes]
  | tuple τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢; simp
  | adt T αs τs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [BC.LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [BC.LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes] at h ⊢
      exact hlist υs ihυ h
  | variants T τs V _ ihV =>
      rw [BC.Ty.mapOptLifetimes_variants]
      intro hm
      obtain ⟨υs, hυs, υ, hυ, hxυ⟩ := BC.Ty.mem_lifetimes_variants.mp hm
      obtain ⟨υs₀, hυs₀, rfl⟩ := BC.Variants.some_mem_map_optMap.mp hυs
      obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ
      exact ihV υs₀ hυs₀ υ₀ hυ₀ (fun h' => h (BC.Ty.mem_lifetimes_variants.mpr
        ⟨υs₀, hυs₀, υ₀, hυ₀, h'⟩)) hxυ
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.lifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- **Forgettability along a lifetime map, for any type.** The variant of
    `BC.Forgettable.mapLive` which does not require the lifetimes of the type to be
    live: the derivation is instantiated through the declaration binding the live
    lifetimes of `Ξ` (`BC.lftDecl`), so that the dead lifetimes of `Ξ` are sent to
    `∅` and the live ones along `σ`, which must send the constraints of `Ξ` to valid
    orderings of `Γ`. -/
theorem forgettable_mapKeep {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ Γ : LftCtx} {inside : Bool} {τ : BC.Ty} (σ : Lifetime → Lifetime)
    (hc : ∀ c ∈ Ξ.constraints, BC.LftLe Γ (some (σ c.shorter)) (some (σ c.longer)))
    (ha : τ.WellFormed D Δ) (h : BC.Forgettable D Δ Ξ ∅ inside τ) :
    BC.Forgettable D Δ Γ ∅ inside
      (τ.mapOptLifetimes (fun α => (BC.keepIn Ξ.live α).map σ)) := by
  let F := Ξ.live
  let αs : List (Option Lifetime) := F.toList.map (fun β => some (σ β))
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.bind ((BC.lftDecl F).lftArg αs)) := by
    intro α hα
    cases hα with
    | emptyDead hα₀ =>
        subst hα₀
        exact .emptyDead rfl
    | @dead a hα₀ hn =>
        subst hα₀
        show BC.LftDead Γ ((BC.lftDecl F).lftArg αs a)
        rw [BC.lftDecl_lftArg_none hn]
        exact .emptyDead rfl
  have hlft : BC.LftSubstOk (BC.lftDecl F) αs Ξ Γ := by
    refine ⟨?_, hdead⟩
    intro α β hl
    induction hl with
    | refl he => exact .reflOld (congrArg (·.bind ((BC.lftDecl F).lftArg αs)) he)
    | @assum a b hcon =>
        show BC.LftLe Γ ((BC.lftDecl F).lftArg αs a) ((BC.lftDecl F).lftArg αs b)
        rw [BC.lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).1,
          BC.lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).2]
        exact hc _ hcon
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead hd)
  have hok : BC.SubstOk D Δ Δ (BC.lftDecl F) αs [] Ξ Γ :=
    ⟨hlft, fun a hfa => by rw [BC.lftDecl_tyArg]; exact .var rfl hfa, by simp [BC.lftDecl],
      fun v hv => by simp at hv,
      fun a ha => Or.inr ha⟩
  rw [← BC.Ty.mapOptLifetimes_id τ] at h ha
  have hs := BC.Forgettable.substDeclCS (T_d := BC.lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
  have hαs : (αs.map BC.LftVar.ofOpt).map (·.map (BC.LftVar.shift 0)) =
      αs.map BC.LftVar.ofOpt :=
    BC.LftVar.map_map_ofOpt_shift 0 αs
  have hk : ∀ x, (BC.lftDecl F).substLftVar (αs.map BC.LftVar.ofOpt)
      (BC.LftVar.mapFree (fun α => α) x) =
      BC.LftVar.mapFree (fun α => (BC.keepIn Ξ.live α).map σ) x := by
    have hval : ∀ o : Option Lifetime,
        (BC.lftDecl F).substLftVar (αs.map BC.LftVar.ofOpt) (BC.LftVar.ofOpt o) =
          BC.LftVar.ofOpt ((BC.keepIn Ξ.live o).map σ) := by
      intro o
      cases o with
      | none => rfl
      | some a =>
          by_cases haF : a ∈ F
          · have hk : BC.keepIn Ξ.live (some a) = some a := by
              simp only [BC.keepIn, Option.bind_some]
              exact if_pos haF
            simp only [BC.LftVar.ofOpt, BC.TypeDecl.substLftVar, hk, Option.map_some]
            rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl, BC.lftDecl_lftArg haF]
            rfl
          · have hk : BC.keepIn Ξ.live (some a) = none := by
              simp only [BC.keepIn, Option.bind_some]
              exact if_neg haF
            simp only [BC.LftVar.ofOpt, BC.TypeDecl.substLftVar, hk, Option.map_none,
              Option.map_some]
            rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl, BC.lftDecl_lftArg_none haF]
            rfl
    intro x
    rcases x with _ | (a | b)
    · exact hval none
    · exact hval (some a)
    · rfl
  rwa [Finset.image_empty, BC.mapOptLifetimes_substDecl hαs hk] at hs

/-- Ending the dead lifetimes of a weaker context after those of a context whose
    dead lifetimes (among those of the type) are dead in it is ending them at once. -/
theorem endDead_endDead_of {A B : LftCtx} {τ : BC.Ty}
    (h : ∀ x ∈ τ.lifetimes, BC.LftDead B (some x) → BC.LftDead A (some x)) :
    (τ.endDeadLifetimes B).endDeadLifetimes A = τ.endDeadLifetimes A := by
  unfold BC.Ty.endDeadLifetimes
  rw [BC.Ty.mapOptLifetimesNoLayout_comp]
  refine mapOptNoLayout_congr_lifetimes (by simp [BC.LftDead.emptyDead rfl]) τ (fun x hx => ?_)
  by_cases hB : BC.LftDead B (some x)
  · simp [Function.comp, hB, h x hx hB, BC.LftDead.emptyDead rfl]
  · simp only [Function.comp, if_neg hB]

open Classical in
/-- **The (*) conditions survive any context weakening** `Γ ≤ Γ'`, the type arguments
    being ended in `Γ'` (`doc/Proofs/llbca.typ`, § Function pointers). The `γ`-clause at a target `γ` is obtained
    from the source clause at a lifetime `γ₀` fresh for everything, the opened
    lifetimes `β⃗` being re-chosen fresh for `Γ'` and `γ`: with `E = Γ ∪ {β⃗, C₀}` and
    `E' = Γ' ∪ {β⃗, C₀}`, the source instance is mapped along
    `σ = (γ₀ and the lifetimes live in E and dead in E') ↦ γ`, the lifetimes dead in
    `E_γ₀` being sent to `∅` (`forgettable_mapKeep`). Every constraint of `E_γ₀` is
    sent to a fact of `E'_γ`. -/
theorem FnPtrStar.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Ty} {τs : List BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) :
    FnPtrStar D Δ Γ' f_d τ_fn_0 (τs.map (BC.Ty.endDeadLifetimes Γ')) := by
  obtain ⟨hval, hfresh⟩ := h
  refine ⟨?_, ?_⟩
  · -- validity
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact BC.Ty.ValidLifetimes.endDead (fun _ _ h => h) (hval u hu)
  -- the `γ`-clause
  intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
  obtain ⟨u, hu, rfl⟩ : ∃ u, τs[j]? = some u ∧ τ_j = u.endDeadLifetimes Γ' := by
    rw [List.getElem?_map] at hj
    cases hu : τs[j]? with
    | none => simp [hu] at hj
    | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hj
        exact ⟨u, rfl, hj.symm⟩
  have hulive := BC.Ty.lifetimes_allLive (hval u (List.mem_of_getElem? hu))
  obtain ⟨hCv, -, -⟩ := BC.Ty.lifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  rw [← heq] at hCv
  have hγΓ' : γ ∉ Γ'.live := hγ
  -- the source lifetime `γ₀`
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists (Γ.lifetimes ∪ Γ'.lifetimes ∪ {γ}) 1
  obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs.1
  have hγ₀X := hγs.not_mem (List.mem_singleton_self γ₀)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or,
    BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
  obtain ⟨⟨hγ₀Γ, hγ₀Γ'⟩, hγ₀γ⟩ := hγ₀X
  obtain ⟨βs₀, v₀, hfr₀, hinst₀, hw₀, hmove₀, hcopy₀, hforget₀⟩ :=
    hfresh n C₀ τs_fn τ' heq γ₀ hγ₀Γ j u hu
  obtain ⟨βs, v, hfr, hinst, hvv₀, hw, hmove, hcopy, hforget⟩ := gammaClause_rechoose hD
    (Δ := Δ.toBC) (Γ := Γ) (γ := γ₀) (X := τ_fn_0.lifetimes ∪ v₀.lifetimes)
    (Γ'.lifetimes ∪ {γ}) (P := f_d.varIsForget j = true)
    (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
    (by rwa [← Finset.union_assoc]) hinst₀ hw₀ hmove₀ hcopy₀ hforget₀
  have hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ≠ γ₀ ∧ β ∉ τ_fn_0.lifetimes ∧ β ∉ v.lifetimes ∧
      β ∉ Γ'.live ∧ β ≠ γ := by
    intro β hβ
    have := hfr.not_mem hβ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or,
      BC.LftCtx.mem_lifetimes_iff_live] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2.1, fun h => this.1.2.2 (hvv₀ β h), this.2.1,
      this.2.2⟩
  set E := Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE
  set E' := Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE'
  have hEE' : BC.Ctx.Le E E' := hΓΓ'.extend (fun β hb => (hβ β hb).1) _
  have hEsub : ∀ x ∈ E.live, x ∈ Γ.live ∨ x ∈ βs := fun x hx => BC.LftCtx.mem_extend_live hx
  have hE'sub : ∀ x ∈ E'.live, x ∈ Γ'.live ∨ x ∈ βs :=
    fun x hx => BC.LftCtx.mem_extend_live hx
  have hγ₀E : γ₀ ∉ E.live := fun h' => (hEsub γ₀ h').elim hγ₀Γ (fun hb => (hβ γ₀ hb).2.1 rfl)
  have hγE' : γ ∉ E'.live := fun h' => (hE'sub γ h').elim hγΓ' (fun hb => (hβ γ hb).2.2.2.2.2 rfl)
  -- the map
  let σ : Lifetime → Lifetime := fun x => if x = γ₀ ∨ (x ∈ E.live ∧ x ∉ E'.live) then γ else x
  have hσγ₀ : σ γ₀ = γ := if_pos (Or.inl rfl)
  have hσdead : ∀ x ∈ E.live, x ∉ E'.live → σ x = γ := fun x hx hx' => if_pos (Or.inr ⟨hx, hx'⟩)
  have hσlive : ∀ x ∈ E'.live, σ x = x := fun x hx => if_neg (by
    rintro (rfl | ⟨-, h'⟩)
    · exact (hE'sub _ hx).elim (fun h' => hγ₀Γ' h') (fun hb => (hβ _ hb).2.1 rfl)
    · exact h' hx)
  have hσ : ∀ x ∈ E.live, σ x = if x ∈ E'.live then x else γ := by
    intro x hx
    by_cases hx' : x ∈ E'.live
    · rw [if_pos hx', hσlive x hx']
    · rw [if_neg hx', hσdead x hx hx']
  -- the instance: the source one, mapped along `σ`, the dead lifetimes of `E_γ₀` being ended
  let F := (E.freshBelow γ₀).live
  have hγ₀F : γ₀ ∈ F := Finset.mem_insert_self _ _
  have hEF : ∀ x ∈ E.live, x ∈ F := fun x hx => Finset.mem_insert_of_mem hx
  let φ : Option Lifetime → Option Lifetime := fun α => (BC.keepIn F α).map σ
  have hφ : ∀ a ∈ F, φ (some a) = some (σ a) := fun a ha => by
    simp only [φ, BC.keepIn, Option.bind_some, if_pos ha, Option.map_some]
  have hφγ₀ : φ (some γ₀) = some γ := by rw [hφ γ₀ hγ₀F, hσγ₀]
  have hφE : ∀ a ∈ E.live, φ (some a) = some (if a ∈ E'.live then a else γ) := fun a ha => by
    rw [hφ a (hEF a ha), hσ a ha]
  have h₁ : (u.endDeadLifetimes Γ').endDeadLifetimes E' = u.endDeadLifetimes E' := by
    refine endDead_endDead_of (fun x hx hd => BC.LftDead.some_iff.mpr (fun hl => ?_))
    rcases hE'sub x hl with h' | h'
    · exact BC.LftDead.some_iff.mp hd h'
    · exact (hβ x h').1 (hulive x hx)
  have hinst' : v.mapOptLifetimes φ =
      BC.Ty.replaceDead E' γ (u.endDeadLifetimes Γ') := by
    rw [← BC.replaceDead_endDead_of (K := E') (fun _ h => h) (u.endDeadLifetimes Γ'), h₁,
      BC.replaceDead_endDead_of (fun _ h => h) u, hinst]
    refine BC.replaceDead_mapOpt_eq u hφγ₀ (fun x _ => ?_)
    by_cases hxE : x ∈ E.live
    · have hnd : ¬ BC.LftDead E (some x) := fun hd => BC.LftDead.some_iff.mp hd hxE
      simp only [BC.LftCtx.replaceDead, if_neg hnd]
      rw [hφE x hxE]
      by_cases hx' : x ∈ E'.live
      · have hnd' : ¬ BC.LftDead E' (some x) := fun hd => BC.LftDead.some_iff.mp hd hx'
        simp only [if_pos hx', if_neg hnd']
      · have hd' : BC.LftDead E' (some x) := BC.LftDead.some_iff.mpr hx'
        simp only [if_neg hx', if_pos hd']
    · have hd : BC.LftDead E (some x) := BC.LftDead.some_iff.mpr hxE
      have hd' : BC.LftDead E' (some x) := hEE'.lftDead hd
      simp only [BC.LftCtx.replaceDead, if_pos hd, if_pos hd', hφγ₀]
  -- every constraint of `E_γ₀` is sent to a fact of `E'_γ`
  have hbelow : ∀ l ∈ E.live, BC.LftLe (E'.freshBelow γ) (some γ) (some (σ l)) := by
    intro l hl
    by_cases hl' : l ∈ E'.live
    · rw [hσlive l hl']
      exact BC.LftLe.freshBelow_fresh hl'
    · rw [hσdead l hl hl']
      exact .refl
  have hc : ∀ c ∈ (E.freshBelow γ₀).constraints,
      BC.LftLe (E'.freshBelow γ) (some (σ c.shorter)) (some (σ c.longer)) := by
    intro c hc
    change c ∈ E.constraints ∪ E.live.image (fun l => (⟨γ₀, l⟩ : BC.LftConstraint)) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨hs, hl⟩ := E.liveValid c hc
      by_cases hs' : c.shorter ∈ E'.live
      · have hle := hEE'.1 c hc
        have hl' : c.longer ∈ E'.live := by
          by_contra hn
          exact BC.LftDead.some_iff.mp ((BC.LftDead.some_iff.mpr hn).leDead hle) hs'
        rw [hσlive _ hs', hσlive _ hl']
        exact BC.LftLe.freshBelow_of_live hle hs'
      · rw [hσdead _ hs hs']
        exact hbelow _ hl
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      rw [hσγ₀]
      exact hbelow l hl
  -- every lifetime of the source instance is `γ₀` or live in `E`
  have hφv : ∀ α ∈ v.lifetimes, ∃ β, φ (some α) = some β := by
    intro α hα
    rw [hinst] at hα
    rcases BC.lifetimes_replaceDead hα with rfl | ⟨-, hnd⟩
    · exact ⟨σ α, hφ α hγ₀F⟩
    · refine ⟨σ α, hφ α (hEF α ?_)⟩
      by_contra hn
      exact hnd (BC.LftDead.some_iff.mpr hn)
  refine ⟨βs, v.mapOptLifetimes φ, ⟨hfr.1, hfr.2.1, ?_⟩, hinst',
    BC.Ty.wellFormed_mapOptLifetimes hD _ hw,
    fun hm => BC.Ty.Moveable.mapOpt rfl _ (hmove hm),
    fun hc' => BC.Copyable.mapOpt (hcopy hc') hφv,
    fun hc' => forgettable_mapKeep hD σ hc hw (hforget hc')⟩
  -- freshness: the opened lifetimes do not occur in the source instance, and `σ` only
  -- produces `γ` or lifetimes of `Γ'`
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  intro hx hm
  obtain ⟨-, -, hxF, hxv, hxΓ', hxγ⟩ := hβ x hx
  simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · exact hxΓ' hm
  · exact hxγ hm
  · exact hxF hm
  · refine not_mem_lifetimes_mapOpt (fun o ho => ?_) v hxv hm
    rcases o with _ | a
    · simp [φ, BC.keepIn] at ho
    · by_cases ha : a ∈ F
      · rw [hφ a ha] at ho
        injection ho with ho
        by_cases hca : a = γ₀ ∨ (a ∈ E.live ∧ a ∉ E'.live)
        · simp only [σ, if_pos hca] at ho
          exact absurd ho.symm hxγ
        · simp only [σ, if_neg hca] at ho
          rw [ho]
      · simp [φ, BC.keepIn, ha] at ho

/-- Context weakening preserves the well-formedness of a function pointer, in both
    modes. In the strict mode no lifetime dies (`hDeadBack`), which the signature
    condition needs; the (*) conditions survive any weakening (`FnPtrStar.mono`), the
    type arguments being ended in `Γ'` (in the strict mode they are valid in `Γ'`, so
    ending them changes nothing). -/
theorem Value.WellFormed.fnPtr_mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  obtain ⟨f_d', hf', hlτ, -, -, -, -, -, -, -, hwfs, -⟩ := id hwf
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  refine Value.WellFormed.fnPtr_of_star hf hwf
    ((hwf.fnPtr_sig0 hf).mono hD hf hlτ hwfs hΓΓ' hDeadBack)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hD hΓΓ'
      (hwfs τ_j (List.mem_of_getElem? hj)) (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pin.1.mono hΓΓ')
  · exact Finset.mem_union_right _ (BC.Tys.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  have hS : (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ') else τs) =
      (if allowDead then τs.map (BC.Ty.endDeadLifetimes Γ) else τs).map
        (BC.Ty.endDeadLifetimes Γ') := by
    cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hstar ⊢
        exact (fnPtrArgs_endDead_self fun τ hτ =>
          (hstar.1 τ hτ).mono (live_of_deadBack (hDeadBack rfl))).symm
    | true =>
        simp only [if_true, List.map_map, Function.comp_def]
        exact List.map_congr_left fun τ _ =>
          (endDead_endDead_of fun x _ hd => hΓΓ'.lftDead hd).symm
  rw [hS]
  exact hstar.mono hD hΓΓ'

/-- Frozen LLBCα values remain frozen when the frozen set grows. -/
theorem Value.Frozen.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.Frozen Γ) :
    v.Frozen Γ' := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hΓΓ' hα
  have key : ∀ n, ∀ {v : Value}, v.Frozen Γ →
      sizeOf v < n → v.Frozen Γ' := by
    intro n
    induction n with
    | zero =>
        intro v h hsize
        omega
    | succ n ih =>
        intro v h hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.1 τ hτ),
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih h.1 (by simp at hsize; omega), BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
        | var name v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2 τ hmem)⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ' h.1, hopt h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              ih h.2.2.2.2 (by simp_all; omega)⟩
        | deadMutBorrow _ _ _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2⟩
            | some v =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2.1,
                  ih h.2.2.2.2.2 (by simp at hsize; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`, so there is
            -- nothing to transport.
            exact h.elim
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2.1,
              ih h.2.2.2.2.2 (by simp_all; omega)⟩
        | pinnedMutBorrow _ _ _ _ _ _ v =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              ih h.2.2.2.2 (by simp_all; omega)⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              ih h.2.2.1 (by simp_all; omega),
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2.2 τ hmem)⟩
        | fakeMutLoan _ v =>
            exact ⟨hopt h.1, ih h.2 (by simp_all; omega)⟩
        | shrLoan _ _ v =>
            exact ⟨h.1.imp id hopt, ih h.2 (by simp_all; omega)⟩
        | resLoan =>
            obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := h
            exact ⟨hΓΓ' ha₀, hopt ha, hΓΓ' hb₀, hopt hb,
              ih hc (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | resBorrow =>
            obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hs⟩ := h
            exact ⟨hΓΓ' ha₀, hΓΓ' ha, hΓΓ' hb₀, hopt hb,
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
              BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | activatedResLoan =>
            obtain ⟨ha, hb, hv, hp, hc, hf⟩ := h
            exact ⟨hopt ha, hopt hb, ih hv (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hc,
              BCValueAllFrozenDeep.mono hΓΓ' hf⟩
        | activatedResBorrow =>
            obtain ⟨ha, hb, hv, hp, hf⟩ := h
            exact ⟨hopt ha, hopt hb, ih hv (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf⟩
        | cyclicResLoan =>
            obtain ⟨hb₀, hb, hc, hf, hs⟩ := h
            exact ⟨hΓΓ' hb₀, hΓΓ' hb, ih hc (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | cyclicResBorrow =>
            obtain ⟨hb₀, hb, hf₀, hf, hp, hs⟩ := h
            exact ⟨hΓΓ' hb₀, hopt hb, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
              BCValueAllFrozenDeep.mono hΓΓ' hf, BCValueAllFrozenDeep.mono hΓΓ' hp,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              hopt h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2⟩
        | deadShrBorrow _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
            | some v =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
                  ih h.2.2.2 (by simp at hsize; omega)⟩
        | box v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot vopt τ =>
            cases vopt with
            | none => trivial
            | some v =>
                change v.Frozen Γ at h
                apply ih h
                have hvBound :
                    sizeOf v + 1 ≤ sizeOf (Value.bot (some v) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt _ _ _ αs τs vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf vs < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨listKey vs h.1 ?_, ?_⟩
            · simp only [Value.adt.sizeOf_spec] at hsize
              omega
            · intro hc
              obtain ⟨αs, θ₀, hsome, hlfts, htypes, hθ⟩ := h.2 hc
              exact ⟨αs, θ₀, hsome, fun α hα => hopt (hlfts α hα),
                fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (htypes τ hτ),
                BCValueAllFrozenDeep.mono hΓΓ' hθ⟩
        | variants T idx τs vs V =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf vs < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨listKey vs h.1 ?_, BCValueAllFrozenDeep.mono hΓΓ' h.2⟩
            simp only [Value.variants.sizeOf_spec] at hsize
            omega
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- Value well-formedness is preserved by lifetime-context weakening.

    The shared-loan clause requires a hidden loan's justifier to be *live*, and
    that is an *anti*-monotone condition: a weakening may kill lifetimes,
    turning a legal live justifier into a dead one. At the permissive mode the
    loan then falls back on the deadness disjunct — killing the justifier kills
    the loan's own lifetime too, by `Lft-Le-Dead` — so the extra premise
    `hDeadBack`, which says the weakening kills nothing, is only needed at the
    strict mode. -/
theorem Value.WellFormed.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hrev : ∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hfilt : ∀ {w : Value} {μ : Option Lifetime} {Α : BC.LftSet} {allowDead : Bool},
      (∀ η ∈ w.hidden, η ∈ Γ.live → η ∈ Γ'.live) →
      w.WellFormed D Δ Γ' (BC.LftSet.filterLe Γ μ Α) allowDead →
      w.WellFormed D Δ Γ' (BC.LftSet.filterLe Γ' μ Α) allowDead := by
    intro w μ Α allowDead hrev hw
    refine hw.change_alpha_of_hidden (BC.LftSet.filterLe_ctxLe_retarget hΓΓ')
      (fun η hη hm hn => ?_)
    obtain ⟨hl, -⟩ := BC.LftSet.mem_filterLe.mp hm
    exact absurd (hrev η hη hl) hn
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      (∀ η ∈ v.hidden, η ∈ Γ.live → η ∈ Γ'.live) →
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hDeadBack hrev hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hDeadBack hrev hwf hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hDeadBack hrev hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ', hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget, hcopy⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hrev hwfInner (by simp_all; omega),
              htype.mono hΓΓ', hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono_of_hidden hΓΓ' hrev, hcopy⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                (∀ η ∈ Values.hidden vs, η ∈ Γ.live → η ∈ Γ'.live) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hh hwf hsize
                  exact ⟨ih hDeadBack (fun η hη => hh η (List.mem_append_left _ hη)) hwf.1
                      (by simp at hsize; omega),
                    ihTail (fun η hη => hh η (List.mem_append_right _ hη)) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            exact listKey vs hrev hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ',
              hfilt hrev (ih hDeadBack hrev hwf.2.2.2.1 (by simp_all; omega)), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              hfilt hrev (ih hDeadBack hrev hc (by simp at hsize; omega)), hcp, hpf,
              hs.mono hΓΓ',
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.mono hΓΓ',
                (hh hv).2.2.mono_of_hidden hΓΓ' hrev⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono hΓΓ', hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hrev hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2.mono hΓΓ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hDeadBack hrev hwf.2.1 (by simp at hsize; omega),
              hwf.2.2.mono hΓΓ'⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ',
              ih (fun h => absurd h (by simp)) hrev hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.1.mono_of_hidden hΓΓ' hrev, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.mono hΓΓ',
              (hwf.2.2.2.2.1.mono hΓΓ').retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  hwf.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.1,
                  trivial⟩
            | some v =>
                obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hw⟩ := hwf
                exact ⟨h₁, hΓΓ'.lftDead h₂, h₃, h₄, h₅.mono hΓΓ', h₆.mono hΓΓ', h₇,
                  hf.mono hΓΓ' hrev, hct, ih hDeadBack hrev hw (by simp at hsize; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              ih (fun h => absurd h (by simp)) hrev hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.2.2⟩
        | pinnedMutBorrow _ _ _ _ _ _ v =>
            exact ⟨hwf.1.mono hΓΓ', hwf.2.1, hwf.2.2.1.mono hΓΓ',
              hfilt hrev (ih (fun h => absurd h (by simp)) hrev hwf.2.2.2.1 (by simp_all; omega)),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hΓΓ'.lftDead hwf.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hrev hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (hΓΓ'.kill _),
              hwf.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.1.mono_of_hidden hΓΓ' hrev,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (v := v) hDeadBack hrev hwf
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α v =>
            have hvSize : sizeOf v < n := by
              have hvBound :
                  sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih hDeadBack hrev hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ' γ
              · by_cases hAD : allowDead = true
                · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
                · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.mono hΓΓ',
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ', hwf.2.2.2.1,
                  trivial⟩
            | some v =>
                obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hw⟩ := hwf
                exact ⟨hΓΓ'.lftDead h₁, h₂, h₃.mono hΓΓ', h₄, hf.mono hΓΓ' hrev, hct,
                  ih hDeadBack hrev hw (by simp at hsize; omega)⟩
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (v := v) hDeadBack hrev hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.mono_of_hidden hΓΓ' hrev, hwf.2.1,
                  ih hDeadBack hrev hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs ζ φ =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨T_d, hd, hshape, hα, hτ, hn, hc, hnc, hlen, hcompat, htype, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                (∀ η ∈ Values.hidden vs, η ∈ Γ.live → η ∈ Γ'.live) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hh hwf hsize
                  exact ⟨ih hDeadBack (fun η hη => hh η (List.mem_append_left _ hη)) hwf.1
                      (by simp at hsize; omega),
                    ihTail (fun η hη => hh η (List.mem_append_right _ hη)) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨T_d, hd, hshape,
              (fun αs θ₀ he => let h := hα αs θ₀ he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hΓΓ'⟩), hτ, hn, hc, hnc, hlen, hcompat,
              fun hc' k hk hk' => (htype hc' k hk hk').mono (hΓΓ'.kill _),
              listKey vs (fun η hη => hrev η (List.mem_append_right _ hη)) hvs hvsSize, hwfa⟩
        | variants T idx τs vs V =>
            obtain ⟨hnone, hfields, hvs⟩ := hwf
            have listKey : ∀ vs : List Value,
                (∀ η ∈ Values.hidden vs, η ∈ Γ.live → η ∈ Γ'.live) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro _ hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hh hwf hsize
                  exact ⟨ih hDeadBack (fun η hη => hh η (List.mem_append_left _ hη)) hwf.1
                      (by simp at hsize; omega),
                    ihTail (fun η hη => hh η (List.mem_append_right _ hη)) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            exact ⟨hnone, hfields, listKey vs hrev hvs hvsSize⟩
  exact key (sizeOf v + 1) hDeadBack hrev hwf (Nat.lt_succ_self _)

/-- **Lowering well-formedness** (permissive mode) from `S` to a context `T` with fewer live
    lifetimes and more stored constraints, retargeting the enclosing shared-loan set in `T`.
    The hidden lifetimes of `v` are live in `S` and its fold anchors are dead in `S` (outside
    bottoms). The fields of an ADT value are checked in the ambient context, so no revival
    happens outside the Forgettable premises; those at `∅` lower by `Forgettable.lower`. The
    Forgettable premise of a bottom is lowered by `Forgettable.lower` and
    `Forgettable.change_alpha_of_hidden` when its content has dead anchors and no hidden lifetime
    of `Α` is lost; otherwise by `hbot`. -/
theorem Value.WellFormed.lower {D : BC.DeclCtx} {Δ : TyVarCtx} {S T : LftCtx}
    (hD : D.WellFormed) (hc : S.constraints ⊆ T.constraints) (hl : T.live ⊆ S.live)
    (hfr : S.frozen ⊆ T.frozen)
    (hbot : ∀ {Α Α' : BC.LftSet} {inside : Bool} {w : Value}, BC.AlphaRetarget T Α Α' →
      w.HiddenLive S →
      ¬ (w.AnchorsDead S ∧ ∀ η ∈ w.hidden, some η ∈ Α → η ∉ T.live → some η ∈ Α') →
      Forgettable D Δ S Α inside w → Forgettable D Δ T Α' inside w)
    {Α Α' : BC.LftSet} {v : Value}
    (hwf : v.WellFormed D Δ S Α true) (hΑ : BC.AlphaRetarget T Α Α')
    (hHL : v.HiddenLive S) (hanc : v.AnchorsDead S) :
    v.WellFormed D Δ T Α' true := by
  have hle : BC.Ctx.Le S T := BC.Ctx.Le.of_subset hc fun _ hx => .dead rfl fun h => hx (hl h)
  have hfilt : ∀ {μ : Option Lifetime} {Α Α' : BC.LftSet}, BC.AlphaRetarget T Α Α' →
      BC.AlphaRetarget T (BC.LftSet.filterLe S μ Α) (BC.LftSet.filterLe T μ Α') := by
    intro μ Α Α' hΑ β hβ
    rcases BC.LftSet.filterLe_ctxLe_retarget hle β hβ with hdead | ⟨γ, hγ, hβγ⟩
    · exact Or.inl hdead
    · rcases BC.LftSet.filterLe_retarget hΑ γ hγ with hdead | ⟨δ, hδ, hγδ⟩
      · exact Or.inl (hdead.leDead hβγ)
      · exact Or.inr ⟨δ, hδ, hβγ.trans hγδ⟩
  have lowerF : ∀ {Α Α' : BC.LftSet} {inside : Bool} {w : Value}, BC.AlphaRetarget T Α Α' →
      w.HiddenLive S → Forgettable D Δ S Α inside w → Forgettable D Δ T Α' inside w := by
    intro Α Α' inside w hΑ hHLw hf
    by_cases hgood : w.AnchorsDead S ∧
        ∀ η ∈ w.hidden, some η ∈ Α → η ∉ T.live → some η ∈ Α'
    · exact (hf.lower hHLw hgood.1 hc hl).change_alpha_of_hidden
        (fun β hβ => Or.inr (hΑ β hβ))
        (fun η hη hm hn => Or.inr (hgood.2 η hη hm hn))
    · exact hbot hΑ hHLw hgood hf
  /- Outside bottoms (`b = false`) the anchors are dead, and a premise at `∅` lowers directly. -/
  have lowerZ : ∀ {b inside : Bool} {w : Value}, (b = false → w.AnchorsDead S) →
      w.HiddenLive S → Forgettable D Δ S ∅ inside w → Forgettable D Δ T ∅ inside w := by
    intro b inside w hanc hHLw hf
    cases b with
    | false => exact hf.lower hHLw (hanc rfl) hc hl
    | true => exact lowerF BC.AlphaRetarget.same hHLw hf
  have key : ∀ n, ∀ {b : Bool} {v : Value} {Α Α' : BC.LftSet},
      v.WellFormed D Δ S Α true → BC.AlphaRetarget T Α Α' →
      v.HiddenLive S → (b = false → v.AnchorsDead S) →
      sizeOf v < n → v.WellFormed D Δ T Α' true := by
    intro n
    induction n with
    | zero =>
        intro b v Α Α' hwf hΑ hHL hanc hsize
        omega
    | succ n ih =>
        intro b v Α Α' hwf hΑ hHL hanc hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact (Value.WellFormed.fnPtr_mono hD hle (fun h => absurd h (by simp)) hwf
              ).change_alpha_of_hidden (Α' := Α') hΑ (fun _ hη => by simp [Value.hidden] at hη)
        | ifThenElse s b w τ_i_0 τ =>
            exact ⟨ih hwf.1 hΑ hHL hanc (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hle, hwf.2.2.2.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ, hforget, hcopy⟩ := hwf
            exact ⟨τ, hlookup, ih hwfInner hΑ hHL hanc (by simp_all; omega),
              (htype.mono hle).retarget_alpha hΑ, hvalueFrozen.mono hfr, hwfτ,
              fun hconstraint => lowerZ hanc hHL (hforget hconstraint), hcopy⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ S Α vs true → (∀ η ∈ Values.hidden vs, η ∈ S.live) →
                (b = false → Values.AnchorsDead S vs) → sizeOf vs < n + 1 →
                Values.WellFormed D Δ T Α' vs true := by
              intro vs
              induction vs with
              | nil => intro _ _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh ha hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (fun hb => (ha hb).1) (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (fun hb => (ha hb).2) (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf hHL hanc (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hle.lftLe hwf.1, fun hvis => hle.lftDead (hwf.2.1 hvis),
              (hwf.2.2.1.mono hle).retarget_alpha hΑ, hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hle.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hle,
              ih hwf.2.2.2.1 (hfilt hΑ) hHL hanc (by simp_all; omega), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hcw, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hle.lftLe ha, hle.lftLe hb, hle.lftLe hab,
              ih hcw (hfilt hΑ) hHL hanc (by simp at hsize; omega), hcp, hpf,
              (hs.mono hle).retarget_alpha hΑ,
              fun hv => ⟨hle.lftDead (hh hv).1, (hh hv).2.1.mono hle,
                lowerZ hanc hHL (hh hv).2.2⟩,
              fun hv => hle.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hcw, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hle.lftLe ha, hle.lftLe hb, hle.lftLe hab,
              fun hr => hle.lftDead (hres hr),
              (hs.mono hle).retarget_alpha (hfilt hΑ), hcw, hpin.mono hle, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hle.lftDead hwf.1, hwf.2.1,
              ih hwf.2.2.1 hΑ hHL hanc (by simp at hsize; omega),
              (hwf.2.2.2.mono hle).retarget_alpha hΑ⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 hΑ hHL hanc (by simp at hsize; omega),
              (hwf.2.2.mono hle).retarget_alpha hΑ⟩
        | cyclicResLoan =>
            exact ⟨hle.lftLe hwf.1, fun hv => hle.lftDead (hwf.2.1 hv),
              (hwf.2.2.1.mono hle).retarget_alpha hΑ,
              ih hwf.2.2.2.1 BC.AlphaRetarget.same hHL hanc (by simp at hsize; omega),
              lowerZ hanc hHL hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hle.lftLe hwf.1,
              (CyclicCover.mono hle (fun h => absurd h (by simp)) hwf.2.1).retarget (hfilt hΑ),
              hwf.2.2.1, hwf.2.2.2.1.mono hle,
              (hwf.2.2.2.2.1.mono hle).retarget_alpha (hfilt hΑ),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ wopt =>
            cases wopt with
            | none =>
                exact ⟨hwf.1, hle.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  hwf.2.2.2.2.1.mono hle, hwf.2.2.2.2.2.1.mono hle, hwf.2.2.2.2.2.2.1, trivial⟩
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hw⟩ := hwf
                have hHLw : w.HiddenLive S := hHL
                exact ⟨h₁, hle.lftDead h₂, h₃, h₄, h₅.mono hle, h₆.mono hle, h₇,
                  lowerF hΑ hHLw hf, hct,
                  ih (b := true) hw hΑ hHLw (fun h => absurd h (by simp))
                    (by simp at hsize; omega)⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hle.lftDead (hwf.1 hvis),
              (CyclicCover.mono hle (fun h => absurd h (by simp)) hwf.2.1).retarget hΑ,
              (hwf.2.2.1.mono hle).retarget_alpha hΑ, hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w =>
            exact ⟨hwf.1, hle.lftDead hwf.2.1, hwf.2.2.1.mono hle,
              ih hwf.2.2.2.1 BC.AlphaRetarget.same hHL hanc (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hle,
              hwf.2.2.2.2.2.2.2.1.mono hle, hwf.2.2.2.2.2.2.2.2⟩
        | pinnedMutBorrow _ _ _ _ _ _ w =>
            exact ⟨hwf.1.mono hle, hwf.2.1, hwf.2.2.1.mono hle,
              ih hwf.2.2.2.1 (hfilt hΑ) hHL hanc (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hle.lftDead hwf.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ _ w _ _ =>
            exact ⟨ih hwf.1 hΑ hHL hanc (by simp_all; omega), hle.lftLe hwf.2.1,
              (hwf.2.2.1.mono (hle.kill _)).retarget_alpha (hΑ.kill (some α₀)),
              (hwf.2.2.2.1.mono hle).retarget_alpha hΑ,
              lowerZ hanc hHL hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ S Α true at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hHL hanc hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 ?_ hHL hanc hwSize⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hαγ, hnd⟩
              · exact Or.inl ⟨hdead.1, hle.lftDead hdead.2⟩
              · by_cases hdγ : BC.LftDead T γ
                · exact Or.inl ⟨rfl, BC.LftDead.leDead hdγ (hle.lftLe hαγ)⟩
                · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hγδ⟩
                  · exact absurd hdeadγ hdγ
                  · exact Or.inr ⟨δ, hδ, (hle.lftLe hαγ).trans hγδ,
                      fun hdδ => hdγ (BC.LftDead.leDead hdδ hγδ)⟩
            · cases vis with
              | false => exact hΑ
              | true => exact hΑ.insert_le (BC.LftLe.reflOld rfl)
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hle.lftLe hwf.1, hwf.2.1.mono hle, hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ wopt =>
            cases wopt with
            | none =>
                exact ⟨hle.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hle, hwf.2.2.2.1, trivial⟩
            | some w =>
                obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hw⟩ := hwf
                have hHLw : w.HiddenLive S := hHL
                exact ⟨hle.lftDead h₁, h₂, h₃.mono hle, h₄, lowerF hΑ hHLw hf, hct,
                  ih (b := true) hw hΑ hHLw (fun h => absurd h (by simp))
                    (by simp at hsize; omega)⟩
        | box w =>
            change w.WellFormed D Δ S Α true at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hHL hanc hwSize
        | bot wopt _ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                have hHLw : w.HiddenLive S := hHL
                exact ⟨lowerF hΑ hHLw hwf.1, hwf.2.1,
                  ih (b := true) hwf.2.2.1 hΑ hHLw (fun h => absurd h (by simp))
                    (by simp_all; omega), hwf.2.2.2⟩
        | adt T' n? cons αs τs vs ηs ζ φ =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨T_d, hd, hshape, hα, hτ, hn, hcons, hnc, hlen, hcompat, htype, hvs, hwfa⟩ :=
              hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ S Α vs true → (∀ η ∈ Values.hidden vs, η ∈ S.live) →
                (b = false → Values.AnchorsDead S vs) → sizeOf vs < n + 1 →
                Values.WellFormed D Δ T Α' vs true := by
              intro vs
              induction vs with
              | nil => intro _ _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh ha hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (fun hb => (ha hb).1) (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (fun hb => (ha hb).2) (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨T_d, hd, hshape,
              (fun αs θ₀ he => let h := hα αs θ₀ he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hle⟩), hτ, hn, hcons, hnc, hlen, hcompat,
              fun hc' k hk hk' => ((htype hc' k hk hk').mono (hle.kill _)).retarget_alpha
                (hΑ.kill ζ),
              listKey vs hvs (fun η hη => hHL η (List.mem_append_right _ hη)) (fun hb => (hanc hb).2)
                hvsSize,
              hwfa⟩
        | variants T' idx τs vs V =>
            obtain ⟨hnone, hfields, hvs⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ S Α vs true → (∀ η ∈ Values.hidden vs, η ∈ S.live) →
                (b = false → Values.AnchorsDead S vs) → sizeOf vs < n + 1 →
                Values.WellFormed D Δ T Α' vs true := by
              intro vs
              induction vs with
              | nil => intro _ _ _ _; trivial
              | cons w ws ihTail =>
                  intro hws hh ha hsz
                  exact ⟨ih hws.1 hΑ (fun η hη => hh η (List.mem_append_left _ hη))
                      (fun hb => (ha hb).1) (by simp at hsz; omega),
                    ihTail hws.2 (fun η hη => hh η (List.mem_append_right _ hη))
                      (fun hb => (ha hb).2) (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            exact ⟨hnone, hfields, listKey vs hvs hHL hanc hvsSize⟩
  exact key (sizeOf v + 1) (b := false) hwf hΑ hHL (fun _ => hanc) (Nat.lt_succ_self _)
theorem subtypeSequence.baseToLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    BC.Subtype D Δ.toBC Γ Α τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl
  | cons τ τs ih => exact BC.Subtype.trans h.1 (ih h.2)

private theorem subtypeSequence.ofAppend {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty}
    {τs τs' : List BC.Ty}
    (h : subtypeSequence D Δ Γ Α τ_f (τs ++ τs')) :
    subtypeSequence D Δ Γ Α (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => exact h
  | cons τ τs ih => exact ih h.2

theorem subtypeSequence.prefixLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty}
    {τs τs' : List BC.Ty} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) (latestFuture τ_f τs') := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact subtypeSequence.baseToLatest h
  | cons τ τs ih => exact ih h.2

/-- The shape of the latest future is the shape of the base type. Unlike
`subtypeSequence.baseToLatest` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem subtypeSequence.latestFuture_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty}
    {τs : List BC.Ty} (h : subtypeSequence D Δ Γ Α τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simp only [latestFuture]
      exact (ih h.2).trans (BC.Subtype.toShape h.1).symm

/-- Shape-only counterpart of `subtypeSequence.prefixLatest`. -/
theorem subtypeSequence.prefixLatest_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Ty}
    {τs τs' : List BC.Ty} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    (latestFuture τ_f τs).shape = (latestFuture τ_f τs').shape := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact (subtypeSequence.latestFuture_shape h).symm
  | cons τ τs ih =>
      simp only [latestFuture]
      exact ih h.2

/-- LLBC^α shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeVT.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value} {τ : BC.Ty}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ' v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono hΓΓ')
  | symbolicElim hv hτ hs ih => exact .symbolicElim hv hτ (ih hΓΓ')
  | symbolicSubtype hv hτ hs ih => exact .symbolicSubtype hv hτ (ih hΓΓ')
  | ifThenElseTrue hv hτ hs hc ih => exact .ifThenElseTrue hv hτ (ih hΓΓ') (hc.mono hΓΓ')
  | ifThenElseFalse hv hτ hc hs ih => exact .ifThenElseFalse hv hτ (hc.mono hΓΓ') (ih hΓΓ')
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.mono hΓΓ')
  | tuple hv hτ hlen _ ih =>
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ')
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hcompat.mono hΓΓ') (ih hΓΓ')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
  | pinnedMutBorrow hv hτ hα hcompat _ ih =>
      exact .pinnedMutBorrow hv hτ (hΓΓ'.lftLe hα) (hcompat.mono hΓΓ') (ih hΓΓ')
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono hΓΓ')
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono hΓΓ')
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hshared.mono hΓΓ')
  | resLoan hv ha hb hp hi hmem hs ih =>
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (ih hΓΓ') hmem (hs.mono hΓΓ')
  | resBorrow hv ha hb hmem hf hs =>
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono hΓΓ') (hs.mono hΓΓ')
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono hΓΓ')
  | cyclicResBorrow hv ht hb hmem hf hc =>
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono hΓΓ') (hc.mono hΓΓ')
  | activatedResLoan hv ht hd hp hc hi ih =>
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp (hc.mono hΓΓ') (ih hΓΓ')
  | activatedResBorrow hv ht hi ih =>
      exact .activatedResBorrow hv ht (ih hΓΓ')
  | activatedResLoanSkip hv hi ih => exact .activatedResLoanSkip hv (ih hΓΓ')
  | activatedResBorrowSkip hv hi ih => exact .activatedResBorrowSkip hv (ih hΓΓ')
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ')
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΓ')
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΓ')
  | shrLoan hv hτ _ ih =>
      exact .shrLoan hv hτ (ih hΓΓ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΓ')
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΓ')
  | deadMutBorrowEnter hv _ ih => exact .deadMutBorrowEnter hv (ih hΓΓ')
  | deadShrBorrowEnter hv _ ih => exact .deadShrBorrowEnter hv (ih hΓΓ')
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ (hΓΓ'.lftDead hdead) hcompat
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ (hΓΓ'.lftDead hdead) hcompat
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΓ')
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (hΓΓ'.kill _))
  | shrLoanRight hτ _ ih =>
      exact .shrLoanRight hτ (ih hΓΓ')
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf (ih hΓΓ')
  | resBorrowRight hτ hinner ih =>
      exact .resBorrowRight hτ (ih hΓΓ')
  | adt hv hτ hd hlenα hlenτ hcompat hm hη hσ hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hη hσ hlen (fun k hk => ih k hk hΓΓ')
  | folded hv hne hs => exact .folded hv hne (hs.mono hΓΓ')
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hlen (fun k hk => ih k hk hΓΓ')
  | variants hv hτ hd hlenτ hcompat hV' hlk hlen _ hσ hlenm hcm ih =>
      exact .variants hv hτ hd hlenτ hcompat hV' hlk hlen (fun k hk => ih k hk hΓΓ') hσ hlenm hcm
  | consVariants hv hτ hd hlenτ hcompat hV' hlk hlen _ hσ hlenm hcm ih =>
      exact .consVariants hv hτ hd hlenτ hcompat hV' hlk hlen (fun k hk => ih k hk hΓΓ') hσ
        hlenm hcm
  | variantsAdt hv hτ hd hlenα hlenτ hcompat hm hex hσ hlen _ ih =>
      exact .variantsAdt hv hτ hd hlenα hlenτ hcompat hm hex hσ hlen (fun k hk => ih k hk hΓΓ')
  | variantsCons hv hτ hlenτ hcompat hlen _ ih =>
      exact .variantsCons hv hτ hlenτ hcompat hlen (fun k hk => ih k hk hΓΓ')

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Values.MutLoansLive.pointwise {Γ : LftCtx} :
    ∀ (vs vs' : List Value) (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length),
        vs[i].MutLoansLive Γ → vs'[i].MutLoansLive Γ) →
      Values.MutLoansLive Γ vs → Values.MutLoansLive Γ vs' := by
  intro vs
  induction vs with
  | nil =>
      intro vs' hlen _ _
      cases vs' with
      | nil => trivial
      | cons v vs => simp at hlen
  | cons v vs ihTail =>
      intro vs' hlen hpoint h
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact ⟨hpoint 0 (by simp) h.1,
            ihTail vs' hlen
              (fun i hi hlive => hpoint (Nat.succ i) (by simp; omega) hlive)
              h.2⟩

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Value.MutLoansLive.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ) (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.MutLoansLive Γ := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ v v' _ =>
      v.MutLoansLive Γ → v'.MutLoansLive Γ)
  case fnPtr => intros; subst_vars; trivial
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs ht ih h
      subst he₀; subst he₁
      exact ih h
  case refl =>
    intro _ Λ v v' hv h
    subst v'
    exact h
  case transRule =>
    intro _ Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ h
    exact ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro _ Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hinner ih h
    subst v
    subst v'
    exact ih h
  case cyclicMutBorrow =>
    intros
    subst_vars
    assumption
  case pinnedMutBorrow =>
    intros
    subst_vars
    assumption
  case shrBorrow =>
    intros
    subst_vars
    trivial
  case deadMutBorrow =>
    intro _ Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hv hv' _ _ _ h
    subst v
    subst v'
    cases v? with
    | none => trivial
    | some w => exact h
  case deadShrBorrow =>
    intro _ Λ v v' α β τ₀ τ τ' v? hv hv' _ _ h
    subst v
    subst v'
    cases v? with
    | none => trivial
    | some w => exact h
  case mutLoan =>
    intro _ Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead h
    subst v
    subst v'
    exact hα.live h
  case cyclicMutLoan =>
    intros
    subst_vars
    trivial
  case virtualMutLoan =>
    intro _ Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hinner hseq hbase
      hforget ih h
    subst v
    subst v'
    change v_inner.MutLoansLive Γ at h
    exact ih h
  case fakeMutLoan =>
    intro _ Λ v v' v_inner v'_inner α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih h
    subst v
    change v_inner.MutLoansLive Γ at h
    have hmll : ∀ i (hi : i ≤ (τ_f :: τs).length),
        vl[i].MutLoansLive Γ := by
      intro i hi
      induction i with
      | zero =>
          rw [hfirst]
          exact h
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastMll :=
      hmll (τ_f :: τs).length (Nat.le_refl _)
    rw [hlast] at hlastMll
    exact hlastMll
  case fakeMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α hv hdead hinner ih h
    subst v
    exact ih h
  case shrLoan =>
    intro _ Λ v v' v_inner v'_inner _ _ ℓ α β
      hv hv' hα _ hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanDeadLeft =>
    intro _ Λ v v' v_inner _ ℓ α hv hdead hinner ih h
    subst v
    exact ih h
  case box =>
    intro _ Λ v v' v_inner v'_inner hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case tuple =>
    intro _ Λ v v' vs vs' hv hv' hlen hsubs ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case adt =>
    intros
    rename_i hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih h
    subst hv
    subst hv'
    exact Values.MutLoansLive.pointwise _ _ hlen (fun i hi => ih i hi) h
  case variants =>
    intro _ Λ v v' T T_d n τs τs' vs vs' V V' σ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case consVariants =>
    intro _ Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ _ hlen _ ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case variantsCons =>
    intro _ Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ hlen _ ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case variantsAdt =>
    intro _ Λ v v' T T_d n τs τs' αs' σ vs vs' V hv hv' _ _ hlen _ _ _ _ _ _ _ ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case bot =>
    intro _ Λ v v' v_inner v'_inner τ hv hv' hinner
      hforget hcompat ih h
    subst v
    subst v'
    exact ih h
  case mutBorrowDeadRight =>
    intro _ Λ v v' v'_inner α τ_p τ_c hv' hdead hinner hforget hpc hcompat ih h
    subst v'
    exact ih h
  case shrBorrowDeadRight =>
    intro _ Λ v v' v'_inner α τ hv' hdead hinner hforget hcompat ih h
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro _ Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih h
    subst v
    subst v'
    exact ih h
  case deadMutBorrowValue =>
    intro _ Λ v v' v_inner w_inner α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hαβ hp hc
      hinner hforget hinnerCompat ih h
    subst v
    subst v'
    exact ih h
  case deadShrBorrowValue =>
    intro _ Λ v v' v_inner w_inner α β τ₀ τ τ' hv hv' hαβ hτ
      hinner hforget hinnerCompat ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hinner hforget hbase hseq ih h
    subst v
    subst v'
    exact ih h
  case fakeMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanRight =>
    intro _ Λ v v' v_inner v'_inner _ ℓ α hv hv' hfresh
      _ _ hinner ih h
    subst v
    subst v'
    exact ih h
  case resLoan =>
    intros
    subst_vars
    apply_assumption
    assumption
  case resBorrow => intros; subst_vars; trivial
  case cyclicResLoan =>
    intros
    subst_vars
    assumption
  case cyclicResBorrow => intros; subst_vars; trivial
  case activatedResLoan =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResBorrow =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResLoanLeft =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResBorrowLeft =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResLoanRight =>
    intros
    subst_vars
    assumption
  case activatedResBorrowRight =>
    intros
    subst_vars
    assumption

theorem latestFuture_mem (τ_f : BC.Ty) (τs : List BC.Ty) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- The latest view of a well-formed view sequence is well formed. -/
theorem latestFuture_bcWellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {b : BC.Ty}
    {τs : List BC.Ty} (hb : b.WellFormed D Δ) (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture b τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem b τs) with h | h
  · rw [h]; exact hb
  · exact hτs _ h

/-- **The BC conversion of a well-formed LLBCα value is a well-formed BC type.**
This is exactly what the `BC.Ty.WellFormed` conjuncts of `Value.WellFormed`
are for: every BC type an LLBCα value carries is well formed, and the remaining
obligations of the converted type are the LLBCα-specific ones the definition
already records. -/
theorem Value.WellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    BC.Ty.WellFormedL D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → BC.Ty.WellFormedL D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | fnPtr f τs τ_fn => simpa only [Value.toBC] using Value.WellFormed.fnPtr_visible hwf
        | lit q lv =>
            cases q with
            | none => simp [Value.toBC]
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp [Value.toBC]
                | true => simp [Value.toBC]
        | ifThenElse s b v τ_i_0 τ =>
            have hv := ih hwf.1 (by simp at hsize; omega)
            cases b with
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1.symm, hwf.2.1.toL, hv⟩
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Ty.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1, hv, hwf.2.1.toL⟩
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            simpa only [Value.toBC, BC.Ty.WellFormedL.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Ty.WellFormedL D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons v vs ihTail =>
                  intro hwf hsize w hw
                  rcases List.mem_cons.mp hw with rfl | hmem
                  · exact ih hwf.1 (by simp at hsize; omega)
                  · exact ihTail hwf.2 (by simp at hsize; omega) w hmem
            simp only [Value.toBC, BC.Ty.WellFormedL.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case wraps the loan's latest future view in a BC
               mutable loan; `toBC`'s hidden-ML case exposes that view directly. Both
               images are well formed for the same reason. -/
            have hlatest : BC.Ty.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.1).toL
              · exact (hwf.2.2.2.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            have hcompat := hwf.2.1
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            refine ⟨?_, hwf.2.2.2.2.toL, ih hwf.2.2.2.1 (by simp_all; omega)⟩
            exact hcompat.symm
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
            replace hwf := Value.WellFormed.deadMutBorrow_iff.mp hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.2.1.toL, hwf.2.2.2.1.toL⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            /- Exactly as for `mutLoan`: the visible image is the BC mutable
               loan over the latest future view, the hidden image is that view
               itself. -/
            have hlatest : BC.Ty.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.1).toL
              · exact (hwf.2.2.2.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- A cyclic mutable borrow converts like a dead one: BC sees the
               stored promise/current pair only. -/
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.2.2.2.1.toL, hwf.2.2.2.2.2.1.toL⟩
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
            /- BC sees the stored promise/current pair only. -/
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.2.1, hwf.2.2.2.2.1.toL, hwf.2.2.2.2.2.1.toL⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact (hwf.2.2.2.2.2.1).toL
            · exact (hwf.2.2.2.2.2.2 _ hmem).toL
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
              omega)
        | shrLoan vis ℓ α v =>
            /- `toBC`'s visible-SL case wraps the converted content in a BC shared
               loan; `toBC`'s hidden-SL case exposes that content directly. Both
               images are well formed for the same reason. -/
            have hinner : BC.Ty.WellFormedL D Δ.toBC v.toBC :=
              ih hwf.2 (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Ty.WellFormedL.shrBorrow_iff]
            exact (hwf.2.2.2).toL
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            have hlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hf).toL
              · exact (hts _ hmem).toL
            have hlatestC : (latestFuture τ_f τs).Closed := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact BC.Ty.WellFormed.closed _ hf
              · exact BC.Ty.WellFormed.closed _ (hts _ hmem)
            cases res with
            | false =>
                cases vis with
                | false => simpa only [Value.toBC] using hlatest
                | true => simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hlatest
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.resLoan_iff]
                have hfl := BC.Compat.ofShapeRec hf.toL hlatest (BC.Ty.WellFormed.closed _ hf)
                  hlatestC hs.latestFuture_shape.symm
                exact ⟨hcp.symm, hpf.trans hfl, hp.toL, ih hc (by simp at hsize; omega), hlatest⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            have hlatest : (latestFuture τ_p τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_p τs) with heq | hmem
              · rw [heq]; exact (hp).toL
              · exact (hts _ hmem).toL
            cases res with
            | false =>
                simp only [Value.toBC,
              BC.Ty.WellFormedL.mutBorrow_iff]
                exact ⟨hc.symm, hf.toL, hlatest⟩
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.resBorrow_iff]
                exact ⟨hc, hlatest, hf.toL⟩
        | activatedResLoan =>
            simpa only [Value.toBC] using hwf.2.1.toL
        | activatedResBorrow =>
            simpa only [Value.toBC] using hwf.1.toL
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            have hlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.2.2.1).toL
              · exact (hwf.2.2.2.2.2.2 _ hmem).toL
            cases vis with
            | false => simpa only [Value.toBC] using hlatest
            | true => simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hlatest
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            simp only [Value.toBC,
              BC.Ty.WellFormedL.mutBorrow_iff]
            refine ⟨hwf.2.2.1, hwf.2.2.2.2.2.1.toL, ?_⟩
            rcases List.mem_cons.mp (latestFuture_mem τ_p τs) with heq | hmem
            · rw [heq]; exact (hwf.2.2.2.2.2.2.1).toL
            · exact (hwf.2.2.2.2.2.2.2 _ hmem).toL
        | deadShrBorrow α τ₀ τ v? =>
            replace hwf := Value.WellFormed.deadShrBorrow_iff.mp hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.shrBorrow_iff]
            exact (hwf.2.1).toL
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega)
        | bot v_inner τ =>
            cases v_inner with
            | none =>
                simp only [Value.toBC, BC.Ty.WellFormedL.bot_iff]
                exact (show BC.Ty.WellFormed D Δ.toBC τ from hwf).toL
            | some v =>
                simp only [Value.toBC, BC.Ty.WellFormedL.bot_iff]
                exact (hwf.2.2.2).toL
        | adt T n? cons αs τs vs ηs ζ φ =>
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hmlt, -, -, hlenf, hcompat, -, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Ty.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cons with
            | true =>
                have hnone := hshape.mp rfl
                subst αs
                simp only [↓reduceIte] at hlenf hcompat
                simp only [Value.toBC]
                refine BC.Ty.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hmlt, ?_, ?_⟩, ?_⟩
                · simpa [List.length_map, BC.TypeDecl.fieldTypesExists_replicate_none] using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hc := hcompat k hk' (by omega)
                  simpa only [List.getElem_map, BC.TypeDecl.fieldTypesExists_replicate_none] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | false =>
                cases αs with
                | none => simp at hshape
                | some hdr =>
                    obtain ⟨αs, θ₀⟩ := hdr
                    simp only [Value.toBC, BC.Ty.WellFormedL.adt_iff]
                    exact ⟨⟨T_d, hd, (length_coe αs).trans (hlenα αs θ₀ rfl).1 |>.symm,
                      hlenτ.symm⟩,
                      fun τ hτ => (hwfa τ hτ).toL⟩
        | variants T idx ts vs V =>
            obtain ⟨hnone, ⟨Td, hd, hn, hV, hfs⟩, hvs⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Ty.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            obtain ⟨hargs, ⟨Td', hd', hτlen, hVlen, hlenF, hcomp⟩, hwV⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hVlen
            obtain ⟨hlen, hcompat⟩ := hfs _ rfl
            have hnV : idx < V.length := hVlen ▸ hn
            simp only [Value.toBC]
            rw [BC.Ty.WellFormedL.variants_iff]
            refine ⟨hargs, ⟨Td, hd, hτlen, by rw [List.length_set]; exact hVlen,
              fun m υs hm => ?_, fun m υs hm k hk hk' => ?_⟩, fun υs hυs υ hυ => ?_⟩
            · by_cases hmn : m = idx
              · subst hmn
                rw [BC.Variants.lookup_set_self hnV] at hm
                cases hm
                rw [List.length_map, hlen, BC.TypeDecl.length_fieldTypes]
              · rw [BC.Variants.lookup_set_ne hmn] at hm
                exact hlenF m υs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)
            · by_cases hmn : m = idx
              · subst hmn
                rw [BC.Variants.lookup_set_self hnV] at hm
                cases hm
                have hv : k < vs.length := by simpa only [List.length_map] using hk
                have hc : BC.Compat D vs[k].toBC _ := hcompat k hv (by rw [← hlen]; exact hv)
                simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hc
                simpa only [List.getElem_map] using hc.symm
              · rw [BC.Variants.lookup_set_ne hmn] at hm
                exact hcomp m υs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm) k hk hk'
            · rcases BC.Variants.mem_of_mem_set hυs with hm | he
              · exact hwV υs (BC.Variants.mem_set_of_lookup_none hnone hm) υ hυ
              · cases he
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
                exact hfields k hk
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-! ### Inversion of `Value.WellFormed` at the value shapes carrying an optional
hidden value, where the predicate branches on that option. -/

theorem deadMutBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).WellFormed D Δ Γ Α allowDead) :
    BC.Compat D τ_p τ_c ∧ BC.Ty.WellFormedL D Δ.toBC τ_p ∧
      BC.Ty.WellFormedL D Δ.toBC τ_c :=
  have h := Value.WellFormed.deadMutBorrow_iff.mp h
  ⟨h.1, h.2.2.1.toL, h.2.2.2.1.toL⟩

theorem deadShrBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_b_0 τ_b : BC.Ty} {v? : Option Value}
    (h : (Value.deadShrBorrow α τ_b_0 τ_b v?).WellFormed D Δ Γ Α allowDead) :
    BC.Ty.WellFormedL D Δ.toBC τ_b :=
  (Value.WellFormed.deadShrBorrow_iff.mp h).2.1.toL

theorem bot_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {τ₀ : BC.Ty} {v? : Option Value}
    (h : (Value.bot v? τ₀).WellFormed D Δ Γ Α allowDead) :
    BC.Ty.WellFormedL D Δ.toBC τ₀ := by
  cases v? with
  | none => exact (show BC.Ty.WellFormed D Δ.toBC τ₀ from h).toL
  | some _ => exact (h.2.2.2).toL


/-- Every stored future view of a well-formed concrete mutable loan is a well
    formed BC type. -/
theorem mutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {vis : Bool}
    {allowDead : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_f τ_view : BC.Ty} {τs : List BC.Ty}
    (h : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Ty.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.1).toL
  · exact (h.2.2.2.2 _ hmem').toL

/-- Every stored future view of a well-formed cyclic mutable loan is a well
    formed BC type. -/
theorem cyclicMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {vis : Bool} {allowDead : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {τ_f τ_view : BC.Ty}
    {τs : List BC.Ty}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Ty.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.1).toL
  · exact (h.2.2.2.2 _ hmem').toL

/-- Every stored future view of a well-formed virtual mutable loan is a well
    formed BC type. -/
theorem virtualMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α₀ α : Lifetime} {v : Value} {τ_f τ_view : BC.Ty} {τs : List BC.Ty}
    (h : (Value.virtualMutLoan α₀ α v τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Ty.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.2.2.1).toL
  · exact (h.2.2.2.2.2.2 _ hmem').toL

/-! ### The lifetime-context-independent part of `Value.WellFormed`

`Value.WellFormed` records, at every node, that the BC types the value carries
are well formed in BC. Those conjuncts do not mention the lifetime context,
whereas the surrounding definition does (through `BC.LftLe`, `BC.LftDead`,
`HasType` and `Frozen`). The `EndLifetimes` transport lemmas recurse
through rules such as `SharedSubtype-MutableLoan-Right` that *shrink* the
lifetime context, so they cannot carry `Value.WellFormed` itself; they carry
this projection instead. -/

mutual

/-- Lifetime-context-independent structural information from value WF:
    embedded BC types are well formed, and ADTs retain their cons/list shape,
    declared arities, and layout compatibility. -/
def Value.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ _ => True
  | .var name v =>
      (∃ τ, Δ.types name = some τ ∧ BC.Ty.WellFormed D Δ.toBC τ) ∧
      v.BCWellFormed D Δ
  | .tuple vs => Values.BCWellFormed D Δ vs
  | .mutLoan _ _ _ _ τ_f τs =>
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .mutBorrow _ _ _ _ τ_p v =>
      CompatType D v τ_p ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ v.BCWellFormed D Δ
  | .deadMutBorrow _ _ τ_p τ_c_0 τ_c none =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_c_0
  | .deadMutBorrow _ _ τ_p τ_c_0 τ_c (some v) =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_c_0 ∧ v.BCWellFormed D Δ
  | .cyclicMutLoan _ _ _ _ τ_f τs =>
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ _ _ _ τ_p τ_c_0 τ_c v =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      v.BCWellFormed D Δ ∧ BC.Ty.WellFormed D Δ.toBC τ_c_0
  | .pinnedMutBorrow _ _ _ _ τ_p τ_c v =>
      BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      v.BCWellFormed D Δ
  | .virtualMutLoan _ _ v τ_f τs =>
      v.BCWellFormed D Δ ∧
      BC.Ty.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .fakeMutLoan _ v => v.BCWellFormed D Δ
  | .fnPtr _ τs τ_fn _ =>
      BC.Ty.WellFormed D Δ.toBC τ_fn ∧ ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ
  | .shrLoan _ _ _ v => v.BCWellFormed D Δ
  | .shrBorrow _ _ τ₀ _ τ =>
      BC.Ty.WellFormed D Δ.toBC τ₀ ∧ BC.Ty.WellFormed D Δ.toBC τ
  | .deadShrBorrow _ τ₀ τ none =>
      BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀
  | .deadShrBorrow _ τ₀ τ (some v) =>
      BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀ ∧ v.BCWellFormed D Δ
  | v@(.resLoan _ _ _ _ τ_p v_c _ _ _ τ_f τs) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      CompatType D v_c τ_p ∧ BC.Compat D τ_p τ_f ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.resBorrow _ _ _ _ τ_p τs _ _ _ τ_f) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.activatedResLoan _ _ _ _ _ v_l) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_l.BCWellFormed D Δ
  | v@(.activatedResBorrow _ _ _ _ v_b) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_b.BCWellFormed D Δ
  | v@(.cyclicResLoan _ _ _ _ _ τ_f τs v_c) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      τ_f.WellFormed D Δ.toBC ∧ ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.cyclicResBorrow _ _ _ _ _ τ_f τ_p τs) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧
      τ_f.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | .box v => v.BCWellFormed D Δ
  | .adt T n cons αs? τs vs ηs _ _ =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs' θ'₀, αs? = some (αs', θ'₀) → αs'.length = T_d.lifetimes.length ∧
          (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
            θ'₀ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
            αs₀.length = T_d.lifetimes.length ∧ τs₀.length = T_d.typeVars.length) ∧
          BC.Ty.WellFormed D Δ.toBC θ'₀) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        let τf := T_d.fieldTypesExists n
          (if cons then List.replicate T_d.lifetimes.length none else (αs?.map Prod.fst).getD [])
          τs
          (if cons then List.replicate (T_d.ctorExists n).length none else ηs.map some)
        vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      (∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ) ∧
      Values.BCWellFormed D Δ vs
  | .variants T n τs vs V =>
      BC.Variants.lookup V n = none ∧
      (∃ T_d, D.HasTypeDecl T T_d ∧
        n < T_d.constructors.length ∧
        BC.Ty.WellFormed D Δ.toBC
          (.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))) ∧
        ∀ τf, T_d.fieldTypes n T_d.emptyLftArgs τs = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      Values.BCWellFormed D Δ vs
  | .bot none τ => BC.Ty.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      BC.Ty.WellFormed D Δ.toBC τ ∧ v.BCWellFormed D Δ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.BCWellFormed D Δ ∧ τ.WellFormed D Δ.toBC ∧ CompatType D v τ ∧
        τ_i_0.WellFormed D Δ.toBC

def Values.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.BCWellFormed D Δ ∧ Values.BCWellFormed D Δ vs
end

/-- The BC conjuncts of `Value.BCWellFormed` at a dead mutable borrow, whatever
    its retained value. -/
theorem Value.BCWellFormed.deadMutBorrow_base {Δ : TyVarCtx} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).BCWellFormed D Δ) :
    BC.Compat D τ_p τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_p ∧ BC.Ty.WellFormed D Δ.toBC τ_c ∧
      BC.Ty.WellFormed D Δ.toBC τ_c_0 := by
  cases v? with
  | none => exact h
  | some w => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The BC conjuncts of `Value.BCWellFormed` at a dead shared borrow, whatever
    its retained value. -/
theorem Value.BCWellFormed.deadShrBorrow_base {Δ : TyVarCtx} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v? : Option Value}
    (h : (Value.deadShrBorrow α τ₀ τ v?).BCWellFormed D Δ) :
    BC.Ty.WellFormed D Δ.toBC τ ∧ BC.Ty.WellFormed D Δ.toBC τ₀ := by
  cases v? with
  | none => exact h
  | some w => exact ⟨h.1, h.2.1⟩

theorem Values.BCWellFormed.get {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.BCWellFormed D Δ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].BCWellFormed D Δ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

mutual

/-- The BC type of a value whose embedded BC types are well formed is closed. -/
theorem Value.BCWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.BCWellFormed D Δ) : v.toBC.Closed := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn]
          | true => simp [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn]
  | ifThenElse s b v τ_i_0 τ =>
      have hw := Value.BCWellFormed.toBC_closed h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          exact ⟨h.2.1.closed, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          exact ⟨hw, h.2.1.closed⟩
  | var name v => simp [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn]
  | tuple vs =>
      simp only [Value.BCWellFormed] at h
      simp only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn]
      exact values_closedIn_of_mem (fun τ ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact Values.BCWellFormed.toBC_closed h v hv)
  | mutLoan vis ℓ α₀ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨_, ht, hv⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, ht.closed, Value.BCWellFormed.toBC_closed hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc v? =>
      have hpc : tp.Closed ∧ tc.Closed := by
        cases v? with
        | none => exact ⟨h.2.1.closed, h.2.2.1.closed⟩
        | some w => exact ⟨h.2.1.closed, h.2.2.1.closed⟩
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, hpc.1, hpc.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨_, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, hp.closed, hcur.closed⟩
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 tp tc v =>
      obtain ⟨_, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe β_c, hp.closed, hcur.closed⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨_, ht, hs⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨trivial, latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)⟩
  | fakeMutLoan α v =>
      simp only [Value.BCWellFormed] at h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, Value.BCWellFormed.toBC_closed h⟩
  | shrLoan vis ℓ α v =>
      simp only [Value.BCWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.BCWellFormed.toBC_closed h
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          exact ⟨lftClosed_coe α, Value.BCWellFormed.toBC_closed h⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨_, hτ⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, hτ.closed⟩
  | deadShrBorrow α τ₀ τ v? =>
      have hτ : τ.Closed := by
        cases v? with
        | none => exact h.1.closed
        | some w => exact h.1.closed
      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
      exact ⟨lftClosed_coe α, hτ⟩
  | resLoan => exact h.1.closed
  | resBorrow => exact h.1.closed
  | activatedResLoan => exact h.1.closed
  | activatedResBorrow => exact h.1.closed
  | cyclicResLoan => exact h.1.closed
  | cyclicResBorrow => exact h.1.closed
  | box v =>
      simp only [Value.BCWellFormed] at h
      simpa only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn] using
        Value.BCWellFormed.toBC_closed h
  | adt T tag cons αs ts vs =>
      obtain ⟨_, hargs, hvs⟩ := h
      cases cons with
      | false =>
          cases αs with
          | none =>
              simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
              exact ⟨fun _ h => (List.not_mem_nil h).elim,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
              exact ⟨lftClosed_coes αs,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
          refine ⟨values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed),
            values_closedIn_of_mem ?_⟩
          intro τ hτ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
          exact Values.BCWellFormed.toBC_closed hvs v hv
  | variants T n ts vs V =>
      obtain ⟨hnone, ⟨Td, -, -, hV, -⟩, hvs⟩ := h
      have hc := hV.closed
      simp only [BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff] at hc
      simp only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn, BC.Variants.LC_iff]
      refine ⟨hc.1, fun υs hυs υ hυ => ?_⟩
      rcases BC.Variants.mem_of_mem_set hυs with hm | he
      · exact hc.2 υs (BC.Variants.mem_set_of_lookup_none hnone hm) υ hυ
      · cases he
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
        exact Values.BCWellFormed.toBC_closed hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.BCWellFormed] at h
          simpa only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn] using h.closed
      | some v =>
          obtain ⟨hτ, _⟩ := h
          simpa only [Value.toBC, BC.Ty.Closed, BC.Ty.ClosedIn] using hτ.closed
  | fnPtr f τs τ_fn =>
      simpa only [Value.toBC] using h.1.closed
termination_by sizeOf v

theorem Values.BCWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.BCWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.Closed := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.BCWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.BCWellFormed.toBC_closed h.1
      · exact Values.BCWellFormed.toBC_closed h.2 u hu
termination_by sizeOf vs

end

/-- `Value.WellFormed` implies its lifetime-context-independent part. -/
theorem Value.WellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.BCWellFormed D Δ := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.BCWellFormed D Δ := by
    intro n
    induction n with
    | zero => intro v _ _ _ hsize; omega
    | succ n ih =>
        intro v Α allowDead hwf hsize
        have listKey : ∀ vs : List Value,
            Values.WellFormed D Δ Γ Α vs allowDead →
            sizeOf vs < n + 1 →
            Values.BCWellFormed D Δ vs := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hws hsz
              exact ⟨ih hws.1 (by simp at hsz; omega),
                ihTail hws.2 (by simp at hsz; omega)⟩
        cases v with
        | fnPtr f τs τ_fn =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hvis, hwfτ, _⟩ := hwf
            exact ⟨hvis, hwfτ⟩
        | lit q lv => simp only [Value.BCWellFormed]
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1, hwf.2.2.2.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hw, _, _, hwfτ, _⟩ := hwf
            simp only [Value.BCWellFormed]
            exact ⟨⟨τ, hlookup, hwfτ⟩, ih hw (by
              simp only [Value.var.sizeOf_spec] at hsize; omega)⟩
        | tuple vs =>
            simp only [Value.BCWellFormed]
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.2.1, fun τ hτ => (hwf.2.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.1, hwf.2.2.2.2, ih hwf.2.2.2.1 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
            cases v? with
            | none =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.2.2.1,
                  ih hwf.2.2.2.2.2.2.2.2.2 (by simp at hsize; omega)⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.2.1, fun τ hτ => (hwf.2.2.2.2 τ hτ)⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              ih hwf.2.2.2.1 (by
                simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
                omega), hwf.2.2.2.2.2.2.2.2⟩
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              ih hwf.2.2.2.1 (by
                simp only [Value.pinnedMutBorrow.sizeOf_spec] at hsize
                omega)⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨ih hwf.1 (by
                simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega),
              hwf.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            simp only [Value.BCWellFormed]
            exact ih hwf.2 (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.1, hwf.2.2.2⟩
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hbc := hwf.toBC
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            have hvc := ih hc (by simp at hsize; omega)
            have hfut := latestFuture_closed hf.closed (fun τ hτ => (hts τ hτ).closed)
            have hcl : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC.Closed := by
              cases res with
              | false =>
                  cases vis with
                  | false => simpa only [Value.toBC] using hfut
                  | true =>
                      simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
                      exact ⟨lftClosed_coe β, hfut⟩
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
                  exact ⟨lftClosed_coe α, hp.closed, hvc.toBC_closed, lftClosed_coe β, hfut⟩
            simp only [Value.BCWellFormed]
            exact ⟨BC.Ty.WellFormedL.toLayout hbc hcl, hvc, hcp, hpf, hp, hf,
              fun τ hτ => (hts τ hτ)⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            have hcur := latestFuture_closed hwf.2.2.2.2.2.2.2.1.closed
              (fun τ hτ => (hwf.2.2.2.2.2.2.2.2.2 τ hτ).closed)
            have hcl : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.Closed := by
              cases res with
              | false =>
                  simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
                  exact ⟨lftClosed_coe β, hwf.2.2.2.2.2.2.2.2.1.closed, hcur⟩
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
                  exact ⟨trivial, hcur, lftClosed_coe β, hwf.2.2.2.2.2.2.2.2.1.closed⟩
            exact ⟨BC.Ty.WellFormedL.toLayout hwf.toBC hcl, hwf.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2.2.2.2 τ hτ)⟩
        | activatedResLoan =>
            exact ⟨by simpa [Value.toBC] using hwf.2.1.toLayout, ih hwf.2.2.1 (by simp at hsize; omega)⟩
        | activatedResBorrow =>
            exact ⟨by simpa [Value.toBC] using hwf.1.toLayout, ih hwf.2.1 (by simp at hsize; omega)⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            have hfut := latestFuture_closed hwf.2.2.2.2.2.1.closed
              (fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ).closed)
            have hcl : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC.Closed := by
              cases vis with
              | false => simpa only [Value.toBC] using hfut
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
                  exact ⟨trivial, hfut⟩
            exact ⟨BC.Ty.WellFormedL.toLayout hwf.toBC hcl, ih hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ)⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            have hcl : (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).toBC.Closed := by
              simp only [Value.toBC]; dsimp only [BC.Ty.Closed, BC.Ty.ClosedIn]
              exact ⟨lftClosed_coe β, hwf.2.2.2.2.2.1.closed,
                latestFuture_closed hwf.2.2.2.2.2.2.1.closed
                  (fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ).closed)⟩
            exact ⟨BC.Ty.WellFormedL.toLayout hwf.toBC hcl, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
              fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ)⟩
        | deadShrBorrow α τ₀ τ v? =>
            cases v? with
            | none =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.1, hwf.2.2.2.1⟩
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.1, hwf.2.2.2.1, ih hwf.2.2.2.2.2.2 (by simp at hsize; omega)⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | adt T n cns αs τs vs ηs ζ φ =>
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, -, -, hlenf, hcompat, -, hvs, hwfa⟩ :=
              hwf
            simp only [Value.BCWellFormed]
            refine ⟨⟨T_d, hd, hshape,
                (fun αs θ₀ he => let h := hlenα αs θ₀ he; ⟨h.1, h.2.1, h.2.2.1⟩),
                hlenτ, hnlt, hlenf, hcompat⟩, fun τ hτ => (hwfa τ hτ),
              listKey vs hvs (by
                simp only [Value.adt.sizeOf_spec] at hsize; omega)⟩
        | variants T idx τs vs V =>
            obtain ⟨hnone, hfields, hvs⟩ := hwf
            exact ⟨hnone, hfields, listKey vs hvs (by
              simp only [Value.variants.sizeOf_spec] at hsize; omega)⟩
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.BCWellFormed]
                exact (show BC.Ty.WellFormed D Δ.toBC τ from hwf)
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.2.2, ih hwf.2.2.1 (by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)


/-- The BC views of well-formed LLBCα values are closed; used by `lcv_close`. -/
theorem Values.WellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (hwf : Values.WellFormed D Δ Γ Α vs allowDead) : ∀ v ∈ vs, v.toBC.Closed := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (hwf.get i hi).bcWellFormed.toBC_closed

/-- The BC view of a well-formed LLBCα value is closed; used by `lcv_close`. -/
theorem Value.WellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) : v.toBC.Closed :=
  hwf.bcWellFormed.toBC_closed

/-- The BC type a well-formed LLBCα value is compatible with satisfies the
    recursive well-formedness conditions: the value's conversion does and
    `Compat` preserves them. -/
theorem CompatType.wellFormedL_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Ty.WellFormedL D Δ.toBC τ :=
  (BC.Compat.wellFormedL_iff hD hcompat hwf.toBC_closed).mp hwf.toBC

/-- **The BC conversion of a value whose embedded BC types are well formed is a
well-formed BC type.**  This is `Value.WellFormed.toBC` weakened to the
lifetime-context-independent hypothesis: the conversion never looks at the
lifetime context, so the proof only ever consults the conjuncts recorded by
`Value.BCWellFormed`. -/
theorem Value.BCWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Ty.WellFormedL D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value}, v.BCWellFormed D Δ →
      sizeOf v < n → BC.Ty.WellFormedL D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero => intro v _ hsize; omega
    | succ n ih =>
        intro v hwf hsize
        cases v with
        | fnPtr f τs τ_fn => simpa only [Value.toBC] using hwf.1.toL
        | lit q lv =>
            cases q with
            | none => simp [Value.toBC]
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp [Value.toBC]
                | true => simp [Value.toBC]
        | ifThenElse s b v τ_i_0 τ =>
            have hv := ih hwf.1 (by simp at hsize; omega)
            cases b with
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1.symm, hwf.2.1.toL, hv⟩
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Ty.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1, hv, hwf.2.1.toL⟩
        | var name w =>
            obtain ⟨⟨τ, hlookup, _⟩, _⟩ := hwf
            simpa only [Value.toBC, BC.Ty.WellFormedL.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.BCWellFormed D Δ vs →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Ty.WellFormedL D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons w ws ihTail =>
                  intro hws hsz u hu
                  rcases List.mem_cons.mp hu with rfl | hmem
                  · exact ih hws.1 (by simp at hsz; omega)
                  · exact ihTail hws.2 (by simp at hsz; omega) u hmem
            simp only [Value.toBC, BC.Ty.WellFormedL.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case and `toBC`'s hidden-ML case differ only by the
               BC mutable-loan wrapper, which carries no BC type of its own. -/
            have hlatest : BC.Ty.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1.toL
              · exact (hwf.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p w =>
            have hcompat := hwf.1
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            refine ⟨?_, hwf.2.1.toL, ih hwf.2.2 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
            exact hcompat.symm
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
            replace hwf := hwf.deadMutBorrow_base
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1.toL, hwf.2.2.1.toL⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            have hlatest : BC.Ty.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1.toL
              · exact (hwf.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1.toL, hwf.2.2.1.toL⟩
        | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c w =>
            simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1.toL, hwf.2.2.1.toL⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.1.toL
            · exact (hwf.2.2 _ hmem).toL
        | fakeMutLoan α w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            /- As in `Value.WellFormed.toBC`: the visible image is the BC shared
               loan over the converted content, the hidden image is that content
               itself. -/
            change w.BCWellFormed D Δ at hwf
            have hinner : BC.Ty.WellFormedL D Δ.toBC w.toBC :=
              ih hwf (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormedL.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Ty.WellFormedL.shrBorrow_iff]
            exact hwf.2.toL
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow =>
            exact hwf.1.toL
        | deadShrBorrow α τ₀ τ v? =>
            replace hwf := hwf.deadShrBorrow_base
            simp only [Value.toBC, BC.Ty.WellFormedL.shrBorrow_iff]
            exact hwf.1.toL
        | box w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Ty.WellFormedL.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.toBC, BC.Ty.WellFormedL.bot_iff]
                exact hwf.toL
            | some w =>
                simp only [Value.toBC, BC.Ty.WellFormedL.bot_iff]
                exact hwf.1.toL
        | adt T n cns αs τs vs ηs ζ φ =>
            obtain ⟨hmatch, hwfa, hvs⟩ := hwf
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hmlt, hrest⟩ := hmatch
            have hfields : ∀ k (hk : k < vs.length),
                BC.Ty.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.BCWellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cns with
            | true =>
                have hnone := hshape.mp rfl
                subst αs
                simp only [↓reduceIte] at hrest
                obtain ⟨hlenf, hcompat⟩ := hrest
                simp only [Value.toBC]
                refine BC.Ty.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hmlt, ?_, ?_⟩, ?_⟩
                · simpa [List.length_map, BC.TypeDecl.fieldTypesExists_replicate_none] using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hc := hcompat k hk' (by omega)
                  simpa only [List.getElem_map, BC.TypeDecl.fieldTypesExists_replicate_none] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | false =>
                cases αs with
                | none => simp at hshape
                | some hdr =>
                    obtain ⟨αs, θ₀⟩ := hdr
                    simp only [Value.toBC, BC.Ty.WellFormedL.adt_iff]
                    exact ⟨⟨T_d, hd, (length_coe αs).trans (hlenα αs θ₀ rfl).1 |>.symm,
                      hlenτ.symm⟩, fun τ hτ => (hwfa τ hτ).toL⟩
        | variants T idx ts vs V =>
            obtain ⟨hnone, ⟨Td, hd, hn, hV, hfs⟩, hvs⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Ty.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.BCWellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.variants.sizeOf_spec] at hsize
              omega
            obtain ⟨hargs, ⟨Td', hd', hτlen, hVlen, hlenF, hcomp⟩, hwV⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hVlen
            obtain ⟨hlen, hcompat⟩ := hfs _ rfl
            have hnV : idx < V.length := hVlen ▸ hn
            simp only [Value.toBC]
            rw [BC.Ty.WellFormedL.variants_iff]
            refine ⟨hargs, ⟨Td, hd, hτlen, by rw [List.length_set]; exact hVlen,
              fun m υs hm => ?_, fun m υs hm k hk hk' => ?_⟩, fun υs hυs υ hυ => ?_⟩
            · by_cases hmn : m = idx
              · subst hmn
                rw [BC.Variants.lookup_set_self hnV] at hm
                cases hm
                rw [List.length_map, hlen, BC.TypeDecl.length_fieldTypes]
              · rw [BC.Variants.lookup_set_ne hmn] at hm
                exact hlenF m υs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)
            · by_cases hmn : m = idx
              · subst hmn
                rw [BC.Variants.lookup_set_self hnV] at hm
                cases hm
                have hv : k < vs.length := by simpa only [List.length_map] using hk
                have hc : BC.Compat D vs[k].toBC _ := hcompat k hv (by rw [← hlen]; exact hv)
                simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] at hc
                simpa only [List.getElem_map] using hc.symm
              · rw [BC.Variants.lookup_set_ne hmn] at hm
                exact hcomp m υs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm) k hk hk'
            · rcases BC.Variants.mem_of_mem_set hυs with hm | he
              · exact hwV υs (BC.Variants.mem_set_of_lookup_none hnone hm) υ hυ
              · cases he
                obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
                exact hfields k hk
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-- The closed form of `Value.BCWellFormed.toBC`. -/
theorem Value.BCWellFormed.toBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Ty.WellFormedLayout D Δ.toBC v.toBC :=
  BC.Ty.WellFormedL.toLayout hwf.toBC hwf.toBC_closed

private theorem latestFuture_allFrozenDeep
    {Γ : LftCtx} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

theorem Value.Frozen.toBCDeep {Γ : LftCtx} {v : Value}
    (hfrozen : v.Frozen Γ) : BCValueAllFrozenDeep Γ v.toBC := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | fnPtr f τs τ_fn τ_fn_0 => simpa only [Value.toBC] using hfrozen.2.1
      | ifThenElse s b v τ_i_0 τ =>
          have hv := ih (sizeOf v) (by simp at hsize; omega) hfrozen.1 rfl
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.2, hv⟩
          | true =>
              simp only [Value.toBC, ↓reduceIte, BCValueAllFrozenDeep]
              exact ⟨hv, hfrozen.2.2⟩
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              cases vis with
              | false => simpa only [Value.toBC] using hf
              | true =>
                  simpa only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] using
                    And.intro hfrozen.2.2.2.1 hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.1,
                ih (sizeOf c) (by simp at hsize; omega) hfrozen.2.2.2.2.1 rfl, hf⟩
      | resBorrow res =>
          have hs := latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.2.1, hs⟩
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hs, hfrozen.2.2.2.2.2.2.1⟩
      | activatedResLoan =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
      | activatedResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicResLoan vis =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | cyclicResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.1, hfrozen.2.2.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2⟩
      | lit q lv =>
          cases q with
          | none => simp [Value.toBC, BCValueAllFrozenDeep]
          | some tag =>
              rcases tag with ⟨s, vis⟩
              cases vis with
              | false => simp [Value.toBC, BCValueAllFrozenDeep]
              | true => simp [Value.toBC, BCValueAllFrozenDeep]
      | var name inner => simp only [Value.toBC, BCValueAllFrozenDeep]
      | tuple vs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          intro image hmem
          obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.Frozen.get hfrozen i hi) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.1 hfrozen.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.2.1, hfrozen.2.2.2.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hfrozen.2.2.2.2 rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v? =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          cases v? with
          | none => exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2⟩
          | some w => exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hfrozen.elim
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          exact absurd hfrozen.1 (by simp [BC.LftFrozenOpt])
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2⟩
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
      | shrLoan vis ℓ α inner =>
          have hf := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.1.resolve_left Bool.noConfusion, hf⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.2.1, hfrozen.2.2.2⟩
      | deadShrBorrow α τ₀ τ v? =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          cases v? with
          | none => exact ⟨hfrozen.1, hfrozen.2.2⟩
          | some w => exact ⟨hfrozen.1, hfrozen.2.2.1⟩
      | box inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hfrozen rfl
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              obtain ⟨lfts, θ₀, he, hlfts, htypes, -⟩ := hfrozen.2 rfl
              subst αs
              simp only [Value.toBC, BCValueAllFrozenDeep]
              refine ⟨fun α hα => ?_, htypes⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
                List.mem_singleton] at hα
              obtain ⟨a, ha, rfl⟩ := hα
              have h := hlfts a ha
              cases a with
              | none => exact h
              | some a => exact h
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              intro image hmem
              obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
              exact ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.Frozen.get hfrozen.1 i hi) rfl
      | variants T idx τs vs V =>
          have hV := hfrozen.2
          simp only [BCValueAllFrozenDeep] at hV
          simp only [Value.toBC, BCValueAllFrozenDeep]
          intro υs hυs υ hυ
          rcases BC.Variants.mem_of_mem_set hυs with hm | he
          · exact hV υs hm υ hυ
          · cases he
            obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hυ
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
            exact ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.variants.sizeOf_spec] at hsize
              omega) (Values.Frozen.get hfrozen.1 i hi) rfl
      | bot inner τ => simp only [Value.toBC, BCValueAllFrozenDeep]

/-- A lifetime map that never produces `∅` never produces `∅` on lifetime variables. -/
theorem mapFree_ne_none {g : Option BC.Lifetime → Option BC.Lifetime}
    (hg : ∀ a, g a ≠ none) (α : Option BC.LftVar) : BC.LftVar.mapFree g α ≠ none := by
  cases α with
  | none =>
      simp only [BC.LftVar.mapFree, BC.LftVar.ofOpt, ne_eq, Option.map_eq_none_iff]
      exact hg none
  | some a =>
      cases a with
      | bound b => simp only [BC.LftVar.mapFree, ne_eq, reduceCtorEq, not_false_eq_true]
      | free x =>
          simp only [BC.LftVar.mapFree, BC.LftVar.ofOpt, ne_eq, Option.map_eq_none_iff]
          exact hg (some x)

/-- Once a lifetime image of `τ` that never produces `∅` is moveable, every lifetime image
    of `τ` is moveable: a loan outside the borrows, boxes, pointers and layout annotations
    would carry a non-empty lifetime. -/
theorem isMoveable_mapOpt_of_nonEmpty {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime} (hg₁ : ∀ a, g₁ a ≠ none) :
    ∀ τ : BC.Ty, (τ.mapOptLifetimes g₁).Moveable D Δ →
      (τ.mapOptLifetimes g₂).Moveable D Δ := by
  intro τ
  induction τ using BC.Ty.induct with
  | lit => intro _; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_lit]
  | var => intro h; simpa only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_var] using h
  | tuple τs ih =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_tuple, List.forall_mem_map]
        at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_mutBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h)
  | shrBorrow α =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_shrBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h)
  | mutLoan α τ _ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_mutLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | shrLoan α τ _ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_shrLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | resLoan α p c β f _ _ _ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_resLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | resBorrow α p β f =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_resBorrow] at h ⊢
      exact ⟨BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h.1),
        BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h.2)⟩
  | box => intro _; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_box]
  | adt T αs τs ih =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_adt, List.forall_mem_map,
        List.length_map, List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := h
      exact ⟨fun α hα => BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ (hαs α hα)),
        T_d, C, hd, hC, hlen, fun j hj hcj => ih _ (List.getElem_mem hj) (hs j hj hcj)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_cons, List.forall_mem_map]
        at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | variants T τs V _ ihV =>
      intro h
      rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.isMoveable_variants] at h
      rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.isMoveable_variants]
      exact BC.Variants.forall_mem_map_optMap.mpr fun υs hυs υ hυ =>
        ihV υs hυs υ hυ (BC.Variants.forall_mem_map_optMap.mp h υs hυs υ hυ)
  | bot => intro _; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_bot]
  | fnPtr => intro _; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_fnPtr]
  | symbolic => intro _; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- A lifetime that a map sends to a free lifetime is sent to a free lifetime by any
    map that never produces `∅`. -/
theorem mapFree_free_of_nonEmpty {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime}
    (hg₂ : ∀ a, g₂ a ≠ none) {α : Option BC.LftVar} {β : BC.Lifetime}
    (h : BC.LftVar.mapFree g₁ α = some (.free β)) :
    ∃ β', BC.LftVar.mapFree g₂ α = some (.free β') := by
  rcases α with _ | (x | b)
  · cases hg : g₂ none with
    | none => exact (hg₂ none hg).elim
    | some y => exact ⟨y, by simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hg]⟩
  · cases hg : g₂ (some x) with
    | none => exact (hg₂ (some x) hg).elim
    | some y => exact ⟨y, by simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hg]⟩
  · simp [BC.LftVar.mapFree] at h

/-- Copyability depends on the lifetimes of a type only through their being
    nonempty: it transfers between two maps of the lifetimes, the second of which
    never produces `∅`. -/
theorem copyable_mapOpt_of_nonEmpty {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime} (hg₂ : ∀ a, g₂ a ≠ none) :
    ∀ τ : BC.Ty, BC.Copyable D Δ (τ.mapOptLifetimes g₁) →
      BC.Copyable D Δ (τ.mapOptLifetimes g₂) := by
  intro τ
  induction τ using BC.Ty.induct with
  | lit =>
      intro _
      simp only [BC.Ty.mapOptLifetimes]
      exact .lit rfl
  | var =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | var hv hc => exact .var hv hc
      | lit hv | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | tuple τs ih =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | tuple hv hc =>
          injection hv with hτs
          refine .tuple rfl (fun i hi => ?_)
          have hi' : i < τs.length := by simpa using hi
          simp only [List.getElem_map]
          have := hc i (by simpa [← hτs] using hi')
          simp only [← hτs, List.getElem_map] at this
          exact ih _ (List.getElem_mem hi') this
      | lit hv | var hv _ | shrBorrow hv | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | shrBorrow α σ _ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | @shrBorrow _ β _ hv =>
          injection hv with hα
          obtain ⟨β', hβ'⟩ := mapFree_free_of_nonEmpty hg₂ hα
          rw [hβ']
          exact .shrBorrow (α := β') rfl
      | lit hv | var hv _ | tuple hv _ | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | shrLoan α σ ih =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | @shrLoan _ a _ hv hc =>
          injection hv with hα hσ
          rw [← hσ] at hc
          have hcl : BC.LftVar.ClosedIn [] (BC.LftVar.mapFree g₂ α) :=
            BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ (by
              rw [hα]
              exact BC.LftVar.closedIn_bind_free [] a))
          obtain ⟨a, ha⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl
          rw [ha, ← BC.LftVar.monadLift_eq_ofOpt]
          exact .shrLoan rfl (ih hc)
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | ifThenElse hv h₀ h₁ =>
          injection hv with _ he₀ he₁
          rw [← he₀] at h₀
          rw [← he₁] at h₁
          exact .ifThenElse rfl (ih₀ h₀) (ih₁ h₁)
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | symbolic =>
      intro _
      simp only [BC.Ty.mapOptLifetimes]
      exact .symbolic rfl
  | fnPtr =>
      intro _
      simp only [BC.Ty.mapOptLifetimes]
      exact .fnPtr rfl
  | adt T αs τs ih =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | @adt _ _ T_d C βs ρs hv hd hC hlen hargs =>
          injection hv with _ hαs hτs
          have hfree : ∀ α ∈ αs, ∃ β', BC.LftVar.mapFree g₂ α = some (.free β') := by
            intro α hα
            have hmem : BC.LftVar.mapFree g₁ α ∈ (βs.map some).map BC.LftVar.ofOpt := by
              rw [← hαs]
              exact List.mem_map_of_mem hα
            obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
            obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx
            exact mapFree_free_of_nonEmpty hg₂ he.symm
          refine .adt (αs := αs.map (fun α => (BC.LftVar.toFree? (BC.LftVar.mapFree g₂ α)).getD default))
            (τs := τs.map (BC.Ty.mapOptLifetimes g₂)) ?_ hd hC ?_ (fun j hj hcj => ?_)
          · simp only [List.map_map]
            congr 1
            refine List.map_congr_left (fun α hα => ?_)
            obtain ⟨β', hβ'⟩ := hfree α hα
            simp [hβ', BC.LftVar.toFree?, BC.LftVar.ofOpt]
          · have := congrArg List.length hτs
            simp only [List.length_map] at this hlen ⊢
            omega
          · have hj' : j < τs.length := by simpa using hj
            have hjρ : j < ρs.length := by
              have := congrArg List.length hτs
              simp only [List.length_map] at this
              omega
            have hc := hargs j hjρ hcj
            simp only [← hτs, List.getElem_map] at hc
            simp only [List.getElem_map]
            exact ih _ (List.getElem_mem hj') hc
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | cons hv _ | variants hv _ => cases hv
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h ⊢
      cases h with
      | cons hv hc =>
          injection hv with _ _ _ hυs
          refine .cons rfl (fun k hk => ?_)
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          have := hc k (by simpa [← hυs] using hk')
          simp only [← hυs, List.getElem_map] at this
          exact ihυ _ (List.getElem_mem hk') this
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | variants hv _ => cases hv
  | variants T τs V _ ihV =>
      intro h
      rw [BC.Ty.mapOptLifetimes_variants] at h
      rw [BC.Ty.mapOptLifetimes_variants]
      cases h with
      | variants hv hc =>
          injection hv with _ _ hV
          refine .variants rfl (fun m υs hm k hk => ?_)
          obtain ⟨υs₀, h₀, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hm
          have hk' : k < υs₀.length := by simpa using hk
          have h₁ := hc m (υs₀.map (BC.Ty.mapOptLifetimes g₁))
            (by rw [← hV, BC.Variants.lookup_map_optMap, h₀]; rfl) k (by simpa using hk')
          simp only [List.getElem_map] at h₁ ⊢
          exact ihV υs₀ (BC.Variants.lookup_mem h₀) _ (List.getElem_mem hk') h₁
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | mutBorrow =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | mutLoan =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | resLoan =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | resBorrow =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | box =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv
  | bot =>
      intro h
      simp only [BC.Ty.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ | variants hv _ => cases hv

/-- A moveable type whose lifetimes are all live has moveable lifetime images: a moveable
    loan carries `∅`, which is not live. -/
theorem isMoveable_mapOpt_of_allLive {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ : BC.Ty} (hl : BC.Ty.LiveLifetimes Γ τ) :
    τ.Moveable D Δ → ∀ g : Option BC.Lifetime → Option BC.Lifetime,
      (τ.mapOptLifetimes g).Moveable D Δ := by
  induction τ using BC.Ty.induct with
  | lit l => intro _ g; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_lit]
  | var a =>
      intro h g
      simpa only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_var] using h
  | tuple τs ih =>
      intro h g
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_tuple, List.forall_mem_map]
        at h ⊢
      exact fun τ hτ => ih τ hτ (BC.Ty.LiveLifetimes_tuple.mp hl τ hτ) (h τ hτ) g
  | mutBorrow α p c _ _ =>
      intro h g
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_mutBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g h
  | shrBorrow α τ _ =>
      intro h g
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_shrBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g h
  | mutLoan α τ _ =>
      intro h _
      rw [BC.Ty.isMoveable_mutLoan] at h
      rw [h.1] at hl
      exact (BC.Ty.LiveLifetimes_mutLoan.mp hl).1.elim
  | shrLoan α τ _ =>
      intro h _
      rw [BC.Ty.isMoveable_shrLoan] at h
      rw [h.1] at hl
      exact (BC.Ty.LiveLifetimes_shrLoan.mp hl).1.elim
  | resBorrow α p β f _ _ =>
      intro h g
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_resBorrow] at h ⊢
      exact ⟨BC.LftVar.LC_mapFree g h.1, BC.LftVar.LC_mapFree g h.2⟩
  | resLoan α p c β f _ _ _ =>
      intro h _
      rw [BC.Ty.isMoveable_resLoan] at h
      rw [h.1] at hl
      exact (BC.Ty.LiveLifetimes_resLoan.mp hl).1.elim
  | box τ _ => intro _ g; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_box]
  | adt T αs τs ih =>
      intro h g
      have hτs := (BC.Ty.LiveLifetimes_adt.mp hl).2
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_adt, List.forall_mem_map,
        List.length_map, List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hlen, hs⟩ := h
      exact ⟨fun α hα => BC.LftVar.LC_mapFree g (hαs α hα), T_d, C, hd, hC, hlen,
        fun j hj hcj => ih _ (List.getElem_mem hj) (hτs _ (List.getElem_mem hj)) (hs j hj hcj) g⟩
  | cons T n τs υs _ ihυ =>
      intro h g
      have hυs := BC.Ty.LiveLifetimes_cons.mp hl
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_cons, List.forall_mem_map]
        at h ⊢
      exact fun υ hυ => ihυ υ hυ (hυs υ hυ) (h υ hυ) g
  | variants T τs V _ ihV =>
      intro h g
      have hV := BC.Ty.LiveLifetimes_variants.mp hl
      rw [BC.Ty.isMoveable_variants] at h
      rw [BC.Ty.mapOptLifetimes_variants, BC.Ty.isMoveable_variants]
      exact BC.Variants.forall_mem_map_optMap.mpr fun υs hυs υ hυ =>
        ihV υs hυs υ hυ (hV υs hυs υ hυ) (h υs hυs υ hυ) g
  | bot τ _ => intro _ g; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_bot]
  | symbolic s l =>
      intro _ g; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h g
      obtain ⟨hl₀, hl₁⟩ := BC.Ty.LiveLifetimes_ifThenElse.mp hl
      simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ hl₀ h.1 g, ih₁ hl₁ h.2 g⟩
  | fnPtr n C τs τ _ _ =>
      intro _ g; simp only [BC.Ty.mapOptLifetimes, BC.Ty.isMoveable_fnPtr]

/-- The replacement of the dead lifetimes never produces `∅`. -/
theorem substDead_ne_none (K : BC.LftCtx) (γ : BC.Lifetime) (a : Option BC.Lifetime) :
    K.replaceDead γ a ≠ none := by
  by_cases hd : BC.LftDead K a
  · simp only [BC.LftCtx.replaceDead, if_pos hd, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [BC.LftCtx.replaceDead, if_neg hd]
    intro ha
    subst ha
    exact hd (.emptyDead rfl)

/-- M1 at `replace_dead`: the move part of the forget/move clause does not depend on the
    context nor on the fresh lifetime of the instance. -/
theorem isMoveable_replaceDead_transfer {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {K₁ K₂ : BC.LftCtx} {γ₁ γ₂ : BC.Lifetime} {τ : BC.Ty}
    (h : (BC.Ty.replaceDead K₁ γ₁ τ).Moveable D Δ) :
    (BC.Ty.replaceDead K₂ γ₂ τ).Moveable D Δ :=
  isMoveable_mapOpt_of_nonEmpty (substDead_ne_none K₁ γ₁) τ h

/-- The copy clause at `replace_dead` does not depend on the context nor on the
    fresh lifetime of the instance. -/
theorem copyable_replaceDead_transfer {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {K₁ K₂ : BC.LftCtx} {γ₁ γ₂ : BC.Lifetime} {τ : BC.Ty}
    (h : BC.Copyable D Δ (BC.Ty.replaceDead K₁ γ₁ τ)) :
    BC.Copyable D Δ (BC.Ty.replaceDead K₂ γ₂ τ) :=
  copyable_mapOpt_of_nonEmpty (substDead_ne_none K₂ γ₂) τ h

/-- The fields of a value whose fold anchors are hidden have hidden fold anchors. -/
theorem Values.AnchorsHidden.get {vs : List Value} (h : Values.AnchorsHidden vs) :
    ∀ k (hk : k < vs.length), vs[k].AnchorsHidden := by
  induction vs with
  | nil => intro k hk; simp at hk
  | cons v vs ih =>
      intro k hk
      cases k with
      | zero => exact h.1
      | succ k => exact ih h.2 k (by simpa using hk)

end BorrowCheck.LLBCA

end
