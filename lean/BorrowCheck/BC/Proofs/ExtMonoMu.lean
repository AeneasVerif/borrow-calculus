/-
  BorrowCheck.BC.Proofs.ExtMonoMu — changing the innermost forgotten borrow `μ^? = ∅` of
  extended forgettability into a lifetime.

  `μ^?` is only read by ExtForgettable-Cons-Exists, whose fields are checked in
  `Γ ∪ {μ^? ≤ γ_l}` (`Γ` itself when `μ^? = ∅`). The added constraints give the remaining
  bindable lifetimes a new upper bound (so a later `kill` may kill them) only through a path
  `x ≤ μ^?`; when no bindable lifetime is below `μ^?` (`ExtLftCtx.NotBelow`), the extended
  context weakens the original one under the cone condition of `ExtSubtype.mono_gen`, and the
  forgettability derivation at `∅` is one at `μ^?`. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.ExtLftCtx
public import BorrowCheck.BC.Proofs.FnPtrOpen

@[expose] public section

namespace BorrowCheck.BC

/-- No bindable lifetime of `Γ` is below `μ^?`. Proof-only. -/
def ExtLftCtx.NotBelow (Γ : ExtLftCtx) (μ : Option Lifetime) : Prop :=
  ∀ x ∈ Γ.exists, ¬ LftLe Γ.ctx (some x) μ

/-! ### Adding the constraints `μ^? ≤ γ_l` above a lifetime not below `μ^?` -/

section ExtendMu

variable {Γ₁ : LftCtx} {μ : Option Lifetime} {γs : List Lifetime} {x : Lifetime}

/-- **Path decomposition.** From a lifetime not below `μ^?`, the constraints `μ^? ≤ γ_l` add
    no upper bound (before the final kill of the extension). -/
theorem LftLe.extendPre_leEach_inv (hx : ¬ LftLe Γ₁ (some x) μ) {δ : Option Lifetime}
    (h : LftLe (Γ₁.extendPre [] (LftOptConstraint.leEach μ γs)) (some x) δ) :
    LftLe Γ₁ (some x) δ := by
  suffices H : ∀ a b, LftLe (Γ₁.extendPre [] (LftOptConstraint.leEach μ γs)) a b →
      (∀ δ, LftLe Γ₁ a δ → LftLe Γ₁ (some x) δ) →
      ∀ δ, LftLe Γ₁ b δ → LftLe Γ₁ (some x) δ from
    H _ _ h (fun _ hδ => hδ) δ (.refl rfl)
  intro a b hab
  induction hab with
  | refl heq =>
    intro hyp
    rw [← heq]
    exact hyp
  | @assum u v hc =>
    intro hyp δ hvδ
    rcases LftCtx.mem_extendPre_constraints hc with hc₀ | ⟨⟨c, hcC, hcs, _⟩, _, _⟩
    case inl => exact hyp δ (.trans (.assum hc₀) hvδ)
    case inr =>
      simp only [LftOptConstraint.leEach, List.mem_map] at hcC
      obtain ⟨γ, _, rfl⟩ := hcC
      have hμ : μ = some u := hcs
      exact absurd (hyp μ (.refl hμ.symm)) hx
  | trans _ _ ih₁ ih₂ =>
    intro hyp
    exact ih₂ (ih₁ hyp)
  | deadLe hd =>
    intro hyp δ _
    apply hyp δ
    refine .deadLe ?_
    cases hd with
    | mem hn => exact .mem fun hm => hn (LftCtx.mem_extendPre_live.mpr (Or.inl hm))
    | empty => exact .empty

/-- A lifetime live after the extension was live before it. -/
theorem LftCtx.live_of_extend_leEach
    (hl : x ∈ (Γ₁.extend [] (LftOptConstraint.leEach μ γs)).live) : x ∈ Γ₁.live := by
  rw [LftCtx.extend_eq_killSet] at hl
  simp only [LftCtx.killSet, Finset.mem_filter] at hl
  rcases LftCtx.mem_extendPre_live.mp hl.1 with hm | hm
  case inl => exact hm
  case inr => exact absurd hm List.not_mem_nil

/-- A live lifetime not below `μ^?` survives the extension by `μ^? ≤ γ_l`. -/
theorem LftCtx.live_extend_leEach_of_not_le (hx : ¬ LftLe Γ₁ (some x) μ) (hl : x ∈ Γ₁.live) :
    x ∈ (Γ₁.extend [] (LftOptConstraint.leEach μ γs)).live := by
  rw [LftCtx.extend_eq_killSet]
  simp only [LftCtx.killSet, Finset.mem_filter]
  refine ⟨LftCtx.mem_extendPre_live.mpr (Or.inl hl), ?_⟩
  rintro ⟨k, hk, hxk⟩
  obtain ⟨_, c, hcC, hcs, _⟩ := LftCtx.mem_extendKilled.mp hk
  simp only [LftOptConstraint.leEach, List.mem_map] at hcC
  obtain ⟨γ, _, rfl⟩ := hcC
  have hμ : μ = some k := hcs
  exact hx (hμ ▸ LftLe.extendPre_leEach_inv hx hxk)

/-- **The cone of the extension**: from a live lifetime not below `μ^?`, the extension by
    `μ^? ≤ γ_l` adds no upper bound. -/
theorem LftLe.extend_leEach_inv (hx : ¬ LftLe Γ₁ (some x) μ) (hl : x ∈ Γ₁.live)
    {δ : Option Lifetime} (h : LftLe (Γ₁.extend [] (LftOptConstraint.leEach μ γs)) (some x) δ) :
    LftLe Γ₁ (some x) δ := by
  have hl' := LftCtx.live_extend_leEach_of_not_le (γs := γs) hx hl
  rw [LftCtx.extend_eq_killSet] at h hl'
  exact LftLe.extendPre_leEach_inv hx (LftLe.killSet_live_inv h hl')

end ExtendMu

namespace ExtLftCtx

variable {Γ Γ' Γ'' : ExtLftCtx}

theorem MonoLeX.refl (Γ : ExtLftCtx) (hdisj : ∀ x ∈ Γ.exists, x ∉ Γ.consumed) :
    Γ.MonoLeX Γ :=
  ⟨Ctx.Le.refl _, subset_rfl, subset_rfl, subset_rfl, hdisj⟩

/-- Transitivity, where the second step need not keep the bindable lifetimes of `Γ'` out of
    the consumed lifetimes of `Γ''`. -/
theorem MonoLeX.trans_weak (h₁ : Γ.MonoLeX Γ') (hctx : Ctx.Le Γ'.ctx Γ''.ctx)
    (hex : Γ'.exists ⊆ Γ''.exists) (hcons : Γ''.consumed ⊆ Γ'.consumed)
    (hforb : Γ''.forbidden ⊆ Γ'.forbidden) : Γ.MonoLeX Γ'' :=
  ⟨h₁.1.trans hctx, h₁.2.1.trans hex, hcons.trans h₁.2.2.1, hforb.trans h₁.2.2.2.1,
    fun x hx hx'' => h₁.2.2.2.2 x hx (hcons hx'')⟩

theorem Cone.refl (Γ : ExtLftCtx) : Γ.Cone Γ := fun _ _ _ h => h

theorem Cone.trans (h₁ : Γ.Cone Γ') (h₂ : Γ'.Cone Γ'') (hex : Γ.exists ⊆ Γ'.exists) :
    Γ.Cone Γ'' :=
  fun γ hγ δ h => h₁ γ hγ δ (h₂ γ (hex hγ) δ h)

namespace NotBelow

variable {μ : Option Lifetime}

theorem of_exists_empty (h : Γ.exists = ∅) : Γ.NotBelow μ := by
  intro x hx
  rw [h] at hx
  exact absurd hx (Finset.notMem_empty x)

theorem mono_exists (h : Γ'.NotBelow μ) (hctx : Γ.ctx = Γ'.ctx) (hex : Γ.exists ⊆ Γ'.exists) :
    Γ.NotBelow μ := by
  intro x hx
  rw [hctx]
  exact h x (hex hx)

theorem restrict (h : Γ.NotBelow μ) (α : Option Lifetime) : (Γ.restrict α).NotBelow μ :=
  h.mono_exists rfl (by
    intro x hx
    simp only [ExtLftCtx.restrict, Finset.mem_filter] at hx
    exact hx.1)

/-- The components of a split transported to a context binding no lifetime below `μ^?`. -/
theorem splitTarget (h : Γ'.NotBelow μ) (hle : Γ.MonoLeX Γ') {Γs : List ExtLftCtx}
    (hs : Γ.Split Γs) (k : Nat) (hk : k < (Γ'.splitTarget Γs).length) :
    ((Γ'.splitTarget Γs)[k]).NotBelow μ := by
  have hk' : k < Γs.length := by simpa using hk
  refine h.mono_exists (by rw [ExtLftCtx.splitTarget_getElem_ctx]) ?_
  rw [ExtLftCtx.splitTarget_getElem]
  intro y hy
  exact hle.2.1 (hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk'⟩, Finset.mem_univ _, hy⟩))

end NotBelow

/-- **The contexts of ExtForgettable-Cons-Exists at `∅` and at `μ^?`**: when no bindable
    lifetime of `Γ'` is below `μ^?`, the field context of `Γ'` at `μ^?` weakens that of `Γ` at
    `∅` (with the cone), and binds no lifetime below `μ^?`. -/
theorem MonoLeX.extendC_none_mu (h : Γ.MonoLeX Γ') (hc : Γ.Cone Γ') {γs : List Lifetime}
    (hγs : γs.toFinset ⊆ Γ.exists) {μ : Option Lifetime} (hnb : Γ'.NotBelow μ) :
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach none γs)).MonoLeX
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) ∧
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach none γs)).Cone
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) ∧
    ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)).NotBelow
      μ := by
  obtain ⟨hle₁, hc₁⟩ := h.extendC_diff (α := none) hc hγs
  have hmem : ∀ y, y ∈ ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach μ γs)).exists ↔
      y ∈ Γ'.exists \ γs.toFinset ∧
        y ∈ (Γ'.ctx.extend [] (LftOptConstraint.leEach μ γs)).live := by
    intro y
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter]
  have hmem₀ : ∀ y, y ∈ ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach none γs)).exists ↔
      y ∈ Γ'.exists \ γs.toFinset ∧ y ∈ Γ'.ctx.live := by
    intro y
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter,
      LftCtx.extend_nil_leEach_none]
  have hctx₀ : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach none γs)).ctx = Γ'.ctx := by
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists,
      LftCtx.extend_nil_leEach_none]
  have hctx : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach μ γs)).ctx = Γ'.ctx.extend [] (LftOptConstraint.leEach μ γs) := by
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists]
  have hcons : ∀ (C : List LftOptConstraint),
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC C).consumed = Γ'.consumed := by
    intro C
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists]
  have hnb' : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach μ γs)).NotBelow μ := by
    intro y hy hle
    obtain ⟨hy₁, hy₂⟩ := (hmem y).mp hy
    rw [hctx] at hle
    exact hnb y (Finset.mem_sdiff.mp hy₁).1
      (LftLe.extend_leEach_inv (hnb y (Finset.mem_sdiff.mp hy₁).1)
        (LftCtx.live_of_extend_leEach hy₂) hle)
  have hc₂ : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach none γs)).Cone
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) := by
    intro y hy δ hle
    obtain ⟨hy₁, hy₂⟩ := (hmem₀ y).mp hy
    rw [hctx] at hle
    rw [hctx₀]
    exact LftLe.extend_leEach_inv (hnb y (Finset.mem_sdiff.mp hy₁).1) hy₂ hle
  refine ⟨hle₁.trans_weak ?_ ?_ ?_ ?_, hc₁.trans hc₂ hle₁.2.1, hnb'⟩
  · rw [hctx₀, hctx]
    exact Ctx.Le.self_extend_nil _ _
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := (hmem₀ y).mp hy
    exact (hmem y).mpr ⟨hy₁,
      LftCtx.live_extend_leEach_of_not_le (hnb y (Finset.mem_sdiff.mp hy₁).1) hy₂⟩
  · rw [hcons, hcons]
  · intro y hy
    simp only [ExtLftCtx.forbidden, Finset.mem_union] at hy ⊢
    rcases hy with hy | hy
    case inl =>
      obtain ⟨hy₁, hy₂⟩ := (hmem y).mp hy
      exact Or.inl ((hmem₀ y).mpr ⟨hy₁, LftCtx.live_of_extend_leEach hy₂⟩)
    case inr =>
      rw [hcons] at hy
      rw [hcons]
      exact Or.inr hy

/-- **The contexts of ExtForgettable-Cons-Exists at `μ₀` and at a longer `μ^?`**: when no
    bindable lifetime of `Γ'` is below `μ^?` and `μ₀ ≤ μ^?` in `Γ'`, the field context of `Γ'` at
    `μ^?` weakens that of `Γ` at `μ₀` (with the cone), and binds no lifetime below `μ^?`. -/
theorem MonoLeX.extendC_le_mu (h : Γ.MonoLeX Γ') (hc : Γ.Cone Γ') {γs : List Lifetime}
    (hγs : γs.toFinset ⊆ Γ.exists) {μ₀ μ : Option Lifetime} (hμ : LftLe Γ'.ctx μ₀ μ)
    (hnb : Γ'.NotBelow μ) :
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ₀ γs)).MonoLeX
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) ∧
    ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ₀ γs)).Cone
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) ∧
    ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)).NotBelow
      μ := by
  obtain ⟨hle₁, hc₁⟩ := h.extendC_diff (α := μ₀) hc hγs
  have hmem : ∀ (ν : Option Lifetime) y, y ∈ ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach ν γs)).exists ↔
      y ∈ Γ'.exists \ γs.toFinset ∧
        y ∈ (Γ'.ctx.extend [] (LftOptConstraint.leEach ν γs)).live := by
    intro ν y
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists, Finset.mem_inter]
  have hctx : ∀ ν : Option Lifetime, ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach ν γs)).ctx = Γ'.ctx.extend [] (LftOptConstraint.leEach ν γs) := by
    intro ν
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists]
  have hcons : ∀ (C : List LftOptConstraint),
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC C).consumed = Γ'.consumed := by
    intro C
    simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists]
  have hnb' : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach μ γs)).NotBelow μ := by
    intro y hy hle
    obtain ⟨hy₁, hy₂⟩ := (hmem μ y).mp hy
    rw [hctx] at hle
    exact hnb y (Finset.mem_sdiff.mp hy₁).1
      (LftLe.extend_leEach_inv (hnb y (Finset.mem_sdiff.mp hy₁).1)
        (LftCtx.live_of_extend_leEach hy₂) hle)
  have hc₂ : ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC
      (LftOptConstraint.leEach μ₀ γs)).Cone
      ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) := by
    intro y hy δ hle
    obtain ⟨hy₁, hy₂⟩ := (hmem μ₀ y).mp hy
    rw [hctx] at hle
    rw [hctx]
    exact (Ctx.Le.self_extend_nil _ _).lftLe (LftLe.extend_leEach_inv
      (hnb y (Finset.mem_sdiff.mp hy₁).1) (LftCtx.live_of_extend_leEach hy₂) hle)
  have hsat : (Γ'.ctx.extend [] (LftOptConstraint.leEach μ γs)).SatisfiesList
      (LftOptConstraint.leEach μ₀ γs) := by
    intro c hcC
    simp only [LftOptConstraint.leEach, List.mem_map] at hcC
    obtain ⟨γ, hγ, rfl⟩ := hcC
    have hμγ : LftLe (Γ'.ctx.extend [] (LftOptConstraint.leEach μ γs)) μ (some γ) :=
      LftCtx.extend_satisfies_of_mem Γ'.ctx [] (c := ⟨μ, some γ⟩)
        (by simp only [LftOptConstraint.leEach, List.mem_map]; exact ⟨γ, hγ, rfl⟩)
    exact ((Ctx.Le.self_extend_nil _ _).lftLe hμ).trans hμγ
  refine ⟨hle₁.trans_weak ?_ ?_ ?_ ?_, hc₁.trans hc₂ hle₁.2.1, hnb'⟩
  · rw [hctx, hctx]
    exact LftCtx.extend_ctxLe_of_satisfies Γ'.ctx [] hsat
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := (hmem μ₀ y).mp hy
    exact (hmem μ y).mpr ⟨hy₁, LftCtx.live_extend_leEach_of_not_le
      (hnb y (Finset.mem_sdiff.mp hy₁).1) (LftCtx.live_of_extend_leEach hy₂)⟩
  · rw [hcons, hcons]
  · intro y hy
    simp only [ExtLftCtx.forbidden, Finset.mem_union] at hy ⊢
    rcases hy with hy | hy
    case inl =>
      obtain ⟨hy₁, hy₂⟩ := (hmem μ y).mp hy
      exact Or.inl ((hmem μ₀ y).mpr ⟨hy₁, LftCtx.live_extend_leEach_of_not_le
        (fun h' => hnb y (Finset.mem_sdiff.mp hy₁).1 (h'.trans hμ))
        (LftCtx.live_of_extend_leEach hy₂)⟩)
    case inr =>
      rw [hcons] at hy
      rw [hcons]
      exact Or.inr hy

end ExtLftCtx

/-! ### Changing `μ^? = ∅` into `μ^?` -/

/-- **Weakening of extended forgettability with the change of `μ₀` into a longer lifetime**: the
    context `Γ'` weakens `Γ` with the cone condition (as in `ExtSubtype.mono_gen`); the
    innermost forgotten borrow is kept, or changed from `μ₀` into a `μ^? ≥ μ₀` above no
    bindable lifetime of `Γ'` (e.g. from `∅`). -/
theorem ExtForgettable.mono_mu {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ₀ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : ExtForgettable D Δ Γ μ₀ Α inside τ) :
    D.WellFormed → τ.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (μ : Option Lifetime),
      Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.Retarget Γ'.ctx Α Α' →
      (μ = μ₀ ∨ (LftLe Γ'.ctx μ₀ μ ∧ Γ'.NotBelow μ)) → ExtForgettable D Δ Γ' μ Α' inside τ := by
  apply ExtForgettable.recAll
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun Γ μ₀ Α inside τ _ => D.WellFormed → τ.WellFormed D Δ →
      ∀ (Γ' : ExtLftCtx) (Α' : LftSet) (μ : Option Lifetime),
      Γ.MonoLeX Γ' → Γ.Cone Γ' → LftSet.Retarget Γ'.ctx Α Α' →
      (μ = μ₀ ∨ (LftLe Γ'.ctx μ₀ μ ∧ Γ'.NotBelow μ)) → ExtForgettable D Δ Γ' μ Α' inside τ) (t := h)
  case refl | literalValue | transRule | mutBorrow | shrBorrow | mutLoan | resBorrow
    | resBorrowActivate | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight
    | shrLoan | shrLoanSubsumed | box | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight
    | mutLoanSame | shrLoanRight | tuple | adt | cons | consAdt | adtStruct | fnPtr
    | symbolicElim | symbolicSubtype | ifThenElse | sharedShrLoanLeft | sharedBot
    | sharedMutLoanRight | sharedResLoan | sharedResLoanActivate | mutBorrowExists
    | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists | sharedAdtStructView
    | sharedConsAdtView | covariant | contravariant | invariant =>
    intros
    trivial
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ _ Γ' Α' μ _ _ _ _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.box_iff] at hw
    exact .box hv (ih hD hw _ _ _ hle hc hA hμ)
  case fLit =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' μ _ _ _ _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' μ hle _ _ _
    exact .shrBorrow hv (hle.noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv _ _ Γ' Α' μ _ _ _ _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _ Γ' Α' μ hle _ _ _
    exact .fnPtr hv (hle.noForbidden hnf)
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.tuple_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .tuple hv hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun i hi => ?_)
    exact ih i hi hD (hw _ (List.getElem_mem hi)) _ _ _ (hmono i (by omega)).1
      ((hmono i (by omega)).2 hc) (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (hμ.imp_right fun ⟨h0, hnb⟩ =>
        ⟨by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact h0, hnb.splitTarget hle hsplit i _⟩)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih hD hw Γ' Α' μ hle _ hA hμ
    rw [hv, Value.WellFormed.mutLoan_iff] at hw
    exact .mutLoan hv (hle.notForbidden hnf)
      (ih hD hw.1 _ _ _ hle.sealed .sealed hA
        (hμ.imp_right fun ⟨h0, _⟩ => ⟨h0, .of_exists_empty rfl⟩))
      (hor.imp_right (fun hd => hle.1.lftDead hd))
  case fShrLoan =>
    intro _ _ _ _ _ β _ hv hnf _ hor ih hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.shrLoan_iff] at hw
    refine .shrLoan hv (hle.notForbidden hnf)
      (ih hD hw.1 _ _ _ (hle.restrict β) (hc.restrict β) (hA.insert β)
        (hμ.imp_right fun ⟨h0, hnb⟩ => ⟨h0, hnb.restrict β⟩)) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    case inl => exact Or.inl h
    case inr.inl => exact Or.inr (Or.inl (hle.1.lftDead h))
    case inr.inr =>
      rcases hA γ hγ with hγ' | hdead
      case inl => exact Or.inr (Or.inr ⟨γ, hγ', hle.notForbidden hnfγ, hle.1.lftLe hβγ⟩)
      case inr => exact Or.inr (Or.inl (hdead.leDead (hle.1.lftLe hβγ)))
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf hsub _ _ ihf hD hw Γ' Α' μ hle hc hA _
    rw [hv, Value.WellFormed.mutBorrow_iff] at hw
    exact .mutBorrow hv (hle.notForbidden hnf)
      (ExtSubtype.mono_gen.1 hsub hD hw.2.2.1 hw.2.1 _ _ _ (hle.kill hc β) (Or.inr (hc.kill β))
        .empty (.refl _) (.regular _))
      (ihf hD hw.2.2.1 _ _ _ hle hc (hA.filterLe hle.1 β) (Or.inl rfl))
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.resBorrow_iff] at hw
    exact .resBorrow hv (ih hD (Value.WellFormed.mutBorrow_iff.mpr
      ⟨Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) _ _ _ hle hc hA hμ)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.resLoan_iff] at hw
    exact .resLoan hv
      (ih₁ hD (Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩)
        _ _ _ hle hc hA hμ)
      (ih₂ hD (Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) _ _ _ hle hc hA
        hμ)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hD hw Γ' Α' μ hle _ _ _
    rw [hv, Value.WellFormed.adt_iff] at hw
    obtain ⟨T_d', hd', αs'', hlen, hcomp, hnf', hcons⟩ := hlft
    exact .adt hv hd hlenα hlenτ (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj))
      ⟨T_d', hd', αs'', hlen, fun i hi => (hcomp i hi).mono hle.1,
        fun i hi => hle.notForbidden (hnf' i hi), fun c hc => hle.1.lftLe (hcons c hc)⟩
      (fun j hj hf => ih j hj hf hD (hw.2.1 _ (List.getElem_mem hj)) _ _ _ hle.sealed .sealed
        .empty (Or.inl rfl))
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hD hw Γ' Α' μ hle hc hA
      hμ
    rw [hv, Value.WellFormed.cons_iff] at hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .cons hv hd hlenτ hn hlenυ hsplit' (by simp only [ExtLftCtx.splitTarget_length]; omega)
      (fun k hk => ?_)
    exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ _ (hmono k (by omega)).1
      ((hmono k (by omega)).2 hc) (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (hμ.imp_right fun ⟨h0, hnb⟩ =>
        ⟨by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact h0, hnb.splitTarget hle hsplit k _⟩)
  case fConsExists =>
    intro _ _ α _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.cons_iff] at hw
    subst hΓ
    rcases hμ with rfl | ⟨hμ₀, hnb⟩
    case inl =>
      obtain ⟨hle₁, hc₁⟩ := hle.extendC_diff (α := μ) hc hsub
      obtain ⟨hsplit', hmono⟩ := hle₁.split hsplit
      refine .consExists hv hd hlenτ hn hlenυ hlenγ (hsub.trans hle.2.1) hnodup rfl hsplit'
        (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk => ?_)
      exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ _ (hmono k (by omega)).1
        ((hmono k (by omega)).2 hc₁) (by
          rw [ExtLftCtx.splitTarget_getElem_ctx]
          exact fun β hβ => (hA β hβ).imp_right
            (fun hd => (Ctx.Le.self_extend_nil _ _).lftDead hd)) (Or.inl rfl)
    case inr =>
      obtain ⟨hle₁, hc₁, hnb₁⟩ := hle.extendC_le_mu hc hsub hμ₀ hnb
      obtain ⟨hsplit', hmono⟩ := hle₁.split hsplit
      refine .consExists hv hd hlenτ hn hlenυ hlenγ (hsub.trans hle.2.1) hnodup rfl hsplit'
        (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk => ?_)
      exact ih k hk hD (hw.2.2 _ (List.getElem_mem hk)) _ _ _ (hmono k (by omega)).1
        ((hmono k (by omega)).2 hc₁) (by
          rw [ExtLftCtx.splitTarget_getElem_ctx]
          exact fun β hβ => (hA β hβ).imp_right
            (fun hd => (Ctx.Le.self_extend_nil _ _).lftDead hd))
        (Or.inr ⟨by
          rw [ExtLftCtx.splitTarget_getElem_ctx]
          simp only [ExtLftCtx.extendC, ExtLftCtx.extend, ExtLftCtx.withExists]
          exact (Ctx.Le.self_extend_nil _ _).lftLe hμ₀, hnb₁.splitTarget hle₁ hsplit k _⟩)
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hD hw
      Γ' Α' μ hle hc hA hμ
    rw [hv] at hw
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    obtain ⟨hsplit', hmono⟩ := hle.split hsplit
    refine .struct hv hd hlenα hlenτ hone hnoex (fun i hi => hle.notForbidden (hnfα i hi))
      (fun j hj => hle.noForbidden (hnfτ j hj)) hf hsplit'
      (by simp only [ExtLftCtx.splitTarget_length]; omega) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    exact ih k hk₀ hk' hD (hτf k hk') _ _ _ (hmono k hk₀).1 ((hmono k hk₀).2 hc)
      (by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact hA)
      (hμ.imp_right fun ⟨h0, hnb⟩ =>
        ⟨by rw [ExtLftCtx.splitTarget_getElem_ctx]; exact h0, hnb.splitTarget hle hsplit k _⟩)
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ Γ' Α' μ _ _ _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hD hw Γ' Α' μ hle hc hA hμ
    rw [hv, Value.WellFormed.ifThenElse_iff] at hw
    exact .ifThenElse hv (ih₀ hD hw.2.1 _ _ _ hle hc hA hμ) (ih₁ hD hw.2.2 _ _ _ hle hc hA hμ)

/-- **Changing `μ^? = ∅` into `μ^?`** in extended forgettability, when no bindable lifetime is
    below `μ^?`. -/
theorem ExtForgettable.none_mu {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {inside : Bool} {τ : Value} {μ : Option Lifetime} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) (hdisj : ∀ x ∈ Γ.exists, x ∉ Γ.consumed) (hnb : Γ.NotBelow μ)
    (h : ExtForgettable D Δ Γ none Α inside τ) : ExtForgettable D Δ Γ μ Α inside τ :=
  h.mono_mu hD hw Γ Α μ (.refl Γ hdisj) (.refl Γ) (fun _ hβ => Or.inl hβ) (Or.inr ⟨.deadLe .empty, hnb⟩)

/-- **Changing `μ₀` into a longer `μ^?`** in extended forgettability, when no bindable lifetime is
    below `μ^?` (e.g. the lifetime of a mutable borrow shrunk by a chain, moved back). -/
theorem ExtForgettable.le_mu {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {Α : LftSet} {inside : Bool} {τ : Value} {μ₀ μ : Option Lifetime} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) (hdisj : ∀ x ∈ Γ.exists, x ∉ Γ.consumed) (hnb : Γ.NotBelow μ)
    (hle : LftLe Γ.ctx μ₀ μ) (h : ExtForgettable D Δ Γ μ₀ Α inside τ) :
    ExtForgettable D Δ Γ μ Α inside τ :=
  h.mono_mu hD hw Γ Α μ (.refl Γ hdisj) (.refl Γ) (fun _ hβ => Or.inl hβ) (Or.inr ⟨hle, hnb⟩)

end BorrowCheck.BC

end
