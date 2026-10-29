/-
  BorrowCheck.BC.Proofs.ExtAddConsumed — extended subtyping and extended forgettability
  survive adding a fresh lifetime to the context as a live *and consumed* lifetime.

  `ExtLftCtx.AddLiveC α Γ Γ'`: `Γ'` is `Γ` with the lifetime `α`, absent from `Γ`, made live
  possibly above other lifetimes (`LftCtx.AddLiveAbove`), and added to the consumed lifetimes.
  `ExtSubtype.addLiveConsumed_all` is the counterpart of `ExtSubtype.addLive_all`
  (`ExtAddLive.lean`) for a consumed lifetime: a derivation in `Γ` whose endpoints, enclosing
  shared-loan set, mode and innermost forgotten borrow avoid `α` holds in `Γ'`. As there,
  ExtSubtype-Trans and ExtSubtype-FnPtr apply the induction hypothesis at another fresh lifetime
  `ε` in `swap(α, ε)(Γ')` and rename back; every other premise checking a lifetime or a type
  against the forbidden lifetimes checks one of the endpoints, which avoid `α`.

  Consequence (`ExtSubtype.of_subtype_addLiveChain`, K1(a)′ of `reports/exadt-par-w3.md`,
  Session 10): a plain BC step valid in a context `Γ₀` in which the lifetimes of `C` do not
  occur is an extended step binding nothing and consuming `C` in every context reached from
  `Γ₀` by making lifetimes (among which those of `C`) live above existing ones. The plain step
  being valid in the full context is not enough (counterexample in the report). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.ExtAddLive

@[expose] public section

namespace BorrowCheck.BC

/-! ### Adding a fresh live and consumed lifetime -/

/-- `Γ'` is `Γ` with the fresh lifetime `α` made live (`LftCtx.AddLiveAbove`) and consumed,
    with the same bindable lifetimes. Proof-only. -/
def ExtLftCtx.AddLiveC (α : Lifetime) (Γ Γ' : ExtLftCtx) : Prop :=
  Γ.ctx.AddLiveAbove α Γ'.ctx ∧ Γ'.exists = Γ.exists ∧ Γ'.consumed = insert α Γ.consumed ∧
    α ∉ Γ.exists ∧ α ∉ Γ.consumed

namespace ExtLftCtx.AddLiveC

variable {α : Lifetime} {Γ Γ' : ExtLftCtx}

/-- The same addition without consuming `α`. -/
theorem toAddLive (h : Γ.AddLiveC α Γ') :
    Γ.AddLive α (⟨Γ'.ctx, Γ'.exists, Γ.consumed⟩ : ExtLftCtx) :=
  ⟨h.1, h.2.1, rfl, h.2.2.2.1, h.2.2.2.2⟩

theorem forbidden_eq (h : Γ.AddLiveC α Γ') : Γ'.forbidden = insert α Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, h.2.1, h.2.2.1, Finset.union_insert]

theorem not_forbidden (h : Γ.AddLiveC α Γ') : α ∉ Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, Finset.mem_union, not_or]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem notForbidden (h : Γ.AddLiveC α Γ') {a : Option Lifetime} (ha : Γ.NotForbidden a)
    (hα : a ≠ some α) : Γ'.NotForbidden a := by
  intro x hx hm
  rw [h.forbidden_eq, Finset.mem_insert] at hm
  rcases hm with he | hm
  · subst he
    exact hα hx
  · exact ha x hx hm

theorem noForbidden (h : Γ.AddLiveC α Γ') {τ : Value} (hτ : Γ.NoForbidden τ)
    (hα : α ∉ τ.allLifetimes) : Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  rw [h.forbidden_eq, Finset.inter_insert_of_notMem
    (fun hm => hα (Value.lifetimes_subset_allLifetimes _ hm))]
  exact hτ

theorem lftLe (h : Γ.AddLiveC α Γ') {a b : Option Lifetime} (hle : LftLe Γ.ctx a b)
    (ha : a ≠ some α) : LftLe Γ'.ctx a b :=
  h.1.lftLe_of hle ha

theorem lftDead (h : Γ.AddLiveC α Γ') {a : Option Lifetime} (hd : LftDead Γ.ctx a)
    (ha : a ≠ some α) : LftDead Γ'.ctx a :=
  (h.1.dead_iff ha).mpr hd

theorem sealed (h : Γ.AddLiveC α Γ') : Γ.seal.AddLiveC α Γ'.seal :=
  ⟨h.1, rfl, h.forbidden_eq, Finset.notMem_empty _, h.not_forbidden⟩

theorem withExists (h : Γ.AddLiveC α Γ') {X : Finset Lifetime} (hX : α ∉ X) :
    (Γ.withExists X).AddLiveC α (Γ'.withExists X) :=
  ⟨h.1, rfl, h.2.2.1, hX, h.2.2.2.2⟩

open Classical in
theorem restrict (h : Γ.AddLiveC α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    (Γ.restrict a).AddLiveC α (Γ'.restrict a) := by
  have hr := h.toAddLive.restrict ha
  refine ⟨hr.1, hr.2.1, ?_, hr.2.2.2.1, hr.2.2.2.2⟩
  have hc := hr.2.2.1
  simp only [ExtLftCtx.restrict] at hc ⊢
  rw [h.2.2.1, Finset.insert_union, ← hc]

theorem kill (h : Γ.AddLiveC α Γ') {a : Option Lifetime} (ha : a ≠ some α) :
    (Γ.kill a).AddLiveC α (Γ'.kill a) := by
  have hr := h.toAddLive.kill ha
  exact ⟨hr.1, hr.2.1, h.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

theorem extend (h : Γ.AddLiveC α Γ') {βs : List Lifetime} {C : List LftOptConstraint}
    (hβ : α ∉ βs) (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extend βs C).AddLiveC α (Γ'.extend βs C) := by
  have hr := h.toAddLive.extend hβ hC
  exact ⟨hr.1, hr.2.1, h.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩

theorem extendC (h : Γ.AddLiveC α Γ') {C : List LftOptConstraint}
    (hC : ∀ c ∈ C, c.shorter ≠ some α ∧ c.longer ≠ some α) :
    (Γ.extendC C).AddLiveC α (Γ'.extendC C) :=
  h.extend List.not_mem_nil hC

theorem freshBelow (h : Γ.AddLiveC α Γ') {γ : Lifetime} (hγ : γ ≠ α) :
    (Γ.freshBelow γ).AddLiveC α (Γ'.freshBelow γ) :=
  ⟨h.1.freshBelow hγ, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- A split of `Γ` transported to `Γ'`: each component gets the lifetime context of `Γ'` and
    consumes `α` too. -/
theorem split (h : Γ.AddLiveC α Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (fun Γk => (⟨Γ'.ctx, Γk.exists, insert α Γk.consumed⟩ : ExtLftCtx))) ∧
    ∀ k (hk : k < Γs.length),
      Γs[k].AddLiveC α (⟨Γ'.ctx, Γs[k].exists, insert α Γs[k].consumed⟩ : ExtLftCtx) := by
  refine ⟨⟨fun k => by simp, ?_, fun k j hkj => ?_, fun k => ?_⟩, fun k hk => ?_⟩
  · rw [h.2.1]
    intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
    exact hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _,
      by simpa only [Fin.getElem_fin, List.getElem_map] using hk⟩)
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun he =>
      hkj (Fin.ext (by simpa using congrArg Fin.val he))
    simpa only [Fin.getElem_fin, List.getElem_map] using hs.2.2.1 ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hcons := hs.2.2.2 ⟨k.1, hk⟩
    simp only [Fin.getElem_fin] at hcons
    simp only [Fin.getElem_fin, List.getElem_map, h.2.1, h.2.2.1, hcons, Finset.insert_union]
  · have hc : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
    have hcons := hs.2.2.2 ⟨k, hk⟩
    have hsub : Γs[k].exists ⊆ Γ.exists := fun y hy =>
      hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, hy⟩)
    simp only [Fin.getElem_fin] at hcons
    refine ⟨by rw [hc]; exact h.1, rfl, rfl, fun hm => h.2.2.2.1 (hsub hm), ?_⟩
    rw [hcons]
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact h.2.2.2.2 hm
    · exact h.2.2.2.1 (Finset.mem_sdiff.mp hm).1

theorem filterLe_eq (h : Γ.AddLiveC α Γ') {μ : Option Lifetime} (hμ : μ ≠ some α)
    {Α : LftSet} (hΑ : ∀ β ∈ Α, β ≠ some α) :
    LftSet.filterLe Γ'.ctx μ Α = LftSet.filterLe Γ.ctx μ Α :=
  h.toAddLive.filterLe_eq hμ hΑ

theorem filterLe_avoids (h : Γ.AddLiveC α Γ') {μ : Option Lifetime} {Α : LftSet} :
    ∀ β ∈ LftSet.filterLe Γ.ctx μ Α, β ≠ some α :=
  h.toAddLive.filterLe_avoids

theorem cross_eq (h : Γ.AddLiveC α Γ') {m : ExtSubtypeMode}
    (hm : ∀ ρ, m = .sharedExists ρ → ρ ≠ some α) {β : Option Lifetime} (hβ : β ≠ some α) :
    m.cross Γ'.ctx β = m.cross Γ.ctx β :=
  h.toAddLive.cross_eq hm hβ

theorem replaceDead_eq (h : Γ.AddLiveC α Γ') (γ : Lifetime) {τ : Value}
    (hτ : α ∉ τ.allLifetimes) : Value.replaceDead Γ'.ctx γ τ = Value.replaceDead Γ.ctx γ τ :=
  h.1.replaceDead_eq γ hτ

theorem lftComp (h : Γ.AddLiveC α Γ') {v : Variance} {a b : Option Lifetime}
    (hc : LftComp Γ.ctx v a b) (ha : a ≠ some α) (hb : b ≠ some α) : LftComp Γ'.ctx v a b :=
  h.toAddLive.lftComp hc ha hb

theorem lifetimes_subset (h : Γ.AddLiveC α Γ') : Γ'.lifetimes ⊆ insert α Γ.lifetimes := by
  intro x hx
  simp only [ExtLftCtx.lifetimes, Finset.mem_union, h.2.2.1, Finset.mem_insert] at hx
  rcases hx with hx | hx | hx
  · rcases Finset.mem_insert.mp (h.1.lifetimes_subset hx) with he | hx
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · exact Finset.mem_insert.mpr (Or.inl hx)
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

theorem substLifetimes (h : Γ.AddLiveC α Γ') (ρ : Equiv.Perm Lifetime) :
    (Γ.substLifetimes ρ).AddLiveC (ρ α) (Γ'.substLifetimes ρ) :=
  ⟨h.1.substLifetimes ρ, by simp only [ExtLftCtx.substLifetimes_exists, h.2.1],
    by simp only [ExtLftCtx.substLifetimes_consumed, h.2.2.1, Finset.image_insert],
    Lifetime.not_mem_image_perm ρ h.2.2.2.1, Lifetime.not_mem_image_perm ρ h.2.2.2.2⟩

theorem adtLftForgettable (h : Γ.AddLiveC α Γ') {D : DeclCtx} {T : String}
    {αs : List (Option Lifetime)} (hαs : ∀ a ∈ αs, a ≠ some α)
    (hf : ExtAdtLftForgettable D Γ T αs) : ExtAdtLftForgettable D Γ' T αs := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hnf, hcons⟩ := hf
  have herase : (LftCtx.AddLiveAbove.erase α) none = none := by
    simp [LftCtx.AddLiveAbove.erase]
  refine ⟨T_d, hd, αs'.map (LftCtx.AddLiveAbove.erase α), by simpa only [List.length_map] using hlen,
    fun i hi => ?_, fun i hi => ?_, fun c hc => ?_⟩
  · have hc := h.toAddLive.lftComp_erase (hcomp i hi)
    rw [LftCtx.AddLiveAbove.erase_of_ne (hαs _ (List.getElem_mem hi))] at hc
    simpa only [List.getElem_map] using hc
  · simp only [List.length_map] at hi
    simp only [List.getElem_map]
    refine h.notForbidden ?_ (LftCtx.AddLiveAbove.erase_ne α _)
    intro x hx
    unfold LftCtx.AddLiveAbove.erase at hx
    split at hx
    · exact absurd hx (by simp)
    · exact hnf i hi x hx
  · rw [← TypeDecl.lftArg_map herase, ← TypeDecl.lftArg_map herase]
    exact h.1.lftLe_erase (hcons c hc)

/-- The target context renamed along `swap(α, ε)`, for `ε` fresh, is a target for `ε`. -/
theorem swap {ε : Lifetime} (h : Γ.AddLiveC α Γ') (hε : ε ∉ Γ.lifetimes ∪ Γ.exists) :
    Γ.AddLiveC ε (Γ'.substLifetimes (Equiv.swap α ε)) := by
  have hr := h.substLifetimes (Equiv.swap α ε)
  rw [Equiv.swap_apply_left] at hr
  rwa [ExtLftCtx.substLifetimes_eq_self] at hr
  intro x hx
  refine Equiv.swap_apply_of_ne_of_ne (fun he => ?_) (fun he => hε (he ▸ hx))
  subst he
  simp only [ExtLftCtx.lifetimes, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · exact h.1.1 hx
  · exact h.2.2.2.2 hx
  · exact h.2.2.2.1 hx

end ExtLftCtx.AddLiveC

/-- **Extended subtyping and extended forgettability survive adding a fresh live and consumed
    lifetime** `α` to the lifetime context (`ExtLftCtx.AddLiveC`), when `α` occurs in neither endpoint
    (layout annotations included), nor in the enclosing shared-loan set, the mode or the
    innermost forgotten borrow. The ExtSubtype-Trans and ExtSubtype-FnPtr cases apply the
    induction hypothesis at another fresh lifetime `ε` in `swap(α, ε)(Γ')`, and rename back
    (`ExtSubtype.swap_back`). -/
theorem ExtSubtype.addLiveConsumed_all {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
      (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
      α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ') ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ μ Α inside τ), ∀ (α : Lifetime) (Γ' : ExtLftCtx),
      Γ.AddLiveC α Γ' → μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
      ExtForgettable D Δ Γ' μ Α inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ μ Α inside τ _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
        ExtForgettable D Δ Γ' μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        (∀ β ∈ Α, β ≠ some α) → (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        (∀ ρ, m = .sharedExists ρ → ρ ≠ some α) →
        α ∉ τ.allLifetimes → α ∉ τ'.allLifetimes → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ μ Α inside τ _ => ∀ (α : Lifetime) (Γ' : ExtLftCtx), Γ.AddLiveC α Γ' →
        μ ≠ some α → (∀ β ∈ Α, β ≠ some α) → α ∉ τ.allLifetimes →
        ExtForgettable D Δ Γ' μ Α inside τ)
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf φ Γ' hE _ _ hτ _
    exact .refl he₀ he₁ (hE.noForbidden hnf (he₀ ▸ hτ))
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ φ Γ' _ _ _ _ _
    exact .literalValue he₀ he₁
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ _ _ ih₀ ih₁ φ Γ' hE hΑ hm hτ₀ hτ₂
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ Γ.exists ∪ {φ} ∪
      v₀.allLifetimes ∪ v₁.allLifetimes ∪ v₂.allLifetimes ∪ Α.lifetimes ∪ m.lifetimes)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hε
    obtain ⟨⟨⟨⟨⟨⟨hεΓ, hεφ⟩, hε₀⟩, hε₁⟩, hε₂⟩, hεΑ⟩, hεm⟩ := hε
    have hE' := hE.swap (α := φ) (ε := ε) (by simp only [Finset.mem_union, not_or]; exact hεΓ)
    have hΑε : ∀ β ∈ Α, β ≠ some ε := fun β hβ he => hεΑ (by
      subst he
      exact Finset.mem_biUnion.mpr ⟨_, hβ, by simp⟩)
    have hmε : ∀ ρ, m = .sharedExists ρ → ρ ≠ some ε := fun ρ hρ he => hεm (by
      subst he
      exact ExtSubtypeMode.mem_lifetimes hρ)
    have k₀ := ih₀ ε _ hE'.sealed hΑε hmε hε₀ hε₁
    have k₁ := ih₁ ε _ hE'.sealed hΑε hmε hε₁ hε₂
    exact ExtSubtype.swap_back (.transRule k₀ k₁)
      (fun x hx => ⟨fun he => hΑ _ hx (he ▸ rfl), fun he => hΑε _ hx (he ▸ rfl)⟩)
      (fun x hx => ⟨fun he => hm _ hx (he ▸ rfl), fun he => hmε _ hx (he ▸ rfl)⟩)
      ⟨hτ₀, hε₀⟩ ⟨hτ₂, hε₂⟩
  case mutBorrow =>
    intro _ _ m _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .mutBorrow rfl rfl (hE.lftLe hge hτ'.1.1)
      ⟨hE.notForbidden hnf.1 hτ.1.1, hE.notForbidden hnf.2 hτ'.1.1⟩
      (ihp φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.1.2 hτ.1.2) ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2
  case shrBorrow =>
    intro _ _ m _ _ _ _ _ _ he₀ he₁ hge hnf _ ih φ Γ' hE _ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .shrBorrow rfl rfl (hE.lftLe hge hτ'.1)
      ⟨hE.notForbidden hnf.1 hτ.1, hE.notForbidden hnf.2 hτ'.1⟩
      (ih φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_share m hτ'.1) hτ.2 hτ'.2)
  case mutLoan =>
    intro _ _ m _ _ _ _ _ _ he₀ he₁ hle hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .mutLoan rfl rfl (hE.lftLe hle hτ.1)
      ⟨hE.notForbidden hnf.1 hτ.1, hE.notForbidden hnf.2 hτ'.1⟩
      (ih φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
  case resBorrow =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resBorrow rfl rfl (hE.lftLe hle hτ.1.1.1) (hE.lftLe hge hτ'.1.2)
      ⟨hE.notForbidden hnf.1 hτ.1.1.1, hE.notForbidden hnf.2.1 hτ'.1.1.1,
        hE.notForbidden hnf.2.2.1 hτ.1.2, hE.notForbidden hnf.2.2.2 hτ'.1.2⟩ ?_
      (ihf φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.2 hτ.2)
    rw [hE.filterLe_eq hτ.1.2 hΑ]
    exact ihp φ _ hE.sealed hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.1.1.2
      hτ'.1.1.2
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf φ Γ' hE _ _ hτ _
    subst he₀
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .resBorrowActivate rfl he₁ hne (hE.lftDead hdead hτ.1.1.1)
      (hE.notForbidden hnf hτ.1.2)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf φ Γ' hE _ _ _ hτ'
    subst he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .resBorrowRight he₀ rfl
      ⟨hE.notForbidden hnf.1 hτ'.1.1.1, hE.notForbidden hnf.2 hτ'.1.2⟩
  case resLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resLoan rfl rfl (hE.lftLe hge hτ'.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1 hτ.1.1.1.1, hE.notForbidden hnf.2.1 hτ'.1.1.1.1,
        hE.notForbidden hnf.2.2.1 hτ.1.2, hE.notForbidden hnf.2.2.2 hτ'.1.2⟩
      (ihp φ _ hE.sealed LftSet.avoid_empty (ExtSubtypeMode.avoid_strict m) hτ'.1.1.1.2
        hτ.1.1.1.2) ?_
      (ihf φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_strict m) hτ.1.1.2 hτ'.1.1.2
  case resLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .resLoanActivate rfl rfl hne (hE.lftDead hdead hτ.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1 hτ.1.2, hE.notForbidden hnf.2 hτ'.1⟩ hcf
      (ihF φ _ hE (by simp) LftSet.avoid_empty ?_)
      (ihf φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ'.2)
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
    exact ⟨⟨hτ.1.1.1.1, hτ.1.1.1.2⟩, hτ.1.1.2⟩
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf φ Γ' hE _ _ _ hτ'
    subst he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .resLoanDeadRight he₀ rfl hne (hE.lftDead hdead hτ'.1.1.1.1)
      (hE.notForbidden hnf hτ'.1.2) (hE.noForbidden hnfp hτ'.1.1.1.2)
      (hE.noForbidden hnfc hτ'.1.1.2) hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .shrLoan rfl rfl (hE.lftLe hle hτ.1)
      ⟨hE.notForbidden hnf.1 hτ.1, hE.notForbidden hnf.2 hτ'.1⟩
      (ih φ _ (hE.restrict hτ.1) (LftSet.avoid_insert hτ'.1 hΑ) hm hτ.2 hτ'.2)
  case shrLoanSubsumed =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hβ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .shrLoanSubsumed rfl rfl hne hβ (hE.lftLe hle hτ.1)
      ⟨hE.notForbidden hnf.1 hτ.1, hE.notForbidden hnf.2 (hΑ _ hβ)⟩
      (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes] at hτ hτ'
    exact .box rfl rfl (ih φ _ hE hΑ hm hτ hτ')
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hcp hfn ihF φ Γ' hE hΑ _ hτ _
    subst he₀
    exact .bot rfl he₁ (ihF φ _ hE (by simp) hΑ hτ) hcp hfn
  case mutLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .mutLoanDeadLeft rfl rfl hne (hE.lftDead hdead hτ.1)
      (ih φ _ hE hΑ (ExtSubtypeMode.avoid_strict m) hτ.2 hτ')
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .shrLoanDeadLeft rfl rfl hne (hE.lftDead hdead hτ.1)
      (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case mutLoanRight =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hnf _ _ ih ihF φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .mutLoanRight rfl rfl hne (hE.notForbidden hnf hτ'.1)
      (ih φ _ (hE.sealed.kill hτ'.1) hΑ (ExtSubtypeMode.avoid_strict m) hτ hτ'.2)
      (ihF φ _ hE (by simp) hΑ hτ)
  case mutLoanSame =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .mutLoanSame rfl rfl (hE.notForbidden hnf hτ'.1)
      (ih φ _ hE.sealed hΑ (ExtSubtypeMode.avoid_strict m) hτ hτ'.2)
  case shrLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .shrLoanRight rfl rfl (hE.notForbidden hnf hτ'.1)
      (ih φ _ (hE.restrict hτ'.1) (LftSet.avoid_insert hτ'.1 hΑ) hm hτ hτ'.2)
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes] at hτ hτ'
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple rfl rfl hlen hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi φ _ (hEk i (by omega)) hΑ hm (Values.not_mem_allLifetimes_getElem hτ i hi)
      (Values.not_mem_allLifetimes_getElem hτ' i (by omega))
  case adt =>
    intro _ _ m _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih φ Γ' hE _ _ hτ hτ'
    subst he₀ he₁
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    exact .adt rfl rfl hd hlenα hlenτ
      (fun i hi => hE.lftComp (hcomp i hi) (hαs _ (List.getElem_mem hi))
        (hαs' _ (List.getElem_mem (by omega))))
      (fun i hi => ⟨hE.notForbidden (hnfα i hi).1 (hαs _ (List.getElem_mem hi)),
        hE.notForbidden (hnfα i hi).2 (hαs' _ (List.getElem_mem (by omega)))⟩)
      (fun j hj => ⟨hE.noForbidden (hnfτ j hj).1 (Values.not_mem_allLifetimes_getElem hτs j hj),
        hE.noForbidden (hnfτ j hj).2 (Values.not_mem_allLifetimes_getElem hτs' j (by omega))⟩)
      (fun j hj => ih j hj φ _ hE.sealed (ExtSubtypeMode.avoid_extAdtMode _ j m)
        (Values.not_mem_allLifetimes_getElem hτs j hj)
        (Values.not_mem_allLifetimes_getElem hτs' j (by omega)))
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ hτ'
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons rfl rfl hlenτ hc hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hΑ hm (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
      (Values.not_mem_allLifetimes_getElem hτ'.2 k (by omega))
  case consAdt =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    have hγφ : ∀ g ∈ γs.map some, g ≠ some φ := by
      intro g hg he
      subst he
      obtain ⟨γ, hγ, he⟩ := List.mem_map.mp hg
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs'
      (fun τ hτ hm => hτs' (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hγφ
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).AddLiveC φ
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.1]
      exact hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consAdt rfl rfl hd hlenα hlenτ hc hn hlenγ (by rw [hE.2.1]; exact hsub) hnodup
      (fun i hi => hE.notForbidden (hnfα i hi) (hαs' _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs' j hj)) hf
      hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm
      (Values.not_mem_allLifetimes_getElem hτ.2 k hk) (hτf _ (List.getElem_mem hk'))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ'
    have hγφ : ∀ g ∈ γs.map some, g ≠ some φ := by
      intro g hg he
      subst he
      obtain ⟨γ, hγ, he⟩ := List.mem_map.mp hg
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs
      (fun τ hτ hm => hτs (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hγφ
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).AddLiveC φ
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.1]
      exact hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .adtStruct rfl rfl hd hlenα hctor hlenτ hc hlenγ (by rw [hE.2.1]; exact hsub)
      hnodup (fun i hi => hE.notForbidden (hnfα i hi) (hαs _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs j hj))
      hf hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm (hτf _ (List.getElem_mem hk'))
      (Values.not_mem_allLifetimes_getElem hτ'.2 k hk)
  case fnPtr =>
    intro Γ _ _ _ Α m τ_fn τ'_fn γ δ _ _ C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret φ Γ' hE hΑ hm hτ hτ'
    subst hΓ₁ hΓ₂ hΓ₃
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ Γ.exists ∪ {φ, γ, δ} ∪
      βs.toFinset ∪ ιs.toFinset ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes ∪ Α.lifetimes ∪
      m.lifetimes)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset,
      not_or] at hε
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hεΓ, hεX⟩, hεφ, hεγ, hεδ⟩, hεβ⟩, hει⟩, hε₀⟩, hε₁⟩, hεΑ⟩, hεm⟩ := hε
    have hE' := hE.swap (α := φ) (ε := ε) (by simp only [Finset.mem_union, not_or]; exact ⟨hεΓ, hεX⟩)
    have hΑε : ∀ β ∈ Α, β ≠ some ε := fun β hβ he => hεΑ (by
      subst he
      exact Finset.mem_biUnion.mpr ⟨_, hβ, by simp⟩)
    have hmε : ∀ ρ, m = .sharedExists ρ → ρ ≠ some ε := fun ρ hρ he => hεm (by
      subst he
      exact ExtSubtypeMode.mem_lifetimes hρ)
    simp only [Finset.mem_union, not_or] at hγ
    obtain ⟨hεC, hετs, hετ⟩ := Value.not_mem_replaceDead_fnPtr hv₀ hεγ hε₀
    obtain ⟨hεC', hετs', hετ'⟩ := Value.not_mem_replaceDead_fnPtr hv₁ hεγ hε₁
    have hE₁ := hE'.sealed.freshBelow (γ := γ) (fun he => hεγ he.symm)
    have hE₂ := hE₁.extend hεβ (LftVarConstraint.openFree_avoid hεC' hεβ)
    have hE₃ := hE₂.freshBelow (γ := δ) (fun he => hεδ he.symm)
    have hfn : ExtSubtype D Δ (Γ'.substLifetimes (Equiv.swap φ ε)) Α m τ_fn τ'_fn := by
      refine .fnPtr (hE'.noForbidden hnf₀ hε₀) (hE'.noForbidden hnf₁ hε₁) ?_ rfl
        (by rw [hE'.replaceDead_eq γ hε₀]; exact hv₀) (by rw [hE'.replaceDead_eq γ hε₁]; exact hv₁)
        hlen ?_ hC' rfl ?_ rfl hιlen (fun ι hι => hE₃.1.live_of (hιlive ι hι)) hC
        (fun c hc => hE₃.lftLe (hsat c hc) (LftVarConstraint.openFree_avoid hεC hει c hc).1)
        (fun k hk => ihargs k hk ε _ hE₃ LftSet.avoid_empty ExtSubtypeMode.avoid_fnptr
          (Value.not_mem_allLifetimes_openBody (hετs' k (by omega)) hεβ)
          (Value.not_mem_allLifetimes_openBody (hετs k hk) hει))
        (ihret ε _ hE₃ LftSet.avoid_empty ExtSubtypeMode.avoid_fnptr
          (Value.not_mem_allLifetimes_openBody hετ hει)
          (Value.not_mem_allLifetimes_openBody hετ' hεβ))
      · simp only [Finset.mem_union, not_or]
        refine ⟨⟨fun hmem => ?_, hγ.1.2⟩, hγ.2⟩
        rcases Finset.mem_insert.mp (hE'.lifetimes_subset hmem) with he | hmem
        · exact hεγ he.symm
        · exact hγ.1.1 hmem
      · refine ⟨hfr.1, hfr.2.1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
        obtain ⟨hxβ, hx⟩ := Finset.mem_inter.mp hx
        refine Finset.eq_empty_iff_forall_notMem.mp hfr.2.2 x (Finset.mem_inter.mpr ⟨hxβ, ?_⟩)
        simp only [Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        · rcases Finset.mem_insert.mp (hE₁.lifetimes_subset hx) with he | hx
          · subst he
            exact absurd (List.mem_toFinset.mp hxβ) hεβ
          · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr hx)
        · exact Or.inr hx
      · simp only [Finset.mem_union, not_or] at hδ ⊢
        refine ⟨⟨fun hmem => ?_, hδ.1.2⟩, hδ.2⟩
        rcases Finset.mem_insert.mp (hE₂.lifetimes_subset hmem) with he | hmem
        · exact hεδ he.symm
        · exact hδ.1.1 hmem
    exact ExtSubtype.swap_back hfn
      (fun x hx => ⟨fun he => hΑ _ hx (he ▸ rfl), fun he => hΑε _ hx (he ▸ rfl)⟩)
      (fun x hx => ⟨fun he => hm _ hx (he ▸ rfl), fun he => hmε _ hx (he ▸ rfl)⟩)
      ⟨hτ, hε₀⟩ ⟨hτ', hε₁⟩
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne φ Γ' _ _ _ _ _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih φ Γ' hE hΑ hm _ _
    exact .symbolicSubtype he₀ he₁ hne
      (ih φ _ hE hΑ hm (by simp [Value.allLifetimes]) (by simp [Value.allLifetimes]))
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ hτ'
    exact .ifThenElse rfl rfl (ih₀ φ _ hE hΑ hm hτ.1 hτ'.1) (ih₁ φ _ hE hΑ hm hτ.2 hτ'.2)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .sharedShrLoanLeft rfl rfl hsh (ih φ _ (hE.restrict hτ.1) hΑ hm hτ.2 hτ')
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc φ Γ' _ _ _ _ _
    exact .sharedBot he₀ he₁ hsh hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hsh hnf _ ih φ Γ' hE hΑ _ hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ'
    exact .sharedMutLoanRight rfl rfl hsh (hE.notForbidden hnf hτ'.1)
      (ih φ _ (hE.sealed.kill hτ'.1) hΑ ExtSubtypeMode.avoid_sharedStrict hτ hτ'.2)
  case sharedResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf φ Γ' hE hΑ _ hτ
      hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .sharedResLoan rfl rfl hsh (hE.lftLe hge hτ'.1.1.1.1) (hE.lftLe hle hτ.1.2)
      ⟨hE.notForbidden hnf.1 hτ.1.1.1.1, hE.notForbidden hnf.2.1 hτ'.1.1.1.1,
        hE.notForbidden hnf.2.2.1 hτ.1.2, hE.notForbidden hnf.2.2.2 hτ'.1.2⟩ hp ?_
      (ihf φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ]
    exact ihc φ _ hE hE.filterLe_avoids ExtSubtypeMode.avoid_sharedStrict hτ.1.1.2 hτ'.1.1.2
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf φ Γ' hE _ _ hτ _
    subst he₀
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .sharedResLoanActivate rfl he₁ hsh (hE.lftDead hdead hτ.1.1.1.1)
      (hE.notForbidden hnf hτ.1.2) hpc hcf
  case mutBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .mutBorrowExists rfl rfl hmρ (hE.lftLe hge hτ'.1.1)
      ⟨hE.notForbidden hnf.1 hτ.1.1, hE.notForbidden hnf.2 hτ'.1.1⟩ hcp ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ, hE.cross_eq hm hτ'.1.1]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_cross hm hτ'.1.1) hτ.2 hτ'.2
  case sharedMutLoanExists =>
    intro _ _ _ _ _ ρ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .sharedMutLoanExists rfl rfl hmρ (hE.lftLe hle (hm ρ hmρ))
      ⟨hE.notForbidden hnf.1 hτ.1, hE.notForbidden hnf.2.1 (hm ρ hmρ),
        hE.notForbidden hnf.2.2 hτ'.1⟩
      (ih φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
  case sharedResLoanExists =>
    intro _ _ _ _ _ ρ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf φ Γ' hE hΑ hm
      hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    refine .sharedResLoanExists rfl rfl hmρ (hE.lftLe hge hτ'.1.1.1.1)
      (hE.lftLe hle (hm ρ hmρ))
      ⟨hE.notForbidden hnf.1 hτ.1.1.1.1, hE.notForbidden hnf.2.1 hτ'.1.1.1.1,
        hE.notForbidden hnf.2.2.1 (hm ρ hmρ), hE.notForbidden hnf.2.2.2.1 hτ.1.2,
        hE.notForbidden hnf.2.2.2.2 hτ'.1.2⟩ hcp ?_
      (ihf φ _ hE.sealed hΑ ExtSubtypeMode.avoid_sharedStrict hτ.2 hτ'.2)
    rw [hE.filterLe_eq hτ.1.1.1.1 hΑ, hE.cross_eq hm hτ'.1.1.1.1]
    exact ihc φ _ hE hE.filterLe_avoids (ExtSubtypeMode.avoid_cross hm hτ'.1.1.1.1) hτ.1.1.2
      hτ'.1.1.2
  case sharedResBorrowExists =>
    intro _ _ _ _ _ ρ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf φ Γ' hE _ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ hτ'
    exact .sharedResBorrowExists rfl rfl hmρ (hE.lftLe hle (hm ρ hmρ)) (hE.lftLe hge hτ'.1.2)
      ⟨hE.notForbidden hnf.1 hτ.1.1.1, hE.notForbidden hnf.2.1 (hm ρ hmρ),
        hE.notForbidden hnf.2.2.1 hτ'.1.1.1, hE.notForbidden hnf.2.2.2.1 hτ.1.2,
        hE.notForbidden hnf.2.2.2.2 hτ'.1.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ ρ _ _ _ _ _ he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf φ Γ' hE _ hm hτ
      _
    subst he₀
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    exact .sharedAdtStructView rfl he₁ hmρ hd hctor hsv hlenα hlenτ
      (fun i hi => hE.notForbidden (hnfα i hi) (hαs _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs j hj))
      (hE.notForbidden hnfρ (hm ρ hmρ)) hf
  case sharedConsAdtView =>
    intro _ _ _ _ _ ρ _ T_d n _ _ _ _ _ Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih φ Γ' hE hΑ hm hτ hτ'
    subst he₀ he₁
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hαs', hτs'⟩ := Value.not_mem_allLifetimes_adt hτ'
    have hρφ : ∀ g ∈ T_d.existsArgs n ρ, g ≠ some φ := by
      intro g hg
      simp only [TypeDecl.existsArgs] at hg
      rw [List.eq_of_mem_replicate hg]
      exact hm ρ hmρ
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs'
      (fun τ hτ hm => hτs' (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩))) hρφ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .sharedConsAdtView rfl rfl hmρ hd hn hlenα hlenτ hc
      (fun i hi => hE.notForbidden (hnfα i hi) (hαs' _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs' j hj))
      (hE.notForbidden hnfρ (hm ρ hmρ)) hf hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' φ _ (hEk k (by omega)) hΑ hm
      (Values.not_mem_allLifetimes_getElem hτ.2 k hk) (hτf _ (List.getElem_mem hk'))
  case covariant =>
    intro _ _ _ _ _ ih φ Γ' hE hm hτ hτ'
    exact .covariant (ih φ _ hE LftSet.avoid_empty hm hτ hτ')
  case contravariant =>
    intro _ _ _ _ _ ih φ Γ' hE hm hτ hτ'
    exact .contravariant (ih φ _ hE LftSet.avoid_empty hm hτ' hτ)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ φ Γ' hE hm hτ hτ'
    exact .invariant (ih₁ φ _ hE LftSet.avoid_empty hm hτ hτ')
      (ih₂ φ _ hE LftSet.avoid_empty hm hτ' hτ)
  case fVar =>
    intro _ _ _ _ _ _ hv htv φ Γ' _ _ _ _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes] at hτ
    exact .box rfl (ih φ _ hE hμ hΑ hτ)
  case fLit =>
    intro _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf φ Γ' hE _ _ hτ
    exact .shrBorrow hv (hE.noForbidden hnf (hv ▸ hτ))
  case fBot =>
    intro _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf φ Γ' hE _ _ hτ
    exact .fnPtr hv (hE.noForbidden hnf (hv ▸ hτ))
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes] at hτ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple rfl hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi φ _ (hEk i (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ i hi)
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    exact .mutLoan rfl (hE.notForbidden hnf hτ.1) (ih φ _ hE.sealed hμ hΑ hτ.2)
      (hor.imp_right fun hd => hE.lftDead hd hτ.1)
  case fShrLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .shrLoan rfl (hE.notForbidden hnf hτ.1)
      (ih φ _ (hE.restrict hτ.1) hμ (LftSet.avoid_insert hτ.1 hΑ) hτ.2) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hE.lftDead h hτ.1))
    · exact Or.inr (Or.inr ⟨γ, hγ, hE.notForbidden hnfγ (hΑ γ hγ), hE.lftLe hβγ hτ.1⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ _ _ _ hv hnf _ _ ihs ihf φ Γ' hE _ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .mutBorrow rfl (hE.notForbidden hnf hτ.1.1)
      (ihs φ _ (hE.kill hτ.1.1) LftSet.avoid_empty ExtSubtypeMode.avoid_regular hτ.2 hτ.1.2) ?_
    rw [hE.filterLe_eq hτ.1.1 hΑ]
    exact ihf φ _ hE hτ.1.1 hE.filterLe_avoids hτ.2
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .resBorrow rfl (ih φ _ hE hμ hΑ ?_)
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
    exact ⟨⟨hτ.1.2, hτ.2⟩, hτ.1.1.2⟩
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or,
      LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt] at hτ
    refine .resLoan rfl (ih₁ φ _ hE hμ hΑ ?_) (ih₂ φ _ hE hμ hΑ ?_)
    · simp only [Value.allLifetimes, Finset.mem_union, not_or,
        LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
      exact ⟨⟨hτ.1.1.1.1, hτ.1.1.1.2⟩, hτ.1.1.2⟩
    · simp only [Value.allLifetimes, Finset.mem_union, not_or,
        LftVar.monadLift_eq_ofOpt, LftVar.not_mem_freeLifetimes_ofOpt]
      exact ⟨hτ.1.2, hτ.2⟩
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih φ Γ' hE _ _ hτ
    subst hv
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    exact .adt rfl hd hlenα hlenτ
      (fun i hi => hE.notForbidden (hnfα i hi) (hαs _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs j hj))
      (hE.adtLftForgettable hαs hlft)
      (fun j hj hf => ih j hj hf φ _ hE.sealed (by simp) LftSet.avoid_empty
        (Values.not_mem_allLifetimes_getElem hτs j hj))
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons rfl hd hlenτ hn hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
  case fConsExists =>
    intro Γ _ μ _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih φ Γ' hE hμ hΑ hτ
    subst hΓ hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    have hC : ∀ c ∈ LftOptConstraint.leEach μ γs, c.shorter ≠ some φ ∧ c.longer ≠ some φ := by
      intro c hc
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
      refine ⟨hμ, fun he => ?_⟩
      simp only [Option.some.injEq] at he
      subst he
      exact hE.2.2.2.1 (hsub (List.mem_toFinset.mpr hγ))
    have hE₁ : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach μ γs)).AddLiveC φ
        ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach μ γs)) := by
      rw [hE.2.1]
      exact (hE.withExists (fun hm => hE.2.2.2.1 (Finset.mem_sdiff.mp hm).1)).extendC hC
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consExists rfl hd hlenτ hn hlenυ hlenγ (by rw [hE.2.1]; exact hsub) hnodup rfl
      hsplit' (by simp only [List.length_map]; omega) (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk φ _ (hEk k (by omega)) hμ hΑ (Values.not_mem_allLifetimes_getElem hτ.2 k hk)
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih φ Γ'
      hE hμ hΑ hτ
    subst hv
    obtain ⟨hαs, hτs⟩ := Value.not_mem_allLifetimes_adt hτ
    have hτf := TypeDecl.not_mem_allLifetimes_fieldTypes hf hαs
      (fun τ hτ hm => hτs (Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨τ, hτ, hm⟩)))
      (fun g hg => absurd hg List.not_mem_nil)
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .struct rfl hd hlenα hlenτ hone hnoex
      (fun i hi => hE.notForbidden (hnfα i hi) (hαs _ (List.getElem_mem hi)))
      (fun j hj => hE.noForbidden (hnfτ j hj) (Values.not_mem_allLifetimes_getElem hτs j hj))
      hf hsplit'
      (by simp only [List.length_map]; exact hlenΓ) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    simp only [List.getElem_map]
    exact ih k hk₀ hk' φ _ (hEk k hk₀) hμ hΑ (hτf _ (List.getElem_mem hk'))
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv φ Γ' _ _ _ _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ φ Γ' hE hμ hΑ hτ
    subst hv
    simp only [Value.allLifetimes, Finset.mem_union, not_or] at hτ
    exact .ifThenElse rfl (ih₀ φ _ hE hμ hΑ hτ.1) (ih₁ φ _ hE hμ hΑ hτ.2)

/-! ### Chains of additions; K1(a)′ -/

/-- `Γ'` is reached from `Γ` by making the lifetimes `ls` live one after the other, each
    absent before and placed above existing lifetimes (`LftCtx.AddLiveAbove`). Proof-only. -/
def LftCtx.AddLiveChain : List Lifetime → LftCtx → LftCtx → Prop
  | [], Γ, Γ' => Γ' = Γ
  | α :: ls, Γ, Γ' => ∃ Γ₁, Γ.AddLiveAbove α Γ₁ ∧ LftCtx.AddLiveChain ls Γ₁ Γ'

/-- **Extended subtyping along a chain of additions**: a derivation in `⟨Γ₀, X, K⟩` whose
    endpoints, enclosing shared-loan set and mode avoid the added lifetimes `ls` holds in
    `⟨Γ, X, K ∪ C⟩`, for every `C` among the added lifetimes (made consumed as they are
    added; `ExtSubtype.addLiveConsumed_all`; the others by `ExtSubtype.addLive_all`). -/
theorem ExtSubtype.addLiveChain {D : DeclCtx} {Δ : TyVarCtx} {Α : LftSet} {m : ExtSubtypeMode}
    {τ τ' : Value} :
    ∀ (ls : List Lifetime) (Γ₀ Γ : LftCtx) (X K C : Finset Lifetime),
      LftCtx.AddLiveChain ls Γ₀ Γ → ls.Nodup → C ⊆ ls.toFinset →
      (∀ l ∈ ls, l ∉ X ∧ l ∉ K ∧ (∀ β ∈ Α, β ≠ some l) ∧
        (∀ ρ, m = .sharedExists ρ → ρ ≠ some l) ∧ l ∉ τ.allLifetimes ∧ l ∉ τ'.allLifetimes) →
      ExtSubtype D Δ ⟨Γ₀, X, K⟩ Α m τ τ' → ExtSubtype D Δ ⟨Γ, X, K ∪ C⟩ Α m τ τ'
  | [], Γ₀, Γ, X, K, C, hch, _, hC, _, h => by
      have hΓ : Γ = Γ₀ := hch
      have hC0 : C = ∅ := Finset.subset_empty.mp (by simpa using hC)
      subst hΓ hC0
      simpa only [Finset.union_empty] using h
  | α :: ls, Γ₀, Γ, X, K, C, hch, hnd, hC, hav, h => by
      obtain ⟨Γ₁, hadd, hch'⟩ := hch
      have hαls : α ∉ ls := (List.nodup_cons.mp hnd).1
      have hnd' : ls.Nodup := (List.nodup_cons.mp hnd).2
      obtain ⟨hαX, hαK, hαΑ, hαm, hατ, hατ'⟩ := hav α List.mem_cons_self
      by_cases hαC : α ∈ C
      case pos =>
        have h₁ : ExtSubtype D Δ ⟨Γ₁, X, insert α K⟩ Α m τ τ' :=
          ExtSubtype.addLiveConsumed_all.1 h α _ ⟨hadd, rfl, rfl, hαX, hαK⟩ hαΑ hαm hατ hατ'
        have hC' : C.erase α ⊆ ls.toFinset := by
          intro x hx
          obtain ⟨hxα, hxC⟩ := Finset.mem_erase.mp hx
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hC hxC)) with he | hx
          · exact absurd he hxα
          · exact List.mem_toFinset.mpr hx
        have hav' : ∀ l ∈ ls, l ∉ X ∧ l ∉ insert α K ∧ (∀ β ∈ Α, β ≠ some l) ∧
            (∀ ρ, m = .sharedExists ρ → ρ ≠ some l) ∧ l ∉ τ.allLifetimes ∧
            l ∉ τ'.allLifetimes := by
          intro l hl
          obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hav l (List.mem_cons_of_mem _ hl)
          refine ⟨h₁, fun hm => ?_, h₃, h₄, h₅, h₆⟩
          rcases Finset.mem_insert.mp hm with he | hm
          · subst he
            exact hαls hl
          · exact h₂ hm
        have h₂ := ExtSubtype.addLiveChain ls Γ₁ Γ X (insert α K) (C.erase α) hch' hnd' hC'
          hav' h₁
        have hKC : insert α K ∪ C.erase α = K ∪ C := by
          rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hαC]
        rwa [hKC] at h₂
      case neg =>
        have h₁ : ExtSubtype D Δ ⟨Γ₁, X, K⟩ Α m τ τ' :=
          ExtSubtype.addLive_all.1 h α _ ⟨hadd, rfl, rfl, hαX, hαK⟩ hαΑ hαm hατ hατ'
        have hC' : C ⊆ ls.toFinset := by
          intro x hx
          rcases List.mem_cons.mp (List.mem_toFinset.mp (hC hx)) with he | hx'
          · subst he
            exact absurd hx hαC
          · exact List.mem_toFinset.mpr hx'
        exact ExtSubtype.addLiveChain ls Γ₁ Γ X K C hch' hnd' hC'
          (fun l hl => hav l (List.mem_cons_of_mem _ hl)) h₁

/-- **K1(a)′: a plain step that does not use the consumed lifetimes is an extended step
    consuming them.** A plain BC step valid in `Γ₀`, whose endpoints and enclosing
    shared-loan set avoid the lifetimes `ls` added from `Γ₀` to `Γ`, is an extended step
    binding nothing and consuming `C` in `Γ`, for every `C` among the added lifetimes. The step
    must hold in `Γ₀`, where the lifetimes of `C` do not occur: a plain step in `Γ` itself is
    not enough (`reports/exadt-par-w3.md`, Session 10: an ADT whose `adt_lft_forgettable`
    witness can only be a lifetime of `C`). -/
theorem ExtSubtype.of_subtype_addLiveChain {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Α : LftSet} {τ τ' : Value} {ls : List Lifetime} {C : Finset Lifetime}
    (h : Subtype D Δ Γ₀ Α τ τ') (hch : LftCtx.AddLiveChain ls Γ₀ Γ) (hnd : ls.Nodup)
    (hC : C ⊆ ls.toFinset) (hΑ : ∀ l ∈ ls, ∀ β ∈ Α, β ≠ some l)
    (hτ : ∀ l ∈ ls, l ∉ τ.allLifetimes) (hτ' : ∀ l ∈ ls, l ∉ τ'.allLifetimes) :
    ExtSubtype D Δ ⟨Γ, ∅, C⟩ Α .regular τ τ' := by
  have h₀ : ExtSubtype D Δ ⟨Γ₀, ∅, ∅⟩ Α .regular τ τ' := h.toExt
  have key := ExtSubtype.addLiveChain (D := D) (Δ := Δ) (Α := Α) (m := .regular) (τ := τ)
    (τ' := τ') ls Γ₀ Γ ∅ ∅ C hch hnd hC
    (fun l hl => ⟨Finset.notMem_empty _, Finset.notMem_empty _, hΑ l hl,
      fun _ hρ => (by cases hρ), hτ l hl, hτ' l hl⟩) h₀
  simpa only [Finset.empty_union] using key

end BorrowCheck.BC
