module

public import BorrowCheck.BC.Proofs.ExtEquivCtx

@[expose] public section

/-!
# Extended subtyping out of a sealed context

A derivation in the sealed context `Γ° = ⟨Γ.ctx, ∅, Γ.forbidden⟩` binds nothing; it is a
derivation in `Γ` itself when the bindable lifetimes of `Γ` are not consumed
(`ExtSubtype.of_seal`). The induction carries `ExtLftCtx.Unseal Γ₁ Γ₂`: mutually weakening
lifetime contexts, the bindable lifetimes of `Γ₁` among those of `Γ₂`, the bindable lifetimes
of `Γ₂` not consumed by `Γ₂`, and nothing forbidden in `Γ₂` that is not forbidden in `Γ₁`.
Every premise context of a rule is built by an operation preserving the relation: a split of
`Γ₁` is matched by the split of `Γ₂` giving each component the same bindable lifetimes, and a
binding rule binds the same lifetimes in both. Proof-only.
-/

namespace BorrowCheck.BC

/-- `Γ'` binds at least what `Γ` binds, forbids at most what `Γ` forbids, does not consume
    its own bindable lifetimes, and has a mutually weakening lifetime context. Proof-only. -/
structure ExtLftCtx.Unseal (Γ Γ' : ExtLftCtx) : Prop where
  le : Ctx.Le Γ.ctx Γ'.ctx
  ge : Ctx.Le Γ'.ctx Γ.ctx
  exists_sub : Γ.exists ⊆ Γ'.exists
  disj : Γ'.exists ∩ Γ'.consumed = ∅
  forbidden_sub : Γ'.forbidden ⊆ Γ.forbidden

namespace ExtLftCtx.Unseal

variable {Γ Γ' : ExtLftCtx}

/-- The sealed context and the context itself. -/
theorem of_seal (hdisj : Γ.exists ∩ Γ.consumed = ∅) : Γ.seal.Unseal Γ :=
  ⟨Ctx.Le.refl _, Ctx.Le.refl _, Finset.empty_subset _, hdisj, by
    simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, Finset.empty_union]
    exact subset_rfl⟩

/-- The equivalence of the bare lifetime contexts, which transports the facts on orderings. -/
theorem toEquiv (h : Γ.Unseal Γ') :
    (⟨Γ.ctx, ∅, ∅⟩ : ExtLftCtx).Equiv ⟨Γ'.ctx, ∅, ∅⟩ :=
  ⟨h.le, h.ge, rfl, subset_rfl⟩

theorem lftLe (h : Γ.Unseal Γ') {a b : Option Lifetime} (hab : LftLe Γ.ctx a b) :
    LftLe Γ'.ctx a b :=
  h.le.lftLe hab

theorem lftLe_eq (h : Γ.Unseal Γ') : LftLe Γ'.ctx = LftLe Γ.ctx :=
  h.toEquiv.lftLe_eq

theorem lftDead (h : Γ.Unseal Γ') {a : Option Lifetime} (ha : LftDead Γ.ctx a) :
    LftDead Γ'.ctx a :=
  h.le.lftDead ha

theorem live_eq (h : Γ.Unseal Γ') : Γ'.ctx.live = Γ.ctx.live :=
  Ctx.Le.live_eq h.le h.ge

theorem lftLive (h : Γ.Unseal Γ') {x : Lifetime} (hx : LftLive Γ.ctx x) : LftLive Γ'.ctx x :=
  h.toEquiv.lftLive hx

/-- A lifetime both bindable and consumed in `Γ'` does not exist. -/
theorem not_mem_both (h : Γ.Unseal Γ') {x : Lifetime} (he : x ∈ Γ'.exists)
    (hc : x ∈ Γ'.consumed) : False := by
  have hm : x ∈ Γ'.exists ∩ Γ'.consumed := Finset.mem_inter.mpr ⟨he, hc⟩
  rw [h.disj] at hm
  exact Finset.notMem_empty x hm

theorem consumed_sub (h : Γ.Unseal Γ') : Γ'.consumed ⊆ Γ.consumed := by
  intro x hx
  have hf : x ∈ Γ.forbidden := h.forbidden_sub (Finset.mem_union_right _ hx)
  rcases Finset.mem_union.mp hf with he | hc
  · exact (h.not_mem_both (h.exists_sub he) hx).elim
  · exact hc

/-- A bindable lifetime of `Γ'` is bindable or consumed in `Γ`. -/
theorem exists_forbidden (h : Γ.Unseal Γ') {x : Lifetime} (he : x ∈ Γ'.exists) :
    x ∈ Γ.exists ∨ x ∈ Γ.consumed :=
  Finset.mem_union.mp (h.forbidden_sub (Finset.mem_union_left _ he))

theorem notForbidden (h : Γ.Unseal Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden α :=
  fun a ha hmem => hα a ha (h.forbidden_sub hmem)

theorem noForbidden (h : Γ.Unseal Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  exact ExtLftCtx.Equiv.inter_eq_empty_of_subset hτ h.forbidden_sub

theorem lifetimes_subset (h : Γ.Unseal Γ') : Γ'.lifetimes ⊆ Γ.lifetimes := by
  simp only [ExtLftCtx.lifetimes, LftCtx.lifetimes_eq_live, h.live_eq]
  exact Finset.union_subset_union subset_rfl h.consumed_sub

theorem filterLe_eq (h : Γ.Unseal Γ') (μ : Option Lifetime) (Α : LftSet) :
    LftSet.filterLe Γ'.ctx μ Α = LftSet.filterLe Γ.ctx μ Α :=
  h.toEquiv.filterLe_eq μ Α

theorem cross_eq (h : Γ.Unseal Γ') (m : ExtSubtypeMode) (β : Option Lifetime) :
    m.cross Γ'.ctx β = m.cross Γ.ctx β :=
  h.toEquiv.cross_eq m β

theorem replaceDead_eq (h : Γ.Unseal Γ') (γ : Lifetime) (τ : Value) :
    Value.replaceDead Γ'.ctx γ τ = Value.replaceDead Γ.ctx γ τ :=
  h.toEquiv.replaceDead_eq γ τ

theorem sealed (h : Γ.Unseal Γ') : Γ.seal.Unseal Γ'.seal :=
  ⟨h.le, h.ge, subset_rfl, Finset.empty_inter _, by
    simp only [ExtLftCtx.seal, ExtLftCtx.forbidden, Finset.empty_union]
    exact h.forbidden_sub⟩

open Classical in
theorem restrict (h : Γ.Unseal Γ') (α : Option Lifetime) :
    (Γ.restrict α).Unseal (Γ'.restrict α) := by
  refine ⟨h.le, h.ge, ?_, ?_, ?_⟩
  · simp only [ExtLftCtx.restrict]
    rw [h.lftLe_eq]
    exact Finset.filter_subset_filter _ h.exists_sub
  · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    simp only [ExtLftCtx.restrict, Finset.mem_inter, Finset.mem_union, Finset.mem_filter] at hx
    obtain ⟨⟨he, hle⟩, hc | ⟨_, hn⟩⟩ := hx
    · exact h.not_mem_both he hc
    · exact hn hle
  · intro x hx
    simp only [ExtLftCtx.restrict, ExtLftCtx.forbidden, Finset.mem_union,
      Finset.mem_filter] at hx ⊢
    rw [h.lftLe_eq] at hx
    rcases hx with ⟨he, _⟩ | hc | ⟨he, _⟩
    · rcases h.exists_forbidden he with he' | hc'
      · by_cases hle : LftLe Γ.ctx α (some x)
        · exact Or.inl ⟨he', hle⟩
        · exact Or.inr (Or.inr ⟨he', hle⟩)
      · exact Or.inr (Or.inl hc')
    · exact Or.inr (Or.inl (h.consumed_sub hc))
    · rcases h.exists_forbidden he with he' | hc'
      · by_cases hle : LftLe Γ.ctx α (some x)
        · exact Or.inl ⟨he', hle⟩
        · exact Or.inr (Or.inr ⟨he', hle⟩)
      · exact Or.inr (Or.inl hc')

/-- Restricting the bindable lifetimes to a set `L` (as `kill` and `extend` do). -/
private theorem inter_parts (h : Γ.Unseal Γ') {Γ₁ Γ₂ : ExtLftCtx} (L : Finset Lifetime)
    (hle : Ctx.Le Γ₁.ctx Γ₂.ctx) (hge : Ctx.Le Γ₂.ctx Γ₁.ctx)
    (h₁e : Γ₁.exists = Γ.exists ∩ L) (h₂e : Γ₂.exists = Γ'.exists ∩ L)
    (h₁c : Γ₁.consumed = Γ.consumed) (h₂c : Γ₂.consumed = Γ'.consumed) : Γ₁.Unseal Γ₂ := by
  refine ⟨hle, hge, ?_, ?_, ?_⟩
  · rw [h₁e, h₂e]
    exact Finset.inter_subset_inter_right h.exists_sub
  · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    rw [h₂e, h₂c] at hx
    obtain ⟨hxe, hxc⟩ := Finset.mem_inter.mp hx
    exact h.not_mem_both (Finset.mem_inter.mp hxe).1 hxc
  · intro x hx
    simp only [ExtLftCtx.forbidden, h₁e, h₂e, h₁c, h₂c, Finset.mem_union,
      Finset.mem_inter] at hx ⊢
    rcases hx with ⟨he, hl⟩ | hc
    · rcases h.exists_forbidden he with he' | hc'
      · exact Or.inl ⟨he', hl⟩
      · exact Or.inr hc'
    · exact Or.inr (h.consumed_sub hc)

theorem kill (h : Γ.Unseal Γ') (α : Option Lifetime) : (Γ.kill α).Unseal (Γ'.kill α) :=
  h.inter_parts (Γ.ctx.kill α).live (h.le.kill α) (h.ge.kill α) rfl
    (by simp only [ExtLftCtx.kill, Ctx.Le.live_eq (h.le.kill α) (h.ge.kill α)]) rfl rfl

theorem extend (h : Γ.Unseal Γ') {βs : List Lifetime} (hβs : ∀ β ∈ βs, β ∉ Γ.ctx.live)
    (C : List LftOptConstraint) : (Γ.extend βs C).Unseal (Γ'.extend βs C) := by
  have hβs' : ∀ β ∈ βs, β ∉ Γ'.ctx.live := by
    rw [h.live_eq]
    exact hβs
  have h₁ := h.le.extend hβs C
  have h₂ := h.ge.extend hβs' C
  exact h.inter_parts (Γ.ctx.extend βs C).live h₁ h₂ rfl
    (by simp only [ExtLftCtx.extend, Ctx.Le.live_eq h₁ h₂]) rfl rfl

theorem extendC (h : Γ.Unseal Γ') (C : List LftOptConstraint) :
    (Γ.extendC C).Unseal (Γ'.extendC C) :=
  h.extend (fun _ hβ => absurd hβ List.not_mem_nil) C

theorem freshBelow (h : Γ.Unseal Γ') (γ : Lifetime) :
    (Γ.freshBelow γ).Unseal (Γ'.freshBelow γ) :=
  ⟨h.le.freshBelow_of_live_eq h.live_eq γ, h.ge.freshBelow_of_live_eq h.live_eq.symm γ,
    h.exists_sub, h.disj, h.forbidden_sub⟩

/-- Binding the same lifetimes on both sides. -/
theorem withExistsDiff (h : Γ.Unseal Γ') (s : Finset Lifetime) :
    (Γ.withExists (Γ.exists \ s)).Unseal (Γ'.withExists (Γ'.exists \ s)) := by
  refine ⟨h.le, h.ge, Finset.sdiff_subset_sdiff h.exists_sub subset_rfl, ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    simp only [ExtLftCtx.withExists, Finset.mem_inter, Finset.mem_sdiff] at hx
    exact h.not_mem_both hx.1.1 hx.2
  · intro x hx
    simp only [ExtLftCtx.withExists, ExtLftCtx.forbidden, Finset.mem_union,
      Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨he, hs⟩ | hc
    · rcases h.exists_forbidden he with he' | hc'
      · exact Or.inl ⟨he', hs⟩
      · exact Or.inr hc'
    · exact Or.inr (h.consumed_sub hc)

/-- A split of `Γ` matched by the split of `Γ'` giving each component the same bindable
    lifetimes. -/
theorem split (h : Γ.Unseal Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (fun Γk => (⟨Γ'.ctx, Γk.exists, Γ'.consumed ∪ (Γ'.exists \ Γk.exists)⟩ :
      ExtLftCtx))) ∧
    ∀ k (hk : k < Γs.length),
      Γs[k].Unseal (⟨Γ'.ctx, Γs[k].exists, Γ'.consumed ∪ (Γ'.exists \ Γs[k].exists)⟩ :
        ExtLftCtx) := by
  refine ⟨⟨fun k => by simp, ?_, fun k j hkj => ?_, fun k => by simp⟩, fun k hk => ?_⟩
  · intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
    exact h.exists_sub (hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k.1, by simpa using k.2⟩,
      Finset.mem_univ _, by simpa only [Fin.getElem_fin, List.getElem_map] using hk⟩))
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun he =>
      hkj (Fin.ext (by simpa using congrArg Fin.val he))
    simpa only [Fin.getElem_fin, List.getElem_map] using hs.2.2.1 ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
  · have hc : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
    have hcons := hs.2.2.2 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hcons
    have hEk : Γs[k].exists ⊆ Γ.exists := fun x hx =>
      hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, by simpa using hx⟩)
    refine ⟨?_, ?_, subset_rfl, ?_, ?_⟩
    · rw [hc]
      exact h.le
    · rw [hc]
      exact h.ge
    · refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx
      obtain ⟨hxk, hc' | ⟨_, hn⟩⟩ := hx
      · exact h.not_mem_both (h.exists_sub (hEk hxk)) hc'
      · exact hn hxk
    · intro x hx
      simp only [ExtLftCtx.forbidden, Finset.mem_union, Finset.mem_sdiff] at hx
      simp only [ExtLftCtx.forbidden, hcons, Finset.mem_union, Finset.mem_sdiff]
      rcases hx with hxk | hc' | ⟨he', hn⟩
      · exact Or.inl hxk
      · exact Or.inr (Or.inl (h.consumed_sub hc'))
      · rcases h.exists_forbidden he' with he | hc''
        · exact Or.inr (Or.inr ⟨he, hn⟩)
        · exact Or.inr (Or.inl hc'')

end ExtLftCtx.Unseal

/-! ### Extended subtyping along `Unseal` -/

/-- **Extended subtyping and forgettability along `ExtLftCtx.Unseal`.** -/
theorem ExtSubtype.unseal_all {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' →
      ExtSubtype D Δ Γ' Α m τ τ') ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' →
      ExtForgettable D Δ Γ' α Α inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ α Α inside τ _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' →
        ExtForgettable D Δ Γ' α Α inside τ)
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
      (fun Γ Α m τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ α Α inside τ _ => ∀ Γ' : ExtLftCtx, Γ.Unseal Γ' →
        ExtForgettable D Δ Γ' α Α inside τ)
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
    intro _ _ _ _ _ _ he₀ he₁ hnf Γ' hE
    exact .refl he₀ he₁ (hE.noForbidden hnf)
  case literalValue =>
    intro _ _ _ _ _ _ he₀ he₁ Γ' _
    exact .literalValue he₀ he₁
  case transRule =>
    intro _ _ _ _ _ _ _ _ ih₀ ih₁ Γ' hE
    exact .transRule (ih₀ _ hE.sealed) (ih₁ _ hE.sealed)
  case mutBorrow =>
    intro _ _ _ _ _ α _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc Γ' hE
    refine .mutBorrow he₀ he₁ (hE.lftLe hge) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ihp _ hE.sealed) ?_
    rw [hE.filterLe_eq]
    exact ihc _ hE
  case shrBorrow =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ ih Γ' hE
    exact .shrBorrow he₀ he₁ (hE.lftLe hge) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih _ hE.sealed)
  case mutLoan =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hle hnf _ ih Γ' hE
    exact .mutLoan he₀ he₁ (hE.lftLe hle) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih _ hE.sealed)
  case resBorrow =>
    intro _ _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf Γ' hE
    refine .resBorrow he₀ he₁ (hE.lftLe hle) (hE.lftLe hge)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩ ?_ (ihf _ hE.sealed)
    rw [hE.filterLe_eq]
    exact ihp _ hE.sealed
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf Γ' hE
    exact .resBorrowActivate he₀ he₁ hne (hE.lftDead hdead) (hE.notForbidden hnf)
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf Γ' hE
    exact .resBorrowRight he₀ he₁ ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
  case resLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf Γ' hE
    refine .resLoan he₀ he₁ (hE.lftLe hge) (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩ (ihp _ hE.sealed) ?_ (ihf _ hE.sealed)
    rw [hE.filterLe_eq]
    exact ihc _ hE
  case resLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf Γ' hE
    exact .resLoanActivate he₀ he₁ hne (hE.lftDead hdead) (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ hcf (ihF _ hE) (ihf _ hE.sealed)
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf Γ' hE
    exact .resLoanDeadRight he₀ he₁ hne (hE.lftDead hdead) (hE.notForbidden hnf)
      (hE.noForbidden hnfp) (hE.noForbidden hnfc) hpc hcf
  case shrLoan =>
    intro _ _ _ _ _ α _ _ _ he₀ he₁ hle hnf _ ih Γ' hE
    exact .shrLoan he₀ he₁ (hE.lftLe hle) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (ih _ (hE.restrict α))
  case shrLoanSubsumed =>
    intro _ _ _ _ _ α _ _ _ he₀ he₁ hne hβ hle hnf _ ih Γ' hE
    exact .shrLoanSubsumed he₀ he₁ hne hβ (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ (ih _ (hE.restrict α))
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih Γ' hE
    exact .box he₀ he₁ (ih _ hE)
  case bot =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ hc hfn ihF Γ' hE
    exact .bot he₀ he₁ (ihF _ hE) hc hfn
  case mutLoanDeadLeft =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne hdead _ ih Γ' hE
    exact .mutLoanDeadLeft he₀ he₁ hne (hE.lftDead hdead) (ih _ hE)
  case shrLoanDeadLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hdead _ ih Γ' hE
    exact .shrLoanDeadLeft he₀ he₁ hne (hE.lftDead hdead) (ih _ (hE.restrict α))
  case mutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF Γ' hE
    exact .mutLoanRight he₀ he₁ hne (hE.notForbidden hnf) (ih _ (hE.sealed.kill α)) (ihF _ hE)
  case mutLoanSame =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hnf _ ih Γ' hE
    exact .mutLoanSame he₀ he₁ (hE.notForbidden hnf) (ih _ hE.sealed)
  case shrLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hnf _ ih Γ' hE
    exact .shrLoanRight he₀ he₁ (hE.notForbidden hnf) (ih _ (hE.restrict α))
  case tuple =>
    intro _ _ _ _ _ _ _ Γs he₀ he₁ hlen hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple he₀ he₁ hlen hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi _ (hEk i (by omega))
  case adt =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih Γ' hE
    exact .adt he₀ he₁ hd hlenα hlenτ (fun i hi => (hcomp i hi).mono hE.le)
      (fun i hi => ⟨hE.notForbidden (hnfα i hi).1, hE.notForbidden (hnfα i hi).2⟩)
      (fun j hj => ⟨hE.noForbidden (hnfτ j hj).1, hE.noForbidden (hnfτ j hj).2⟩)
      (fun j hj => ih j hj _ hE.sealed)
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hlenτ hc hlenυ hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons he₀ he₁ hlenτ hc hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk _ (hEk k (by omega))
  case consAdt =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hlenτ hc hn hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih Γ' hE
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).Unseal
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := hE.withExistsDiff _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ (hsub.trans hE.exists_sub) hnodup
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' _ (hEk k (by omega))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih Γ' hE
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).Unseal
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := hE.withExistsDiff _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ (hsub.trans hE.exists_sub)
      hnodup (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      hf hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' _ (hEk k (by omega))
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ _ _ _ C' _ _ _ _ βs _ hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr
      hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret Γ' hE
    subst hΓ₁ hΓ₂ hΓ₃
    have hE₁ : (Γ.seal.freshBelow γ).Unseal (Γ'.seal.freshBelow γ) := hE.sealed.freshBelow γ
    have hβs : ∀ β ∈ βs, β ∉ (Γ.seal.freshBelow γ).ctx.live := by
      intro β hβ hl
      have hmem : β ∈ βs.toFinset ∩ ((Γ.seal.freshBelow γ).lifetimes ∪ τ_fn.allLifetimes ∪
          τ'_fn.allLifetimes) := by
        refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hβ, ?_⟩
        simp only [Finset.mem_union, ExtLftCtx.lifetimes, LftCtx.lifetimes_eq_live]
        exact Or.inl (Or.inl (Or.inl hl))
      rw [hfr.2.2] at hmem
      exact absurd hmem (Finset.notMem_empty _)
    have hE₂ := hE₁.extend hβs (LftVarConstraint.openFree (βs.map some) C')
    have hE₃ := hE₂.freshBelow δ
    refine .fnPtr (hE.noForbidden hnf₀) (hE.noForbidden hnf₁) ?_ rfl
      (by rwa [hE.replaceDead_eq]) (by rwa [hE.replaceDead_eq]) hlen
      ?_ hC' rfl ?_ rfl hιlen
      (fun ι hι => hE₃.lftLive (hιlive ι hι)) hC (fun c hc => hE₃.lftLe (hsat c hc))
      (fun k hk => ihargs k hk _ hE₃) (ihret _ hE₃)
    · exact fun hm => hγ (Finset.union_subset_union
        (Finset.union_subset_union hE.lifetimes_subset subset_rfl) subset_rfl hm)
    · exact ⟨hfr.1, hfr.2.1, ExtLftCtx.Equiv.inter_eq_empty_of_subset hfr.2.2
        (Finset.union_subset_union (Finset.union_subset_union hE₁.lifetimes_subset subset_rfl)
          subset_rfl)⟩
    · exact fun hm => hδ (Finset.union_subset_union
        (Finset.union_subset_union hE₂.lifetimes_subset subset_rfl) subset_rfl hm)
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne Γ' _
    exact .symbolicElim he₀ he₁ hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih Γ' hE
    exact .symbolicSubtype he₀ he₁ hne (ih _ hE)
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ Γ' hE
    exact .ifThenElse he₀ he₁ (ih₀ _ hE) (ih₁ _ hE)
  case sharedShrLoanLeft =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh _ ih Γ' hE
    exact .sharedShrLoanLeft he₀ he₁ hsh (ih _ (hE.restrict α))
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hc Γ' _
    exact .sharedBot he₀ he₁ hsh hc
  case sharedMutLoanRight =>
    intro _ _ _ _ _ α _ _ he₀ he₁ hsh hnf _ ih Γ' hE
    exact .sharedMutLoanRight he₀ he₁ hsh (hE.notForbidden hnf) (ih _ (hE.sealed.kill α))
  case sharedResLoan =>
    intro _ _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf Γ' hE
    refine .sharedResLoan he₀ he₁ hsh (hE.lftLe hge) (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩ hp ?_ (ihf _ hE.sealed)
    rw [hE.filterLe_eq]
    exact ihc _ hE
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf Γ' hE
    exact .sharedResLoanActivate he₀ he₁ hsh (hE.lftDead hdead) (hE.notForbidden hnf) hpc hcf
  case mutBorrowExists =>
    intro _ _ _ _ _ _ α β _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc Γ' hE
    refine .mutBorrowExists he₀ he₁ hmρ (hE.lftLe hge)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩ hcp ?_
    rw [hE.filterLe_eq, hE.cross_eq]
    exact ihc _ hE
  case sharedMutLoanExists =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih Γ' hE
    exact .sharedMutLoanExists he₀ he₁ hmρ (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2⟩
      (ih _ hE.sealed)
  case sharedResLoanExists =>
    intro _ _ _ _ _ _ α α' _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf Γ' hE
    refine .sharedResLoanExists he₀ he₁ hmρ (hE.lftLe hge) (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2.1, hE.notForbidden hnf.2.2.2.2⟩ hcp ?_ (ihf _ hE.sealed)
    rw [hE.filterLe_eq, hE.cross_eq]
    exact ihc _ hE
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf Γ' hE
    exact .sharedResBorrowExists he₀ he₁ hmρ (hE.lftLe hle) (hE.lftLe hge)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2.1, hE.notForbidden hnf.2.2.2.2⟩ hcp hcf
  case sharedAdtStructView =>
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hlenα hlenτ hnfα hnfτ hnfρ hf Γ' hE
    exact .sharedAdtStructView he₀ he₁ hmρ hd hctor hlenα hlenτ
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      (hE.notForbidden hnfρ) hf
  case sharedConsAdtView =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γs he₀ he₁ hmρ hd hn hlenα hlenτ hc hnfα hnfτ hnfρ hf
      hlenυ hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .sharedConsAdtView he₀ he₁ hmρ hd hn hlenα hlenτ hc
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      (hE.notForbidden hnfρ) hf hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' _ (hEk k (by omega))
  case covariant =>
    intro _ _ _ _ _ ih Γ' hE
    exact .covariant (ih _ hE)
  case contravariant =>
    intro _ _ _ _ _ ih Γ' hE
    exact .contravariant (ih _ hE)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ Γ' hE
    exact .invariant (ih₁ _ hE) (ih₂ _ hE)
  case fVar =>
    intro _ _ _ _ _ _ hv htv Γ' _
    exact .var hv htv
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih Γ' hE
    exact .box hv (ih _ hE)
  case fLit =>
    intro _ _ _ _ _ _ hv Γ' _
    exact .lit hv
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf Γ' hE
    exact .shrBorrow hv (hE.noForbidden hnf)
  case fBot =>
    intro _ _ _ _ _ _ hv Γ' _
    exact .bot hv
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf Γ' hE
    exact .fnPtr hv (hE.noForbidden hnf)
  case fTuple =>
    intro _ _ _ _ _ _ Γs hv hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .tuple hv hsplit' (by simp only [List.length_map]; omega) (fun i hi => ?_)
    simp only [List.getElem_map]
    exact ih i hi _ (hEk i (by omega))
  case fMutLoan =>
    intro _ _ _ _ _ _ _ hv hnf _ hor ih Γ' hE
    exact .mutLoan hv (hE.notForbidden hnf) (ih _ hE.sealed) (hor.imp_right hE.lftDead)
  case fShrLoan =>
    intro _ _ _ _ _ β _ hv hnf _ hor ih Γ' hE
    refine .shrLoan hv (hE.notForbidden hnf) (ih _ (hE.restrict β)) ?_
    rcases hor with h | h | ⟨γ, hγ, hnfγ, hβγ⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl (hE.lftDead h))
    · exact Or.inr (Or.inr ⟨γ, hγ, hE.notForbidden hnfγ, hE.lftLe hβγ⟩)
  case fMutBorrow =>
    intro _ _ _ _ _ β _ _ hv hnf _ _ ihs ihf Γ' hE
    refine .mutBorrow hv (hE.notForbidden hnf) (ihs _ (hE.kill β)) ?_
    rw [hE.filterLe_eq]
    exact ihf _ hE
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih Γ' hE
    exact .resBorrow hv (ih _ hE)
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ Γ' hE
    exact .resLoan hv (ih₁ _ hE) (ih₂ _ hE)
  case fAdt =>
    intro _ _ _ _ _ _ _ _ _ hv hd hlenα hlenτ hnfα hnfτ hlft _ ih Γ' hE
    obtain ⟨T_d', hd', αs'', hlen, hcomp, hnf', hcons⟩ := hlft
    exact .adt hv hd hlenα hlenτ (fun i hi => hE.notForbidden (hnfα i hi))
      (fun j hj => hE.noForbidden (hnfτ j hj))
      ⟨T_d', hd', αs'', hlen, fun i hi => (hcomp i hi).mono hE.le,
        fun i hi => hE.notForbidden (hnf' i hi), fun c hc => hE.lftLe (hcons c hc)⟩
      (fun j hj hf => ih j hj hf _ hE.sealed)
  case fCons =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .cons hv hd hlenτ hn hlenυ hsplit' (by simp only [List.length_map]; omega)
      (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk _ (hEk k (by omega))
  case fConsExists =>
    intro Γ _ α _ _ _ _ _ _ _ _ γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _
      ih Γ' hE
    subst hΓ
    have hE₁ : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach α γs)).Unseal
        ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)) :=
      (hE.withExistsDiff _).extendC _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consExists hv hd hlenτ hn hlenυ hlenγ (hsub.trans hE.exists_sub) hnodup rfl
      hsplit' (by simp only [List.length_map]; omega) (fun k hk => ?_)
    simp only [List.getElem_map]
    exact ih k hk _ (hEk k (by omega))
  case fStruct =>
    intro _ _ _ _ _ _ _ _ _ _ Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih Γ' hE
    obtain ⟨hsplit', hEk⟩ := hE.split hsplit
    refine .struct hv hd hlenα hlenτ hone hnoex (fun i hi => hE.notForbidden (hnfα i hi))
      (fun j hj => hE.noForbidden (hnfτ j hj)) hf hsplit'
      (by simp only [List.length_map]; exact hlenΓ) (fun k hk hk' => ?_)
    have hk₀ : k < Γs.length := by simpa using hk
    simp only [List.getElem_map]
    exact ih k hk₀ hk' _ (hEk k hk₀)
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv Γ' _
    exact .symbolic hv
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ Γ' hE
    exact .ifThenElse hv (ih₀ _ hE) (ih₁ _ hE)

/-- **A derivation in the sealed context holds in the context itself**, when the bindable
    lifetimes are not consumed. -/
theorem ExtSubtype.of_seal {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (hdisj : Γ.exists ∩ Γ.consumed = ∅)
    (h : ExtSubtype D Δ Γ.seal Α m τ τ') : ExtSubtype D Δ Γ Α m τ τ' :=
  ExtSubtype.unseal_all.1 h Γ (ExtLftCtx.Unseal.of_seal hdisj)

/-- `ExtSubtype.of_seal` for extended forgettability. -/
theorem ExtForgettable.of_seal {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx}
    {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
    (hdisj : Γ.exists ∩ Γ.consumed = ∅)
    (h : ExtForgettable D Δ Γ.seal μ Α inside τ) : ExtForgettable D Δ Γ μ Α inside τ :=
  ExtSubtype.unseal_all.2 h Γ (ExtLftCtx.Unseal.of_seal hdisj)

end BorrowCheck.BC

end
