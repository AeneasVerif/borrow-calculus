module

public import BorrowCheck.BC.Proofs.ExtSubtyping

@[expose] public section

/-!
# Extended subtyping in equivalent contexts

Extended subtyping and forgettability only consult the lifetime context through the
orderings it derives, its dead lifetimes, its live set and the lifetimes it mentions. Two
lifetime contexts which are weakenings of one another agree on all of these, so a
derivation in one of them is a derivation in the other, for the same bindable and consumed
lifetimes (`ExtSubtype.equiv_all`).

This is the context change used by the pinned views of LLBCα values. A general weakening
(`Ctx.Le` in one direction only) is *not* admissible once a lifetime may be bound: a weaker
context may place a bindable lifetime above more shared-loan lifetimes, so that
`restrict(Γ, α^?)` keeps more bindable lifetimes, while a split into no component (a tuple,
or a constructor without field, in particular ExtSubtype-Cons-Adt for a constructor with
existential lifetimes and no field, and every extended forgettability rule) requires the
bindable set to be empty.
-/

namespace BorrowCheck.BC

/-! ### Equivalent lifetime contexts -/

/-- The lifetimes of a lifetime context are its live lifetimes: frozen lifetimes and the
    endpoints of the stored constraints are live. -/
theorem LftCtx.lifetimes_eq_live (Γ : LftCtx) : Γ.lifetimes = Γ.live := by
  apply Finset.Subset.antisymm
  · intro x hx
    simp only [LftCtx.lifetimes, LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image]
      at hx
    rcases hx with (hx | hx) | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hx
    · exact Γ.frozenLive hx
    · exact (Γ.liveValid c hc).1
    · exact (Γ.liveValid c hc).2
  · intro x hx
    simp only [LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hx)

/-- An ordering whose lower end is live only uses stored constraints. -/
theorem LftLe.of_constraints_live {Γ Γ' : LftCtx}
    (hc : ∀ c ∈ Γ.constraints, LftLe Γ' (some c.shorter) (some c.longer))
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLiveNonempty Γ a → LftLe Γ' a b := by
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc' => intro _; exact hc _ hc'
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (LftLiveNonempty.of_le ha h₁))
  | deadLe hd =>
      intro ha
      exact absurd ha (fun hl => by
        rcases hd with ⟨hn⟩ | _
        · exact hn hl
        · exact hl)

namespace Ctx.Le

variable {Γ Γ' : LftCtx}

/-- Mutual weakenings have the same live lifetimes. -/
theorem live_iff (h : Ctx.Le Γ Γ') (h' : Ctx.Le Γ' Γ) (x : Lifetime) :
    LftLive Γ x ↔ LftLive Γ' x := by
  constructor
  · intro hx
    by_contra hn
    cases h'.2 x hn with
    | mem hd => exact hd hx
  · intro hx
    by_contra hn
    cases h.2 x hn with
    | mem hd => exact hd hx

theorem live_eq (h : Ctx.Le Γ Γ') (h' : Ctx.Le Γ' Γ) : Γ'.live = Γ.live := by
  ext x
  exact (live_iff h h' x).symm

/-- Placing a fresh lifetime below the live ones preserves a weakening between contexts
    with the same live lifetimes. -/
theorem freshBelow_of_live_eq (h : Ctx.Le Γ Γ') (hlive : Γ'.live = Γ.live) (γ : Lifetime) :
    Ctx.Le (Γ.freshBelow γ) (Γ'.freshBelow γ) := by
  refine ⟨fun c hc => ?_, fun x hx => LftDead.mem (fun hx' => hx ?_)⟩
  · rcases Finset.mem_union.mp hc with hc | hc
    · have hsub : ∀ c ∈ Γ'.constraints, LftLe (Γ'.freshBelow γ) (some c.shorter)
          (some c.longer) := fun c hc => .assum (Finset.mem_union_left _ hc)
      refine LftLe.of_constraints_live hsub (h.1 c hc) ?_
      change c.shorter ∈ Γ'.live
      rw [hlive]
      exact (Γ.liveValid c hc).1
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      refine .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, ?_, rfl⟩))
      rw [hlive]
      exact hl
  · change x ∈ insert γ Γ'.live at hx'
    change x ∈ insert γ Γ.live
    rw [hlive] at hx'
    exact hx'

end Ctx.Le

/-! ### Equivalent extended contexts -/

/-- `Γ` and `Γ'` have mutually weakening lifetime contexts and the same bindable lifetimes,
    and `Γ'` consumes at most the lifetimes `Γ` consumes (removing consumed lifetimes only
    relaxes the forbidden-lifetime and freshness guards). Proof-only. -/
def ExtLftCtx.Equiv (Γ Γ' : ExtLftCtx) : Prop :=
  Ctx.Le Γ.ctx Γ'.ctx ∧ Ctx.Le Γ'.ctx Γ.ctx ∧ Γ'.exists = Γ.exists ∧ Γ'.consumed ⊆ Γ.consumed

namespace ExtLftCtx.Equiv

variable {Γ Γ' : ExtLftCtx}

theorem lftLe (h : Γ.Equiv Γ') {a b : Option Lifetime} (hab : LftLe Γ.ctx a b) :
    LftLe Γ'.ctx a b :=
  h.1.lftLe hab

theorem lftLe_iff (h : Γ.Equiv Γ') (a b : Option Lifetime) :
    LftLe Γ'.ctx a b ↔ LftLe Γ.ctx a b :=
  ⟨h.2.1.lftLe, h.1.lftLe⟩

theorem lftLe_eq (h : Γ.Equiv Γ') : LftLe Γ'.ctx = LftLe Γ.ctx :=
  funext fun a => funext fun b => propext (h.lftLe_iff a b)

theorem lftDead (h : Γ.Equiv Γ') {a : Option Lifetime} (ha : LftDead Γ.ctx a) :
    LftDead Γ'.ctx a :=
  h.1.lftDead ha

theorem lftDead_iff (h : Γ.Equiv Γ') (a : Option Lifetime) :
    LftDead Γ'.ctx a ↔ LftDead Γ.ctx a :=
  ⟨h.2.1.lftDead, h.1.lftDead⟩

theorem live_eq (h : Γ.Equiv Γ') : Γ'.ctx.live = Γ.ctx.live :=
  Ctx.Le.live_eq h.1 h.2.1

theorem lftLive_iff (h : Γ.Equiv Γ') (x : Lifetime) : LftLive Γ'.ctx x ↔ LftLive Γ.ctx x :=
  (Ctx.Le.live_iff h.1 h.2.1 x).symm

theorem lftLive (h : Γ.Equiv Γ') {x : Lifetime} (hx : LftLive Γ.ctx x) : LftLive Γ'.ctx x := by
  change x ∈ Γ'.ctx.live
  rw [h.live_eq]
  exact hx

theorem forbidden_subset (h : Γ.Equiv Γ') : Γ'.forbidden ⊆ Γ.forbidden := by
  simp only [ExtLftCtx.forbidden, h.2.2.1]
  exact Finset.union_subset_union subset_rfl h.2.2.2

theorem lifetimes_subset (h : Γ.Equiv Γ') : Γ'.lifetimes ⊆ Γ.lifetimes := by
  simp only [ExtLftCtx.lifetimes, LftCtx.lifetimes_eq_live, h.live_eq]
  exact Finset.union_subset_union subset_rfl h.2.2.2

/-- A set disjoint from `B` is disjoint from any part of `B`. -/
theorem inter_eq_empty_of_subset {A B B' : Finset Lifetime} (hA : A ∩ B = ∅) (hB : B' ⊆ B) :
    A ∩ B' = ∅ :=
  Finset.subset_empty.mp (hA ▸ Finset.inter_subset_inter_left hB)

theorem notForbidden (h : Γ.Equiv Γ') {α : Option Lifetime} (hα : Γ.NotForbidden α) :
    Γ'.NotForbidden α := by
  intro a ha hmem
  exact hα a ha (h.forbidden_subset hmem)

theorem noForbidden (h : Γ.Equiv Γ') {τ : Value} (hτ : Γ.NoForbidden τ) :
    Γ'.NoForbidden τ := by
  unfold ExtLftCtx.NoForbidden at hτ ⊢
  exact inter_eq_empty_of_subset hτ h.forbidden_subset

theorem filterLe_eq (h : Γ.Equiv Γ') (μ : Option Lifetime) (Α : LftSet) :
    LftSet.filterLe Γ'.ctx μ Α = LftSet.filterLe Γ.ctx μ Α := by
  ext β
  simp only [LftSet.mem_filterLe, h.lftLe_iff]
  rcases β with _ | β
  · simp [LftLiveNonempty]
  · simp only [LftLiveNonempty]
    rw [h.lftLive_iff]

theorem cross_eq (h : Γ.Equiv Γ') (m : ExtSubtypeMode) (β : Option Lifetime) :
    m.cross Γ'.ctx β = m.cross Γ.ctx β := by
  cases m with
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl
  | sharedExists ρ =>
      simp only [ExtSubtypeMode.cross]
      rw [h.lftLe_eq]

theorem substDead_eq (h : Γ.Equiv Γ') (γ : Lifetime) :
    Γ'.ctx.substDead γ = Γ.ctx.substDead γ := by
  funext a
  simp only [LftCtx.substDead, h.lftDead_iff]

theorem replaceDead_eq (h : Γ.Equiv Γ') (γ : Lifetime) (τ : Value) :
    Value.replaceDead Γ'.ctx γ τ = Value.replaceDead Γ.ctx γ τ := by
  simp only [Value.replaceDead, h.substDead_eq]

theorem sealed (h : Γ.Equiv Γ') : Γ.seal.Equiv Γ'.seal :=
  ⟨h.1, h.2.1, rfl, h.forbidden_subset⟩

theorem restrict (h : Γ.Equiv Γ') (α : Option Lifetime) :
    (Γ.restrict α).Equiv (Γ'.restrict α) := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · simp only [ExtLftCtx.restrict, h.2.2.1]
    rw [h.lftLe_eq]
  · simp only [ExtLftCtx.restrict, h.2.2.1]
    rw [h.lftLe_eq]
    exact Finset.union_subset_union h.2.2.2 subset_rfl

theorem kill (h : Γ.Equiv Γ') (α : Option Lifetime) : (Γ.kill α).Equiv (Γ'.kill α) := by
  refine ⟨h.1.kill α, h.2.1.kill α, ?_, h.2.2.2⟩
  simp only [ExtLftCtx.kill, h.2.2.1, Ctx.Le.live_eq (h.1.kill α) (h.2.1.kill α)]

theorem withExists (h : Γ.Equiv Γ') (X : Finset Lifetime) :
    (Γ.withExists X).Equiv (Γ'.withExists X) :=
  ⟨h.1, h.2.1, rfl, h.2.2.2⟩

theorem extend (h : Γ.Equiv Γ') {βs : List Lifetime} (hβs : ∀ β ∈ βs, β ∉ Γ.ctx.live)
    (C : List LftOptConstraint) : (Γ.extend βs C).Equiv (Γ'.extend βs C) := by
  have hβs' : ∀ β ∈ βs, β ∉ Γ'.ctx.live := by
    rw [h.live_eq]
    exact hβs
  have h₁ := h.1.extend hβs C
  have h₂ := h.2.1.extend hβs' C
  refine ⟨h₁, h₂, ?_, h.2.2.2⟩
  simp only [ExtLftCtx.extend, h.2.2.1, Ctx.Le.live_eq h₁ h₂]

theorem extendC (h : Γ.Equiv Γ') (C : List LftOptConstraint) :
    (Γ.extendC C).Equiv (Γ'.extendC C) :=
  h.extend (fun _ hβ => absurd hβ List.not_mem_nil) C

theorem freshBelow (h : Γ.Equiv Γ') (γ : Lifetime) :
    (Γ.freshBelow γ).Equiv (Γ'.freshBelow γ) :=
  ⟨h.1.freshBelow_of_live_eq h.live_eq γ, h.2.1.freshBelow_of_live_eq h.live_eq.symm γ,
    h.2.2.1, h.2.2.2⟩

/-- A split of `Γ` transported to an equivalent context. -/
theorem split (h : Γ.Equiv Γ') {Γs : List ExtLftCtx} (hs : Γ.Split Γs) :
    Γ'.Split (Γs.map (fun Γk => (⟨Γ'.ctx, Γk.exists, Γ'.consumed ∪ (Γ'.exists \ Γk.exists)⟩ :
      ExtLftCtx))) ∧
    ∀ k (hk : k < Γs.length),
      Γs[k].Equiv (⟨Γ'.ctx, Γs[k].exists, Γ'.consumed ∪ (Γ'.exists \ Γs[k].exists)⟩ :
        ExtLftCtx) := by
  refine ⟨⟨fun k => by simp, ?_, fun k j hkj => ?_, fun k => by simp⟩, fun k hk => ?_⟩
  · rw [h.2.2.1]
    intro x hx
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
    exact hs.2.1 (Finset.mem_biUnion.mpr ⟨⟨k.1, by simpa using k.2⟩, Finset.mem_univ _,
      by simpa only [Fin.getElem_fin, List.getElem_map] using hk⟩)
  · have hk : k.1 < Γs.length := by simpa using k.2
    have hj : j.1 < Γs.length := by simpa using j.2
    have hne : (⟨k.1, hk⟩ : Fin Γs.length) ≠ ⟨j.1, hj⟩ := fun he =>
      hkj (Fin.ext (by simpa using congrArg Fin.val he))
    simpa only [Fin.getElem_fin, List.getElem_map] using hs.2.2.1 ⟨k.1, hk⟩ ⟨j.1, hj⟩ hne
  · have hc : Γs[k].ctx = Γ.ctx := hs.1 ⟨k, hk⟩
    have hcons := hs.2.2.2 ⟨k, hk⟩
    simp only [Fin.getElem_fin] at hcons
    refine ⟨?_, ?_, rfl, ?_⟩
    · rw [hc]
      exact h.1
    · rw [hc]
      exact h.2.1
    · rw [hcons, h.2.2.1]
      exact Finset.union_subset_union h.2.2.2 subset_rfl

end ExtLftCtx.Equiv

/-! ### Extended subtyping in an equivalent context -/

/-- **Extended subtyping and forgettability are invariant under a change to an equivalent
    context** (mutually weakening lifetime contexts, same bindable lifetimes, and at most the
    consumed lifetimes: removing consumed lifetimes only relaxes the guards).
    Every premise context of a rule is built from the conclusion context by an operation
    preserving the equivalence, and every side condition only consults the orderings, the
    dead lifetimes, the live set and the lifetimes of the context. -/
theorem ExtSubtype.equiv_all {D : DeclCtx} {Δ : TyVarCtx} :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ Γ Α m τ τ'), ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' →
      ExtSubtype D Δ Γ' Α m τ τ') ∧
    (∀ {Γ : ExtLftCtx} {α : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ Γ α Α inside τ), ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' →
      ExtForgettable D Δ Γ' α Α inside τ) := by
  refine ⟨@ExtSubtype.recAll D Δ
      (fun Γ Α m τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ α Α inside τ _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' →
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
      (fun Γ Α m τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' → ExtSubtype D Δ Γ' Α m τ τ')
      (fun Γ m p τ τ' _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' → ExtSubtypeV D Δ Γ' m p τ τ')
      (fun Γ α Α inside τ _ => ∀ Γ' : ExtLftCtx, Γ.Equiv Γ' →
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
    exact .adt he₀ he₁ hd hlenα hlenτ (fun i hi => (hcomp i hi).mono hE.1)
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
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).Equiv
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.2.1]
      exact hE.withExists _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consAdt he₀ he₁ hd hlenα hlenτ hc hn hlenγ (by rw [hE.2.2.1]; exact hsub) hnodup
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj)) hf
      hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' _ (hEk k (by omega))
  case adtStruct =>
    intro Γ _ _ _ _ _ _ _ _ _ _ _ γs Γs he₀ he₁ hd hlenα hctor hlenτ hc hlenγ hsub hnodup hnfα
      hnfτ hf hlenυ hsplit hlenΓ _ ih Γ' hE
    have hE₁ : (Γ.withExists (Γ.exists \ γs.toFinset)).Equiv
        (Γ'.withExists (Γ'.exists \ γs.toFinset)) := by
      rw [hE.2.2.1]
      exact hE.withExists _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .adtStruct he₀ he₁ hd hlenα hctor hlenτ hc hlenγ (by rw [hE.2.2.1]; exact hsub)
      hnodup (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj))
      hf hlenυ hsplit' (by simp only [List.length_map]; omega) (fun k hk hk' => ?_)
    simp only [List.getElem_map]
    exact ih k hk hk' _ (hEk k (by omega))
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ _ _ _ C' _ _ _ _ βs _ hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen hfr
      hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret Γ' hE
    subst hΓ₁ hΓ₂ hΓ₃
    have hE₁ : (Γ.seal.freshBelow γ).Equiv (Γ'.seal.freshBelow γ) := hE.sealed.freshBelow γ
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
    intro _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf Γ' hE
    exact .sharedAdtStructView he₀ he₁ hmρ hd hctor hsv hlenα hlenτ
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
      ⟨T_d', hd', αs'', hlen, fun i hi => (hcomp i hi).mono hE.1,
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
        (LftOptConstraint.leEach α γs)).Equiv
        ((Γ'.withExists (Γ'.exists \ γs.toFinset)).extendC (LftOptConstraint.leEach α γs)) := by
      rw [hE.2.2.1]
      exact (hE.withExists _).extendC _
    obtain ⟨hsplit', hEk⟩ := hE₁.split hsplit
    refine .consExists hv hd hlenτ hn hlenυ hlenγ (by rw [hE.2.2.1]; exact hsub) hnodup rfl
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

/-- **Extended subtyping in an equivalent lifetime context**, for any bindable and consumed
    lifetimes (`ExtSubtype.equiv_all`).

    A weakening in one direction only does not suffice once lifetimes may be bound, even if
    the bindable lifetimes stay live and gain no new upper bound. Counterexample: with
    `Γ₀ = {α, γ₁, γ₂, γ₃ live, α ≤ γ₁, α ≤ γ₂}`, `Γ₀' = Γ₀ ∪ {α ≤ γ₃}`, `X = {γ₁, γ₂, γ₃}`,
    a constructor `E.A` with three existential lifetimes and no field and a constructor
    `F.B` with two existential lifetimes and no field,
    the regular-mode judgement (at `Α = ∅`) between the conditional values
    `if s then E.A else (shared loan of α over F.B)` and
    `if s then E else (shared loan of α over F)` holds in `⟨Γ₀, X, ∅⟩` (ExtSubtype-IfThenElse;
    ExtSubtype-Cons-Adt binds the whole of `X` in the left branch, and the two lifetimes of
    `restrict(Γ, α) = {γ₁, γ₂}` in the right one) but not in `⟨Γ₀', X, ∅⟩`: the right branch
    is only derivable through ExtSubtype-SharedLoan (ExtSubtype-Trans seals, and the
    constructors bind), whose premise context `restrict(Γ', α)` now keeps the three
    lifetimes of `X`, which the split into no field of ExtSubtype-Cons-Adt cannot absorb. -/
theorem ExtSubtype.mono_withExists {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : ExtLftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ.ctx Γ'.ctx) (hge : Ctx.Le Γ'.ctx Γ.ctx) (hX : Γ'.exists = Γ.exists)
    (hY : Γ'.consumed = Γ.consumed) (h : ExtSubtype D Δ Γ Α m τ τ') :
    ExtSubtype D Δ Γ' Α m τ τ' :=
  ExtSubtype.equiv_all.1 h Γ' ⟨hle, hge, hX, hY.subset⟩

/-- A derivation in `ext(Γ₀)` holds in `ext(Γ₀')` for mutually weaker lifetime contexts
    (`ExtSubtype.mono_withExists`). -/
theorem ExtSubtype.equiv_ext {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx}
    {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (hle : Ctx.Le Γ₀ Γ₀') (hge : Ctx.Le Γ₀' Γ₀) (h : ExtSubtype D Δ (.ext Γ₀) Α m τ τ') :
    ExtSubtype D Δ (.ext Γ₀') Α m τ τ' :=
  ExtSubtype.mono_withExists (Γ := .ext Γ₀) (Γ' := .ext Γ₀') hle hge rfl rfl h

/-- **Removing consumed lifetimes only relaxes the guards**: a derivation with consumed
    lifetimes `Y` holds with any `Y' ⊆ Y` (`ExtSubtype.equiv_all`). -/
theorem ExtSubtype.drop_consumed {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {X Y Y' : Finset Lifetime} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (hY : Y' ⊆ Y) (h : ExtSubtype D Δ ⟨Γ₀, X, Y⟩ Α m τ τ') :
    ExtSubtype D Δ ⟨Γ₀, X, Y'⟩ Α m τ τ' :=
  ExtSubtype.equiv_all.1 h _ ⟨Ctx.Le.refl _, Ctx.Le.refl _, rfl, hY⟩

/-- A derivation in a sealed context holds in `ext(Γ.ctx)` (no bindable and no consumed
    lifetime). -/
theorem ExtSubtype.unseal {D : DeclCtx} {Δ : TyVarCtx} {Γ : ExtLftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} (h : ExtSubtype D Δ Γ.seal Α m τ τ') :
    ExtSubtype D Δ (.ext Γ.ctx) Α m τ τ' :=
  ExtSubtype.drop_consumed (Finset.empty_subset _) h

/-- **A pinned view in an equivalent lifetime context**: a derivation in `⟨Γ₀, X, ∅⟩` has a
    counterpart in `⟨Γ₀', X, ∅⟩` when `Γ₀` and `Γ₀'` are weakenings of one another and the
    lifetimes of `X` are live and unfrozen in `Γ₀'` (`ExtSubtype.mono_withExists`, which
    explains why a one-way weakening does not suffice). -/
theorem ExtSubtype.mono_pinned {D : DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₀' : LftCtx} {Α : LftSet}
    {m : ExtSubtypeMode} {τ τ' : Value} {X : Finset Lifetime} (hle : Ctx.Le Γ₀ Γ₀')
    (hge : Ctx.Le Γ₀' Γ₀) (hX' : X ⊆ Γ₀'.live \ Γ₀'.frozen)
    (h : ExtSubtype D Δ ⟨Γ₀, X, ∅⟩ Α m τ τ') :
    ∃ X' ⊆ Γ₀'.live \ Γ₀'.frozen, ExtSubtype D Δ ⟨Γ₀', X', ∅⟩ Α m τ τ' :=
  ⟨X, hX', ExtSubtype.mono_withExists (Γ := ⟨Γ₀, X, ∅⟩) (Γ' := ⟨Γ₀', X, ∅⟩) hle hge rfl rfl h⟩

end BorrowCheck.BC

end
