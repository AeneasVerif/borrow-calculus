module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdatePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve

@[expose] public section

/-! # Hiding a subsumed shared loan

A visible shared loan `SL true ℓ α v` whose lifetime is covered by a *live* member
of the local well-formedness index may be turned into the hidden
`SL false ℓ α v` without breaking `Value.WellFormed` (problem C of the
proof-only snapshot). The payload moves from the index `insert α Α` to `Α`,
which is a step of the cover preorder `BC.AlphaRetarget`, along which
`Value.WellFormed` is monotone (`Value.WellFormed.change_alpha`). -/

namespace BorrowCheck.BC

/-! ### The cover preorder

`AlphaRetarget Γ Α Α'` (written `Α ⊑[Γ] Α'` in the reports): every member of `Α`
is dead or below some member of `Α'`. It is reflexive (`AlphaRetarget.same`),
contains inclusion (`AlphaRetarget.of_subset`), and is preserved by `filterLe`
(`AlphaRetarget.filterLe`). -/

/-- The cover relation is transitive: a dead lifetime stays dead, and a covering
    lifetime is itself either dead (so the covered one is) or covered. -/
theorem AlphaRetarget.trans {Γ : LftCtx} {Α Α' Α'' : LftSet}
    (h : AlphaRetarget Γ Α Α') (h' : AlphaRetarget Γ Α' Α'') :
    AlphaRetarget Γ Α Α'' := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hγ, hβγ⟩
  · exact Or.inl hdead
  · rcases h' γ hγ with hdeadγ | ⟨δ, hδ, hγδ⟩
    · exact Or.inl (hdeadγ.leDead hβγ)
    · exact Or.inr ⟨δ, hδ, hβγ.trans hγδ⟩

/-- Inserting a lifetime covered by `Α` does not grow `Α` in the cover preorder. -/
theorem AlphaRetarget.insert_covered {Γ : LftCtx} {Α : LftSet} {α : Option Lifetime}
    (hα : LftDead Γ α ∨ ∃ γ ∈ Α, LftLe Γ α γ) :
    AlphaRetarget Γ (insert α Α) Α :=
  AlphaRetarget.same.insert_head hα

/-- Conversely, `Α` is always below `insert α Α`. -/
theorem AlphaRetarget.self_insert {Γ : LftCtx} {Α : LftSet} {α : Option Lifetime} :
    AlphaRetarget Γ Α (insert α Α) :=
  AlphaRetarget.of_subset (Finset.subset_insert α Α)

/-- Inserting the same lifetime on both sides is monotone. -/
theorem AlphaRetarget.insert_both {Γ : LftCtx} {Α Α' : LftSet} {α : Option Lifetime}
    (h : AlphaRetarget Γ Α Α') :
    AlphaRetarget Γ (insert α Α) (insert α Α') :=
  h.insert_le (LftLe.refl rfl)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- `Value.WellFormed` is monotone along the cover preorder. This is
    `Value.WellFormed.change_alpha`, restated with `BC.AlphaRetarget`. -/
theorem Value.WellFormed.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hΑ : BC.AlphaRetarget Γ Α Α')
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha hΑ hnf

/-- The list counterpart of `Value.WellFormed.retarget`. -/
theorem Values.WellFormed.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hΑ : BC.AlphaRetarget Γ Α Α')
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → ∀ w ∈ vs, a ∉ w.hiddenOf) :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha hΑ hnf

/-- LLBCα typing is monotone along the cover preorder. -/
theorem HasType.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (hΑ : BC.AlphaRetarget Γ Α Α')
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha hΑ hnf

/-- Future-view sequences are monotone along the cover preorder. -/
theorem subtypeSequence.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs) (hΑ : BC.AlphaRetarget Γ Α Α') :
    subtypeSequence D Δ (.ext Γ) Α' τ_f τs :=
  h.retarget_alpha hΑ

/-- LLBCα forgettability is monotone along the cover preorder. -/
theorem Forgettable.retarget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside v) (hΑ : BC.AlphaRetarget Γ Α Α')
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ Forgettable.witnessCover (.ext Γ) Y v) :
    Forgettable D Δ (.ext Γ) μ Α' Y inside v :=
  h.change_alpha hΑ hnf

/-- The side condition of a hidden shared loan, as in `Value.WellFormed`. -/
abbrev HiddenJustified (Γ : LftCtx) (Α : BC.LftSet) (allowDead : Bool)
    (α : Option Lifetime) : Prop :=
  (allowDead ∧ BC.LftDead Γ α) ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ

/-- A justified hidden loan's lifetime is covered by the index. -/
theorem HiddenJustified.covered {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} (h : HiddenJustified Γ Α allowDead α) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ := by
  rcases h with ⟨-, hdead⟩ | ⟨γ, hγ, hle, -⟩
  · exact Or.inl hdead
  · exact Or.inr ⟨γ, hγ, hle⟩

/-- A justification by a live index member does not depend on the mode. -/
theorem HiddenJustified.of_live {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {γ : Option Lifetime} (hγ : γ ∈ Α) (hle : BC.LftLe Γ α γ)
    (hlive : ¬ BC.LftDead Γ γ) : HiddenJustified Γ Α allowDead α :=
  Or.inr ⟨γ, hγ, hle, hlive⟩

/-- **Hiding a subsumed shared loan.** A visible shared loan whose lifetime is
    justified by the index (in the sense of the hidden-loan clause) may be
    hidden: the payload's index shrinks from `insert α Α` to `Α`, a step of the
    cover preorder. The loan's lifetime must be dead or covered by a lifetime of `Α`
    that is not hidden in the payload (`hcov`): the payload's `has_type` premises may
    bind its hidden lifetimes, which can then not take over from `α`. -/
theorem Value.WellFormed.hideSubsumed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : (Value.shrLoan true ℓ α v).WellFormed D Δ Γ Α allowDead)
    (hα : HiddenJustified Γ Α allowDead α)
    (hcov : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ v.NotHidden γ) :
    (Value.shrLoan false ℓ α v).WellFormed D Δ Γ Α allowDead := by
  refine ⟨fun _ => hα, ?_⟩
  have hv : v.WellFormed D Δ Γ (insert α Α) allowDead := by
    simpa only [Value.WellFormed, if_true] using h.2
  simpa only [if_false, Bool.false_eq_true] using
    hv.change_alpha_core (fun β hβ => by
      rcases Finset.mem_insert.mp hβ with rfl | hβ
      · rcases hcov with hdead | ⟨γ, hγ, hle, hnotHidden⟩
        · exact Or.inl hdead
        · exact Or.inr (Or.inr ⟨γ, hγ,
            fun a ha hm => hnotHidden a ha (Multiset.mem_toFinset.mp hm), hle⟩)
      · exact Or.inr (Or.inl hβ))

/-- Revealing a hidden shared loan always preserves well-formedness: the payload's
    index grows from `Α` to `insert α Α`. -/
theorem Value.WellFormed.reveal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : (Value.shrLoan false ℓ α v).WellFormed D Δ Γ Α allowDead) :
    (Value.shrLoan true ℓ α v).WellFormed D Δ Γ Α allowDead := by
  refine ⟨fun hf => Bool.noConfusion hf, ?_⟩
  have hv : v.WellFormed D Δ Γ Α allowDead := by
    simpa only [Value.WellFormed, if_false, Bool.false_eq_true] using h.2
  simpa only [if_true] using hv.mono_alpha (Finset.subset_insert α Α)

/-! ### BC image -/

theorem Value.toBC_shrLoan_visible {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan true ℓ α v).toBC = .shrLoan α v.toBC := by
  simp only [Value.toBC]

theorem Value.toBC_shrLoan_hidden {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan false ℓ α v).toBC = v.toBC := by
  simp only [Value.toBC]

/-- The hidden image is below the visible one at every index
    (`Subtype-SharedLoan-Right`). -/
theorem Value.toBC_hidden_subtype_visible {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    BC.Subtype D Δ Γ Α (Value.shrLoan false ℓ α v).toBC
      (Value.shrLoan true ℓ α v).toBC := by
  rw [Value.toBC_shrLoan_hidden, Value.toBC_shrLoan_visible]
  exact .shrLoanRight rfl rfl (.refl rfl)

/-- The visible image is below the hidden one at an index containing a cover of
    the loan's lifetime (`Subtype-SharedLoan-Subsumed`), or when the lifetime is
    dead (`Subtype-SharedLoan-Dead-Left`). -/
theorem Value.toBC_visible_subtype_hidden {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (hα : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.Subtype D Δ Γ Α (Value.shrLoan true ℓ α v).toBC
      (Value.shrLoan false ℓ α v).toBC := by
  rw [Value.toBC_shrLoan_hidden, Value.toBC_shrLoan_visible]
  rcases hα with hdead | ⟨γ, hγ, hle⟩
  · exact .shrLoanDeadLeft rfl rfl (by decide) hdead (.refl rfl)
  · exact .shrLoanSubsumed rfl rfl (by decide) hγ hle (.refl rfl)

/-- Hiding preserves forgettability when the loan's lifetime is dead or below a witness of the
    index outside the budget, the hidden lifetimes of the payload and the forbidden lifetimes
    (`Forgettable.of_shrLoan_alpha`): the payload's index shrinks from `insert α Α` to `Α`. The
    side condition of `Forgettable-SharedLoan` is not enough at `inside = true`, where the index
    is not inert (`Forgettable.change_alpha_core`). -/
theorem Forgettable.hide {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.shrLoan true ℓ α v))
    (hcov : BC.LftDead Γ.ctx α ∨ ∃ γ ∈ Α,
      (∀ a, γ = some a → a ∉ Forgettable.witnessCover Γ Y v) ∧ BC.LftLe Γ.ctx α γ) :
    Forgettable D Δ Γ μ Α Y inside (.shrLoan false ℓ α v) := by
  cases h with
  | shrLoan hv _ hi =>
      cases hv
      exact .shrLoan rfl (fun hf => by cases hf) (hi.of_shrLoan_alpha (fun _ => hcov))
  | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
  | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv
  | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | box hv | adt hv
  | bot hv | resBorrow hv | resLoan hv | activatedResBorrow hv
  | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv

/-- Hiding preserves frozenness: hidden loans are exempt. -/
theorem Value.Frozen.hide {Γ : BC.LftCtx} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : (Value.shrLoan true ℓ α v).Frozen Γ) :
    (Value.shrLoan false ℓ α v).Frozen Γ :=
  ⟨Or.inl rfl, h.2⟩

/-! ### Hiding at a path

`Write source P (SL false ℓ α u) target` where `source` reads `SL true ℓ α u` at
`P`: the rest of `source` is unchanged, and the BC image only goes *down*
(`Value.toBC_hidden_subtype_visible`, propagated by `Write.subtype_back`). -/

/-- The BC image of a value only decreases when a shared loan is hidden in it. -/
theorem Write.hide_image {D : BC.DeclCtx} {Δ : TyVarCtx}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hsw : source.WeakWellFormed D Δ) :
    ∀ (Γ : LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC :=
  hwrite.subtype_back hread (fun _ _ => Value.toBC_hidden_subtype_visible) hsw

/-- Hiding a shared loan at a path preserves typing: the BC image goes down and the
    hidden lifetimes are unchanged. -/
theorem Write.hide_hasType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hsw : source.WeakWellFormed D Δ) {Γ : LftCtx} {Α : BC.LftSet} {τ : BC.Value}
    (h : HasType D Δ Γ Α source τ) : HasType D Δ Γ Α target τ :=
  HasType.ofSubtypeBack_at (hwrite.hide_image hread hsw Γ Α)
    (hwrite.hiddenOf_congr hread (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained])).symm.le h

/-- Hiding a shared loan at a path preserves frozenness. -/
theorem Write.hide_frozen {Γ : BC.LftCtx}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hsource : source.Frozen Γ) :
    target.Frozen Γ :=
  hsource.write hread hwrite Value.Frozen.hide

end BorrowCheck.LLBCA

end
