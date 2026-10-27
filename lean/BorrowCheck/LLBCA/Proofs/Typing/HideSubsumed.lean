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
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : LftMultiset} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside v) (hΑ : BC.AlphaRetarget Γ Α Α') :
    Forgettable D Δ (.ext Γ) μ Α' Y inside v :=
  h.change_alpha hΑ.forgettable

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

/-- Hiding preserves forgettability: the side condition of
    `Forgettable-SharedLoan` only constrains visible loans, and for the visible
    loan it discharges the lifetime that the loan adds to its payload's index. -/
theorem Forgettable.hide {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.shrLoan true ℓ α v))
    (hnf : ∀ γ ∈ Α, Γ.NotForbidden γ := by
      exact fun γ _ => BC.ExtLftCtx.notForbidden_ext _ γ) :
    Forgettable D Δ Γ μ Α Y inside (.shrLoan false ℓ α v) := by
  cases h with
  | shrLoan hv hguard hi =>
      cases hv
      exact .shrLoan rfl (fun hf => by cases hf) (hi.of_shrLoan_alpha_of_notForbidden hguard hnf)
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

/-- A context binding and consuming nothing is `ext` of its lifetime context. -/
private theorem extLike_kill {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅)
    (α : Option Lifetime) : (Γ.kill α).exists = ∅ ∧ (Γ.kill α).consumed = ∅ := by
  simp [BC.ExtLftCtx.kill, hΓ.1, hΓ.2]

/-- `Value.toBC_hidden_subtype_visible` in any BC lifetime context. -/
private theorem hide_step {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    BC.Subtype D Δ Γ Α (Value.shrLoan false ℓ α v).toBC (Value.shrLoan true ℓ α v).toBC := by
  rw [Value.toBC_shrLoan_hidden, Value.toBC_shrLoan_visible]
  exact .shrLoanRight rfl rfl (.refl rfl)

/-- Plain subtyping is extended subtyping in a context binding and consuming nothing. -/
private theorem subtype_toExt_of_extLike {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {a b : BC.Value}
    (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) (h : BC.Subtype D Δ Γ.ctx Α a b) :
    BC.ExtSubtype D Δ Γ Α .regular a b := by
  obtain ⟨c, e, co⟩ := Γ
  obtain ⟨he, hco⟩ := hΓ
  simp only at he hco
  subst he
  subst hco
  exact h.toExt

/-- Hiding a shared loan at a path preserves forgettability, at any index and
    mode. -/
theorem Write.hide_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool}
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hf : Forgettable D Δ Γ μ Α Y inside source) (hsw : source.WeakWellFormed D Δ)
    (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) :
    Forgettable D Δ Γ μ Α Y inside target := by
  generalize heq : Value.shrLoan false ℓ α u = replacement at hwrite
  induction hwrite generalizing Γ μ Α Y inside with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      exact hf.hide (fun _ _ => BC.ExtLftCtx.Plain.notForbidden hΓ _)
  | var hv hp hout hw ih =>
      subst_vars
      cases hf with
      | var hv hflag =>
          cases hv
          exact .var rfl hflag
      | ifThenElse hv | lit hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | derefBox hv hp hout hw ih =>
      subst_vars
      cases hf with
      | box hv hi =>
          cases hv
          exact .box rfl (ih (hread.after_child rfl) hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | adt hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | fakeMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | fakeMutLoan hv ha hi =>
          cases hv
          exact .fakeMutLoan rfl ha (ih (hread.after_child rfl) hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | mutBorrow hv ht hi =>
          cases hv
          have hr := hread.after_child rfl
          exact .mutBorrow rfl
            (Chain.cons (subtype_toExt_of_extLike (extLike_kill hΓ _)
              (hw.subtype_back_at hr (fun _ => hide_step) hsw.2.1 ∅)) ht)
            (ih hr hi hsw.2.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | resLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | resLoan hv ht hi hf =>
          cases hv
          have hr := hread.after_child rfl
          exact .resLoan rfl
            (Chain.cons (subtype_toExt_of_extLike (extLike_kill hΓ _)
              (hw.subtype_back_at hr (fun _ => hide_step) hsw.1 ∅)) ht)
            (ih hr hi hsw.1 hΓ rfl) hf
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | cyclicMutBorrow hv ht hin =>
          cases hv
          have hhid := (hw.hiddenOf_congr (hread.after_child rfl)
            (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])).symm.le
          exact .cyclicMutBorrow rfl (ht.mono_budget (LftMultiset.count_le_of_le hhid))
            ((ih (hread.after_child rfl) hin hsw.2.2.1 hΓ rfl).of_hiddenOf_eq
              (hw.hiddenOf_congr (hread.after_child rfl) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])))
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | cyclicResLoan hv hf =>
          cases hv
          exact .cyclicResLoan rfl hf
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResBorrow hv | activatedResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | activatedResLoan hv hnf hloan hi =>
          cases hv
          exact .activatedResLoan rfl hnf hloan
            ((ih (hread.after_child rfl) hi hsw.2.1 hΓ rfl).of_hiddenOf_eq
              (hw.hiddenOf_congr (hread.after_child rfl) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])))
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | ghost hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ghost hv hi =>
          cases hv
          exact .ghost rfl (ih (hread.after_child rfl) hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv | activatedResLoan hv
      | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      cases hf with
      | activatedResBorrow hv hf hi =>
          cases hv
          exact .activatedResBorrow rfl hf
            ((ih (hread.after_child rfl) hi hsw.2.1 hΓ rfl).of_hiddenOf_eq
              (hw.hiddenOf_congr (hread.after_child rfl) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])))
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv
      | resBorrow hv | resLoan hv
      | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | virtualMutLoan hv hf hi =>
          cases hv
          exact .virtualMutLoan rfl hf (ih (hread.after_child rfl) hi hsw.1 hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | shrLoan hv hp hout hw ih =>
      subst_vars
      cases hf with
      | shrLoan hv ha hi =>
          cases hv
          exact .shrLoan rfl ha (ih (hread.after_child rfl) hi hsw hΓ rfl)
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | box hv | adt hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | bot hv hp hout hw ih =>
      subst_vars
      exact .bot rfl
  | @fieldTuple source replacement target inner inner' vs i P Q hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      cases hf with
      | tuple hv hlenY hsumY hfund hf =>
          cases hv
          refine .tuple rfl (by simpa using hlenY) hsumY ?_ ?_
          · intro j hj hjY
            have hj' : j < vs.length := by simpa using hj
            by_cases heq : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])]
              have hh := hfund i hi hjY
              rw [he] at hh
              exact hh
            · simpa [List.getElem_set, Ne.symm heq] using hfund j hj' hjY
          intro j hj hjY
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi hjY
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hh (Values.WeakWellFormed.get hsw hget) hΓ rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj' hjY
      | ifThenElse hv | lit hv | var hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs i P Q hv hget hp hout
      hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      cases hf with
      | adt hv hd hshape hargs hn hlen hfold hΓ' hlenY hconsY hnconsY hf =>
          cases hv
          subst hΓ'
          refine .adt rfl hd hshape hargs hn (by simpa using hlen) hfold rfl (by simpa using hlenY)
            ?_ ?_ ?_
          · intro hc
            refine ⟨(hconsY hc).1, ?_⟩
            have hfund := (hconsY hc).2
            intro j hj hjY
            have hj' : j < vs.length := by simpa using hj
            by_cases heq : j = i
            · subst j
              simp only [List.getElem_set_self]
              rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])]
              have hh := hfund i hi hjY
              rw [he] at hh
              exact hh
            · simpa [List.getElem_set, Ne.symm heq] using hfund j hj' hjY
          · intro hc j hj hjY
            have hj' : j < vs.length := by simpa using hj
            rw [hnconsY hc j hj' hjY]
            by_cases heq : j = i
            · subst j
              simp only [List.getElem_set_self, he]
              rw [hw.hiddenOf_congr hr (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained])]
            · simp [Ne.symm heq]
          intro j hj hjY
          have hj' : j < vs.length := by simpa using hj
          by_cases heq : j = i
          · subst j
            have hh := hf i hi hjY
            rw [he] at hh
            simpa only [List.getElem_set_self] using ih hr hh (Values.WeakWellFormed.get hsw.2.1 hget)
              (by simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ.1, hΓ.2]) rfl
          · simpa [List.getElem_set, Ne.symm heq] using hf j hj' hjY
      | ifThenElse hv | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv
      | deadMutBorrow hv | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv
      | cyclicMutBorrow hv | fakeMutLoan hv | shrLoan hv | box hv | bot hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | activatedResLoan hv | cyclicResLoan hv
      | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl (ih (hread.after_child rfl) hc hsw.1 hΓ rfl) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | shrBorrow hv | deadMutBorrow hv
      | deadShrBorrow hv | mutLoan hv | cyclicMutLoan hv | virtualMutLoan hv | cyclicMutBorrow hv
      | fakeMutLoan hv | shrLoan hv | box hv | adt hv | bot hv | resBorrow hv | resLoan hv
      | activatedResBorrow hv | activatedResLoan hv
      | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv | ghost hv => cases hv

/-- `Write.hide_forgettable` at the root budgets `hidden(·)` (hiding keeps them). -/
theorem Write.hide_forgettable_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    {Α : BC.LftSet} {inside : Bool}
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hf : Forgettable D Δ Γ μ Α (source.hiddenOf : LftMultiset) inside source)
    (hsw : source.WeakWellFormed D Δ) (hΓ : Γ.exists = ∅ ∧ Γ.consumed = ∅) :
    Forgettable D Δ Γ μ Α (target.hiddenOf : LftMultiset) inside target :=
  (hwrite.hide_forgettable hread hf hsw hΓ).of_hiddenOf_eq
    (hwrite.hiddenOf_congr hread (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))

/-- **Hiding a subsumed shared loan at a path.** Hiding the visible shared loan
    read at `P` preserves well-formedness of the whole value, as long as the
    loan's lifetime is below a *live* member of the local index at `P`
    (`Value.alphaAt`). Liveness of the justifier makes the condition independent
    of the mode, which may switch to permissive along the path. The enclosing
    typings, compatibilities and forgettabilities survive because the BC image
    only goes down (`Write.hide_image`). -/
theorem Write.hideSubsumed_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target u : Value} {P : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    {Α : BC.LftSet} {allow : Bool}
    (hD : D.WellFormed)
    (hread : Read source P (.shrLoan true ℓ α u))
    (hwrite : Write source P (.shrLoan false ℓ α u) target)
    (hsource : source.WellFormed D Δ Γ Α allow)
    (hcov : ∃ γ ∈ Value.alphaAt Γ Α source P,
      BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ ∧ u.NotHidden γ) :
    target.WellFormed D Δ Γ Α allow := by
  generalize heq : Value.shrLoan false ℓ α u = replacement at hwrite
  induction hwrite generalizing Α allow with
  | base hp hout =>
      subst hp; subst hout; subst heq
      have he := hread.det (.base rfl rfl)
      subst he
      obtain ⟨γ, hγ, hle, hlive, hnotHidden⟩ := hcov
      exact hsource.hideSubsumed (.of_live hγ hle hlive) (Or.inr ⟨γ, hγ, hle, hnotHidden⟩)
  | derefBox hv hp hout hw ih | fakeMutLoan hv hp hout hw ih | ghost hv hp hout hw ih =>
      subst_vars
      exact ih (hread.after_child rfl) hsource (by simpa only [Value.alphaAt] using hcov) rfl
  | var hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      obtain ⟨τ, hτ, hchild, htyped, hfrozen, hτwf, hforget⟩ := hsource
      have hc' := ih hr hchild (by simpa only [Value.alphaAt] using hcov) rfl
      refine ⟨τ, hτ, hc', hw.hide_hasType hr (hchild.weak hD) htyped,
        hw.hide_frozen hr hfrozen, hτwf, ?_⟩
      intro hforgettable
      exact hw.hide_forgettable_root hr (hforget hforgettable) (hchild.weak hD) ⟨rfl, rfl⟩
  | derefMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.2.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl
      exact ⟨hsource.1, (hw.hide_image hr (hsource.2.2.2.1.weak hD) Γ ∅).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hsource.2.2.1, hc', hsource.2.2.2.2⟩
  | cyclicMutBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, hsource.2.1, hw.hide_hasType hr (hsource.2.2.2.1.weak hD) hsource.2.2.1,
        ih hr hsource.2.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl,
        hsource.2.2.2.2⟩
  | resLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.2.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl
      obtain ⟨ha, hb₀, hab, hc, hcomp, hfuture, hseq, hhidden, hrest⟩ := hsource
      refine ⟨ha, hb₀, hab, hc', (hw.hide_image hr (hc.weak hD) Γ ∅).toCompatRec hD hc'.toBC |>.trans hcomp,
        hfuture, hseq, ?_, hrest⟩
      intro he
      obtain ⟨hd, ht, hf⟩ := hhidden he
      exact ⟨hd, hw.hide_hasType hr (hc.weak hD) ht, hw.hide_forgettable_root hr hf (hc.weak hD) ⟨rfl, rfl⟩⟩
  | cyclicResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.2.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        hc', hw.hide_forgettable_root hr hsource.2.2.2.2.1 (hsource.2.2.2.1.weak hD) ⟨rfl, rfl⟩, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, hsource.2.1,
        ih hr hsource.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl,
        hw.hide_hasType hr (hsource.2.2.1.weak hD) hsource.2.2.2⟩
  | activatedResBorrow hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      exact ⟨hsource.1, ih hr hsource.2.1 (by simpa only [Value.alphaAt] using hcov) rfl,
        hw.hide_hasType hr (hsource.2.1.weak hD) hsource.2.2⟩
  | virtualMutLoan hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.1 (by simpa only [Value.alphaAt] using hcov) rfl
      exact ⟨hc', hsource.2.1, hw.hide_hasType hr (hsource.1.weak hD) hsource.2.2.1,
        hsource.2.2.2.1, hw.hide_forgettable_root hr hsource.2.2.2.2.1 (hsource.1.weak hD) ⟨rfl, rfl⟩, hsource.2.2.2.2.2⟩
  | shrLoan hv hp hout hw ih =>
      subst_vars
      exact ⟨hsource.1,
        ih (hread.after_child rfl) hsource.2 (by simpa only [Value.alphaAt] using hcov) rfl⟩
  | bot hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.2.2.1 (by simpa only [Value.alphaAt] using hcov) rfl
      exact ⟨hw.hide_forgettable_root hr hsource.1 (hsource.2.2.1.weak hD) ⟨rfl, rfl⟩,
        (hw.hide_image hr (hsource.2.2.1.weak hD) Γ Α).toCompatRec hD hc'.toBC |>.trans hsource.2.1,
        hc', hsource.2.2.2⟩
  | fieldTuple hv hget hp hout hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      have hc := Values.WellFormed.get hsource _ hi
      rw [he] at hc
      exact Values.WellFormed.set hsource hi
        (ih hr hc (by simpa only [Value.alphaAt, hget] using hcov) rfl)
  | @fieldAdt source replacement target inner inner' T n cons as args vs ηs i P Q hv hget hp hout
      hw ih =>
      subst_vars
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hget
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨⟨Td, hT, hshape, hαs, hτs, hc, hηs, hfields⟩, hvalues, hhead⟩ := hsource
      have hs := Values.WellFormed.get hvalues i hi
      rw [he] at hs
      have hn := ih hr hs (by simpa only [Value.alphaAt, hget] using hcov) rfl
      have hb := hw.hide_image (D := D) (Δ := Δ) hr (hs.weak hD) Γ
      have hcomp := (hb Α).toCompatRec hD hn.toBC
      refine ⟨⟨Td, hT, hshape, hαs, hτs, hc, hηs, ?_⟩, Values.WellFormed.set hvalues hi hn, hhead⟩
      dsimp only
      intro types ht
      obtain ⟨hlen, hcompatible, htyped⟩ := hfields types ht
      refine ⟨by simpa using hlen, ?_, ?_⟩
      · intro j hj hj'
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := hcompatible i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self, CompatType] using hcomp.trans hold
        · simpa [List.getElem_set, Ne.symm hji] using hcompatible j hj₀ hj'
      · intro hfalse
        refine ⟨(htyped hfalse).1, (htyped hfalse).2.1, fun j hj hj' => ?_⟩
        have hj₀ : j < vs.length := by simpa using hj
        by_cases hji : j = i
        · subst j
          have hold := (htyped hfalse).2.2 i hi hj'
          rw [he] at hold
          simpa only [List.getElem_set_self] using hw.hide_hasType hr (hs.weak hD) hold
        · simpa [List.getElem_set, Ne.symm hji] using (htyped hfalse).2.2 j hj₀ hj'
  | ifThenElse hv hp hout hw ih =>
      subst_vars
      have hr := hread.after_child rfl
      have hc' := ih hr hsource.1 (by simpa only [Value.alphaAt] using hcov) rfl
      exact ⟨hc', hsource.2.1,
        (hw.hide_image hr (hsource.1.weak hD) Γ Α).toCompatRec hD hc'.toBC |>.trans hsource.2.2.1, hsource.2.2.2⟩

end BorrowCheck.LLBCA

end
