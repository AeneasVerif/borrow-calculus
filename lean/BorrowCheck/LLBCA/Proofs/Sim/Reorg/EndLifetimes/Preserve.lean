module

public import BorrowCheck.LLBCA.Proofs.Sim.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SequenceLinks
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Endable

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Inverting LLBCα forgettability at a fixed value shape

`Value.endWrite_preserves` has to rebuild the forgettability of the written
value out of that of the value it replaces. The `.var` clause of
`Value.WellFormed` carries its forgettability obligation at `Α = ∅` while the
ambient index is whatever the write descent reached, so that obligation cannot
be re-derived through `Forgettable.of_toBC`, whose well-formedness premise sits
at the ambient index. These inversions let the transport be done structurally
instead. -/

private theorem Forgettable.var_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {name : String} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.var name v)) :
    ∃ inside', TyVarForget Δ name inside' ∧ (inside' = true → inside = true) := by
  cases h with
  | var htarget hconstraint hmono =>
      injection htarget with hname _
      subst hname
      exact ⟨_, hconstraint, hmono⟩
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

private theorem Forgettable.tuple_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vs : List Value}
    (h : Forgettable D Δ Γ Α inside (.tuple vs)) :
    ∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i] := by
  cases h with
  | tuple htarget hcomponents =>
      injection htarget with hvs
      subst hvs
      exact hcomponents
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

theorem Forgettable.mutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_p : BC.Value} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.mutBorrow ℓ β₀ β τ_p v)) :
    ∃ τ_c, ToBC v τ_c ∧
      BC.Subtype D Δ.toBC (Γ.kill β) ∅ τ_c τ_p ∧
      Forgettable D Δ Γ ∅ true v := by
  cases h with
  | mutBorrow htarget hto hsub hinner =>
      injection htarget with _ _ hβ hp hv
      subst hβ
      subst hp
      subst hv
      exact ⟨_, hto, hsub, hinner⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

theorem Forgettable.deadMutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v? : Option Value}
    (h : Forgettable D Δ Γ Α inside (.deadMutBorrow β τ_p τ_c v?)) :
    BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_p τ_c) := by
  cases h with
  | deadMutBorrow htarget hbc =>
      injection htarget with hβ hp hc _
      subst hβ
      subst hp
      subst hc
      exact hbc
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

theorem Forgettable.cyclicMutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.cyclicMutBorrow ℓ β τ_p τ_c v)) :
    BC.Subtype D Δ.toBC Γ ∅ τ_c τ_p ∧
      BC.Forgettable D Δ.toBC Γ Α true τ_c := by
  cases h with
  | cyclicMutBorrow htarget hsub hbc =>
      injection htarget with _ hβ hp hc _
      subst hβ
      subst hp
      subst hc
      exact ⟨hsub, hbc⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ Α inside (.virtualMutLoan β₀ β v τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ Γ Α inside v := by
  cases h with
  | virtualMutLoan htarget hbc hinner =>
      injection htarget with _ hβ hv hf hs
      subst hβ
      subst hv
      subst hf
      subst hs
      exact ⟨hbc, hinner⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

theorem Forgettable.fakeMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.fakeMutLoan β v)) :
    (inside = true ∨ BC.LftDead Γ β) ∧ Forgettable D Δ Γ Α inside v := by
  cases h with
  | fakeMutLoan htarget hallow hinner =>
      injection htarget with hβ hv
      subst hβ
      subst hv
      exact ⟨hallow, hinner⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

theorem Forgettable.shrLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.shrLoan vis ℓ β v)) :
    (vis = true →
        inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) ∧
      Forgettable D Δ Γ Α inside v := by
  cases h with
  | shrLoan htarget hallow hinner =>
      injection htarget with hvis _ hβ hv
      subst hvis
      subst hβ
      subst hv
      exact ⟨hallow, hinner⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

private theorem Forgettable.box_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.box v)) :
    Forgettable D Δ Γ Α inside v := by
  cases h with
  | box htarget hinner =>
      injection htarget with hv
      subst hv
      exact hinner
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | adt htarget hlenα hlenτ hidx hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget

private theorem Forgettable.adtValue_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {T : String} {n? : Option Nat}
    {cons : Bool} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value}
    (h : Forgettable D Δ Γ Α inside (.adt T n? cons αs τs vs)) :
    ∃ m T_d, D.HasTypeDecl T T_d ∧
      T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = τs.length ∧
      n? = some m ∧ m < T_d.constructors.length ∧
      vs.length = (T_d.ctor m).fields.length ∧
      (cons = false →
        BC.Forgettable D Δ.toBC Γ Α inside (.adt T αs τs)) ∧
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ Α inside vs[k]) := by
  cases h with
  | adt htarget hd hlenα hlenτ hidx hm hlenvs hclause hfields =>
      injection htarget with hT hn hc hαs hτs hvs
      subst hT
      subst hn
      subst hc
      subst hαs
      subst hτs
      subst hvs
      exact ⟨_, _, hd, hlenα, hlenτ, hidx, hm, hlenvs, hclause, hfields⟩
  | var htarget hconstraint hmono => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hto hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | bot htarget => simp at htarget

/-- Side condition of `Value.EndWritePreserves.forgettable`: the write position
    carries the well-formedness index `Α`, while the forgettability obligation
    is stated at an index `Α'` that is *not* tied to it — `Forgettable` keeps
    its index at a visible shared loan where `Value.WellFormed` grows it, so the
    two genuinely diverge along a path.

    The three disjuncts are the three ways the divergence is harmless.
    `inside = true` makes the forgettability index inert
    (`Forgettable.change_alpha_inside`). A `Frozen` source has no dead lifetime
    anywhere, which is what the `.var` clause of `Value.WellFormed` — the one
    clause that states its forgettability obligation at the fixed index `∅` —
    needs in order to descend at all. Failing both, every lifetime the descent
    accumulated must be retargetable into `Α'`, which is exactly
    `Forgettable.change_alpha`'s premise. -/
def ForgetSide (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Α Α' : BC.LftSet) (inside : Bool) (source : Value) : Prop :=
  inside = true ∨ source.Frozen (Γ.killSet Alpha) ∨
    ∀ β ∈ Α, BC.LftDead (Γ.killSet Alpha) β ∨
      ∃ γ ∈ Α', BC.LftLe (Γ.killSet Alpha) β γ

theorem ForgetSide.inside {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {source : Value} :
    ForgetSide Γ Alpha Α Α' true source :=
  Or.inl rfl

theorem ForgetSide.of_frozen {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source : Value}
    (h : source.Frozen (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha Α Α' inside source :=
  Or.inr (Or.inl h)

theorem ForgetSide.empty {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α' : BC.LftSet} {inside : Bool} {source : Value} :
    ForgetSide Γ Alpha ∅ Α' inside source :=
  Or.inr (Or.inr (fun _ hβ => absurd hβ (by simp)))

/-- Descent through a wrapper that leaves the well-formedness index alone. -/
theorem ForgetSide.descend {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source child : Value}
    (h : ForgetSide Γ Alpha Α Α' inside source)
    (hfrozen :
      source.Frozen (Γ.killSet Alpha) → child.Frozen (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha Α Α' inside child := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hfrozen h))
  · exact Or.inr (Or.inr h)

/-- Descent through a *visible* shared loan, which grows the well-formedness
    index by the loan's lifetime. The extra fact is exactly the side condition
    `Forgettable-SharedLoan` already carries for that loan. -/
theorem ForgetSide.descend_insert {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source child : Value}
    {α : Option Lifetime}
    (h : ForgetSide Γ Alpha Α Α' inside source)
    (hfrozen :
      source.Frozen (Γ.killSet Alpha) → child.Frozen (Γ.killSet Alpha))
    (hα : inside = true ∨ BC.LftDead (Γ.killSet Alpha) α ∨
      ∃ γ ∈ Α', BC.LftLe (Γ.killSet Alpha) α γ) :
    ForgetSide Γ Alpha (insert α Α) Α' inside child := by
  rcases hα with hins | hα
  · exact Or.inl hins
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hfrozen h))
  · refine Or.inr (Or.inr (fun β hβ => ?_))
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · exact hα
    · exact h β hβ

/-- `Α` is the enclosing target-side shared-loan index **at the write
    position's root**: `Value.endWrite_preserves` descends the write path, and
    the index moves with the descent exactly as `Value.WellFormed` and
    `BC.Subtype` move it (reset behind a borrow, grown at a visible shared
    loan), so the statement cannot be pinned at any fixed index. -/
structure Value.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (Alpha : Finset Lifetime)
    (hidden : Bool) (source target : Value)
    (allowDead : Bool := false) : Prop where
  wellFormed : target.WellFormed D Δ (Γ.killSet Alpha) Α allowDead
  endable : hidden = false → target.Endable D Δ Γ Alpha
  subtype : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α target.toBC source.toBC
  /-- Forgettability transfers to the written value at an index `Α'` unrelated
      to the write position's own index `Α`, under `ForgetSide`. The
      replacement is BC-below the value it replaces, so it is forgettable
      wherever that value was; every wrapper along the path then re-applies its
      own rule. The side condition is what reconciles the two indices — see
      `ForgetSide`; it is needed because the `.var` clause of
      `Value.WellFormed` states its forgettability obligation at `∅`, not at the
      ambient index. -/
  forgettable : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha Α Α' inside source →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside source →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside target

/-- `HasType.ofSubtypeBack` with the backward subtyping step taken at the
    *ambient* index instead of `∅`: transitivity composes at whatever index the
    two steps share, and the descent here supplies the step at the ambient one. -/
private theorem HasType.ofSubtypeBack_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α₀ : BC.LftSet} {allowDead : Bool} {source target : Value}
    {τ : BC.Value}
    (hwfTarget : target.WellFormed D Δ Γ Α₀ allowDead)
    (hback : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨target.toBC,
    ToBC.total (v := target) (Value.WellFormed.consIndexed _ hwfTarget),
    BC.Subtype.trans (by simpa [hto.toBC_eq] using hback) hsub⟩

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.Endable D Δ Γ Alpha vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ Γ Alpha := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.set {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Endable D Δ Γ Alpha vs)
    (hi : i < vs.length)
    (hv : v.Endable D Δ Γ Alpha) :
    Values.Endable D Δ Γ Alpha (vs.set i v) := by
  simp only [Values.Endable] at h ⊢
  intro component hcomponent
  obtain ⟨j, hj, hget⟩ :=
    List.mem_iff_getElem.mp hcomponent
  rw [← hget]
  by_cases hji : j = i
  · subst j
    have hiSet : i < (vs.set i v).length := by simpa using hi
    rw [List.getElem_set hiSet]
    simpa using hv
  · have hjSource : j < vs.length := by simpa using hj
    have hsource :=
      h vs[j] (List.getElem_mem hjSource)
    simpa [List.getElem_set_ne (fun heq => hji heq.symm)] using
      hsource

private theorem Values.Frozen.set
    {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Frozen Γ vs) (hi : i < vs.length)
    (hv : v.Frozen Γ) :
    Values.Frozen Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i =>
          exact ⟨h.1, ih h.2 (by simpa using hi)⟩

private theorem Value.Frozen.write
    {Γ : BC.LftCtx} {source old new target : Value}
    {P : PathElems}
    (hsource : source.Frozen Γ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnew : old.Frozen Γ → new.Frozen Γ) :
    target.Frozen Γ := by
  induction hwrite generalizing old with
  | base hP htarget =>
      subst htarget
      have hold := Read.det hread (.base hP rfl)
      subst old
      exact hnew hsource
  | var hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | derefBox hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | derefMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih hsource.2.2.2 hreadInner hnew⟩
  | deadMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih hsource.2.2.2 hreadInner hnew⟩
  | cyclicMutBorrow hsourceEq hP htarget hinner ih =>
      /- `Value.Frozen` of a cyclic mutable borrow has the same four
         components as an ordinary one; only the retained value changes. -/
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1,
        ih hsource.2.2.2 hreadInner hnew⟩
  | deadShrBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1,
        ih hsource.2.2 hreadInner hnew⟩
  | virtualMutLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1,
        ih hsource.2.2.1 hreadInner hnew,
        hsource.2.2.2.1, hsource.2.2.2.2⟩
  | fakeMutLoan hsourceEq hP htarget hinner ih
  | shrLoan hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, ih hsource.2 hreadInner hnew⟩
  | bot hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ih hsource hreadInner hnew
  | @fieldTuple _ _ _ _ _ vs index _ _
      hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      rw [hlookup] at hchild
      injection hchild
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact Values.Frozen.set hsource hi
        (ih (by
          have hcomponent := Values.Frozen.get hsource index hi
          rw [hget] at hcomponent
          exact hcomponent) hreadInner hnew)

  | @fieldAdt _ _ _ _ _ _ _ _ _ _ vs index _ _
      hsourceEq hlookup hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      rw [hlookup] at hchild
      injection hchild
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.Frozen] at hsource ⊢
      obtain ⟨hα, hτ, hvs⟩ := hsource
      refine ⟨hα, hτ, Values.Frozen.set hvs hi ?_⟩
      refine ih ?_ hreadInner hnew
      have hcomponent := Values.Frozen.get hvs index hi
      rw [hget] at hcomponent
      exact hcomponent

/-- The transport form of `Value.endWrite_preserves`: the replacement's
    well-formedness and forgettability are supplied *relative to the replaced
    value*, at whatever index the write position turns out to carry.

    The `∅`-indexed form (`Value.endWrite_preserves`, below) is the special
    case where the replacement is well formed outright; it is unavailable when
    the write lands inside a live visible shared loan, since the replacement is
    then only well formed at the accumulated index. -/
theorem Value.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ Γ Alpha)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt Α source P) mode →
      new.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt Α source P) mode)
    (hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Value.alphaAt Α source P) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside new)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead := by
  revert hsourceWf hsourceEndable hread hnewWf hnewForget
    hnewEndable hnewFrozen hnewSubtype
  induction hwrite generalizing old hidden Α allowDead with
  | @base value replacement out projs hP htarget =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      /- The replacement is supplied at `∅`; `Α` at the write position is
         whatever the descent reached, and both obligations only grow with it. -/
      refine ⟨hnewWf (fun h => h) hsourceWf,
        fun hvisible => hnewEndable (hsourceEndable hvisible),
        hnewSubtype.of_empty_alpha, ?_⟩
      intro Α' inside hside hf
      exact hnewForget hside hf
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ⟩ :=
        hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (allowDead := true) hwfInner hsourceEndable
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget
        hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τInner, htoInner, hsubInner⟩ := htype
      have hsubInner' :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α inner.toBC τ := by
        simpa [htoInner.toBC_eq] using hsubInner
      have houtType :
          HasType D Δ (Γ.killSet Alpha) Α out τ :=
        ⟨out.toBC,
          ToBC.total (v := out)
            (Value.WellFormed.consIndexed _ hpres.wellFormed),
          BC.Subtype.trans
            hpres.subtype hsubInner'⟩
      have houtFrozen :
          out.Frozen (Γ.killSet Alpha) :=
        Value.Frozen.write hfrozen hreadInner hinner hnewFrozen
      /- The obligation is at `∅` while the ambient index is `Α`, so it is
         transported structurally rather than through `Forgettable.of_toBC`. -/
      have houtForget : ∀ inside : Bool, TyVarForget Δ name inside →
          Forgettable D Δ (Γ.killSet Alpha) ∅ inside out := by
        intro inside hinside
        exact hpres.forgettable (ForgetSide.of_frozen hfrozen)
          (hwfτ.2 inside hinside)
      refine ⟨⟨τ, hlookup, hpres.wellFormed, houtType, houtFrozen, hwfτ.1,
          houtForget⟩,
        by simpa only [Value.Endable] using hpres.endable,
        .refl (by simp only [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      obtain ⟨inside', hconstraint, hmono⟩ := Forgettable.var_inv hf
      exact .var rfl hconstraint hmono
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.Subtype.box rfl rfl hpres.subtype, ?_⟩
      intro Α' inside hside hf
      exact .box rfl
        (hpres.forgettable (hside.descend (fun h => h))
          (Forgettable.box_inv hf))
  | @derefMutBorrow source new target ℓ α₀ α τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) (Α := ∅) hsourceWf.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      have hsub :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
            (.mutBorrow α τ_p out.toBC)
            (.mutBorrow α τ_p current.toBC) :=
        .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
          hpres.subtype
      obtain ⟨τ_c, hto_c, hcompat⟩ := hsourceWf.2.1
      have hshape :
          out.toBC.shape = τ_p.shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_c.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out τ_p :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC hsourceWf.2.2.2 hshape⟩
      have houtEndable :
          hidden = false →
            (Value.mutBorrow ℓ α₀ α τ_p out).Endable
              D Δ Γ Alpha := by
        cases hidden with
        | true =>
            intro hhidden
            simp at hhidden
        | false =>
            intro _
            /- Both halves of the conjunctive clause have to be produced:
               the give-back check, when the borrow is pending, and the
               unconditional recursion into the current value. -/
            have hsourceEnd := hsourceEndable rfl
            simp only [Value.Endable] at hsourceEnd
            have houtInner : out.Endable D Δ Γ Alpha :=
              (ih (hidden := false) (Α := ∅) hsourceWf.2.2.1
                (fun _ => hsourceEnd.2) hreadInner hnewWf hnewForget
                hnewEndable hnewFrozen hnewSubtype).endable rfl
            simp only [Value.Endable]
            refine ⟨fun hpending => ?_, houtInner⟩
            obtain ⟨τ_c, hto_c, hcurrent⟩ := hsourceEnd.1 hpending
            have hback :
                BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅
                  out.toBC τ_c := by
              simpa [hto_c.toBC_eq] using hpres.subtype
            exact ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
              BC.Subtype.trans hback hcurrent⟩
      refine
        ⟨⟨hsourceWf.1, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          houtEndable, by simpa only [Value.toBC] using hsub, ?_⟩
      intro Α' inside hside hf
      obtain ⟨τ_cf, hto_cf, hsub_cf, hinner_cf⟩ := Forgettable.mutBorrow_inv hf
      refine .mutBorrow rfl
        (ToBC.total (v := out)
          (Value.WellFormed.consIndexed _ hpres.wellFormed))
        ?_ (hpres.forgettable ForgetSide.inside hinner_cf)
      exact BC.Subtype.trans
        (hpres.subtype.mono (BC.Ctx.Le.kill_self (Γ.killSet Alpha) α))
        (by simpa [hto_cf.toBC_eq] using hsub_cf)
  | @deadMutBorrow source new target inner out α τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) (allowDead := true) hsourceWf.2.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen hnewSubtype
      have houtType :
          HasType D Δ (Γ.killSet Alpha) Α out (.mutBorrow α τ_p τ_c) :=
        HasType.ofSubtypeBack_alpha hpres.wellFormed hpres.subtype
          hsourceWf.2.2.1
      have houtForget : Forgettable D Δ
          (Γ.killSet Alpha) Α false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.2.1.toBC)
      refine
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtType,
            houtForget, hpres.wellFormed,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          /- `Value.Endable` of a dead mutable borrow is the endability of its
             BC projection, and the write does not touch it. -/
          fun h => by
            simp only [Value.Endable]
            exact hsourceEndable h,
          .refl (by simp [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      exact .deadMutBorrow rfl (Forgettable.deadMutBorrow_inv hf)
  | @cyclicMutBorrow source new target inner out ℓ β τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      /- A cyclic mutable borrow hides its retained value from BC, so the BC
         image is untouched by the write and both `Endable` (which only reads
         `β`, `τ_p`, `τ_c`) and the BC subtyping obligation are immediate. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) (Α := ∅) (allowDead := true)
        hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen hnewSubtype
      have houtType : HasType D Δ (Γ.killSet Alpha) ∅ out τ_c :=
        HasType.ofSubtypeBack hpres.wellFormed hpres.subtype hsourceWf.2.2.1
      refine
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtType, hpres.wellFormed,
            hsourceWf.2.2.2.2.1, hsourceWf.2.2.2.2.2⟩,
          fun hvisible => by
            simp only [Value.Endable] at hsourceEndable ⊢
            exact hsourceEndable hvisible,
          .refl (by simp [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      obtain ⟨hsub_cf, hbc_cf⟩ := Forgettable.cyclicMutBorrow_inv hf
      exact .cyclicMutBorrow rfl hsub_cf hbc_cf
  | @deadShrBorrow source new target inner out α τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) (allowDead := true) hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, hcompat⟩ := hsourceWf.2.1
      have hshape :
          out.toBC.shape =
            (BC.Value.shrBorrow α τ).shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_v.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out (.shrBorrow α τ) :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC
            (BC.Value.WellFormed.shrBorrow_iff.mpr hsourceWf.2.2.2.2)
            hshape⟩
      have houtForget : Forgettable D Δ
          (Γ.killSet Alpha) Α false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.1.toBC)
      refine
        ⟨⟨hsourceWf.1, houtCompat, houtForget,
            hpres.wellFormed, hsourceWf.2.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      exact .deadShrBorrow rfl
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, htyped⟩ := hsourceWf.2.2.1
      rw [← hto_v.toBC_eq] at htyped
      have houtTyped :
          HasType D Δ ((Γ.killSet Alpha).kill (some α₀)) Α
            out τ_f :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Subtype.trans
            (hpres.subtype.mono
              (BC.Ctx.Le.kill_self
                (Γ.killSet Alpha) (some α₀)))
            htyped⟩
      /- `Forgettable`'s index is inert at `inside = true`, so the obligation is
         discharged at the ambient `Α` and then moved back down to `∅`. -/
      have houtForget :
          Forgettable D Δ (Γ.killSet Alpha) ∅ true out :=
        (transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.2.2.2.2.1.of_empty_alpha.toBC)).change_alpha
          (fun _ _ => Or.inl rfl)
      refine
        ⟨⟨hpres.wellFormed, hsourceWf.2.1, houtTyped,
            hsourceWf.2.2.2.1, houtForget,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          fun hvisible => by
            simpa only [Value.Endable] using hsourceEndable hvisible,
          .refl (by simp [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      obtain ⟨hbc_cf, hinner_cf⟩ := Forgettable.virtualMutLoan_inv hf
      exact .virtualMutLoan rfl hbc_cf
        (hpres.forgettable (hside.descend (fun h => h.2.2.1)) hinner_cf)
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.Subtype.mutLoan rfl rfl (.refl rfl) hpres.subtype, ?_⟩
      intro Α' inside hside hf
      obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.fakeMutLoan_inv hf
      exact .fakeMutLoan rfl hallow_cf
        (hpres.forgettable (hside.descend (fun h => h.2)) hinner_cf)
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      obtain ⟨τ_v, hto_v, hcompat⟩ := hsourceWf.2.1
      have hshape : out.toBC.shape = τ.shape :=
        (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
          ((congrArg BC.Value.shape hto_v.toBC_eq).trans
            hcompat.toShape)
      have houtCompat : CompatType D out τ :=
        ⟨out.toBC, ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'),
          BC.Compat.ofShape hpres.wellFormed.toBC hsourceWf.2.2.2 hshape⟩
      have houtForget :
          Forgettable D Δ (Γ.killSet Alpha) Α false out :=
        transportForgettableBackward hD hpres.wellFormed
          (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
          (hpres.subtype.forgettable_left hD hpres.wellFormed.toBC
            hsourceWf.1.toBC)
      refine
        ⟨⟨houtForget, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC]), ?_⟩
      intro Α' inside hside hf
      exact .bot rfl
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      /- `Write-SharedLoan` enters the loan whatever its visibility; the index
         grows only for a *visible* one, and a hidden loan has no BC node at
         all, so the subtyping obligation is the payload's verbatim. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      simp only [Value.WellFormed] at hsourceWf
      have hpres := ih (Α := if vis then insert α Α else Α) hsourceWf.2
        hsourceEndable hreadInner hnewWf hnewForget hnewEndable hnewFrozen
        hnewSubtype
      have hforgetOut : ∀ {Α' : BC.LftSet} {inside : Bool},
          ForgetSide Γ Alpha Α Α' inside (.shrLoan vis ℓ α inner) →
          Forgettable D Δ (Γ.killSet Alpha) Α' inside (.shrLoan vis ℓ α inner) →
          Forgettable D Δ (Γ.killSet Alpha) Α' inside (.shrLoan vis ℓ α out) := by
        intro Α' inside hside hf
        obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.shrLoan_inv hf
        refine .shrLoan rfl hallow_cf (hpres.forgettable ?_ hinner_cf)
        cases vis with
        | false =>
            simpa only [Bool.false_eq_true, if_false] using
              hside.descend (fun h => h.2)
        | true =>
            simpa only [if_true] using
              hside.descend_insert (fun h => h.2) (hallow_cf rfl)
      cases vis with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hpres
          exact ⟨⟨hsourceWf.1, hpres.wellFormed⟩,
            by simpa only [Value.Endable] using hpres.endable,
            by simpa only [Value.toBC] using hpres.subtype,
            hforgetOut⟩
      | true =>
          simp only [if_true] at hpres
          refine ⟨⟨by simp, hpres.wellFormed⟩,
            by simpa only [Value.Endable] using hpres.endable, ?_, hforgetOut⟩
          simpa only [Value.toBC] using
            BC.Subtype.shrLoan rfl rfl (.refl rfl) hpres.subtype
  | @fieldTuple source new target component out vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent :=
        Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hsourceWf index hi
      have hend_i :=
        fun hvisible =>
          Values.Endable.get (hsourceEndable hvisible) index hi
      rw [hget] at hwf_i hend_i
      /- The descent index steps through a tuple field by the field lookup, so
         the single-instance hypothesis has to be re-expressed at the child. -/
      have halpha :
          Value.alphaAt Α (Value.tuple vs) (PathElem.field index :: Q) =
            Value.alphaAt Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      refine
        ⟨Values.WellFormed.set hsourceWf hi hpres.wellFormed,
          fun hvisible => by
            simpa only [Value.Endable] using
              Values.Endable.set (hsourceEndable hvisible) hi
                (hpres.endable hvisible),
          by
            simp only [Value.toBC]
            exact .tuple rfl rfl (by simp) (fun j hj => by
              by_cases hji : j = index
              · subst j
                simpa [List.getElem_map, List.getElem_set, hi, hget] using
                  hpres.subtype
              · exact .refl (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hji h.symm)])), ?_⟩
      intro Α' inside hside hf
      have hcomp := Forgettable.tuple_inv hf
      refine .tuple rfl (fun j hj => ?_)
      by_cases hji : j = index
      · subst j
        have hcur := hpres.forgettable
          (hside.descend (fun h => hget ▸ Values.Frozen.get h index hi))
          (hget ▸ hcomp index hi)
        simpa [List.getElem_set, hi] using hcur
      · have hjs : j < vs.length := by simpa using hj
        simpa [List.getElem_set_ne (fun h => hji h.symm)] using hcomp j hjs

  | @fieldAdt source new target component out T n? cons αs τs vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent :=
        Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨⟨T_d, hd, hlenα, hlenτ,
        nn, hnn, hnnlt, hctor⟩, hfieldsWf⟩ := hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hfieldsWf.1 index hi
      let childHidden := if cons then hidden else true
      have hend_i :
          childHidden = false →
            vs[index].Endable D Δ Γ Alpha := by
        intro hchildVisible
        cases cons with
        | false =>
            simp [childHidden] at hchildVisible
        | true =>
            have hrootEndable := hsourceEndable (by
              simpa [childHidden] using hchildVisible)
            exact Values.Endable.get hrootEndable index hi
      rw [hget] at hwf_i hend_i
      /- As in the tuple case: the descent index steps through an ADT field by
         the field lookup. -/
      have halpha :
          Value.alphaAt Α (Value.adt T n? cons αs τs vs)
              (PathElem.field index :: Q) =
            Value.alphaAt Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
      have hfieldsWf' :=
        Values.WellFormed.set hfieldsWf.1 hi hpres.wellFormed
      -- The declared-field obligations transfer along the subtyping the
      -- recursive call provides: `out.toBC ≤ vs[index].toBC`.
      have houtToBC := ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed
        exact h')
      have hsetIndex : (vs.set index out)[index]'(by simpa using hi) = out := by
        simp
      have hwfTarget :
          (Value.adt T n? cons αs τs
            (vs.set index out)).WellFormed D Δ (Γ.killSet Alpha) Α
            allowDead := by
        simp only [Value.WellFormed]
        refine ⟨⟨T_d, hd, hlenα, hlenτ, nn, hnn, hnnlt, ?_⟩,
          hfieldsWf', hfieldsWf.2⟩
        · intro τf hτf
          obtain ⟨hlenvs, hcompat, htyped⟩ := hctor τf hτf
          refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
            fun hconsFalse k hk hk' => ?_⟩
          · by_cases hki : k = index
            · subst k
              obtain ⟨τ_v, hto_v, hcompat_v⟩ :=
                hcompat index (by simpa using hi) hk'
              rw [hget] at hto_v
              have hshape :
                  out.toBC.shape = τf[index].shape :=
                (hpres.subtype.toCompat hD hpres.wellFormed.toBC).toShape.trans
                  ((congrArg BC.Value.shape hto_v.toBC_eq).trans
                    hcompat_v.toShape)
              rw [hsetIndex]
              exact ⟨out.toBC, houtToBC,
                BC.Compat.ofShape hpres.wellFormed.toBC
                  (by
                    subst hτf
                    exact BC.TypeDecl.fieldTypes_wellFormed hD hd
                      hfieldsWf.2 (n := nn) index hk')
                  hshape⟩
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                hcompat k (by simpa using hk) hk'
          · by_cases hki : k = index
            · subst k
              obtain ⟨τ_v, hto_v, hsub_v⟩ :=
                htyped hconsFalse index (by simpa using hi) hk'
              rw [hget] at hto_v
              have hback :
                  BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
                    out.toBC τ_v := by
                simpa [hto_v.toBC_eq] using hpres.subtype
              rw [hsetIndex]
              exact ⟨out.toBC, houtToBC,
                BC.Subtype.trans hback hsub_v⟩
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                htyped hconsFalse k (by simpa using hk) hk'
      refine ⟨hwfTarget,
        fun hvisible => by
          cases cons with
          | false =>
              simpa [Value.Endable] using hsourceEndable hvisible
          | true =>
              simpa [Value.Endable] using
                Values.Endable.set (hsourceEndable hvisible) hi
                  (hpres.endable hvisible),
        ?_, ?hforget⟩
      -- `ToBc-Adt` ignores the fields, so only the constructor-application
      -- conversion has anything to check.
      case hforget =>
          intro Α' inside hside hf
          obtain ⟨m_cf, T_d_cf, hd_cf, hlenα_cf, hlenτ_cf, hidx_cf, hm_cf,
            hlenvs_cf, hclause_cf, hfields_cf⟩ := Forgettable.adtValue_inv hf
          refine .adt rfl hd_cf hlenα_cf hlenτ_cf hidx_cf hm_cf
            (by simpa using hlenvs_cf) hclause_cf (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            have hcur := hpres.forgettable
              (hside.descend
                (fun h => hget ▸ Values.Frozen.get h.2.2 index hi))
              (hget ▸ hfields_cf index hi)
            simpa [List.getElem_set, hi] using hcur
          · have hks : k < vs.length := by simpa using hk
            simpa [List.getElem_set_ne (fun h => hki h.symm)] using
              hfields_cf k hks
      cases n? with
      | none => exact .refl (by simp [Value.toBC])
      | some n =>
          cases cons with
          | false => exact .refl (by simp [Value.toBC])
          | true =>
              simp only [Value.toBC]
              refine BC.Subtype.cons rfl rfl (.refl rfl) (by simp)
                (fun k hk => ?_)
              by_cases hki : k = index
              · subst k
                simpa [List.getElem_map, List.getElem_set, hi, hget] using
                  hpres.subtype
              · exact .refl (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hki h.symm)])

/-- The old, `ForgetSide`-free form of `Value.endWrite_preserves_transport_side`:
    a caller that can transport forgettability at *every* index needs no side
    condition. Every pre-`z15` call site goes through this wrapper unchanged. -/
theorem Value.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ Γ Alpha)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt Α source P) mode →
      new.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt Α source P) mode)
    (hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ (Γ.killSet Alpha) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside new)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_side hD hsourceWf hsourceEndable hread
    hwrite hnewWf (fun _ hf => hnewForget hf) hnewEndable hnewFrozen hnewSubtype

/-- The `∅`-indexed special case of `Value.endWrite_preserves_transport`: a
    replacement well formed at the empty index is well formed at *every* index,
    and its forgettability is then read off the BC step back. -/
theorem Value.endWrite_preserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ Γ Alpha)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_side hD hsourceWf hsourceEndable hread hwrite
    (fun {mode} hm _ => by
      cases mode with
      | true => exact hnewWf.to_allowDead.of_empty_alpha
      | false =>
          cases hAD : allowDead with
          | false => exact (hAD ▸ hnewWf).of_empty_alpha
          | true => exact absurd (hm hAD) (by simp))
    (fun {Α'} {_} _ hf =>
      transportForgettableBackward hD hnewWf.of_empty_alpha
        (ToBC.total (Value.WellFormed.consIndexed _ hnewWf))
        (BC.Subtype.forgettable_left hD hnewWf.toBC
          (hnewSubtype.of_empty_alpha (Α := Α')) hf.toBC))
    hnewEndable hnewFrozen hnewSubtype

structure Env.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (allowDead : Bool := false) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead
  endable : Endable D Δ Γ Alpha Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- The transport form of `EnvWrite.endWrite_preserves`; see
    `Value.endWrite_preserves_transport`. -/
theorem EnvWrite.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Endable D Δ Γ Alpha Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π) mode)
    (hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt π) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside new)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead := by
  cases hread with
  | @base root hlook hreadValue =>
      cases hwrite with
      | @base root' out hlook' hwriteValue hΩ =>
          have hroot : root' = root :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst root'
          subst Ω'
          obtain ⟨⟨b, root₀⟩, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          simp only at hvalue
          subst root₀
          have hsourceWf :=
            hbindingsWf (b, root)
              (List.mem_of_getElem? hget)
          /- The environment-level descent index is the value-level one taken
             from the binding the path names. -/
          simp only [Env.alphaAt, hlook] at hnewWf hnewForget
          /- A position outside the current frame counts as *hidden*: the
             reference's `endable` says nothing there, and nothing has to be
             said, because the write leaves the current frame — the only part
             `Endable` constrains — untouched. -/
          have hsourceEndable :
              ((match b.binder with
                | .anon => true
                | .named _ => false) ||
                !decide (π.pos < Ω.curFrame.bindings.length)) = false →
                root.Endable D Δ Γ Alpha := by
            intro hvisible
            have hlt : π.pos < Ω.curFrame.bindings.length := by
              by_contra hout
              simp [hout] at hvisible
            have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
              rw [Env.curFrame_bindings_getElem? hlt]
              exact hget
            cases hb : b.binder with
            | anon =>
                rw [hb] at hvisible
                simp at hvisible
            | named x =>
                refine hall (x := x) (τ := b.ty) (v := root) ?_
                have : b = ⟨.named x, b.ty⟩ := by
                  cases b with | mk binder ty => simpa using hb
                rw [← this]
                exact List.mem_of_getElem? hgetC
          have hpres :=
            Value.endWrite_preserves_transport_side hD
              hsourceWf hsourceEndable hreadValue
              hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
              hnewSubtype
          refine {
            bindingsWf :=
              update_forall
                (P := fun w => w.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
                hget hbindingsWf hpres.wellFormed
            endable := ?_
            anonDroppable := ?_
          }
          · intro x' τ' v' hp
            by_cases hlt : π.pos < Ω.curFrame.bindings.length
            · have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
                rw [Env.curFrame_bindings_getElem? hlt]
                exact hget
              rw [Env.curFrame_bindings_update Ω π.pos out hgetC] at hp
              rcases List.mem_or_eq_of_mem_set hp with hp | heq
              · exact hall hp
              · injection heq with hbinder hvalue
                subst hvalue
                have hb : b.binder = .named x' := by rw [← hbinder]
                exact hpres.endable (by simp [hb, hlt])
            · rw [Env.curFrame_bindings_update_of_none Ω π.pos out
                (List.getElem?_eq_none (by omega))] at hp
              exact hall hp
          · intro b' v' hp hb'
            rw [Env.bindings_update Ω π.pos out hget] at hp
            rcases List.mem_or_eq_of_mem_set hp with hp | heq
            · exact hdrop hp hb'
            · injection heq with hbinder hvalue
              subst b'
              subst v'
              have hb : b.binder = .anon := hb'
              have hsourceForget :
                  Forgettable D Δ (Γ.killSet Alpha) ∅
                    false root :=
                hdrop (List.mem_of_getElem? hget) hb
              exact transportForgettableBackward hD
                hpres.wellFormed (ToBC.total (v := out) (by
        have h' := Value.WellFormed.consIndexed _ hpres.wellFormed; exact h'))
                (hpres.subtype.forgettable_left hD
                  hpres.wellFormed.toBC hsourceForget.toBC)

/-- The old, `ForgetSide`-free form of
    `EnvWrite.endWrite_preserves_transport_side`. Every pre-`z15` call site goes
    through this wrapper unchanged. -/
theorem EnvWrite.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Endable D Δ Γ Alpha Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π) mode)
    (hnewForget : ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ (Γ.killSet Alpha) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside new)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead :=
  hwrite.endWrite_preserves_transport_side hD hbindingsWf hall hdrop hread
    hnewWf (fun _ hf => hnewForget hf) hnewEndable hnewFrozen hnewSubtype

/-- The `∅`-indexed special case of `EnvWrite.endWrite_preserves_transport`. -/
theorem EnvWrite.endWrite_preserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Endable D Δ Γ Alpha Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hnewEndable :
      old.Endable D Δ Γ Alpha →
      new.Endable D Δ Γ Alpha)
    (hnewFrozen :
      old.Frozen (Γ.killSet Alpha) →
      new.Frozen (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead :=
  hwrite.endWrite_preserves_transport hD hbindingsWf hall hdrop hread
    (fun {mode} hm _ => by
      cases mode with
      | true => exact hnewWf.to_allowDead.of_empty_alpha
      | false =>
          cases hAD : allowDead with
          | false => exact (hAD ▸ hnewWf).of_empty_alpha
          | true => exact absurd (hm hAD) (by simp))
    (fun {Α'} {_} hf =>
      transportForgettableBackward hD hnewWf.of_empty_alpha
        (ToBC.total (Value.WellFormed.consIndexed _ hnewWf))
        (BC.Subtype.forgettable_left hD hnewWf.toBC
          (hnewSubtype.of_empty_alpha (Α := Α')) hf.toBC))
    hnewEndable hnewFrozen hnewSubtype

private theorem Read.virtualMutLoan_inner
    {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.virtualMutLoan α₀ α v τ_f τs) Q r)
    (hroot :
      r ≠ .virtualMutLoan α₀ α v τ_f τs) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq :=
        Read.det hread (Read.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild

private theorem Read.fakeMutLoan_inner
    {α : Option Lifetime} {v : Value}
    {Q : PathElems} {r : Value}
    (hread : Read (.fakeMutLoan α v) Q r)
    (hroot : r ≠ .fakeMutLoan α v) :
    ∃ R, Q = .loan :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq :=
        Read.det hread (Read.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild

theorem SequenceLinks.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (α₀ α : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    SequenceLinks D Δ Γ Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  refine {
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinks.wrap (e := PathElem.loan)
      (by intro e' u hchild; cases e' <;> simp_all [Value.childAt])
      (by intro e' u hchild; cases e' <;> simp_all [Value.childAt])
      rfl rfl trivial trivial hlinks.cyclicLinks
  }
  · constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', vis', δ, σs', htarget, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanTargets.read hinner
    exact ⟨.loan :: R', vis', δ, σs',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ γ₀ γ σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, vis₀, δ, σs₀, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.mutLoanOrigins.read hinner
    exact ⟨.loan :: R₀, vis₀, δ, σs₀,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', δ, σ'_p, current',
        htarget, htrace, hle, hpromise, hsteps⟩ :=
      hlinks.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', δ, σ'_p, current',
      .fakeMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise, hsteps⟩
  · constructor
    intro Q ℓ γ₀ γ σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ₀, δ, σ'_p, current',
        hsource, htrace⟩ :=
      hlinks.mutBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, δ₀, δ, σ'_p, current',
      .virtualMutLoan rfl rfl hsource,
      by simpa using htrace⟩
  · constructor
    intro Q vis ℓ γ inner hread husable
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', vis', δ, inner', htarget, hbranches,
        hle, hsteps⟩ :=
      hlinks.sharedLoanTargets.read hinner husable
    exact ⟨.loan :: R', vis', δ, inner',
      .fakeMutLoan rfl rfl htarget,
      by simpa using hbranches, hle, hsteps⟩
  · constructor
    intro Q vis ℓ γ inner hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    rcases hlinks.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, vis₀, δ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.loan :: R₀, vis₀, δ, sourceInner,
        .virtualMutLoan rfl rfl hsource,
        by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P γ₀ τ₀ γ τ hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, δ, σ,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩

structure Value.MutBorrowEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p v_c) →
    ∃ (Q' : PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      PathElems.borrowTrace Q' =
        PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p

structure Value.SharedLoanEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read source Q (.shrLoan vis ℓ α v_inner) →
    UsableSharedLifetime Γ α →
    ∃ (Q' : PathElems) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      Read target Q' (.shrLoan vis' ℓ β v'_inner) ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ α β ∧
      (∀ {τ : BC.Value},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω : Env} {π π_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω π v_inner P capa out π_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' π',
          PlaceEval Γ Ω π v'_inner P capa out' π' ∧
          (∀ {Α : BC.LftSet}, out.WellFormed D Δ Γ Α true →
            (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
            ∀ {τ : BC.Value},
              SharedSubtypeVT D Δ Γ out τ →
              SharedSubtypeVT D Δ Γ out' τ))

inductive Value.BorrowEdge
    (v : Value) (source target : LoanId) : Prop where
  | mutLoan : ∀ {Q R : PathElems} {vis : Bool}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {current : Value}
      {α'₀ α' : Lifetime} {τ'_f : BC.Value}
      {τs' : List BC.Value},
      Read v Q (.mutBorrow source α₀ α τ_p current) →
      Read current R
        (.mutLoan vis target α'₀ α' τ'_f τs') →
      Value.BorrowEdge v source target
  | mutBorrow : ∀ {Q R : PathElems}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p τ'_p : BC.Value} {current inner : Value},
      Read v Q (.mutBorrow source α₀ α τ_p current) →
      Read current R
        (.mutBorrow target β₀ β τ'_p inner) →
      Value.BorrowEdge v source target

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : PathElems} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p τ'_p : BC.Value} {current current' : Value},
    Read v Q (.mutBorrow ℓ α₀ α τ_p current) →
    Read v Q' (.mutBorrow ℓ α'₀ α' τ'_p current') →
    Q' = Q

/-- The relation a transport step maintains between the *retained value* of a
    cyclic mutable borrow and its image.

    `Subtype-CyclicMutableBorrow` keeps a retained value fixed, but a
    reorganization write may reach inside a cyclic mutable borrow through
    `cycle` — `Value.AllValidLifetimes` descends into the retained value, so a
    dying lifetime stored there must be ended like any other. BC cannot see the
    retained value at all (`toBC (CMB ℓ β τ_p τ_c v) = mut_borrow β τ_p τ_c`),
    so only two facts about it are ever consumed: place evaluation can be
    replayed through it (`PlaceProj-CyclicMutableLoan` jumps to the retained
    value of the matching cyclic mutable borrow), and its BC typing is
    preserved (`Env.WellFormed.{cmlToCmb,cmbToCml}` relate the retained value to
    the cyclic loan's base future type).

    The relation is reflexive, which is what the generic `Value.CyclicLinksR`
    combinators used here require. -/
structure Value.RetainedTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (source target : Value) : Prop where
  /-- Place evaluation descends and resets the shared-loan index at every
      borrow, so no caller can name the index of the accessed value: it is
      existentially quantified on the result, as in `Value.WellFormed.read`. -/
  placeEval : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∃ out' π',
      PlaceEval Γ Ω π target P capa out' π' ∧
      (∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ)
  /-- The retained value of a cyclic mutable borrow sits behind a borrow
      indirection, so its index is `∅` (`Value.WellFormed`'s
      `.cyclicMutBorrow` clause, and `Env.WellFormed.cmbToCml`). -/
  hasType : ∀ {τ_f : BC.Value},
    HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f

theorem Value.RetainedTransform.refl {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} : Value.RetainedTransform D Δ Γ v v where
  placeEval := fun hpe _ =>
    ⟨_, _, hpe, fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩
  hasType := fun htype => htype

/-- `Α` is the enclosing target-side shared-loan index of the transformed
    position: `Value.EndTransform.shrLoan` grows it and
    `Value.EndTransform.mutBorrow` resets it, so it cannot be pinned.

    Both well-formedness fields run at `allowDead = true`: `targetWf` comes from
    `Value.WellFormed.subtype`, which concludes at `true` unconditionally, and
    every consumer of an `EndTransform` is inside `Env.ReorgInvariant`, which is
    itself at `true`. -/
structure Value.EndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId)
    (source target : Value) : Prop where
  sourceWf : source.WellFormed D Δ Γ Α true
  targetWf : target.WellFormed D Δ Γ Α true
  subtypeBack : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC
  sharedView : ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' target τ
  placeEval : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∃ out' π',
      PlaceEval Γ Ω π target P capa out' π' ∧
      (∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
        ∀ {τ : BC.Value},
          SharedSubtypeVT D Δ Γ out τ →
          SharedSubtypeVT D Δ Γ out' τ)
  mutLoanTargets : source.MutLoanTargets D Δ Γ target
  mutLoanOrigins : source.MutLoanOrigins D Δ Γ target
  mutBorrowTargets : source.MutBorrowEndTargets D Δ Γ target
  mutBorrowOrigins : source.MutBorrowOrigins target
  sharedLoanTargets : source.SharedLoanEndTargets D Δ Γ target
  sharedLoanOriginsOrFresh :
    source.SharedLoanOriginsOrFresh Λ target
  sharedBorrowOrigins : source.SharedBorrowOrigins D Δ Γ target
  /-- The cyclic pair transports both ways. `Subtype-CyclicMutableLoan` fixes
      the base future type `τ_f`, so the cyclic loan half carries no subtyping
      data and only the *position* of the read has to be tracked, through
      `branches`. A cyclic mutable *borrow* keeps its loan identifier and is
      tracked through `borrowTrace`, but its retained value may itself have been
      transformed — a reorganization write can reach inside a cyclic mutable
      borrow — so it is only related by `Value.RetainedTransform`. -/
  cyclicLinks :
    Value.CyclicLinksR (Value.RetainedTransform D Δ Γ) source target
  sharedLoanUnique :
    source.SharedLoanUnique → target.SharedLoanUnique
  borrowEdgeOrigin :
    source.MutBorrowUnique →
    ∀ {ℓ ℓ' : LoanId},
      target.BorrowEdge ℓ ℓ' →
      source.BorrowEdge ℓ ℓ'
private theorem Value.EndTransform.compatType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    {τ : BC.Value} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    CompatType.wellFormed_target hD h.sourceWf hcompat
  obtain ⟨σ, hto, hcompat⟩ := hcompat
  have hshape :
      target.toBC.shape = τ.shape :=
    (h.subtypeBack.toCompat hD h.targetWf.toBC).toShape.trans
      ((congrArg BC.Value.shape hto.toBC_eq).trans
        hcompat.toShape)
  exact ⟨target.toBC, ToBC.total (v := target) (by
        have h' := Value.WellFormed.consIndexed _ h.targetWf; exact h'),
    BC.Compat.ofShape h.targetWf.toBC hwfτ hshape⟩

/-- An end-transform preserves BC typing: `subtypeBack` gives
    `target.toBC ≤ source.toBC`, and BC subtyping is transitive. -/
private theorem Value.EndTransform.hasType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    {τ : BC.Value} (htype : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  obtain ⟨σ, hto, hsub⟩ := htype
  refine ⟨target.toBC, ToBC.total (v := target)
    (Value.WellFormed.consIndexed _ h.targetWf), ?_⟩
  exact BC.Subtype.trans h.subtypeBack (hto.toBC_eq ▸ hsub)

/-- The retained-value relation carried by `Value.EndTransform.cyclicLinks` is
    weaker than `Value.EndTransform` itself. -/
theorem Value.EndTransform.toRetainedTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ ∅ Λ source target) :
    Value.RetainedTransform D Δ Γ source target where
  placeEval := h.placeEval
  hasType := h.hasType

theorem Subtype.toEndTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool} {source target : Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf : source.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ source target)
    (hback : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC) :
    Value.EndTransform D Δ Γ Α Λ source target := by
  refine {
    sourceWf := hsourceWf.to_allowDead
    targetWf := hsourceWf.subtype hD hsub
    subtypeBack := hback
    sharedView := fun hΓΔ hview =>
      hview.subtype_of_le hD hΓΔ (BC.Ctx.Le.refl Γ) hΓΔ
        hsourceWf hsub
    placeEval := fun hpe hcap => by
      obtain ⟨out', π', hpe', hsteps⟩ :=
        hsub.placeEval_sameEnv hpe hcap _
      exact ⟨out', π', hpe', fun hwf =>
        ⟨hsteps.wellFormed hD ⟨_, hwf⟩,
          fun hview => hsteps.sharedSubtype hD ⟨_, hwf⟩ hview⟩⟩
    mutLoanTargets := hsub.mutLoanTargets hD hsourceWf
    mutLoanOrigins := hsub.mutLoanOrigins hD hsourceWf
    mutBorrowTargets := ?_
    mutBorrowOrigins := hsub.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hsub.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hsub.sharedBorrowOrigins hD hsourceWf
    cyclicLinks := hsub.cyclicLinks.toR (fun _ => .refl)
    sharedLoanUnique := fun huniq =>
      hsub.sharedLoanUnique_of_retarget huniq
    borrowEdgeOrigin := ?_
  }
  · constructor
    intro Q ℓ α₀ α τ_p v_c hread
    obtain ⟨Q', β, τ'_p, v'_c, htarget,
        htrace, hle, hpromise, hsteps⟩ :=
      (hsub.mutBorrowTargets hD hsourceWf).read hread
    exact ⟨Q', β, τ'_p, v'_c, htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q vis ℓ α v_inner hread husable
    obtain ⟨Q', vis', β, v'_inner, htarget,
        hbranches, hle, hsteps⟩ :=
      (hsub.sharedLoanTargets hΓ).read hread husable
    exact ⟨Q', vis', β, v'_inner, htarget,
      hbranches, hle,
      fun hview => hsteps.sharedSubtype hD
        (hsourceWf.read
          (hread.append
            (.shrLoan rfl rfl (.base rfl rfl))))
        hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hsteps'⟩ :=
          hsteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hsteps'.wellFormed hD ⟨_, hwf⟩,
            fun hview =>
              hsteps'.sharedSubtype hD ⟨_, hwf⟩ hview⟩⟩⟩
  · intro huniq ℓ ℓ' hedge
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p current
        α'₀ α' τ'_f τs' houter hinner =>
        obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, γ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k δ₀ δ'₀ δ δ' ρ_p ρ'_p
              w w' hread hread'
          obtain ⟨S₀, ε₀, ε, θ_p, u, hsource₀,
              htrace₀⟩ :=
            hsub.mutBorrowOrigin hread
          obtain ⟨S₁, ε'₀, ε', θ'_p, u', hsource₁,
              htrace₁⟩ :=
            hsub.mutBorrowOrigin hread'
          have hsourceEq := huniq hsource₀ hsource₁
          have hbranches :
              PathElems.branches S =
                PathElems.branches S' :=
            PathElems.branches_eq_of_borrowTrace_eq
              (htrace₀.symm.trans
                ((congrArg PathElems.borrowTrace
                  hsourceEq.symm).trans htrace₁))
          have hcomparable :=
            hread.comparable_of_branches_comparable hread'
              (Or.inl (by rw [hbranches]))
          exact Read.mutBorrow_paths_eq_of_comparable_trace
            hread hread' hcomparable
            (htrace₁.symm.trans
              ((congrArg PathElems.borrowTrace
                hsourceEq).trans htrace₀))
        have htargetPath := htargetUnique htarget houter
        subst Q
        have htargetValue := Read.det htarget houter
        injection htargetValue
        subst_vars
        obtain ⟨Α_c, hwfCurrent⟩ := hsourceWf.read hsource
        obtain ⟨R₀, vis₀, δ₀, δ, θ_f, θs, hinner₀⟩ :=
          hsteps.mutLoanOrigin hD ⟨_, hwfCurrent.2.2.1⟩ hinner
        exact .mutLoan hsource hinner₀
    | @mutBorrow Q R α₀ β₀ α β τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, δ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k ε₀ ε'₀ ε ε' ρ_p ρ'_p
              w w' hread hread'
          obtain ⟨S₀, ζ₀, ζ, θ_p, u, hsource₀,
              htrace₀⟩ :=
            hsub.mutBorrowOrigin hread
          obtain ⟨S₁, ζ'₀, ζ', θ'_p, u', hsource₁,
              htrace₁⟩ :=
            hsub.mutBorrowOrigin hread'
          have hsourceEq := huniq hsource₀ hsource₁
          have htraceEq :
              PathElems.borrowTrace S' =
                PathElems.borrowTrace S :=
            htrace₁.symm.trans
              ((congrArg PathElems.borrowTrace
                hsourceEq).trans htrace₀)
          have hbranches :=
            PathElems.branches_eq_of_borrowTrace_eq htraceEq
          have hcomparable :=
            hread.comparable_of_branches_comparable hread'
              (Or.inl (by rw [hbranches]))
          exact Read.mutBorrow_paths_eq_of_comparable_trace
            hread hread' hcomparable htraceEq
        have htargetPath := htargetUnique htarget houter
        subst Q
        have htargetValue := Read.det htarget houter
        injection htargetValue
        subst_vars
        obtain ⟨R₀, δ₀, δ, θ_p, u, hinner₀⟩ :=
          hsteps.mutBorrowOrigin hinner
        exact .mutBorrow hsource hinner₀

private theorem Value.EndTransform.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool} {source target : Value}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed)
    (hΓ : LftCtxWellFormed Γ)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hsourceLoans : source.loanSet ⊆ Λ)
    (hdead : BC.LftDead Γ (some α))
    (hsequence :
      subtypedValSequence D Δ Γ Α Λ source (τ_f :: τs) target)
    (hto : ToBC target (latestFuture τ_f τs))
    (hβ : BC.LftLe Γ β (some α)) :
    Value.EndTransform D Δ Γ Α Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  have hexpose :
      Subtype D Δ Γ Α Λ
        (.virtualMutLoan α₀ α source τ_f τs) target :=
    Subtype.virtualMutLoanDeadLeftRule rfl hdead hsequence
  have hwrap :
      Subtype D Δ Γ Α Λ target (.fakeMutLoan β target) :=
    .fakeMutLoanRight rfl rfl (.refl rfl)
  have hsourceLoans' :
      (Value.virtualMutLoan α₀ α source τ_f τs).loanSet ⊆ Λ := by
    simpa [Value.loanSet, Value.loans] using hsourceLoans
  have hsub :
      Subtype D Δ Γ Α Λ
        (.virtualMutLoan α₀ α source τ_f τs)
        (.fakeMutLoan β target) :=
    Subtype.trans hexpose hwrap
      (Finset.union_subset Finset.Subset.rfl hsourceLoans')
  have hback :
      BC.Subtype D Δ.toBC Γ Α
        (Value.fakeMutLoan β target).toBC
        (Value.virtualMutLoan α₀ α source τ_f τs).toBC := by
    simp only [Value.toBC]
    rw [hto.toBC_eq]
    exact .mutLoan rfl rfl hβ (.refl rfl)
  exact hsub.toEndTransform hD hΓ hsourceWf hback

private theorem Read.deadMutBorrow_inner
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {v : Value} {Q : PathElems} {r : Value}
    (hread : Read (.deadMutBorrow α τ_p τ_c (some v)) Q r)
    (hroot : r ≠ .deadMutBorrow α τ_p τ_c (some v)) :
    ∃ R, Q = .bot :: R ∧ Read v R r := by
  cases Q with
  | nil =>
      have heq := Read.det hread (.base rfl rfl)
      exact (hroot heq).elim
  | cons e R =>
      obtain ⟨child, hchild, hinner⟩ :=
        Read.cons_iff.mp hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot =>
          simp only [Value.childAt,
            Option.some.injEq] at hchild
          subst child
          exact ⟨R, rfl, hinner⟩
      | cycle => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild

private theorem Value.EndTransform.deadMutBorrow_sharedView {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value) :
    ∀ {Γ' : BC.LftCtx} {τ : BC.Value},
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVT D Δ Γ'
        (.deadMutBorrow α τ_p τ_c (some source)) τ →
      SharedSubtypeVT D Δ Γ'
        (.deadMutBorrow α τ_p τ_c (some target)) τ := by
  intro Γ' τ hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D
        (.deadMutBorrow α τ_p τ_c (some source)) σ →
      CompatType D
        (.deadMutBorrow α τ_p τ_c (some target)) σ := by
    intro σ hsourceCompat
    obtain ⟨σ_v, hto, hc⟩ := hsourceCompat
    have hc' :
        BC.Compat D
          (Value.deadMutBorrow α τ_p τ_c
            (some source)).toBC σ := by
      rw [hto.toBC_eq]
      exact hc
    exact ⟨_, ToBC.total (v := _) (by
        trivial), by
      simpa [Value.toBC] using hc'⟩
  cases hview with
  | var hv hτ hcontains => cases hv
  | cyclicMutBorrow hv hτ hle hp hc => cases hv
  | cyclicMutLoan hv hmem hshared => cases hv
  | deadMutBorrow hv hτ hle hpromise hcurrent =>
      injection hv
      subst_vars
      exact .deadMutBorrow rfl rfl hle hpromise hcurrent
  | deadMutBorrowSkip hv hinner =>
      rename_i α' τ'_p τ'_c source'
      injection hv with hα hτp hτc hsome
      injection hsome with hsource
      subst α'
      subst τ'_p
      subst τ'_c
      subst source'
      exact .deadMutBorrowSkip rfl
        (h.sharedView hΓΓ' hinner)
  | bot hτ hcompat =>
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner =>
      exact .mutLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c
          (BC.Ctx.Le.trans hΓΓ'
            (BC.Ctx.Le.kill_self Γ' _))
          hinner)
  | shrLoanRight hτ hinner =>
      exact .shrLoanRight hτ
        (h.deadMutBorrow_sharedView α τ_p τ_c
          hΓΓ' hinner)
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ hdead
        (hcompatTarget hcompat)
  | lit hv hτ => cases hv
  | tuple hv hτ hlen hcomponents => cases hv
  | mutBorrow hv hτ hle hp hinner => cases hv
  | shrBorrow hv hτ hle hshared => cases hv
  | mutLoan hv hle hmem hshared => cases hv
  | virtualMutLoan hv hle hmem hshared => cases hv
  | fakeMutLoan hv hτ hle hinner => cases hv
  | virtualMutLoanSkip hv hinner => cases hv
  | fakeMutLoanSkip hv hinner => cases hv
  | shrLoan hv hτ hinner => cases hv
  | box hv hτ hinner => cases hv
  | botBot hv hτ hc => cases hv
  | botEnter hv hinner => cases hv
  | shrLoanLeft hv hinner => cases hv
  | deadShrBorrow hv hτ hle hshared => cases hv
  | deadShrBorrowSkip hv hinner => cases hv
  | adt hv hτ hshared => cases hv
  | cons hv hτ hshared hlen hfields => cases hv
termination_by Γ' τ _ _ => sizeOf τ
theorem Value.EndTransform.deadMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (hsourceWf :
      (Value.deadMutBorrow α τ_p τ_c
        (some source)).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.deadMutBorrow α τ_p τ_c
        (some target)).WellFormed D Δ Γ Α true) :
    Value.EndTransform D Δ Γ Α Λ
      (.deadMutBorrow α τ_p τ_c (some source))
      (.deadMutBorrow α τ_p τ_c (some target)) := by
  refine {
    sourceWf := hsourceWf
    targetWf := htargetWf
    subtypeBack := .refl (by simp [Value.toBC])
    sharedView := ?_
    placeEval := ?_
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap
      (e := PathElem.bot)
      (by intro e' u hc; cases e' <;> simp_all [Value.childAt])
      (by intro e' u hc; cases e' <;> simp_all [Value.childAt])
      rfl rfl trivial trivial h.cyclicLinks
    sharedLoanUnique := ?_
    borrowEdgeOrigin := ?_
  }
  · exact h.deadMutBorrow_sharedView α τ_p τ_c
  · intro Ω π π_out P capa out hpe hcap
    cases hpe with
    | base hP hout =>
        subst out
        exact ⟨.deadMutBorrow α τ_p τ_c (some target),
          π, .base hP rfl,
          fun hwf => ⟨⟨_, htargetWf⟩,
            fun hview =>
              h.deadMutBorrow_sharedView α τ_p τ_c
                  (BC.Ctx.Le.refl Γ) hview⟩⟩
    | enterDeadMutBorrow hv hallow hinner =>
        rename_i α' τ'_p τ'_c source'
        injection hv with hα hτp hτc hsome
        injection hsome with hsource
        subst α'
        subst τ'_p
        subst τ'_c
        subst source'
        obtain ⟨out', π', hinner', hview⟩ :=
          h.placeEval hinner hcap
        exact ⟨out', π',
          .enterDeadMutBorrow rfl hallow hinner',
          hview⟩
    | derefBox hv hP hinner => cases hv
    | derefMutBorrow hv hP hallow hinner => cases hv
    | derefMutBorrowDerefCapa hv hP hk hle hinner =>
        cases hv
    | derefShrBorrow hv hloan hPk hallow hinner => cases hv
    | cyclicMutLoan hv hborrow hinner => cases hv
    | enterDeadShrBorrow hv hallow hinner => cases hv
    | enterSharedLoan hv hk hinner => cases hv
    | enterVirtualMutLoan hv hallow hinner => cases hv
    | enterFakeMutLoan hv hinner => cases hv
    | enterVirtualBottom hv hinner => cases hv
    | fieldTuple hv hlookup hP hinner => cases hv
    | fieldAdt hv hlookup hP hinner => cases hv
  · constructor
    intro Q vis ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', vis', γ, σs', htarget, hbranches,
        hle, hsub⟩ :=
      h.mutLoanTargets.read hinner
    exact ⟨.bot :: R', vis', γ, σs',
      .deadMutBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q vis ℓ β₀ β σ_f σs hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, vis₀, γ, σs₀, hsource, hbranches,
        hle, hsub⟩ :=
      h.mutLoanOrigins.read hinner
    exact ⟨.bot :: R₀, vis₀, γ, σs₀,
      .deadMutBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', γ, σ'_p, current', htarget,
        htrace, hle, hpromise⟩ :=
      h.mutBorrowTargets.read hinner
    exact ⟨.bot :: R', γ, σ'_p, current',
      .deadMutBorrow rfl rfl htarget,
      by simpa using htrace, hle, hpromise⟩
  · constructor
    intro Q ℓ β₀ β σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, γ₀, γ, σ'_p, current',
        hsource, htrace⟩ :=
      h.mutBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ₀, γ, σ'_p, current',
      .deadMutBorrow rfl rfl hsource,
      by simpa using htrace⟩
  · constructor
    intro Q vis ℓ β inner hread husable
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', vis', γ, inner', htarget, hbranches,
        hle, hview, hplace⟩ :=
      h.sharedLoanTargets.read hinner husable
    exact ⟨.bot :: R', vis', γ, inner',
      .deadMutBorrow rfl rfl htarget,
      by simpa using hbranches, hle, hview, hplace⟩
  · constructor
    intro Q vis ℓ β inner hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    rcases h.sharedLoanOriginsOrFresh.read hinner with
      ⟨R₀, vis₀, γ, sourceInner, hsource, hbranches⟩ | hfresh
    · exact Or.inl ⟨.bot :: R₀, vis₀, γ, sourceInner,
        .deadMutBorrow rfl rfl hsource,
        by simpa using hbranches⟩
    · exact Or.inr hfresh
  · constructor
    intro Q ℓ P β₀ τ₀ β τ hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R₀, γ, σ, hsource, hbranches,
        hle, hsub⟩ :=
      h.sharedBorrowOrigins.read hinner
    exact ⟨.bot :: R₀, γ, σ,
      .deadMutBorrow rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩
  · intro huniq Q Q' visQ visQ' ℓ β β' inner inner'
      hread hread'
    obtain ⟨R, rfl, hinner⟩ :=
      hread.deadMutBorrow_inner (by simp)
    obtain ⟨R', rfl, hinner'⟩ :=
      hread'.deadMutBorrow_inner (by simp)
    have hsourceInnerUnique : source.SharedLoanUnique := by
      intro S S' visS visS' k γ γ' v v' hs hs'
      have hsourceEq :=
        huniq
          (.deadMutBorrow rfl rfl hs)
          (.deadMutBorrow rfl rfl hs')
      injection hsourceEq
    have htargetUnique : target.SharedLoanUnique :=
      h.sharedLoanUnique hsourceInnerUnique
    exact congrArg (fun S => .bot :: S)
      (htargetUnique hinner hinner')
  · intro huniq ℓ ℓ' hedge
    have hsourceUnique : source.MutBorrowUnique := by
      intro Q Q' k α₀ α'₀ α' α''
          σ_p σ'_p current current' hread hread'
      have hpath :=
        huniq
          (.deadMutBorrow rfl rfl hread)
          (.deadMutBorrow rfl rfl hread')
      injection hpath
    cases hedge with
    | @mutLoan Q R vis α₀ α' τ'_p current
        β₀ β τ_f τs houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadMutBorrow_inner (by simp)
        have hedgeInner :
            target.BorrowEdge ℓ ℓ' :=
          .mutLoan houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner
            hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
    | @mutBorrow Q R α₀ β₀ α' β τ'_p σ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, rfl, houterInner⟩ :=
          houter.deadMutBorrow_inner (by simp)
        have hedgeInner :
            target.BorrowEdge ℓ ℓ' :=
          .mutBorrow houterInner hinner
        cases h.borrowEdgeOrigin hsourceUnique hedgeInner with
        | @mutLoan S T vis_s γ₀ γ σ_p sourceCurrent
            δ₀ δ σ_f σs hsourceOuter hsourceInner =>
            exact .mutLoan
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner
        | @mutBorrow S T γ₀ δ₀ γ δ σ_p θ_p
            sourceCurrent sourceInner
            hsourceOuter hsourceInner =>
            exact .mutBorrow
              (.deadMutBorrow rfl rfl hsourceOuter)
              hsourceInner

structure Env.RootEndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (pos : Nat) (binder : TypedBinder)
    (source target : Value) : Prop where
  get : Ω.bindings[pos]? = some (binder, source)
  output : Ω' = Ω.update pos target
  /-- A binding sits at the top level of the environment, so its enclosing
      shared-loan index is `∅` (`Env.WellFormed.bindingsWf`). -/
  transform :
    Value.EndTransform D Δ Γ ∅ Ω.loanSet source target

theorem Env.RootEndTransform.sourceLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω.lookup pos = some source := by
  unfold Env.lookup
  rw [h.get]
  rfl

private theorem Env.RootEndTransform.targetLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω'.lookup pos = some target := by
  rw [h.output]
  exact Env.lookup_update_self h.sourceLookup

private theorem Env.RootEndTransform.lookup_ne {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed pos : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hne : pos ≠ changed) :
    Ω'.lookup pos = Ω.lookup pos := by
  rw [h.output]
  exact Env.lookup_update_ne hne.symm

private theorem Env.RootEndTransform.mutLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Lifetime) (τs' : List BC.Value),
      EnvRead Ω' π' (.mutLoan vis' ℓ α₀ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', vis', β, τs', htarget, hbranches,
            hle, hsub⟩ :=
          h.transform.mutLoanTargets.read hinner
        exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
          .base h.targetLookup htarget, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, vis, α, τs,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, ∅, .refl rfl⟩

private theorem Env.RootEndTransform.mutLoanOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Value} {τs' : List BC.Value}
    (hread : EnvRead Ω' π (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : Path) (vis : Bool) (α : Lifetime) (τs : List BC.Value),
      EnvRead Ω π₀ (.mutLoan vis ℓ α₀ α τ_f τs) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ (some α) (some β) ∧
      ∃ Α : BC.LftSet,
        BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs)
          (latestFuture τ_f τs') := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, vis, α, τs, hsource, hbranches,
            hle, hsub⟩ :=
          h.transform.mutLoanOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, vis, α, τs,
          .base h.sourceLookup hsource, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, vis', β, τs',
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, ∅, .refl rfl⟩

private theorem Env.RootEndTransform.mutBorrowTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π' : Path) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe Γ α β ∧ BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β, τ'_p, v'_c, htarget,
            htrace, hle, hpromise⟩ :=
          h.transform.mutBorrowTargets.read hinner
        exact ⟨⟨π.pos, Q'⟩, β, τ'_p, v'_c,
          .base h.targetLookup htarget, rfl,
          htrace,
          PathElems.branches_eq_of_borrowTrace_eq htrace,
          hle, hpromise⟩
      · exact ⟨π, α, τ_p, v_c,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, rfl, .refl rfl, .refl rfl⟩

private theorem Env.RootEndTransform.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ_p w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, β₀, β, σ_p, w_c, hsource,
            htrace⟩ :=
          h.transform.mutBorrowOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, β₀, β, σ_p, w_c,
          .base h.sourceLookup hsource, rfl,
          htrace,
          PathElems.branches_eq_of_borrowTrace_eq htrace⟩
      · exact ⟨π, α₀, α, τ_p, v_c,
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, rfl⟩

theorem Env.RootEndTransform.sharedLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω π (.shrLoan vis ℓ α v_inner))
    (husable : UsableSharedLifetime Γ α) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      EnvRead Ω' π' (.shrLoan vis' ℓ β v'_inner) ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ α β ∧
      (∀ {τ : BC.Value},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω'' : Env} {ρ ρ_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω'' ρ v_inner P capa out ρ_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' ρ',
          PlaceEval Γ Ω'' ρ v'_inner P capa out' ρ' ∧
          (∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true →
            (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
            ∀ {τ : BC.Value},
              SharedSubtypeVT D Δ Γ out τ →
              SharedSubtypeVT D Δ Γ out' τ)) := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', vis', β, v'_inner, htarget, hbranches,
            hle, hview, hplace⟩ :=
          h.transform.sharedLoanTargets.read hinner husable
        exact ⟨⟨π.pos, Q'⟩, vis', β, v'_inner,
          .base h.targetLookup htarget, rfl,
          hbranches, hle, hview, hplace⟩
      · exact ⟨π, vis, α, v_inner,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            fun hwf => ⟨⟨_, hwf⟩, fun hview => hview⟩⟩⟩

theorem Env.RootEndTransform.sharedBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ P α₀ τ₀ β τ')) :
    ∃ (π₀ : Path) (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π₀ (.shrBorrow ℓ P α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ β α ∧
      BC.SharedSubtype D Δ.toBC Γ τ τ' := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, α, τ, hsource, hbranches,
            hle, hsub⟩ :=
          h.transform.sharedBorrowOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, α, τ,
          .base h.sourceLookup hsource, rfl,
          hbranches, hle, hsub⟩
      · exact ⟨π, β, τ',
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl, .refl rfl, .refl rfl⟩

private theorem Env.RootEndTransform.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v_inner : Value}
    (hread : EnvRead Ω' π (.shrLoan vis ℓ α v_inner)) :
    (∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (w_inner : Value),
      EnvRead Ω π₀ (.shrLoan vis₀ ℓ β w_inner) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs) ∨
    ℓ ∉ Ω.loanSet := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        rcases h.transform.sharedLoanOriginsOrFresh.read hinner with
          ⟨Q₀, vis₀, β, w_inner, hsource, hbranches⟩ | hfresh
        · exact Or.inl ⟨⟨π.pos, Q₀⟩, vis₀, β, w_inner,
            .base h.sourceLookup hsource, rfl, hbranches⟩
        · exact Or.inr hfresh
      · exact Or.inl ⟨π, vis, α, v_inner,
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl⟩

private theorem Env.RootEndTransform.sourceRootSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    source.SharedLoanUnique := by
  intro Q Q' vis vis' ℓ α α' inner inner' hread hread'
  have hreadEnv : EnvRead Ω ⟨changed, Q⟩
      (.shrLoan vis ℓ α inner) :=
    .base h.sourceLookup hread
  have hreadEnv' : EnvRead Ω ⟨changed, Q'⟩
      (.shrLoan vis' ℓ α' inner') :=
    .base h.sourceLookup hread'
  have hpath :=
    hwf.slUnique hreadEnv hreadEnv'
  injection hpath

private theorem Env.RootEndTransform.targetRootSharedLoanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    target.SharedLoanUnique :=
  h.transform.sharedLoanUnique
    (h.sourceRootSharedLoanUnique hwf)

private theorem Env.RootEndTransform.slUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) →
      EnvRead Ω' π' (.shrLoan vis' ℓ α' v') →
      π' = π := by
  intro π π' vis vis' ℓ α α' v v' hread hread'
  cases hread with
  | @base root hlook hinner =>
      cases hread' with
      | @base root' hlook' hinner' =>
          by_cases hpos : π.pos = changed
          · cases hpos
            have hroot : root = target :=
              Option.some.inj
                (hlook.symm.trans h.targetLookup)
            subst root
            by_cases hpos' : π'.pos = π.pos
            · have htargetLook :
                  Ω'.lookup π'.pos = some target := by
                rw [hpos']
                exact h.targetLookup
              have hroot' : root' = target :=
                Option.some.inj
                  (hlook'.symm.trans htargetLook)
              subst root'
              have hprojs :=
                h.targetRootSharedLoanUnique hwf
                  hinner hinner'
              cases π
              cases π'
              simp only [Path.mk.injEq]
              exact ⟨hpos', hprojs⟩
            · rcases h.transform.sharedLoanOriginsOrFresh.read
                  hinner with
                ⟨Q₀, vis₀, β, w, hsource, hbranches⟩ | hfresh
              · have houtside : EnvRead Ω π'
                    (.shrLoan vis' ℓ α' v') :=
                  .base (by
                    rw [← h.lookup_ne hpos']
                    exact hlook')
                    hinner'
                have hsourcePath :=
                  hwf.slUnique
                    (EnvRead.base
                      (π := ⟨π.pos, Q₀⟩)
                      h.sourceLookup hsource)
                    houtside
                have hposEq :=
                  congrArg Path.pos hsourcePath
                exact (hpos' hposEq).elim
              · have hmem : ℓ ∈ Ω.loanSet :=
                  (EnvRead.base (by
                    rw [← h.lookup_ne hpos']
                    exact hlook') hinner').loanSet_subset
                    (by simp [Value.loanSet, Value.loans])
                exact (hfresh hmem).elim
          · by_cases hpos' : π'.pos = changed
            · cases hpos'
              have hroot' : root' = target :=
                Option.some.inj
                  (hlook'.symm.trans h.targetLookup)
              subst root'
              rcases h.transform.sharedLoanOriginsOrFresh.read
                    hinner' with
                  ⟨Q₀, vis₀, β, w, hsource, hbranches⟩ | hfresh
              · have houtside : EnvRead Ω π
                    (.shrLoan vis ℓ α v) :=
                  .base (by
                    rw [← h.lookup_ne hpos]
                    exact hlook)
                    hinner
                have hsourcePath :=
                  hwf.slUnique houtside
                    (EnvRead.base
                      (π := ⟨π'.pos, Q₀⟩)
                      h.sourceLookup hsource)
                have hposEq :=
                  congrArg Path.pos hsourcePath
                exact (hpos hposEq.symm).elim
              · have hmem : ℓ ∈ Ω.loanSet :=
                  (EnvRead.base (by
                    rw [← h.lookup_ne hpos]
                    exact hlook) hinner).loanSet_subset
                    (by simp [Value.loanSet, Value.loans])
                exact (hfresh hmem).elim
            · have hreadSource : EnvRead Ω π
                  (.shrLoan vis ℓ α v) :=
                .base (by
                  rw [← h.lookup_ne hpos]
                  exact hlook)
                  hinner
              have hreadSource' : EnvRead Ω π'
                  (.shrLoan vis' ℓ α' v') :=
                .base (by
                  rw [← h.lookup_ne hpos']
                  exact hlook')
                  hinner'
              exact hwf.slUnique hreadSource hreadSource'

private theorem Env.RootEndTransform.mlUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Value}
      {τs τs' : List BC.Value},
      EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs) →
      EnvRead Ω' π' (.mutLoan vis' ℓ α'₀ α' τ'_f τs') →
      π' = π := by
  intro π π' vis vis' ℓ α₀ α α'₀ α' τ_f τ'_f τs τs'
    hread hread'
  obtain ⟨π₀, vis₀, β, σs, hsource, hpos,
      hbranches, hle, hsub⟩ :=
    h.mutLoanOrigin hread
  obtain ⟨π₁, vis₁, β', σs', hsource', hpos',
      hbranches', hle', hsub'⟩ :=
    h.mutLoanOrigin hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mlUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg Path.pos hsourceEq |>.symm
  have htargetBranches :
      PathElems.branches π.projs =
        PathElems.branches π'.projs := by
    rw [← hbranches, ← hbranches']
    exact congrArg
      (fun path => PathElems.branches path.projs)
      hsourceEq |>.symm
  exact EnvRead.mutLoan_paths_eq_of_branches
    hread hread' htargetPos htargetBranches

private theorem Env.RootEndTransform.mbUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v) →
      EnvRead Ω' π' (.mutBorrow ℓ α'₀ α' τ'_p v') →
      π' = π := by
  intro π π' ℓ α₀ α'₀ α α' τ_p τ'_p v v'
    hread hread'
  obtain ⟨π₀, β₀, β, σ_p, w, hsource, hpos,
      htrace, hbranches⟩ :=
    h.mutBorrowOrigin hread
  obtain ⟨π₁, β'₀, β', σ'_p, w', hsource', hpos',
      htrace', hbranches'⟩ :=
    h.mutBorrowOrigin hread'
  have hsourceEq : π₁ = π₀ :=
    hwf.mbUnique hsource hsource'
  have htargetPos : π.pos = π'.pos := by
    rw [← hpos, ← hpos']
    exact congrArg Path.pos hsourceEq |>.symm
  have htargetTrace :
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs := by
    calc
      PathElems.borrowTrace π'.projs =
          PathElems.borrowTrace π₁.projs := htrace'.symm
      _ = PathElems.borrowTrace π₀.projs :=
        congrArg
          (fun path => PathElems.borrowTrace path.projs)
          hsourceEq
      _ = PathElems.borrowTrace π.projs := htrace
  exact EnvRead.mutBorrow_paths_eq_of_trace
    hread hread' htargetPos htargetTrace

theorem Env.RootEndTransform.mlToMb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId}
      {α_l₀ α_l' : Lifetime} {τ_f : BC.Value}
      {τs' : List BC.Value},
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') →
      ∃ (π_b' : Path) (α_b₀ : Lifetime)
        (α_b' : Option Lifetime) (τ_p' : BC.Value)
        (v_c' : Value),
        EnvRead Ω' π_b'
          (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_l' vis' ℓ α_l₀ α_l' τ_f τs' hloan'
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanOrigin hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p, v_c,
      hborrow, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, htraceBorrow,
      hbranchesBorrow, hleBorrow, hpromise⟩ :=
    h.mutBorrowTarget hborrow
  exact ⟨π_b', α_b₀, α_b', τ_p', v_c', hborrow',
    hrelated.1,
    BC.Subtype.trans
      hpromise hrelated.2⟩

theorem Env.RootEndTransform.mbToMl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α_b₀ : Lifetime} {α_b' : Option Lifetime}
      {τ_p' : BC.Value} {v_c' : Value},
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p' v_c') →
      ∃ (π_l' : Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l'
          (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_b' ℓ α_b₀ α_b' τ_p' v_c' hborrow'
  obtain ⟨π_b, β₀, β, σ_p, w_c, hborrow,
      hposBorrow, htraceBorrow, hbranchesBorrow⟩ :=
    h.mutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrelated⟩ :=
    hwf.mbToMl hborrow
  obtain ⟨π_b'', β', σ'_p, w'_c, hborrow'',
      hposBorrow', htraceBorrow', hbranchesBorrow',
      hleBorrow, hpromise⟩ :=
    h.mutBorrowTarget hborrow
  have hborrowEq : π_b' = π_b'' :=
    h.mbUnique hwf hborrow'' hborrow'
  subst π_b''
  have hborrowValue := EnvRead.det hborrow'' hborrow'
  injection hborrowValue
  subst_vars
  obtain ⟨π_l', vis', α_l', τs', hloan',
      hposLoan, hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanTarget hloan
  exact ⟨π_l', vis', α_l₀, α_l', τ_f, τs', hloan',
    hrelated.1,
    BC.Subtype.trans
      hpromise hrelated.2⟩


/-! ### The cyclic pair under a root end-transform

The four transports below are the exact twins of `mutLoanTarget`/`mutLoanOrigin`
and `mutBorrowTarget`/`mutBorrowOrigin`, obtained from the single
`Value.EndTransform.cyclicLinks` field. For the cyclic *loan* half nothing but
the position of the read has to be tracked, through `branches`:
`Subtype-CyclicMutableLoan` fixes the base future type. For the cyclic *borrow*
half the position is tracked through `borrowTrace`, but the retained value is
not fixed — a reorganization write may reach inside a cyclic mutable borrow — so
the two retained values are additionally related by
`Value.RetainedTransform`. -/

private theorem Env.RootEndTransform.cyclicMutLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Value),
      EnvRead Ω' π' (.cyclicMutLoan vis' ℓ β τ_f τs') ∧
      π'.pos = π.pos ∧
      PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', vis', β, τs', htarget, hbranches⟩ :=
          h.transform.cyclicLinks.loanTarget hinner
        exact ⟨⟨π.pos, Q'⟩, vis', β, τs',
          .base h.targetLookup htarget, rfl, hbranches⟩
      · exact ⟨π, vis, α, τs,
          .base (by rw [h.lookup_ne hpos]; exact hlook) hinner,
          rfl, rfl⟩

private theorem Env.RootEndTransform.cyclicMutLoanOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω' π (.cyclicMutLoan vis ℓ α τ_f τs)) :
    ∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Value),
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ β τ_f τs₀) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, vis₀, β, τs₀, hsource, hbranches⟩ :=
          h.transform.cyclicLinks.loanOrigin hinner
        exact ⟨⟨π.pos, Q₀⟩, vis₀, β, τs₀,
          .base h.sourceLookup hsource, rfl, hbranches⟩
      · exact ⟨π, vis, α, τs,
          .base (by rw [← h.lookup_ne hpos]; exact hlook) hinner,
          rfl, rfl⟩

theorem Env.RootEndTransform.cyclicMutBorrowTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ α τ_p τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p τ'_c : BC.Value)
      (v'_c : Value),
      EnvRead Ω' π' (.cyclicMutBorrow ℓ β τ'_p τ'_c v'_c) ∧
      Value.RetainedTransform D Δ Γ v_c v'_c ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β, τ'_p, τ'_c, v'_c, htarget, hrel, htrace⟩ :=
          h.transform.cyclicLinks.borrowTarget hinner
        exact ⟨⟨π.pos, Q'⟩, β, τ'_p, τ'_c, v'_c,
          .base h.targetLookup htarget, hrel, rfl, htrace⟩
      · exact ⟨π, α, τ_p, τ_c, v_c,
          .base (by rw [h.lookup_ne hpos]; exact hlook) hinner,
          .refl, rfl, rfl⟩

private theorem Env.RootEndTransform.cyclicMutBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.cyclicMutBorrow ℓ α τ_p τ_c v_c)) :
    ∃ (π₀ : Path) (β : Option Lifetime) (τ₀_p τ₀_c : BC.Value)
      (v₀_c : Value),
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ β τ₀_p τ₀_c v₀_c) ∧
      Value.RetainedTransform D Δ Γ v₀_c v_c ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs =
        PathElems.borrowTrace π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, β, τ₀_p, τ₀_c, v₀_c, hsource, hrel, htrace⟩ :=
          h.transform.cyclicLinks.borrowOrigin hinner
        exact ⟨⟨π.pos, Q₀⟩, β, τ₀_p, τ₀_c, v₀_c,
          .base h.sourceLookup hsource, hrel, rfl, htrace⟩
      · exact ⟨π, α, τ_p, τ_c, v_c,
          .base (by rw [← h.lookup_ne hpos]; exact hlook) hinner,
          .refl, rfl, rfl⟩

theorem Env.RootEndTransform.cmlToCmb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId}
      {α' : Option Lifetime} {τ_f : BC.Value} {τs' : List BC.Value},
      EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ α' τ_f τs') →
      ∃ (π_b' : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value)
        (v_c : Value),
        EnvRead Ω' π_b' (.cyclicMutBorrow ℓ β τ_p τ_c v_c) ∧
        HasType D Δ Γ ∅ v_c τ_f := by
  intro π_l' vis' ℓ α' τ_f τs' hloan'
  obtain ⟨π_l, vis, α, τs, hloan, _, _⟩ := h.cyclicMutLoanOrigin hloan'
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmb hloan
  obtain ⟨π_b', β', τ'_p, τ'_c, v'_c, hborrow', hrel, _, _⟩ :=
    h.cyclicMutBorrowTarget hborrow
  exact ⟨π_b', β', τ'_p, τ'_c, v'_c, hborrow', hrel.hasType htype⟩

theorem Env.RootEndTransform.cmbToCml {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_b' : Path} {ℓ : LoanId} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {v_c : Value},
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ β τ_p τ_c v_c) →
      ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ α' τ_f τs') ∧
        HasType D Δ Γ ∅ v_c τ_f := by
  intro π_b' ℓ β τ_p τ_c v_c hborrow'
  obtain ⟨π_b, β₀, τ₀_p, τ₀_c, v₀_c, hborrow, hrel, _, _⟩ :=
    h.cyclicMutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := hwf.cmbToCml hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ := h.cyclicMutLoanTarget hloan
  exact ⟨π_l', vis', α', τ_f, τs', hloan', hrel.hasType htype⟩

/-! ### The merged UNICITY fields under a root end-transform -/

/-- Which of the three loan constructors a value is, or `0`. -/
private def Value.loanKindIdx : Value → Nat
  | .mutLoan .. => 1
  | .cyclicMutLoan .. => 2
  | .shrLoan .. => 3
  | _ => 0

private def Value.borrowKindIdx : Value → Nat
  | .mutBorrow .. => 1
  | .cyclicMutBorrow .. => 2
  | _ => 0

private theorem Value.loanKindIdx_eq_three {v : Value}
    (h : v.loanKindIdx = 3) : ∃ vis ℓ α w, v = .shrLoan vis ℓ α w := by
  cases v <;> simp_all [Value.loanKindIdx]

private theorem endTransform_loanId_mem {Ω : Env} {π : Path} {v : Value}
    {ℓ : LoanId} (hread : EnvRead Ω π v) (hid : v.loanId = some ℓ) :
    ℓ ∈ Ω.loanSet := by
  refine hread.loanSet_subset ?_
  cases v <;> simp_all [Value.loanId, Value.loanSet, Value.loans]

theorem Env.RootEndTransform.loanUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π := by
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω' π v → v.loanId = some ℓ →
      (∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.loanId = some ℓ ∧
        v₀.loanKindIdx = v.loanKindIdx ∧
        π₀.pos = π.pos ∧
        PathElems.branches π₀.projs = PathElems.branches π.projs) ∨
      (v.loanKindIdx = 3 ∧ ℓ ∉ Ω.loanSet) := by
    intro π ℓ v hread hid
    rcases Value.loanId_eq_some_iff.mp hid with
      ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, α, τ_f, τs, rfl⟩ | ⟨visS, α, w, rfl⟩
    · obtain ⟨π₀, vis₀, β, τs₀, hsource, hpos, hbranches, _, _⟩ :=
        h.mutLoanOrigin hread
      exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
    · obtain ⟨π₀, vis₀, β, τs₀, hsource, hpos, hbranches⟩ :=
        h.cyclicMutLoanOrigin hread
      exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
    · rcases h.sharedLoanOriginOrFresh hread with
        ⟨π₀, vis₀, β, w₀, hsource, hpos, hbranches⟩ | hfresh
      · exact Or.inl ⟨π₀, _, hsource, rfl, rfl, hpos, hbranches⟩
      · exact Or.inr ⟨rfl, hfresh⟩
  intro π π' ℓ v v' hread hread' hid hid'
  rcases pullback hread hid with
    ⟨π₀, v₀, hsource, hid₀, hkind, hpos, hbranches⟩ | ⟨hshared, hfresh⟩
  · rcases pullback hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hpos', hbranches'⟩ |
        ⟨hshared', hfresh'⟩
    · have hsourceEq : π₀' = π₀ := hwf.loanUnique hsource hsource' hid₀ hid₀'
      subst hsourceEq
      have hvalue := EnvRead.det hsource hsource'
      subst hvalue
      have hsame : v.loanKindIdx = v'.loanKindIdx := by rw [← hkind, ← hkind']
      have htargetPos : π.pos = π'.pos := by rw [← hpos, ← hpos']
      have htargetBranches :
          PathElems.branches π.projs = PathElems.branches π'.projs := by
        rw [← hbranches, ← hbranches']
      rcases Value.loanId_eq_some_iff.mp hid with
        ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, α, τ_f, τs, rfl⟩ |
          ⟨visS, α, w, rfl⟩ <;>
      rcases Value.loanId_eq_some_iff.mp hid' with
        ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', α', τ'_f, τs', rfl⟩ |
          ⟨visS', α', w', rfl⟩ <;>
        first
          | exact EnvRead.mutLoan_paths_eq_of_branches hread hread'
              htargetPos htargetBranches
          | exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread'
              htargetPos htargetBranches
          | exact h.slUnique hwf hread hread'
          | exact absurd hsame (by simp [Value.loanKindIdx])
    · exact absurd (endTransform_loanId_mem hsource hid₀) hfresh'
  · rcases pullback hread' hid' with
      ⟨π₀', v₀', hsource', hid₀', hkind', hpos', hbranches'⟩ |
        ⟨hshared', hfresh'⟩
    · exact absurd (endTransform_loanId_mem hsource' hid₀') hfresh
    · obtain ⟨vis₁, ℓ₁, α₁, w₁, hv⟩ := Value.loanKindIdx_eq_three hshared
      obtain ⟨vis₂, ℓ₂, α₂, w₂, hv'⟩ := Value.loanKindIdx_eq_three hshared'
      subst hv
      subst hv'
      simp only [Value.loanId, Option.some.injEq] at hid hid'
      subst hid
      subst hid'
      exact h.slUnique hwf hread hread'

theorem Env.RootEndTransform.borrowUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : TypedBinder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π := by
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω' π v → v.mutBorrowId = some ℓ →
      ∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
        v₀.borrowKindIdx = v.borrowKindIdx ∧
        π₀.pos = π.pos ∧
        PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
    intro π ℓ v hread hid
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨α₀, α, τ_p, w, rfl⟩ | ⟨β, τ_p, τ_c, w, rfl⟩
    · obtain ⟨π₀, β₀, β, σ_p, w₀, hsource, hpos, htrace, _⟩ :=
        h.mutBorrowOrigin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, γ, σ_p, σ_c, w₀, hsource, _, hpos, htrace⟩ :=
        h.cyclicMutBorrowOrigin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
  intro π π' ℓ v v' hread hread' hid hid'
  obtain ⟨π₀, v₀, hsource, hid₀, hkind, hpos, htrace⟩ := pullback hread hid
  obtain ⟨π₀', v₀', hsource', hid₀', hkind', hpos', htrace'⟩ :=
    pullback hread' hid'
  have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' hid₀ hid₀'
  subst hsourceEq
  have hvalue := EnvRead.det hsource hsource'
  subst hvalue
  have hsame : v.borrowKindIdx = v'.borrowKindIdx := by rw [← hkind, ← hkind']
  have htargetPos : π.pos = π'.pos := by rw [← hpos, ← hpos']
  have htargetTrace :
      PathElems.borrowTrace π'.projs = PathElems.borrowTrace π.projs := by
    rw [← htrace, ← htrace']
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ_p, w, rfl⟩ | ⟨β, τ_p, τ_c, w, rfl⟩ <;>
  rcases Value.mutBorrowId_eq_some_iff.mp hid' with
    ⟨α'₀, α', τ'_p, w', rfl⟩ | ⟨β', τ'_p, τ'_c, w', rfl⟩ <;>
    first
      | exact EnvRead.mutBorrow_paths_eq_of_trace hread hread'
          htargetPos htargetTrace
      | exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread'
          htargetPos htargetTrace
      | exact absurd hsame (by simp [Value.borrowKindIdx])

/-- Writing a value whose BC image is *below* the one it replaces lowers the BC
    image of the whole value, at every index.

    Unlike `Value.EndWritePreserves.subtype` this needs no well-formedness at
    all: `Value.toBC` reads only the head of each node the write rebuilds, and
    every rule that reassembles it — `Subtype-Box`, `-MutableBorrow`,
    `-MutableLoan`, `-SharedLoan`, `-Tuple`, `-Cons` — is covariant in the child
    alone. Consumers that only need the BC step back should use this rather than
    carry a well-formedness obligation for the replacement. -/
theorem Value.write_subtype_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC) :
    BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  revert hread
  induction hwrite generalizing old Α with
  | @base value replacement out projs hP hout =>
      intro hread
      subst_vars
      have hold : old = value := Read.det hread (.base rfl rfl)
      subst old
      exact hback.of_empty_alpha
  | @var source new target inner out name P Q hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @derefBox source new target inner out P Q hsource hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.Subtype.box rfl rfl (ih hback hreadInner)
  | @derefMutBorrow source new target ℓ α₀ α τ_p current out P Q
      hsource hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.Subtype.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
          (ih hback hreadInner)
  | @deadMutBorrow source new target inner out α τ_p τ_c P Q
      hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @cyclicMutBorrow source new target inner out ℓ β τ_p τ_c P Q
      hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @deadShrBorrow source new target inner out α τ P Q
      hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @fakeMutLoan source new target inner out α P Q
      hsource hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.Subtype.mutLoan rfl rfl (.refl rfl) (ih hback hreadInner)
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @shrLoan source new target inner out vis ℓ α P Q
      hsource hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      cases vis with
      | false =>
          simpa only [Value.toBC] using ih hback hreadInner
      | true =>
          simpa only [Value.toBC] using
            BC.Subtype.shrLoan rfl rfl (.refl rfl) (ih hback hreadInner)
  | @fieldTuple source new target component out vs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp) (fun j hj => ?_)
      by_cases hji : j = index
      · subst j
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          ih hback hreadInner
      · exact .refl (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hji h.symm)])
  | @fieldAdt source new target component out T n? cons αs τs vs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases n? with
      | none => exact .refl (by simp [Value.toBC])
      | some n =>
          cases cons with
          | false => exact .refl (by simp [Value.toBC])
          | true =>
              simp only [Value.toBC]
              refine BC.Subtype.cons rfl rfl (.refl rfl) (by simp)
                (fun k hk => ?_)
              by_cases hki : k = index
              · subst k
                simpa [List.getElem_map, List.getElem_set, hi, hget] using
                  ih hback hreadInner
              · exact .refl (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hki h.symm)])


/-- A write whose path is **not a prefix** of `R` leaves the descent index along
    `R` untouched: the write replaces a subtree and rebuilds every node above it
    with the same head, and the head is all `Value.alphaAt` reads. -/
theorem Value.alphaAt_write {Α : BC.LftSet} {w new out : Value} {P R : PathElems}
    (hwrite : Write w P new out) (hnp : ¬ (P <+: R)) :
    Value.alphaAt Α out R = Value.alphaAt Α w R := by
  induction hwrite generalizing Α R with
  | base hP _ =>
      subst hP
      exact absurd List.nil_prefix hnp
  | var hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | derefBox hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | derefMutBorrow hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | deadMutBorrow hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | cycle => rfl
          | field _ => rfl
  | deadShrBorrow hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | cycle => rfl
          | field _ => rfl
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | field _ => rfl
  | virtualMutLoan hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | fakeMutLoan hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | bot hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | cycle => rfl
          | field _ => rfl
  | shrLoan hv hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan =>
              exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | bot => rfl
          | cycle => rfl
          | field _ => rfl
  | @fieldTuple _ _ _ vi vi' vs i _ _ hv hlookup hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field j =>
              by_cases hji : j = i
              · subst hji
                obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hset : (vs.set j vi')[j]? = some vi' := by
                  simp [hi]
                simp only [Value.alphaAt, hlookup, hset]
                exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              · have hne : (vs.set i vi')[j]? = vs[j]? :=
                  List.getElem?_set_ne (Ne.symm hji)
                simp only [Value.alphaAt, hne]
  | @fieldAdt _ _ _ vi vi' T n? cons αs τs vs i _ _
      hv hlookup hP hout _ ih =>
      subst hv
      subst hP
      subst hout
      cases R with
      | nil => rfl
      | cons f R' =>
          cases f with
          | var => rfl
          | deref => rfl
          | loan => rfl
          | bot => rfl
          | cycle => rfl
          | field j =>
              by_cases hji : j = i
              · subst hji
                obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hlookup
                have hset : (vs.set j vi')[j]? = some vi' := by
                  simp [hi]
                simp only [Value.alphaAt, hlookup, hset]
                exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
              · have hne : (vs.set i vi')[j]? = vs[j]? :=
                  List.getElem?_set_ne (Ne.symm hji)
                simp only [Value.alphaAt, hne]

/-- The environment-level form of `Value.alphaAt_write`: a write at a disjoint
    path does not move the descent index of `ρ`. -/
theorem Env.alphaAt_write_disjoint {Ω Ω' : Env} {π ρ : Path} {new : Value}
    (hwrite : EnvWrite Ω π new Ω') (hd : Path.Disjoint π ρ) :
    Ω'.alphaAt ρ = Ω.alphaAt ρ := by
  cases hwrite with
  | @base root target hlook hwriteValue hΩ =>
      subst hΩ
      by_cases hpos : π.pos = ρ.pos
      · have hself : (Ω.update π.pos target).lookup π.pos = some target :=
          Env.lookup_update_self hlook
        have hnp : ¬ (π.projs <+: ρ.projs) :=
          fun h => hd.1 ⟨hpos, h⟩
        have hself' : (Ω.update π.pos target).lookup ρ.pos = some target := by
          rw [← hpos]
          exact hself
        have hlook' : Ω.lookup ρ.pos = some root := by
          rw [← hpos]
          exact hlook
        simp only [Env.alphaAt, hself', hlook']
        exact Value.alphaAt_write hwriteValue hnp
      · simp only [Env.alphaAt, Env.lookup_update_ne hpos]


end BorrowCheck.LLBCA

end
