module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.ShcRev
public import BorrowCheck.LLBCA.Proofs.AnnotationsWf
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinks
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedEndTransport
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.WriteOrigin
public import BorrowCheck.LLBCA.Proofs.Typing.ToChainAvoid
public import BorrowCheck.LLBCA.Proofs.Typing.SegLive

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Extended forgettability in `ext(Γ)`, at any enclosing borrow lifetime `μ^?`, is
    closed under BC subtyping on the left: the counterpart of
    `BC.Subtype.forgettable_leftRecCS`. -/
theorem extForgettable_of_subtype_left {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}
    {a b : BC.Value} (hD : D.WellFormed) (hwa : a.WellFormedL D Δ) (hlc : a.Closed)
    (h : BC.Subtype D Δ Γ Α a b)
    (hb : BC.ExtForgettable D Δ (.ext Γ) μ Α inside b) :
    BC.ExtForgettable D Δ (.ext Γ) μ Α inside a :=
  (BC.ExtForgettable.of_extSubtype hD (hwa.toWF hlc) h.toExt
    (fun β hβ => Or.inr (Or.inr ⟨β, hβ, BC.LftLe.refl rfl⟩))
    (hb.mu_plain ⟨rfl, rfl⟩ none)).mu_plain ⟨rfl, rfl⟩ μ

/-! ### Inverting LLBCα forgettability at a fixed value shape

`Value.endWrite_preserves` has to rebuild the forgettability of the written
value out of that of the value it replaces. The `.var` clause of
`Value.WellFormed` carries its forgettability obligation at `Α = ∅` while the
ambient index is whatever the write descent reached, so that obligation cannot
be re-derived through `Forgettable.of_toBC`, whose well-formedness premise sits
at the ambient index. These inversions let the transport be done structurally
instead. -/

private theorem Forgettable.var_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {name : String} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.var name v)) :
    TyVarForget Δ name := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | var htarget hconstraint =>
      injection htarget with hname _
      subst hname
      exact hconstraint
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

private theorem Forgettable.tuple_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {vs : List Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.tuple vs)) :
    ∃ Ys : List (Multiset Lifetime), Ys.length = vs.length ∧ lftBudgetSum Ys ≤ Y ∧
      (∀ i (hi : i < vs.length) (hi' : i < Ys.length), vs[i].hiddenOf ≤ Ys[i]) ∧
      ∀ i (hi : i < vs.length) (hi' : i < Ys.length),
        Forgettable D Δ (.ext Γ) μ Α Ys[i] inside vs[i] := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | tuple htarget hlenY hsumY hfund hlenU _ hUs hcomponents =>
      injection htarget with hvs
      subst hvs
      exact ⟨_, hlenY, hsumY, hfund, fun i hi hi' =>
        (ForgettableU.mono_budget (hcomponents i hi hi' (hlenU ▸ hi)) le_rfl
          (hUs i (hlenU ▸ hi) hi')).equiv
        ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, rfl, Finset.empty_subset _⟩⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

/-- The premise `no_forbidden(kill(⟨Γ_e, ∅, C⟩, α^?), τ)` for an image avoiding `C`. -/
private theorem noForbidden_kill_withConsumed {Γe : BC.LftCtx} {C : Finset Lifetime}
    {α : Option Lifetime} {τ : BC.Value} (h : ∀ c ∈ C, c ∉ τ.lifetimes) :
    (((BC.ExtLftCtx.ext Γe).withConsumed C).kill α).NoForbidden τ := by
  simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill,
    BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.ext, Finset.empty_inter, Finset.empty_union]
  exact Finset.eq_empty_of_forall_notMem fun x hx =>
    h x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1

/-- The hidden lifetimes of a child are among those of its parent. -/
theorem Value.hiddenSub_child {v c : Value} {e : PathElem} {H : Finset Lifetime}
    (h : v.hiddenOf.toFinset ⊆ H) (hc : v.childAt e = some c) : c.hiddenOf.toFinset ⊆ H :=
  fun _ hx => h (Multiset.mem_toFinset.mpr
    (Value.mem_hiddenOf_of_childAt hc (Multiset.mem_toFinset.mp hx)))

/-- Inverse of `noForbidden_kill_withConsumed`. -/
private theorem avoid_of_noForbidden_kill_withConsumed {Γe : BC.LftCtx} {C : Finset Lifetime}
    {α : Option Lifetime} {τ : BC.Value}
    (h : (((BC.ExtLftCtx.ext Γe).withConsumed C).kill α).NoForbidden τ) :
    ∀ c ∈ C, c ∉ τ.lifetimes := by
  intro c hc hτ
  have hm : c ∈ τ.lifetimes ∩ (((BC.ExtLftCtx.ext Γe).withConsumed C).kill α).forbidden := by
    refine Finset.mem_inter.mpr ⟨hτ, ?_⟩
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.kill, BC.ExtLftCtx.withConsumed,
      BC.ExtLftCtx.ext, Finset.empty_inter, Finset.empty_union]
    exact hc
  rw [h] at hm
  exact Finset.notMem_empty _ hm

/-- **The written content avoids the consumed hidden lifetimes** (Forgettable-MutableBorrow /
    -ReservedLoan along an end-write, rule change (a′)): the content image before the write avoids
    `C` (the new premise `no_forbidden(kill(Γ, β^?), toBC(v_c))`), and the write adds to it only
    lifetimes of the replacement image that are not hidden (`hnb`), hence outside `C ⊆ H`. -/
private theorem Write.out_avoid {current out old new : Value} {Q : PathElems}
    {H C : Finset Lifetime} (hw : Write current Q new out) (hr : Read current Q old)
    (hnb : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ H) (hCH : C ⊆ H)
    (hcur : ∀ c ∈ C, c ∉ current.toBC.lifetimes) : ∀ c ∈ C, c ∉ out.toBC.lifetimes := by
  intro c hc hco
  have hsub : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ new.toBC.lifetimes.filter (· ∉ H) := by
    intro x hx
    rcases hnb x hx with h | h
    case inl => exact Finset.mem_union_left _ h
    case inr => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
  rcases Finset.mem_union.mp (Write.toBC_lifetimes_subset_union hw hr hsub hco) with h | h
  case inl => exact hcur c hc h
  case inr => exact (Finset.mem_filter.mp h).2 (hCH hc)

theorem Forgettable.mutBorrow_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.mutBorrow ℓ β₀ β τ_p_0 τ_p v)) :
    ∃ Y₁ : Multiset Lifetime, Y₁ ≤ Y ∧
      Chain D Δ ((BC.ExtLftCtx.ext Γ).kill β) Y₁ ∅ .regular v.toBC τ_p ∧
      Forgettable D Δ (.ext Γ) β (BC.LftSet.filterLe Γ (some β₀) Α) Y true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | mutBorrow htarget hY _ hsub _ hinner =>
      injection htarget with _ hβ₀ hβ _ hp hv
      subst hβ₀
      subst hβ
      subst hp
      subst hv
      exact ⟨_, hY, hsub, hinner⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

theorem Forgettable.deadMutBorrow_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c ηs)) :
    (BC.ExtLftCtx.ext Γ).NotForbidden β := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | deadMutBorrow htarget hnf =>
      injection htarget with hβ
      subst hβ
      exact hnf
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

theorem Forgettable.cyclicMutBorrow_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) :
    ∃ Y₁ : Multiset Lifetime, Y₁ ≤ Y ∧ Chain D Δ (.ext Γ) Y₁ ∅ .regular τ_c τ_p ∧
      Forgettable D Δ (.ext Γ) β Α_c (v.hiddenOf + Y) true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | cyclicMutBorrow htarget hY _ hsub hin =>
      injection htarget with _ hA hβ hp₀ hp hc₀ hc hv
      subst hA
      subst hβ
      subst hp
      subst hc
      subst hv
      exact ⟨_, hY, hsub, hin⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.virtualMutLoan β₀ β v τ_f τs)) :
    chainForget D Δ (.ext Γ) μ Α Y inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | virtualMutLoan htarget hbc hinner =>
      injection htarget with _ hβ hv hf hs
      subst hβ
      subst hv
      subst hf
      subst hs
      exact ⟨hbc, hinner⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

theorem Forgettable.fakeMutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.fakeMutLoan β v)) :
    (inside = true ∨ BC.LftDead Γ β) ∧ Forgettable D Δ (.ext Γ) μ Α Y inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | fakeMutLoan htarget hallow hinner =>
      injection htarget with hβ hv
      subst hβ
      subst hv
      exact ⟨hallow, hinner⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

theorem Forgettable.shrLoan_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.shrLoan vis ℓ β v)) :
    (vis = true →
        inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) ∧
      Forgettable D Δ (.ext Γ) μ (if vis = true then insert β Α else Α) Y inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | shrLoan htarget hallow hinner =>
      injection htarget with hvis _ hβ hv
      subst hvis
      subst hβ
      subst hv
      exact ⟨hallow, hinner⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

private theorem Forgettable.box_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.box v)) :
    Forgettable D Δ (.ext Γ) μ Α Y true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | ghost hv => cases hv
  | box htarget hinner =>
      injection htarget with hv
      subst hv
      exact hinner
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hnf => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hin => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget

private theorem Forgettable.ifThenElse_inv {Δ : TyVarCtx} {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {s : SymbolId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.ifThenElse s b v τ_i_0 τ)) :
    Forgettable D Δ (.ext Γ) μ Α Y inside v ∧ chainForget D Δ (.ext Γ) μ Α Y inside τ := by
  cases h with
  | ifThenElse hv hc ht =>
      cases hv
      exact ⟨hc, ht⟩
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
  | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | box hv | adt hv | bot hv | fnPtr hv | ghost hv => cases hv

/-- Side condition of `Value.EndWritePreserves.forgettable`: the write position
    carries the well-formedness index `Α`, while the forgettability obligation
    is stated at an index `Α'` that is *not* tied to it, so the two may diverge
    along a path.

    The three disjuncts are the three ways the divergence is harmless.
    Every lifetime of `Α` may be dead, kept in `Α'`, or below a lifetime of `Α'`
    outside `S`, the target budget (`AlphaRetargetHidden`, D-FSIDE): the
    forgettability transport `transportForgettableBackward_budget_w` then moves the
    written value's well-formedness witnesses into `Α'` (the index is not inert at
    `inside = true`, D-α). A `Frozen` source has no dead lifetime
    anywhere, which is what the `.var` clause of `Value.WellFormed` — the one
    clause that states its forgettability obligation at the fixed index `∅` —
    needs in order to descend at all. Failing both, every lifetime the descent
    accumulated must be dead or kept in `Α'`, so that `Value.WellFormed.change_alpha_core`
    moves the written value's well-formedness to `Α'` without any witness (a mere
    retargeting `β ≤ γ ∈ Α'` would need `γ` not hidden in the written value). -/
def ForgetSide (Γ : LftCtx) (Alpha : Finset Lifetime) (S : Finset Lifetime)
    (Α Α' : BC.LftSet) (source : Value) : Prop :=
  AlphaRetargetHidden (Γ.killSet Alpha) S Α Α' ∨ source.FrozenValue (Γ.killSet Alpha) ∨
    ∀ β ∈ Α, BC.LftDead (Γ.killSet Alpha) β ∨ β ∈ Α'

/-- Tied indices: the well-formedness index is the forgettability index. -/
theorem ForgetSide.tied {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α : BC.LftSet} {source : Value} :
    ForgetSide Γ Alpha S Α Α source :=
  Or.inl (.of_kept fun _ hβ => Or.inr hβ)

theorem ForgetSide.of_frozen {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α Α' : BC.LftSet} {source : Value}
    (h : source.FrozenValue (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha S Α Α' source :=
  Or.inr (Or.inl h)

theorem ForgetSide.empty {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α' : BC.LftSet} {source : Value} :
    ForgetSide Γ Alpha S ∅ Α' source :=
  Or.inr (Or.inr (fun _ hβ => absurd hβ (by simp)))

/-- Descent through a wrapper that leaves the well-formedness index alone. -/
theorem ForgetSide.descend {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α Α' : BC.LftSet} {source child : Value}
    (h : ForgetSide Γ Alpha S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha S Α Α' child := by
  rcases h with h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr => exact Or.inr (Or.inr h)

/-- Descent through a *visible* shared loan, which grows both the well-formedness
    index and the forgettability index (`Forgettable-SharedLoan`) by the loan's
    lifetime. -/
theorem ForgetSide.descend_insert {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α Α' : BC.LftSet} {source child : Value}
    {α : Option Lifetime}
    (h : ForgetSide Γ Alpha S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha S (insert α Α) (insert α Α') child := by
  rcases h with h | h | h
  case inl => exact Or.inl (h.insert α)
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr =>
    refine Or.inr (Or.inr (fun β hβ => ?_))
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    case inl => exact Or.inr (Finset.mem_insert_self _ _)
    case inr => exact (h β hβ).imp_right Finset.mem_insert_of_mem

/-- Descent behind a borrow indirection, which filters both indices below the same
    lifetime (`Value.WellFormed`, `Forgettable-MutableBorrow` / `-ReservedLoan`). -/
theorem ForgetSide.descend_filterLe {Γ : LftCtx} {Alpha S : Finset Lifetime}
    {Α Α' : BC.LftSet} {source child : Value} {μ : Option Lifetime}
    (h : ForgetSide Γ Alpha S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSide Γ Alpha S (BC.LftSet.filterLe (Γ.killSet Alpha) μ Α)
      (BC.LftSet.filterLe (Γ.killSet Alpha) μ Α') child := by
  rcases h with h | h | h
  case inl => exact Or.inl (h.filterLe μ)
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr => exact Or.inl ((AlphaRetargetHidden.of_kept h).filterLe μ)

/-- A smaller target budget keeps the side condition: fewer lifetimes are excluded as
    retargeting witnesses. -/
theorem ForgetSide.mono_budget {Γ : LftCtx} {Alpha S S' : Finset Lifetime}
    {Α Α' : BC.LftSet} {source : Value} (h : ForgetSide Γ Alpha S Α Α' source)
    (hS : S' ⊆ S) : ForgetSide Γ Alpha S' Α Α' source := by
  rcases h with h | h | h
  case inl =>
    refine Or.inl fun β hβ => ?_
    rcases h β hβ with hd | hm | ⟨γ, hγ, hnot, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨γ, hγ, fun a ha hmem => hnot a ha (hS hmem), hle⟩)
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr => exact Or.inr (Or.inr h)

/-- Composition of index retargetings. -/
private theorem AlphaRetargetHidden.trans {Γ : BC.LftCtx} {S : Finset Lifetime}
    {Α₁ Α₂ Α₃ : BC.LftSet} (h₁ : AlphaRetargetHidden Γ S Α₁ Α₂)
    (h₂ : AlphaRetargetHidden Γ S Α₂ Α₃) : AlphaRetargetHidden Γ S Α₁ Α₃ := by
  intro β hβ
  rcases h₁ β hβ with hdead | hmem | ⟨γ, hγ, hnf, hle⟩
  case inl => exact Or.inl hdead
  case inr.inl => exact h₂ β hmem
  case inr.inr =>
    rcases h₂ γ hγ with hdead | hmem | ⟨δ, hδ, hnf', hle'⟩
    case inl => exact Or.inl (hdead.leDead hle)
    case inr.inl => exact Or.inr (Or.inr ⟨γ, hmem, hnf, hle⟩)
    case inr.inr => exact Or.inr (Or.inr ⟨δ, hδ, hnf', .trans hle hle'⟩)

/-- `ForgetSide` for a forgettability obligation in a context `Γ_e` weakening
    `Γ.killSet Alpha` (Lean-only): the well-formedness index `Α` is read in `Γ.killSet Alpha`,
    the forgettability index `Α'` in `Γ_e` (Forgettable-Adt checks the fields in
    `Γ ∪ {μ^? ≤ η⃗}`). At `Γ_e = Γ.killSet Alpha` it is `ForgetSide` (`ForgetSide.toE`). -/
def ForgetSideE (Γ : LftCtx) (Alpha : Finset Lifetime) (Γe : BC.LftCtx) (S : Finset Lifetime)
    (Α Α' : BC.LftSet) (source : Value) : Prop :=
  AlphaRetargetHidden Γe S Α Α' ∨ source.FrozenValue (Γ.killSet Alpha) ∨
    ∀ β ∈ Α, BC.LftDead Γe β ∨ β ∈ Α'

theorem ForgetSide.toE {Γ : LftCtx} {Alpha S : Finset Lifetime} {Α Α' : BC.LftSet}
    {source : Value} (h : ForgetSide Γ Alpha S Α Α' source) :
    ForgetSideE Γ Alpha (Γ.killSet Alpha) S Α Α' source :=
  h

namespace ForgetSideE

variable {Γ : LftCtx} {Alpha S : Finset Lifetime} {Γe : BC.LftCtx}

theorem tied {Α : BC.LftSet} {source : Value} : ForgetSideE Γ Alpha Γe S Α Α source :=
  Or.inl (.of_kept fun _ hβ => Or.inr hβ)

theorem descend {Α Α' : BC.LftSet} {source child : Value}
    (h : ForgetSideE Γ Alpha Γe S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSideE Γ Alpha Γe S Α Α' child := by
  rcases h with h | h | h
  case inl => exact Or.inl h
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr => exact Or.inr (Or.inr h)

theorem descend_insert {Α Α' : BC.LftSet} {source child : Value} {α : Option Lifetime}
    (h : ForgetSideE Γ Alpha Γe S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSideE Γ Alpha Γe S (insert α Α) (insert α Α') child := by
  rcases h with h | h | h
  case inl => exact Or.inl (h.insert α)
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr =>
    refine Or.inr (Or.inr (fun β hβ => ?_))
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    case inl => exact Or.inr (Finset.mem_insert_self _ _)
    case inr => exact (h β hβ).imp_right Finset.mem_insert_of_mem

/-- Descent behind a borrow indirection: the well-formedness index is filtered in
    `Γ.killSet Alpha`, the forgettability index in `Γ_e`. -/
theorem descend_filterLe {Α Α' : BC.LftSet} {source child : Value} {μ : Option Lifetime}
    (hΓe : BC.Ctx.Le (Γ.killSet Alpha) Γe) (h : ForgetSideE Γ Alpha Γe S Α Α' source)
    (hfrozen :
      source.FrozenValue (Γ.killSet Alpha) → child.FrozenValue (Γ.killSet Alpha)) :
    ForgetSideE Γ Alpha Γe S (BC.LftSet.filterLe (Γ.killSet Alpha) μ Α)
      (BC.LftSet.filterLe Γe μ Α') child := by
  have hmove : AlphaRetargetHidden Γe S (BC.LftSet.filterLe (Γ.killSet Alpha) μ Α)
      (BC.LftSet.filterLe Γe μ Α) := AlphaRetargetHidden.filterLe_ctxLe hΓe
  rcases h with h | h | h
  case inl => exact Or.inl (hmove.trans (h.filterLe μ))
  case inr.inl => exact Or.inr (Or.inl (hfrozen h))
  case inr.inr => exact Or.inl (hmove.trans ((AlphaRetargetHidden.of_kept h).filterLe μ))

theorem mono_budget {S' : Finset Lifetime} {Α Α' : BC.LftSet} {source : Value}
    (h : ForgetSideE Γ Alpha Γe S Α Α' source) (hS : S' ⊆ S) :
    ForgetSideE Γ Alpha Γe S' Α Α' source := by
  rcases h with h | h | h
  case inl =>
    refine Or.inl fun β hβ => ?_
    rcases h β hβ with hd | hm | ⟨γ, hγ, hnot, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨γ, hγ, fun a ha hmem => hnot a ha (hS hmem), hle⟩)
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr => exact Or.inr (Or.inr h)

/-- Moving the forgettability side to a weaker context. -/
theorem mono_ctx {Γe' : BC.LftCtx} {Α Α' : BC.LftSet} {source : Value}
    (h : ForgetSideE Γ Alpha Γe S Α Α' source) (hΓe : BC.Ctx.Le Γe Γe') :
    ForgetSideE Γ Alpha Γe' S Α Α' source := by
  rcases h with h | h | h
  case inl => exact Or.inl (h.ctxLe hΓe)
  case inr.inl => exact Or.inr (Or.inl h)
  case inr.inr => exact Or.inr (Or.inr fun β hβ => (h β hβ).imp_left hΓe.lftDead)

end ForgetSideE

/-- Lean-only budget shift of an end-of-write forgettability transport (`source` replaced by
    `target`): `Y ⊎ hidden(target) ⊆ Y' ⊎ hidden(source)`, i.e. the target budget `Y'` covers
    the source budget `Y` plus what the write adds to the hidden lifetimes. A write may add
    hidden lifetimes (a give-back writes a value with hidden lifetimes over a loan), whose
    stored chains then need budget; at the roots (`Y = hidden(source)`,
    `Y' = hidden(target)`) the shift always holds (`LftMultiset.ShiftLe.root`). -/
def LftMultiset.ShiftLe (Y Y' : Multiset Lifetime) (s t : Multiset Lifetime) : Prop :=
  ∀ γ, Y.count γ + t.count γ ≤ Y'.count γ + s.count γ

theorem LftMultiset.ShiftLe.root (s t : Multiset Lifetime) : LftMultiset.ShiftLe s t s t :=
  fun γ => by omega

/-- The shift of budgets funding a node's own hidden lifetimes on top
    (Forgettable-CyclicMutableBorrow). -/
theorem LftMultiset.ShiftLe.add_own {Y Y' s t : Multiset Lifetime}
    (h : Y ≤ Y') : LftMultiset.ShiftLe (s + Y) (t + Y') s t :=
  fun γ => by
    have := Multiset.count_le_of_le γ h
    simp only [Multiset.count_add]
    omega

/-- Under growing hidden lifetimes the target budget covers the source budget. -/
theorem LftMultiset.ShiftLe.mono {Y Y' : Multiset Lifetime} {s t : Multiset Lifetime}
    (h : LftMultiset.ShiftLe Y Y' s t) (hg : s ≤ t) : Y ≤ Y' :=
  Multiset.le_iff_count.mpr fun γ => by
    have h1 := h γ
    have h2 := Multiset.count_le_of_le γ hg
    omega

/-- A source budget covering `hidden(source)` makes the target budget cover `hidden(target)`. -/
theorem LftMultiset.ShiftLe.cover {Y Y' : Multiset Lifetime} {s t : Multiset Lifetime}
    (h : LftMultiset.ShiftLe Y Y' s t) (hs : s ≤ Y) : t ≤ Y' :=
  Multiset.le_iff_count.mpr fun γ => by
    have h1 := h γ
    have h2 := Multiset.count_le_of_le γ hs
    omega

/-- A shift of a parent restricts to a child whose replacement adds at most what the parent's
    adds. -/
theorem LftMultiset.ShiftLe.child {Y Y' : Multiset Lifetime} {ps pt cs ct : Multiset Lifetime}
    (h : LftMultiset.ShiftLe Y Y' ps pt)
    (hl : ∀ γ, ps.count γ + ct.count γ ≤ pt.count γ + cs.count γ) :
    LftMultiset.ShiftLe Y Y' cs ct :=
  fun γ => by
    have h1 := h γ
    have h2 := hl γ
    omega

/-- A shift of a wrapper adding the same hidden lifetimes on both sides restricts to the child. -/
theorem LftMultiset.ShiftLe.wrap {Y Y' : Multiset Lifetime} {ps pt cs ct R : Multiset Lifetime}
    (h : LftMultiset.ShiftLe Y Y' ps pt) (hs : ps = cs + R) (ht : pt = ct + R) :
    LftMultiset.ShiftLe Y Y' cs ct :=
  h.child (fun γ => by
    subst hs
    subst ht
    simp only [Multiset.count_add]
    omega)

/-- The freshness side condition of an end-of-write transport for a replacement without ADT
    hidden lists. -/
theorem Value.fresh_of_hiddenAdt_eq_empty {old new : Value} {S : Finset Lifetime}
    (h : new.hiddenAdt = ∅) : ∀ x ∈ new.hiddenAdt, x ∈ S → x ∈ old.hiddenAdt :=
  fun x hx _ => by
    rw [h] at hx
    exact absurd hx (Finset.notMem_empty x)

/-- The freshness side condition of an end-of-write transport for a replacement whose ADT
    hidden lists are among those of the replaced value. -/
theorem Value.fresh_of_hiddenAdt_subset {old new : Value} {S : Finset Lifetime}
    (h : new.hiddenAdt ⊆ old.hiddenAdt) : ∀ x ∈ new.hiddenAdt, x ∈ S → x ∈ old.hiddenAdt :=
  fun _ hx _ => h hx

/-- `Α` is the enclosing target-side shared-loan index **at the write
    position's root**: `Value.endWrite_preserves` descends the write path, and
    the index moves with the descent exactly as `Value.WellFormed` and
    `BC.Subtype` move it (reset behind a borrow, grown at a visible shared
    loan), so the statement cannot be pinned at any fixed index. -/
structure Value.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Alpha : Finset Lifetime)
    (hidden : Bool) (source target : Value)
    (allowDead : Bool := false) : Prop where
  wellFormed : target.WellFormed D Δ (Γ.killSet Alpha) Α allowDead
  endable : hidden = false → target.Endable D Δ (Γ.killSet Alpha)
  subtype : BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α target.toBC source.toBC
  /-- Forgettability transfers to the written value at an index `Α'` unrelated
      to the write position's own index `Α`, under `ForgetSide`. The
      replacement is BC-below the value it replaces, so it is forgettable
      wherever that value was; every wrapper along the path then re-applies its
      own rule. The side condition is what reconciles the two indices — see
      `ForgetSide`; it is needed because the `.var` clause of
      `Value.WellFormed` states its forgettability obligation at `∅`, not at the
      ambient index. The budget moves by the shift `LftMultiset.ShiftLe` (a write may add
      hidden lifetimes, so the same budget before and after is not enough). -/
  forgettable : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset Α Α' source →
      LftMultiset.ShiftLe Y Y' source.hiddenOf target.hiddenOf →
      source.hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside source →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside target
  /-- `forgettable` in every context `⟨Γ_e, ∅, C⟩`, with the funding budget moving `Y ↦ Y'`
      and the binding budget `U` unchanged (P3): the binding budgets of the siblings of a
      component of Forgettable-Tuple / -Adt must stay unchanged so that the siblings keep their
      derivations. This is what the tuple and ADT cases of `forgettable`
      use. `Γ_e` weakens `Γ.killSet Alpha` (`BC.Ctx.Le`): Forgettable-Adt checks the fields
      in the context extended with `μ^? ≤ η⃗` (the side condition is read in `Γ_e`,
      `ForgetSideE`). The consumed lifetimes `C` (those of the context) are hidden
      lifetimes that no BC image inside `source` or `target` mentions: Forgettable-MutableBorrow
      and -ReservedLoan then prepend the BC-origin step of the write (`Value.write_origin_back`)
      to their chains in a context consuming `C` (K1(a)′). -/
  forgettableU : ∀ {Γe : BC.LftCtx} {C : Finset Lifetime} {μ : Option Lifetime}
      {Α' : BC.LftSet} {Y Y' U : Multiset Lifetime} {inside : Bool},
      BC.Ctx.Le (Γ.killSet Alpha) Γe →
      C ⊆ (Γ.killSet Alpha).hidden → U.toFinset ⊆ (Γ.killSet Alpha).hidden →
      ForgetSideE Γ Alpha Γe Y'.toFinset Α Α' source →
      LftMultiset.ShiftLe Y Y' source.hiddenOf target.hiddenOf →
      source.hiddenOf ≤ Y →
      ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y U inside source →
      ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y' U inside target

/-- Lean-only: replacing `old` by `new` keeps the hidden lifetimes in every context: every
    lifetime has at least its multiplicity in `hidden(old)` in `hidden(new)`, and a lifetime
    `new` newly holds in an ADT hidden list is not taken from a retained list of `old` (an ADT
    hidden list elsewhere in the context may already hold it, and `hidden_adt` is a set). -/
def Value.HiddenGrows (old new : Value) : Prop :=
  ∀ x, old.hiddenOf.count x ≤ new.hiddenOf.count x ∧
    (x ∈ new.hiddenAdt → x ∉ old.hiddenAdt → old.retained.count x ≤ new.retained.count x)

theorem Value.HiddenGrows.le {old new : Value} (h : Value.HiddenGrows old new) :
    old.hiddenOf ≤ new.hiddenOf :=
  Multiset.le_iff_count.mpr fun x => (h x).1

/-- Lean-only: the leaf obligations of an end-of-write replacement `old ↦ new`, in the contexts
    the growth write-backs reach from `Γ` (`LeafCtx`: binding nothing, weakening `Γ`, consuming
    hidden lifetimes only): the positional typings (whose binding budget `U` lies in the funding
    budget `Y`, as in every context of a typing) and the forgettability of `old` transfer to
    `new`, the funding budget raised by what the replacement adds to the hidden lifetimes, the
    binding budget `U` unchanged (the replacement binds nothing `old` did not). Proof-only. -/
structure Value.EndWriteLeaf (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (old new : Value) :
    Prop where
  hasTypeY : ∀ {Γ' : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
    LeafCtx Γ.toLftCtx Γ.hidden Γ' → Y.toFinset ⊆ Γ.hidden → U.toFinset ⊆ Γ.hidden →
      U ≤ Y → HasTypeY D Δ Γ' Α Y U old τ →
      HasTypeY D Δ Γ' Α (Y + (new.hiddenOf - old.hiddenOf)) U new τ
  forgettableU : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {inside : Bool},
    LeafCtx Γ.toLftCtx Γ.hidden Γ' → U.toFinset ⊆ Γ.hidden → ForgettableU D Δ Γ' μ Α Y U inside old →
      ForgettableU D Δ Γ' μ Α (Y + (new.hiddenOf - old.hiddenOf)) U inside new

/-- The exact growth of the hidden lifetimes along a write path, for a replacement with the
    same hidden lifetimes as the replaced value (nothing grows). -/
theorem Read.growAlong_of_congr {source old new : Value} {P : PathElems}
    (hread : Read source P old) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained) :
    ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  intro Q c R c' hrc hQR hwc
  subst hQR
  obtain ⟨w, hrw, hrold⟩ := Read.split hread
  have hw : w = c := hrw.det hrc
  subst hw
  have hsame : new.hiddenOf = old.hiddenOf := by simp only [Value.hiddenOf, hadt, hret]
  rw [hwc.hiddenOf_congr hrold hadt hret, hsame]
  ext x
  simp only [Multiset.count_add, Multiset.count_sub, Nat.sub_self, add_zero]

/-- `Read.growAlong_of_congr` at the roots of an environment read. -/
theorem EnvRead.growAlong_of_congr {Ω : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained) :
    ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  intro root hlook
  cases hread with
  | base hlook' hr =>
      rw [hlook] at hlook'
      cases hlook'
      exact Read.growAlong_of_congr hr hadt hret

/-- The exact growth of the hidden lifetimes along an environment write, from the
    pairwise-distinct hidden lists of the source and of the written root
    (`Write.hiddenOf_grow_path`). -/
theorem EnvRead.growAlong_of_rootDistinct {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω') (hΩ : Ω.HiddenListsDistinct)
    (ht : ∀ {root target : Value}, Ω.lookup π.pos = some root → Write root π.projs new target →
      target.HiddenDistinct)
    (hle : old.hiddenOf ≤ new.hiddenOf) :
    ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  intro root hlook
  cases hread with
  | base hlook' hr =>
      rw [hlook] at hlook'
      cases hlook'
      cases hwrite with
      | @base _ target hlookW hw _ =>
          rw [hlook] at hlookW
          cases hlookW
          have hs : root.HiddenDistinct := hΩ.read (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))
          intro Q c R c' hrc hQR hwc
          exact Write.hiddenOf_grow_path hw hr hs (ht hlook hw) hle hrc hQR hwc

/-- `EnvRead.growAlong_of_rootDistinct` between environments with pairwise-distinct hidden
    lists. -/
theorem EnvRead.growAlong_of_envDistinct {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω') (hΩ : Ω.HiddenListsDistinct)
    (hΩ' : Ω'.HiddenListsDistinct) (hle : old.hiddenOf ≤ new.hiddenOf) :
    ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  refine EnvRead.growAlong_of_rootDistinct hread hwrite hΩ ?_ hle
  intro root target hlook hw
  cases hwrite with
  | @base _ target' hlookW hw' hΩeq =>
      rw [hlook] at hlookW
      cases hlookW
      have heq : target' = target := Write.det hw' hw
      subst heq hΩeq
      exact hΩ'.read (π := ⟨π.pos, []⟩) (.base (Env.lookup_update_self hlook) (.base rfl rfl))

/-- `EnvRead.growAlong_of_rootDistinct` for a replacement with at most the ADT hidden lists of
    the replaced value. -/
theorem EnvRead.growAlong_of_distinct {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω') (hΩ : Ω.HiddenListsDistinct)
    (hnewM : new.hiddenAdtM ≤ old.hiddenAdtM) (hle : old.hiddenOf ≤ new.hiddenOf) :
    ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf) := by
  refine EnvRead.growAlong_of_rootDistinct hread hwrite hΩ ?_ hle
  intro root target hlook hw
  have hr : Read root π.projs old := by
    cases hread with
    | base hlook' hr =>
        rw [hlook] at hlook'
        cases hlook'
        exact hr
  have hs : root.HiddenDistinct := hΩ.read (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))
  have hadd := hw.hiddenAdtM_add hr
  have htle : target.hiddenAdtM ≤ root.hiddenAdtM :=
    Multiset.le_iff_count.mpr fun x => by
      have h1 := congrArg (Multiset.count x) hadd
      have h2 := Multiset.count_le_of_le x hnewM
      simp only [Multiset.count_add] at h1
      omega
  exact Multiset.nodup_of_le htle hs

/-- **The leaf step of an end-of-write replacement** in a context reached by the growth
    write-backs (`LeafCtx`): the BC-origin step of the write, whose image adds only lifetimes
    that are not hidden ones (so it avoids the consumed hidden lifetimes the replaced image
    avoids). -/
theorem BCOriginStep.endWriteLeafStep {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    {Γ' : BC.ExtLftCtx} {Α : BC.LftSet} (hL : LeafCtx Γ.toLftCtx Γ.hidden Γ')
    (hnf : Γ'.NoForbidden old.toBC) :
    BC.ExtSubtype D Δ.toBC Γ' Α .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC := by
  refine BCOriginStep.leafStep hnewOrigin (K := Γ'.consumed) hL.2.2 ?_ hL.1 hL.2.1 subset_rfl hnf
  intro c hc hm
  rcases hnewBC c hm with hold | hnh
  case inl =>
    have hfb : c ∈ Γ'.forbidden := by
      simp only [BC.ExtLftCtx.forbidden]
      exact Finset.mem_union_right _ hc
    have hi := Finset.mem_inter.mpr ⟨hold, hfb⟩
    simp only [BC.ExtLftCtx.NoForbidden] at hnf
    rw [hnf] at hi
    exact Finset.notMem_empty c hi
  case inr => exact hnh (hL.2.2 hc)

/-- The HasType-Bot case of `HasTypeY.leaf_of_step_le`: the replacement is re-typed at `⊥`
    through `HasTypeY.bot_write_back_grow_nf`, whose leaf hypotheses are asked in the contexts
    consuming the budgets and the replaced value's hidden lifetimes. -/
theorem HasTypeY.leaf_bot_le {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {H : Finset Lifetime}
    (hwf : old.WeakWellFormed D Δ) (hS : new.hiddenOf = old.hiddenOf + S)
    (hoH : old.hiddenOf.toFinset ⊆ H)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ H Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ H Γ → U.toFinset ⊆ H →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value}
    {X : Finset Lifetime} (hL : LeafCtx Γ₀ H Γ) (hYH : Y.toFinset ⊆ H) (hUH : U.toFinset ⊆ H)
    (hY : Y₁ + X.val ≤ U) (hYh : Y₁ + X.val ≤ old.hiddenOf)
    (hc : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular old.toBC τ')
    (hxf : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b) (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false old)
    (hct : CompatType D old τ_b) (hnf : Γ.NoForbidden old.toBC) :
    HasTypeY D Δ Γ Α (Y + S) U new (.bot τ_b) := by
  have hKH : Γ.consumed ∪ (Y + U + old.hiddenOf).toFinset ⊆ H := by
    intro γ hγ
    rcases Finset.mem_union.mp hγ with hγ | hγ
    case inl => exact hL.2.2 hγ
    case inr =>
      rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hγ) with hγ | hγ
      case inl =>
        rcases Multiset.mem_add.mp hγ with hγ | hγ
        case inl => exact hYH (Multiset.mem_toFinset.mpr hγ)
        case inr => exact hUH (Multiset.mem_toFinset.mpr hγ)
      case inr => exact hoH (Multiset.mem_toFinset.mpr hγ)
  have hwiden : ∀ {Γ'' : BC.ExtLftCtx},
      LeafCtx Γ.ctx (Γ.consumed ∪ (Y + U + old.hiddenOf).toFinset) Γ'' → LeafCtx Γ₀ H Γ'' :=
    fun h => ⟨h.1, hL.2.1.trans h.2.1, h.2.2.trans hKH⟩
  refine HasTypeY.bot_write_back_grow_nf (Γ₀ := Γ.ctx)
    (K := Γ.consumed ∪ (Y + U + old.hiddenOf).toFinset) (Y := Y) (U := U) hD
    (fun h hnf => hleafStep (hwiden h) hnf)
    (fun h hU hf => hleafForget (hwiden h) (hU.trans hKH) hf) hwf (.base rfl rfl)
    (.base rfl rfl) ?_
    (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hγ)))))
    hL.1 (BC.Ctx.Le.refl _) Finset.subset_union_left hY hYh hc hch hxf hcompat hf hct hnf
  intro Q c R c' hrc hQR hwc
  obtain ⟨hQ, hR⟩ := List.append_eq_nil_iff.mp hQR
  subst hQ hR
  have hc₀ : c = old := hrc.det (.base rfl rfl)
  subst hc₀
  have hc₁ : c' = new := hwc.det (.base rfl rfl)
  subst hc₁
  exact hS

/-- The HasType-Exact case of `HasTypeY.leaf_of_step_le`: HasType-Tail over HasType-Exact of
    the replacement along the leaf step. -/
theorem HasTypeY.leaf_exact_le {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {H : Finset Lifetime}
    (hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + S)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ H Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} (hL : LeafCtx Γ₀ H Γ)
    (hY : old.hiddenOf - (old.own : Multiset Lifetime) ≤ Y) (hnf : Γ.NoForbidden old.toBC) :
    HasTypeY D Δ Γ Α (Y + S) U new old.toBC := by
  obtain ⟨hst, hnf'⟩ := hleafStep (Α := Α) hL hnf
  have hY' : new.hiddenOf - (new.own : Multiset Lifetime) ≤ Y + S :=
    hown.trans (add_le_add_left hY S)
  exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
    (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf

/-- The HasType-Tail case of `HasTypeY.leaf_of_step_le`, from the leaf of the inner typing. -/
theorem HasTypeY.leaf_tail_le {D : BC.DeclCtx} {Δ : TyVarCtx} {new : Value}
    {S : Multiset Lifetime} {H : Finset Lifetime} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U Y₁ U₁ Y₂ : Multiset Lifetime} {τ τ' : BC.Value}
    (hYH : Y.toFinset ⊆ H) (hUH : U.toFinset ⊆ H)
    (ih : Y₁.toFinset ⊆ H → U₁.toFinset ⊆ H → HasTypeY D Δ Γ Α (Y₁ + S) U₁ new τ)
    (hch : Chain D Δ Γ Y₂ Α .regular τ τ') (hY : Y₁ + Y₂ ≤ Y) (hU : U₁ + Y₂ ≤ U)
    (hU₁ : U₁ ≤ Y₁)
    (hbind : Y₂ ≠ ∅ → ∃ ηs, Value.Bindable new ηs ∧ U₁ + Y₂ ≤ (ηs : Multiset Lifetime))
    (hcons : Y₂.toFinset ∩ Γ.consumed = ∅) (hnf : Γ.NoForbidden τ') :
    HasTypeY D Δ Γ Α (Y + S) U new τ' := by
  have hY₁ := (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
    ((Multiset.le_add_right _ _).trans hY))).trans hYH
  have hU₁' := (Multiset.toFinset_subset.mpr (Multiset.subset_of_le
    ((Multiset.le_add_right _ _).trans hU))).trans hUH
  refine .tail (ih hY₁ hU₁') hch ?_ hU (hU₁.trans (Multiset.le_add_right _ _)) hbind hcons hnf
  rw [add_right_comm]
  exact add_le_add_left hY S

/-- **The leaf of a growth write-back, in the contexts reached from a root**:
    `HasTypeY.leaf_of_step_grow` with its step and forgettability hypotheses asked only in the
    contexts `LeafCtx Γ₀ H` (binding nothing, weakening `Γ₀`, consuming lifetimes of `H`), for
    budgets in `H` (HasType-Exact / -Tail keep the context, HasType-Bot reaches the contexts of
    its forgettability by `HasTypeY.bot_write_back_grow_nf`, consuming budgets and the replaced
    value's hidden lifetimes). -/
theorem HasTypeY.leaf_of_step_le {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {H : Finset Lifetime}
    (hwf : old.WeakWellFormed D Δ) (hS : new.hiddenOf = old.hiddenOf + S)
    (hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + S)
    (hns : old.NoStructuralTyping) (hoH : old.hiddenOf.toFinset ⊆ H)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ H Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ H Γ → U.toFinset ⊆ H →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hL : LeafCtx Γ₀ H Γ) (hYH : Y.toFinset ⊆ H) (hUH : U.toFinset ⊆ H)
    (h : HasTypeY D Δ Γ Α Y U old τ) :
    HasTypeY D Δ Γ Α (Y + S) U new τ := by
  generalize hv : old = v at h
  induction h with
  | exact htgt hY hnf =>
    subst hv htgt
    exact HasTypeY.leaf_exact_le hown hleafStep hL hY hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    exact HasTypeY.leaf_tail_le hYH hUH (fun h₁ h₂ => ih hL h₁ h₂ rfl) hch hY hU hU₁
      (fun hne => by
        obtain ⟨ηs, hb, _⟩ := hbind hne
        exact (Value.NoStructuralTyping.not_bindable hns hb).elim) hcons hnf
  | tuple hsrc =>
    subst hv hsrc
    exact hns.elim
  | cons hsrc =>
    subst hv hsrc
    exact hns.elim
  | fold hsrc =>
    subst hv hsrc
    exact hns.elim
  | cyclicMutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | mutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | resLoan hsrc =>
    subst hv hsrc
    exact hns.elim
  | shrLoanHidden hsrc =>
    subst hv hsrc
    exact hns.elim
  | ghost hsrc =>
    subst hv hsrc
    exact hns.elim
  | box hsrc =>
    subst hv hsrc
    exact hns.elim
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.leaf_bot_le hD hwf hS hoH hleafStep hleafForget hL hYH hUH hY hYh hc hch hxf
      hcompat hf hct hnf
  | ifThenElseTrue hsrc =>
    subst hv hsrc
    exact hns.elim
  | ifThenElseFalse hsrc =>
    subst hv hsrc
    exact hns.elim

/-- **The leaf obligations of a replacement without structural typing** (`Value.EndWriteLeaf`),
    from the write's BC-origin step (`BCOriginStep.endWriteLeafStep`) and the forgettability
    transport in the contexts the growth write-backs reach (`HasTypeY.leaf_of_step_le`). -/
theorem Value.EndWriteLeaf.of_step {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {old new : Value} (hwf : old.WeakWellFormed D Δ)
    (hle : old.hiddenOf ≤ new.hiddenOf)
    (hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + (new.hiddenOf - old.hiddenOf))
    (hns : old.NoStructuralTyping) (hoH : old.hiddenOf.toFinset ⊆ Γ.hidden)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    (hleafForget : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      U.toFinset ⊆ Γ.hidden →
      ForgettableU D Δ Γ' μ Α Y U inside old →
      ForgettableU D Δ Γ' μ Α (Y + (new.hiddenOf - old.hiddenOf)) U inside new) :
    Value.EndWriteLeaf D Δ Γ old new :=
  ⟨fun hL hYH hUH _ ht => HasTypeY.leaf_of_step_le hD hwf (add_tsub_cancel_of_le hle).symm hown
      hns hoH (fun hL' hnf => BCOriginStep.endWriteLeafStep hnewOrigin hnewBC hL' hnf)
      hleafForget hL hYH
      hUH ht,
    hleafForget⟩

/-- **The leaf obligations of a mutable borrow replaced by a dead mutable borrow** retaining the
    hidden lifetimes of its content (ReorgEnd-MutableBorrow-Kill): HasType-Exact / -Tail / -Bot
    as in `HasTypeY.leaf_of_step_le`; HasType-MutableBorrow becomes HasType-Tail over
    HasType-Exact of the dead borrow (which owns all its hidden lifetimes), along the leaf step
    followed by the chain of the borrow's typing (`HasTypeY.toChain_hidden`, funded by its
    binders, which lie in the content's binding budget and in `hidden(v) ≤ η⃗`, so that the
    dead borrow may bind them); a dead borrow of lifetime `∅` is forgettable. -/
theorem Value.EndWriteLeaf.mutBorrow_deadMutBorrow {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value} {ηs : List Lifetime}
    (hwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WeakWellFormed D Δ)
    (hle : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenOf ≤
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).hiddenOf)
    (hoH : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenOf.toFinset ⊆ Γ.hidden)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC)
    (hnewBC : ∀ x ∈ (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC.lifetimes,
      x ∈ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC.lifetimes ∨ x ∉ Γ.hidden) :
    Value.EndWriteLeaf D Δ Γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) := by
  set old : Value := .mutBorrow ℓ α₀ α τ_p_0 τ_p v with hold
  set new : Value := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs with hnew
  have hS : new.hiddenOf = old.hiddenOf + (new.hiddenOf - old.hiddenOf) :=
    (add_tsub_cancel_of_le hle).symm
  have hown0 : new.hiddenOf - (new.own : Multiset Lifetime) = 0 := by
    simp only [hnew, Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own,
      Finset.empty_val, zero_add]
    ext x
    simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
  have hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + (new.hiddenOf - old.hiddenOf) := by
    rw [hown0]
    exact Multiset.zero_le _
  have hleafStep : ∀ {Γ' : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      Γ'.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC :=
    fun hL hnf => BCOriginStep.endWriteLeafStep hnewOrigin hnewBC hL hnf
  have hF : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      U.toFinset ⊆ Γ.hidden →
      ForgettableU D Δ Γ' μ Α Y U inside old →
      ForgettableU D Δ Γ' μ Α (Y + (new.hiddenOf - old.hiddenOf)) U inside new :=
    fun _ _ _ => .deadMutBorrow rfl (fun _ h => nomatch h)
  refine ⟨fun {Γ'} {Α} {Y} {U} {τ} hL hYH hUH hUY h => ?_, hF⟩
  generalize hv : old = w at h
  induction h with
  | exact htgt hY hnf =>
    subst hv htgt
    exact HasTypeY.leaf_exact_le hown hleafStep hL hY hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    exact HasTypeY.leaf_tail_le hYH hUH (fun h₁ h₂ => ih hL h₁ h₂ hU₁ rfl) hch hY hU hU₁
      (fun hne => by
        obtain ⟨ηs, hb, _⟩ := hbind hne
        cases hb with
        | deadMutBorrow h =>
          rw [hold] at h
          cases h
        | activatedResLoan h =>
          rw [hold] at h
          cases h) hcons hnf
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.leaf_bot_le hD hwf hS hoH hleafStep hF hL hYH hUH hY hYh hc hch hxf
      hcompat hf hct hnf
  | @mutBorrow Γ'' Α' Y' U' Y_c U_c _ _ _ _ _ β _ _ τ'_p τ'_c _ hsrc htgt hge hnf' hp hnfp
      hnfp' hYc hUc hUcY hdisj hcont _ =>
    subst hv htgt
    have hMB : HasTypeY D Δ Γ'' Α' Y_c U_c old (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow hsrc rfl hge hnf' hp hnfp hnfp' le_rfl le_rfl hUcY hdisj hcont
    obtain ⟨W, hWU, hWH, hc, hvo, hτ⟩ := hMB.toChain_hidden hL.1
    obtain ⟨hst, hnfn⟩ := hleafStep (Α := Α') hL hvo
    have hWUc : W ≤ U_c := hWU.trans (Multiset.filter_le _ _)
    have hWη : W ≤ (ηs : Multiset Lifetime) := by
      refine (hWH.trans hle).trans (le_of_eq ?_)
      simp only [hnew, Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
        zero_add]
    refine .tail (Y₁ := 0) (U₁ := 0) (Y₂ := W) (.exact rfl (by rw [hown0]) hnfn)
      (Chain.cons hst hc) ?_ ?_ le_rfl
      (fun _ => ⟨ηs, .deadMutBorrow rfl, by rw [zero_add]; exact hWη⟩) ?_ hτ
    · rw [zero_add]
      exact ((hWUc.trans hUcY).trans hYc).trans (Multiset.le_add_right _ _)
    · rw [zero_add]
      exact hWUc.trans hUc
    · exact Finset.subset_empty.mp (fun γ hγ => absurd (Finset.mem_inter.mp hγ).2
        (Multiset.mem_filter.mp (Multiset.mem_of_le hWU
          (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1))).2)
  | tuple hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | cons hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | fold hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | cyclicMutBorrow hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | resLoan hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | shrLoanHidden hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ghost hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | box hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseTrue hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseFalse hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc

/-- **The leaf obligations of a cyclic mutable borrow replaced by a dead mutable borrow**
    retaining the hidden lifetimes of its content (the dissolve of ReorgEnd-CyclicMutableBorrow):
    as `Value.EndWriteLeaf.mutBorrow_deadMutBorrow`, HasType-CyclicMutableBorrow becoming
    HasType-Tail over HasType-Exact of the dead borrow along the leaf step followed by the chain
    of the borrow's typing (`HasTypeY.toChain_hidden`). Its binders lie in the binding budget
    `U`, hence in the funding budget `Y` (`U ⊆ Y`), and in `hidden(v_c) ≤ η⃗`. -/
theorem Value.EndWriteLeaf.cyclicMutBorrow_deadMutBorrow {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value} {ηs : List Lifetime}
    (hwf : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).WeakWellFormed D Δ)
    (hle : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).hiddenOf ≤
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).hiddenOf)
    (hoH : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).hiddenOf.toFinset ⊆ Γ.hidden)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC
      (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).toBC)
    (hnewBC : ∀ x ∈ (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs).toBC.lifetimes,
      x ∈ (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).toBC.lifetimes ∨
        x ∉ Γ.hidden) :
    Value.EndWriteLeaf D Δ Γ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v)
      (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) := by
  set old : Value := .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v with hold
  set new : Value := .deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs with hnew
  have hS : new.hiddenOf = old.hiddenOf + (new.hiddenOf - old.hiddenOf) :=
    (add_tsub_cancel_of_le hle).symm
  have hown0 : new.hiddenOf - (new.own : Multiset Lifetime) = 0 := by
    simp only [hnew, Value.hiddenOf, Value.hiddenAdt, Value.retained, Value.own,
      Finset.empty_val, zero_add]
    ext x
    simp only [Multiset.count_sub, Nat.sub_self, Multiset.count_zero]
  have hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + (new.hiddenOf - old.hiddenOf) := by
    rw [hown0]
    exact Multiset.zero_le _
  have hleafStep : ∀ {Γ' : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      Γ'.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC :=
    fun hL hnf => BCOriginStep.endWriteLeafStep hnewOrigin hnewBC hL hnf
  have hF : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ.toLftCtx Γ.hidden Γ' →
      U.toFinset ⊆ Γ.hidden →
      ForgettableU D Δ Γ' μ Α Y U inside old →
      ForgettableU D Δ Γ' μ Α (Y + (new.hiddenOf - old.hiddenOf)) U inside new :=
    fun _ _ _ => .deadMutBorrow rfl (fun _ h => nomatch h)
  refine ⟨fun {Γ'} {Α} {Y} {U} {τ} hL hYH hUH hUY h => ?_, hF⟩
  generalize hv : old = w at h
  induction h with
  | exact htgt hY hnf =>
    subst hv htgt
    exact HasTypeY.leaf_exact_le hown hleafStep hL hY hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    exact HasTypeY.leaf_tail_le hYH hUH (fun h₁ h₂ => ih hL h₁ h₂ hU₁ rfl) hch hY hU hU₁
      (fun hne => by
        obtain ⟨ηs, hb, _⟩ := hbind hne
        cases hb with
        | deadMutBorrow h =>
          rw [hold] at h
          cases h
        | activatedResLoan h =>
          rw [hold] at h
          cases h) hcons hnf
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.leaf_bot_le hD hwf hS hoH hleafStep hF hL hYH hUH hY hYh hc hch hxf
      hcompat hf hct hnf
  | @cyclicMutBorrow Γ'' Α' Y' U' Y₂ _ _ _ _ _ _ _ _ _ _ _ _ _ hsrc htgt hge hnf' hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch' hnfc_c hnfc hcont _ =>
    subst hv htgt
    have hCMB : HasTypeY D Δ Γ'' Α' Y' U' old _ :=
      .cyclicMutBorrow hsrc rfl hge hnf' hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch' hnfc_c hnfc hcont
    obtain ⟨W, hWU, hWH, hc, hvo, hτ⟩ := hCMB.toChain_hidden hL.1
    obtain ⟨hst, hnfn⟩ := hleafStep (Α := Α') hL hvo
    have hWU' : W ≤ U' := hWU.trans (Multiset.filter_le _ _)
    have hWη : W ≤ (ηs : Multiset Lifetime) := by
      refine (hWH.trans hle).trans (le_of_eq ?_)
      simp only [hnew, Value.hiddenOf, Value.hiddenAdt, Value.retained, Finset.empty_val,
        zero_add]
    refine .tail (Y₁ := 0) (U₁ := 0) (Y₂ := W) (.exact rfl (by rw [hown0]) hnfn)
      (Chain.cons hst hc) ?_ ?_ le_rfl
      (fun _ => ⟨ηs, .deadMutBorrow rfl, by rw [zero_add]; exact hWη⟩) ?_ hτ
    · rw [zero_add]
      exact (hWU'.trans hUY).trans (Multiset.le_add_right _ _)
    · rw [zero_add]
      exact hWU'
    · exact Finset.subset_empty.mp (fun γ hγ => absurd (Finset.mem_inter.mp hγ).2
        (Multiset.mem_filter.mp (Multiset.mem_of_le hWU
          (Multiset.mem_toFinset.mp (Finset.mem_inter.mp hγ).1))).2)
  | tuple hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | cons hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | fold hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | mutBorrow hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | resLoan hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | shrLoanHidden hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ghost hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | box hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseTrue hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc
  | ifThenElseFalse hsrc =>
    subst hv
    rw [hold] at hsrc
    cases hsrc

/-- A shift under growing hidden lifetimes covers the source budget plus the growth. -/
theorem LftMultiset.ShiftLe.add_sub {Y Y' s t : Multiset Lifetime}
    (h : LftMultiset.ShiftLe Y Y' s t) (hg : s ≤ t) : Y + (t - s) ≤ Y' :=
  Multiset.le_iff_count.mpr fun γ => by
    have h1 := h γ
    have h2 := Multiset.count_le_of_le γ hg
    rw [Multiset.count_add, Multiset.count_sub]
    omega

/-- **The typing of a value through an end-of-write replacement**: the single-path growth
    write-back (`HasType.write_back_grow_of_step_nf`) with the leaf obligations of the
    replacement (`Value.EndWriteLeaf`) and its leaf step from the BC-origin step of the write
    (whose image adds only lifetimes that are not hidden ones, `hnewBC`). -/
theorem HasType.endWrite_back {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) {old new : Value}
    (hleaf : Value.EndWriteLeaf D Δ Γ old new)
    (hnewOrigin : BCOriginStep D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden)
    {Γr : BC.LftCtx} (hle : BC.Ctx.Le Γ.toLftCtx Γr) {Α : BC.LftSet} {v out : Value}
    {τ : BC.Value} {P : PathElems}
    (hwf : v.WeakWellFormed D Δ) (hvH : v.hiddenOf.toFinset ⊆ Γ.hidden)
    (h : HasType D Δ Γr Α v τ) (hr : Read v P old) (hw : Write v P new out)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    HasType D Δ Γr Α out τ := by
  have hwiden : ∀ {Γ' : BC.ExtLftCtx}, LeafCtx Γr v.hiddenOf.toFinset Γ' →
      LeafCtx Γ.toLftCtx Γ.hidden Γ' :=
    fun hL => ⟨hL.1, hle.trans hL.2.1, hL.2.2.trans hvH⟩
  exact HasType.write_back_grow_of_step_nf hD
    (fun hL hYK hUK hUY hY =>
      hleaf.hasTypeY (hwiden hL) (hYK.trans hvH) (hUK.trans hvH) hUY hY)
    (fun hL hnf => BCOriginStep.endWriteLeafStep hnewOrigin hnewBC (hwiden hL) hnf)
    (fun hL hU hf => hleaf.forgettableU (hwiden hL) (hU.trans hvH) hf) hwf h hr hw hgrow

/-- A replacement keeping both the ADT hidden lists and the retained lists keeps the hidden
    lifetimes. -/
theorem Value.HiddenGrows.of_mono {old new : Value} (hadt : old.hiddenAdt ⊆ new.hiddenAdt)
    (hret : old.retained ≤ new.retained) : Value.HiddenGrows old new := fun x =>
  ⟨Multiset.count_le_of_le x (add_le_add (Finset.val_le_iff.mpr hadt) hret),
    fun _ _ => Multiset.count_le_of_le x hret⟩

/-- A replacement without ADT hidden lists whose retained lists hold the hidden lifetimes of
    the replaced value (the dropping writes) keeps the hidden lifetimes. -/
theorem Value.HiddenGrows.of_retained {old new : Value} (hadt : new.hiddenAdt = ∅)
    (hret : old.hiddenOf ≤ new.retained) : Value.HiddenGrows old new := fun x =>
  ⟨Multiset.count_le_of_le x (by simpa only [Value.hiddenOf, hadt, Finset.empty_val,
      zero_add] using hret),
    fun hx => absurd hx (by simp only [hadt, Finset.notMem_empty, not_false_eq_true])⟩

/-- A replacement with the same ADT hidden lists and retained lists keeps the hidden
    lifetimes. -/
theorem Value.HiddenGrows.of_eq {old new : Value} (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained) : Value.HiddenGrows old new :=
  .of_mono (by rw [hadt]) (by rw [hret])

/-- Replacing a value without hidden lifetimes keeps the hidden lifetimes. -/
theorem Value.HiddenGrows.of_noHidden {old new : Value} (hadt : old.hiddenAdt = ∅)
    (hret : old.retained = 0) : Value.HiddenGrows old new :=
  .of_mono (by simp only [hadt, Finset.empty_subset]) (by rw [hret]; exact Multiset.zero_le _)

private theorem count_hiddenOf (v : Value) (x : Lifetime) :
    v.hiddenOf.count x = (if x ∈ v.hiddenAdt then 1 else 0) + v.retained.count x := by
  simp only [Value.hiddenOf, Multiset.count_add, Multiset.count_eq_of_nodup v.hiddenAdt.nodup,
    Finset.mem_val]

private theorem ite_or_eq_max {p q r : Prop} [Decidable p] [Decidable q] [Decidable r]
    (h : p ↔ q ∨ r) :
    (if p then 1 else 0 : Nat) = max (if q then 1 else 0) (if r then 1 else 0) := by
  by_cases hq : q
  · by_cases hr : r
    · simp [h, hq, hr]
    · simp [h, hq, hr]
  · by_cases hr : r
    · simp [h, hq, hr]
    · simp [h, hq, hr]

private theorem ite_le_one (p : Prop) [Decidable p] : (if p then 1 else 0 : Nat) ≤ 1 := by
  split_ifs
  · exact le_refl 1
  · exact Nat.zero_le 1

/-- `HiddenGrows` without the multiplicities of the ADT hidden lists: the retained lists grow,
    and every ADT hidden lifetime of `old` is an ADT hidden lifetime of `new` or one more
    retained occurrence. -/
theorem Value.HiddenGrows.iff {old new : Value} :
    Value.HiddenGrows old new ↔ old.retained ≤ new.retained ∧
      ∀ x ∈ old.hiddenAdt, x ∈ new.hiddenAdt ∨ old.retained.count x < new.retained.count x := by
  constructor
  · intro h
    refine ⟨Multiset.le_iff_count.mpr fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := h x
      rw [count_hiddenOf, count_hiddenOf] at h1
      by_cases hn : x ∈ new.hiddenAdt
      · by_cases ho : x ∈ old.hiddenAdt
        · simp only [ho, hn, if_true] at h1
          omega
        · exact h2 hn ho
      · simp only [hn, if_false] at h1
        have := ite_le_one (x ∈ old.hiddenAdt)
        omega
    · by_cases hn : x ∈ new.hiddenAdt
      · exact Or.inl hn
      · refine Or.inr ?_
        have h1 := (h x).1
        rw [count_hiddenOf, count_hiddenOf] at h1
        simp only [hx, hn, if_true, if_false] at h1
        omega
  · rintro ⟨hr, ha⟩ x
    refine ⟨?_, fun _ _ => Multiset.count_le_of_le x hr⟩
    rw [count_hiddenOf, count_hiddenOf]
    have hc := Multiset.count_le_of_le x hr
    by_cases ho : x ∈ old.hiddenAdt
    · rcases ha x ho with hn | hlt
      · simp only [ho, hn, if_true]
        omega
      · simp only [ho, if_true]
        have := Nat.zero_le (if x ∈ new.hiddenAdt then 1 else 0)
        omega
    · simp only [ho, if_false]
      have := Nat.zero_le (if x ∈ new.hiddenAdt then 1 else 0)
      omega

theorem Value.HiddenGrows.refl (v : Value) : Value.HiddenGrows v v :=
  .of_eq rfl rfl

theorem Value.HiddenGrows.trans {a b c : Value} (hab : Value.HiddenGrows a b)
    (hbc : Value.HiddenGrows b c) : Value.HiddenGrows a c := by
  obtain ⟨hrab, hadtab⟩ := Value.HiddenGrows.iff.mp hab
  obtain ⟨hrbc, hadtbc⟩ := Value.HiddenGrows.iff.mp hbc
  refine Value.HiddenGrows.iff.mpr ⟨hrab.trans hrbc, fun x hx => ?_⟩
  have hcbc := Multiset.count_le_of_le x hrbc
  rcases hadtab x hx with hb | hlt
  · rcases hadtbc x hb with hc | hlt'
    · exact Or.inl hc
    · exact Or.inr (lt_of_le_of_lt (Multiset.count_le_of_le x hrab) hlt')
  · by_cases hc : x ∈ c.hiddenAdt
    · exact Or.inl hc
    · exact Or.inr (lt_of_lt_of_le hlt hcbc)

/-- One level of context: the parent's ADT hidden lifetimes are the child's plus some `C`,
    its retained lists the child's plus some `R`, on both sides. -/
private theorem Value.HiddenGrows.step {cs ct ps pt : Value} {C : Lifetime → Prop}
    [DecidablePred C] {R : Multiset Lifetime}
    (hs : ∀ x, x ∈ ps.hiddenAdt ↔ x ∈ cs.hiddenAdt ∨ C x)
    (ht : ∀ x, x ∈ pt.hiddenAdt ↔ x ∈ ct.hiddenAdt ∨ C x)
    (hrs : ps.retained = cs.retained + R) (hrt : pt.retained = ct.retained + R)
    (h : Value.HiddenGrows cs ct) : Value.HiddenGrows ps pt := by
  intro x
  obtain ⟨h1, h2⟩ := h x
  rw [count_hiddenOf, count_hiddenOf] at h1
  refine ⟨?_, ?_⟩
  · rw [count_hiddenOf, count_hiddenOf, ite_or_eq_max (hs x), ite_or_eq_max (ht x), hrs, hrt,
      Multiset.count_add, Multiset.count_add]
    have hao := ite_le_one (x ∈ cs.hiddenAdt)
    have han := ite_le_one (x ∈ ct.hiddenAdt)
    have hc := ite_le_one (C x)
    have h2' : (if x ∈ ct.hiddenAdt then 1 else 0 : Nat) = 1 →
        (if x ∈ cs.hiddenAdt then 1 else 0 : Nat) = 0 →
        cs.retained.count x ≤ ct.retained.count x := by
      intro hn ho
      refine h2 ?_ ?_
      · by_contra hm
        simp only [hm, if_false] at hn
        exact absurd hn (by decide)
      · intro hm
        simp only [hm, if_true] at ho
        exact absurd ho (by decide)
    omega
  · intro hm hn
    have hnc := not_or.mp ((not_congr (hs x)).mp hn)
    rcases (ht x).mp hm with hct | hC
    · rw [hrs, hrt, Multiset.count_add, Multiset.count_add]
      exact Nat.add_le_add_right (h2 hct hnc.1) _
    · exact absurd hC hnc.2

/-- A wrapper with the same hidden lifetimes as its child on both sides. -/
theorem Value.HiddenGrows.wrap {cs ct ps pt : Value}
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained) (hrt : pt.retained = ct.retained)
    (h : Value.HiddenGrows cs ct) : Value.HiddenGrows ps pt :=
  Value.HiddenGrows.step (C := fun _ => False) (R := 0)
    (fun x => by simp only [hs, or_false]) (fun x => by simp only [ht, or_false])
    (by rw [hrs, add_zero]) (by rw [hrt, add_zero]) h

/-- Converse of `Value.HiddenGrows.wrap`. -/
theorem Value.HiddenGrows.unwrap {cs ct ps pt : Value}
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained) (hrt : pt.retained = ct.retained)
    (h : Value.HiddenGrows ps pt) : Value.HiddenGrows cs ct := by
  intro x
  have hx := h x
  simp only [Value.hiddenOf, hs, ht, hrs, hrt] at hx
  exact hx

/-- `Value.HiddenGrows.unwrap` for the retained value of a cyclic mutable borrow. -/
theorem Value.HiddenGrows.cyclicMutBorrow_inv {ℓ ℓ' : LoanId} {Α Α' : BC.LftSet}
    {β β' : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value}
    {v v' : Value}
    (h : Value.HiddenGrows (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v)
      (.cyclicMutBorrow ℓ' Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v')) :
    Value.HiddenGrows v v' :=
  .unwrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (by simp only [Value.retained]) h

theorem Values.mem_foldl_hiddenAdt_iff {vs : List Value} {s : Finset Lifetime} {x : Lifetime} :
    x ∈ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) s ↔ x ∈ s ∨ ∃ v ∈ vs, x ∈ v.hiddenAdt := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      tauto

theorem Values.foldl_retained_eq {vs : List Value} {s : Multiset Lifetime} :
    vs.foldl (fun acc v => acc + v.retained) s = s + (vs.map Value.retained).sum := by
  induction vs generalizing s with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- The list level of a field write: the other fields form the context. -/
private theorem listContext {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) :
    (∀ x, (∃ v ∈ vs, x ∈ v.hiddenAdt) ↔
        x ∈ old.hiddenAdt ∨ ∃ v ∈ vs.take i ++ vs.drop (i + 1), x ∈ v.hiddenAdt) ∧
      (∀ x, (∃ v ∈ vs.set i new, x ∈ v.hiddenAdt) ↔
        x ∈ new.hiddenAdt ∨ ∃ v ∈ vs.take i ++ vs.drop (i + 1), x ∈ v.hiddenAdt) ∧
      (vs.map Value.retained).sum =
        old.retained + ((vs.take i ++ vs.drop (i + 1)).map Value.retained).sum ∧
      ((vs.set i new).map Value.retained).sum =
        new.retained + ((vs.take i ++ vs.drop (i + 1)).map Value.retained).sum := by
  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hold : vs[i] = old := (List.getElem?_eq_some_iff.mp hget).2
  have hvs : vs = vs.take i ++ old :: vs.drop (i + 1) := by
    rw [← hold]
    conv => lhs; rw [← List.set_getElem_self vs i hi]
    rw [List.set_eq_take_append_cons_drop, if_pos hi]
  have hset : vs.set i new = vs.take i ++ new :: vs.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, if_pos hi]
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · conv => lhs; rw [hvs]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨v, hv | rfl | hv, hx⟩
      · exact Or.inr ⟨v, Or.inl hv, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨v, Or.inr hv, hx⟩
    · rintro (hx | ⟨v, hv | hv, hx⟩)
      · exact ⟨old, Or.inr (Or.inl rfl), hx⟩
      · exact ⟨v, Or.inl hv, hx⟩
      · exact ⟨v, Or.inr (Or.inr hv), hx⟩
  · rw [hset]
    simp only [List.mem_append, List.mem_cons]
    constructor
    · rintro ⟨v, hv | rfl | hv, hx⟩
      · exact Or.inr ⟨v, Or.inl hv, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨v, Or.inr hv, hx⟩
    · rintro (hx | ⟨v, hv | hv, hx⟩)
      · exact ⟨new, Or.inr (Or.inl rfl), hx⟩
      · exact ⟨v, Or.inl hv, hx⟩
      · exact ⟨v, Or.inr (Or.inr hv), hx⟩
  · conv => lhs; rw [hvs]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [add_left_comm]
  · rw [hset]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [add_left_comm]

/-- A write whose replacement keeps the hidden lifetimes of the replaced subvalue keeps the
    hidden lifetimes of the whole value. -/
theorem Write.hiddenGrows {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (h : Value.HiddenGrows old new) : Value.HiddenGrows source target := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact h
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | resLoan hv hP hout hinner ih
  | cyclicResLoan hv hP hout hinner ih =>
      subst_vars
      exact Value.HiddenGrows.wrap (by simp only [Value.hiddenAdt])
        (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [Value.retained]) (ih (hread.after_child rfl) h)
  | @activatedResLoan _ _ _ _ _ _ _ _ _ _ _ _ ηs hv hP hout hinner ih =>
      subst_vars
      exact Value.HiddenGrows.step (C := fun _ => False) (R := ↑ηs)
        (fun x => by simp only [Value.hiddenAdt, or_false])
        (fun x => by simp only [Value.hiddenAdt, or_false])
        (by simp only [Value.retained]) (by simp only [Value.retained])
        (ih (hread.after_child rfl) h)
  | @ghost _ _ _ _ _ ηs _ _ hv hP hout hinner ih =>
      subst_vars
      exact Value.HiddenGrows.step (C := fun _ => False) (R := ↑ηs)
        (fun x => by simp only [Value.hiddenAdt, or_false])
        (fun x => by simp only [Value.hiddenAdt, or_false])
        (by simp only [Value.retained]) (by simp only [Value.retained])
        (ih (hread.after_child rfl) h)
  | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) h
      obtain ⟨h1, h2, h3, h4⟩ := listContext (new := v_i') hget
      exact Value.HiddenGrows.step
        (C := fun x => ∃ v ∈ vs.take i ++ vs.drop (i + 1), x ∈ Value.hiddenAdt v)
        (R := ((vs.take i ++ vs.drop (i + 1)).map Value.retained).sum)
        (fun x => by simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff,
          Finset.notMem_empty, false_or, h1 x])
        (fun x => by simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff,
          Finset.notMem_empty, false_or, h2 x])
        (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h3])
        (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h4]) hb
  | @fieldAdt _ _ _ υ_f υ' _ _ _ _ _ υs ηs f _ _ hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) h
      obtain ⟨h1, h2, h3, h4⟩ := listContext (new := υ') hget
      exact Value.HiddenGrows.step
        (C := fun x => (∃ v ∈ υs.take f ++ υs.drop (f + 1), x ∈ Value.hiddenAdt v) ∨
          x ∈ ηs.toFinset)
        (R := ((υs.take f ++ υs.drop (f + 1)).map Value.retained).sum)
        (fun x => by simp only [Value.hiddenAdt, Finset.mem_union,
          Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty, false_or, h1 x, or_assoc])
        (fun x => by simp only [Value.hiddenAdt, Finset.mem_union,
          Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty, false_or, h2 x, or_assoc])
        (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h3])
        (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h4]) hb

private theorem tuple_cons_hiddenAdt (b : Value) (m : List Value) (x : Lifetime) :
    x ∈ (Value.tuple (b :: m)).hiddenAdt ↔ x ∈ b.hiddenAdt ∨ x ∈ (Value.tuple m).hiddenAdt := by
  simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty, false_or,
    List.mem_cons, exists_eq_or_imp]

private theorem tuple_cons_retained (b : Value) (m : List Value) :
    (Value.tuple (b :: m)).retained = b.retained + (Value.tuple m).retained := by
  simp only [Value.retained, Values.foldl_retained_eq, List.map_cons, List.sum_cons, zero_add]

/-- A tuple whose components keep their hidden lifetimes keeps them. -/
theorem Value.HiddenGrows.tuple {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.HiddenGrows vs[i] (vs'[i]'(hlen ▸ hi))) :
    Value.HiddenGrows (.tuple vs) (.tuple vs') := by
  induction vs generalizing vs' with
  | nil =>
      cases vs' with
      | nil => exact .refl _
      | cons _ _ => simp at hlen
  | cons a l ih =>
      cases vs' with
      | nil => simp at hlen
      | cons a' l' =>
          have hlen' : l.length = l'.length := by simpa using hlen
          have hl : Value.HiddenGrows (.tuple l) (.tuple l') :=
            ih hlen' (fun i hi => by
              have := h (i + 1) (by simp only [List.length_cons]; omega)
              simpa only [List.getElem_cons_succ] using this)
          have ha : Value.HiddenGrows a a' := by
            have := h 0 (by simp only [List.length_cons]; omega)
            simpa only [List.getElem_cons_zero] using this
          refine Value.HiddenGrows.trans (b := .tuple (a' :: l)) ?_ ?_
          · exact Value.HiddenGrows.step (C := fun x => x ∈ (Value.tuple l).hiddenAdt)
              (R := (Value.tuple l).retained) (tuple_cons_hiddenAdt a l)
              (tuple_cons_hiddenAdt a' l) (tuple_cons_retained a l) (tuple_cons_retained a' l) ha
          · exact Value.HiddenGrows.step (C := fun x => x ∈ a'.hiddenAdt) (R := a'.retained)
              (fun x => (tuple_cons_hiddenAdt a' l x).trans or_comm)
              (fun x => (tuple_cons_hiddenAdt a' l' x).trans or_comm)
              ((tuple_cons_retained a' l).trans (add_comm _ _))
              ((tuple_cons_retained a' l').trans (add_comm _ _)) hl

/-- Replacing one component of a tuple by a value keeping its hidden lifetimes keeps them. -/
theorem Value.HiddenGrows.tuple_set {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (h : Value.HiddenGrows old new) :
    Value.HiddenGrows (.tuple vs) (.tuple (vs.set i new)) :=
  Value.HiddenGrows.tuple (by simp only [List.length_set]) (fun j hj => by
    by_cases hji : j = i
    · subst hji
      have hold : vs[j] = old := (List.getElem?_eq_some_iff.mp hget).2
      simp only [List.getElem_set_self, hold]
      exact h
    · simp only [List.getElem_set_ne (Ne.symm hji)]
      exact .refl _)

/-- The elements of a list linked step by step by `HiddenGrows`: the first to the `k`-th. -/
private theorem Value.HiddenGrows.chain {vl : List Value}
    (h : ∀ i (hi : i + 1 < vl.length), Value.HiddenGrows vl[i] vl[i + 1]) :
    ∀ k (hk : k < vl.length), Value.HiddenGrows (vl[0]'(by omega)) vl[k] := by
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih => intro hk; exact (ih (by omega)).trans (h k hk)

/-- Retained-list wrappers (ARL, GH) around values keeping their hidden lifetimes. -/
theorem Value.HiddenGrows.retainedWrap {cs ct ps pt : Value} (ηs : List Lifetime)
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained + ↑ηs) (hrt : pt.retained = ct.retained + ↑ηs)
    (h : Value.HiddenGrows cs ct) : Value.HiddenGrows ps pt :=
  Value.HiddenGrows.step (C := fun _ => False) (R := ↑ηs)
    (fun x => by simp only [hs, or_false]) (fun x => by simp only [ht, or_false]) hrs hrt h

theorem Value.HiddenGrows.activatedResLoan {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : BC.Value} {v w : Value} {ηs : List Lifetime}
    (h : Value.HiddenGrows v w) :
    Value.HiddenGrows (.activatedResLoan α τ_p τ_c β τ_f v ηs)
      (.activatedResLoan α' τ'_p τ'_c β' τ'_f w ηs) :=
  .retainedWrap ηs (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (by simp only [Value.retained]) h

theorem Value.HiddenGrows.activatedResLoan_ghost {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {v w : Value} {ηs : List Lifetime}
    (h : Value.HiddenGrows v w) :
    Value.HiddenGrows (.activatedResLoan α τ_p τ_c β τ_f v ηs) (.ghost w ηs) :=
  .retainedWrap ηs (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (by simp only [Value.retained]) h

theorem Value.HiddenGrows.ghost {v w : Value} {ηs : List Lifetime}
    (h : Value.HiddenGrows v w) : Value.HiddenGrows (.ghost v ηs) (.ghost w ηs) :=
  .retainedWrap ηs (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (by simp only [Value.retained]) h

theorem Value.HiddenGrows.adt {T : String} {n : Nat} {cons cons' : Bool}
    {αs? αs'? : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {vs vs' : List Value} {ηs : List Lifetime}
    (h : Value.HiddenGrows (.tuple vs) (.tuple vs')) :
    Value.HiddenGrows (.adt T n cons αs? τs vs ηs) (.adt T n cons' αs'? τs' vs' ηs) :=
  Value.HiddenGrows.step (C := fun x => x ∈ ηs.toFinset) (R := 0)
    (fun x => by simp only [Value.hiddenAdt, Finset.mem_union])
    (fun x => by simp only [Value.hiddenAdt, Finset.mem_union])
    (by simp only [Value.retained, add_zero]) (by simp only [Value.retained, add_zero]) h

/-- One level of context with a fresh replacement: the parent adds at most what the child
    adds to the hidden lifetimes, when every ADT hidden lifetime the child target shares with
    the context `C` is already one of the child source. -/
theorem Value.hiddenOf_level_le {cs ct ps pt : Value} {C : Lifetime → Prop}
    [DecidablePred C] {R : Multiset Lifetime}
    (hs : ∀ x, x ∈ ps.hiddenAdt ↔ x ∈ cs.hiddenAdt ∨ C x)
    (ht : ∀ x, x ∈ pt.hiddenAdt ↔ x ∈ ct.hiddenAdt ∨ C x)
    (hrs : ps.retained = cs.retained + R) (hrt : pt.retained = ct.retained + R)
    (hfresh : ∀ x, x ∈ ct.hiddenAdt → C x → x ∈ cs.hiddenAdt) :
    ∀ γ, ps.hiddenOf.count γ + ct.hiddenOf.count γ ≤ pt.hiddenOf.count γ + cs.hiddenOf.count γ := by
  intro γ
  rw [count_hiddenOf, count_hiddenOf, count_hiddenOf, count_hiddenOf, ite_or_eq_max (hs γ),
    ite_or_eq_max (ht γ), hrs, hrt, Multiset.count_add, Multiset.count_add]
  have hao := ite_le_one (γ ∈ cs.hiddenAdt)
  have han := ite_le_one (γ ∈ ct.hiddenAdt)
  have hc := ite_le_one (C γ)
  have hf : (if γ ∈ ct.hiddenAdt then 1 else 0 : Nat) = 0 ∨ (if C γ then 1 else 0 : Nat) = 0 ∨
      (if γ ∈ cs.hiddenAdt then 1 else 0 : Nat) = 1 := by
    by_cases hct : γ ∈ ct.hiddenAdt
    · by_cases hC : C γ
      · exact Or.inr (Or.inr (if_pos (hfresh γ hct hC)))
      · exact Or.inr (Or.inl (if_neg hC))
    · exact Or.inl (if_neg hct)
  omega

/-- The context of a single-child wrapper (no hidden list, no retained list of its own). -/
theorem Value.hiddenOf_level_wrap {cs ct ps pt : Value}
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained) (hrt : pt.retained = ct.retained) :
    ∀ γ, ps.hiddenOf.count γ + ct.hiddenOf.count γ ≤ pt.hiddenOf.count γ + cs.hiddenOf.count γ := by
  intro γ
  simp only [Value.hiddenOf, hs, ht, hrs, hrt]
  omega

/-- The budget shift of a single-child wrapper (no hidden list, no retained list of its own)
    restricted to the child. -/
theorem LftMultiset.ShiftLe.unwrap {Y Y' : Multiset Lifetime} {cs ct ps pt : Value}
    (h : LftMultiset.ShiftLe Y Y' ps.hiddenOf pt.hiddenOf)
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained) (hrt : pt.retained = ct.retained) :
    LftMultiset.ShiftLe Y Y' cs.hiddenOf ct.hiddenOf :=
  h.child (Value.hiddenOf_level_wrap hs ht hrs hrt)

/-- The budget shift of a wrapper with its own retained list `R` restricted to the child. -/
theorem LftMultiset.ShiftLe.unwrapR {Y Y' : Multiset Lifetime} {cs ct ps pt : Value}
    {R : Multiset Lifetime} (h : LftMultiset.ShiftLe Y Y' ps.hiddenOf pt.hiddenOf)
    (hs : ps.hiddenAdt = cs.hiddenAdt) (ht : pt.hiddenAdt = ct.hiddenAdt)
    (hrs : ps.retained = cs.retained + R) (hrt : pt.retained = ct.retained + R) :
    LftMultiset.ShiftLe Y Y' cs.hiddenOf ct.hiddenOf :=
  h.wrap (R := R) (by simp only [Value.hiddenOf, hs, hrs, add_assoc])
    (by simp only [Value.hiddenOf, ht, hrt, add_assoc])

set_option hygiene false in
/-- The budget shift `hsh` of a single-child wrapper, restricted to the child. -/
local macro "shift_unwrap" : tactic => `(tactic|
  exact hsh.unwrap (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained]) (by simp only [Value.retained]))

/-- A budget covering the hidden lifetimes of a value covers those of a value with fewer. -/
theorem LftMultiset.cover_of_le {c p : Multiset Lifetime} {Y : Multiset Lifetime} (h : c ≤ p)
    (hcov : p ≤ Y) : c ≤ Y :=
  le_trans h hcov

set_option hygiene false in
/-- The budget coverage `hcov` of a single-child wrapper with the child's hidden lifetimes,
    restricted to the child. -/
local macro "cover_unwrap" : tactic => `(tactic|
  exact LftMultiset.cover_of_le
    (le_of_eq (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained])) hcov)

/-- A list sum after replacing one element. -/
private theorem list_sum_set_add {l : List (Multiset Lifetime)} {k : Nat} (hk : k < l.length)
    (a : Multiset Lifetime) : (l.set k a).sum + l[k] = l.sum + a := by
  induction l generalizing k with
  | nil => simp at hk
  | cons b l ih =>
      cases k with
      | zero =>
          simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero]
          ac_rfl
      | succ k =>
          simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
          have := ih (k := k) (by simpa using hk)
          rw [add_assoc, this, add_assoc]

/-- The budget split of a tuple or a constructor application whose `k`-th component is
    replaced: the other components keep their budgets, the `k`-th one is shifted by what its
    replacement adds. -/
theorem LftMultiset.ShiftLe.split {Y Y' : Multiset Lifetime} {ps pt cs ct : Multiset Lifetime}
    {Ys : List (Multiset Lifetime)} {k : Nat} (hk : k < Ys.length)
    (h : LftMultiset.ShiftLe Y Y' ps pt) (hsum : lftBudgetSum Ys ≤ Y)
    (hl : ∀ γ, ps.count γ + ct.count γ ≤ pt.count γ + cs.count γ) (hg : cs ≤ ct) :
    LftMultiset.ShiftLe Ys[k] (Ys[k] + (ct - cs)) cs ct ∧
      lftBudgetSum (Ys.set k (Ys[k] + (ct - cs))) ≤ Y' := by
  refine ⟨fun γ => by
    have := Multiset.count_le_of_le γ hg
    simp only [Multiset.count_add, Multiset.count_sub]
    omega, Multiset.le_iff_count.mpr fun γ => ?_⟩
  have h1 := h γ
  have h2 := hl γ
  have h3 := Multiset.count_le_of_le γ hsum
  have h4 := Multiset.count_le_of_le γ hg
  have hset := congrArg (Multiset.count γ) (list_sum_set_add hk (Ys[k] + (ct - cs)))
  simp only [lftBudgetSum, Multiset.count_add, Multiset.count_sub] at h3 hset ⊢
  omega

/-- **LLBC^α value subtyping keeps the hidden lifetimes** (`HiddenGrows`): every rule keeps
    the ADT hidden lists and the retained lists of the values it keeps, and
    Subtype-ActivatedReservedLoan-Left moves the retained list `η⃗` of the activated loan to
    the ghost holder `GH(v₀, η⃗)`. -/
theorem Subtype.hiddenGrows {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') : Value.HiddenGrows v v' := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v v' _ => Value.HiddenGrows v v')
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ih₀.trans ih₁
  case refl =>
    intros
    subst_vars
    exact .refl _
  case literalValue | deadMutBorrow | shrBorrow | deadShrBorrow | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | activatedResBorrowRight | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype =>
    intros
    subst_vars
    exact .of_eq (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
  case mutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | activatedResBorrow | resLoan | box | botBotValue | ifThenElse
    | cyclicMutBorrow | cyclicResLoan =>
    intros
    subst_vars
    refine Value.HiddenGrows.wrap ?_ ?_ ?_ ?_ (by assumption)
    · simp only [Value.hiddenAdt]
    · simp only [Value.hiddenAdt]
    · simp only [Value.retained]
    · simp only [Value.retained]
  case fakeMutLoanDeadLeft | activatedResBorrowLeft | shrLoanDeadLeft =>
    intros
    subst_vars
    refine Value.HiddenGrows.wrap ?_ rfl ?_ rfl (by assumption)
    · simp only [Value.hiddenAdt]
    · simp only [Value.retained]
  case bot | virtualMutLoanRight | fakeMutLoanRight | shrLoanRight =>
    intros
    subst_vars
    refine Value.HiddenGrows.wrap rfl ?_ rfl ?_ (by assumption)
    · simp only [Value.hiddenAdt]
    · simp only [Value.retained]
  case activatedResLoan =>
    intros
    subst_vars
    exact Value.HiddenGrows.activatedResLoan (by assumption)
  case activatedResLoanLeft =>
    intros
    subst_vars
    exact Value.HiddenGrows.activatedResLoan_ghost (by assumption)
  case ghost =>
    intros
    subst_vars
    exact Value.HiddenGrows.ghost (by assumption)
  case activatedResLoanRight =>
    intros
    subst_vars
    exact .of_mono (by simp only [Value.hiddenAdt, subset_refl])
      (by simp only [Value.retained, Multiset.le_add_right])
  case virtualMutLoanDeadLeft =>
    intros
    subst_vars
    rename_i hlen _ _ ih
    refine Value.HiddenGrows.wrap ?_ rfl ?_ rfl (Value.HiddenGrows.chain
      (fun i hi => ih i (by rw [hlen] at hi; simp only [List.length_cons] at hi ⊢; omega))
      _ (by rw [hlen]; omega))
    · simp only [Value.hiddenAdt]
    · simp only [Value.retained]
  case tuple =>
    intros
    subst_vars
    rename_i hlen _ ih
    exact Value.HiddenGrows.tuple hlen ih
  case adt =>
    intros
    subst_vars
    rename_i hlen _ _ ih
    exact Value.HiddenGrows.adt (Value.HiddenGrows.tuple hlen ih)
  -- the forgettability cases (`motive_2 := True`)

/-- Retained values related by subtyping steps keep the hidden lifetimes. -/
theorem Value.ContentRel.hiddenGrows {v w : Value} (h : Value.ContentRel D Δ v w) :
    Value.HiddenGrows v w := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
      obtain ⟨_, _, _, hs⟩ := hs
      exact ih.trans hs.hiddenGrows

/-- A subtyped-value sequence keeps the hidden lifetimes (`Subtype.hiddenGrows`). -/
theorem subtypedValSequence.hiddenGrows {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v_f) : Value.HiddenGrows v v_f := by
  induction τs generalizing v Λ with
  | nil => subst h; exact .refl _
  | cons τ τs ih =>
      obtain ⟨v', hsub, _, _, hrest⟩ := h
      exact hsub.hiddenGrows.trans (ih hrest)

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.killSet Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.set {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Endable D Δ (Γ.killSet Alpha) vs)
    (hi : i < vs.length)
    (hv : v.Endable D Δ (Γ.killSet Alpha)) :
    Values.Endable D Δ (Γ.killSet Alpha) (vs.set i v) := by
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

theorem Value.Frozen.write
    {Γ : BC.LftCtx} {source old new target : Value}
    {P : PathElems}
    (hsource : source.Frozen Γ)
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnew : old.Frozen Γ → new.Frozen Γ) :
    target.Frozen Γ := by
  induction hwrite generalizing old with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ⟨ih hsource.1 (hread.after_child rfl) hnew, hsource.2⟩
  | resLoan hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        ih hsource.2.2.2.2.1 (hread.after_child rfl) hnew, hsource.2.2.2.2.2⟩
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih
  | cyclicResLoan hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ⟨hsource.1, hsource.2.1, ih hsource.2.2.1 (hread.after_child rfl) hnew, hsource.2.2.2⟩
  | ghost hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ih hsource (hread.after_child rfl) hnew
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
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1,
        ih hsource.2.2.2.2 hreadInner hnew⟩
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
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1, hsource.2.2.2.2.1,
        ih hsource.2.2.2.2.2 hreadInner hnew⟩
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

  | @fieldAdt _ _ _ _ _ _ _ _ _ _ vs _ index _ _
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
      obtain ⟨hvs, hfolded⟩ := hsource
      refine ⟨Values.Frozen.set hvs hi ?_, hfolded⟩
      refine ih ?_ hreadInner hnew
      have hcomponent := Values.Frozen.get hvs index hi
      rw [hget] at hcomponent
      exact hcomponent

/-- Writing a value whose BC image is *below* the one it replaces lowers the BC
    image of the whole value, at every index.

    Unlike `Value.EndWritePreserves.subtype` this needs no well-formedness of the
    replacement: `Value.toBC` reads only the head of each node the write rebuilds, and
    every rule that reassembles it — `Subtype-Box`, `-MutableBorrow`,
    `-MutableLoan`, `-SharedLoan`, `-Tuple`, `-Cons` — is covariant in the child
    alone. Only the annotations the write leaves unchanged (promises, constructor
    arguments) must be `well_formed`, which `source.AnnotationsWf` gives. -/
theorem Value.write_subtype_back {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC) (hsw : source.AnnotationsWf D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC := by
  revert hread hsw
  induction hwrite generalizing old Α with
  | @ifThenElse source new target current out s b τ_i_0 τ P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      have hsub : BC.Subtype D Δ.toBC Γ Α out.toBC current.toBC :=
        ih hback (hr.after_child rfl) (by simp only [Value.AnnotationsWf] at hsw; exact hsw.1)
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl (.refl rfl) hsub
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl hsub (.refl rfl)
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          simpa only [Value.toBC] using BC.SubtypeM.resLoan rfl rfl (.refl rfl) (.refl rfl)
            (.refl rfl) (ih hback (hr.after_child rfl)
              (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2.2.2))
            (.refl rfl)
  | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      exact .refl (by simp only [Value.toBC])
  | ghost hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      simpa only [Value.toBC] using ih hback (hr.after_child rfl)
        (by simpa only [Value.AnnotationsWf] using hsw)
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      cases vis with
      | false | true => exact .refl (by simp only [Value.toBC])
  | @base value replacement out projs hP hout =>
      intro hread _
      subst_vars
      have hold : old = value := Read.det hread (.base rfl rfl)
      subst old
      exact hback.of_empty_alpha
  | @var source new target inner out name P Q hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @derefBox source new target inner out P Q hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.box rfl rfl (ih hback hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p current out P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2))
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @fakeMutLoan source new target inner out α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl rfl) (ih hback hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @shrLoan source new target inner out vis ℓ α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      cases vis with
      | false =>
          simpa only [Value.toBC] using ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw)
      | true =>
          simpa only [Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl) (ih hback hreadInner
                (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @fieldTuple source new target component out vs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw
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
          ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw _ (List.mem_of_getElem? hlookup))
      · exact .refl (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hji h.symm)])
  | @fieldAdt source new target component out T n? cons αs τs vs ηs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases cons with
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some lfts => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2 _ (List.mem_of_getElem? hlookup))
          · exact .refl (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])

private theorem Value.AnnotationsWf.child {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {v c : Value} {e : PathElem} (h : v.AnnotationsWf D δ) (hc : v.childAt e = some c) :
    c.AnnotationsWf D δ :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- One step of `Value.HardCovered.write`: a node rebuilt around one rewritten child,
    with the same head and a BC image below the old one, stays covered. -/
private theorem Value.HardCovered.step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' c c' : Value} {e : PathElem}
    (hsrc : BC.Subtype D Δ.toBC Γ ∅ n'.toBC n.toBC)
    (hhead : n.HardHeadLive Γ → n'.HardHeadLive Γ)
    (hchild : n.childAt e = some c) (hchild' : n'.childAt e = some c')
    (hother : ∀ e' c'', n'.childAt e' = some c'' → e' ≠ e → n.childAt e' = some c'')
    (hc : c.HardCovered D Δ Γ → c'.HardCovered D Δ Γ)
    (hn : n.HardCovered D Δ Γ) : n'.HardCovered D Δ Γ := by
  cases hn with
  | source hsub hend hvalid => exact .source (hsrc.trans hsub) hend hvalid
  | node hh hch =>
      refine .node (hhead hh) fun e' c'' hc'' => ?_
      by_cases he : e' = e
      · subst he
        rw [hchild'] at hc''
        cases hc''
        exact hc (hch _ c hchild)
      · exact hch e' c'' (hother e' c'' hc'' he)

/-- **Writes keep a value covered by endable sources**, when the written value is
    BC-below the one it replaces and is itself covered whenever the replaced value is
    covered through its children. -/
theorem Value.HardCovered.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {old : Value} :
    ∀ {root root' : Value} {P : PathElems} {new : Value}, Write root P new root' →
      BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC →
      (old.HardHeadLive Γ → (∀ e c, old.childAt e = some c → c.HardCovered D Δ Γ) →
        new.HardCovered D Δ Γ) →
      Read root P old → root.AnnotationsWf D Δ.toBC → root.HardCovered D Δ Γ →
      root'.HardCovered D Δ Γ := by
  intro root root' P new hw
  induction hw with
  | base hP hout =>
      intro hback hnew hread _ hcov
      subst hP hout
      cases hread with
      | base _ h =>
          subst h
          cases hcov with
          | source hsub hend hvalid => exact .source (hback.trans hsub) hend hvalid
          | node hh hch => exact hnew hh hch
      | var _ hP | derefBox _ hP | derefMutBorrow _ hP | cyclicMutBorrow _ hP
      | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
      | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
      | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP
      | ifThenElse _ hP | ghost _ hP => cases hP
  | var hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.var rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | var => exact absurd rfl he
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .var) rfl) hc) hcov
  | derefBox hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.derefBox rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .deref) rfl) hc) hcov
  | derefMutBorrow hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.derefMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .deref) rfl) hc) hcov
  | cyclicMutBorrow hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.cyclicMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | cycle => exact absurd rfl he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .cycle) rfl) hc) hcov
  | virtualMutLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.virtualMutLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | fakeMutLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.fakeMutLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | bot hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.bot rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .bot) rfl) hc) hcov
  | shrLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.shrLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | activatedResBorrow hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.activatedResBorrow rfl rfl rfl hw) hback hann) id rfl
        rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | resLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.resLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | activatedResLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.activatedResLoan rfl rfl rfl hw) hback hann) id rfl
        rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | ghost hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.ghost rfl rfl rfl hw) hback hann) id rfl
        rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | cyclicResLoan hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.cyclicResLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) hcov
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.fieldTuple rfl hi rfl rfl hw) hback hann) id
        (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) hc) hcov
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.fieldAdt rfl hi rfl rfl hw) hback hann) id
        (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) hc) hcov
  | ifThenElse hv hP hout hw ih =>
      intro hback hnew hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.ifThenElse rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | ifThenElse => exact absurd rfl he
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (fun hc => ih hback hnew (hread.after_child rfl)
          (hann.child (e := .ifThenElse) rfl) hc) hcov

/-- Writing a value whose BC image is *above* the one it replaces raises the BC
    image of the whole value, at every index (the mirror of
    `Value.write_subtype_back`). -/
theorem Value.write_subtype_forward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hfwd : BC.Subtype D Δ.toBC Γ ∅ old.toBC new.toBC) (hsw : source.AnnotationsWf D Δ.toBC) :
    BC.Subtype D Δ.toBC Γ Α source.toBC target.toBC := by
  revert hread hsw
  induction hwrite generalizing old Α with
  | @ifThenElse source new target current out s b τ_i_0 τ P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      have hsub : BC.Subtype D Δ.toBC Γ Α current.toBC out.toBC :=
        ih hfwd (hr.after_child rfl) (by simp only [Value.AnnotationsWf] at hsw; exact hsw.1)
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, if_false] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl (.refl rfl) hsub
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl hsub (.refl rfl)
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      cases res with
      | false =>
          cases vis with
          | false => exact .refl (by simp only [Value.toBC])
          | true => exact .refl (by simp only [Value.toBC])
      | true =>
          simpa only [Value.toBC] using BC.SubtypeM.resLoan rfl rfl (.refl rfl) (.refl rfl)
            (.refl rfl) (ih hfwd (hr.after_child rfl)
              (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2.2.2))
            (.refl rfl)
  | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      exact .refl (by simp only [Value.toBC])
  | ghost hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      simpa only [Value.toBC] using ih hfwd (hr.after_child rfl)
        (by simpa only [Value.AnnotationsWf] using hsw)
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      cases vis with
      | false | true => exact .refl (by simp only [Value.toBC])
  | @base value replacement out projs hP hout =>
      intro hread _
      subst_vars
      have hold : old = value := Read.det hread (.base rfl rfl)
      subst old
      exact hfwd.of_empty_alpha
  | @var source new target inner out name P Q hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @derefBox source new target inner out P Q hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.box rfl rfl (ih hfwd hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p current out P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2))
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @fakeMutLoan source new target inner out α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simpa only [Value.toBC] using
        BC.SubtypeM.mutLoan rfl rfl (.refl rfl) (ih hfwd hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .refl (by simp only [Value.toBC])
  | @shrLoan source new target inner out vis ℓ α P Q
      hsource hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      cases vis with
      | false =>
          simpa only [Value.toBC] using ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw)
      | true =>
          simpa only [Value.toBC] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl) (ih hfwd hreadInner
                (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @fieldTuple source new target component out vs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw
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
          ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw _ (List.mem_of_getElem? hlookup))
      · exact .refl (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hji h.symm)])
  | @fieldAdt source new target component out T n? cons αs τs vs ηs index P Q
      hsource hlookup hP htarget hinner ih =>
      intro hread hsw
      subst source
      subst P
      subst target
      obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent := Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases cons with
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some lfts => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2 _ (List.mem_of_getElem? hlookup))
          · exact .refl (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])

/-- The growth of the hidden lifetimes along a write path restricts to the path below a child. -/
theorem growPath_child {source child new : Value} {e : PathElem} {P : PathElems}
    {S : Multiset Lifetime} (hch : source.childAt e = some child)
    (h : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = e :: P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S) :
    ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read child Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S :=
  fun hrc hQR hwc => h (Read.cons_iff.mpr ⟨_, hch, hrc⟩) (by rw [List.cons_append, hQR]) hwc

/-- The transport form of `Value.endWrite_preserves`: the replacement's
    well-formedness and forgettability are supplied *relative to the replaced
    value*, at whatever index the write position turns out to carry.

    The `∅`-indexed form (`Value.endWrite_preserves`, below) is the special
    case where the replacement is well formed outright; it is unavailable when
    the write lands inside a live visible shared loan, since the replacement is
    then only well formed at the accumulated index.

    The typings re-established along the write path need the write to keep the hidden
    lifetimes of the replaced value. Writes that drop a retained value but keep its BC
    image (ReorgEnd-MutableBorrow-Kill writes `DMB(∅, τ_(p,0), τ_p, sharedCore(v_c),
    toBC(v_c))`) do not, and the typing of an enclosing retained value can then fail
    (reports/exadt-proof-progress.md, session 2026-10-26h).

    The Forgettable-Tuple / -Adt cases of `forgettableU` use two more facts: the replacement's
    image adds only lifetimes that are not live hidden ones (`hnewBC`), and the hidden lifetimes
    of the written value are live hidden lifetimes (`hsrcHidden`; at a root, from `hiddenSub`
    and Reorg-EndLifetimes' premise `Α ∩ hidden(Γ) = ∅`, `Env.ReorgInvariant.hiddenOf_live`). -/
private theorem Value.endWrite_preserves_transport_var {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.killSet Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt (Γ.killSet Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt (Γ.killSet Alpha) Α source P) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Value.alphaAt (Γ.killSet Alpha) Α source P) Α' old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      PathElem.var ∈ P →
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ source.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hsrcHidden : source.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead := by
  revert hsourceWf hsourceEndable hread hnewWf hnewForget
    hnewEndable hnewFrozen hnewSubtype hnewOrigin hsrcVal hnewVal hnewHidden hnewFresh hnewBC
    hsrcHidden hleaf hgrowP
  induction hwrite generalizing old hidden Α allowDead with
  | @ifThenElse source new target current out s b τ_i_0 τ P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hread := hr.after_child (show Value.childAt _ .ifThenElse = some current from rfl)
      have hnfr' := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      simp only [Value.Endable] at hend
      have hpres := ih hwf.1 (fun h => (hend h).1) hread hnw hnf hne hnfr' hns hno hsv.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .ifThenElse) rfl) hlf (growPath_child (e := .ifThenElse) rfl hgP)
      have hcompat := (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).trans hwf.2.2.1
      refine ⟨⟨hpres.wellFormed, hwf.2.1, hcompat, hwf.2.2.2⟩, ?_, ?_, ?_, ?_⟩
      · intro h
        simp only [Value.Endable]
        exact ⟨hpres.endable h, (hend h).2⟩
      · cases b with
        | false =>
            simpa only [Value.toBC, Bool.false_eq_true, if_false] using BC.SubtypeM.ifThenElse
              (D := D) (Δ := Δ.toBC) (Γ := Γ.killSet Alpha) (Α := Α)
              (s := s) rfl rfl (.refl rfl) hpres.subtype
        | true =>
            simpa only [Value.toBC, if_true] using BC.SubtypeM.ifThenElse
              (D := D) (Δ := Δ.toBC) (Γ := Γ.killSet Alpha) (Α := Α)
              (s := s) rfl rfl hpres.subtype (.refl rfl)
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨hc, ht⟩ := hf.ifThenElse_inv
        have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
        exact .ifThenElse rfl
          (hpres.forgettable (hside.descend (fun h => h.1)) hshC (by cover_unwrap) hYH hc)
          (ht.mono_budget (hshC.mono (hw.hiddenGrows hread hgr).le))
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | ifThenElse hv hc ht =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            exact .ifThenElse rfl
              (hpres.forgettableU hΓe hCH hUH (hside.descend (fun h => h.1)) hshC (by cover_unwrap) hc) ht
        | _ => simp only [reduceCtorEq] at *
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.2.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hno hsv.2.2.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      have hsubF := hpres.subtype
      have hcompat := (hsubF.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).trans hwf.2.2.2.2.1
      have hsub : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ out.toBC current.toBC :=
        Value.write_subtype_back hread hw hns hwf.2.2.2.1.annotationsWf
      refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hpres.wellFormed, hcompat,
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, ?_, hwf.2.2.2.2.2.2.2.2⟩, ?_, ?_, ?_, ?_⟩
      · intro hhidden
        obtain ⟨hd, hty, hf⟩ := hwf.2.2.2.2.2.2.2.1 hhidden
        have hsideC : ForgetSide Γ Alpha out.hiddenOf.toFinset
            (BC.LftSet.filterLe (Γ.killSet Alpha) (some a₀) Α)
            (BC.LftSet.filterLe (Γ.killSet Alpha) (some a₀) Α) current := .tied
        exact ⟨hd, HasType.endWrite_back hD hlf hno hnb (BC.Ctx.Le.refl _) (hwf.2.2.2.1.weak hD)
          (Value.hiddenSub_child hsH (e := .loan) rfl) hty hread hw
          (growPath_child (e := .loan) rfl hgP),
          hpres.forgettable hsideC (.root _ _) le_rfl (Value.hiddenSub_child hsH (e := .loan) rfl) hf⟩
      · intro hvisible
        have hsrc := hend hvisible
        simp only [Value.Endable] at hsrc ⊢
        refine ⟨hsrc.1, ?_⟩
        intro hvis
        have hc := hsrc.2 hvis
        have hcurrent := ih (hidden := false) hwf.2.2.2.1 (fun _ => hc.1)
          hread hnw hnf hne hnfr hns hno hsv.2.2.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
        refine ⟨hcurrent.endable rfl, ?_⟩
        intro hd
        have hov : out.AllValidLifetimes Γv := Value.AllValidLifetimes.write hsv.2.2.2.2.1 hw hnv
        exact BC.Subtype.selfBot_of_subtype hD
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hcompat.symm, hwf.2.2.2.2.2.2.2.2.2.1,
            (hpres.wellFormed.weak hD).toBCWF, lftVar_LC_bind α []⟩)
          (.mutBorrow rfl rfl (.refl rfl) (.refl rfl)
            (hsub.mono_alpha (Finset.empty_subset _))) (hc.2 hd)
      · cases res with
        | false =>
            cases vis with
            | false => exact .refl (by simp only [Value.toBC])
            | true => exact .refl (by simp only [Value.toBC])
        | true =>
            simpa only [Value.toBC] using
              BC.SubtypeM.resLoan (Α := Α) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
                (hsub.mono_alpha (Finset.empty_subset _)) (.refl rfl)
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        cases hf with
        | resLoan hv hY₁ hcs hty _ hcurrent hfuture =>
            cases hv
            have hhid : current.hiddenOf ≤ out.hiddenOf := (hw.hiddenGrows hread hgr).le
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            exact .resLoan rfl (le_trans hY₁ (hshC.mono hhid)) hcs (Chain.cons_kill_subtype hsub hty)
              (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
              (hpres.forgettable (hside.descend_filterLe (fun h => h.2.2.2.2.1)) hshC
                (by cover_unwrap) hYH hcurrent)
              (hfuture.mono_budget (hshC.mono hhid))
        | _ => simp only [reduceCtorEq] at *
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | resLoan hv hY₁ hcs hty hnfs hcurrent hfuture =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            have hcur := avoid_of_noForbidden_kill_withConsumed hnfs
            have hout := Write.out_avoid hw hread hnb hCH hcur
            refine .resLoan rfl hY₁ hcs ?_ (noForbidden_kill_withConsumed hout)
              (hpres.forgettableU hΓe hCH hUH (hside.descend_filterLe hΓe (fun h => h.2.2.2.2.1)) hshC
                (by cover_unwrap) hcurrent) hfuture
            exact Chain.cons
              ((Value.write_origin_back (Α := ∅) hread hw hno hwf.2.2.2.1.annotationsWf).kill hΓe
                hCH (fun c hc => ⟨hout c hc, hcur c hc⟩) _) hty
        | _ => simp only [reduceCtorEq] at *
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) (Α := Α_c) hwf.2.2.2.1 (by intro he; cases he)
        hread (fun {mode} hm => hnw (fun _ => hm rfl)) hnf hne hnfr hns hno hsv.2.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      have hsideC : ForgetSide Γ Alpha out.hiddenOf.toFinset Α_c Α_c current := .tied
      refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hpres.wellFormed,
        hpres.forgettable hsideC (.root _ _) le_rfl (Value.hiddenSub_child hsH (e := .loan) rfl) hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
        (by simpa only [Value.Endable] using hend), ?_, ?_, ?_⟩
      · cases vis with
        | false | true => exact .refl (by simp only [Value.toBC])
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        cases hf with
        | cyclicResLoan hv hfuture =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            exact .cyclicResLoan rfl (hfuture.mono_budget (hshC.mono (hw.hiddenGrows hread hgr).le))
        | _ => simp only [reduceCtorEq] at *
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | cyclicResLoan hv hfuture =>
            cases hv
            exact .cyclicResLoan rfl hfuture
        | _ => simp only [reduceCtorEq] at *
  | @activatedResLoan source new target current out α β p c f P Q ηs hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hno hsv.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      refine ⟨⟨hwf.1, hwf.2.1, hpres.wellFormed, HasType.endWrite_back hD hlf hno hnb
          (BC.Ctx.Le.refl _) (hwf.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl)
          hwf.2.2.2 hread hw (growPath_child (e := .loan) rfl hgP)⟩,
        (by simpa only [Value.Endable] using hend), .refl (by simp only [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        cases hf with
        | activatedResLoan hv hnf hloan hcurrent =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf :=
              hsh.unwrapR (R := ↑ηs) (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained]) (by simp only [Value.retained])
            exact .activatedResLoan rfl hnf
              (hloan.mono_budget (hshC.mono (hw.hiddenGrows hread hgr).le))
              (hpres.forgettable (hside.descend fun h => h.2.2.1) hshC
                (LftMultiset.cover_of_le (by
                  simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
                  exact Multiset.le_add_right _ _) hcov) hYH hcurrent)
        | _ => simp only [reduceCtorEq] at *
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | activatedResLoan hv hnf hloan hcurrent =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf :=
              hsh.unwrapR (R := ↑ηs) (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained]) (by simp only [Value.retained])
            exact .activatedResLoan rfl hnf hloan
              (hpres.forgettableU hΓe hCH hUH (hside.descend fun h => h.2.2.1) hshC
                (LftMultiset.cover_of_le (by
                  simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
                  exact Multiset.le_add_right _ _) hcov) hcurrent)
        | _ => simp only [reduceCtorEq] at *
  | @ghost source new target current out ηs P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih hwf (by simpa only [Value.Endable] using hend)
        hread hnw hnf hne hnfr hns hno hsv hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      refine ⟨hpres.wellFormed, fun h => by simpa only [Value.Endable] using hpres.endable h,
        by simpa only [Value.toBC] using hpres.subtype, ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        cases hf with
        | ghost hv hcurrent =>
            cases hv
            exact .ghost rfl (hpres.forgettable (hside.descend fun h => h)
              (hsh.unwrapR (R := ↑ηs) (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained]) (by simp only [Value.retained]))
              (LftMultiset.cover_of_le (by
                simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
                exact Multiset.le_add_right _ _) hcov) hYH hcurrent)
        | _ => simp only [reduceCtorEq] at *
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | ghost hv hcurrent =>
            cases hv
            exact .ghost rfl (hpres.forgettableU hΓe hCH hUH (hside.descend fun h => h)
              (hsh.unwrapR (R := ↑ηs) (by simp only [Value.hiddenAdt]) (by simp only [Value.hiddenAdt])
                (by simp only [Value.retained]) (by simp only [Value.retained]))
              (LftMultiset.cover_of_le (by
                simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
                exact Multiset.le_add_right _ _) hcov) hcurrent)
        | _ => simp only [reduceCtorEq] at *
  | @activatedResBorrow source new target current out α β p f P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hno hsv hnv hgr hfr hnb hsH hlf hgP
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hno hsv.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      refine ⟨⟨hwf.1, hpres.wellFormed, HasType.endWrite_back hD hlf hno hnb
          (BC.Ctx.Le.refl _) (hwf.2.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl)
          hwf.2.2 hread hw (growPath_child (e := .loan) rfl hgP)⟩,
        (by simpa only [Value.Endable] using hend), .refl (by simp only [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        cases hf with
        | activatedResBorrow hv htype hcurrent =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            exact .activatedResBorrow rfl
              (htype.mono_budget (hshC.mono (hw.hiddenGrows hread hgr).le))
              (hpres.forgettable (hside.descend fun h => h.2.2.1) hshC (by cover_unwrap) hYH hcurrent)
        | _ => simp only [reduceCtorEq] at *
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | activatedResBorrow hv htype hcurrent =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            exact .activatedResBorrow rfl htype
              (hpres.forgettableU hΓe hCH hUH (hside.descend fun h => h.2.2.1) hshC (by cover_unwrap)
                hcurrent)
        | _ => simp only [reduceCtorEq] at *
  | @base value replacement out projs hP htarget =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      /- The replacement is supplied at `∅`; `Α` at the write position is
         whatever the descent reached, and both obligations only grow with it. -/
      refine ⟨hnewWf (fun h => h) hsourceWf,
        fun hvisible => hnewEndable (hsourceEndable hvisible),
        hnewSubtype.of_empty_alpha, ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        exact hnewForget hside hsh hcov hYH hf
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        have hL : LeafCtx (Γ.killSet Alpha).toLftCtx (Γ.killSet Alpha).hidden
            ((BC.ExtLftCtx.ext Γe).withConsumed C) :=
          ⟨rfl, hΓe, hCH⟩
        exact (hlf.forgettableU hL hUH hf).mono_budget (hsh.add_sub hgr.le) le_rfl
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozenRoot := hnewFrozen (List.mem_cons_self ..)
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ⟩ :=
        hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (allowDead := true) hwfInner hsourceEndable
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .var) rfl) hlf (growPath_child (e := .var) rfl hgP)
      have houtType :
          HasType D Δ (Γ.killSet Alpha) Α out τ :=
        HasType.endWrite_back hD hlf hnewOrigin hnb (BC.Ctx.Le.refl _) (hwfInner.weak hD)
          (Value.hiddenSub_child hsH (e := .var) rfl) htype hreadInner hinner
          (growPath_child (e := .var) rfl hgP)
      have houtFrozen :
          out.FrozenValue (Γ.killSet Alpha) :=
        Value.Frozen.write hfrozen hreadInner hinner hnewFrozenRoot
      /- The obligation is at `∅` while the ambient index is `Α`, so it is
         transported structurally rather than through `Forgettable.of_toBC`. -/
      have houtForget : TyVarForget Δ name →
          Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅ false out := by
        intro hconstraint
        exact hpres.forgettable (ForgetSide.of_frozen hfrozen) (.root _ _) le_rfl (Value.hiddenSub_child hsH (e := .var) rfl)
          (hwfτ.2 hconstraint)
      refine ⟨⟨τ, hlookup, hpres.wellFormed, houtType, houtFrozen, hwfτ.1,
          houtForget⟩,
        by simpa only [Value.Endable] using hpres.endable,
        .refl (by simp only [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        exact .var rfl (Forgettable.var_inv hf)
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | var hv htv =>
            cases hv
            exact .var rfl htv
        | _ => simp only [reduceCtorEq] at *
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .deref) rfl) hlf (growPath_child (e := .deref) rfl hgP)
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.SubtypeM.box rfl rfl hpres.subtype, ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        exact .box rfl (hpres.forgettable (hside.descend id) (by shift_unwrap) (by cover_unwrap) hYH
          (Forgettable.box_inv hf))
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | box hv hin =>
            cases hv
            exact .box rfl
              (hpres.forgettableU hΓe hCH hUH (hside.descend id) (by shift_unwrap) (by cover_unwrap) hin)
        | _ => simp only [reduceCtorEq] at *
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv.2.2.2.2 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .deref) rfl) hlf (growPath_child (e := .deref) rfl hgP)
      have hsub0 : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ out.toBC current.toBC :=
        Value.write_subtype_back hreadInner hinner hnewSubtype hsourceWf.2.2.2.1.annotationsWf
      have hsub :
          BC.Subtype D Δ.toBC (Γ.killSet Alpha) Α
            (.mutBorrow α τ_p out.toBC)
            (.mutBorrow α τ_p current.toBC) :=
        .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
          (hsub0.mono_alpha (Finset.empty_subset _))
      have hshape :
          out.toBC.shape = τ_p.shape :=
        (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).toShape.trans
          hsourceWf.2.1.toShape
      have houtCompat : CompatType D out τ_p :=
        BC.Compat.ofShapeRec hpres.wellFormed.toBC hsourceWf.2.2.2.2.toL (hpres.wellFormed.weak hD).toBC_closed
          hsourceWf.2.2.2.2.closed hshape
      have houtEndable :
          hidden = false →
            (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p out).Endable
              D Δ (Γ.killSet Alpha) := by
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
            have houtInner : out.Endable D Δ (Γ.killSet Alpha) :=
              (ih (hidden := false) hsourceWf.2.2.2.1
                (fun _ => hsourceEnd.2) hreadInner hnewWf hnewForget
                hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv.2.2.2.2 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .deref) rfl) hlf (growPath_child (e := .deref) rfl hgP)).endable rfl
            simp only [Value.Endable]
            refine ⟨fun hpending => ?_, houtInner⟩
            exact BC.Subtype.trans hsub0 (hsourceEnd.1 hpending)
      refine
        ⟨⟨hsourceWf.1, houtCompat, hsourceWf.2.2.1, hpres.wellFormed, hsourceWf.2.2.2.2⟩,
          houtEndable, by simpa only [Value.toBC] using hsub, ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨Y₁, hY₁, hsub_cf, hinner_cf⟩ := Forgettable.mutBorrow_inv hf
        have hhid : current.hiddenOf ≤ out.hiddenOf := (hinner.hiddenGrows hreadInner hgr).le
        have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
        exact .mutBorrow rfl (le_trans hY₁ (hshC.mono hhid)) (Finset.inter_empty _)
          (Chain.cons_kill_subtype hsub0 hsub_cf) (by rw [BC.ExtLftCtx.kill_ext]; exact BC.ExtLftCtx.noForbidden_ext _ _)
          (hpres.forgettable (hside.descend_filterLe (fun h => h.2.2.2.2)) hshC (by cover_unwrap) hYH
            hinner_cf)
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | mutBorrow hv hY₁ hcs hsub_cf hnfs hinner_cf =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' current.hiddenOf out.hiddenOf := by shift_unwrap
            have hcur := avoid_of_noForbidden_kill_withConsumed hnfs
            have hout := Write.out_avoid hinner hreadInner hnb hCH hcur
            refine .mutBorrow rfl hY₁ hcs ?_ (noForbidden_kill_withConsumed hout)
              (hpres.forgettableU hΓe hCH hUH (hside.descend_filterLe hΓe (fun h => h.2.2.2.2)) hshC
                (by cover_unwrap) hinner_cf)
            exact Chain.cons
              ((Value.write_origin_back (Α := ∅) hreadInner hinner hnewOrigin
                hsourceWf.2.2.2.1.annotationsWf).kill hΓe hCH
                (fun c hc => ⟨hout c hc, hcur c hc⟩) _) hsub_cf
        | _ => simp only [reduceCtorEq] at *
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      /- A cyclic mutable borrow hides its retained value from BC, so the BC
         image is untouched by the write and both `Endable` (which only reads
         `β`, `τ_p`, `τ_c`) and the BC subtyping obligation are immediate. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) (Α := Α_c) (allowDead := true)
        hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen
        hnewSubtype hnewOrigin hsv.2.2.2.2.2.2 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .cycle) rfl) hlf (growPath_child (e := .cycle) rfl hgP)
      have houtType : HasType D Δ (Γ.killSet Alpha) ∅ out τ_c :=
        HasType.endWrite_back hD hlf hnewOrigin hnb (BC.Ctx.Le.refl _)
          (hsourceWf.2.2.2.1.weak hD) (Value.hiddenSub_child hsH (e := .cycle) rfl)
          hsourceWf.2.2.1 hreadInner hinner (growPath_child (e := .cycle) rfl hgP)
      refine
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtType, hpres.wellFormed,
            hsourceWf.2.2.2.2.1, hsourceWf.2.2.2.2.2⟩,
          fun hvisible => by
            simp only [Value.Endable] at hsourceEndable ⊢
            exact hsourceEndable hvisible,
          .refl (by simp [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨Y₁, hY₁, hsub_cf, hin_cf⟩ := Forgettable.cyclicMutBorrow_inv hf
        have hhid : inner.hiddenOf ≤ out.hiddenOf := (hinner.hiddenGrows hreadInner hgr).le
        have hshC : LftMultiset.ShiftLe Y Y' inner.hiddenOf out.hiddenOf := by shift_unwrap
        have hinH := Value.hiddenSub_child hsH (e := .cycle) rfl
        exact .cyclicMutBorrow rfl (le_trans hY₁ (hshC.mono hhid)) (Finset.inter_empty _) hsub_cf
          (hpres.forgettable ForgetSide.tied (LftMultiset.ShiftLe.add_own (hshC.mono hhid)) (Multiset.le_add_right _ _)
            (by rw [Multiset.toFinset_add]; exact Finset.union_subset hinH hYH) hin_cf)
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | cyclicMutBorrow hv hY₁ hcs hsub_cf hin_cf =>
            cases hv
            have hhid : inner.hiddenOf ≤ out.hiddenOf := (hinner.hiddenGrows hreadInner hgr).le
            have hshC : LftMultiset.ShiftLe Y Y' inner.hiddenOf out.hiddenOf := by shift_unwrap
            have hinH := Value.hiddenSub_child hsH (e := .cycle) rfl
            exact .cyclicMutBorrow rfl hY₁ hcs hsub_cf
              ((hpres.forgettableU hΓe hCH
                (by rw [Multiset.toFinset_add]; exact Finset.union_subset hinH hUH)
                ForgetSideE.tied (LftMultiset.ShiftLe.add_own (hshC.mono hhid)) (Multiset.le_add_right _ _) hin_cf).mono_budget
                le_rfl (add_le_add hhid le_rfl))
        | _ => simp only [reduceCtorEq] at *
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv.2.2.1 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      have hov : out.AllValidLifetimes Γv := Value.AllValidLifetimes.write hsv.2.2.1 hinner hnv
      have houtTyped :
          HasType D Δ ((Γ.killSet Alpha).kill (some α₀)) Α
            out τ_f :=
        HasType.endWrite_back hD hlf hnewOrigin hnb
          (by rw [LftCtx.kill_toLftCtx]; exact BC.Ctx.Le.kill_self (Γ.killSet Alpha) (some α₀))
          (hsourceWf.1.weak hD) (Value.hiddenSub_child hsH (e := .loan) rfl) hsourceWf.2.2.1
          hreadInner hinner (growPath_child (e := .loan) rfl hgP)
      have hsideV : ForgetSide Γ Alpha out.hiddenOf.toFinset Α Α inner := .tied
      have houtForget :
          Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) Α true out :=
        hpres.forgettable hsideV (.root _ _) le_rfl (Value.hiddenSub_child hsH (e := .loan) rfl)
          hsourceWf.2.2.2.2.1
      refine
        ⟨⟨hpres.wellFormed, hsourceWf.2.1, houtTyped,
            hsourceWf.2.2.2.1, houtForget,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          fun hvisible => by
            simpa only [Value.Endable] using hsourceEndable hvisible,
          .refl (by simp [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨hbc_cf, hinner_cf⟩ := Forgettable.virtualMutLoan_inv hf
        have hshC : LftMultiset.ShiftLe Y Y' inner.hiddenOf out.hiddenOf := by shift_unwrap
        exact .virtualMutLoan rfl
          (hbc_cf.mono_budget (hshC.mono (hinner.hiddenGrows hreadInner hgr).le))
          (hpres.forgettable (hside.descend (fun h => h.2.2.1)) hshC (by cover_unwrap) hYH
            hinner_cf)
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | virtualMutLoan hv hbc_cf hinner_cf =>
            cases hv
            have hshC : LftMultiset.ShiftLe Y Y' inner.hiddenOf out.hiddenOf := by shift_unwrap
            exact .virtualMutLoan rfl hbc_cf
              (hpres.forgettableU hΓe hCH hUH (hside.descend (fun h => h.2.2.1)) hshC (by cover_unwrap)
                hinner_cf)
        | _ => simp only [reduceCtorEq] at *
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih hsourceWf hsourceEndable
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv.2 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutLoan rfl rfl (.refl rfl) hpres.subtype, ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.fakeMutLoan_inv hf
        exact .fakeMutLoan rfl hallow_cf
          (hpres.forgettable (hside.descend (fun h => h.2)) (by shift_unwrap) (by cover_unwrap) hYH
            hinner_cf)
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | fakeMutLoan hv hallow_cf hinner_cf =>
            cases hv
            exact .fakeMutLoan rfl hallow_cf
              (hpres.forgettableU hΓe hCH hUH (hside.descend (fun h => h.2)) (by shift_unwrap)
                (by cover_unwrap) hinner_cf)
        | _ => simp only [reduceCtorEq] at *
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      have hpres := ih (hidden := true) hsourceWf.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .bot) rfl) hlf (growPath_child (e := .bot) rfl hgP)
      have hov : out.AllValidLifetimes Γv := Value.AllValidLifetimes.write (w := inner) hsv hinner hnv
      have hshape : out.toBC.shape = τ.shape :=
        (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).toShape.trans
          hsourceWf.2.1.toShape
      have houtCompat : CompatType D out τ :=
        BC.Compat.ofShapeRec hpres.wellFormed.toBC hsourceWf.2.2.2.toL (hpres.wellFormed.weak hD).toBC_closed
          hsourceWf.2.2.2.closed hshape
      have houtForget :
          Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) Α false out :=
        hpres.forgettable (Or.inr (Or.inr fun _ hβ => Or.inr hβ)) (.root _ _)
          le_rfl (Value.hiddenSub_child hsH (e := .bot) rfl) hsourceWf.1
      refine
        ⟨⟨houtForget, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .refl (by simp [Value.toBC]), ?_, ?_⟩
      · intro μ Α' Y Y' inside hside hsh hcov hYH hf
        exact .bot rfl
      · intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        exact .bot rfl
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      /- `Write-SharedLoan` enters the loan whatever its visibility; the index
         grows only for a *visible* one, and a hidden loan has no BC node at
         all, so the subtyping obligation is the payload's verbatim. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      simp only [Value.Endable] at hsourceEndable
      simp only [Value.WellFormed] at hsourceWf
      have hpres := ih (Α := if vis then insert α Α else Α) hsourceWf.2
        hsourceEndable hreadInner hnewWf hnewForget hnewEndable hnewFrozen
        hnewSubtype hnewOrigin hsv.2 hnv hgr (fun x hx hc => hfr x hx (by simpa only [Value.hiddenAdt] using hc)) hnb
          (Value.hiddenSub_child hsH (e := .loan) rfl) hlf (growPath_child (e := .loan) rfl hgP)
      have hforgetOut : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
          ForgetSide Γ Alpha Y'.toFinset Α Α' (.shrLoan vis ℓ α inner) →
          LftMultiset.ShiftLe Y Y' (Value.shrLoan vis ℓ α inner).hiddenOf
            (Value.shrLoan vis ℓ α out).hiddenOf →
          (Value.shrLoan vis ℓ α inner).hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside (.shrLoan vis ℓ α inner) →
          Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside (.shrLoan vis ℓ α out) := by
        intro μ Α' Y Y' inside hside hsh hcov hYH hf
        obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.shrLoan_inv hf
        refine .shrLoan rfl hallow_cf ?_
        cases vis with
        | false =>
            exact hpres.forgettable
              (by simpa only [Bool.false_eq_true, if_false] using
                hside.descend (fun h => h.2)) (by shift_unwrap) (by cover_unwrap) hYH hinner_cf
        | true =>
            simp only [if_true] at hpres ⊢
            exact hpres.forgettable (hside.descend_insert (fun h => h.2)) (by shift_unwrap)
              (by cover_unwrap) hYH hinner_cf
      have hforgetOutU : ∀ {Γe : BC.LftCtx} {C : Finset Lifetime} {μ : Option Lifetime}
          {Α' : BC.LftSet} {Y Y' U : Multiset Lifetime} {inside : Bool},
          BC.Ctx.Le (Γ.killSet Alpha) Γe →
          C ⊆ (Γ.killSet Alpha).hidden → U.toFinset ⊆ (Γ.killSet Alpha).hidden →
          ForgetSideE Γ Alpha Γe Y'.toFinset Α Α' (.shrLoan vis ℓ α inner) →
          LftMultiset.ShiftLe Y Y' (Value.shrLoan vis ℓ α inner).hiddenOf
            (Value.shrLoan vis ℓ α out).hiddenOf →
          (Value.shrLoan vis ℓ α inner).hiddenOf ≤ Y →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y U inside (.shrLoan vis ℓ α inner) →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y' U inside (.shrLoan vis ℓ α out) := by
        intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | shrLoan hv hallow_cf hinner_cf =>
            cases hv
            refine .shrLoan rfl hallow_cf ?_
            cases vis with
            | false =>
                exact hpres.forgettableU hΓe hCH hUH
                  (by simpa only [Bool.false_eq_true, if_false] using
                    hside.descend (fun h => h.2)) (by shift_unwrap) (by cover_unwrap) hinner_cf
            | true =>
                simp only [if_true] at hpres ⊢
                exact hpres.forgettableU hΓe hCH hUH (hside.descend_insert (fun h => h.2)) (by shift_unwrap)
                  (by cover_unwrap) hinner_cf
        | _ => simp only [reduceCtorEq] at *
      cases vis with
      | false =>
          simp only [Bool.false_eq_true, if_false] at hpres
          exact ⟨⟨hsourceWf.1, hpres.wellFormed⟩,
            by simpa only [Value.Endable] using hpres.endable,
            by simpa only [Value.toBC] using hpres.subtype,
            hforgetOut, hforgetOutU⟩
      | true =>
          simp only [if_true] at hpres
          refine ⟨⟨by simp, hpres.wellFormed⟩,
            by simpa only [Value.Endable] using hpres.endable, ?_, hforgetOut, hforgetOutU⟩
          simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using
            BC.SubtypeM.shrLoan rfl rfl (.refl rfl) hpres.subtype
  | @fieldTuple source new target component out vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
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
          Value.alphaAt (Γ.killSet Alpha) Α (Value.tuple vs) (PathElem.field index :: Q) =
            Value.alphaAt (Γ.killSet Alpha) Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin
        (hget ▸ Values.AllValidLifetimes.get hsv index hi) hnv hgr
        (fun x hx hc => hfr x hx
          (Read.hiddenAdt_subset (Read.fieldTuple rfl hlookup rfl (.base rfl rfl)) hc)) hnb
          (Value.hiddenSub_child hsH (e := .field index) (by simp only [Value.childAt]; exact hlookup)) hlf (growPath_child (e := .field index) (by simp only [Value.childAt]; exact hlookup) hgP)
      /- Forgettable-Tuple: the written component is transported in its own context (which
         consumes its siblings' binding budgets, unchanged), its funding budget shifted by
         what the write adds (`LftMultiset.ShiftLe.split`); the siblings keep their
         derivations. -/
      have hforgetU : ∀ {Γe : BC.LftCtx} {C : Finset Lifetime} {μ : Option Lifetime}
          {Α' : BC.LftSet} {Y Y' U : Multiset Lifetime} {inside : Bool},
          BC.Ctx.Le (Γ.killSet Alpha) Γe →
          C ⊆ (Γ.killSet Alpha).hidden → U.toFinset ⊆ (Γ.killSet Alpha).hidden →
          ForgetSideE Γ Alpha Γe Y'.toFinset Α Α' (.tuple vs) →
          LftMultiset.ShiftLe Y Y' (Value.tuple vs).hiddenOf
            (Value.tuple (vs.set index out)).hiddenOf →
          (Value.tuple vs).hiddenOf ≤ Y →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y U inside (.tuple vs) →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y' U inside (.tuple (vs.set index out)) := by
        intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | @tuple _ _ _ _ _ _ _ _ Ys Us hv hlenY hsumY hfund hlenU hsumU hUs hall =>
            cases hv
            have hiY : index < Ys.length := hlenY ▸ hi
            have hiU : index < Us.length := hlenU ▸ hi
            have hg : component.hiddenOf ≤ out.hiddenOf :=
              (hinner.hiddenGrows hreadInner hgr).le
            obtain ⟨h1, h2, h3, h4⟩ := listContext (new := out) hlookup
            have hl : ∀ γ, (Value.tuple vs).hiddenOf.count γ + out.hiddenOf.count γ ≤
                (Value.tuple (vs.set index out)).hiddenOf.count γ +
                  component.hiddenOf.count γ := by
              refine Value.hiddenOf_level_le
                (C := fun x => ∃ v ∈ vs.take index ++ vs.drop (index + 1), x ∈ Value.hiddenAdt v)
                (R := ((vs.take index ++ vs.drop (index + 1)).map Value.retained).sum)
                (fun x => by simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff,
                  Finset.notMem_empty, false_or, h1 x])
                (fun x => by simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff,
                  Finset.notMem_empty, false_or, h2 x])
                (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h3])
                (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h4]) ?_
              intro x hx hC
              rcases Finset.mem_union.mp (Write.hiddenAdt_subset_union hinner hreadInner hx) with
                hc | hn
              case inl => exact hc
              case inr =>
                have hxs : x ∈ (Value.tuple vs).hiddenAdt := by
                  simp only [Value.hiddenAdt, Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty,
                    false_or]
                  exact (h1 x).mpr (Or.inr hC)
                exact Read.hiddenAdt_subset hreadInner (hfr x hn hxs)
            obtain ⟨hshC, hsum'⟩ := LftMultiset.ShiftLe.split hiY hsh hsumY hl hg
            have hcovC : component.hiddenOf ≤ Ys[index] := by
              have h := hfund index hi hiY
              rw [hget] at h
              exact h
            have hYiY' : Ys[index] + (out.hiddenOf - component.hiddenOf) ≤ Y' := by
              have h := lftBudgetSum_ge
                (Ys := Ys.set index (Ys[index] + (out.hiddenOf - component.hiddenOf)))
                (i := index) (by simpa only [List.length_set] using hiY)
              simp only [List.getElem_set_self] at h
              exact h.trans hsum'
            have hsideC : ForgetSideE Γ Alpha Γe
                (Ys[index] + (out.hiddenOf - component.hiddenOf)).toFinset Α Α' component := by
              refine (hside.descend (fun h => ?_)).mono_budget
                (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hYiY'))
              simp only [Value.FrozenValue, Value.Frozen] at h ⊢
              have hc := Values.Frozen.get h index hi
              rw [hget] at hc
              exact hc
            refine .tuple (Ys := Ys.set index (Ys[index] + (out.hiddenOf - component.hiddenOf)))
              (Us := Us) rfl (by simpa only [List.length_set] using hlenY) hsum' ?_
              (by simpa only [List.length_set] using hlenU) hsumU ?_ ?_
            case refine_1 =>
              intro j hj hj'
              by_cases hji : index = j
              case pos =>
                subst hji
                simp only [List.getElem_set_self]
                exact hshC.cover hcovC
              case neg =>
                simp only [List.getElem_set_ne hji]
                exact hfund j (by simpa only [List.length_set] using hj)
                  (by simpa only [List.length_set] using hj')
            case refine_2 =>
              intro j hj hj'
              by_cases hji : index = j
              case pos =>
                subst hji
                simp only [List.getElem_set_self]
                exact (hUs index hj hiY).trans (Multiset.le_add_right _ _)
              case neg =>
                simp only [List.getElem_set_ne hji]
                exact hUs j hj (by simpa only [List.length_set] using hj')
            case refine_3 =>
              intro j hj hj' hj''
              by_cases hji : index = j
              case pos =>
                subst hji
                simp only [List.getElem_set_self]
                have hc := hall index hi hiY hiU
                rw [hget] at hc
                have hUiH : Us[index].toFinset ⊆ (Γ.killSet Alpha).hidden :=
                  fun x hx => hUH (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
                    (le_trans (lftBudgetSum_ge hiU) hsumU) (Multiset.mem_toFinset.mp hx)))
                exact hpres.forgettableU hΓe (C := C) hCH hUiH hsideC hshC hcovC hc
              case neg =>
                simp only [List.getElem_set_ne hji]
                exact hall j (by simpa only [List.length_set] using hj)
                  (by simpa only [List.length_set] using hj') hj''
        | _ => simp only [reduceCtorEq] at *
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
                    List.getElem_set_ne (fun h => hji h.symm)])), ?_, hforgetU⟩
      /- At `U = Y`, the written tuple is forgettable at `(Y', Y)` by `hforgetU`, and the
         binding budget is raised to `Y'`. -/
      intro μ Α' Y Y' inside hside hsh hcov hYH hf
      have hgrowT : (Value.tuple vs).hiddenOf ≤ (Value.tuple (vs.set index out)).hiddenOf :=
        (Value.HiddenGrows.tuple_set hlookup (hinner.hiddenGrows hreadInner hgr)).le
      exact (hforgetU (C := ∅) (BC.Ctx.Le.refl _) (Finset.empty_subset _)
        hYH hside.toE hsh hcov hf).mono_budget le_rfl (hsh.mono hgrowT)
  | @fieldAdt source new target component out T nn cons αs τs vs ηs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hnewOrigin hsv hnv hgr hfr hnb hsH hlf hgP
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt] at hchild
      have hcomponent :=
        Option.some.inj (hlookup.symm.trans hchild)
      subst child
      obtain ⟨hi, hget⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ,
        hnnlt, hηs, hctor⟩, hfieldsWf⟩ := hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hfieldsWf.1 index hi
      let childHidden := if cons then hidden else true
      have hend_i :
          childHidden = false →
            vs[index].Endable D Δ (Γ.killSet Alpha) := by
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
          Value.alphaAt (Γ.killSet Alpha) Α (Value.adt T nn cons αs τs vs ηs)
              (PathElem.field index :: Q) =
            Value.alphaAt (Γ.killSet Alpha) Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hsvi : component.AllValidLifetimes Γv := by
        have hfv : Values.AllValidLifetimes Γv vs := by
          cases αs with
          | none => exact hsv.1
          | some _ => exact hsv.2.2.1
        exact hget ▸ Values.AllValidLifetimes.get hfv index hi
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hnewOrigin hsvi hnv hgr
        (fun x hx hc => hfr x hx
          (Read.hiddenAdt_subset (Read.fieldAdt rfl hlookup rfl (.base rfl rfl)) hc)) hnb
          (Value.hiddenSub_child hsH (e := .field index) (by simp only [Value.childAt]; exact hlookup)) hlf (growPath_child (e := .field index) (by simp only [Value.childAt]; exact hlookup) hgP)
      have hfieldsWf' :=
        Values.WellFormed.set hfieldsWf.1 hi hpres.wellFormed
      -- The declared-field obligations transfer along the subtyping the
      -- recursive call provides: `out.toBC ≤ vs[index].toBC`.
      have hsetIndex : (vs.set index out)[index]'(by simpa using hi) = out := by
        simp
      have hheaderWf : BC.Value.WellFormedL D Δ.toBC
          (.adt T ((αs.getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
            τs) := by
        rw [BC.Value.WellFormedL.adt_iff]
        refine ⟨⟨T_d, hd, ?_, hlenτ.symm⟩, (fun _x _h => (hfieldsWf.2 _x _h).toL)⟩
        cases αs with
        | none => simp
        | some lfts => simpa using (hlenα lfts rfl).symm
      have hwfTarget :
          (Value.adt T nn cons αs τs
            (vs.set index out) ηs).WellFormed D Δ (Γ.killSet Alpha) Α
            allowDead := by
        simp only [Value.WellFormed]
        refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hηs, ?_⟩,
          hfieldsWf', hfieldsWf.2⟩
        · intro τf hτf
          obtain ⟨hlenvs, hcompat, htyped₀⟩ := hctor τf hτf
          have htyped := fun (hc : cons = false) => (htyped₀ hc).2.2
          refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
            fun hconsFalse => ⟨(htyped₀ hconsFalse).1, (htyped₀ hconsFalse).2.1,
              fun k hk hk' => ?_⟩⟩
          · by_cases hki : k = index
            · subst k
              have hcompat_v :=
                hcompat index (by simpa using hi) hk'
              rw [hget] at hcompat_v
              have hshape :
                  out.toBC.shape = τf[index].shape :=
                (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).toShape.trans
                  hcompat_v.toShape
              rw [hsetIndex]
              exact BC.Compat.ofShapeRec hpres.wellFormed.toBC
                  (by
                    subst hτf
                    exact BC.TypeDecl.fieldTypes_wellFormedL hD hd
                      hheaderWf (n := nn) index hk')
                  (hpres.wellFormed.weak hD).toBC_closed
                  (by
                    subst hτf
                    exact BC.TypeDecl.fieldTypes_closed hD hd
                      (fun t h => (hfieldsWf.2 t h).closed) _ (List.getElem_mem hk'))
                  hshape
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                hcompat k (by simpa using hk) hk'
          · by_cases hki : k = index
            · subst k
              have hsub_v :=
                htyped hconsFalse index (by simpa using hi) hk'
              rw [hget] at hsub_v
              rw [hsetIndex]
              exact HasType.endWrite_back hD hlf hnewOrigin hnb (BC.Ctx.Le.refl _) (hwf_i.weak hD)
                (Value.hiddenSub_child hsH (e := .field index)
                  (by simp only [Value.childAt]; exact hlookup))
                hsub_v hreadInner hinner
                (growPath_child (e := .field index) (by simp only [Value.childAt]; exact hlookup)
                  hgP)
            · simpa [List.getElem_set_ne
                (fun h => hki h.symm)] using
                htyped hconsFalse k (by simpa using hk) hk'
      have hforgetU : ∀ {Γe : BC.LftCtx} {C : Finset Lifetime} {μ : Option Lifetime}
          {Α' : BC.LftSet} {Y Y' U : Multiset Lifetime} {inside : Bool},
          BC.Ctx.Le (Γ.killSet Alpha) Γe →
          C ⊆ (Γ.killSet Alpha).hidden → U.toFinset ⊆ (Γ.killSet Alpha).hidden →
          ForgetSideE Γ Alpha Γe Y'.toFinset Α Α' (.adt T nn cons αs τs vs ηs) →
          LftMultiset.ShiftLe Y Y' (Value.adt T nn cons αs τs vs ηs).hiddenOf
            (Value.adt T nn cons αs τs (vs.set index out) ηs).hiddenOf →
          (Value.adt T nn cons αs τs vs ηs).hiddenOf ≤ Y →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y U inside
            (.adt T nn cons αs τs vs ηs) →
          ForgettableU D Δ ((BC.ExtLftCtx.ext Γe).withConsumed C) μ Α' Y' U inside
            (.adt T nn cons αs τs (vs.set index out) ηs) := by
        intro Γe C μ Α' Y Y' U inside hΓe hCH hUH hside hsh hcov hf
        cases hf with
        | @adt _ _ _ _ _ _ _ _ T_d' _ _ _ _ _ _ γs Γf Ys Us hv hd' hconsIff hlenτ' hn' hlenvs'
            hfold hnil hγ hγcs hΓf hlenY hlenU hconsT hconsF hUs hall =>
            cases hv
            have hiY : index < Ys.length := hlenY ▸ hi
            have hiU : index < Us.length := hlenU ▸ hi
            have hg : component.hiddenOf ≤ out.hiddenOf :=
              (hinner.hiddenGrows hreadInner hgr).le
            have hΓe' : BC.Ctx.Le Γe (Γe.extend [] (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs)) :=
              BC.Ctx.Le.self_extend_nil Γe _
            have hctxE : ∀ X : Finset Lifetime, Γf.withConsumed X =
                (BC.ExtLftCtx.ext (Γe.extend [] (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs))).withConsumed
                  X := by
              intro X
              subst hΓf
              simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend,
                BC.ExtLftCtx.ext, Finset.empty_inter]
            /- The written field's forgettability, in the field context, at a budget `Yk`
               whose target set contains `Y'`'s. -/
            have hfield : ∀ (Yk : Multiset Lifetime),
                LftMultiset.ShiftLe Ys[index] Yk component.hiddenOf out.hiddenOf →
                component.hiddenOf ≤ Ys[index] → Yk.toFinset ⊆ Y'.toFinset →
                ForgettableU D Δ (Γf.withConsumed (if cons then Γf.consumed else ∅)) μ Α' Yk
                  Us[index] inside out := by
              intro Yk hshk hcovk hYk
              have hc := hall index hi hiY hiU
              rw [hget] at hc
              rw [hctxE] at hc ⊢
              have hsideC : ForgetSideE Γ Alpha (Γe.extend [] (BC.LftOptConstraint.leEach μ ηs ∪ BC.LftOptConstraint.leEach μ γs))
                  Yk.toFinset Α Α' component := by
                refine ((hside.descend (fun h => ?_)).mono_ctx hΓe').mono_budget hYk
                simp only [Value.FrozenValue, Value.Frozen] at h ⊢
                have hc := Values.Frozen.get h.1 index hi
                rw [hget] at hc
                exact hc
              have hΓfC : Γf.consumed = C := by
                subst hΓf
                simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend,
                  BC.ExtLftCtx.ext]
              rw [hΓfC] at hc ⊢
              cases cons with
              | false =>
                /- The fields of a folded value are checked consuming nothing (rule
                   (i′)); the field's binding budget is among its hidden lifetimes. -/
                have hUiH : Us[index].toFinset ⊆ (Γ.killSet Alpha).hidden := by
                  have hYi := hconsF rfl index hi hiY
                  rw [hget] at hYi
                  have hcH := Value.hiddenSub_child hsH (e := .field index)
                    (by simp only [Value.childAt]; exact hlookup)
                  exact fun x hx => hcH (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
                    (hYi ▸ hUs index hiU hiY) (Multiset.mem_toFinset.mp hx)))
                exact hpres.forgettableU (hΓe.trans hΓe') (Finset.empty_subset _) hUiH hsideC hshk
                  hcovk hc
              | true =>
                obtain ⟨-, hsumU, -⟩ := hconsT rfl
                have hUiH : Us[index].toFinset ⊆ (Γ.killSet Alpha).hidden :=
                  fun x hx => hUH (Multiset.mem_toFinset.mpr (Multiset.mem_of_le
                    (le_trans (lftBudgetSum_ge hiU) ((Multiset.le_add_left _ _).trans hsumU))
                    (Multiset.mem_toFinset.mp hx)))
                exact hpres.forgettableU (hΓe.trans hΓe') hCH hUiH hsideC hshk hcovk hc
            cases cons with
            | false =>
                have hYout : out.hiddenOf.toFinset ⊆ Y'.toFinset := by
                  intro x hx
                  have hcovT := hsh.cover hcov
                  refine Multiset.mem_toFinset.mpr (Multiset.mem_of_le hcovT ?_)
                  exact Value.mem_hiddenOf_of_childAt (e := .field index)
                    (by simp only [Value.childAt, List.getElem?_set_self hi])
                    (Multiset.mem_toFinset.mp hx)
                have hYi : Ys[index] = component.hiddenOf := by
                  have h := hconsF rfl index hi hiY
                  rw [hget] at h
                  exact h
                refine .adt (Ys := Ys.set index out.hiddenOf) (Us := Us) rfl hd' hconsIff hlenτ'
                  hn' (by simpa only [List.length_set] using hlenvs') hfold hnil hγ hγcs hΓf
                  (by simpa only [List.length_set] using hlenY)
                  (by simpa only [List.length_set] using hlenU) (fun hc => by cases hc) ?_ ?_ ?_
                case refine_1 =>
                  intro _ j hj hj'
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hconsF rfl j (by simpa only [List.length_set] using hj)
                      (by simpa only [List.length_set] using hj')
                case refine_2 =>
                  intro j hj hj'
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                    exact (hUs index hj hiY).trans (hYi ▸ hg)
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hUs j hj (by simpa only [List.length_set] using hj')
                case refine_3 =>
                  intro j hj hj' hj''
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                    exact hfield out.hiddenOf (hYi ▸ LftMultiset.ShiftLe.root _ _)
                      (le_of_eq hYi.symm) hYout
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hall j (by simpa only [List.length_set] using hj)
                      (by simpa only [List.length_set] using hj') hj''
            | true =>
                obtain ⟨hsumY, hsumU, hfund⟩ := hconsT rfl
                obtain ⟨h1, h2, h3, h4⟩ := listContext (new := out) hlookup
                have hl : ∀ γ, (Value.adt T nn true αs τs vs ηs).hiddenOf.count γ +
                    out.hiddenOf.count γ ≤
                    (Value.adt T nn true αs τs (vs.set index out) ηs).hiddenOf.count γ +
                      component.hiddenOf.count γ := by
                  refine Value.hiddenOf_level_le
                    (C := fun x => (∃ v ∈ vs.take index ++ vs.drop (index + 1), x ∈ Value.hiddenAdt v)
                      ∨ x ∈ ηs.toFinset)
                    (R := ((vs.take index ++ vs.drop (index + 1)).map Value.retained).sum)
                    (fun x => by simp only [Value.hiddenAdt, Finset.mem_union,
                      Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty, false_or, h1 x, or_assoc])
                    (fun x => by simp only [Value.hiddenAdt, Finset.mem_union,
                      Values.mem_foldl_hiddenAdt_iff, Finset.notMem_empty, false_or, h2 x, or_assoc])
                    (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h3])
                    (by simp only [Value.retained, Values.foldl_retained_eq, zero_add, h4]) ?_
                  intro x hx hC
                  rcases Finset.mem_union.mp (Write.hiddenAdt_subset_union hinner hreadInner hx) with
                    hc | hn
                  case inl => exact hc
                  case inr =>
                    have hxs : x ∈ (Value.adt T nn true αs τs vs ηs).hiddenAdt := by
                      simp only [Value.hiddenAdt, Finset.mem_union, Values.mem_foldl_hiddenAdt_iff,
                        Finset.notMem_empty, false_or]
                      rcases hC with hC | hC
                      case inl => exact Or.inl ((h1 x).mpr (Or.inr hC))
                      case inr => exact Or.inr hC
                    exact Read.hiddenAdt_subset hreadInner (hfr x hn hxs)
                obtain ⟨hshC, hsum'⟩ := LftMultiset.ShiftLe.split hiY hsh hsumY hl hg
                have hcovC : component.hiddenOf ≤ Ys[index] := by
                  have h := hfund index hi hiY
                  rw [hget] at h
                  exact h
                have hYiY' : Ys[index] + (out.hiddenOf - component.hiddenOf) ≤ Y' := by
                  have h := lftBudgetSum_ge
                    (Ys := Ys.set index (Ys[index] + (out.hiddenOf - component.hiddenOf)))
                    (i := index) (by simpa only [List.length_set] using hiY)
                  simp only [List.getElem_set_self] at h
                  exact h.trans hsum'
                refine .adt (Ys := Ys.set index (Ys[index] + (out.hiddenOf - component.hiddenOf)))
                  (Us := Us) rfl hd' hconsIff hlenτ' hn'
                  (by simpa only [List.length_set] using hlenvs') hfold hnil hγ hγcs hΓf
                  (by simpa only [List.length_set] using hlenY)
                  (by simpa only [List.length_set] using hlenU) (fun _ => ⟨hsum', hsumU, ?_⟩)
                  (fun hc => by cases hc) ?_ ?_
                case refine_1 =>
                  intro j hj hj'
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                    exact hshC.cover hcovC
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hfund j (by simpa only [List.length_set] using hj)
                      (by simpa only [List.length_set] using hj')
                case refine_2 =>
                  intro j hj hj'
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                    exact (hUs index hj hiY).trans (Multiset.le_add_right _ _)
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hUs j hj (by simpa only [List.length_set] using hj')
                case refine_3 =>
                  intro j hj hj' hj''
                  by_cases hji : index = j
                  case pos =>
                    subst hji
                    simp only [List.getElem_set_self]
                    exact hfield _ hshC hcovC
                      (Multiset.toFinset_subset.mpr (Multiset.subset_of_le hYiY'))
                  case neg =>
                    simp only [List.getElem_set_ne hji]
                    exact hall j (by simpa only [List.length_set] using hj)
                      (by simpa only [List.length_set] using hj') hj''
        | _ => simp only [reduceCtorEq] at *
      refine ⟨hwfTarget,
        fun hvisible => by
          cases cons with
          | false =>
              simpa [Value.Endable] using hsourceEndable hvisible
          | true =>
              simpa [Value.Endable] using
                Values.Endable.set (hsourceEndable hvisible) hi
                  (hpres.endable hvisible),
        ?_, ?hforget, hforgetU⟩
      -- `toBC`'s folded-ADT case ignores the fields, so only the constructor-application
      -- conversion has anything to check.
      case hforget =>
          intro μ Α' Y Y' inside hside hsh hcov hYH hf
          have hgrowA : (Value.adt T nn cons αs τs vs ηs).hiddenOf ≤
              (Value.adt T nn cons αs τs (vs.set index out) ηs).hiddenOf :=
            (Value.HiddenGrows.adt (Value.HiddenGrows.tuple_set hlookup
              (hinner.hiddenGrows hreadInner hgr))).le
          exact (hforgetU (C := ∅) (BC.Ctx.Le.refl _) (Finset.empty_subset _)
        hYH hside.toE hsh hcov hf).mono_budget le_rfl (hsh.mono hgrowA)
      cases cons with
      | false =>
          cases αs with
          | none => exact .refl (by simp only [Value.toBC])
          | some lfts => exact .refl (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              hpres.subtype
          · exact .refl (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])

/-- Preserve the existing unconditional-Frozen interface. The underlying
    descent only uses that obligation after entering a variable payload. -/
theorem Value.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable : hidden = false → source.Endable D Δ (Γ.killSet Alpha))
    (hread : Read source P old) (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Value.alphaAt (Γ.killSet Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Value.alphaAt (Γ.killSet Alpha) Α source P) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Value.alphaAt (Γ.killSet Alpha) Α source P) Α' old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside new)
    (hnewEndable : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha))
    (hnewFrozen : old.FrozenValue (Γ.killSet Alpha) → new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ source.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hsrcHidden : source.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_var hD hsourceWf hsourceEndable hread hwrite
    hnewWf hnewForget hnewEndable (fun _ => hnewFrozen) hnewSubtype hnewOrigin hsrcVal hnewVal hnewHidden
    hnewFresh hnewBC hsrcHidden hleaf hgrowP

/-- The `ForgetSide`-free transport interface. -/
theorem Value.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.killSet Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt (Γ.killSet Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.killSet Alpha)
        (Value.alphaAt (Γ.killSet Alpha) Α source P) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ source.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hsrcHidden : source.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_side hD hsourceWf hsourceEndable hread
    hwrite hnewWf (fun _ hsh _ _ hf => (hnewForget hf).mono_budget (hsh.mono hnewHidden.le))
    hnewEndable hnewFrozen hnewSubtype hnewOrigin hsrcVal hnewVal hnewHidden hnewFresh hnewBC
    hsrcHidden hleaf hgrowP

/-- The `∅`-indexed special case of `Value.endWrite_preserves_transport`: a
    replacement well formed at the empty index is well formed at *every* index,
    and its forgettability is then read off the BC step back. -/
theorem Value.endWrite_preserves {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.killSet Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.killSet Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ source.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hsrcHidden : source.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read source Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_side hD hsourceWf hsourceEndable hread hwrite
    (fun {mode} hm _ => by
      cases mode with
      | true => exact hnewWf.to_allowDead.of_empty_alpha
      | false =>
          cases hAD : allowDead with
          | false => exact (hAD ▸ hnewWf).of_empty_alpha
          | true => exact absurd (hm hAD) (by simp))
    (fun _ hsh _ _ hf => (hnewForget hf).mono_budget (hsh.mono hnewHidden.le))
    hnewEndable hnewFrozen hnewSubtype hnewOrigin hsrcVal hnewVal hnewHidden hnewFresh hnewBC
    hsrcHidden hleaf hgrowP

/-- The hidden lifetimes of the environment are live hidden lifetimes of `kill(Γ, Α)`: they are
    hidden in `Γ` (`hiddenSub`), and Reorg-EndLifetimes ends no hidden lifetime
    (`Α ∩ hidden(Γ) = ∅`), so killing `Α` keeps them (`LftCtx.hidden_subset_killSet`). -/
theorem Env.ReorgInvariant.hiddenOf_live {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅) :
    Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
  hinv.hiddenInv.hiddenSub.trans (LftCtx.hidden_subset_killSet hhid)

/-- `Env.ReorgInvariant.hiddenOf_live` for a value read in the environment. -/
theorem Env.ReorgInvariant.read_hiddenOf_live {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env} {π : Path} {v : Value}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hr : EnvRead Ω π v) : v.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
  hr.hiddenOf_subset.trans (hinv.hiddenOf_live hhid)

/-- The image-lifetime side condition of the end-write transports for a replacement whose image
    mentions only lifetimes of the replaced value's image. -/
theorem Value.newBC_of_subset {old new : Value} {H : Finset Lifetime}
    (h : new.toBC.lifetimes ⊆ old.toBC.lifetimes) :
    ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ H :=
  fun _ hx => Or.inl (h hx)

/-- The image-lifetime side condition of the end-write transports for a replacement whose
    non-hidden image lifetimes are those of the replaced value's image (`hnewBC` of
    `Env.ReorgInvariant.preserve_end_write`), read in `kill(Γ, Α)`. -/
theorem Value.newBC_killSet {old new : Value} {Γ : LftCtx} {Alpha : Finset Lifetime}
    (h : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Γ.hidden) :
    ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden :=
  fun x hx => (h x hx).imp_right fun hn hk => hn (Finset.mem_inter.mp hk).1

structure Env.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (allowDead : Bool := false) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead
  endable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω

/-- The transport form of `EnvWrite.endWrite_preserves`; see
    `Value.endWrite_preserves_transport`. Frozen transport is needed only
    when the actual written path crosses a variable payload. -/
theorem EnvWrite.endWrite_preserves_transport_var {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α' old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      PathElem.var ∈ π.projs →
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hΩHidden : Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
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
          have hrootVal : root.AllValidLifetimes Γv := hval (b, root) (List.mem_of_getElem? hget)
          have hrootH : root.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden :=
            (EnvRead.hiddenOf_subset (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl))).trans hΩHidden
          have hrootFresh : ∀ x ∈ new.hiddenAdt, x ∈ root.hiddenAdt → x ∈ old.hiddenAdt :=
            fun x hx hr => hnewFresh x hx
              (EnvRead.hiddenAdt_subset (π := ⟨π.pos, []⟩) (.base hlook (.base rfl rfl)) hr)
          have houtVal : out.AllValidLifetimes Γv :=
            Value.AllValidLifetimes.write hrootVal hwriteValue hnewVal
          simp only [Env.alphaAt, hlook] at hnewWf hnewForget
          /- A position outside the current frame, or inside a root without
             hard heads, counts as *hidden*: the reference's `endable` is only
             needed (and only re-established) for an endable root. -/
          by_cases hEnd : root.Endable D Δ (Γ.killSet Alpha)
          · have hpres :=
              Value.endWrite_preserves_transport_var (hidden := false) hD
                hsourceWf (fun _ => hEnd) hreadValue
                hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
                hnewSubtype hnewOrigin hrootVal hnewVal hnewHidden hrootFresh hnewBC hrootH hleaf
                (hgrowP hlook)
            refine {
              bindingsWf :=
                update_forall
                  (P := fun w => w.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
                  hget hbindingsWf hpres.wellFormed
              endable := ?_
              anonDroppable := ?_
            }
            · intro x' v' hp
              by_cases hlt : π.pos < Ω.curFrame.bindings.length
              · have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
                  rw [Env.curFrame_bindings_getElem? hlt]
                  exact hget
                rw [Env.curFrame_bindings_update Ω π.pos out hgetC] at hp
                rcases List.mem_or_eq_of_mem_set hp with hp | heq
                · exact hall hp
                · injection heq with hbinder hvalue
                  subst hvalue
                  exact Or.inl (hpres.endable rfl)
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
                have hb : b = .anon := hbinder.symm
                have hsourceForget :
                    Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅
                      false root :=
                  hdrop (List.mem_of_getElem? hget) hb
                exact hpres.forgettable ForgetSide.empty (.root _ _) le_rfl
                  hrootH hsourceForget
          · have hpres :=
              Value.endWrite_preserves_transport_var (hidden := true) hD
                hsourceWf (fun h => by cases h) hreadValue
                hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
                hnewSubtype hnewOrigin hrootVal hnewVal hnewHidden hrootFresh hnewBC hrootH hleaf
                (hgrowP hlook)
            refine {
              bindingsWf :=
                update_forall
                  (P := fun w => w.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
                  hget hbindingsWf hpres.wellFormed
              endable := ?_
              anonDroppable := ?_
            }
            · intro x' v' hp
              by_cases hlt : π.pos < Ω.curFrame.bindings.length
              · have hgetC : Ω.curFrame.bindings[π.pos]? = some (b, root) := by
                  rw [Env.curFrame_bindings_getElem? hlt]
                  exact hget
                rw [Env.curFrame_bindings_update Ω π.pos out hgetC] at hp
                rcases List.mem_or_eq_of_mem_set hp with hp | heq
                · exact hall hp
                · injection heq with hbinder hvalue
                  subst hvalue
                  subst b
                  rcases (hall (List.mem_of_getElem? hgetC)).resolve_left hEnd with
                    hroot | hroot
                  · exact Or.inr (Or.inl
                      (hroot.write (hnewNoHard (hroot.read hreadValue)) hwriteValue))
                  · exact Or.inr (Or.inr (hroot.write hwriteValue hnewSubtype hnewCovered
                      hreadValue hsourceWf.annotationsWf))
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
                have hb : b = .anon := hbinder.symm
                have hsourceForget :
                    Forgettable₀ D Δ (.ext (Γ.killSet Alpha)) ∅
                      false root :=
                  hdrop (List.mem_of_getElem? hget) hb
                exact hpres.forgettable ForgetSide.empty (.root _ _) le_rfl
                  hrootH hsourceForget

/-- Preserve the existing unconditional-Frozen environment interface. -/
theorem EnvWrite.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf : ∀ p ∈ Ω.bindings,
      p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool},
      ForgetSide Γ Alpha Y'.toFinset (Ω.alphaAt (Γ.killSet Alpha) π) Α' old →
      LftMultiset.ShiftLe Y Y' old.hiddenOf new.hiddenOf →
      old.hiddenOf ≤ Y → Y.toFinset ⊆ (Γ.killSet Alpha).hidden →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y' inside new)
    (hnewEndable : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen : old.FrozenValue (Γ.killSet Alpha) → new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype : BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hΩHidden : Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead :=
  hwrite.endWrite_preserves_transport_var hD hbindingsWf hall hdrop hread
    hnewWf hnewForget hnewEndable hnewNoHard hnewCovered (fun _ => hnewFrozen) hnewSubtype hnewOrigin
    hval hnewVal hnewHidden hnewFresh hnewBC hΩHidden hleaf hgrowP

theorem EnvRead.frozen_of_var_path {Γ : LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hvars : ∀ {π name inner}, EnvRead Ω π (.var name inner) → inner.Frozen Γ)
    (hread : EnvRead Ω π v) (hvar : PathElem.var ∈ π.projs) : v.Frozen Γ := by
  obtain ⟨P, Q, he⟩ := List.mem_iff_append.mp hvar
  cases hread with
  | base hlook hread =>
      rw [he] at hread
      obtain ⟨middle, hpre, hpost⟩ := Read.split hread
      obtain ⟨child, hchild, hrest⟩ := Read.cons_iff.mp hpost
      cases middle with
      | var name inner =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst child
          exact (hvars (EnvRead.base (π := ⟨π.pos, P⟩) hlook hpre)).read hrest
      | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
      | box | adt | bot | ifThenElse | fnPtr | ghost =>
          simp only [Value.childAt, reduceCtorEq] at hchild

theorem EnvWrite.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode →
      new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) mode)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hΩHidden : Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead :=
  hwrite.endWrite_preserves_transport_side hD hbindingsWf hall hdrop hread
    hnewWf (fun _ hsh _ _ hf => (hnewForget hf).mono_budget (hsh.mono hnewHidden.le)) hnewEndable
    hnewNoHard hnewCovered hnewFrozen hnewSubtype hnewOrigin hval hnewVal hnewHidden hnewFresh
    hnewBC hΩHidden hleaf hgrowP

/-- The `∅`-indexed special case of `EnvWrite.endWrite_preserves_transport`. -/
theorem EnvWrite.endWrite_preserves {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : new.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hnewForget : ∀ {μ : Option Lifetime} {Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool},
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside old →
      Forgettable D Δ (.ext (Γ.killSet Alpha)) μ Α' Y inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.killSet Alpha) →
      new.Endable D Δ (Γ.killSet Alpha))
    (hnewNoHard :
      old.NoHardPendingIn (Γ.killSet Alpha) →
      new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewCovered :
      old.HardHeadLive (Γ.killSet Alpha) →
      (∀ e c, old.childAt e = some c → c.HardCovered D Δ (Γ.killSet Alpha)) →
      new.HardCovered D Δ (Γ.killSet Alpha))
    (hnewFrozen :
      old.FrozenValue (Γ.killSet Alpha) →
      new.FrozenValue (Γ.killSet Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    (hnewOrigin : BCOriginStep D Δ.toBC (Γ.killSet Alpha) ∅ new.toBC old.toBC)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes Γv) (hnewHidden : Value.HiddenGrows old new)
    (hnewFresh : ∀ x ∈ new.hiddenAdt, x ∈ Ω.hiddenAdt → x ∈ old.hiddenAdt)
    (hnewBC : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ (Γ.killSet Alpha).hidden)
    (hΩHidden : Ω.hiddenOf.toFinset ⊆ (Γ.killSet Alpha).hidden)
    (hleaf : Value.EndWriteLeaf D Δ (Γ.killSet Alpha) old new)
    (hgrowP : ∀ {root : Value}, Ω.lookup π.pos = some root →
      ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read root Q c →
      Q ++ R = π.projs → Write c R new c' →
        c'.hiddenOf = c.hiddenOf + (new.hiddenOf - old.hiddenOf)) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' allowDead :=
  hwrite.endWrite_preserves_transport hD hbindingsWf hall hdrop hread
    (fun {mode} hm _ => by
      cases mode with
      | true => exact hnewWf.to_allowDead.of_empty_alpha
      | false =>
          cases hAD : allowDead with
          | false => exact (hAD ▸ hnewWf).of_empty_alpha
          | true => exact absurd (hm hAD) (by simp))
    (fun hf => hnewForget hf)
    hnewEndable hnewNoHard hnewCovered hnewFrozen hnewSubtype hnewOrigin hval hnewVal hnewHidden hnewFresh
    hnewBC hΩHidden hleaf hgrowP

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
      | field i | ifThenElse => simp [Value.childAt] at hchild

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
      | field i | ifThenElse => simp [Value.childAt] at hchild

theorem SequenceLinks.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (α₀ α : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Value) (τs : List BC.Value) :
    SequenceLinks D Δ Γ Λ
      (.virtualMutLoan α₀ α source τ_f τs)
      (.fakeMutLoan β target) := by
  refine {
    reservedRecords := ReservedRecords.rel_prefix hlinks.reservedRecords .loan
    mutLoanTargets := ?_
    mutLoanOrigins := ?_
    mutBorrowTargets := ?_
    mutBorrowOrigins := ?_
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh := ?_
    sharedBorrowOrigins := ?_
    cyclicLinks := Value.CyclicLinksR.wrap (e := PathElem.loan)
      (by
        intro e' u hchild
        cases e' with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i | ifThenElse => simp [Value.childAt] at hchild)
      (by
        intro e' u hchild
        cases e' with
        | var => simp [Value.childAt] at hchild
        | deref => simp [Value.childAt] at hchild
        | loan => simp_all [Value.childAt]
        | bot => simp [Value.childAt] at hchild
        | cycle => simp [Value.childAt] at hchild
        | field i | ifThenElse => simp [Value.childAt] at hchild)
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
    intro Q ℓ γ₀ γ σ_p₀ σ_p current hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.virtualMutLoan_inner (by simp)
    obtain ⟨R', δ, σ'_p, current',
        htarget, htrace, hle, hpromise, hsteps⟩ :=
      hlinks.mutBorrowTargets.read hinner
    exact ⟨.loan :: R', δ, σ'_p, current',
      .fakeMutLoan rfl rfl htarget,
      by simpa using htrace, hle, hpromise, hsteps⟩
  · constructor
    intro Q ℓ γ₀ γ σ_p₀ σ_p current hread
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
    intro Q ℓ γ₀ τ₀ γ τ hread
    obtain ⟨R, rfl, hinner⟩ :=
      hread.fakeMutLoan_inner (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches,
        hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨.loan :: R₀, δ, σ,
      .virtualMutLoan rfl rfl hsource,
      by simpa using hbranches, hle, hsub⟩

structure Value.MutBorrowEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    ∃ (Q' : PathElems) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      PathElems.borrowTrace Q' =
        PathElems.borrowTrace Q ∧
      BC.LftGe Γ α β ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p

/-- Lean-only: the bounded shared views of the content `v` of a shared loan are transported to
    its content `v'` after an end transform, in every weakening of the context (given the
    recorded hidden constraints of `v` below the mode and below the bounds), and the hidden
    constraints justified inside `v'` below the mode give those of `v` (so that the views up to
    saturation transport), and the segments of the logical reads with live path conditions are
    kept (`Value.SegLive`, for the positional bounds `Value.BoundAtLoan`). -/
def Value.LoanViewTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v v' : Value) :
    Prop :=
  (∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value},
    m.IsShared → BC.Ctx.Le Γ Γ' →
    Value.SatBelowModeB Γ' U m v → SharedSubtypeVTB D Δ U Γ' m v τ →
    SharedSubtypeVTB D Δ U Γ' m v' τ) ∧
  (∀ {Γ' : LftCtx} {H : Finset Lifetime} {m : BC.ExtSubtypeMode}, BC.Ctx.Le Γ Γ' →
    Value.SatBelow Γ' H m v' → Value.SatBelow Γ' H m v) ∧
  Value.SegLive Γ v v'

theorem Value.LoanViewTransport.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (v : Value) : Value.LoanViewTransport D Δ Γ v v :=
  ⟨fun _ _ _ h => h, fun _ h => h, .refl⟩

/-- The bounded views up to saturation of a shared loan's content, in a mode below visible
    bounds, are transported by a `Value.LoanViewTransport`. -/
theorem Value.LoanViewTransport.upToSat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : List (Option Lifetime)} {v v' : Value} {α₀ : Lifetime} {τ : BC.Value}
    (h : Value.LoanViewTransport D Δ Γ v v') (hαU : ∀ u ∈ U, BC.LftLe Γ (some α₀) u)
    (hvis : Value.BoundsVisible Γ U)
    (hv : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v τ) :
    SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some α₀)) v' τ :=
  hv.transport hαU hvis h.2.1
    (fun hle hs => Value.SatBelowBound.rev_of_satBelow (fun ht => h.2.1 hle ht) hs)
    (fun hm hle hsat _ hview => h.1 hm hle hsat hview)

structure Value.SharedLoanEndTargets
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v_inner : Value},
    Read source Q (.shrLoan vis ℓ α v_inner) →
    UsableSharedLifetime Γ α →
    ∃ (Q' : PathElems) (vis' : Bool) (β : Option Lifetime)
      (v'_inner : Value),
      Read target Q' (.shrLoan vis' ℓ β v'_inner) ∧
      PathElems.branches Q' = PathElems.branches Q ∧
      BC.LftLe Γ α β ∧
      Value.LoanViewTransport D Δ Γ v_inner v'_inner ∧
      (∀ {Ω : Env} {π π_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω π v_inner P capa out π_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' π',
          PlaceEval Γ Ω π v'_inner P capa out' π' ∧
          (∀ {Α : BC.LftSet}, out.WellFormed D Δ Γ Α true →
            (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
            ∀ {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
              Value.SatBelowModeB Γ U m out →
              SharedSubtypeVTB D Δ U Γ m out τ →
              SharedSubtypeVTB D Δ U Γ m out' τ))

inductive Value.BorrowEdge
    (v : Value) (source target : LoanId) : Prop where
  | mutLoan : ∀ {Q R : PathElems} {vis : Bool}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {current : Value}
      {α'₀ α' : Lifetime} {τ'_f : BC.Value}
      {τs' : List BC.Value},
      Read v Q (.mutBorrow source α₀ α τ_p_0 τ_p current) →
      Read current R
        (.mutLoan vis target α'₀ α' τ'_f τs') →
      Value.BorrowEdge v source target
  | mutBorrow : ∀ {Q R : PathElems}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {current inner : Value},
      Read v Q (.mutBorrow source α₀ α τ_p_0 τ_p current) →
      Read current R
        (.mutBorrow target β₀ β τ'_p_0 τ'_p inner) →
      Value.BorrowEdge v source target

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : PathElems} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {current current' : Value},
    Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
    Read v Q' (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p current') →
    Q' = Q

/-- Lean-only: a cyclic mutable borrow identifier, and a cyclic reserved loan identifier, is
    read at most once in the value (the value-level shadow of `Env.WellFormed.borrowUnique` /
    `loanUnique`). -/
def Value.CyclicUnique (v : Value) : Prop :=
  (∀ {Q Q' : PathElems} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet} {β β' : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {c c' : Value},
      Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c) →
      Read v Q' (.cyclicMutBorrow ℓ Α'_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c c') → Q' = Q) ∧
  (∀ {Q Q' : PathElems} {vis vis' : Bool} {ℓ : LoanId} {Α_c Α'_c : BC.LftSet}
      {β₀ β'₀ β β' : Lifetime} {τ_f τ'_f : BC.Value} {τs τ's : List BC.Value} {c c' : Value},
      Read v Q (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) →
      Read v Q' (.cyclicResLoan vis' ℓ Α'_c β'₀ β' τ'_f τ's c') → Q' = Q)

/-- A value read in a well-formed environment reads each cyclic identifier at most once. -/
theorem EnvRead.cyclicUnique {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.CyclicUnique := by
  refine ⟨fun hQ hQ' => ?_, fun hQ hQ' => ?_⟩
  · have hpath := hwf.borrowUnique (EnvRead.append (π₀ := π.projs) (pos := π.pos) hread hQ)
      (EnvRead.append (π₀ := π.projs) (pos := π.pos) hread hQ') rfl rfl
    injection hpath with _ hprojs
    exact List.append_cancel_left hprojs
  · have hpath := hwf.loanUnique (EnvRead.append (π₀ := π.projs) (pos := π.pos) hread hQ)
      (EnvRead.append (π₀ := π.projs) (pos := π.pos) hread hQ') rfl rfl
    injection hpath with _ hprojs
    exact List.append_cancel_left hprojs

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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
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
        ∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true)
  /-- The retained value of a cyclic mutable borrow sits behind a borrow
      indirection, so its index is `∅` (`Value.WellFormed`'s
      `.cyclicMutBorrow` clause, and `Env.WellFormed.cmbToCml`). -/
  hasType : ∀ {τ_f : BC.Value},
    HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f
  /-- Lean-only: the segments of the logical reads with live path conditions are kept
      (`Value.SegLive`), so that the positional bounds `Value.BoundAtLoan` follow a jump to the
      retained value. -/
  segLive : Value.SegLive Γ source target

theorem Value.RetainedTransform.refl {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} : Value.RetainedTransform D Δ Γ v v where
  placeEval := fun hpe _ =>
    ⟨_, _, hpe, fun hwf => ⟨_, hwf⟩⟩
  hasType := fun htype => htype
  segLive := .refl

theorem Value.RetainedTransform.trans {Δ : TyVarCtx} {Γ : LftCtx} {u v w : Value}
    (h : Value.RetainedTransform D Δ Γ u v) (h' : Value.RetainedTransform D Δ Γ v w) :
    Value.RetainedTransform D Δ Γ u w where
  hasType := fun ht => h'.hasType (h.hasType ht)
  segLive := h.segLive.trans h'.segLive
  placeEval := by
    intro Ω π π_out P capa out he hc
    obtain ⟨out₁, π₁, he₁, ht₁⟩ := h.placeEval he hc
    obtain ⟨out₂, π₂, he₂, ht₂⟩ := h'.placeEval he₁ hc
    refine ⟨out₂, π₂, he₂, ?_⟩
    intro Α hw
    obtain ⟨Α₁, hw₁⟩ := ht₁ hw
    exact ht₂ hw₁

/-- Subtyping steps keep the live segments. -/
theorem SubtypeSteps.segLive {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SubtypeSteps D Δ Γ v w) : Value.SegLive Γ v w := by
  induction h with
  | refl => exact .refl
  | step hs => exact .of_subtype hs
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁

/-- A cyclic link whose target only has cyclic nodes of the source (`Value.cyclicSet`) keeps
    the retained values of the cyclic mutable borrows: the matched borrows have the same
    identifier, which the source reads only once. So the retained values are related by any
    reflexive relation. This is how a transport that takes identity content steps (the
    simulation's choice, P-SHV) relates them by `Value.RetainedTransform`. -/
theorem Value.CyclicLinksR.of_cyclicSet {R R' : Value → Value → Prop} (hR : ∀ x, R x x)
    {v w : Value} (h : Value.CyclicLinksR R' v w) (hcyc : w.cyclicSet ⊆ v.cyclicSet)
    (huniq : v.CyclicUnique) : Value.CyclicLinksR R v w := by
  refine ⟨h.loanTarget, h.loanOrigin, ?_, ?_⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hread', -, htrace⟩ := h.borrowTarget hread
    obtain ⟨P, γ, a, b, c, d, hP⟩ :=
      (Value.read_of_mem_cyclicSet v (hcyc hread'.cmb_mem_cyclicSet)).1 _ _ _ rfl
    have hPQ : P = Q := huniq.1 hread hP
    subst hPQ
    have heq := Read.det hread hP
    injection heq with _ _ _ _ _ _ _ hc
    subst hc
    exact ⟨Q', β, σ_p_0, σ_p, σ_c_0, σ_c, _, hread', hR _, htrace⟩
  · intro Q ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨Q₀, β, σ_p_0, σ_p, σ_c_0, σ_c, v₀_c, hread₀, -, htrace⟩ := h.borrowOrigin hread
    obtain ⟨P, γ, a, b, c, d, hP⟩ :=
      (Value.read_of_mem_cyclicSet v (hcyc hread.cmb_mem_cyclicSet)).1 _ _ _ rfl
    have hPQ : P = Q₀ := huniq.1 hread₀ hP
    subst hPQ
    have heq := Read.det hread₀ hP
    injection heq with _ _ _ _ _ _ _ hc
    subst hc
    exact ⟨P, β, σ_p_0, σ_p, σ_c_0, σ_c, _, hread₀, hR _, htrace⟩

/-- A node recorded with a retained value is a cyclic reserved loan. -/
private theorem Value.eq_cyclicResLoan_of_reservedDescriptor {n : Value}
    {d : ReservedDescriptor} {c : Value} (hd : n.reservedDescriptor = some d)
    (hc : d.fixedCurrent = some c) :
    ∃ vis β₀ β f ts, n = .cyclicResLoan vis d.loan d.cycleSet β₀ β f ts c := by
  match n, hd with
  | .resLoan .., hd =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      simp at hc
  | .resBorrow .., hd =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      simp at hc
  | .cyclicResLoan vis ℓ Α_c β₀ β f ts c', hd =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      simp only [Option.some.injEq] at hc
      subst hc
      exact ⟨vis, β₀, β, f, ts, rfl⟩
  | .cyclicResBorrow .., hd =>
      simp only [Value.reservedDescriptor, Option.some.injEq] at hd
      subst hd
      simp at hc

/-- `Value.CyclicLinksR.of_cyclicSet` for the ordered reserved records: a target whose cyclic
    nodes are cyclic nodes of the source keeps the retained value of every cyclic reserved
    loan (matched records have the same loan identifier, which the source reads once). -/
theorem Value.ReservedRecordsR.of_cyclicSet {R : Value → Value → Prop} (hR : ∀ x, R x x)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : List.Forall₂ (ReservedRecord.Rel D Δ Γ) v.reservedRecords w.reservedRecords)
    (hcyc : w.cyclicSet ⊆ v.cyclicSet) (huniq : v.CyclicUnique) :
    Value.ReservedRecordsR R D Δ Γ v w := by
  have hlen := h.length_eq
  unfold Value.ReservedRecordsR
  refine List.forall₂_iff_get.mpr ⟨hlen, fun i hi hi' => ?_⟩
  have hab := h.get hi hi'
  simp only [List.get_eq_getElem] at hab ⊢
  have ha : v.reservedRecords[i] ∈ v.reservedRecords := List.getElem_mem hi
  have hb : w.reservedRecords[i] ∈ w.reservedRecords := List.getElem_mem hi'
  generalize v.reservedRecords[i] = a at ha hab ⊢
  generalize w.reservedRecords[i] = b at hb hab ⊢
  obtain ⟨P, da⟩ := a
  obtain ⟨Q, db⟩ := b
  obtain ⟨na, hra, hda⟩ := Value.reservedRecords_read ha
  obtain ⟨nb, hrb, hdb⟩ := Value.reservedRecords_read hb
  obtain ⟨htrace, hk, hcon, hfix⟩ := hab
  simp only [ReservedDescriptor.key, Prod.mk.injEq] at hk
  obtain ⟨hfam, hloan, hreal, hbase, hset⟩ := hk
  have hfix' : Option.Rel R da.fixedCurrent db.fixedCurrent := by
    rcases hfa : da.fixedCurrent with _ | c
    · rw [hfa] at hfix
      generalize db.fixedCurrent = ob at hfix
      cases hfix
      exact .none
    · rw [hfa] at hfix
      rcases hfb : db.fixedCurrent with _ | c'
      · rw [hfb] at hfix
        cases hfix
      · obtain ⟨vis, β₀, β, f, ts, rfl⟩ := Value.eq_cyclicResLoan_of_reservedDescriptor hda hfa
        obtain ⟨vis', β'₀, β', f', ts', rfl⟩ :=
          Value.eq_cyclicResLoan_of_reservedDescriptor hdb hfb
        obtain ⟨P', vis'', β'', f'', ts'', hP'⟩ :=
          (Value.read_of_mem_cyclicSet v (hcyc hrb.crl_mem_cyclicSet)).2 _ _ _ _ rfl
        rw [← hloan] at hP'
        have hPP : P' = P := huniq.2 hra hP'
        subst hPP
        have heq := Read.det hra hP'
        injection heq with _ _ _ _ _ _ _ hc
        subst hc
        exact .some (hR _)
  exact ⟨htrace, by simp only [ReservedDescriptor.stableKey, hfam, hloan, hreal, hbase], hcon,
    hfix', hset⟩

/-- `Α` is the enclosing target-side shared-loan index of the transformed
    position: `Value.EndTransform.shrLoan` grows it and
    `Value.EndTransform.mutBorrow` resets it, so it cannot be pinned.

    Both well-formedness fields run at `allowDead = true`: `targetWf` comes from
    `Value.WellFormed.subtype`, which concludes at `true` unconditionally, and
    every consumer of an `EndTransform` is inside `Env.ReorgInvariant`, which is
    itself at `true`. -/
structure Value.EndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (Λ : Finset LoanId)
    (source target : Value) : Prop where
  sourceWf : source.WellFormed D Δ Γ Α true
  targetWf : target.WellFormed D Δ Γ Α true
  /-- The BC step back holds with *no* enclosing shared loan (`∅`), hence at
      every index (`BC.Subtype.of_empty_alpha`). Pinning it at `∅` is what lets
      `Value.EndTransform.mutBorrow` move it from the LLBCα contents index
      `filterLe Γ (some α₀) Α` to BC's `filterLe Γ α Α`: the given-back values
      the simulation writes are chosen with exactly the BC image (visible
      shared loans that BC does not see are hidden), so the step back never
      needs an enclosing shared loan. -/
  subtypeBack : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC
  /-- Lean-only: the transform keeps the hidden lifetimes of the value (`HiddenGrows`), so
      that the typing `has_type` of the source, which may bind them, transports to the
      target. -/
  hiddenGrows : Value.HiddenGrows source target
  /-- The bounded view transport needs the hidden constraints recorded for the source below the
      mode and below the bounds (`Value.SatBelowModeB`, the hypothesis of
      `SharedSubtypeVTB.subtype_of_le`). -/
  sharedView : ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode}
    {τ : BC.Value}, m.IsShared →
    BC.Ctx.Le Γ Γ' →
    Value.SatBelowModeB Γ' U m source →
    SharedSubtypeVTB D Δ U Γ' m source τ →
    SharedSubtypeVTB D Δ U Γ' m target τ
  /-- Lean-only: the hidden constraints recorded for the source are recorded for the target or
      entailed, in every weakening of the context (so that the hypothesis of `sharedView` follows
      from that of the target, which the views up to saturation provide). -/
  shcRev : Value.ShcRev Γ source target
  placeEval : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∃ out' π',
      PlaceEval Γ Ω π target P capa out' π' ∧
      (∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true →
        (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
        ∀ {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
          Value.SatBelowModeB Γ U m out →
          SharedSubtypeVTB D Δ U Γ m out τ →
          SharedSubtypeVTB D Δ U Γ m out' τ)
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
  reservedRecords :
    Value.ReservedRecordsR (Value.RetainedTransform D Δ Γ) D Δ Γ source target
  sharedLoanUnique :
    source.SharedLoanUnique → target.SharedLoanUnique
  /-- Lean-only: the segments of the logical reads with live path conditions are kept
      (`Value.SegLive`): the transform only rewrites values a live segment does not enter. -/
  segLive : Value.SegLive Γ source target
  borrowEdgeOrigin :
    source.MutBorrowUnique →
    ∀ {ℓ ℓ' : LoanId},
      target.BorrowEdge ℓ ℓ' →
      source.BorrowEdge ℓ ℓ'
/-- The hidden constraints justified below the mode inside the target of an end transform
    give those of its source, in every weakening of the context. -/
theorem Value.EndTransform.satBelow_rev {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target) {Γ' : LftCtx} {H : Finset Lifetime}
    {m : BC.ExtSubtypeMode} (hle : BC.Ctx.Le Γ Γ') (hs : Value.SatBelow Γ' H m target) :
    Value.SatBelow Γ' H m source :=
  h.shcRev.satBelow hle hs

private theorem Value.EndTransform.compatType {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    {τ : BC.Value} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ :=
    hcompat.wellFormedL_target hD h.sourceWf
  have hshape :
      target.toBC.shape = τ.shape :=
    (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed).toShape.trans
      hcompat.toShape
  have hcl : τ.Closed :=
    (BC.Compat.closed_iff hD hcompat).mp (h.sourceWf.weak hD).toBC_closed
  exact BC.Compat.ofShapeRec h.targetWf.toBC hwfτ (h.targetWf.weak hD).toBC_closed hcl hshape

/-- The retained-value relation carried by `Value.EndTransform.cyclicLinks` is
    weaker than `Value.EndTransform` itself, given the transport of the retained value's typing
    (`htype`; for an end write, the positional write-back `HasType.endWrite_back`). -/
theorem Value.EndTransform.toRetainedTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    (htype : ∀ {τ_f : BC.Value}, HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f) :
    Value.RetainedTransform D Δ Γ source target where
  placeEval := fun hpe hcap => by
    obtain ⟨out', π', hpe', hpres⟩ := h.placeEval hpe hcap
    exact ⟨out', π', hpe', fun hwf => (hpres hwf).1⟩
  hasType := htype
  segLive := h.segLive

theorem Subtype.toEndTransform {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool} {source target : Value}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ (.ext Γ) Α Λ source target)
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (hcyc : target.cyclicSet ⊆ source.cyclicSet) (huniq : source.CyclicUnique) :
    Value.EndTransform D Δ Γ Α Λ source target := by
  refine {
    sourceWf := hsourceWf.to_allowDead
    targetWf := hsourceWf.subtype hD hsub
    subtypeBack := hback
    hiddenGrows := hsub.hiddenGrows
    sharedView := fun hm hΓΔ hsat hview =>
      hview.subtype_of_le hD hm hΓΔ (BC.Ctx.Le.refl Γ) (BC.Ctx.Le.refl Γ) hΓΔ
        hsourceWf hsat hsub
    shcRev := Value.ShcRev.subtype hsub
    placeEval := fun hpe hcap => by
      obtain ⟨out', π', hpe', hsteps⟩ :=
        hsub.placeEval_sameEnv hpe hcap _
      exact ⟨out', π', hpe', fun hwf =>
        ⟨hsteps.wellFormed hD ⟨_, hwf⟩,
          fun hm hsat hview => hsteps.sharedSubtypeB_true hD hm
            ⟨_, hwf.to_allowDead⟩ hsat hview⟩⟩
    mutLoanTargets := hsub.mutLoanTargets hD hsourceWf
    mutLoanOrigins := hsub.mutLoanOrigins hD hsourceWf
    mutBorrowTargets := ?_
    mutBorrowOrigins := hsub.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hsub.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hsub.sharedBorrowOrigins hD hsourceWf
    cyclicLinks := hsub.cyclicLinks.of_cyclicSet (fun _ => .refl) hcyc huniq
    reservedRecords :=
      Value.ReservedRecordsR.of_cyclicSet (fun _ => .refl) hsub.reservedRecords hcyc huniq
    sharedLoanUnique := fun huniq =>
      hsub.sharedLoanUnique_of_retarget huniq
    segLive := .of_subtype hsub
    borrowEdgeOrigin := ?_
  }
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    obtain ⟨Q', β, τ'_p, v'_c, htarget,
        htrace, hle, hpromise, hsteps⟩ :=
      (hsub.mutBorrowTargets hD hsourceWf).read hread
    exact ⟨Q', β, τ'_p, v'_c, htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q vis ℓ α v_inner hread husable
    obtain ⟨Q', vis', β, v'_inner, htarget,
        hbranches, hle, hsteps⟩ :=
      hsub.sharedLoanTargets.read hread husable
    exact ⟨Q', vis', β, v'_inner, htarget,
      hbranches, hle,
      ⟨fun hm hle' hsat hview => hsteps.sharedSubtypeB_of_le hD hm hle' (BC.Ctx.Le.refl _)
        (BC.Ctx.Le.refl _) hle'
        (hsourceWf.read
          (hread.append
            (.shrLoan rfl rfl (.base rfl rfl))))
        hsat hview,
        fun _ hs => hsteps.satBelow_rev hs, hsteps.segLive⟩,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hsteps'⟩ :=
          hsteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          fun hwf => ⟨hsteps'.wellFormed hD ⟨_, hwf⟩,
            fun hm hsat hview =>
              hsteps'.sharedSubtypeB_true hD hm ⟨_, hwf.to_allowDead⟩ hsat hview⟩⟩⟩
  · intro huniq ℓ ℓ' hedge
    cases hedge with
    | @mutLoan Q R vis α₀ α τ_p_0 τ_p current
        α'₀ α' τ'_f τs' houter hinner =>
        obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, γ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k δ₀ δ'₀ δ δ' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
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
          hsteps.mutLoanOrigin hD ⟨_, hwfCurrent.2.2.2.1⟩ hinner
        exact .mutLoan hsource hinner₀
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, δ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets hD hsourceWf).read hsource
        have htargetUnique : target.MutBorrowUnique := by
          intro S S' k ε₀ ε'₀ ε ε' ρ_p_0 ρ'_p_0 ρ_p ρ'_p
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

structure Env.RootEndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω Ω' : Env)
    (pos : Nat) (binder : Binder)
    (source target : Value) : Prop where
  get : Ω.bindings[pos]? = some (binder, source)
  output : Ω' = Ω.update pos target
  /-- A binding sits at the top level of the environment, so its enclosing
      shared-loan index is `∅` (`Env.WellFormed.bindingsWf`). -/
  transform :
    Value.EndTransform D Δ Γ ∅ Ω.loanSet source target

theorem Env.RootEndTransform.sourceLookup {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω.lookup pos = some source := by
  unfold Env.lookup
  rw [h.get]
  rfl

private theorem Env.RootEndTransform.targetLookup {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω'.lookup pos = some target := by
  rw [h.output]
  exact Env.lookup_update_self h.sourceLookup

private theorem Env.RootEndTransform.lookup_ne {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hne : pos ≠ changed) :
    Ω'.lookup pos = Ω.lookup pos := by
  rw [h.output]
  exact Env.lookup_update_ne hne.symm

theorem Env.RootEndTransform.reservedRecordsRel {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target) :
    Env.ReservedRecordsRelR (Value.RetainedTransform D Δ Γ) D Δ Γ Ω Ω' := by
  intro i
  by_cases hi : i = changed
  · subst i
    rw [h.sourceLookup, h.targetLookup]
    exact .some h.transform.reservedRecords
  · rw [h.lookup_ne hi]
    cases Ω.lookup i with
    | none => exact .none
    | some v => exact .some (Value.ReservedRecordsR.refl (fun _ => .refl) v)

private theorem Env.RootEndTransform.mutLoanTarget {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
        BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (latestFuture τ_f τs)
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
          rfl, rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩

private theorem Env.RootEndTransform.mutLoanOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
        BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (latestFuture τ_f τs)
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
          rfl, rfl, .refl rfl, ∅, BC.ExtSubtype.refl_ext _⟩

private theorem Env.RootEndTransform.mutBorrowTarget {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π' : Path) (β : Option Lifetime)
      (τ'_p : BC.Value) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
      π'.pos = π.pos ∧
      PathElems.borrowTrace π'.projs =
        PathElems.borrowTrace π.projs ∧
      PathElems.branches π'.projs =
        PathElems.branches π.projs ∧
      BC.LftGe Γ α β ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular τ'_p τ_p := by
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
          rfl, rfl, rfl, .refl rfl, BC.ExtSubtype.refl_ext _⟩

private theorem Env.RootEndTransform.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Value) (w_c : Value),
      EnvRead Ω π₀ (.mutBorrow ℓ β₀ β τ_p_0 σ_p w_c) ∧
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
      Value.LoanViewTransport D Δ Γ v_inner v'_inner ∧
      (∀ {Ω'' : Env} {ρ ρ_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω'' ρ v_inner P capa out ρ_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' ρ',
          PlaceEval Γ Ω'' ρ v'_inner P capa out' ρ' ∧
          (∀ {Α₀ : BC.LftSet}, out.WellFormed D Δ Γ Α₀ true →
            (∃ Α' : BC.LftSet, out'.WellFormed D Δ Γ Α' true) ∧
            ∀ {U : List (Option Lifetime)} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
              Value.SatBelowModeB Γ U m out →
              SharedSubtypeVTB D Δ U Γ m out τ →
              SharedSubtypeVTB D Δ U Γ m out' τ)) := by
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
          rfl, rfl, .refl rfl, Value.LoanViewTransport.refl _,
          fun hpe hcap => ⟨_, _, hpe,
            fun hwf => ⟨⟨_, hwf⟩, fun _ _ hview => hview⟩⟩⟩

theorem Env.RootEndTransform.sharedBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Value}
    {β : Option Lifetime} {τ' : BC.Value}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ α₀ τ₀ β τ')) :
    ∃ (π₀ : Path) (α : Option Lifetime) (τ : BC.Value),
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
      π₀.pos = π.pos ∧
      PathElems.branches π₀.projs =
        PathElems.branches π.projs ∧
      BC.LftLe Γ β α ∧
      SharedViewSteps D Δ Γ τ τ' := by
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
          rfl, rfl, .refl rfl, .refl⟩

private theorem Env.RootEndTransform.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    target.SharedLoanUnique :=
  h.transform.sharedLoanUnique
    (h.sourceRootSharedLoanUnique hwf)

theorem Env.RootEndTransform.slUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Value} {v v' : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) →
      EnvRead Ω' π' (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p v') →
      π' = π := by
  intro π π' ℓ α₀ α'₀ α α' τ_p_0 τ'_p_0 τ_p τ'_p v v'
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId}
      {α_l₀ α_l' : Lifetime} {τ_f : BC.Value}
      {τs' : List BC.Value},
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') →
      ∃ (π_b' : Path) (α_b₀ : Lifetime)
        (α_b' : Option Lifetime) (τ_p_0' τ_p' : BC.Value)
        (v_c' : Value),
        EnvRead Ω' π_b'
          (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_l' vis' ℓ α_l₀ α_l' τ_f τs' hloan'
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanOrigin hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_c,
      hborrow, hrelated⟩ :=
    hwf.mlToMb hloan
  obtain ⟨π_b', α_b', τ_p', v_c',
      hborrow', hposBorrow, htraceBorrow,
      hbranchesBorrow, hleBorrow, hpromise⟩ :=
    h.mutBorrowTarget hborrow
  exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', hborrow',
    hrelated.1,
    BC.ExtSubtype.trans_ext
      hpromise hrelated.2⟩

theorem Env.RootEndTransform.mbToMl {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α_b₀ : Lifetime} {α_b' : Option Lifetime}
      {τ_p_0' τ_p' : BC.Value} {v_c' : Value},
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') →
      ∃ (π_l' : Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l'
          (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_b' ℓ α_b₀ α_b' τ_p_0' τ_p' v_c' hborrow'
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
    BC.ExtSubtype.trans_ext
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Value),
      EnvRead Ω' π' (.cyclicMutLoan vis' ℓ Α_c β τ_f τs') ∧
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Value),
      EnvRead Ω π₀ (.cyclicMutLoan vis₀ ℓ Α_c β τ_f τs₀) ∧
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value)
      (v'_c : Value),
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α_c β τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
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
        obtain ⟨Q', β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, htarget, hrel, htrace⟩ :=
          h.transform.cyclicLinks.borrowTarget hinner
        exact ⟨⟨π.pos, Q'⟩, β, τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c,
          .base h.targetLookup htarget, hrel, rfl, htrace⟩
      · exact ⟨π, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          .base (by rw [h.lookup_ne hpos]; exact hlook) hinner,
          .refl, rfl, rfl⟩

private theorem Env.RootEndTransform.cyclicMutBorrowOrigin {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hread : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π₀ : Path) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Value)
      (v₀_c : Value),
      EnvRead Ω π₀ (.cyclicMutBorrow ℓ Α_c β τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c v₀_c) ∧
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
        obtain ⟨Q₀, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c, hsource, hrel, htrace⟩ :=
          h.transform.cyclicLinks.borrowOrigin hinner
        exact ⟨⟨π.pos, Q₀⟩, β, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c,
          .base h.sourceLookup hsource, hrel, rfl, htrace⟩
      · exact ⟨π, α, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
          .base (by rw [← h.lookup_ne hpos]; exact hlook) hinner,
          .refl, rfl, rfl⟩

/-- Every value read in the output of a root end-transform is well formed: the changed
    binding by the transform's `targetWf`, the others by the source environment. -/
private theorem Env.RootEndTransform.read_wellFormed {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {v : Value}
    (hread : EnvRead Ω' π v) : ∃ Α, v.WellFormed D Δ Γ Α true := by
  have hD := hwf.declsWf
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj (hlook.symm.trans h.targetLookup)
        subst root
        exact h.transform.targetWf.read hinner
      · exact ⟨_, Env.wellFormed_read_at hwf.bindingsWf
          (.base (by rw [← h.lookup_ne hpos]; exact hlook) hinner)⟩

theorem Env.RootEndTransform.cmlToCmb {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α' : Option Lifetime} {τ_f : BC.Value} {τs' : List BC.Value},
      EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') →
      ∃ (π_b' : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Value)
        (v_c : Value),
        EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        BC.Compat D τ_c τ_f := by
  intro π_l' vis' ℓ Α_c α' τ_f τs' hloan'
  obtain ⟨π_l, vis, α, τs, hloan, _, _⟩ := h.cyclicMutLoanOrigin hloan'
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmb hloan
  obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hrel, _, _⟩ :=
    h.cyclicMutBorrowTarget hborrow
  have hwb := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  obtain ⟨_, hwb'⟩ := h.read_wellFormed hwf hborrow'
  have hcur := Value.cyclicMutBorrow_compat_of_hasType hwf.declsWf hwb' (hrel.hasType hwb.2.2.1)
  exact ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hcur.symm.trans htype⟩

theorem Env.RootEndTransform.cmbToCml {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_b' : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') ∧
        BC.Compat D τ_c τ_f := by
  intro π_b' ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow'
  obtain ⟨π_b, β₀, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c, hborrow, hrel, _, _⟩ :=
    h.cyclicMutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := hwf.cmbToCml hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ := h.cyclicMutLoanTarget hloan
  have hwb := Env.wellFormed_read_at hwf.bindingsWf hborrow hwf.declsWf
  obtain ⟨_, hwb'⟩ := h.read_wellFormed hwf hborrow'
  have hcur := Value.cyclicMutBorrow_compat_of_hasType hwf.declsWf hwb' (hrel.hasType hwb.2.2.1)
  exact ⟨π_l', vis', α', τ_f, τs', hloan', hcur.symm.trans htype⟩

/-! ### The merged UNICITY fields under a root end-transform -/

theorem Env.RootEndTransform.rlToRb {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω' π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ π_b res_b α_b β_b p_b f_b₀ f_b ts_b,
      EnvRead Ω' π_b (.resBorrow res_b ℓ a₀ α_b p_b ts_b b₀ β_b f_b₀ f_b) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p p_b ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_l, res₀, vis₀, α₀, p₀, c₀, β₀, ts₀, hl₀, hp₀, hpos, htrace⟩ := hr.resLoan_origin hl
  obtain ⟨ρ_b, res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
  obtain ⟨π_b, res_b', α_b', ts_b', β_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
    hr.resBorrow_target hb
  exact ⟨π_b, res_b', α_b', β_b', p_b, g_b', f_b', ts_b', hb', BC.ExtSubtype.trans_ext hp₀ hp,
    BC.ExtSubtype.trans_ext hf' hf⟩

theorem Env.RootEndTransform.rbToRl {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p f₀ f : BC.Value} {ts : List BC.Value}
    (hb : EnvRead Ω' π (.resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f)) :
    ∃ π_l res vis α_l β_l p_l f_l ts_l c, EnvRead Ω' π_l (.resLoan res ℓ a₀ α_l p_l c vis b₀ β_l f_l ts_l) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p_l p ∧ BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f_l := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_b, res₀, α₀, ts₀, β₀, g₀, f₀', hb₀, hf₀, hpos, htrace⟩ := hr.resBorrow_origin hb
  obtain ⟨ρ_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
  obtain ⟨π_l, res', vis', α_l', p_l', c', β_l', ts_l', hl', hp', hpos', htrace'⟩ := hr.resLoan_target hl
  exact ⟨π_l, res', vis', α_l', β_l', p_l', f_l, ts_l', c', hl', BC.ExtSubtype.trans_ext hp' hp, BC.ExtSubtype.trans_ext hf₀ hf⟩

theorem Env.RootEndTransform.crlToCrb {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ π_b β_b f_b₀ f_b p ts_b,
      EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_c b₀ β_b f_b₀ f_b p ts_b) ∧
      (∃ τ_c, HasType D Δ Γ ∅ c τ_c ∧ BC.Compat D τ_c p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_l, vis₀, β₀, ts₀, c₀, hl₀, hcur, hpos, htrace⟩ := hr.cyclicResLoan_origin hl
  obtain ⟨ρ_b, β_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
  obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', hf', hpos', htrace'⟩ := hr.cyclicResBorrow_target hb
  exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb', ht.imp fun _ hp => ⟨hcur.hasType hp.1, hp.2⟩, BC.ExtSubtype.trans_ext hf' hf⟩

theorem Env.RootEndTransform.crbToCrl {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {f₀ f p : BC.Value} {ts : List BC.Value}
    (hb : EnvRead Ω' π (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts)) :
    ∃ π_l vis β_l f_l ts_l c, EnvRead Ω' π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l c) ∧
      (∃ τ_c, HasType D Δ Γ ∅ c τ_c ∧ BC.Compat D τ_c p) ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f f_l := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_b, β₀, ts₀, g₀, f₀', hb₀, hf₀, hpos, htrace⟩ := hr.cyclicResBorrow_origin hb
  obtain ⟨ρ_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
  obtain ⟨π_l, vis', β_l', ts_l', c', hl', hcur, hpos', htrace'⟩ := hr.cyclicResLoan_target hl
  exact ⟨π_l, vis', β_l', f_l, ts_l', c', hl', ht.imp fun _ hp => ⟨hcur.hasType hp.1, hp.2⟩, BC.ExtSubtype.trans_ext hf₀ hf⟩

/-- The content conjunct `Env.WellFormed.cmbContent` (P-SHV) under a root end-transform: the
    retained value changes by a `Value.RetainedTransform`, which transports typing. -/
theorem Env.RootEndTransform.cmbContent {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π_b' : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
        (τ_f : BC.Value) (τs' : List BC.Value),
        EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') ∧
        HasType D Δ Γ ∅ v_c τ_f := by
  intro π_b' ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow'
  obtain ⟨π_b, β₀, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c, hborrow, hrel, _, _⟩ :=
    h.cyclicMutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := hwf.cmbContent hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ := h.cyclicMutLoanTarget hloan
  exact ⟨π_l', vis', α', τ_f, τs', hloan', hrel.hasType htype⟩

/-- The content conjunct `Env.WellFormed.crlContent` (P-SHV) under a root end-transform. -/
theorem Env.RootEndTransform.crlContent {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {c : Value}
    (hl : EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ π_b β_b f_b₀ f_b p ts_b,
      EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_c b₀ β_b f_b₀ f_b p ts_b) ∧
      HasType D Δ Γ ∅ c p := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_l, vis₀, β₀, ts₀, c₀, hl₀, hcur, hpos, htrace⟩ := hr.cyclicResLoan_origin hl
  obtain ⟨ρ_b, β_b, f_b₀, f_b, p, ts_b, hb, ht⟩ := hwf.crlContent hl₀
  obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', hf', hpos', htrace'⟩ := hr.cyclicResBorrow_target hb
  exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb', hcur.hasType ht⟩

/-- Which of the three loan constructors a value is, or `0`. -/
private def Value.loanKindIdx : Value → Nat
  | .mutLoan .. => 1
  | .cyclicMutLoan .. => 2
  | .shrLoan .. => 3
  | .resLoan .. => 4
  | .cyclicResLoan .. => 5
  | _ => 0

private def Value.borrowKindIdx : Value → Nat
  | .mutBorrow .. => 1
  | .cyclicMutBorrow .. => 2
  | .resBorrow .. => 3
  | .cyclicResBorrow .. => 4
  | _ => 0

private theorem Value.loanKindIdx_eq_three {v : Value}
    (h : v.loanKindIdx = 3) : ∃ vis ℓ α w, v = .shrLoan vis ℓ α w := by
  cases v with
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
  | ghost =>
      simp [Value.loanKindIdx] at h
  | lit => simp [Value.loanKindIdx] at h
  | var => simp [Value.loanKindIdx] at h
  | tuple => simp [Value.loanKindIdx] at h
  | adt => simp [Value.loanKindIdx] at h
  | mutLoan => simp [Value.loanKindIdx] at h
  | mutBorrow => simp [Value.loanKindIdx] at h
  | deadMutBorrow => simp [Value.loanKindIdx] at h
  | cyclicMutLoan => simp [Value.loanKindIdx] at h
  | cyclicMutBorrow => simp [Value.loanKindIdx] at h
  | virtualMutLoan => simp [Value.loanKindIdx] at h
  | fakeMutLoan => simp [Value.loanKindIdx] at h
  | shrLoan vis ℓ α w => exact ⟨vis, ℓ, α, w, rfl⟩
  | shrBorrow => simp [Value.loanKindIdx] at h
  | deadShrBorrow => simp [Value.loanKindIdx] at h
  | box => simp [Value.loanKindIdx] at h
  | bot => simp [Value.loanKindIdx] at h
  | ifThenElse => simp [Value.loanKindIdx] at h
  | fnPtr => simp [Value.loanKindIdx] at h

private theorem endTransform_loanId_mem {Ω : Env} {π : Path} {v : Value}
    {ℓ : LoanId} (hread : EnvRead Ω π v) (hid : v.loanId = some ℓ) :
    ℓ ∈ Ω.loanSet := by
  refine hread.loanSet_subset ?_
  rcases Value.loanId_eq_some_iff.mp hid with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

theorem Env.RootEndTransform.loanUnique {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π := by
  have hreserved := h.reservedRecordsRel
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
      ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ | ⟨visS, α, w, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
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
    · obtain ⟨ρ, res, vis, α, p, c, β, ts, hr, hp, hpos, ht⟩ := hreserved.resLoan_origin hread
      exact Or.inl ⟨ρ, _, hr, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq ht⟩
    · obtain ⟨ρ, vis, β, ts, c, hr, hcur, hpos, ht⟩ := hreserved.cyclicResLoan_origin hread
      exact Or.inl ⟨ρ, _, hr, rfl, rfl, hpos, PathElems.branches_eq_of_borrowTrace_eq ht⟩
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
        ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, A, α, τ_f, τs, rfl⟩ |
          ⟨visS, α, w, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', A', α', τ'_f, τs', rfl⟩ |
            ⟨visS', α', w', rfl⟩
          | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · exact EnvRead.mutLoan_paths_eq_of_branches hread hread'
            htargetPos htargetBranches
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', A', α', τ'_f, τs', rfl⟩ |
            ⟨visS', α', w', rfl⟩
          | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact EnvRead.cyclicMutLoan_paths_eq_of_branches hread hread'
            htargetPos htargetBranches
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨vis', α'₀, α', τ'_f, τs', rfl⟩ | ⟨vis', A', α', τ'_f, τs', rfl⟩ |
            ⟨visS', α', w', rfl⟩
          | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact h.slUnique hwf hread hread'
        · exact absurd hsame (by simp [Value.loanKindIdx])
        · exact absurd hsame (by simp [Value.loanKindIdx])
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl
            (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl
            (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
      · rcases Value.loanId_eq_some_iff.mp hid' with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · simp [Value.loanKindIdx] at hsame
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl
            (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
        · exact hreserved.unique true hwf.loanUnique hread hread' rfl rfl
            (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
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
    {Γ : LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π := by
  have hreserved := h.reservedRecordsRel
  have pullback : ∀ {π : Path} {ℓ : LoanId} {v : Value},
      EnvRead Ω' π v → v.mutBorrowId = some ℓ →
      ∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
        v₀.borrowKindIdx = v.borrowKindIdx ∧
        π₀.pos = π.pos ∧
        PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
    intro π ℓ v hread hid
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨A, β, _, τ_p, _, τ_c, w, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · obtain ⟨π₀, β₀, β, σ_p, w₀, hsource, hpos, htrace, _⟩ :=
        h.mutBorrowOrigin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, γ, _, σ_p, _, σ_c, w₀, hsource, _, hpos, htrace⟩ :=
        h.cyclicMutBorrowOrigin hread
      exact ⟨π₀, _, hsource, rfl, rfl, hpos, htrace⟩
    · obtain ⟨π₀, res₀, α₀, ts₀, β₀, g₀, f₀, hr, hf, hpos, ht⟩ :=
        hreserved.resBorrow_origin hread
      exact ⟨π₀, _, hr, rfl, rfl, hpos, ht⟩
    · obtain ⟨π₀, β₀, ts₀, g₀, f₀, hr, hf, hpos, ht⟩ := hreserved.cyclicResBorrow_origin hread
      exact ⟨π₀, _, hr, rfl, rfl, hpos, ht⟩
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
    ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨A, β, _, τ_p, _, τ_c, w, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨α'₀, α', τ'_p₀, τ'_p, w', rfl⟩ | ⟨A', β', _, τ'_p, _, τ'_c, w', rfl⟩
    | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · exact EnvRead.mutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨α'₀, α', τ'_p₀, τ'_p, w', rfl⟩ | ⟨A', β', _, τ'_p, _, τ'_c, w', rfl⟩
    | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl

/-- A write whose path is **not a prefix** of `R` leaves the descent index along
    `R` untouched: the write replaces a subtree and rebuilds every node above it
    with the same head, and the head is all `Value.alphaAt` reads. -/
theorem Value.alphaAt_write {Α : BC.LftSet} {w new out : Value} {P R : PathElems}
    (hwrite : Write w P new out) (hnp : ¬ (P <+: R)) :
    Value.alphaAt Γ Α out R = Value.alphaAt Γ Α w R := by
  induction hwrite generalizing Α R with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      cases R with
      | nil => rfl
      | cons f R =>
          cases f with
          | ifThenElse => exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | var | deref | loan | cycle | bot | field => rfl
  | resLoan hv hp ho hi ih | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih | cyclicResLoan hv hp ho hi ih | ghost hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      cases R with
      | nil => rfl
      | cons f R =>
          cases f with
          | loan => exact ih (fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          | var | deref | cycle | bot | field | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | field _ | ifThenElse => rfl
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
          | ifThenElse => rfl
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
  | @fieldAdt _ _ _ vi vi' T n? cons αs τs vs _ i _ _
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
          | ifThenElse => rfl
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
    Ω'.alphaAt Γ ρ = Ω.alphaAt Γ ρ := by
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
