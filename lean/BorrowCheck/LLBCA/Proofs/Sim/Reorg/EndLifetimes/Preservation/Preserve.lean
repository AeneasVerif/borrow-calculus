module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.AnnotationsWf
public import BorrowCheck.LLBCA.Proofs.Typing.EndableGate

public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.SequenceLinks
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.Endable
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedEndTransport
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.BCFieldTypesExists
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport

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
    TyVarForget Δ name := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | var htarget hconstraint =>
      injection htarget with hname _
      subst hname
      exact hconstraint
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

private theorem Forgettable.tuple_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vs : List Value}
    (h : Forgettable D Δ Γ Α inside (.tuple vs)) :
    ∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i] := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | tuple htarget hcomponents =>
      injection htarget with hvs
      subst hvs
      exact hcomponents
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

theorem Forgettable.deadMutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value}
    (h : Forgettable D Δ Γ Α inside (.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c v?)) :
    BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ τ_c τ_p := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | deadMutBorrow htarget hbc =>
      injection htarget with hβ hp₀ hp hc₀ hc hv
      subst hβ
      subst hp
      subst hc
      exact hbc
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

theorem Forgettable.cyclicMutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) :
    BC.Subtype D Δ.toBC Γ ∅ τ_c τ_p ∧
      Forgettable D Δ Γ ∅ true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | cyclicMutBorrow htarget hsub hbc =>
      injection htarget with _ _ hβ hp₀ hp hc₀ hc hv
      subst hβ
      subst hp
      subst hc
      subst hv
      exact ⟨hsub, hbc.change_alpha_inside⟩
  | pinnedMutBorrow htarget => cases htarget
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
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
  | variants htarget => simp at htarget

theorem Forgettable.pinnedMutBorrow_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v)) :
    BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ τ_c τ_p ∧
      Forgettable D Δ Γ ∅ true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | pinnedMutBorrow htarget hsub hbc =>
      injection htarget with _ _ hβ _ hp hc hv
      subst hβ hp hc hv
      exact ⟨hsub, hbc.change_alpha_inside⟩
  | cyclicMutBorrow htarget => cases htarget
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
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
  | variants htarget => simp at htarget

private theorem Forgettable.virtualMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β₀ β : Lifetime} {v : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : Forgettable D Δ Γ Α inside (.virtualMutLoan β₀ β v τ_f τs)) :
    BC.Forgettable D Δ.toBC Γ Α inside
        (.mutLoan (some β) (latestFuture τ_f τs)) ∧
      Forgettable D Δ Γ Α inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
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
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

theorem Forgettable.fakeMutLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.fakeMutLoan β v)) :
    (inside = true ∨ BC.LftDead Γ β) ∧ Forgettable D Δ Γ Α inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | fakeMutLoan htarget hallow hinner =>
      injection htarget with hβ hv
      subst hβ
      subst hv
      exact ⟨hallow, hinner⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

theorem Forgettable.shrLoan_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vis : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.shrLoan vis ℓ β v)) :
    (vis = true →
        inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) ∧
      Forgettable D Δ Γ (if vis = true then insert β Α else Α) inside v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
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
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

private theorem Forgettable.box_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.box v)) :
    Forgettable D Δ Γ Α true v := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | box htarget hinner =>
      injection htarget with hv
      subst hv
      exact hinner
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hfields => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

private theorem Forgettable.adtValue_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {T : String} {n : Nat}
    {cons : Bool} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value}
    (h : Forgettable D Δ Γ Α inside (.adt T n cons αs τs vs ηs ζ φ)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (cons = true ↔ αs = none) ∧
      T_d.typeVars.length = τs.length ∧
      n < T_d.constructors.length ∧
      vs.length = (T_d.ctor n).fields.length ∧
      (cons = false ∧ φ = false →
        ∃ lfts θ₀, αs = some (lfts, θ₀) ∧ T_d.lifetimes.length = lfts.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (lfts.map BC.LftVar.ofOpt) τs)) ∧
      (∀ k (hk : k < vs.length), Forgettable D Δ (Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)))
        Α inside vs[k]) := by
  cases h with
  | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
  | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv => cases hv
  | adt htarget hd hlenα hlenτ hm hlenvs hclause hΓh hfields =>
      injection htarget with hT hn hc hαs hτs hvs hη hζ hφ
      subst hT
      subst hn
      subst hc
      subst hαs
      subst hτs
      subst hvs
      subst hη
      subst hζ
      subst hφ
      subst hΓh
      exact ⟨_, hd, hlenα, hlenτ, hm, hlenvs, hclause, hfields⟩
  | var htarget hconstraint => simp at htarget
  | lit htarget => simp at htarget
  | tuple htarget hcomponents => simp at htarget
  | mutBorrow htarget hsub hinner => simp at htarget
  | deadMutBorrow htarget hbc => simp at htarget
  | mutLoan htarget hbc => simp at htarget
  | cyclicMutLoan htarget hbc => simp at htarget
  | cyclicMutBorrow htarget hsub hbc => simp at htarget
  | pinnedMutBorrow htarget hsub hbc => simp at htarget
  | virtualMutLoan htarget hbc hinner => simp at htarget
  | fakeMutLoan htarget hallow hinner => simp at htarget
  | shrLoan htarget hallow hinner => simp at htarget
  | shrBorrow htarget => simp at htarget
  | deadShrBorrow htarget => simp at htarget
  | box htarget hinner => simp at htarget
  | bot htarget => simp at htarget
  | fnPtr htarget => simp at htarget
  | variants htarget => simp at htarget

private theorem Forgettable.ifThenElse_inv {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (h : Forgettable D Δ Γ Α inside (.ifThenElse s b v τ_i_0 τ)) :
    Forgettable D Δ Γ Α inside v ∧ BC.Forgettable D Δ.toBC Γ Α inside τ := by
  cases h with
  | ifThenElse hv hc ht =>
      cases hv
      exact ⟨hc, ht⟩
  | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
  | cyclicMutLoan hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
  | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | box hv | adt hv | bot hv | fnPtr hv | variants hv => cases hv

/-- Side condition of `Value.EndWritePreserves.forgettable`: the write position
    carries the well-formedness index `Α`, while the forgettability obligation
    is stated at an index `Α'` that is *not* tied to it, so the two may diverge
    along a path.

    The three disjuncts are the three ways the divergence is harmless.
    `inside = true` makes the forgettability index inert
    (`Forgettable.change_alpha_inside`). A `Frozen` source has no dead lifetime
    anywhere, which is what the `.var` clause of `Value.WellFormed` — the one
    clause that states its forgettability obligation at the fixed index `∅` —
    needs in order to descend at all. Failing both, every lifetime the descent
    accumulated must be retargetable into `Α'`, which is exactly
    `Forgettable.change_alpha`'s premise. The orderings are read in the context `Γe` of the
    forgettability (`kill(Γ, Α)` by default, a field context of a folded value below it). -/
def ForgetSide (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Α Α' : BC.LftSet) (inside : Bool) (source : Value)
    (Γe : BC.LftCtx := Γ.kill Alpha) : Prop :=
  inside = true ∨ source.Frozen (Γ.kill Alpha) ∨
    ∀ β ∈ Α, BC.LftDead Γe β ∨
      ∃ γ ∈ Α', BC.LftLe Γe β γ

theorem ForgetSide.inside {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {source : Value} {Γe : BC.LftCtx} :
    ForgetSide Γ Alpha Α Α' true source Γe :=
  Or.inl rfl

theorem ForgetSide.of_frozen {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source : Value} {Γe : BC.LftCtx}
    (h : source.Frozen (Γ.kill Alpha)) :
    ForgetSide Γ Alpha Α Α' inside source Γe :=
  Or.inr (Or.inl h)

theorem ForgetSide.empty {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α' : BC.LftSet} {inside : Bool} {source : Value} {Γe : BC.LftCtx} :
    ForgetSide Γ Alpha ∅ Α' inside source Γe :=
  Or.inr (Or.inr (fun _ hβ => absurd hβ (by simp)))

/-- The orderings of `ForgetSide` move to a context with more orderings and deaths. -/
theorem ForgetSide.ctxLe {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source : Value} {Γe Γe' : BC.LftCtx}
    (h : ForgetSide Γ Alpha Α Α' inside source Γe) (hle : BC.Ctx.Le Γe Γe') :
    ForgetSide Γ Alpha Α Α' inside source Γe' := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr fun β hβ =>
      (h β hβ).imp hle.lftDead fun ⟨γ, hγ, hl⟩ => ⟨γ, hγ, hle.lftLe hl⟩)

/-- Descent through a wrapper that leaves the well-formedness index alone. -/
theorem ForgetSide.descend {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source child : Value} {Γe : BC.LftCtx}
    (h : ForgetSide Γ Alpha Α Α' inside source Γe)
    (hfrozen :
      source.Frozen (Γ.kill Alpha) → child.Frozen (Γ.kill Alpha)) :
    ForgetSide Γ Alpha Α Α' inside child Γe := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hfrozen h))
  · exact Or.inr (Or.inr h)

/-- Descent through a *visible* shared loan whose content is checked at the grown
    forgettability index too. -/
theorem ForgetSide.descend_insert_both {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source child : Value} {Γe : BC.LftCtx}
    {α : Option Lifetime}
    (h : ForgetSide Γ Alpha Α Α' inside source Γe)
    (hfrozen :
      source.Frozen (Γ.kill Alpha) → child.Frozen (Γ.kill Alpha)) :
    ForgetSide Γ Alpha (insert α Α) (insert α Α') inside child Γe := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hfrozen h))
  · refine Or.inr (Or.inr fun β hβ => ?_)
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · exact Or.inr ⟨β, Finset.mem_insert_self _ _, .reflOld rfl⟩
    · exact (h β hβ).imp_right fun ⟨γ, hγ, hl⟩ => ⟨γ, Finset.mem_insert_of_mem hγ, hl⟩

/-- Descent through a *visible* shared loan, which grows the well-formedness
    index by the loan's lifetime. The extra fact is exactly the side condition
    `Forgettable-SharedLoan` already carries for that loan. -/
theorem ForgetSide.descend_insert {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α Α' : BC.LftSet} {inside : Bool} {source child : Value} {Γe : BC.LftCtx}
    {α : Option Lifetime}
    (h : ForgetSide Γ Alpha Α Α' inside source Γe)
    (hfrozen :
      source.Frozen (Γ.kill Alpha) → child.Frozen (Γ.kill Alpha))
    (hα : inside = true ∨ BC.LftDead Γe α ∨
      ∃ γ ∈ Α', BC.LftLe Γe α γ) :
    ForgetSide Γ Alpha (insert α Α) Α' inside child Γe := by
  rcases hα with hins | hα
  · exact Or.inl hins
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (hfrozen h))
  · refine Or.inr (Or.inr (fun β hβ => ?_))
    rcases Finset.mem_insert.mp hβ with rfl | hβ
    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hα
    · exact h β hβ

/-- The contexts in which the write transport rebuilds forgettability: `K = kill(Γ, Α)` and the
    field contexts `Γe ∪ {η⃗, ζ ≤ η⃗}` of the folded values below the write position, between `K`
    and a context `U` in which the hidden lifetimes are live (`U = K` when they are live in `K`,
    `U = K ∪ {hidden(Ω), ∅}` otherwise). -/
def EndFieldCtx (K U Γe : BC.LftCtx) : Prop :=
  U.constraints ⊆ Γe.constraints ∧ Γe.frozen = K.frozen ∧
    (∀ x ∈ K.live, x ∈ Γe.live) ∧ ∀ x ∈ Γe.live, x ∈ U.live

theorem EndFieldCtx.ctxLe {K U Γe : BC.LftCtx} (h : EndFieldCtx K U Γe) : BC.Ctx.Le U Γe :=
  ⟨fun _ hc => .assum (h.1 hc), fun x hx => .dead rfl fun hl => hx (h.2.2.2 x hl)⟩

theorem EndFieldCtx.self (K : BC.LftCtx) : EndFieldCtx K K K :=
  ⟨fun _ h => h, rfl, fun _ h => h, fun _ h => h⟩

/-- `K` is below `K ∪ {X, ∅}`. -/
theorem EndFieldCtx.extend_nil (K : BC.LftCtx) (X : List Lifetime) :
    EndFieldCtx K (K.extend X []) K :=
  ⟨fun _ hc => (BC.LftCtx.mem_extend_nil_constraints).mp hc, rfl, fun _ h => h,
    fun x hx => (BC.LftCtx.extend_nil_live K X x).2 (Or.inl hx)⟩

/-- The field context of a folded value whose hidden lifetimes are live in `U`. -/
theorem EndFieldCtx.extend {K U Γe : BC.LftCtx} (h : EndFieldCtx K U Γe)
    {ηs : List Lifetime} (ζ : Option Lifetime) (hη : ∀ η ∈ ηs, η ∈ U.live) :
    EndFieldCtx K U (Γe.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))) := by
  have hC := BC.anchorConstraints_longer ζ ηs
  refine ⟨fun _ hc => BC.LftCtx.constraints_subset_extend_of_longer hC (h.1 hc), ?_,
    fun x hx => (BC.LftCtx.mem_extend_live_iff_of_longer hC).2 (Or.inl (h.2.2.1 x hx)),
    fun x hx => ?_⟩
  · rw [BC.LftCtx.extend_eq_extendPre_of_longer hC]
    exact h.2.1
  · rcases (BC.LftCtx.mem_extend_live_iff_of_longer hC).mp hx with hx | hx
    · exact h.2.2.2 x hx
    · exact hη x hx

theorem EndFieldCtx.ctxLe_empty {Ξ Γe : BC.LftCtx}
    (h : EndFieldCtx (Ξ.kill ∅) (Ξ.kill ∅) Γe) : BC.Ctx.Le Ξ Γe := by
  have hle := h.ctxLe
  rwa [BC.LftCtx.killSet_empty] at hle

theorem EndFieldCtx.dead_back {K U Γe : BC.LftCtx} (h : EndFieldCtx K U Γe)
    {α : Option Lifetime} (hd : BC.LftDead Γe α) : BC.LftDead K α := by
  cases hd with
  | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn (h.2.2.1 _ hl)

/-- Hidden lifetimes live in `K` are live in every field context above `K`. -/
theorem EndFieldCtx.hiddenLive {K U Γe : BC.LftCtx} (h : EndFieldCtx K U Γe) {v : Value}
    (hv : v.HiddenLive K) : v.HiddenLive Γe :=
  fun η hη => h.2.2.1 η (hv η hη)

/-- Fold anchors dead in `U` are dead in every field context below `U`. -/
theorem EndFieldCtx.anchorsDead {K U Γe : BC.LftCtx} (h : EndFieldCtx K U Γe) {v : Value}
    (hv : v.AnchorsDead U) : v.AnchorsDead Γe :=
  hv.mono fun _ hd => by
    cases hd with
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
    | dead hdeq hn => cases hdeq; exact .dead rfl fun hl => hn (h.2.2.2 _ hl)

/-- `Α` is the enclosing target-side shared-loan index **at the write
    position's root**: `Value.endWrite_preserves` descends the write path, and
    the index moves with the descent exactly as `Value.WellFormed` and
    `BC.Subtype` move it (reset behind a borrow, grown at a visible shared
    loan), so the statement cannot be pinned at any fixed index. -/
structure Value.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (Alpha : Finset Lifetime)
    (hidden : Bool) (source target : Value)
    (allowDead : Bool := false) (U : BC.LftCtx := Γ.kill Alpha) : Prop where
  wellFormed : target.WellFormed D Δ (Γ.kill Alpha) Α allowDead
  endable : hidden = false → target.Endable D Δ (Γ.kill Alpha)
  subtype : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α target.toBC source.toBC
  /-- Forgettability transfers to the written value at an index `Α'` unrelated
      to the write position's own index `Α`, under `ForgetSide`. The
      replacement is BC-below the value it replaces, so it is forgettable
      wherever that value was; every wrapper along the path then re-applies its
      own rule. The side condition is what reconciles the two indices — see
      `ForgetSide`; it is needed because the `.var` clause of
      `Value.WellFormed` states its forgettability obligation at `∅`, not at the
      ambient index. -/
  forgettable : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha Α Α' inside source U →
      Forgettable D Δ Γe Α' inside source →
      Forgettable D Δ Γe Α' inside target

/-- `HasType.ofSubtypeBack` with the backward subtyping step taken at the
    *ambient* index instead of `∅`: transitivity composes at whatever index the
    two steps share, and the descent here supplies the step at the ambient one. -/
private theorem HasType.ofSubtypeBack_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {source target : Value}
    {τ : BC.Ty}
    (hback : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  exact BC.Subtype.trans hback h

private theorem Values.Endable.get {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} (h : Values.Endable D Δ (Γ.kill Alpha) vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable D Δ (Γ.kill Alpha) := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.set {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {vs : List Value} {i : Nat} {v : Value}
    (h : Values.Endable D Δ (Γ.kill Alpha) vs)
    (hi : i < vs.length)
    (hv : v.Endable D Δ (Γ.kill Alpha)) :
    Values.Endable D Δ (Γ.kill Alpha) (vs.set i v) := by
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
  | pinnedMutBorrow hsourceEq hP htarget hinner ih =>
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
  | deadMutBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, hsource.2.2.2.1, hsource.2.2.2.2.1,
        ih hsource.2.2.2.2.2 hreadInner hnew⟩
  | deadShrBorrow hsourceEq hP htarget hinner ih =>
      subst hsourceEq
      subst hP
      subst htarget
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨hsource.1, hsource.2.1, hsource.2.2.1, ih hsource.2.2.2 hreadInner hnew⟩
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

  | @fieldAdt _ _ _ _ _ _ _ _ _ _ vs _ _ _ index _ _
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
  | @fieldVariants _ _ _ _ _ _ _ _ vs _ index _ _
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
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
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl (.refl) hsub
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl hsub (.refl)
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      cases res with
      | false =>
          cases vis with
          | false => exact .reflOld (by simp only [Value.toBC])
          | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simpa only [Value.toBC] using BC.SubtypeM.resLoan rfl rfl (.refl) (.refl)
            (.refl) (ih hback (hr.after_child rfl)
              (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2.2.2))
            (.refl)
  | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      exact .reflOld (by simp only [Value.toBC])
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      cases vis with
      | false | true => exact .reflOld (by simp only [Value.toBC])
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
      exact .reflOld (by simp only [Value.toBC])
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
        BC.SubtypeM.mutBorrow rfl rfl (.refl) (.refl)
            (ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2))
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | pinnedMutBorrow hsource hP htarget hinner ih =>
      intro _ _
      subst hsource
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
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
        BC.SubtypeM.mutLoan rfl rfl (.refl) (ih hback hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @deadMutBorrow source new target inner out α τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @deadShrBorrow source new target inner out α τ₀ τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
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
            BC.SubtypeM.shrLoanOld rfl rfl (.refl) (ih hback hreadInner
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
      · exact .reflOld (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hji h.symm)])
  | @fieldAdt source new target component out T n? cons αs τs vs _ _ _ index P Q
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
          | none => exact .reflOld (by simp only [Value.toBC])
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              ih hback hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2 _ (List.mem_of_getElem? hlookup))
          · exact .reflOld (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])
  | @fieldVariants source new target component out T n? τs vs V index P Q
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
      simp only [Value.AnnotationsWf] at hsw
      simp only [Value.toBC]
      obtain ⟨T_dF, -, -, -, hbcF⟩ := hsw.1
      refine BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun k hk _ => ?_)
      by_cases hki : k = index
      · subst k
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          ih hback hreadInner (hsw.2 _ (List.mem_of_getElem? hlookup))
      · exact .reflOld (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hki h.symm)])

theorem Value.AnnotationsWf.child {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {v c : Value} {e : PathElem} (h : v.AnnotationsWf D δ) (hc : v.childAt e = some c) :
    c.AnnotationsWf D δ :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A node rebuilt around one rewritten child keeps its forgettability sources. -/
local macro "src_same" : tactic =>
  `(tactic| (intro e' h; cases e' with
    | var => (first | rfl | nomatch h)
    | deref => (first | rfl | nomatch h)
    | loan => (first | rfl | nomatch h)
    | bot => (first | rfl | nomatch h)
    | cycle => (first | rfl | nomatch h)
    | field => (first | rfl | nomatch h)
    | ifThenElse => (first | rfl | nomatch h)))

/-- One step of `Value.HardCovered.write`: a node rebuilt around one rewritten child,
    with the same head and a BC image below the old one, stays covered. -/
private theorem Value.HardCovered.step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {n n' c c' : Value} {e : PathElem}
    (hsrc : BC.Subtype D Δ.toBC Γh ∅ n'.toBC n.toBC)
    (hhead : n.HardHeadLive Γh → n'.HardHeadLive Γh)
    (hchild : n.childAt e = some c) (hchild' : n'.childAt e = some c')
    (hother : ∀ e' c'', n'.childAt e' = some c'' → e' ≠ e → n.childAt e' = some c'')
    (hc : c.HardCovered D Δ Γh → c'.HardCovered D Δ Γh)
    (hmb : ∀ {w : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty}, n = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      BC.Subtype D Δ.toBC (Γh.killOpt (some α₀)) ∅ w.toBC τ_p →
      c'.HardCovered D Δ Γh → n'.HardCovered D Δ Γh)
    (hn : n.HardCovered D Δ Γh)
    (hsrcAt : ∀ e', n'.forgetSourceAt e' = none → n.forgetSourceAt e' = none := by src_same) :
    n'.HardCovered D Δ Γh := by
  cases hn with
  | source hsub hend hvalid => exact .source (hsrc.trans hsub) hend hvalid
  | forgettable hf => exact .forgettable (BC.Forgettable.of_subtype hsrc.of_empty_alpha hf)
  | killStep hv hk hw =>
      subst hv
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hchild
          subst hchild
          exact hmb rfl hk (hc hw)
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hchild
  | resKillStep hv _ _ =>
      subst hv
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hchild
  | cyclicResKillStep hv _ _ =>
      subst hv
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hchild
  | node hh hch =>
      refine .node (hhead hh) fun e' c'' hc'' hs'' => ?_
      by_cases he : e' = e
      · subst he
        rw [hchild'] at hc''
        cases hc''
        exact hc (hch _ c hchild (hsrcAt _ hs''))
      · exact hch e' c'' (hother e' c'' hc'' he) (hsrcAt _ hs'')

/-- **Writes keep a value covered by endable sources**, when the written value is
    BC-below the one it replaces and is itself covered whenever the replaced value is
    covered through its children. -/
theorem Value.HardCovered.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {old : Value} :
    ∀ {root root' : Value} {P : PathElems} {new : Value}, Write root P new root' →
      BC.Subtype D Δ.toBC Γh ∅ new.toBC old.toBC →
      (old.HardHeadLive Γh → (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none →
          c.HardCovered D Δ Γh) →
        new.HardCovered D Δ Γh) →
      (¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh → new.HardCovered D Δ Γh) →
      Read root P old → root.AnnotationsWf D Δ.toBC → root.HardCovered D Δ Γh →
      root'.HardCovered D Δ Γh := by
  intro root root' P new hw
  induction hw with
  | base hP hout =>
      intro hback hnew hnewKill hread _ hcov
      subst hP hout
      cases hread with
      | base _ h =>
          subst h
          cases hcov with
          | source hsub hend hvalid => exact .source (hback.trans hsub) hend hvalid
          | forgettable hf =>
              exact .forgettable (BC.Forgettable.of_subtype hback.of_empty_alpha hf)
          | node hh hch => exact hnew hh hch
          | killStep hv hk hw =>
              by_cases hh : old.HardHeadLive Γh
              · refine hnew hh fun e c h _ => ?_
                subst hv
                cases e with
                | deref =>
                    simp only [Value.childAt, Option.some.injEq] at h
                    subst h
                    exact hw
                | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h
              · exact hnewKill hh (.inl ⟨_, _, _, _, _, _, hv, hk, hw⟩)
          | resKillStep hv hk hf =>
              by_cases hh : old.HardHeadLive Γh
              · refine hnew hh fun e c h _ => ?_
                subst hv
                cases e with
                | var | deref | loan | cycle | bot | field | ifThenElse =>
                    simp [Value.childAt] at h
              · exact hnewKill hh (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
          | cyclicResKillStep hv hk hf =>
              by_cases hh : old.HardHeadLive Γh
              · refine hnew hh fun e c h _ => ?_
                subst hv
                cases e with
                | var | deref | loan | cycle | bot | field | ifThenElse =>
                    simp [Value.childAt] at h
              · exact hnewKill hh (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, hv, hk, hf⟩))
      | var _ hP | derefBox _ hP | derefMutBorrow _ hP | pinnedMutBorrow _ hP | cyclicMutBorrow _ hP
      | virtualMutLoan _ hP | fakeMutLoan _ hP | bot _ hP | shrLoan _ hP
      | deadMutBorrow _ hP | deadShrBorrow _ hP
      | activatedResBorrow _ hP | resLoan _ hP | activatedResLoan _ hP
      | cyclicResLoan _ hP | fieldTuple _ _ hP | fieldAdt _ _ hP | fieldVariants _ _ hP
      | ifThenElse _ hP => cases hP
  | var hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.var rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | var => exact absurd rfl he
          | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .var) rfl) hc) (fun h => by cases h) hcov
  | derefBox hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.derefBox rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .deref) rfl) hc) (fun h => by cases h) hcov
  | derefMutBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.derefMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .deref) rfl) hc)
        (fun h hk hc' => by
          cases h
          exact .killStep rfl
            (((Value.write_subtype_back (Α := ∅) (hread.after_child rfl) hw hback
              (hann.child (e := .deref) rfl)).mono (BC.Ctx.Le.kill_self Γh _)).trans hk) hc') hcov
  | pinnedMutBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.pinnedMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | deref => exact absurd rfl he
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .deref) rfl) hc) (fun h => by cases h) hcov
  | cyclicMutBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.cyclicMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | cycle => exact absurd rfl he
          | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .cycle) rfl) hc) (fun h => by cases h) hcov
  | virtualMutLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.virtualMutLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | fakeMutLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.fakeMutLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | bot hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.bot rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .bot) rfl) hc) (fun h => by cases h) hcov
  | deadMutBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.deadMutBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .bot) rfl) hc) (fun h => by cases h) hcov
  | deadShrBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.deadShrBorrow rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | bot => exact absurd rfl he
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .bot) rfl) hc) (fun h => by cases h) hcov
  | shrLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.shrLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | activatedResBorrow hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.activatedResBorrow rfl rfl rfl hw) hback hann) id rfl
        rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | resLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.resLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
        (fun _ h => Value.resLoan_forgetSourceAt_none h)
  | activatedResLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.activatedResLoan rfl rfl rfl hw) hback hann) id rfl
        rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | cyclicResLoan hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.cyclicResLoan rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .loan) rfl) hc) (fun h => by cases h) hcov
  | @fieldTuple _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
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
        (fun hc => ih hback hnew hnewKill (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) hc) (fun h => by cases h) hcov
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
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
        (fun hc => ih hback hnew hnewKill (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) hc) (fun h => by cases h) hcov
  | @fieldVariants _ _ _ _ _ _ _ _ _ _ i _ _ hv hi hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.fieldVariants rfl hi rfl rfl hw) hback hann) id
        (e := .field i) hi
        (by simp only [Value.childAt, List.getElem?_set_self hlt])
        (fun e' c'' h he => by
          cases e' with
          | field j =>
              have hji : i ≠ j := fun hij => he (by rw [hij])
              simpa only [Value.childAt, List.getElem?_set_ne hji] using h
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child (e := .field i) hi)
          (hann.child (e := .field i) hi) hc) (fun h => by cases h) hcov
  | ifThenElse hv hP hout hw ih =>
      intro hback hnew hnewKill hread hann hcov
      subst hv hP hout
      exact Value.HardCovered.step
        (Value.write_subtype_back hread (.ifThenElse rfl rfl rfl hw) hback hann) id rfl rfl
        (fun e' c'' h he => by
          cases e' with
          | ifThenElse => exact absurd rfl he
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at h)
        (fun hc => ih hback hnew hnewKill (hread.after_child rfl)
          (hann.child (e := .ifThenElse) rfl) hc) (fun h => by cases h) hcov

/-- Writing a value whose BC image is *above* the one it replaces raises the BC
    image of the whole value, at every index (the mirror of
    `Value.write_subtype_back`). -/
theorem Value.write_subtype_forward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {source target old new : Value} {P : PathElems}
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
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl (.refl) hsub
      | true =>
          simpa only [Value.toBC, if_true] using
            BC.SubtypeM.ifThenElse (s := s) (Α := Α) rfl rfl hsub (.refl)
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hi ih =>
      intro hr hsw
      subst hs; subst hp; subst ht
      cases res with
      | false =>
          cases vis with
          | false => exact .reflOld (by simp only [Value.toBC])
          | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simpa only [Value.toBC] using BC.SubtypeM.resLoan rfl rfl (.refl) (.refl)
            (.refl) (ih hfwd (hr.after_child rfl)
              (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2.2.2))
            (.refl)
  | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      exact .reflOld (by simp only [Value.toBC])
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hi ih =>
      intro hr _
      subst hs; subst ht
      cases vis with
      | false | true => exact .reflOld (by simp only [Value.toBC])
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
      exact .reflOld (by simp only [Value.toBC])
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
        BC.SubtypeM.mutBorrow rfl rfl (.refl) (.refl)
            (ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2))
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | pinnedMutBorrow hsource hP htarget hinner ih =>
      intro _ _
      subst hsource
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @virtualMutLoan source new target inner out α₀ α τ_f τs P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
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
        BC.SubtypeM.mutLoan rfl rfl (.refl) (ih hfwd hreadInner
            (by simp only [Value.AnnotationsWf] at hsw; exact hsw))
  | @bot source new target inner out τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @deadMutBorrow source new target inner out α τ_p_0 τ_p τ_c_0 τ_c P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
  | @deadShrBorrow source new target inner out α τ₀ τ P Q
      hsource hP htarget hinner ih =>
      intro _ _
      subst source
      subst htarget
      exact .reflOld (by simp only [Value.toBC])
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
            BC.SubtypeM.shrLoanOld rfl rfl (.refl) (ih hfwd hreadInner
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
      · exact .reflOld (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hji h.symm)])
  | @fieldAdt source new target component out T n? cons αs τs vs _ _ _ index P Q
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
          | none => exact .reflOld (by simp only [Value.toBC])
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              ih hfwd hreadInner (by simp only [Value.AnnotationsWf] at hsw; exact hsw.2 _ (List.mem_of_getElem? hlookup))
          · exact .reflOld (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])
  | @fieldVariants source new target component out T n? τs vs V index P Q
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
      simp only [Value.AnnotationsWf] at hsw
      simp only [Value.toBC]
      obtain ⟨T_dF, -, -, -, hbcF⟩ := hsw.1
      refine BC.SubtypeM.variants_set_fields_of_set hbcF (by simp) (fun k hk _ => ?_)
      by_cases hki : k = index
      · subst k
        simpa [List.getElem_map, List.getElem_set, hi, hget] using
          ih hfwd hreadInner (hsw.2 _ (List.mem_of_getElem? hlookup))
      · exact .reflOld (by
          simp [List.getElem_map,
            List.getElem_set_ne (fun h => hki h.symm)])

/-- The transport form of `Value.endWrite_preserves`: the replacement's
    well-formedness and forgettability are supplied *relative to the replaced
    value*, at whatever index the write position turns out to carry.

    The `∅`-indexed form (`Value.endWrite_preserves`, below) is the special
    case where the replacement is well formed outright; it is unavailable when
    the write lands inside a live visible shared loan, since the replacement is
    then only well formed at the accumulated index. -/
private theorem Value.endWrite_preserves_transport_var {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hsourceWf : source.WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.kill Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha)
        (Value.alphaAt (Γ.kill Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.kill Alpha)
        (Value.alphaAt (Γ.kill Alpha) Α source P) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Value.alphaAt (Γ.kill Alpha) Α source P) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen :
      PathElem.var ∈ P →
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ source.hidden, η ∈ U.live) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead U := by
  revert hsourceWf hsourceEndable hread hnewWf hnewForget
    hnewEndable hnewFrozen hnewSubtype hsrcVal hnewVal hhid
  induction hwrite generalizing old hidden Α allowDead with
  | @ifThenElse source new target current out s b τ_i_0 τ P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hsv hnv hhid
      subst hs; subst hp; subst ht
      have hread := hr.after_child (show Value.childAt _ .ifThenElse = some current from rfl)
      have hnfr' := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      simp only [Value.Endable] at hend
      have hpres := ih hwf.1 (fun h => (hend h).1) hread hnw hnf hne hnfr' hns hsv.1 hnv hhid
      have hcompat := (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).trans hwf.2.2.1
      refine ⟨⟨hpres.wellFormed, hwf.2.1, hcompat, hwf.2.2.2⟩, ?_, ?_, ?_⟩
      · intro h
        simp only [Value.Endable]
        exact ⟨hpres.endable h, (hend h).2⟩
      · cases b with
        | false =>
            simpa only [Value.toBC, Bool.false_eq_true, if_false] using BC.SubtypeM.ifThenElse
              (D := D) (Δ := Δ.toBC) (Γ := Γ.kill Alpha) (Α := Α)
              (s := s) rfl rfl (.refl) hpres.subtype
        | true =>
            simpa only [Value.toBC, if_true] using BC.SubtypeM.ifThenElse
              (D := D) (Δ := Δ.toBC) (Γ := Γ.kill Alpha) (Α := Α)
              (s := s) rfl rfl hpres.subtype (.refl)
      · intro Γe hΓe Α' inside hside hf
        obtain ⟨hc, ht⟩ := hf.ifThenElse_inv
        exact .ifThenElse rfl
          (hpres.forgettable hΓe (hside.descend (fun h => h.1)) hc) ht
  | @resLoan source new target current out res vis ℓ a₀ b₀ α β p f ts P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hsv hnv hhid
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.2.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hsv.2.2.2.2.1 hnv hhid
      have hsubF := hpres.subtype
      have hcompat := (hsubF.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).trans hwf.2.2.2.2.1
      have hsub : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ out.toBC current.toBC :=
        Value.write_subtype_back hread hw (hns hKU) hwf.2.2.2.1.annotationsWf
      refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hpres.wellFormed, hcompat,
        hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, ?_, hwf.2.2.2.2.2.2.2.2⟩, ?_, ?_, ?_⟩
      · intro hhidden
        obtain ⟨hd, hty, hf⟩ := hwf.2.2.2.2.2.2.2.1 hhidden
        exact ⟨hd, BC.SubtypeM.trans hsub hty, hpres.forgettable hKU ForgetSide.inside hf⟩
      · intro hvisible
        have hsrc := hend hvisible
        simp only [Value.Endable] at hsrc ⊢
        refine ⟨hsrc.1, ?_⟩
        intro hvis
        have hc := hsrc.2 hvis
        have hcurrent := ih (hidden := false) hwf.2.2.2.1 (fun _ => hc.1)
          hread hnw hnf hne hnfr hns hsv.2.2.2.2.1 hnv hhid
        refine ⟨hcurrent.endable rfl, ?_⟩
        intro hd
        have hov : out.AllValidLifetimes Γv := Value.AllValidLifetimes.write hsv.2.2.2.2.1 hw hnv
        exact BC.Subtype.selfBot_of_subtype
          (.mutBorrow rfl rfl (.refl) (.refl)
            (hsub.mono_alpha (Finset.empty_subset _))) (hc.2 hd)
      · cases res with
        | false =>
            cases vis with
            | false => exact .reflOld (by simp only [Value.toBC])
            | true => exact .reflOld (by simp only [Value.toBC])
        | true =>
            simpa only [Value.toBC] using
              BC.SubtypeM.resLoan (Α := Α) rfl rfl (.refl) (.refl) (.refl)
                (hsub.mono_alpha (Finset.empty_subset _)) (.refl)
      · intro Γe hΓe Α' inside hside hf
        cases hf with
        | resLoan hv hty hcurrent hfuture =>
            cases hv
            exact .resLoan rfl
              (BC.SubtypeM.trans ((Value.write_subtype_back hread hw (hns hΓe)
                hwf.2.2.2.1.annotationsWf).mono (BC.Ctx.Le.kill_self _ α)) hty)
              (hpres.forgettable hΓe ForgetSide.inside hcurrent) hfuture
        | _ => simp only [reduceCtorEq] at *
  | @cyclicResLoan source new target current out vis ℓ Α_c b₀ β f ts P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hsv hnv hhid
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) (Α := Α_c) hwf.2.2.2.1 (by intro he; cases he)
        hread (fun {mode} hm => hnw (fun _ => hm rfl)) hnf hne hnfr hns hsv.2.2.2.1 hnv hhid
      refine ⟨⟨hwf.1, hwf.2.1, hwf.2.2.1, hpres.wellFormed,
        hpres.forgettable hKU ForgetSide.inside hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩,
        (by simpa only [Value.Endable] using hend), ?_, ?_⟩
      · cases vis with
        | false | true => exact .reflOld (by simp only [Value.toBC])
      · intro Γe hΓe Α' inside hside hf
        cases hf with
        | cyclicResLoan hv hfuture => cases hv; exact .cyclicResLoan rfl hfuture
        | _ => simp only [reduceCtorEq] at *
  | @activatedResLoan source new target current out α β p c f P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hsv hnv hhid
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hsv.2.2.1 hnv hhid
      refine ⟨⟨hwf.1, hwf.2.1, hpres.wellFormed, BC.SubtypeM.trans hpres.subtype hwf.2.2.2⟩,
        (by simpa only [Value.Endable] using hend), .reflOld (by simp only [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      cases hf with
      | activatedResLoan hv htype hcurrent =>
          cases hv
          exact .activatedResLoan rfl htype (hpres.forgettable hΓe
            (hside.descend fun h => h.2.2.1) hcurrent)
      | _ => simp only [reduceCtorEq] at *
  | @activatedResBorrow source new target current out α β p f P Q hs hp ht hw ih =>
      intro hwf hend hr hnw hnf hne hnfr hns hsv hnv hhid
      subst hs; subst hp; subst ht
      have hnfr := fun hmem => hnfr (List.mem_cons_of_mem _ hmem)
      have hread := hr.after_child (show Value.childAt _ .loan = some current from rfl)
      have hpres := ih (hidden := true) hwf.2.1 (by intro he; cases he)
        hread hnw hnf hne hnfr hns hsv.2.2.1 hnv hhid
      refine ⟨⟨hwf.1, hpres.wellFormed, BC.SubtypeM.trans hpres.subtype hwf.2.2⟩,
        (by simpa only [Value.Endable] using hend), .reflOld (by simp only [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      cases hf with
      | activatedResBorrow hv htype hcurrent =>
          cases hv
          exact .activatedResBorrow rfl htype (hpres.forgettable hΓe
            (hside.descend fun h => h.2.2.1) hcurrent)
      | _ => simp only [reduceCtorEq] at *
  | @base value replacement out projs hP htarget =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      subst_vars
      have hold : old = value :=
        Read.det hread (.base rfl rfl)
      subst old
      /- The replacement is supplied at `∅`; `Α` at the write position is
         whatever the descent reached, and both obligations only grow with it. -/
      refine ⟨hnewWf (fun h => h) hsourceWf,
        fun hvisible => hnewEndable (hsourceEndable hvisible),
        (hnewSubtype hKU).of_empty_alpha, ?_⟩
      intro Γe hΓe Α' inside hside hf
      exact hnewForget hΓe hside hf
  | @var source new target inner out name P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      have houtType :
          HasType D Δ (Γ.kill Alpha) Α out τ :=
        BC.Subtype.trans hpres.subtype htype
      have houtFrozen :
          out.Frozen (Γ.kill Alpha) :=
        Value.Frozen.write hfrozen hreadInner hinner hnewFrozenRoot
      /- The obligation is at `∅` while the ambient index is `Α`, so it is
         transported structurally rather than through `Forgettable.of_toBC`. -/
      have houtForget : TyVarForget Δ name →
          Forgettable D Δ (Γ.kill Alpha) ∅ false out := by
        intro hconstraint
        exact hpres.forgettable hKU (ForgetSide.of_frozen hfrozen)
          (hwfτ.2.1 hconstraint)
      refine ⟨⟨τ, hlookup, hpres.wellFormed, houtType, houtFrozen, hwfτ.1,
          houtForget, hwfτ.2.2⟩,
        by simpa only [Value.Endable] using hpres.endable,
        .reflOld (by simp only [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      exact .var rfl (Forgettable.var_inv hf)
  | @derefBox source new target inner out P Q
      hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.SubtypeM.box rfl rfl hpres.subtype, ?_⟩
      intro Γe hΓe Α' inside _ hf
      exact .box rfl (hpres.forgettable hΓe ForgetSide.inside (Forgettable.box_inv hf))
  | @derefMutBorrow source new target ℓ α₀ α τ_p_0 τ_p
      current out P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv.2.2.2.2 hnv hhid
      have hsub0 : BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ out.toBC current.toBC :=
        Value.write_subtype_back hreadInner hinner (hnewSubtype hKU) hsourceWf.2.2.2.1.annotationsWf
      have hsub :
          BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
            (.mutBorrow α τ_p out.toBC)
            (.mutBorrow α τ_p current.toBC) :=
        .mutBorrow rfl rfl (.refl) (.refl)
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
              D Δ (Γ.kill Alpha) := by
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
            have houtInner : out.Endable D Δ (Γ.kill Alpha) :=
              (ih (hidden := false) hsourceWf.2.2.2.1
                (fun _ => hsourceEnd.2) hreadInner hnewWf hnewForget
                hnewEndable hnewFrozen hnewSubtype hsv.2.2.2.2 hnv hhid).endable rfl
            simp only [Value.Endable]
            refine ⟨fun hpending => ?_, houtInner⟩
            exact BC.Subtype.trans hsub0 (hsourceEnd.1 hpending)
      refine
        ⟨⟨hsourceWf.1, houtCompat, hsourceWf.2.2.1, hpres.wellFormed, hsourceWf.2.2.2.2⟩,
          houtEndable, by simpa only [Value.toBC] using hsub, ?_⟩
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hsub_cf, hinner_cf⟩ := Forgettable.mutBorrow_inv hf
      refine .mutBorrow rfl
        ?_ (hpres.forgettable hΓe ForgetSide.inside hinner_cf).change_alpha_inside
      exact BC.Subtype.trans
        ((Value.write_subtype_back hreadInner hinner (hnewSubtype hΓe)
          hsourceWf.2.2.2.1.annotationsWf).mono (BC.Ctx.Le.kill_self Γe α))
        hsub_cf
  | @cyclicMutBorrow source new target inner out ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      /- A cyclic mutable borrow hides its retained value from BC, so the BC
         image is untouched by the write and both `Endable` (which only reads
         `β`, `τ_p`, `τ_c`) and the BC subtyping obligation are immediate. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hnewSubtype hsv.2.2.2.2.2.2 hnv hhid
      have houtType : HasType D Δ (Γ.kill Alpha) ∅ out τ_c :=
        HasType.ofSubtypeBack
          (Value.write_subtype_back hreadInner hinner (hnewSubtype hKU)
            hsourceWf.2.2.2.1.annotationsWf) hsourceWf.2.2.1
      refine
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtType, hpres.wellFormed,
            hsourceWf.2.2.2.2.1, hsourceWf.2.2.2.2.2⟩,
          fun hvisible => by
            simp only [Value.Endable] at hsourceEndable ⊢
            exact hsourceEndable hvisible,
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hsub_cf, hinner_cf⟩ := Forgettable.cyclicMutBorrow_inv hf
      exact .cyclicMutBorrow rfl hsub_cf
        (hpres.forgettable hΓe ForgetSide.inside hinner_cf).change_alpha_inside
  | @pinnedMutBorrow source new target inner out ℓ α₀ β_c τ_p_0 τ_p τ_c
      P Q hsource hP htarget hinner ih =>
      /- As for the cyclic case: a pinned mutable borrow hides its content from BC. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      have hpres := ih (hidden := true) (allowDead := true)
        hsourceWf.2.2.2.1
        (fun hhidden => by simp at hhidden)
        hreadInner (fun {mode} hm => hnewWf (fun _ => hm rfl)) hnewForget hnewEndable hnewFrozen
        hnewSubtype hsv.2.2.2.2.2 hnv hhid
      have houtType : HasType D Δ (Γ.kill Alpha) ∅ out τ_c :=
        HasType.ofSubtypeBack
          (Value.write_subtype_back hreadInner hinner (hnewSubtype hKU)
            hsourceWf.2.2.2.1.annotationsWf) hsourceWf.2.2.1
      refine
        ⟨⟨hsourceWf.1, hsourceWf.2.1, houtType, hpres.wellFormed,
            hsourceWf.2.2.2.2.1, hsourceWf.2.2.2.2.2⟩,
          fun hvisible => by
            simp only [Value.Endable] at hsourceEndable ⊢
            exact hsourceEndable hvisible,
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hsub_cf, hinner_cf⟩ := Forgettable.pinnedMutBorrow_inv hf
      exact .pinnedMutBorrow rfl hsub_cf
        (hpres.forgettable hΓe ForgetSide.inside hinner_cf).change_alpha_inside
  | @virtualMutLoan source new target inner out α₀ α
      τ_f τs P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv.2.2.1 hnv hhid
      have houtTyped :
          HasType D Δ ((Γ.kill Alpha).killOpt (some α₀)) Α
            out τ_f :=
        BC.Subtype.trans
            (hpres.subtype.mono
              (BC.Ctx.Le.kill_self
                (Γ.kill Alpha) (some α₀)))
            hsourceWf.2.2.1
      /- `Forgettable`'s index is inert at `inside = true`, so the obligation is
         discharged at the ambient `Α` and then moved back down to `∅`. -/
      have houtForget :
          Forgettable D Δ (Γ.kill Alpha) ∅ true out :=
        hpres.forgettable hKU ForgetSide.inside hsourceWf.2.2.2.2.1
      refine
        ⟨⟨hpres.wellFormed, hsourceWf.2.1, houtTyped,
            hsourceWf.2.2.2.1, houtForget,
            hsourceWf.2.2.2.2.2.1, hsourceWf.2.2.2.2.2.2⟩,
          fun hvisible => by
            simpa only [Value.Endable] using hsourceEndable hvisible,
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hbc_cf, hinner_cf⟩ := Forgettable.virtualMutLoan_inv hf
      exact .virtualMutLoan rfl hbc_cf
        (hpres.forgettable hΓe (hside.descend (fun h => h.2.2.1)) hinner_cf)
  | @fakeMutLoan source new target inner out α
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv.2 hnv hhid
      refine ⟨hpres.wellFormed,
        by simpa only [Value.Endable] using hpres.endable, by
        simpa only [Value.toBC] using
          BC.SubtypeM.mutLoan rfl rfl (.refl) hpres.subtype, ?_⟩
      intro Γe hΓe Α' inside hside hf
      obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.fakeMutLoan_inv hf
      exact .fakeMutLoan rfl hallow_cf
        (hpres.forgettable hΓe (hside.descend (fun h => h.2)) hinner_cf)
  | @bot source new target inner out τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      have hshape : out.toBC.shape = τ.shape :=
        (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC hpres.wellFormed.toBC_closed).toShape.trans
          hsourceWf.2.1.toShape
      have houtCompat : CompatType D out τ :=
        BC.Compat.ofShapeRec hpres.wellFormed.toBC hsourceWf.2.2.2.toL (hpres.wellFormed.weak hD).toBC_closed
          hsourceWf.2.2.2.closed hshape
      have houtForget :
          Forgettable D Δ (Γ.kill Alpha) Α false out :=
        hpres.forgettable hKU (Or.inr (Or.inr fun β hβ => Or.inr ⟨β, hβ, .reflOld rfl⟩)) hsourceWf.1
      refine
        ⟨⟨houtForget, houtCompat, hpres.wellFormed, hsourceWf.2.2.2⟩,
          fun _ => by simp only [Value.Endable],
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf
      exact .bot rfl
  | @deadMutBorrow source new target inner out α τ_p_0 τ_p τ_c_0 τ_c
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hf, hct, hwi⟩ := hsourceWf
      have hpres := ih (hidden := true) hwi
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv.2.2.2.2.2 hnv hhid
      have hov : out.AllValidLifetimes Γv :=
        Value.AllValidLifetimes.write (w := inner) hsv.2.2.2.2.2 hinner hnv
      have houtCompat : CompatType D out _ :=
        (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC
          hpres.wellFormed.toBC_closed).trans hct
      have houtForget :
          Forgettable D Δ (Γ.kill Alpha) Α false out :=
        hpres.forgettable hKU (Or.inr (Or.inr fun β hβ => Or.inr ⟨β, hβ, .reflOld rfl⟩)) hf
      refine
        ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, houtForget, houtCompat, hpres.wellFormed⟩,
          fun h => by simpa only [Value.Endable] using hsourceEndable h,
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf'
      exact .deadMutBorrow rfl (Forgettable.deadMutBorrow_inv hf')
  | @deadShrBorrow source new target inner out α τ₀ τ
      P Q hsource hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
      subst source
      subst P
      subst target
      have hnewFrozen := fun hmem => hnewFrozen (List.mem_cons_of_mem _ hmem)
      obtain ⟨child, hchild, hreadInner⟩ :=
        Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      obtain ⟨h₁, h₂, h₃, h₄, hf, hct, hwi⟩ := hsourceWf
      have hpres := ih (hidden := true) hwi
        (fun hhidden => by simp at hhidden)
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsv.2.2.2 hnv hhid
      have hov : out.AllValidLifetimes Γv :=
        Value.AllValidLifetimes.write (w := inner) hsv.2.2.2 hinner hnv
      have houtCompat : CompatType D out _ :=
        (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC
          hpres.wellFormed.toBC_closed).trans hct
      have houtForget :
          Forgettable D Δ (Γ.kill Alpha) Α false out :=
        hpres.forgettable hKU (Or.inr (Or.inr fun β hβ => Or.inr ⟨β, hβ, .reflOld rfl⟩)) hf
      refine
        ⟨⟨h₁, h₂, h₃, h₄, houtForget, houtCompat, hpres.wellFormed⟩,
          fun _ => by simp only [Value.Endable],
          .reflOld (by simp [Value.toBC]), ?_⟩
      intro Γe hΓe Α' inside hside hf'
      exact .deadShrBorrow rfl
  | @shrLoan source new target inner out vis ℓ α
      P Q hsource hP htarget hinner ih =>
      /- `Write-SharedLoan` enters the loan whatever its visibility; the index
         grows only for a *visible* one, and a hidden loan has no BC node at
         all, so the subtyping obligation is the payload's verbatim. -/
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
        hnewSubtype hsv.2 hnv hhid
      have hforgetOut : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
          ∀ {Α' : BC.LftSet} {inside : Bool},
          ForgetSide Γ Alpha Α Α' inside (.shrLoan vis ℓ α inner) U →
          Forgettable D Δ Γe Α' inside (.shrLoan vis ℓ α inner) →
          Forgettable D Δ Γe Α' inside (.shrLoan vis ℓ α out) := by
        intro Γe hΓe Α' inside hside hf
        obtain ⟨hallow_cf, hinner_cf⟩ := Forgettable.shrLoan_inv hf
        cases vis with
        | false =>
            refine .shrLoan rfl hallow_cf ?_
            exact hpres.forgettable hΓe
              (by simpa only [Bool.false_eq_true, if_false] using
                hside.descend (fun h => h.2))
              (by simpa only [Bool.false_eq_true, if_false] using hinner_cf)
        | true =>
            cases hf with
            | shrLoan htarget hallow hinner =>
                injection htarget with hvis _ hβ hv
                subst hvis hβ hv
                refine .shrLoan rfl hallow ?_
                simp only [if_true] at hinner ⊢
                exact hpres.forgettable hΓe
                  (by simpa only [if_true] using
                    hside.descend_insert_both (fun h => h.2)) hinner
            | _ => simp only [reduceCtorEq] at *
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
          simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using
            BC.SubtypeM.shrLoanOld rfl rfl (.refl) hpres.subtype
  | @fieldTuple source new target component out vs index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
          Value.alphaAt (Γ.kill Alpha) Α (Value.tuple vs) (PathElem.field index :: Q) =
            Value.alphaAt (Γ.kill Alpha) Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
        (hget ▸ Values.AllValidLifetimes.get hsv index hi) hnv
        (fun η h => hhid η (by
          simp only [Value.hidden]
          exact Values.mem_hidden_of_getElem hi (hget ▸ h)))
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
              · exact .reflOld (by
                  simp [List.getElem_map,
                    List.getElem_set_ne (fun h => hji h.symm)])), ?_⟩
      intro Γe hΓe Α' inside hside hf
      have hcomp := Forgettable.tuple_inv hf
      refine .tuple rfl (fun j hj => ?_)
      by_cases hji : j = index
      · subst j
        have hcur := hpres.forgettable hΓe
          (hside.descend (fun h => hget ▸ Values.Frozen.get h index hi))
          (hget ▸ hcomp index hi)
        simpa [List.getElem_set, hi] using hcur
      · have hjs : j < vs.length := by simpa using hj
        simpa [List.getElem_set_ne (fun h => hji h.symm)] using hcomp j hjs

  | @fieldAdt source new target component out T nn cons αs τs vs ηs ζ φ index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
      obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, hclause⟩ := hsourceWf
      obtain ⟨hlenvs, hcompat, htyped, hfieldsVals, hargs⟩ := hclause
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hfieldsVals index hi
      let childHidden := if cons then hidden else true
      have hend_i :
          childHidden = false →
            vs[index].Endable D Δ (Γ.kill Alpha) := by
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
          Value.alphaAt (Γ.kill Alpha) Α (Value.adt T nn cons αs τs vs ηs ζ φ)
              (PathElem.field index :: Q) =
            Value.alphaAt (Γ.kill Alpha) Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hsvi : component.AllValidLifetimes Γv := by
        have hfv : Values.AllValidLifetimes Γv vs := by
          cases αs with
          | none => exact hsv.2
          | some _ => exact hsv.2.2.2.2
        exact hget ▸ Values.AllValidLifetimes.get hfv index hi
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype hsvi hnv
        (fun η h => hhid η (by
          simp only [Value.hidden]
          exact List.mem_append.2 (Or.inr (Values.mem_hidden_of_getElem hi (hget ▸ h)))))
      have hfieldsWf' :=
        Values.WellFormed.set hfieldsVals hi hpres.wellFormed
      -- The declared-field obligations transfer along the subtyping the
      -- recursive call provides: `out.toBC ≤ vs[index].toBC`.
      have hsetIndex : (vs.set index out)[index]'(by simpa using hi) = out := by
        simp
      have hheaderWf : BC.Ty.WellFormedL D Δ.toBC
          (.adt T (((αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
            τs) := by
        rw [BC.Ty.WellFormedL.adt_iff]
        refine ⟨⟨T_d, hd, ?_, hlenτ.symm⟩, (fun _x _h => (hargs _x _h).toL)⟩
        cases αs with
        | none => simp
        | some hdr =>
            obtain ⟨lfts, θ₀⟩ := hdr
            simpa using (hlenα lfts θ₀ rfl).1.symm
      have hwfTarget :
          (Value.adt T nn cons αs τs
            (vs.set index out) ηs ζ φ).WellFormed D Δ (Γ.kill Alpha) Α
            allowDead := by
        refine ⟨T_d, hd, hshape, hlenα, hlenτ, hnnlt, hcons₃, hnc, ?_⟩
        have hαeq : (if cons = true then List.replicate T_d.lifetimes.length none
            else (αs.map Prod.fst).getD []) = (αs.map Prod.fst).getD (List.replicate T_d.lifetimes.length none) := by
          cases cons with
          | true =>
              have hnone := hshape.1 rfl
              subst hnone
              simp
          | false =>
              cases αs with
              | none => simp at hshape
              | some hdr =>
                  obtain ⟨lfts, θ₀⟩ := hdr
                  simp
        dsimp only at hlenvs hcompat htyped ⊢
        rw [hαeq] at hlenvs hcompat htyped ⊢
        generalize hτf : T_d.fieldTypesExists nn _ τs _ = τf at hlenvs hcompat htyped ⊢
        · refine ⟨by simpa using hlenvs, fun k hk hk' => ?_,
            fun hconsFalse k hk hk' => ?_, hfieldsWf', hargs⟩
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
                    exact BC.TypeDecl.fieldTypesExists_wellFormedL hD hd
                      hheaderWf (n := nn) index hk' (BC.Tys.LC_iff.mpr fun t h => (hargs t h).closed))
                  (hpres.wellFormed.weak hD).toBC_closed
                  (by
                    subst hτf
                    exact BC.TypeDecl.fieldTypesExists_closed hD hd
                      (fun t h => (hargs t h).closed) _ (List.getElem_mem hk'))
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
              exact BC.Subtype.trans (BorrowCheck.BC.Subtype.kill_mono ζ hpres.subtype) hsub_v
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
      -- `toBC`'s folded-ADT case ignores the fields, so only the constructor-application
      -- conversion has anything to check.
      case hforget =>
          intro Γe hΓe Α' inside hside hf
          obtain ⟨T_d_cf, hd_cf, hlenα_cf, hlenτ_cf, hm_cf,
            hlenvs_cf, hclause_cf, hfields_cf⟩ := Forgettable.adtValue_inv hf
          refine .adt rfl hd_cf hlenα_cf hlenτ_cf hm_cf
            (by simpa using hlenvs_cf) hclause_cf rfl (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            have hηlive : ∀ η ∈ ηs, η ∈ U.live := fun η hη =>
              hhid η (by simp only [Value.hidden]; exact List.mem_append.2 (Or.inl hη))
            have hcur := hpres.forgettable (hΓe.extend ζ hηlive)
              (hside.descend
                (fun h => hget ▸ Values.Frozen.get h.1 index hi))
              (hget ▸ hfields_cf index hi)
            simpa [List.getElem_set, hi] using hcur
          · have hks : k < vs.length := by simpa using hk
            simpa [List.getElem_set_ne (fun h => hki h.symm)] using
              hfields_cf k hks
      cases cons with
      | false =>
          cases αs with
          | none => exact .reflOld (by simp only [Value.toBC])
          | some hdr =>
              obtain ⟨lfts, θ₀⟩ := hdr
              exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          refine BC.SubtypeM.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
            (fun k hk => ?_)
          by_cases hki : k = index
          · subst k
            simpa [List.getElem_map, List.getElem_set, hi, hget] using
              hpres.subtype
          · exact .reflOld (by
              simp [List.getElem_map,
                List.getElem_set_ne (fun h => hki h.symm)])
  | @fieldVariants source new target component out T nn τs vs V index
      P Q hsource hlookup hP htarget hinner ih =>
      intro hsourceWf hsourceEndable hread hnewWf hnewForget
        hnewEndable hnewFrozen hnewSubtype hsv hnv hhid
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
      obtain ⟨hVn, ⟨T_d, hd, hnnlt, hbc, hctor⟩, hvals⟩ := hsourceWf
      simp only [Value.Endable] at hsourceEndable
      have hwf_i := Values.WellFormed.get hvals index hi
      have hend_i := fun hvisible =>
        (hsourceEndable hvisible).1 _ (List.getElem_mem hi)
      rw [hget] at hwf_i hend_i
      have halpha :
          Value.alphaAt (Γ.kill Alpha) Α (Value.variants T nn τs vs V)
              (PathElem.field index :: Q) =
            Value.alphaAt (Γ.kill Alpha) Α component Q := by
        simp only [Value.alphaAt, hlookup]
      rw [halpha] at hnewWf hnewForget
      have hpres := ih hwf_i hend_i
        hreadInner hnewWf hnewForget hnewEndable hnewFrozen hnewSubtype
        (hget ▸ Values.AllValidLifetimes.get hsv.1 index hi) hnv
        (fun η h => hhid η (by
          simp only [Value.hidden]
          exact Values.mem_hidden_of_getElem hi (hget ▸ h)))
      have hsetIndex : (vs.set index out)[index]'(by simpa using hi) = out := by
        simp
      refine ⟨⟨hVn, ⟨T_d, hd, hnnlt, hbc, fun τf hτf => ?_⟩,
          Values.WellFormed.set hvals hi hpres.wellFormed⟩,
        fun hvisible => ?_, ?_, ?_⟩
      · obtain ⟨hlenvs, hcompat⟩ := hctor τf hτf
        refine ⟨by simpa using hlenvs, fun k hk hk' => ?_⟩
        by_cases hki : k = index
        · subst k
          have hcompat_v := hcompat index hi hk'
          rw [hget] at hcompat_v
          rw [hsetIndex]
          exact (hpres.subtype.toCompatRec hD hpres.wellFormed.toBC
            hpres.wellFormed.toBC_closed).trans hcompat_v
        · simpa [List.getElem_set_ne (fun h => hki h.symm)] using
            hcompat k (by simpa using hk) hk'
      · simp only [Value.Endable]
        refine ⟨fun v hv => ?_, (hsourceEndable hvisible).2⟩
        rcases List.mem_or_eq_of_mem_set hv with hv | rfl
        · exact (hsourceEndable hvisible).1 v hv
        · exact hpres.endable hvisible
      · simp only [Value.toBC]
        refine BC.SubtypeM.variants_set_fields_of_set hbc (by simp) (fun k hk _ => ?_)
        by_cases hki : k = index
        · subst k
          simpa [List.getElem_map, List.getElem_set, hi, hget] using hpres.subtype
        · exact .reflOld (by
            simp [List.getElem_map, List.getElem_set_ne (fun h => hki h.symm)])
      · intro Γe hΓe Α' inside hside hf
        cases hf with
        | variants hv hfields hbcF =>
            cases hv
            refine .variants rfl (fun k hk => ?_) hbcF
            by_cases hki : k = index
            · subst k
              have hcur := hpres.forgettable hΓe
                (hside.descend (fun h => hget ▸ Values.Frozen.get h.1 index hi))
                (hget ▸ hfields index hi)
              simpa [List.getElem_set, hi] using hcur
            · have hks : k < vs.length := by simpa using hk
              simpa [List.getElem_set_ne (fun h => hki h.symm)] using hfields k hks
        | resLoan hv | resBorrow hv | activatedResLoan hv | activatedResBorrow hv
        | cyclicResLoan hv | cyclicResBorrow hv | ifThenElse hv | lit hv | var hv | tuple hv
        | mutBorrow hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
        | pinnedMutBorrow hv
        | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
        | box hv | adt hv | bot hv | fnPtr hv => cases hv

/-- Preserve the existing unconditional-Frozen interface. The underlying
    descent only uses that obligation after entering a variable payload. -/
theorem Value.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hsourceWf : source.WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    (hsourceEndable : hidden = false → source.Endable D Δ (Γ.kill Alpha))
    (hread : Read source P old) (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Value.alphaAt (Γ.kill Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Value.alphaAt (Γ.kill Alpha) Α source P) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Value.alphaAt (Γ.kill Alpha) Α source P) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable : old.Endable D Δ (Γ.kill Alpha) → new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen : old.Frozen (Γ.kill Alpha) → new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hhid : ∀ η ∈ source.hidden, η ∈ U.live) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead U :=
  Value.endWrite_preserves_transport_var hD hKU hsourceWf hsourceEndable hread hwrite
    hnewWf hnewForget hnewEndable (fun _ => hnewFrozen) hnewSubtype hsrcVal hnewVal hhid

/-- The `ForgetSide`-free transport interface. -/
theorem Value.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hsourceWf : source.WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.kill Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha)
        (Value.alphaAt (Γ.kill Alpha) Α source P) mode →
      new.WellFormed D Δ (Γ.kill Alpha)
        (Value.alphaAt (Γ.kill Alpha) Α source P) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen :
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv) (hhid : ∀ η ∈ source.hidden, η ∈ U.live) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead U :=
  Value.endWrite_preserves_transport_side hD hKU hsourceWf hsourceEndable hread
    hwrite hnewWf (fun {_} hΓe {_} {_} _ hf => hnewForget hΓe hf) hnewEndable hnewFrozen hnewSubtype
    hsrcVal hnewVal hhid

/-- The `∅`-indexed special case of `Value.endWrite_preserves_transport`: a
    replacement well formed at the empty index is well formed at *every* index. -/
theorem Value.endWrite_preserves {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Alpha : Finset Lifetime}
    {hidden : Bool} {allowDead : Bool} {source target old new : Value}
    {P : PathElems}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ (Γ.kill Alpha) Α allowDead)
    (hsourceEndable :
      hidden = false → source.Endable D Δ (Γ.kill Alpha))
    (hread : Read source P old)
    (hwrite : Write source P new target)
    (hnewWf : new.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen :
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype :
      BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ new.toBC old.toBC)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) (Γ.kill Alpha) Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α' inside old → Forgettable D Δ Γe Α' inside new)
    {Γv : BC.LftCtx} (hsrcVal : source.AllValidLifetimes Γv)
    (hnewVal : new.AllValidLifetimes Γv)
    (hhid : ∀ η ∈ source.hidden, η ∈ (Γ.kill Alpha).live) :
    Value.EndWritePreserves D Δ Γ Α Alpha hidden source target allowDead :=
  Value.endWrite_preserves_transport_side hD (EndFieldCtx.self _) hsourceWf hsourceEndable hread
    hwrite
    (fun {mode} hm _ => by
      cases mode with
      | true => exact hnewWf.to_allowDead.of_empty_alpha
      | false =>
          cases hAD : allowDead with
          | false => exact (hAD ▸ hnewWf).of_empty_alpha
          | true => exact absurd (hm hAD) (by simp))
    (fun {_} hΓe {_} {_} _ hf => hnewForget hΓe hf)
    hnewEndable hnewFrozen (fun hΓe => hnewSubtype.mono hΓe.ctxLe) hsrcVal hnewVal hhid

structure Env.EndWritePreserves
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Γh : BC.LftCtx)
    (Ω : Env) (allowDead : Bool := false) : Prop where
  bindingsWf :
    ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead
  endable : Env.EndableOrNoHard D Δ (Γ.kill Alpha) Γh Ω
  anonDroppable :
    Env.AnonDroppable D Δ (Γ.kill Alpha) Ω

/-- The environment-level form of `Value.endWrite_preserves_transport`; see
    `Value.endWrite_preserves_transport`. Frozen transport is needed only
    when the actual written path crosses a variable payload. -/
theorem EnvWrite.endWrite_preserves_transport_var {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {Γh : BC.LftCtx} (hall : Env.EndableOrNoHard D Δ (Γ.kill Alpha) Γh Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.kill Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.kill Alpha) π) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewNoHard :
      old.NoHardPendingIn Γh →
      new.NoHardPendingIn Γh)
    (hnewCovered :
      old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) →
      new.HardCovered D Δ Γh)
    (hbackH : BC.Subtype D Δ.toBC Γh ∅ new.toBC old.toBC)
    (hnewKill : ¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh →
      new.HardCovered D Δ Γh)
    (hnewFrozen :
      PathElem.var ∈ π.projs →
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ U.live) :
    Env.EndWritePreserves D Δ Γ Alpha Γh Ω' allowDead := by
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
          have hrootVal : root.AllValidLifetimes (Γv.extend Ω.hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hval (b, root) (List.mem_of_getElem? hget)
          simp only [Env.alphaAt, hlook] at hnewWf hnewForget
          /- A position outside the current frame, or inside a root without
             hard heads, counts as *hidden*: the reference's `endable` is only
             needed (and only re-established) for an endable root. -/
          by_cases hEnd : root.Endable D Δ (Γ.kill Alpha)
          · have hpres :=
              Value.endWrite_preserves_transport_var (hidden := false) hD hKU
                hsourceWf (fun _ => hEnd) hreadValue
                hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
                hnewSubtype hrootVal hnewVal
                (fun η h => hhidU η (Env.mem_hidden_of_lookup hlook η h))
            refine {
              bindingsWf :=
                update_forall
                  (P := fun w => w.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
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
                    Forgettable D Δ (Γ.kill Alpha) ∅
                      false root :=
                  hdrop (List.mem_of_getElem? hget) hb
                exact hpres.forgettable hKU ForgetSide.empty hsourceForget
          · have hpres :=
              Value.endWrite_preserves_transport_var (hidden := true) hD hKU
                hsourceWf (fun h => by cases h) hreadValue
                hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
                hnewSubtype hrootVal hnewVal
                (fun η h => hhidU η (Env.mem_hidden_of_lookup hlook η h))
            refine {
              bindingsWf :=
                update_forall
                  (P := fun w => w.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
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
                  · exact Or.inr (Or.inr (Value.HardCovered.write hwriteValue hbackH
                      hnewCovered hnewKill hreadValue hsourceWf.annotationsWf hroot))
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
                    Forgettable D Δ (Γ.kill Alpha) ∅
                      false root :=
                  hdrop (List.mem_of_getElem? hget) hb
                exact hpres.forgettable hKU ForgetSide.empty hsourceForget

/-- The well-formedness part of `EnvWrite.endWrite_preserves_transport_var`: it needs neither
    the endability nor the droppability of the source environment. -/
theorem EnvWrite.endWrite_bindingsWf {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.kill Alpha) π) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen :
      PathElem.var ∈ π.projs →
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ U.live) :
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead := by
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
          have hrootVal : root.AllValidLifetimes (Γv.extend Ω.hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hval (b, root) (List.mem_of_getElem? hget)
          simp only [Env.alphaAt, hlook] at hnewWf hnewForget
          have hpres :=
            Value.endWrite_preserves_transport_var (hidden := true) hD hKU
              (hbindingsWf (b, root) (List.mem_of_getElem? hget)) (fun h => by cases h)
              hreadValue hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
              hnewSubtype hrootVal hnewVal
                (fun η h => hhidU η (Env.mem_hidden_of_lookup hlook η h))
          exact update_forall
            (P := fun w => w.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
            hget hbindingsWf hpres.wellFormed

/-- The droppability part of `EnvWrite.endWrite_preserves_transport_var`: it needs no
    endability of the source environment. -/
theorem EnvWrite.endWrite_anonDroppable {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    (hdrop : Env.AnonDroppable D Δ (Γ.kill Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.kill Alpha) π) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewFrozen :
      PathElem.var ∈ π.projs →
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ U.live) :
    Env.AnonDroppable D Δ (Γ.kill Alpha) Ω' := by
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
          have hrootVal : root.AllValidLifetimes (Γv.extend Ω.hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hval (b, root) (List.mem_of_getElem? hget)
          simp only [Env.alphaAt, hlook] at hnewWf hnewForget
          have hpres :=
            Value.endWrite_preserves_transport_var (hidden := true) hD hKU
              (hbindingsWf (b, root) (List.mem_of_getElem? hget)) (fun h => by cases h)
              hreadValue hwriteValue hnewWf hnewForget hnewEndable hnewFrozen
              hnewSubtype hrootVal hnewVal
                (fun η h => hhidU η (Env.mem_hidden_of_lookup hlook η h))
          intro b' v' hp hb'
          rw [Env.bindings_update Ω π.pos out hget] at hp
          rcases List.mem_or_eq_of_mem_set hp with hp | heq
          · exact hdrop hp hb'
          · injection heq with hbinder hvalue
            subst b'
            subst v'
            have hsourceForget :
                Forgettable D Δ (Γ.kill Alpha) ∅ false root :=
              hdrop (List.mem_of_getElem? hget) hbinder.symm
            exact hpres.forgettable hKU ForgetSide.empty hsourceForget

/-- Preserve the existing unconditional-Frozen environment interface. -/
theorem EnvWrite.endWrite_preserves_transport_side {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hbindingsWf : ∀ p ∈ Ω.bindings,
      p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {Γh : BC.LftCtx} (hall : Env.EndableOrNoHard D Δ (Γ.kill Alpha) Γh Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.kill Alpha) Ω)
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.kill Alpha) π) Α' inside old U →
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable : old.Endable D Δ (Γ.kill Alpha) → new.Endable D Δ (Γ.kill Alpha))
    (hnewNoHard :
      old.NoHardPendingIn Γh →
      new.NoHardPendingIn Γh)
    (hnewCovered :
      old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) →
      new.HardCovered D Δ Γh)
    (hbackH : BC.Subtype D Δ.toBC Γh ∅ new.toBC old.toBC)
    (hnewKill : ¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh →
      new.HardCovered D Δ Γh)
    (hnewFrozen : old.Frozen (Γ.kill Alpha) → new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ U.live) :
    Env.EndWritePreserves D Δ Γ Alpha Γh Ω' allowDead :=
  hwrite.endWrite_preserves_transport_var hD hKU hbindingsWf hall hdrop hread
    hnewWf hnewForget hnewEndable hnewNoHard hnewCovered hbackH hnewKill (fun _ => hnewFrozen) hnewSubtype
    hval hnewVal hhidU

theorem EnvRead.frozen_of_var_path {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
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
      | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
      | box | adt | variants | bot | ifThenElse | fnPtr => simp only [Value.childAt, reduceCtorEq]
                                                             at hchild

theorem EnvWrite.endWrite_preserves_transport {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hD : D.WellFormed)
    {U : BC.LftCtx} (hKU : EndFieldCtx (Γ.kill Alpha) U (Γ.kill Alpha))
    (hbindingsWf :
      ∀ p ∈ Ω.bindings,
        p.2.WellFormed D Δ (Γ.kill Alpha) ∅ allowDead)
    {Γh : BC.LftCtx} (hall : Env.EndableOrNoHard D Δ (Γ.kill Alpha) Γh Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.kill Alpha) Ω)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hnewWf : ∀ {mode : Bool}, (allowDead = true → mode = true) →
      old.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode →
      new.WellFormed D Δ (Γ.kill Alpha) (Ω.alphaAt (Γ.kill Alpha) π) mode)
    (hnewForget : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      ∀ {Α' : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γe Α' inside old →
      Forgettable D Δ Γe Α' inside new)
    (hnewEndable :
      old.Endable D Δ (Γ.kill Alpha) →
      new.Endable D Δ (Γ.kill Alpha))
    (hnewNoHard :
      old.NoHardPendingIn Γh →
      new.NoHardPendingIn Γh)
    (hnewCovered :
      old.HardHeadLive Γh →
      (∀ e c, old.childAt e = some c → old.forgetSourceAt e = none → c.HardCovered D Δ Γh) →
      new.HardCovered D Δ Γh)
    (hbackH : BC.Subtype D Δ.toBC Γh ∅ new.toBC old.toBC)
    (hnewKill : ¬ old.HardHeadLive Γh → old.KillStepCovered D Δ Γh →
      new.HardCovered D Δ Γh)
    (hnewFrozen :
      old.Frozen (Γ.kill Alpha) →
      new.Frozen (Γ.kill Alpha))
    (hnewSubtype : ∀ {Γe : BC.LftCtx}, EndFieldCtx (Γ.kill Alpha) U Γe →
      BC.Subtype D Δ.toBC Γe ∅ new.toBC old.toBC)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hnewVal : new.AllValidLifetimes (Γv.extend Ω.hidden []))
    (hhidU : ∀ x ∈ Ω.hidden, x ∈ U.live) :
    Env.EndWritePreserves D Δ Γ Alpha Γh Ω' allowDead :=
  hwrite.endWrite_preserves_transport_side hD hKU hbindingsWf hall hdrop hread
    hnewWf (fun {_} hΓe {_} {_} _ hf => hnewForget hΓe hf) hnewEndable hnewNoHard hnewCovered hbackH hnewKill
    hnewFrozen hnewSubtype hval hnewVal hhidU

private theorem Read.virtualMutLoan_inner
    {α₀ α : Lifetime} {v : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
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
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {source target : Value}
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (α₀ α : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Ty) (τs : List BC.Ty) :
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
    cyclicLinks := Value.CyclicLinks.wrap (e := PathElem.loan)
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
    pinnedMutBorrowTargets := Value.PinnedMutBorrowTargets.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c hc => by
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst c
            exact ⟨_, rfl, hlinks.pinnedMutBorrowTargets⟩
        | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc)
    pinnedMutBorrowOrigins := Value.PinnedMutBorrowOrigins.ofChildren
      (by intros; simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      (fun e c hc => by
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst c
            exact ⟨_, rfl, hlinks.pinnedMutBorrowOrigins⟩
        | var | deref | ifThenElse | cycle | bot | field => simp [Value.childAt] at hc)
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
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value},
    Read source Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    ∃ (Q' : PathElems) (β : Option Lifetime)
      (τ'_p : BC.Ty) (v'_c : Value),
      Read target Q' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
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
      (∀ {τ : BC.Ty},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω : Env} {π π_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω π v_inner P capa out π_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' π',
          PlaceEval Γ Ω π v'_inner P capa out' π' ∧
          Value.PlaceKept D Δ Γ out out')

inductive Value.BorrowEdge
    (v : Value) (source target : LoanId) : Prop where
  | mutLoan : ∀ {Q R : PathElems} {vis : Bool}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {current : Value}
      {α'₀ α' : Lifetime} {τ'_f : BC.Ty}
      {τs' : List BC.Ty},
      Read v Q (.mutBorrow source α₀ α τ_p_0 τ_p current) →
      Read current R
        (.mutLoan vis target α'₀ α' τ'_f τs') →
      Value.BorrowEdge v source target
  | mutBorrow : ∀ {Q R : PathElems}
      {α₀ β₀ : Lifetime} {α β : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {current inner : Value},
      Read v Q (.mutBorrow source α₀ α τ_p_0 τ_p current) →
      Read current R
        (.mutBorrow target β₀ β τ'_p_0 τ'_p inner) →
      Value.BorrowEdge v source target

def Value.MutBorrowUnique (v : Value) : Prop :=
  ∀ {Q Q' : PathElems} {ℓ : LoanId}
    {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
    {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {current current' : Value},
    Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) →
    Read v Q' (.mutBorrow ℓ α'₀ α' τ'_p_0 τ'_p current') →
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
      Value.PlaceKept D Δ Γ out out'
  /-- The retained value of a cyclic mutable borrow sits behind a borrow
      indirection, so its index is `∅` (`Value.WellFormed`'s
      `.cyclicMutBorrow` clause, and `Env.WellFormed.cmbToCml`). -/
  hasType : ∀ {τ_f : BC.Ty},
    HasType D Δ Γ ∅ source τ_f → HasType D Δ Γ ∅ target τ_f
  hiddenLive : source.HiddenLive Γ → target.HiddenLive Γ

theorem Value.RetainedTransform.refl {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} : Value.RetainedTransform D Δ Γ v v where
  hiddenLive := id
  placeEval := fun hpe _ =>
    ⟨_, _, hpe, Value.PlaceKept.refl _⟩
  hasType := fun htype => htype

theorem Value.RetainedTransform.trans {Δ : TyVarCtx} {Γ : BC.LftCtx} {u v w : Value}
    (h : Value.RetainedTransform D Δ Γ u v) (h' : Value.RetainedTransform D Δ Γ v w) :
    Value.RetainedTransform D Δ Γ u w where
  hasType := fun ht => h'.hasType (h.hasType ht)
  hiddenLive := fun hl => h'.hiddenLive (h.hiddenLive hl)
  placeEval := by
    intro Ω π π_out P capa out he hc
    obtain ⟨out₁, π₁, he₁, ht₁⟩ := h.placeEval he hc
    obtain ⟨out₂, π₂, he₂, ht₂⟩ := h'.placeEval he₁ hc
    exact ⟨out₂, π₂, he₂, ht₁.trans ht₂⟩

theorem SubtypeSteps.reservedRecords {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : SubtypeSteps D Δ Γ v w) :
    Value.ReservedRecordsR (Value.RetainedTransform D Δ Γ) D Δ Γ v w := by
  induction h with
  | refl => exact Value.ReservedRecordsR.refl (fun _ => .refl) _
  | step hs => exact Value.ReservedRecordsR.of_subtype (fun _ => .refl) hs
  | trans h₀ h₁ ih₀ ih₁ => exact ih₀.trans (fun h h' => h.trans h') ih₁

/-- Replacing one component by a value whose hidden lifetimes are live keeps them live. -/
theorem Values.hiddenLive_set {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {s t : Value}
    (hlookup : vs[i]? = some s) (ht : s.HiddenLive Γ → t.HiddenLive Γ)
    (hl : ∀ η ∈ Values.hidden vs, η ∈ Γ.live) :
    ∀ η ∈ Values.hidden (vs.set i t), η ∈ Γ.live := by
  intro η hη
  obtain ⟨k, hk, hηk⟩ := Values.exists_of_mem_hidden hη
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
  rw [List.length_set] at hk
  by_cases hki : i = k
  · subst hki
    rw [List.getElem_set_self] at hηk
    exact ht (fun η' h' => hl η' (Values.mem_hidden_of_getElem hi (hget ▸ h'))) η hηk
  · rw [List.getElem_set_ne hki] at hηk
    exact hl η (Values.mem_hidden_of_getElem hk hηk)

/-- Componentwise preservation of live hidden lifetimes. -/
theorem Values.hiddenLive_of_components {Γ : BC.LftCtx} {vs vs' : List Value}
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), vs[i].HiddenLive Γ → (vs'[i]'(hlen ▸ hi)).HiddenLive Γ)
    (hl : ∀ η ∈ Values.hidden vs, η ∈ Γ.live) : ∀ η ∈ Values.hidden vs', η ∈ Γ.live := by
  intro η hη
  obtain ⟨k, hk, hηk⟩ := Values.exists_of_mem_hidden hη
  have hk' : k < vs.length := hlen ▸ hk
  exact h k hk' (fun η' h' => hl η' (Values.mem_hidden_of_getElem hk' h')) η hηk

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
  hiddenLive : source.HiddenLive Γ → target.HiddenLive Γ
  /-- The BC step back holds with *no* enclosing shared loan (`∅`), hence at
      every index (`BC.Subtype.of_empty_alpha`). Pinning it at `∅` is what lets
      `Value.EndTransform.mutBorrow` move it from the LLBCα contents index
      `filterLe Γ (some α₀) Α` to BC's `filterLe Γ α Α`: the given-back values
      the simulation writes are chosen with exactly the BC image (visible
      shared loans that BC does not see are hidden), so the step back never
      needs an enclosing shared loan. -/
  subtypeBack : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC
  sharedView : ∀ {Γ' : BC.LftCtx} {τ : BC.Ty},
    BC.Ctx.Le Γ Γ' →
    SharedSubtypeVT D Δ Γ' source τ →
    SharedSubtypeVT D Δ Γ' target τ
  placeEval : ∀ {Ω : Env} {π π_out : Path}
    {P : Projs} {capa : Capa} {out : Value},
    PlaceEval Γ Ω π source P capa out π_out →
    (capa = .immut ∨ ∃ α, capa = .deref α) →
    ∃ out' π',
      PlaceEval Γ Ω π target P capa out' π' ∧
      Value.PlaceKept D Δ Γ out out'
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
  borrowEdgeOrigin :
    source.MutBorrowUnique →
    ∀ {ℓ ℓ' : LoanId},
      target.BorrowEdge ℓ ℓ' →
      source.BorrowEdge ℓ ℓ'
  pinnedMutBorrowTargets : source.PinnedMutBorrowTargets D Δ Γ target
  pinnedMutBorrowOrigins : source.PinnedMutBorrowOrigins target
private theorem Value.EndTransform.compatType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value} (hD : D.WellFormed)
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    {τ : BC.Ty} (hcompat : CompatType D source τ) :
    CompatType D target τ := by
  have hwfτ : BC.Ty.WellFormedL D Δ.toBC τ :=
    hcompat.wellFormedL_target hD h.sourceWf
  have hshape :
      target.toBC.shape = τ.shape :=
    (h.subtypeBack.toCompatRec hD h.targetWf.toBC h.targetWf.toBC_closed).toShape.trans
      hcompat.toShape
  have hcl : τ.Closed :=
    (BC.Compat.closed_iff hD hcompat).mp (h.sourceWf.weak hD).toBC_closed
  exact BC.Compat.ofShapeRec h.targetWf.toBC hwfτ (h.targetWf.weak hD).toBC_closed hcl hshape

/-- An end-transform preserves BC typing: `subtypeBack` gives
    `target.toBC ≤ source.toBC`, and BC subtyping is transitive. -/
private theorem Value.EndTransform.hasType {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target)
    {τ : BC.Ty} (htype : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  exact BC.Subtype.trans h.subtypeBack.of_empty_alpha htype

/-- The retained-value relation carried by `Value.EndTransform.cyclicLinks` is
    weaker than `Value.EndTransform` itself. -/
theorem Value.EndTransform.toRetainedTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {source target : Value}
    (h : Value.EndTransform D Δ Γ Α Λ source target) :
    Value.RetainedTransform D Δ Γ source target where
  placeEval := h.placeEval
  hiddenLive := h.hiddenLive
  hasType := fun htype => BC.Subtype.trans h.subtypeBack.of_empty_alpha htype

theorem Subtype.toEndTransform {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool} {source target : Value}
    (hD : D.WellFormed)
    (hsourceWf : source.WellFormed D Δ Γ Α allowDead)
    (hsub : Subtype D Δ Γ Α Λ source target)
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (hHL : source.HiddenLive Γ) :
    Value.EndTransform D Δ Γ Α Λ source target := by
  refine {
    sourceWf := hsourceWf.to_allowDead
    targetWf := hsourceWf.subtype (hHL := hHL) hD hsub
    hiddenLive := fun hl η hη => hl η (hsub.hidden_subset η hη)
    subtypeBack := hback
    sharedView := fun hΓΔ hview =>
      hview.subtype_of_le (hHL := hHL) hD hΓΔ (BC.Ctx.Le.refl Γ) hΓΔ
        hsourceWf hsub
    placeEval := fun hpe hcap => by
      obtain ⟨out', π', hpe', hsteps⟩ :=
        hsub.placeEval_sameEnv hpe hcap _
      exact ⟨out', π', hpe', hsteps.placeKept hD⟩
    mutLoanTargets := hsub.mutLoanTargets (hHL := hHL) hD hsourceWf
    mutLoanOrigins := hsub.mutLoanOrigins (hHL := hHL) hD hsourceWf
    mutBorrowTargets := ?_
    mutBorrowOrigins := hsub.mutBorrowOrigins
    sharedLoanTargets := ?_
    sharedLoanOriginsOrFresh :=
      hsub.sharedLoanOriginsOrFresh
    sharedBorrowOrigins := hsub.sharedBorrowOrigins hD hsourceWf hHL
    cyclicLinks := hsub.cyclicLinks.toR (fun _ => .refl)
    reservedRecords := Value.ReservedRecordsR.of_subtype (fun _ => .refl) hsub
    sharedLoanUnique := fun huniq =>
      hsub.sharedLoanUnique_of_retarget huniq
    pinnedMutBorrowTargets := hsub.pinnedMutBorrowTargets
    pinnedMutBorrowOrigins := hsub.pinnedMutBorrowOrigins
    borrowEdgeOrigin := ?_
  }
  · constructor
    intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    obtain ⟨Q', β, τ'_p, v'_c, htarget,
        htrace, hle, hpromise, hsteps⟩ :=
      (hsub.mutBorrowTargets (hHL := hHL) hD hsourceWf).read hread
    exact ⟨Q', β, τ'_p, v'_c, htarget,
      htrace, hle, hpromise⟩
  · constructor
    intro Q vis ℓ α v_inner hread husable
    obtain ⟨Q', vis', β, v'_inner, htarget,
        hbranches, hle, hsteps⟩ :=
      hsub.sharedLoanTargets.read hread husable
    exact ⟨Q', vis', β, v'_inner, htarget,
      hbranches, hle,
      fun hview => hsteps.sharedSubtype_of_hiddenLive hD
        (hsourceWf.read
          (hread.append
            (.shrLoan rfl rfl (.base rfl rfl))))
        (fun η hη => hHL η ((hread.append (.shrLoan rfl rfl (.base rfl rfl))).hidden_subset η hη))
        hview,
      fun hpe hcap => by
        obtain ⟨out', π', hpe', hsteps'⟩ :=
          hsteps.placeEval_sameEnv hpe hcap _
        exact ⟨out', π', hpe',
          hsteps'.placeKept hD⟩⟩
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
          (hsub.mutBorrowTargets (hHL := hHL) hD hsourceWf).read hsource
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
          hsteps.mutLoanOrigin hD ⟨_, hwfCurrent.2.2.2.1⟩
            (fun η hη => hHL η (hsource.hidden_subset η hη)) hinner
        exact .mutLoan hsource hinner₀
    | @mutBorrow Q R α₀ β₀ α β τ_p_0 τ'_p_0 τ_p τ'_p
        current inner houter hinner =>
        obtain ⟨Q₀, γ₀, γ, σ_p, sourceCurrent,
            hsource, htrace⟩ :=
          hsub.mutBorrowOrigin houter
        obtain ⟨Q₁, δ, σ'_p, targetCurrent,
            htarget, htraceTarget, hle,
            hpromise, hsteps⟩ :=
          (hsub.mutBorrowTargets (hHL := hHL) hD hsourceWf).read hsource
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

private theorem Value.EndTransform.virtualMutLoan_fakeMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {allowDead : Bool} {source target : Value}
    {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.virtualMutLoan α₀ α source τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hsourceLoans : source.loanSet ⊆ Λ)
    (hdead : BC.LftDead Γ (some α))
    (hsequence :
      subtypedValSequence D Δ Γ Α Λ source (τ_f :: τs) target)
    (hto : target.toBC = latestFuture τ_f τs)
    (hβ : BC.LftLe Γ β (some α))
    (hHL : source.HiddenLive Γ) :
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
      BC.Subtype D Δ.toBC Γ ∅
        (Value.fakeMutLoan β target).toBC
        (Value.virtualMutLoan α₀ α source τ_f τs).toBC := by
    simp only [Value.toBC]
    rw [hto]
    exact .mutLoan rfl rfl hβ (.refl)
  exact hsub.toEndTransform hD hsourceWf hback hHL

structure Env.RootEndTransform
    (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env)
    (pos : Nat) (binder : Binder)
    (source target : Value) : Prop where
  get : Ω.bindings[pos]? = some (binder, source)
  output : Ω' = Ω.update pos target
  /-- A binding sits at the top level of the environment, so its enclosing
      shared-loan index is `∅` (`Env.WellFormed.bindingsWf`). -/
  transform :
    Value.EndTransform D Δ Γ ∅ Ω.loanSet source target

theorem Env.RootEndTransform.sourceLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω.lookup pos = some source := by
  unfold Env.lookup
  rw [h.get]
  rfl

private theorem Env.RootEndTransform.targetLookup {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      pos binder source target) :
    Ω'.lookup pos = some target := by
  rw [h.output]
  exact Env.lookup_update_self h.sourceLookup

private theorem Env.RootEndTransform.lookup_ne {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed pos : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hne : pos ≠ changed) :
    Ω'.lookup pos = Ω.lookup pos := by
  rw [h.output]
  exact Env.lookup_update_ne hne.symm

theorem Env.RootEndTransform.reservedRecordsRel {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Lifetime) (τs' : List BC.Ty),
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
          rfl, rfl, .refl, ∅, .refl⟩

private theorem Env.RootEndTransform.mutLoanOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis' : Bool} {ℓ : LoanId} {α₀ β : Lifetime}
    {τ_f : BC.Ty} {τs' : List BC.Ty}
    (hread : EnvRead Ω' π (.mutLoan vis' ℓ α₀ β τ_f τs')) :
    ∃ (π₀ : Path) (vis : Bool) (α : Lifetime) (τs : List BC.Ty),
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
          rfl, rfl, .refl, ∅, .refl⟩

private theorem Env.RootEndTransform.mutBorrowTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π' : Path) (β : Option Lifetime)
      (τ'_p : BC.Ty) (v'_c : Value),
      EnvRead Ω' π' (.mutBorrow ℓ α₀ β τ_p_0 τ'_p v'_c) ∧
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
          rfl, rfl, rfl, .refl, .refl⟩

private theorem Env.RootEndTransform.mutBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_p : BC.Ty) (w_c : Value),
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

private theorem Env.RootEndTransform.pinnedMutBorrowTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (π' : Path) (β'_c : Option Lifetime) (τ'_p τ'_c : BC.Ty) (v'_c : Value),
      EnvRead Ω' π' (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c v'_c) ∧
      BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p ∧ BC.Subtype D Δ.toBC Γ ∅ v'_c.toBC v_c.toBC := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = source :=
          Option.some.inj
            (hlook.symm.trans h.sourceLookup)
        subst root
        obtain ⟨Q', β'_c, τ'_p, τ'_c, v'_c, htarget, _, hpromise, hcontent⟩ :=
          h.transform.pinnedMutBorrowTargets.readC hinner
        exact ⟨⟨π.pos, Q'⟩, β'_c, τ'_p, τ'_c, v'_c, .base h.targetLookup htarget, hpromise,
          hcontent⟩
      · exact ⟨π, β_c, τ_p, τ_c, v_c,
          .base (by
            rw [h.lookup_ne hpos]
            exact hlook)
            hinner,
          .reflOld rfl, .reflOld rfl⟩

private theorem Env.RootEndTransform.pinnedMutBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c)) :
    ∃ (π₀ : Path) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Ty) (w_c : Value),
      EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) ∧
      π₀.pos = π.pos ∧
      PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
  cases hread with
  | @base root hlook hinner =>
      by_cases hpos : π.pos = changed
      · cases hpos
        have hroot : root = target :=
          Option.some.inj
            (hlook.symm.trans h.targetLookup)
        subst root
        obtain ⟨Q₀, β₀, β'_c, σ_p, σ_c, w_c, hsource, htrace⟩ :=
          h.transform.pinnedMutBorrowOrigins.read hinner
        exact ⟨⟨π.pos, Q₀⟩, β₀, β'_c, σ_p, σ_c, w_c, .base h.sourceLookup hsource, rfl, htrace⟩
      · exact ⟨π, α₀, β_c, τ_p, τ_c, v_c,
          .base (by
            rw [← h.lookup_ne hpos]
            exact hlook)
            hinner,
          rfl, rfl⟩

theorem Env.RootEndTransform.sharedLoanTarget {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
      (∀ {τ : BC.Ty},
        SharedSubtypeVT D Δ Γ v_inner τ →
        SharedSubtypeVT D Δ Γ v'_inner τ) ∧
      (∀ {Ω'' : Env} {ρ ρ_out : Path}
        {P : Projs} {capa : Capa} {out : Value},
        PlaceEval Γ Ω'' ρ v_inner P capa out ρ_out →
        (capa = .immut ∨ ∃ α, capa = .deref α) →
        ∃ out' ρ',
          PlaceEval Γ Ω'' ρ v'_inner P capa out' ρ' ∧
          Value.PlaceKept D Δ Γ out out') := by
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
          rfl, rfl, .refl, fun hview => hview,
          fun hpe hcap => ⟨_, _, hpe,
            Value.PlaceKept.refl _⟩⟩

theorem Env.RootEndTransform.sharedBorrowOrigin {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty}
    {β : Option Lifetime} {τ' : BC.Ty}
    (hread : EnvRead Ω' π
      (.shrBorrow ℓ α₀ τ₀ β τ')) :
    ∃ (π₀ : Path) (α : Option Lifetime) (τ : BC.Ty),
      EnvRead Ω π₀ (.shrBorrow ℓ α₀ τ₀ α τ) ∧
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
          rfl, rfl, .refl, .refl⟩

private theorem Env.RootEndTransform.sharedLoanOriginOrFresh {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    target.SharedLoanUnique :=
  h.transform.sharedLoanUnique
    (h.sourceRootSharedLoanUnique hwf)

private theorem Env.RootEndTransform.slUnique {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {vis vis' : Bool} {ℓ : LoanId}
      {α₀ α α'₀ α' : Lifetime} {τ_f τ'_f : BC.Ty}
      {τs τs' : List BC.Ty},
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
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) :
    ∀ {π π' : Path} {ℓ : LoanId}
      {α₀ α'₀ : Lifetime} {α α' : Option Lifetime}
      {τ_p_0 τ'_p_0 τ_p τ'_p : BC.Ty} {v v' : Value},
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId}
      {α_l₀ α_l' : Lifetime} {τ_f : BC.Ty}
      {τs' : List BC.Ty},
      EnvRead Ω' π_l'
        (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') →
      ∃ (π_b' : Path) (α_b₀ : Lifetime)
        (α_b' : Option Lifetime) (τ_p_0' τ_p' : BC.Ty)
        (v_c' : Value),
        (EnvRead Ω' π_b' (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') ∨
          ∃ τ_c, EnvRead Ω' π_b' (.pinnedMutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' τ_c v_c')) ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_l' vis' ℓ α_l₀ α_l' τ_f τs' hloan'
  obtain ⟨π_l, vis, α_l, τs, hloan, hposLoan,
      hbranchesLoan, hleLoan, hfuture⟩ :=
    h.mutLoanOrigin hloan'
  obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_c,
      hborrow, hrelated⟩ :=
    hwf.mlToMb_le hcl hloan
  rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
  · obtain ⟨π_b', α_b', τ_p', v_c',
        hborrow', hposBorrow, htraceBorrow,
        hbranchesBorrow, hleBorrow, hpromise⟩ :=
      h.mutBorrowTarget hborrow
    exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', .inl hborrow',
      hrelated.1,
      BC.Subtype.trans
        hpromise hrelated.2⟩
  · obtain ⟨π_b', α_b', τ_p', τ_c', v_c', hborrow', hpromise, -⟩ :=
      h.pinnedMutBorrowTarget hborrow
    exact ⟨π_b', α_b₀, α_b', τ_p_0, τ_p', v_c', .inr ⟨τ_c', hborrow'⟩,
      hrelated.1, BC.Subtype.trans hpromise hrelated.2⟩

/-- A root end-transform keeps the loan of every pinned mutable borrow. -/
theorem Env.RootEndTransform.pinnedLoans {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hpin : Env.PinnedLoans Ω) : Env.PinnedLoans Ω' := by
  intro π_b' ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hborrow'
  obtain ⟨π_b, β₀, _, σ_p, σ_c, w_c, hborrow, -, -⟩ := h.pinnedMutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan⟩ := hpin hborrow
  obtain ⟨π_l', vis', α_l', τs', hloan', -⟩ := h.mutLoanTarget hloan
  exact ⟨π_l', vis', α_l₀, α_l', τ_f, τs', hloan'⟩

/-- A root end-transform keeps `pinned_links`, given the unicity of borrows afterwards. -/
theorem Env.RootEndTransform.pinnedLinksAt {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (hlinks : Env.PinnedLinksAt D Δ Γ Ω) : Env.PinnedLinksAt D Δ Γ Ω' := by
  refine hlinks.transport
    (Env.pinnedOrigin_of_target (fun hr => ?_) (fun hr => h.pinnedMutBorrowTarget hr) huniq)
    (fun _ hloan => ?_)
  · obtain ⟨π₀, β₀, _, σ_p, σ_c, w_c, hr₀, -, -⟩ := h.pinnedMutBorrowOrigin hr
    exact ⟨π₀, β₀, _, σ_p, σ_c, w_c, hr₀⟩
  · obtain ⟨π_l', vis', α_l', τs', hloan', -⟩ := h.mutLoanTarget hloan
    exact ⟨π_l', vis', α_l', τs', hloan'⟩

theorem Env.RootEndTransform.mbToMl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π_b' : Path} {ℓ : LoanId}
      {α_b₀ : Lifetime} {α_b' : Option Lifetime}
      {τ_p_0' τ_p' : BC.Ty} {v_c' : Value},
      EnvRead Ω' π_b'
        (.mutBorrow ℓ α_b₀ α_b' τ_p_0' τ_p' v_c') →
      ∃ (π_l' : Path) (vis' : Bool) (α_l₀ α_l' : Lifetime)
        (τ_f : BC.Ty) (τs' : List BC.Ty),
        EnvRead Ω' π_l'
          (.mutLoan vis' ℓ α_l₀ α_l' τ_f τs') ∧
        relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p' := by
  intro π_b' ℓ α_b₀ α_b' τ_p_0' τ_p' v_c' hborrow'
  obtain ⟨π_b, β₀, β, σ_p, w_c, hborrow,
      hposBorrow, htraceBorrow, hbranchesBorrow⟩ :=
    h.mutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrelated⟩ :=
    hwf.mbToMl_le hcl hborrow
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
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π' : Path) (vis' : Bool) (β : Option Lifetime)
      (τs' : List BC.Ty),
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hread : EnvRead Ω' π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) :
    ∃ (π₀ : Path) (vis₀ : Bool) (β : Option Lifetime)
      (τs₀ : List BC.Ty),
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π' : Path) (β : Option Lifetime) (τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Ty)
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    {π : Path} {ℓ : LoanId} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value}
    (hread : EnvRead Ω' π (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ (π₀ : Path) (β : Option Lifetime) (τ₀_p_0 τ₀_p τ₀_c_0 τ₀_c : BC.Ty)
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

theorem Env.RootEndTransform.cmlToCmb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π_l' : Path} {vis' : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α' : Option Lifetime} {τ_f : BC.Ty} {τs' : List BC.Ty},
      EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') →
      ∃ (π_b' : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
        (v_c : Value),
        EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
        HasType D Δ Γ ∅ v_c τ_f := by
  intro π_l' vis' ℓ Α_c α' τ_f τs' hloan'
  obtain ⟨π_l, vis, α, τs, hloan, _, _⟩ := h.cyclicMutLoanOrigin hloan'
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := hwf.cmlToCmb_le hcl hloan
  obtain ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hrel, _, _⟩ :=
    h.cyclicMutBorrowTarget hborrow
  exact ⟨π_b', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_c, hborrow', hrel.hasType htype⟩

theorem Env.RootEndTransform.cmbToCml {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
    {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω'
      changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π_b' : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω' π_b' (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ (π_l' : Path) (vis' : Bool) (α' : Option Lifetime)
        (τ_f : BC.Ty) (τs' : List BC.Ty),
        EnvRead Ω' π_l' (.cyclicMutLoan vis' ℓ Α_c α' τ_f τs') ∧
        HasType D Δ Γ ∅ v_c τ_f := by
  intro π_b' ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow'
  obtain ⟨π_b, β₀, τ₀_p_0, τ₀_p, τ₀_c_0, τ₀_c, v₀_c, hborrow, hrel, _, _⟩ :=
    h.cyclicMutBorrowOrigin hborrow'
  obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := hwf.cmbToCml_le hcl hborrow
  obtain ⟨π_l', vis', α', τs', hloan', _, _⟩ := h.cyclicMutLoanTarget hloan
  exact ⟨π_l', vis', α', τ_f, τs', hloan', hrel.hasType htype⟩

/-! ### The merged UNICITY fields under a root end-transform -/

theorem Env.RootEndTransform.rlToRb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hl : EnvRead Ω' π (.resLoan res ℓ a₀ α p c vis b₀ β f ts)) :
    ∃ π_b res_b α_b β_b p_b f_b₀ f_b ts_b,
      EnvRead Ω' π_b (.resBorrow res_b ℓ a₀ α_b p_b ts_b b₀ β_b f_b₀ f_b) ∧
      BC.Subtype D Δ.toBC Γ ∅ p p_b ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_l, res₀, vis₀, α₀, p₀, c₀, β₀, ts₀, hl₀, hp₀, hpos, htrace⟩ := hr.resLoan_origin hl
  obtain ⟨ρ_b, res_b, α_b, β_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb_le hcl hl₀
  obtain ⟨π_b, res_b', α_b', ts_b', β_b', g_b', f_b', hb', hf', hpos', htrace'⟩ :=
    hr.resBorrow_target hb
  exact ⟨π_b, res_b', α_b', β_b', p_b, g_b', f_b', ts_b', hb', BC.SubtypeM.trans hp₀ hp,
    BC.SubtypeM.trans hf' hf⟩

theorem Env.RootEndTransform.rbToRl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {π : Path} {res_b : Bool} {ℓ : LoanId} {a₀ α b₀ : Lifetime} {β : Option Lifetime}
    {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hb : EnvRead Ω' π (.resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f)) :
    ∃ π_l res vis α_l β_l p_l f_l ts_l c, EnvRead Ω' π_l (.resLoan res ℓ a₀ α_l p_l c vis b₀ β_l f_l ts_l) ∧
      BC.Subtype D Δ.toBC Γ ∅ p_l p ∧ BC.Subtype D Δ.toBC Γ ∅ f f_l := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_b, res₀, α₀, ts₀, β₀, g₀, f₀', hb₀, hf₀, hpos, htrace⟩ := hr.resBorrow_origin hb
  obtain ⟨ρ_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl_le hcl hb₀
  obtain ⟨π_l, res', vis', α_l', p_l', c', β_l', ts_l', hl', hp', hpos', htrace'⟩ := hr.resLoan_target hl
  exact ⟨π_l, res', vis', α_l', β_l', p_l', f_l, ts_l', c', hl', BC.SubtypeM.trans hp' hp, BC.SubtypeM.trans hf₀ hf⟩

theorem Env.RootEndTransform.crlToCrb {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {π : Path} {vis : Bool} {ℓ : LoanId} {b₀ β : Lifetime}
    {f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hl : EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c b₀ β f ts c)) :
    ∃ π_b β_b f_b₀ f_b p ts_b,
      EnvRead Ω' π_b (.cyclicResBorrow ℓ Α_c b₀ β_b f_b₀ f_b p ts_b) ∧
      HasType D Δ Γ ∅ c p ∧ BC.Subtype D Δ.toBC Γ ∅ f_b f := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_l, vis₀, β₀, ts₀, c₀, hl₀, hcur, hpos, htrace⟩ := hr.cyclicResLoan_origin hl
  obtain ⟨ρ_b, β_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb_le hcl hl₀
  obtain ⟨π_b, β_b', ts_b', g_b', f_b', hb', hf', hpos', htrace'⟩ := hr.cyclicResBorrow_target hb
  exact ⟨π_b, β_b', g_b', f_b', p, ts_b', hb', hcur.hasType ht, BC.SubtypeM.trans hf' hf⟩

theorem Env.RootEndTransform.crbToCrl {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat} {binder : Binder} {source target : Value}
    (h : Env.RootEndTransform D Δ Γ Ω Ω' changed binder source target)
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ)
    {π : Path} {ℓ : LoanId} {b₀ : Lifetime} {β : Option Lifetime}
    {f₀ f p : BC.Ty} {ts : List BC.Ty}
    (hb : EnvRead Ω' π (.cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts)) :
    ∃ π_l vis β_l f_l ts_l c, EnvRead Ω' π_l (.cyclicResLoan vis ℓ Α_c b₀ β_l f_l ts_l c) ∧
      HasType D Δ Γ ∅ c p ∧ BC.Subtype D Δ.toBC Γ ∅ f f_l := by
  have hr := h.reservedRecordsRel
  obtain ⟨ρ_b, β₀, ts₀, g₀, f₀', hb₀, hf₀, hpos, htrace⟩ := hr.cyclicResBorrow_origin hb
  obtain ⟨ρ_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl_le hcl hb₀
  obtain ⟨π_l, vis', β_l', ts_l', c', hl', hcur, hpos', htrace'⟩ := hr.cyclicResLoan_target hl
  exact ⟨π_l, vis', β_l', f_l, ts_l', c', hl', hcur.hasType ht, BC.SubtypeM.trans hf₀ hf⟩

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
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow =>
      simp [Value.loanKindIdx] at h
  | lit => simp [Value.loanKindIdx] at h
  | var => simp [Value.loanKindIdx] at h
  | tuple => simp [Value.loanKindIdx] at h
  | adt | variants => simp [Value.loanKindIdx] at h
  | mutLoan => simp [Value.loanKindIdx] at h
  | mutBorrow => simp [Value.loanKindIdx] at h
  | deadMutBorrow => simp [Value.loanKindIdx] at h
  | cyclicMutLoan => simp [Value.loanKindIdx] at h
  | cyclicMutBorrow => simp [Value.loanKindIdx] at h
  | pinnedMutBorrow => simp [Value.loanKindIdx] at h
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {changed : Nat}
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
      (∀ α₀ β_c τ_p₀ τ_p τ_c w, v ≠ .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) →
      ∃ (π₀ : Path) (v₀ : Value),
        EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some ℓ ∧
        v₀.borrowKindIdx = v.borrowKindIdx ∧
        π₀.pos = π.pos ∧
        PathElems.borrowTrace π₀.projs = PathElems.borrowTrace π.projs := by
    intro π ℓ v hread hid hnp
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨A, β, _, τ_p, _, τ_c, w, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨α₀, β_c, τ_p₀, τ_p, τ_c, w, rfl⟩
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
    · exact absurd rfl (hnp _ _ _ _ _ _)
  have pinned : ∀ {π π' : Path} {ℓ : LoanId} {v' : Value} {α₀ : Lifetime} {β_c : Option Lifetime}
      {τ_p₀ τ_p τ_c : BC.Ty} {w : Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w) → EnvRead Ω' π' v' →
      v'.mutBorrowId = some ℓ → π' = π := by
    intro π π' ℓ v' α₀ β_c τ_p₀ τ_p τ_c w hread hread' hid'
    obtain ⟨π₀, β₀, _, σ_p, σ_c, w₀, hsource, hpos, htrace⟩ := h.pinnedMutBorrowOrigin hread
    by_cases hp' : ∃ α'₀ β_c τ'_p₀ τ'_p τ'_c w', v' = .pinnedMutBorrow ℓ α'₀ β_c τ'_p₀ τ'_p τ'_c w'
    · obtain ⟨α'₀, β'_c, τ'_p₀, τ'_p, τ'_c, w', rfl⟩ := hp'
      obtain ⟨π₀', β'₀, _, σ'_p, σ'_c, w'₀, hsource', hpos', htrace'⟩ :=
        h.pinnedMutBorrowOrigin hread'
      have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' rfl rfl
      subst hsourceEq
      exact EnvRead.pinnedMutBorrow_paths_eq_of_trace hread hread'
        (by rw [← hpos, ← hpos']) (by rw [← htrace, ← htrace'])
    · push Not at hp'
      obtain ⟨π₀', v₀', hsource', hid₀', hkind', _, _⟩ := pullback hread' hid' hp'
      have hsourceEq : π₀' = π₀ := hwf.borrowUnique hsource hsource' rfl hid₀'
      subst hsourceEq
      have hvalue := EnvRead.det hsource hsource'
      subst hvalue
      rcases Value.mutBorrowId_eq_some_iff.mp hid' with
        ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl⟩
      · simp [Value.borrowKindIdx] at hkind'
      · simp [Value.borrowKindIdx] at hkind'
      · simp [Value.borrowKindIdx] at hkind'
      · simp [Value.borrowKindIdx] at hkind'
      · exact absurd rfl (hp' _ _ _ _ _ _)
  intro π π' ℓ v v' hread hread' hid hid'
  by_cases hp : ∃ α₀ β_c τ_p₀ τ_p τ_c w, v = .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := hp
    exact pinned hread hread' hid'
  by_cases hp' : ∃ α₀ β_c τ_p₀ τ_p τ_c w, v' = .pinnedMutBorrow ℓ α₀ β_c τ_p₀ τ_p τ_c w
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := hp'
    exact (pinned hread' hread hid).symm
  push Not at hp hp'
  obtain ⟨π₀, v₀, hsource, hid₀, hkind, hpos, htrace⟩ := pullback hread hid hp
  obtain ⟨π₀', v₀', hsource', hid₀', hkind', hpos', htrace'⟩ :=
    pullback hread' hid' hp'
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
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨α'₀, α', τ'_p₀, τ'_p, w', rfl⟩ | ⟨A', β', _, τ'_p, _, τ'_c, w', rfl⟩
    | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact EnvRead.mutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd rfl (hp' _ _ _ _ _ _)

  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨α'₀, α', τ'_p₀, τ'_p, w', rfl⟩ | ⟨A', β', _, τ'_p, _, τ'_c, w', rfl⟩
    | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact EnvRead.cyclicMutBorrow_paths_eq_of_trace hread hread'
        htargetPos htargetTrace
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd hsame (by simp [Value.borrowKindIdx])
    · exact absurd rfl (hp' _ _ _ _ _ _)

  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd rfl (hp' _ _ _ _ _ _)

  · rcases Value.mutBorrowId_eq_some_iff.mp hid' with
      ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.borrowKindIdx] at hsame
    · simp [Value.borrowKindIdx] at hsame
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact hreserved.unique false hwf.borrowUnique hread hread' rfl rfl
        (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact absurd rfl (hp' _ _ _ _ _ _)
  · exact absurd rfl (hp _ _ _ _ _ _)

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
  | activatedResBorrow hv hp ho hi ih | cyclicResLoan hv hp ho hi ih =>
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
  | pinnedMutBorrow hv hP hout _ ih =>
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
          | field _ | ifThenElse => rfl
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
  | @fieldAdt _ _ _ vi vi' T n? cons αs τs vs _ _ _ i _ _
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
  | @fieldVariants _ _ _ vi vi' T n? τs vs V i _ _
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
