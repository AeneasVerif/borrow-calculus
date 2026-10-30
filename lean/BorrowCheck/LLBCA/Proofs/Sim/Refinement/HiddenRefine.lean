module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvWrite
public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.CheckedRefinement
@[expose] public section

/-! # `hidden_wf` across a checked root refinement

A checked root refinement replaces the value `v` of one binding by `v'`. When `v'` keeps the
ADT hidden lists of `v` (as a multiset), its hidden lifetimes and, for a named binding, the
hidden-freeness of its BC image, `hidden_wf` carries over; the ADT declarations of `v'` come
from its well-formedness. -/

namespace BorrowCheck.LLBCA

mutual
/-- The cyclic representation keeps the ADT hidden lists, as a multiset. -/
theorem CyclicRepr.hiddenAdtM_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} (h : CyclicRepr D Δ Γ v w) : w.hiddenAdtM = v.hiddenAdtM := by
  unfold CyclicRepr at h
  split at h
  case h_1 | h_5 | h_7 | h_12 | h_13 | h_16 | h_18 | h_22 | h_24 =>
      simp only [Value.hiddenAdtM]
  case h_2 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2
  case h_3 => simp only [Value.hiddenAdtM]; exact CyclicReprList.hiddenAdtM_eq h
  case h_4 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h
  case h_6 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.2.2.2
  case h_8 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.2.2.2.2.2
  case h_9 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.2.2
  case h_10 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2
  case h_25 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2
  case h_11 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.2
  case h_14 =>
      obtain ⟨-, hc⟩ := h
      unfold CyclicReprOpt at hc
      split at hc
      case h_1 => simp only [Value.hiddenAdtM]
      case h_2 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq hc
      case h_3 => cases hc
  case h_15 =>
      obtain ⟨-, -, -, rfl, -, hc⟩ := h
      simp only [Value.hiddenAdtM]
      rw [CyclicReprList.hiddenAdtM_eq hc]
  case h_17 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2
  case h_19 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.1
  case h_20 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2
  case h_21 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2
  case h_23 => simp only [Value.hiddenAdtM]; exact CyclicRepr.hiddenAdtM_eq h.2.2.2.2
  case h_26 => cases h
termination_by sizeOf v

/-- `CyclicRepr.hiddenAdtM_eq`, pointwise along a list. -/
theorem CyclicReprList.hiddenAdtM_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} (h : CyclicReprList D Δ Γ vs ws) :
    (ws.map fun v => v.hiddenAdtM).sum = (vs.map fun v => v.hiddenAdtM).sum := by
  unfold CyclicReprList at h
  split at h
  case h_1 => rfl
  case h_2 =>
      simp only [List.map_cons, List.sum_cons]
      rw [CyclicRepr.hiddenAdtM_eq h.1, CyclicReprList.hiddenAdtM_eq h.2]
  case h_3 => cases h
termination_by sizeOf vs
end

/-- The ADT values read in a well-formed value have a declared type and a hidden list which
    instantiates the existential lifetimes of their constructor, or is empty for an unfolded
    constructor application. -/
theorem Value.WellFormed.adtShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) {P : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} (hr : Read v P (.adt T n cons αs? τs vs ηs)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧
      (ηs.length = (T_d.ctorExists n).length ∨ (ηs = [] ∧ cons = true)) := by
  obtain ⟨Α', hw⟩ := hwf.read hr hD
  simp only [Value.WellFormed] at hw
  obtain ⟨⟨T_d, hd, -, -, -, -, hcons, hfields⟩, -, -⟩ := hw
  refine ⟨T_d, hd, ?_⟩
  cases cons with
  | true =>
      rcases hcons rfl with h | h
      case inl => exact .inr ⟨h, rfl⟩
      case inr => exact .inl h
  | false =>
      exact .inl ((hfields _ rfl).2.2 rfl).2.1

private theorem currentViewSpine_read {Γ : LftCtx} {v w : Value} {Pi : PathElems}
    (h : CurrentViewSpine Γ v Pi w) : Read v Pi w := by
  induction Pi generalizing v with
  | nil => exact .base rfl h.symm
  | cons e Pi ih =>
      cases v with
      | box v =>
          cases e with
          | deref => exact .derefBox rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | mutBorrow ℓ α₀ α τ v =>
          cases e with
          | deref => exact .derefMutBorrow rfl rfl (ih h)
          | var | loan | cycle | bot | field | ifThenElse => cases h
      | shrLoan vis ℓ α v =>
          cases e with
          | loan => exact .shrLoan rfl rfl (ih h)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | fakeMutLoan α v =>
          cases e with
          | loan => exact .fakeMutLoan rfl rfl (ih h.2)
          | var | deref | cycle | bot | field | ifThenElse => cases h
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨hi, h⟩ := h
              exact .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (ih h)
          | var | deref | loan | cycle | bot | ifThenElse => cases h
      | adt T n cons αs τs vs =>
          cases cons with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse => cases h
          | true =>
              cases e with
              | field i =>
                  obtain ⟨hi, h⟩ := h
                  exact .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (ih h)
              | var | deref | loan | cycle | bot | ifThenElse => cases h
      | lit q l | var x v | mutLoan vis ℓ α₀ α τ_f τs
      | deadMutBorrow α τ_p τ_c v | cyclicMutLoan vis ℓ Α_c α τ_f τs
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v | virtualMutLoan α₀ α v τ_f τs
      | shrBorrow ℓ α₀ τ₀ α τ | deadShrBorrow α τ v | bot v τ
      | ifThenElse s b v τ_i_0 τ | fnPtr =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h
      | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow
      | ghost =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => cases h

/-- A current-view refinement rewrites a shared borrow only: it keeps the hidden lists and the
    hidden lifetimes of the root. -/
theorem CurrentViewSpine.write_hidden {Γ : LftCtx} {v v' : Value} {Pi : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    (hspine : CurrentViewSpine Γ v Pi (.shrBorrow ℓ α₀ τ₀ α τ))
    (hwrite : Write v Pi (.shrBorrow ℓ α₀ τ₀ α τ') v') :
    v'.hiddenAdtM = v.hiddenAdtM ∧ v'.hiddenOf = v.hiddenOf := by
  have hread := currentViewSpine_read hspine
  refine ⟨?_, hwrite.hiddenOf_congr hread (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained])⟩
  have h := hwrite.hiddenAdtM_add hread
  simpa only [Value.hiddenAdtM, add_zero] using h

/-- `hidden_wf` across the replacement of the value `v` of binding `i` by `v'`. -/
theorem HiddenWf.update_root {D : BC.DeclCtx} {Γ : LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {v v' : Value} (h : HiddenWf D Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v))
    (hshape : ∀ P T n cons αs? τs vs ηs, Read v' P (.adt T n cons αs? τs vs ηs) →
      ∃ T_d, D.HasTypeDecl T T_d ∧
        (ηs.length = (T_d.ctorExists n).length ∨ (ηs = [] ∧ cons = true)))
    (hM : v'.hiddenAdtM = v.hiddenAdtM) (hof : v'.hiddenOf.toFinset ⊆ Γ.hidden)
    (hnamed : ∀ x, b = .named x → v'.toBC.lifetimes ∩ Γ.hidden = ∅) :
    HiddenWf D Γ (Ω.update i v') := by
  have hlook : Ω.lookup i = some v := by
    simp only [Env.lookup, hget, Option.map_some]
  have hw : EnvWrite Ω ⟨i, []⟩ v' (Ω.update i v') := .base hlook (.base rfl rfl) rfl
  have hM' : (Ω.update i v').hiddenAdtM = Ω.hiddenAdtM := by
    have hadd := hw.hiddenAdtM_add (.base hlook (.base rfl rfl))
    rw [hM] at hadd
    exact add_right_cancel hadd
  have hdist : (Ω.update i v').HiddenListsDistinct :=
    Env.HiddenListsDistinct.of_hiddenAdtM_le h.hiddenListsDistinct (le_of_eq hM')
  refine ⟨?_, ⟨hdist.1, hdist.2, ?_⟩, ?_⟩
  case refine_1 =>
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨hl, hrd⟩ := hr
    by_cases hpos : π.pos = i
    case pos =>
      rw [hpos, Env.lookup_update_self hlook] at hl
      cases Option.some.inj hl
      exact hshape _ _ _ _ _ _ _ _ hrd
    case neg =>
      rw [Env.lookup_update_ne (Ne.symm hpos)] at hl
      exact h.1 _ _ _ _ _ _ _ _ (.base hl hrd)
  case refine_2 =>
    rw [Env.hiddenOf_toFinset_subset_iff]
    intro j w hl
    by_cases hj : j = i
    case pos =>
      subst hj
      rw [Env.lookup_update_self hlook] at hl
      cases Option.some.inj hl
      exact hof
    case neg =>
      rw [Env.lookup_update_ne (Ne.symm hj)] at hl
      exact (Env.hiddenOf_toFinset_subset_iff.mp h.2.1.2.2) j w hl
  case refine_3 =>
    intro x w hmem
    rw [Env.bindings_update Ω i v' hget] at hmem
    rcases List.mem_or_eq_of_mem_set hmem with hmem | heq
    case inl => exact h.2.2 x w hmem
    case inr =>
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hb, rfl⟩ := heq
      exact hnamed x hb.symm

end BorrowCheck.LLBCA

end
