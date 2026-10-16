module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep)

private theorem live_of_getElem {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  | cons v vs ih =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

private theorem list_initial_support {old new : List Value}
    (hlen : old.length = new.length)
    (h : ∀ i (hi : i < new.length) (hi' : i < old.length),
      (∀ Γ, old[i].AllValidLifetimes Γ → new[i].AllValidLifetimes Γ) ∧
      (∀ Γ, BCValueAllFrozenDeep Γ old[i] → BCValueAllFrozenDeep Γ new[i])) :
    (∀ Γ, Values.AllValidLifetimes Γ old → Values.AllValidLifetimes Γ new) ∧
    (∀ Γ, (∀ v ∈ old, BCValueAllFrozenDeep Γ v) →
      ∀ v ∈ new, BCValueAllFrozenDeep Γ v) := by
  refine ⟨?_, ?_⟩
  · intro Γ hl
    apply live_of_getElem
    intro i hi
    have hi' : i < old.length := by omega
    exact (h i hi hi').1 Γ (Values.AllValidLifetimes.getElem hl i hi')
  · intro Γ hf v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' : i < old.length := by omega
    exact (h i hi hi').2 Γ (hf old[i] (List.getElem_mem hi'))

/-- Constructor-only changes retain lifetime and deep-frozen support at every
    context, relative to the ORIGINAL annotation's own arguments. -/
theorem ConstructorRefines.initial_supportRec
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormedL D Δ) :
    (∀ Γ, old.AllValidLifetimes Γ → new.AllValidLifetimes Γ) ∧
    (∀ Γ, BCValueAllFrozenDeep Γ old → BCValueAllFrozenDeep Γ new) := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      simpa only [Value.AllValidLifetimes, BCValueAllFrozenDeep] using
        h.initial_supportRec hD (Value.WellFormedL.box_iff.mp hw)
  case h_2 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_3 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_4 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_5 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      simpa only [Value.AllValidLifetimes, BCValueAllFrozenDeep] using
        list_initial_support hlen (fun i hi hi' =>
          (h i hi hi').initial_supportRec hD
            ((Value.WellFormedL.tuple_iff.mp hw) _ (List.getElem_mem hi')))
  case h_7 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD (TypeDecl.fieldTypes_wellFormedL hD hT hw i hi'))
      refine ⟨?_, ?_⟩
      · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
        sorry
      · intro Γ hfr
        have hfr' := hfr.constructor hD hT hc hw
        simp only [BCValueAllFrozenDeep] at hfr' ⊢
        exact hf Γ hfr'
  case h_9 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_10 =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case h_11 =>
      cases h
      exact ⟨fun Γ h => h, fun Γ h => h⟩
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

theorem ConstructorRefines.initial_support
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) :
    (∀ Γ, old.AllValidLifetimes Γ → new.AllValidLifetimes Γ) ∧
    (∀ Γ, BCValueAllFrozenDeep Γ old → BCValueAllFrozenDeep Γ new) :=
  h.initial_supportRec hD hw.toL

end BorrowCheck.BC

end
