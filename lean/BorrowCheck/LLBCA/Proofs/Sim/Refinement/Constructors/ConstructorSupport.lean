module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep)

private theorem live_of_getElem {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => exact BC.Values.AllValidLifetimes.ofUnfoldStep trivial
  | cons v vs ih =>
      exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩)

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
      obtain ⟨rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.mutBorrow_iff.mp hw).2.2
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl Γ h.unfoldStep.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf Γ h.2.2⟩
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.shrBorrow_iff.mp hw)
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_4 =>
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.mutLoan_iff.mp hw)
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.shrLoan_iff.mp hw)
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      simpa only [Value.AllValidLifetimes, BCValueAllFrozenDeep] using
        list_initial_support hlen (fun i hi hi' =>
          (h i hi hi').initial_supportRec hD
            ((Value.WellFormedL.tuple_iff.mp hw) _ (List.getElem_mem hi')))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hi')))
      refine ⟨fun Γ h => BC.Value.AllValidLifetimes.ofUnfoldStep (hl Γ h.unfoldStep), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact hf Γ h
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hlen, h⟩ := h
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD (TypeDecl.fieldTypes_wellFormedL hD hT hw i hi'))
      refine ⟨?_, ?_⟩
      · intro Γ hv
        refine BC.Value.AllValidLifetimes.ofUnfoldStep ?_
        apply hl Γ
        apply live_of_getElem
        intro i hi
        exact TypeDecl.fieldTypes_allLive hD hT hv.unfoldStep.1 hv.unfoldStep.2 _
          (List.getElem_mem hi)
      · intro Γ hfr
        have hfr' := hfr.constructor hD hT hc hw
        simp only [BCValueAllFrozenDeep] at hfr' ⊢
        exact hf Γ hfr'
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, h.unfoldStep.2.2.2.1, hl Γ h.unfoldStep.2.2.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hf Γ h.2.2.2.2⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Value.WellFormedL.resBorrow_iff.mp hw).2.1
      refine ⟨fun Γ h => (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl Γ h.unfoldStep.2.2.1, h.unfoldStep.2.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf Γ h.2.2.1, h.2.2.2⟩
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
