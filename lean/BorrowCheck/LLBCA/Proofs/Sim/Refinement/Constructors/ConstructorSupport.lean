module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep)

private theorem live_of_getElem {Γ : LftCtx} {vs : List Ty}
    (h : ∀ i (hi : i < vs.length), vs[i].ValidLifetimes Γ) :
    Tys.ValidLifetimes Γ vs := by
  induction vs with
  | nil => exact BC.Tys.ValidLifetimes.ofUnfoldStep trivial
  | cons v vs ih =>
      exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩)

private theorem list_initial_support {old new : List Ty}
    (hlen : old.length = new.length)
    (h : ∀ i (hi : i < new.length) (hi' : i < old.length),
      (∀ Γ, old[i].ValidLifetimes Γ → new[i].ValidLifetimes Γ) ∧
      (∀ Γ, BCValueAllFrozenDeep Γ old[i] → BCValueAllFrozenDeep Γ new[i])) :
    (∀ Γ, Tys.ValidLifetimes Γ old → Tys.ValidLifetimes Γ new) ∧
    (∀ Γ, (∀ v ∈ old, BCValueAllFrozenDeep Γ v) →
      ∀ v ∈ new, BCValueAllFrozenDeep Γ v) := by
  refine ⟨?_, ?_⟩
  · intro Γ hl
    apply live_of_getElem
    intro i hi
    have hi' : i < old.length := by omega
    exact (h i hi hi').1 Γ (Tys.ValidLifetimes.getElem hl i hi')
  · intro Γ hf v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' : i < old.length := by omega
    exact (h i hi hi').2 Γ (hf old[i] (List.getElem_mem hi'))

/-- Constructor-only changes retain lifetime and deep-frozen support at every
    context, relative to the ORIGINAL annotation's own arguments. -/
theorem ConstructorRefines.initial_supportRec
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormedV D Δ) :
    (∀ Γ, old.ValidLifetimes Γ → new.ValidLifetimes Γ) ∧
    (∀ Γ, BCValueAllFrozenDeep Γ old → BCValueAllFrozenDeep Γ new) := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.box_iff.mp hw)
      exact ⟨fun Γ h => Ty.ValidLifetimes_box.mpr (hl Γ (Ty.ValidLifetimes_box.mp h)),
        fun Γ h => by simp only [BCValueAllFrozenDeep] at h ⊢; exact hf Γ h⟩
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.mutBorrow_iff.mp hw).2.2.1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl Γ h.unfoldStep.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf Γ h.2.2⟩
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.shrBorrow_iff.mp hw).1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_4 =>
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.mutLoan_iff.mp hw).1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.shrLoan_iff.mp hw).1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, hl Γ h.unfoldStep.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf Γ h.2⟩
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
          (h i hi hi').initial_supportRec hD
            ((Ty.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hi')))
      exact ⟨fun Γ h => Ty.ValidLifetimes_tuple.mpr (hl Γ (Ty.ValidLifetimes_tuple.mp h)),
        fun Γ h => by simp only [BCValueAllFrozenDeep] at h ⊢; exact hf Γ h⟩
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD
          ((Ty.WellFormedV.cons_iff.mp hw).2.2 _ (List.getElem_mem hi')))
      refine ⟨fun Γ h => BC.Ty.ValidLifetimes.ofUnfoldStep (hl Γ h.unfoldStep), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact hf Γ h
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, hex, hlen, h⟩ := h
      obtain ⟨αs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed (Ty.WellFormedV.adt_iff.mp hw).2.2
      simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id'] at h hlen
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw.toWF i hi').toV)
      refine ⟨?_, ?_⟩
      · intro Γ hv
        refine BC.Ty.ValidLifetimes.ofUnfoldStep ?_
        apply hl Γ
        apply live_of_getElem
        intro i hi
        exact TypeDecl.fieldTypes_allLive
          (fun α hα => LftValidV_ofOpt.mp (hv.unfoldStep.1 _ (List.mem_map_of_mem hα)))
          hv.unfoldStep.2 _ (List.getElem_mem hi)
      · intro Γ hfr
        have hfr' := hfr.constructor hD hT hc hex hw.toL
        simp only [BCValueAllFrozenDeep] at hfr' ⊢
        exact hf Γ hfr'
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, h.unfoldStep.2.2.1, h.unfoldStep.2.2.2.1, hl Γ h.unfoldStep.2.2.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hf Γ h.2.2.2.2⟩
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      obtain ⟨hl, hf⟩ := h.initial_supportRec hD (Ty.WellFormedV.resBorrow_iff.mp hw).2.1
      refine ⟨fun Γ h => (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, h.unfoldStep.2.1, hl Γ h.unfoldStep.2.2.1, h.unfoldStep.2.2.2⟩), ?_⟩
      intro Γ h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf Γ h.2.2.1, h.2.2.2⟩
  case h_11 =>
      obtain ⟨rfl, rfl, σs, hσ, hlen, h⟩ := h
      have hmem := Variants.lookup_mem hσ
      obtain ⟨hl, hf⟩ := list_initial_support hlen (fun i hi hi' =>
        (h i hi hi').initial_supportRec hD
          (((Ty.WellFormed.variants_inv hw.toWF).2 _ σs hσ i hi').toV))
      refine ⟨fun Γ hv => Ty.ValidLifetimes_cons.mpr
          (hl Γ ((Ty.ValidLifetimes_variants.mp hv) σs hmem)), ?_⟩
      intro Γ hfr
      simp only [BCValueAllFrozenDeep] at hfr ⊢
      exact hf Γ (hfr σs hmem)
  case h_12 =>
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
    {D : DeclCtx} {Δ : TyVarCtx} {old new : Ty}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) :
    (∀ Γ, old.ValidLifetimes Γ → new.ValidLifetimes Γ) ∧
    (∀ Γ, BCValueAllFrozenDeep Γ old → BCValueAllFrozenDeep Γ new) :=
  h.initial_supportRec hD hw.toV

end BorrowCheck.BC

end
