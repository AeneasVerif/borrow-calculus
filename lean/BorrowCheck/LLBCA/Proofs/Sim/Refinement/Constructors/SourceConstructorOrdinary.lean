module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorRefines
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorInversion

@[expose] public section

namespace BorrowCheck.BC

theorem SourceConstructorRefines.resBorrow_live_legacy
    {D : DeclCtx} {Γ : LftCtx} {a b : Lifetime} {p f target : Value}
    (h : SourceConstructorRefines D Γ (.resBorrow (some a) p (some b) f) target) :
    ConstructorRefines D (.resBorrow (some a) p (some b) f) target := by
  generalize he : Value.resBorrow (some a) p (some b) f = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a b p f with
  | legacy h =>
      subst he
      exact h
  | trans h₀ h₁ ih₀ ih₁ =>
      subst he
      have hl₀ := ih₀ rfl
      obtain ⟨middle, hm, hc⟩ := h₀.resBorrow_some_inv
      have hl₁ := ih₁ hm.symm
      exact hl₀.trans hl₁
  | resLoanCurrent | box | mutBorrow | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he

@[simp] private theorem map_toFree?_map_ofOpt (αs : List (Option Lifetime)) :
    (αs.map LftVar.ofOpt).map LftVar.toFree? = αs := by
  simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']

theorem ConstructorRefines.subtypeRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : Subtype D Δ Γ Α new old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact .box rfl rfl (h.subtypeRec hD (Value.WellFormed.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2
      rw [ha]
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl) (h.subtypeRec hD hw'.2.2.1)
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Value.WellFormed.shrBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact .shrBorrow rfl rfl (.refl rfl) (h.sharedSubtypeRec hD hw'.1)
  case h_4 =>
      exact .mutLoan (α := none) (β := none) rfl rfl (.refl rfl)
        (h.subtypeRec hD (Value.WellFormed.mutLoan_iff.mp hw).1)
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact .shrLoan rfl rfl (.refl rfl) (h.subtypeRec hD hw'.1)
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      exact .tuple rfl rfl hlen.symm (fun i hi => (h i hi (by omega)).subtypeRec hD
        (Value.WellFormed.tuple_iff.mp hw _ (List.getElem_mem (by omega))))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun i hi => (h i hi (by omega)).subtypeRec hD
          ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))))
  case h_8 =>
      obtain ⟨rfl, rfl, T_d, hT, hc, γs, hlen, h⟩ := h
      have hadt := Value.WellFormed.adt_iff.mp hw
      obtain ⟨as, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hadt.2.2
      simp only [map_toFree?_map_ofOpt] at hlen h
      obtain ⟨⟨Td, hd, ha, _⟩, _, _⟩ := id hadt
      obtain rfl := hT.unique hd
      rename_i U n υs ηs _ _ _
      by_cases hex : T_d.ctorExists n = []
      case neg =>
        -- TODO(exadt-w3): a constructor view instantiating existential lifetimes `γ⃗`
        -- folds back into the ADT only by extended subtyping (ExtSubtype-Cons-Adt binds
        -- `γ⃗`); plain Subtype-Cons-Adt requires `T_d.ctorExists n = []`.
        sorry
      have hγ : T_d.fieldTypes n as υs γs = T_d.fieldTypes n as υs [] := by
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex, TypeDecl.fieldTypes_of_ctorExists_nil hex]
      have hlen' : (T_d.fieldTypes n as υs []).length = ηs.length := hγ ▸ hlen
      have h' : ∀ i (hi : i < ηs.length) (hi' : i < (T_d.fieldTypes n as υs []).length),
          ConstructorRefines D (T_d.fieldTypes n as υs [])[i] ηs[i] := by
        intro i hi hi'
        have hγi : i < (T_d.fieldTypes n as υs γs).length := by rw [hγ]; exact hi'
        rw [← List.getElem_of_eq hγ hγi]
        exact h i hi hγi
      exact .consAdt rfl rfl hT (by simpa only [List.length_map] using ha.symm) rfl
        (fun _ _ => .refl rfl) hc hex rfl hlen'.symm
        (fun i hi => (h' i hi (by omega)).subtypeRec hD
          (TypeDecl.fieldTypes_wellFormed hD hT hw i (by omega)))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2.2.1
      rw [ha]
      exact .resLoan (β := none) (β' := none) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (.refl rfl) (h.subtypeRec hD hw'.2.2.2.2.1)
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have hw' := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.1
      obtain ⟨b, hb⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2
      rw [ha, hb]
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
        (h.subtypeRec hD hw'.2.1) (.refl rfl)
  case h_11 =>
      subst new
      exact .refl rfl
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

private theorem subtype_set_left
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {vs : List Value}
    {i : Nat} {new : Value} (hi : i < vs.length) (h : Subtype D Δ Γ Α new vs[i]) :
    ∀ j (hj : j < (vs.set i new).length),
      Subtype D Δ Γ Α (vs.set i new)[j] (vs[j]'(by simpa using hj)) := by
  intro j hj
  by_cases he : i = j
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg he]
    exact .refl rfl

theorem SourceConstructorRefines.subtypeRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx} {Α : LftSet} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : Subtype D Δ Ξ Α new old := by
  induction h using SourceConstructorRefines.shapeRec generalizing Α with
  | legacy h => exact h.subtypeRec hD hw
  | resLoanCurrent ha hb h ih =>
      exact .resLoan (α := some _) (α' := some _) (β := some _) (β' := some _) rfl rfl
        (.refl rfl) (.refl rfl) (.refl rfl)
        (ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1) (.refl rfl)
  | box h ih => exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw))
  | mutBorrow h ih =>
      exact .mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl)
        (ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1)
  | shrBorrow h ih =>
      have hwc := (Value.WellFormed.shrBorrow_iff.mp hw).1
      exact .shrBorrow (α := some _) (β := some _) rfl rfl (.refl rfl)
        ((ih (Α := ∅) hwc).toSharedRec)
  | mutLoan h ih =>
      exact .mutLoan (α := none) (β := none) rfl rfl (.refl rfl)
        (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoan h ih =>
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2
      rw [ha]
      exact .shrLoan rfl rfl (.refl rfl) (ih hw'.1)
  | tuple_at hi h ih =>
      have hc := ih (Α := Α) ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi))
      exact .tuple rfl rfl (by simp) (subtype_set_left hi hc)
  | cons_at hi h ih =>
      have hc := ih (Α := Α) ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
        (subtype_set_left hi hc)
  | resLoanFuture h ih =>
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, ha⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2.2.1
      rw [ha]
      exact .resLoan (β := none) (β' := none) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (.refl rfl) (ih hw'.2.2.2.2.1)
  | resBorrowCurrent h ih =>
      have hw' := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨b, hb⟩ := LftVar.exists_monadLift_of_closed hw'.2.2.2.2
      rw [hb]
      exact .resBorrow (α := none) (α' := none) rfl rfl (.refl rfl) (.refl rfl)
        (ih hw'.2.1) (.refl rfl)
  | trans h₀ h₁ ih₀ ih₁ =>
      exact .trans (ih₁ (h₀.wellFormed hD hw)) (ih₀ hw)

end BorrowCheck.BC

end
