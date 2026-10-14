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

theorem ConstructorRefines.subtypeRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormedRec D Δ) : Subtype D Δ Γ Α new old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 =>
      exact .box rfl rfl (h.subtypeRec hD (Value.WellFormedRec.box_iff.mp hw))
  case h_2 =>
      obtain ⟨rfl, rfl, h⟩ := h
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (h.subtypeRec hD (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2)
  case h_3 =>
      obtain ⟨rfl, h⟩ := h
      exact .shrBorrow rfl rfl (.refl rfl) (h.sharedSubtypeRec hD (Value.WellFormedRec.shrBorrow_iff.mp hw))
  case h_4 =>
      exact .mutLoan rfl rfl (.refl rfl) (h.subtypeRec hD (Value.WellFormedRec.mutLoan_iff.mp hw))
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      exact .shrLoan rfl rfl (.refl rfl) (h.subtypeRec hD (Value.WellFormedRec.shrLoan_iff.mp hw))
  case h_6 =>
      obtain ⟨hlen, h⟩ := h
      exact .tuple rfl rfl hlen.symm (fun i hi => (h i hi (by omega)).subtypeRec hD
        ((Value.WellFormedRec.tuple_iff.mp hw) _ (List.getElem_mem (by omega))))
  case h_7 =>
      obtain ⟨rfl, rfl, rfl, hlen, h⟩ := h
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) hlen.symm
        (fun i hi => (h i hi (by omega)).subtypeRec hD
          ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))))
  case h_8 =>
      obtain ⟨rfl, rfl, Td, hT, hc, hlen, h⟩ := h
      obtain ⟨⟨Td', hd, ha, hτ⟩, hargs⟩ := Value.WellFormedRec.adt_iff.mp hw
      cases hT.unique hd
      exact .consAdt rfl rfl hT ha.symm rfl (fun _ _ => .refl rfl) hc rfl hlen.symm
        (fun i hi => (h i hi (by omega)).subtypeRec hD
          (TypeDecl.fieldTypes_wellFormedRec hD hT hw i (by omega)))
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
        (h.subtypeRec hD (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2)
  case h_10 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
        (h.subtypeRec hD (Value.WellFormedRec.resBorrow_iff.mp hw).2.1) (.refl rfl)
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
    (hw : old.WellFormedRec D Δ) : Subtype D Δ Ξ Α new old := by
  induction h using SourceConstructorRefines.shapeRec generalizing Α with
  | legacy h => exact h.subtypeRec hD hw
  | resLoanCurrent ha hb h ih =>
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (ih (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.1) (.refl rfl)
  | box h ih => exact .box rfl rfl (ih (Value.WellFormedRec.box_iff.mp hw))
  | mutBorrow h ih =>
      exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (ih (Value.WellFormedRec.mutBorrow_iff.mp hw).2.2)
  | shrBorrow h ih =>
      exact .shrBorrow rfl rfl (.refl rfl)
        ((ih (Α := ∅) (Value.WellFormedRec.shrBorrow_iff.mp hw)).toSharedRec hD
          (((h.sharedSubtypeRec hD (Value.WellFormedRec.shrBorrow_iff.mp hw)).wellFormedRec_iff hD).mpr
            (Value.WellFormedRec.shrBorrow_iff.mp hw)))
  | mutLoan h ih => exact .mutLoan rfl rfl (.refl rfl) (ih (Value.WellFormedRec.mutLoan_iff.mp hw))
  | shrLoan h ih => exact .shrLoan rfl rfl (.refl rfl) (ih (Value.WellFormedRec.shrLoan_iff.mp hw))
  | tuple_at hi h ih =>
      have hc := ih (Α := Α) ((Value.WellFormedRec.tuple_iff.mp hw) _ (List.getElem_mem hi))
      exact .tuple rfl rfl (by simp) (subtype_set_left hi hc)
  | cons_at hi h ih =>
      have hc := ih (Α := Α) ((Value.WellFormedRec.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
      exact .cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) (subtype_set_left hi hc)
  | resLoanFuture h ih =>
      exact .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
        (ih (Value.WellFormedRec.resLoan_iff.mp hw).2.2.2.2)
  | resBorrowCurrent h ih =>
      exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
        (ih (Value.WellFormedRec.resBorrow_iff.mp hw).2.1) (.refl rfl)
  | trans h₀ h₁ ih₀ ih₁ =>
      have hmid := ((h₀.sharedSubtypeRec hD hw).wellFormedRec_iff hD).mpr hw
      exact .trans (ih₁ hmid) (ih₀ hw)

theorem ConstructorRefines.subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {old new : Value}
    (h : ConstructorRefines D old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : Subtype D Δ Γ Α new old :=
  h.subtypeRec hD hw.toRec

theorem SourceConstructorRefines.subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ Ξ : LftCtx} {Α : LftSet} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) (hD : D.WellFormed)
    (hw : old.WellFormed D Δ) : Subtype D Δ Ξ Α new old :=
  h.subtypeRec hD hw.toRec

end BorrowCheck.BC

end
