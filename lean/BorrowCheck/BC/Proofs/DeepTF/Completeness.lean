/-
  BorrowCheck.BC.Proofs.DeepTF.Completeness — completeness of the deep trans-free
  normal form (`DeepTF/Defs.lean`): every core regular or shared derivation from a
  well-formed source has a deep trans-free derivation.

  Structural recursion on the core derivation, mirroring `Subtype.toTransFree`
  (`TransFree.lean`): every rule maps to its deep trans-free twin (the reserved
  conversions to their focused forms with a reflexive continuation), and
  `Subtype-Trans` / `SharedSubtype-Trans` are discharged by cut elimination
  (`SubtypeDTF.trans`, `SharedDTF.trans`, `DeepTF/Cut.lean`). `Forgettable`
  premises are kept as they are.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Cut

@[expose] public section

namespace BorrowCheck.BC

/-- Layout-equivalent values are deep trans-free subtypes of each other in both
    directions, in any context, when they are closed outside their layout
    annotations. -/
theorem Value.LayoutEquivalent.subtypeDTF {D : DeclCtx} {v w : Value}
    (hD : D.WellFormed) (h : LayoutEquivalent D v w) :
    ∀ {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet},
      v.Closed → v.WellFormedL D Δ → w.WellFormedL D Δ →
      SubtypeDTF D Δ Γ Α v w ∧ SubtypeDTF D Δ Γ Α w v := by
  induction h with
  | refl he =>
      intro Δ Γ Α _ _ _
      subst he
      exact ⟨.refl rfl, .refl rfl⟩
  | @tuple v w vs ws he₀ he₁ hlen hs ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      rw [Value.WellFormedL.tuple_iff] at hw hw'
      constructor
      · refine .tuple rfl rfl hlen fun i hi => ?_
        exact (ih i hi (Values.LC_iff.mp hlc _ (List.getElem_mem hi))
          (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem (by omega)))).1
      · refine .tuple rfl rfl hlen.symm fun i hi => ?_
        exact (ih i (by omega) (Values.LC_iff.mp hlc _ (List.getElem_mem (by omega)))
          (hw _ (List.getElem_mem (by omega))) (hw' _ (List.getElem_mem hi))).2
  | mutBorrow he₀ he₁ hp hc ihp ihc =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.WellFormedL.mutBorrow_iff] at hw hw'
      have hp' := ihp (Γ := Γ) (Α := ∅) hlc.2.1 hw.2.1 hw'.2.1
      exact ⟨.mutBorrow rfl rfl (.refl rfl) hp'.2 (ihc hlc.2.2 hw.2.2 hw'.2.2).1,
        .mutBorrow rfl rfl (.refl rfl) hp'.1 (ihc hlc.2.2 hw.2.2 hw'.2.2).2⟩
  | shrBorrow he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.WellFormedL.shrBorrow_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := ∅) hlc.2 hw hw'
      exact ⟨.shrBorrow rfl rfl (.refl rfl) (hh.1.toShared hD hw hw'),
        .shrBorrow rfl rfl (.refl rfl) (hh.2.toShared hD hw' hw)⟩
  | mutLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.WellFormedL.mutLoan_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := Α) hlc.2 hw hw'
      exact ⟨.mutLoan rfl rfl (.refl rfl) hh.1, .mutLoan rfl rfl (.refl rfl) hh.2⟩
  | shrLoan he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      rw [Value.WellFormedL.shrLoan_iff] at hw hw'
      exact ⟨.shrLoan rfl rfl (.refl rfl) (ih hlc.2 hw hw').1,
        .shrLoan rfl rfl (.refl rfl) (ih hlc.2 hw hw').2⟩
  | resBorrow he₀ he₁ _ _ ihp ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.1
      rw [Value.WellFormedL.resBorrow_iff] at hw hw'
      have hf' := ihf (Γ := Γ) (Α := ∅) hlc.2.2.2 hw.2.2 hw'.2.2
      exact ⟨.resBorrow rfl rfl (.refl rfl) (.refl rfl) (ihp hlc.2.1 hw.2.1 hw'.2.1).1 hf'.2,
        .resBorrow rfl rfl (.refl rfl) (.refl rfl) (ihp hlc.2.1 hw.2.1 hw'.2.1).2 hf'.1⟩
  | resLoan he₀ he₁ _ _ _ ihp ihc ihf =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.1
      obtain ⟨_, rfl⟩ := LftVar.exists_monadLift_of_closed hlc.2.2.2.1
      rw [Value.WellFormedL.resLoan_iff] at hw hw'
      have hp' := ihp (Γ := Γ) (Α := ∅) hlc.2.1 hw.2.2.1 hw'.2.2.1
      have hf' := ihf (Γ := Γ) (Α := Α) hlc.2.2.2.2 hw.2.2.2.2 hw'.2.2.2.2
      exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) hp'.2
          (ihc hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).1 hf'.1,
        .resLoan rfl rfl (.refl rfl) (.refl rfl) hp'.1
          (ihc hlc.2.2.1 hw.2.2.2.1 hw'.2.2.2.1).2 hf'.2⟩
  | box he₀ he₁ _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      rw [Value.WellFormedL.box_iff] at hw hw'
      have hh := ih (Γ := Γ) (Α := Α) hlc hw hw'
      exact ⟨.box rfl rfl hh.1, .box rfl rfl hh.2⟩
  | @adt v w T T_d αs vs ws he₀ he₁ hd hlen _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      obtain ⟨αs, rfl⟩ := LftVar.exists_map_ofOpt_of_closed hlc.1
      have hwv := (Value.WellFormedL.adt_iff.mp hw).2
      have hww := (Value.WellFormedL.adt_iff.mp hw').2
      have hv : ∀ i (hi : i < vs.length), ∀ p, SubtypeVDTF D Δ Γ p vs[i] ws[i] := by
        intro i hi p
        have hh := ih i hi (Γ := Γ) (Α := ∅) (Values.LC_iff.mp hlc.2 _ (List.getElem_mem hi))
          (hwv _ (List.getElem_mem hi)) (hww _ (List.getElem_mem (by omega)))
        cases p with
        | covariant => exact .covariant hh.1
        | contravariant => exact .contravariant hh.2
        | invariant => exact .invariant hh.1 hh.2
      have hl : ∀ p (α : Option Lifetime), LftComp Γ p α α := by
        intro p α
        cases p with
        | covariant => exact .refl rfl
        | contravariant => exact .refl rfl
        | invariant => exact ⟨.refl rfl, .refl rfl⟩
      constructor
      · exact .adt rfl rfl hd rfl (fun i hi => hl _ _) hlen (fun i hi => hv i hi _)
      · refine .adt rfl rfl hd rfl (fun i hi => hl _ _) hlen.symm fun i hi => ?_
        have hh := ih i (by omega) (Γ := Γ) (Α := ∅)
          (Values.LC_iff.mp hlc.2 _ (List.getElem_mem (by omega)))
          (hwv _ (List.getElem_mem (by omega))) (hww _ (List.getElem_mem hi))
        cases T_d.tyVarVariance i with
        | covariant => exact .covariant hh.2
        | contravariant => exact .contravariant hh.1
        | invariant => exact .invariant hh.2 hh.1
  | @cons v w T n ts us vs ws he₀ he₁ hlent ht hlenv _ ih =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      have hwv := (Value.WellFormedL.cons_iff.mp hw).2.2
      have hww := (Value.WellFormedL.cons_iff.mp hw').2.2
      constructor
      · refine .cons rfl rfl hlent ht hlenv fun i hi => ?_
        exact (ih i hi (Values.LC_iff.mp hlc.2 _ (List.getElem_mem hi))
          (hwv _ (List.getElem_mem hi)) (hww _ (List.getElem_mem (by omega)))).1
      · refine .cons rfl rfl hlent.symm (fun i hi => (ht i (by omega)).symm) hlenv.symm
          fun i hi => ?_
        exact (ih i (by omega) (Values.LC_iff.mp hlc.2 _ (List.getElem_mem (by omega)))
          (hwv _ (List.getElem_mem (by omega))) (hww _ (List.getElem_mem hi))).2
  | bot he₀ he₁ hc =>
      subst he₀; subst he₁
      intro Δ Γ Α _ _ _
      exact ⟨.bot rfl rfl (.bot rfl) (.symm (.bot rfl hc)),
        .bot rfl rfl (.bot rfl) (.symm (.bot rfl hc.symm))⟩
  | fnPtr he₀ he₁ hlen hs hτ =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      have hh := (Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).subtypeRecV hD Δ Γ ∅ hlc
        (((Value.LayoutEquivalent.fnPtr rfl rfl hlen hs hτ).closed_iff hD).mp hlc) hw hw'
      exact ⟨.fnPtr rfl rfl hh.1, .fnPtr rfl rfl hh.2⟩
  | ifThenElse he₀ he₁ _ _ ih₀ ih₁ =>
      subst he₀; subst he₁
      intro Δ Γ Α hlc hw hw'
      simp only [Value.Closed, Value.ClosedIn] at hlc
      rw [Value.WellFormedL.ifThenElse_iff] at hw hw'
      have hh₀ := ih₀ (Γ := Γ) (Α := Α) hlc.1 hw.2.1 hw'.2.1
      have hh₁ := ih₁ (Γ := Γ) (Α := Α) hlc.2 hw.2.2 hw'.2.2
      exact ⟨.ifThenElse rfl rfl hh₀.1 hh₁.1, .ifThenElse rfl rfl hh₀.2 hh₁.2⟩

end BorrowCheck.BC

end
