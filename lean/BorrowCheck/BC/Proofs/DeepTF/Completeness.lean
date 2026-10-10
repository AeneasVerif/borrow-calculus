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

mutual

private theorem Subtype.toDeepTFAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a b : Value} :
    Subtype D Δ Γ Α a b → a.WellFormed D Δ → SubtypeDTF D Δ Γ Α a b
  | .refl he, _ => .refl he
  | .transRule h₀ h₁, hw =>
      SubtypeDTF.trans hD hw (h₀.toDeepTFAux hD hw)
        (h₁.toDeepTFAux hD ((h₀.wellFormed_iff hD).mp hw))
  | .literalValue he₀ he₁, _ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hle hp hc, hw => by
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp (he₀ ▸ hw)
      exact .mutBorrow he₀ he₁ hle (hp.toDeepTFAux hD ((hp.wellFormed_iff hD).mpr hwp))
        (hc.toDeepTFAux hD hwc)
  | .shrBorrow he₀ he₁ hle h, hw => by
      exact .shrBorrow he₀ he₁ hle (h.toDeepTFAux hD (Value.WellFormed.shrBorrow_iff.mp (he₀ ▸ hw)))
  | .mutLoan he₀ he₁ hle h, hw => by
      exact .mutLoan he₀ he₁ hle (h.toDeepTFAux hD (Value.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)))
  | .shrLoan he₀ he₁ hle h, hw => by
      exact .shrLoan he₀ he₁ hle (h.toDeepTFAux hD (Value.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)))
  | .resBorrow he₀ he₁ hα hβ hp hf, hw => by
      have hr := Value.WellFormed.resBorrow_iff.mp (he₀ ▸ hw)
      exact .resBorrow he₀ he₁ hα hβ (hp.toDeepTFAux hD hr.2.1)
        (hf.toDeepTFAux hD ((hf.wellFormed_iff hD).mpr hr.2.2))
  | .resBorrowActivate he₀ he₁ hd, _ => by
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  | .resBorrowRight he₀ he₁, _ => by
      subst he₀
      exact .resBorrowRight he₁ (.refl rfl)
  | .resLoan he₀ he₁ hα hβ hp hc hf, hw => by
      have hr := Value.WellFormed.resLoan_iff.mp (he₀ ▸ hw)
      exact .resLoan he₀ he₁ hα hβ (hp.toDeepTFAux hD ((hp.wellFormed_iff hD).mpr hr.2.2.1))
        (hc.toDeepTFAux hD hr.2.2.2.1) (hf.toDeepTFAux hD hr.2.2.2.2)
  | .resLoanActivate he₀ he₁ hd hcf hf, hw => by
      have hr := Value.WellFormed.resLoan_iff.mp (he₀ ▸ hw)
      have hguard := Forgettable.of_subtype hD
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩)
        (Subtype.mutBorrow (α := none) rfl rfl (.deadLe hd) (.refl rfl) (.refl rfl)) hf
      exact .resLoanLeft he₀ hr.1 hcf (.refl rfl) (Compat.refl rfl) hguard (.refl he₁.symm)
  | .resLoanDeadRight he₀ he₁ hd hpc hcf, _ => by
      subst he₀
      exact .resLoanRight he₁ hd hpc hcf (.refl rfl)
  | .shrLoanSubsumed he₀ he₁ hm hle h, hw => by
      exact .shrLoanSubsumed he₀ he₁ hm hle (h.toDeepTFAux hD (Value.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)))
  | .box he₀ he₁ h, hw => by
      exact .box he₀ he₁ (h.toDeepTFAux hD (Value.WellFormed.box_iff.mp (he₀ ▸ hw)))
  | .tuple he₀ he₁ hlen h, hw => by
      exact .tuple he₀ he₁ hlen (fun i hi =>
        (h i hi).toDeepTFAux hD (Value.WellFormed.tuple_iff.mp (he₀ ▸ hw) _ (List.getElem_mem hi)))
  | .bot he₀ he₁ hf hc, _ => .bot he₀ he₁ hf hc
  | .mutLoanDeadLeft he₀ he₁ hd h, hw => by
      exact .mutLoanDeadLeft he₀ he₁ hd (h.toDeepTFAux hD (Value.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)))
  | .shrLoanDeadLeft he₀ he₁ hd h, hw => by
      exact .shrLoanDeadLeft he₀ he₁ hd (h.toDeepTFAux hD (Value.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)))
  | .mutLoanRight he₀ he₁ h hf, hw => by
      exact .mutLoanRight he₀ he₁ (h.toDeepTFAux hD (he₀ ▸ hw)) hf
  | .mutLoanSame he₀ he₁ h, hw => by
      exact .mutLoanSame he₀ he₁ (h.toDeepTFAux hD (he₀ ▸ hw))
  | .shrLoanRight he₀ he₁ h, hw => by
      exact .shrLoanRight he₀ he₁ (h.toDeepTFAux hD (he₀ ▸ hw))
  | .adt he₀ he₁ hd hlenα hα hlenτ hτ, hw => by
      have hwb := ((Subtype.adt (D := D) (Δ := Δ) (Α := ∅) rfl rfl hd hlenα hα hlenτ
        hτ).wellFormed_iff hD).mp (he₀ ▸ hw)
      have hwτs := (Value.WellFormed.adt_iff.mp (he₀ ▸ hw)).2
      have hwτs' := (Value.WellFormed.adt_iff.mp hwb).2
      exact .adt he₀ he₁ hd hlenα hα hlenτ (fun j hj =>
        (hτ j hj).toDeepTFAux hD (hwτs _ (List.getElem_mem hj))
          (hwτs' _ (List.getElem_mem (by omega))))
  | .cons he₀ he₁ hlenτ hc hlenυ h, hw => by
      exact .cons he₀ he₁ hlenτ hc hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD ((Value.WellFormed.cons_iff.mp (he₀ ▸ hw)).2.2 _ (List.getElem_mem hk)))
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h, hw => by
      exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD ((Value.WellFormed.cons_iff.mp (he₀ ▸ hw)).2.2 _ (List.getElem_mem hk)))
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, hw => by
      have hwf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd (he₀ ▸ hw)
      rw [hτf] at hwf
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD (hwf k hk))
  | .fnPtr he₀ he₁ hlen hs h, hw => by
      have hwb := ((Subtype.fnPtr (Α := ∅) he₀ he₁ hlen hs h).wellFormed_iff hD).mp hw
      have hwa := Value.WellFormed.fnPtr_iff.mp (he₀ ▸ hw)
      have hwb' := Value.WellFormed.fnPtr_iff.mp (he₁ ▸ hwb)
      exact .fnPtr he₀ he₁ hlen (fun k hk =>
        (hs k hk).toDeepTFAux hD (hwb'.1 _ (List.getElem_mem _))) (h.toDeepTFAux hD hwa.2)
  | .symbolicElim he₀ he₁, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _ => .symbolicSubtype he₀ he₁ (h.toDeepTFAux hD (by simp))
  | .ifThenElse he₀ he₁ h₀ h₁, hw => by
      have hw' := Value.WellFormed.ifThenElse_iff.mp (he₀ ▸ hw)
      exact .ifThenElse he₀ he₁ (h₀.toDeepTFAux hD hw'.2.1) (h₁.toDeepTFAux hD hw'.2.2)

private theorem SubtypeV.toDeepTFAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {q : Variance} {a b : Value} :
    SubtypeV D Δ Γ q a b → a.WellFormed D Δ → b.WellFormed D Δ → SubtypeVDTF D Δ Γ q a b
  | .covariant h, hwa, _ => .covariant (h.toDeepTFAux hD hwa)
  | .contravariant h, _, hwb => .contravariant (h.toDeepTFAux hD hwb)
  | .invariant h h', hwa, hwb => .invariant (h.toDeepTFAux hD hwa) (h'.toDeepTFAux hD hwb)

private theorem SharedSubtype.toDeepTFAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} :
    SharedSubtype D Δ Γ a b → a.WellFormed D Δ → SharedDTF D Δ Γ a b
  | .refl he, _ => .refl he
  | .transRule h₀ h₁, hw =>
      SharedDTF.trans hD hw (h₀.toDeepTFAux hD hw)
        (h₁.toDeepTFAux hD ((h₀.wellFormed_iff hD).mp hw))
  | .literalValue he₀ he₁, _ => .literalValue he₀ he₁
  | .mutBorrow he₀ he₁ hle hp hc, hw => by
      obtain ⟨_, hwp, hwc⟩ := Value.WellFormed.mutBorrow_iff.mp (he₀ ▸ hw)
      exact .mutBorrow he₀ he₁ hle (hp.toDeepTFAux hD ((hp.wellFormed_iff hD).mpr hwp))
        (hc.toDeepTFAux hD hwc)
  | .shrBorrow he₀ he₁ hle h, hw => by
      exact .shrBorrow he₀ he₁ hle (h.toDeepTFAux hD (Value.WellFormed.shrBorrow_iff.mp (he₀ ▸ hw)))
  | .mutLoan he₀ he₁ hle h, hw => by
      exact .mutLoan he₀ he₁ hle (h.toDeepTFAux hD (Value.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)))
  | .shrLoan he₀ he₁ h, hw => by
      exact .shrLoan he₀ he₁ (h.toDeepTFAux hD (Value.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)))
  | .resBorrow he₀ he₁ hα hβ hp hf, hw => by
      have hr := Value.WellFormed.resBorrow_iff.mp (he₀ ▸ hw)
      exact .resBorrow he₀ he₁ hα hβ (hp.toDeepTFAux hD hr.2.1)
        (hf.toDeepTFAux hD ((hf.wellFormed_iff hD).mpr hr.2.2))
  | .resBorrowActivate he₀ he₁ hd, _ => by
      subst he₁
      exact .resBorrowLeft he₀ hd (.refl rfl)
  | .resBorrowRight he₀ he₁, _ => by
      subst he₀
      exact .resBorrowRightF he₁ (.refl rfl)
  | .resLoan he₀ he₁ hα hβ hp hc hf, hw => by
      have hr := Value.WellFormed.resLoan_iff.mp (he₀ ▸ hw)
      exact .resLoan he₀ he₁ hα hβ hp (hc.toDeepTFAux hD hr.2.2.2.1)
        (hf.toDeepTFAux hD hr.2.2.2.2)
  | .resLoanActivate he₀ he₁ _ hpc hcf, _ => by
      subst he₁
      exact .resLoanLeft he₀ hpc hcf (.refl rfl)
  | .resLoanDeadRight he₀ he₁ hd hpc hcf, _ => by
      subst he₀
      exact .resLoanRightF he₁ hd hpc hcf (.refl rfl)
  | .box he₀ he₁ h, hw => by
      exact .box he₀ he₁ (h.toDeepTFAux hD (Value.WellFormed.box_iff.mp (he₀ ▸ hw)))
  | .tuple he₀ he₁ hlen h, hw => by
      exact .tuple he₀ he₁ hlen (fun i hi =>
        (h i hi).toDeepTFAux hD (Value.WellFormed.tuple_iff.mp (he₀ ▸ hw) _ (List.getElem_mem hi)))
  | .bot he₀ he₁ hc, _ => .bot he₀ he₁ hc
  | .mutLoanDeadLeft he₀ he₁ hd h, hw => by
      exact .mutLoanDeadLeft he₀ he₁ hd (h.toDeepTFAux hD (Value.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)))
  | .shrLoanLeft he₀ he₁ h, hw => by
      exact .shrLoanLeft he₀ he₁ (h.toDeepTFAux hD (Value.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)))
  | .mutLoanRight he₀ he₁ h, hw => by
      exact .mutLoanRight he₀ he₁ (h.toDeepTFAux hD (he₀ ▸ hw))
  | .shrLoanRight he₀ he₁ h, hw => by
      exact .shrLoanRight he₀ he₁ (h.toDeepTFAux hD (he₀ ▸ hw))
  | .adt he₀ he₁ hd hlenα hα hlenτ hτc hτ, hw => by
      have hwb := ((SharedSubtype.adt (D := D) (Δ := Δ) rfl rfl hd hlenα hα hlenτ
        hτc hτ).wellFormed_iff hD).mp (he₀ ▸ hw)
      have hwτs := (Value.WellFormed.adt_iff.mp (he₀ ▸ hw)).2
      have hwτs' := (Value.WellFormed.adt_iff.mp hwb).2
      exact .adt he₀ he₁ hd hlenα hα hlenτ
        (fun j hj hc => (hτc j hj hc).toDeepTFAux hD (hwτs _ (List.getElem_mem hj))
          (hwτs' _ (List.getElem_mem (by omega))))
        (fun j hj hc => (hτ j hj hc).toDeepTFAux hD (hwτs _ (List.getElem_mem hj))
          (hwτs' _ (List.getElem_mem (by omega))))
  | .cons he₀ he₁ hlenτ hc hlenυ h, hw => by
      exact .cons he₀ he₁ hlenτ hc hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD ((Value.WellFormed.cons_iff.mp (he₀ ▸ hw)).2.2 _ (List.getElem_mem hk)))
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ h, hw => by
      exact .consAdt he₀ he₁ hd hlenα hlenτ hc hn hτf hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD ((Value.WellFormed.cons_iff.mp (he₀ ▸ hw)).2.2 _ (List.getElem_mem hk)))
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ h, hw => by
      have hwf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd (he₀ ▸ hw)
      rw [hτf] at hwf
      exact .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hτf hlenυ (fun k hk =>
        (h k hk).toDeepTFAux hD (hwf k hk))
  | .fnPtr he₀ he₁ hlen hs h, hw => by
      have hwb := ((SharedSubtype.fnPtr he₀ he₁ hlen hs h).wellFormed_iff hD).mp hw
      have hwa := Value.WellFormed.fnPtr_iff.mp (he₀ ▸ hw)
      have hwb' := Value.WellFormed.fnPtr_iff.mp (he₁ ▸ hwb)
      exact .fnPtr he₀ he₁ hlen (fun k hk =>
        (hs k hk).toDeepTFAux hD (hwb'.1 _ (List.getElem_mem _))) (h.toDeepTFAux hD hwa.2)
  | .symbolicElim he₀ he₁, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _ => .symbolicSubtype he₀ he₁ (h.toDeepTFAux hD (by simp))
  | .ifThenElse he₀ he₁ h₀ h₁, hw => by
      have hw' := Value.WellFormed.ifThenElse_iff.mp (he₀ ▸ hw)
      exact .ifThenElse he₀ he₁ (h₀.toDeepTFAux hD hw'.2.1) (h₁.toDeepTFAux hD hw'.2.2)

private theorem SharedSubtypeV.toDeepTFAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {q : Variance} {a b : Value} :
    SharedSubtypeV D Δ Γ q a b → a.WellFormed D Δ → b.WellFormed D Δ →
      SharedVDTF D Δ Γ q a b
  | .covariant h, hwa, _ => .covariant (h.toDeepTFAux hD hwa)
  | .contravariant h, _, hwb => .contravariant (h.toDeepTFAux hD hwb)
  | .invariant h h', hwa, hwb => .invariant (h.toDeepTFAux hD hwa) (h'.toDeepTFAux hD hwb)

end

/-- **Completeness of the deep trans-free form.** -/
private theorem DTF.complete {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ Α a b}, a.WellFormed D Δ → Subtype D Δ Γ Α a b → SubtypeDTF D Δ Γ Α a b) ∧
    (∀ {Γ a b}, a.WellFormed D Δ → SharedSubtype D Δ Γ a b → SharedDTF D Δ Γ a b) :=
  ⟨fun hw h => h.toDeepTFAux hD hw, fun hw h => h.toDeepTFAux hD hw⟩

/-- `DTF.complete` for regular subtyping. -/
theorem Subtype.toDeepTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a b : Value} (hw : a.WellFormed D Δ) (h : Subtype D Δ Γ Α a b) :
    SubtypeDTF D Δ Γ Α a b :=
  (DTF.complete hD).1 hw h

/-- `DTF.complete` for shared subtyping. -/
private theorem SharedSubtype.toDeepTF {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (hw : a.WellFormed D Δ) (h : SharedSubtype D Δ Γ a b) :
    SharedDTF D Δ Γ a b :=
  (DTF.complete hD).2 hw h

end BorrowCheck.BC

end
