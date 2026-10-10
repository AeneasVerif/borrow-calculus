/-
  BorrowCheck.BC.Proofs.DeepTF.CutPrelude — the composition packages and ADT
  helpers of the deep cut elimination (`DeepTF/Cut.lean`).

  * `SubtypeDTFH.toSharedH`: a regular certificate is a shared certificate of
    the same height (the deep, height-preserving `Subtype.toShared`);
  * `DTFHComposable n`: every regular and every shared certificate of height `n`
    composes, on either side, with any partner;
  * the variance-indexed composition packages (`SubtypeVDTF.Comp`,
    `SharedVDTF.Comp`) obtained from strictly smaller heights, the headers they
    build (`SubstHdrD.of_smaller`, `SubstHdrD.of_smallerS`) and the composition
    of a whole ADT comparison with an arbitrary partner
    (`SubtypeDTF.adt_comp_of_smaller`, `SharedDTF.adt_comp_of_smaller`), which
    walks the partner with `substDeclTrans` at the header template.
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.SubstDeclTrans

@[expose] public section

namespace BorrowCheck.BC

/-! ### Regular to shared, preserving heights -/

mutual

private theorem SubtypeDTFH.toSharedH {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} :
    SubtypeDTFH D Δ n Γ Α v₀ v₁ → v₀.WellFormed D Δ → v₁.WellFormed D Δ →
      SharedDTFH D Δ n Γ v₀ v₁
  | .refl he, _, _ => .refl he
  | .literalValue he₀ he₁, _, _ => .literalValue he₀ he₁
  | .symbolicElim he₀ he₁, _, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _, _ =>
      .symbolicSubtype he₀ he₁ (h.toSharedH hD (by simp) (by simp))
  | .ifThenElse he₀ he₁ h₀ h₁, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.ifThenElse_iff] at hw₀ hw₁
      exact .ifThenElse rfl rfl (h₀.toSharedH hD hw₀.2.1 hw₁.2.1) (h₁.toSharedH hD hw₀.2.2 hw₁.2.2)
  | .symbolicLeft he h, _, hw₁ => .symbolicLeft he (h.toSharedH hD (by simp) hw₁)
  | .mutBorrow he₀ he₁ hl hp hc, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.mutBorrow_iff] at hw₀ hw₁
      exact .mutBorrow rfl rfl hl (hp.toSharedH hD hw₁.2.1 hw₀.2.1) (hc.toSharedH hD hw₀.2.2 hw₁.2.2)
  | .shrBorrow he₀ he₁ hl h, _, _ => .shrBorrow he₀ he₁ hl h
  | .mutLoan he₀ he₁ hl h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.mutLoan_iff] at hw₀ hw₁
      exact .mutLoan rfl rfl hl (h.toSharedH hD hw₀ hw₁)
  | .shrLoan he₀ he₁ _ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.shrLoan_iff] at hw₀ hw₁
      exact .shrLoan rfl rfl (h.toSharedH hD hw₀ hw₁)
  | .resLoan he₀ he₁ hα hβ hp hc hf, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.resLoan_iff] at hw₀ hw₁
      exact .resLoan rfl rfl hα hβ (hp.erase.toSubtype.toCompat hD hw₁.2.2.1).symm
        (hc.toSharedH hD hw₀.2.2.2.1 hw₁.2.2.2.1) (hf.toSharedH hD hw₀.2.2.2.2 hw₁.2.2.2.2)
  | .resBorrow he₀ he₁ hα hβ hp hf, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.resBorrow_iff] at hw₀ hw₁
      exact .resBorrow rfl rfl hα hβ (hp.toSharedH hD hw₀.2.1 hw₁.2.1)
        (hf.toSharedH hD hw₁.2.2 hw₀.2.2)
  | .resLoanLeft he hpc hcf _ _ _ h, hw₀, hw₁ => by
      subst he
      exact .resLoanLeft rfl hpc hcf (h.toSharedH hD
        (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw₀).2.2.2.2) hw₁)
  | .resBorrowLeft he hd h, hw₀, hw₁ => by
      subst he
      have hr := Value.WellFormed.resBorrow_iff.mp hw₀
      exact .resBorrowLeft rfl hd (h.toSharedH hD
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) hw₁)
  | .resLoanRight he hd hpc hcf h, hw₀, hw₁ => by
      subst he
      exact .resLoanRightF rfl hd hpc hcf (h.toSharedH hD hw₀
        (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw₁).2.2.2.2))
  | .resBorrowRight he h, hw₀, hw₁ => by
      subst he
      have hr := Value.WellFormed.resBorrow_iff.mp hw₁
      exact .resBorrowRightF rfl (h.toSharedH hD hw₀
        (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  | .shrLoanSubsumed he₀ he₁ _ _ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (h.toSharedH hD (Value.WellFormed.shrLoan_iff.mp hw₀) hw₁)
  | .box he₀ he₁ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.box_iff] at hw₀ hw₁
      exact .box rfl rfl (h.toSharedH hD hw₀ hw₁)
  | .tuple he₀ he₁ hlen h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.tuple_iff] at hw₀ hw₁
      exact .tuple rfl rfl hlen (fun i hi =>
        (h i hi).toSharedH hD (hw₀ _ (List.getElem_mem hi)) (hw₁ _ (List.getElem_mem (by omega))))
  | .bot he₀ he₁ _ hc, _, _ => .bot he₀ he₁ hc.symm
  | .mutLoanDeadLeft he₀ he₁ hd h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hd (h.toSharedH hD (Value.WellFormed.mutLoan_iff.mp hw₀) hw₁)
  | .shrLoanDeadLeft he₀ he₁ _ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (h.toSharedH hD (Value.WellFormed.shrLoan_iff.mp hw₀) hw₁)
  | .mutLoanRight he₀ he₁ h _, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (h.toSharedH hD hw₀ (Value.WellFormed.mutLoan_iff.mp hw₁))
  | .mutLoanSame he₀ he₁ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl ((h.toSharedH hD hw₀ (Value.WellFormed.mutLoan_iff.mp hw₁)).transport
        (Nat.le_refl _) (Ctx.Le.kill_self _ _))
  | .shrLoanRight he₀ he₁ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (h.toSharedH hD hw₀ (Value.WellFormed.shrLoan_iff.mp hw₁))
  | .adt he₀ he₁ hd hlenα hα hlenτ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.adt_iff] at hw₀ hw₁
      exact .adt rfl rfl hd hlenα hα hlenτ (fun j hj _ => h j hj)
        (fun j hj _ => (h j hj).toSharedH hD (hw₀.2 _ (List.getElem_mem hj))
          (hw₁.2 _ (List.getElem_mem (by omega))))
  | .cons he₀ he₁ hlenτ hc hlenυ h, hw₀, hw₁ => by
      subst he₀; subst he₁
      rw [Value.WellFormed.cons_iff] at hw₀ hw₁
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => (h k hk).toSharedH hD
        (hw₀.2.2 _ (List.getElem_mem hk)) (hw₁.2.2 _ (List.getElem_mem (by omega))))
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hn hf hlenυ h, hw₀, hw₁ => by
      subst he₀; subst he₁; subst hf
      rw [Value.WellFormed.cons_iff] at hw₀
      exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ (fun k hk => (h k hk).toSharedH hD
        (hw₀.2.2 _ (List.getElem_mem hk)) (TypeDecl.fieldTypes_wellFormed hD hd hw₁ k (by omega)))
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hf hlenυ h, hw₀, hw₁ => by
      subst he₀; subst he₁; subst hf
      rw [Value.WellFormed.cons_iff] at hw₁
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ (fun k hk => (h k hk).toSharedH hD
        (TypeDecl.fieldTypes_wellFormed hD hd hw₀ k hk) (hw₁.2.2 _ (List.getElem_mem (by omega))))
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc h, hw₀, hw₁ => by
      subst he₀; subst he₁
      exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc (fun k hk => (h k hk).toSharedH hD
        (TypeDecl.fieldTypes_wellFormed hD hd hw₀ k hk)
        (TypeDecl.fieldTypes_wellFormed hD hd hw₁ k (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)))
  | .fnPtr he₀ he₁ hlen hs h, _, _ => .fnPtr he₀ he₁ hlen hs h

private theorem SubtypeVDTFH.toSharedH {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {Γ : LftCtx} {q : Variance} {τ τ' : Value} :
    SubtypeVDTFH D Δ n Γ q τ τ' → τ.WellFormed D Δ → τ'.WellFormed D Δ →
      SharedVDTFH D Δ n Γ q τ τ'
  | .covariant h, h₀, h₁ => .covariant (h.toSharedH hD h₀ h₁)
  | .contravariant h, h₀, h₁ => .contravariant (h.toSharedH hD h₁ h₀)
  | .invariant h h', h₀, h₁ => .invariant (h.toSharedH hD h₀ h₁) (h'.toSharedH hD h₁ h₀)

end

/-! ### Composition packages -/

/-- Every regular and every shared certificate of height `n` composes, on
    either side, with any partner. -/
def DTFHComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  (∀ {Γ : LftCtx} {Α : LftSet} {a b : Value},
    SubtypeDTFH D Δ n Γ Α a b →
    (a.WellFormed D Δ → ∀ {c : Value},
      SubtypeDTF D Δ Γ Α b c → SubtypeDTF D Δ Γ Α a c) ∧
    (b.WellFormed D Δ → ∀ {c : Value},
      SubtypeDTF D Δ Γ Α c a → SubtypeDTF D Δ Γ Α c b)) ∧
  (∀ {Γ : LftCtx} {a b : Value},
    SharedDTFH D Δ n Γ a b →
    (a.WellFormed D Δ → ∀ {c : Value},
      SharedDTF D Δ Γ b c → SharedDTF D Δ Γ a c) ∧
    (b.WellFormed D Δ → ∀ {c : Value},
      SharedDTF D Δ Γ c a → SharedDTF D Δ Γ c b))

/-- The composition package for a variance-indexed deep shared premise. -/
def SharedVDTF.Comp (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (q : Variance)
    (a b : Value) : Prop :=
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' b z → SharedDTF D Δ Γ' a z) ∧
  (Variance.covariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' w a → SharedDTF D Δ Γ' w b) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {z : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' a z → SharedDTF D Δ Γ' b z) ∧
  (Variance.contravariant ≤ q → ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' w b → SharedDTF D Δ Γ' w a)

private theorem SubtypeVDTFH.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SubtypeVDTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hbz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hbz
    · intro hq Γ' Α w hΓ hwa'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hwa'
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq Γ' Α z hΓ haz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb haz
    · intro hq Γ' Α w hΓ hwb'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hbz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hbz
    · intro hq Γ' Α w hΓ hwa'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hwa'
    · intro hq Γ' Α z hΓ haz
      exact ((ih _ (by omega)).1 (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb haz
    · intro hq Γ' Α w hΓ hwb'
      exact ((ih _ (by omega)).1 (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hwb'

private theorem SharedVDTFH.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SharedVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedVDTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z hΓ hbz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwa hbz
    · intro hq Γ' w hΓ hwa'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwb hwa'
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
    · intro hq
      exact False.elim (Variance.contravariant_not_le_covariant hq)
  | contravariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq
      exact False.elim (Variance.covariant_not_le_contravariant hq)
    · intro hq Γ' z hΓ haz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwb haz
    · intro hq Γ' w hΓ hwb'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwa hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z hΓ hbz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwa hbz
    · intro hq Γ' w hΓ hwa'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwb hwa'
    · intro hq Γ' z hΓ haz
      exact ((ih _ (by omega)).2 (h'.transport (Nat.le_refl _) hΓ)).1 hwb haz
    · intro hq Γ' w hΓ hwb'
      exact ((ih _ (by omega)).2 (h'.transport (Nat.le_refl _) hΓ)).2 hwa hwb'

/-- A regular premise of smaller height gives the shared composition package. -/
private theorem SubtypeVDTFH.scomp_of_smaller {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ) :
    SharedVDTF.Comp D Δ Γ q a b :=
  (h.toSharedH hD hwa hwb).comp_of_smaller ih hk hwa hwb

theorem SubtypeVDTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVDTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormed D Δ) : Compat D a b := by
  cases h with
  | covariant h => exact h.toCompat hD hw
  | contravariant h => exact (h.toCompat_target hD hw).symm
  | invariant h h' => exact h.toCompat hD hw

private theorem SubtypeDTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstWfOk D T_d Δ τs τs' := by
  have hsub : Subtype D Δ Γ ∅ (.adt T αs τs) (.adt T αs' τs') :=
    .adt rfl rfl hd hlenα hα hlenτ (fun j hj => (ht j hj).toSubtypeV)
  have hw' := (hsub.wellFormed_iff hD).mp hw
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  obtain ⟨⟨T₁, hd₁, _, hn₁⟩, hb⟩ := Value.WellFormed.adt_iff.mp hw'
  obtain rfl := hd.unique hd₁
  exact ⟨hD, hn₀, hn₁, ha, hb, SubtypeVDTF.map_shape hlenτ ht⟩

theorem SubtypeDTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length) :
    SubtypeDTF D Δ Γ Α (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeDTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (SubtypeDTF.adt_args_wf hD hd hw hlenα hα hlenτ ht)
    hlenα hα hlenτ ht k hk).of_empty_alpha

private theorem SubstHdrD.of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' (fun _ => true) := by
  have ht : ∀ j (hj : j < τs.length),
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := SubtypeDTF.adt_args_wf hD hd hw hlenα hα hlenτ ht
  have hc : ∀ j (hj : j < τs.length),
      SubtypeVDTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).comp_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have hs : ∀ j (hj : j < τs.length),
      SharedVDTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).scomp_of_smaller hD ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  exact SubstHdrD.ofPositional (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1
    hok hlenα hα hlenτ
    (fun j hj _ => (hc j hj).2.1) (fun j hj _ => (hc j hj).2.2.2)
    (fun j hj _ => (hc j hj).1) (fun j hj _ => (hc j hj).2.2.1)
    (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2.2)
    (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.2.1)

theorem SubtypeDTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubtypeVDTF.Comp D Δ Γ .covariant (.adt T αs τs) (.adt T αs' τs') := by
  have hdr := SubstHdrD.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hf := WfDeclTyG.ofTrue (TypeDecl.headerTemplate_wf hd)
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hz
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hw'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)


/-! ### Shared ADT helpers -/

theorem SharedVDTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SharedVDTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormed D Δ) : Compat D a b := by
  cases h with
  | covariant h => exact h.toShared.toCompat hD hw
  | contravariant h => exact (h.toShared.toCompat_target hD hw).symm
  | invariant h _ => exact h.toShared.toCompat hD hw

/-- The two families of premises of `SharedSubtype-Adt` relate well-formed
    argument lists of the declared arity. -/
private theorem SharedDTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstWfOk D T_d Δ τs τs' := by
  have hsub : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T αs' τs') :=
    .adt rfl rfl hd hlenα hα hlenτ (fun j hj hc => (hτc j hj hc).toSubtypeV)
      (fun j hj hc => (hτ j hj hc).toSharedV)
  have hw' := (hsub.wellFormed_iff hD).mp hw
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  obtain ⟨⟨T₁, hd₁, _, hn₁⟩, hb⟩ := Value.WellFormed.adt_iff.mp hw'
  obtain rfl := hd.unique hd₁
  refine ⟨hD, hn₀, hn₁, ha, hb, ?_⟩
  refine List.ext_getElem (by simp [hlenτ]) (fun j h₀ _ => ?_)
  simp only [List.length_map] at h₀
  simp only [List.getElem_map]
  cases hc : T_d.callableClause j with
  | true => exact (hτc j h₀ hc).toSubtypeV.toShape
  | false => exact (hτ j h₀ hc).toSharedV.toShape

theorem SharedDTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length) :
    SharedDTF D Δ Γ (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  TypeDecl.fieldTypes_sharedDTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd) (hD.fnVars_callable hd)
    (SharedDTF.adt_args_wf hD hd hw hlenα hα hlenτ hτc hτ) hlenα hα hlenτ hτc hτ k hk

/-- The shared header built from the premises of `SharedSubtype-Adt` at a
    smaller height. -/
private theorem SubstHdrD.of_smallerS {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' T_d.callableClause := by
  have hok := SharedDTF.adt_args_wf hD hd hw hlenα hα hlenτ
    (fun j hj hc => (hτc j hj hc).erase) (fun j hj hc => (hτ j hj hc).erase)
  have hc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj hcl => (hτc j hj hcl).comp_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have hs : ∀ j (hj : j < τs.length),
      SharedVDTF.Comp D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] := by
    intro j hj
    cases hcl : T_d.callableClause j with
    | true =>
        exact (hτc j hj hcl).scomp_of_smaller hD ih hk
          (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
    | false =>
        exact (hτ j hj hcl).comp_of_smaller ih hk
          (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  exact SubstHdrD.ofPositional (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1
    hok hlenα hα hlenτ
    (fun j hj hcl => (hc j hj hcl).2.1) (fun j hj hcl => (hc j hj hcl).2.2.2)
    (fun j hj hcl => (hc j hj hcl).1) (fun j hj hcl => (hc j hj hcl).2.2.1)
    (fun j hj => (hs j hj).2.1) (fun j hj => (hs j hj).2.2.2)
    (fun j hj => (hs j hj).1) (fun j hj => (hs j hj).2.2.1)

/-- The type variables used inside a function pointer in the header template
    are those of the parameters marked as callable. -/
private theorem TypeDecl.headerTemplate_fnVars {D : DeclCtx} {T : String} {T_d : TypeDecl}
    (hd : D.HasTypeDecl T T_d) (hndτ : (T_d.typeVars.map TyVarBinder.name).Nodup) :
    ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name ∈ (T_d.headerTemplate T).fnVars D →
        T_d.callableClause j = true := by
  intro j hj hm
  unfold DeclCtx.HasTypeDecl at hd
  simp only [TypeDecl.headerTemplate, Value.fnVars, hd, Option.map_some,
    Option.getD_some] at hm
  obtain ⟨k, hk, hk'⟩ := Values.mem_fnVarsAdt hm
  simp only [List.length_map] at hk
  simp only [List.getElem_map] at hk'
  rcases hk' with ⟨hc, hx⟩ | ⟨_, hx⟩
  · simp only [Value.tyvars, Finset.mem_singleton] at hx
    have hjk : j = k := (List.Nodup.getElem_inj_iff hndτ
      (i := j) (j := k) (hi := by simpa using hj) (hj := by simpa using hk)).mp
        (by simpa only [List.getElem_map] using hx)
    subst hjk
    exact hc
  · simp [Value.fnVars] at hx

theorem SharedDTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SharedVDTF.Comp D Δ Γ .covariant (.adt T αs τs) (.adt T αs' τs') := by
  have hdr := SubstHdrD.of_smallerS hD ih hk hd hw hlenα hα hlenτ hτc hτ
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormed.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hf : WfDeclTyS D T_d.callableClause .covariant T_d (T_d.headerTemplate T) :=
    ⟨(TypeDecl.headerTemplate_wf hd).shared_mono,
      TypeDecl.headerTemplate_fnVars hd (hD.consistent hd).2.2.2.2.1⟩
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' z hΓ hz
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
    simpa only [he₀] using ht
  · intro hq Γ' w hΓ hw'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)

end BorrowCheck.BC

end
