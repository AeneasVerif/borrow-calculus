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

/-- An index-wise `well_formed` premise gives membership-wise `well_formed`. -/
theorem Values.wellFormed_of_getElem {D : DeclCtx} {Δ : TyVarCtx} {τs : List Value}
    (h : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) : ∀ v ∈ τs, v.WellFormed D Δ := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact h j hj

/-! ### Regular to shared, preserving heights -/

mutual

private theorem SubtypeDTFH.toSharedH {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (hder : SubtypeDTFH D Δ n Γ Α v₀ v₁) (hwf₀ : v₀.WellFormedL D Δ) (hwf₁ : v₁.WellFormedL D Δ)
    (hcl₀ : v₀.Closed := by lcv_close) (hcl₁ : v₁.Closed := by lcv_close) :
    SharedDTFH D Δ n Γ v₀ v₁ :=
  match hder, hwf₀, hwf₁, hcl₀, hcl₁ with
  | .refl he, _, _, _, _ => .refl he
  | .literalValue he₀ he₁, _, _, _, _ => .literalValue he₀ he₁
  | .symbolicElim he₀ he₁, _, _, _, _ => .symbolicElim he₀ he₁
  | .symbolicSubtype he₀ he₁ h, _, _, _, _ =>
      .symbolicSubtype he₀ he₁ (h.toSharedH hD (by simp) (by simp))
  | .ifThenElse he₀ he₁ h₀ h₁, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
      exact .ifThenElse rfl rfl (h₀.toSharedH hD hw₀.2.1 hw₁.2.1) (h₁.toSharedH hD hw₀.2.2 hw₁.2.2)
  | .symbolicLeft he h, _, hw₁, _, _ => .symbolicLeft he (h.toSharedH hD (by simp) hw₁)
  | .mutBorrow he₀ he₁ hl hp hc hwN, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
      exact .mutBorrow rfl rfl hl (hp.toSharedH hD hw₁.2.1 hw₀.2.1) (hc.toSharedH hD hw₀.2.2 hw₁.2.2)
        hwN
  | .shrBorrow he₀ he₁ hl h, _, _, _, _ => .shrBorrow he₀ he₁ hl h
  | .mutLoan he₀ he₁ hl h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
      exact .mutLoan rfl rfl hl (h.toSharedH hD hw₀ hw₁)
  | .shrLoan he₀ he₁ _ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
      exact .shrLoan rfl rfl (h.toSharedH hD hw₀ hw₁)
  | .resLoan he₀ he₁ hα hβ hp hc hf hwN, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.resLoan_iff] at hw₀ hw₁
      exact .resLoan rfl rfl hα hβ (hp.erase.toSubtype.toCompatRec hD hw₁.2.2.1).symm
        (hc.toSharedH hD hw₀.2.2.2.1 hw₁.2.2.2.1) (hf.toSharedH hD hw₀.2.2.2.2 hw₁.2.2.2.2)
        hwN
  | .resBorrow he₀ he₁ hα hβ hp hf hwN, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
      exact .resBorrow rfl rfl hα hβ (hp.toSharedH hD hw₀.2.1 hw₁.2.1)
        (hf.toSharedH hD hw₁.2.2 hw₀.2.2)
        hwN
  | .resLoanLeft he hpc hcf _ _ _ h hwN, hw₀, hw₁, _, _ => by
      subst he
      exact .resLoanLeft rfl hpc hcf (h.toSharedH hD
        (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₀).2.2.2.2) hw₁)
        (.inr ⟨_, Compat.refl rfl, hwN⟩)
  | .resBorrowLeft he hd h, hw₀, hw₁, _, _ => by
      subst he
      have hr := Value.WellFormedL.resBorrow_iff.mp hw₀
      exact .resBorrowLeft rfl hd (h.toSharedH hD
        (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) hw₁)
  | .resLoanRight he hd hpc hcf h hwN₁ hwN₂, hw₀, hw₁, _, _ => by
      subst he
      exact .resLoanRightF rfl hd hpc hcf (h.toSharedH hD hw₀
        (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₁).2.2.2.2))
        hwN₁ hwN₂
  | .resBorrowRight he h _, hw₀, hw₁, _, _ => by
      subst he
      have hr := Value.WellFormedL.resBorrow_iff.mp hw₁
      exact .resBorrowRightF rfl (h.toSharedH hD hw₀
        (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  | .shrLoanSubsumed he₀ he₁ _ _ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (h.toSharedH hD (Value.WellFormedL.shrLoan_iff.mp hw₀) hw₁)
  | .box he₀ he₁ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.box_iff] at hw₀ hw₁
      exact .box rfl rfl (h.toSharedH hD hw₀ hw₁)
  | .tuple he₀ he₁ hlen h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.tuple_iff] at hw₀ hw₁
      exact .tuple rfl rfl hlen (fun i hi =>
        (h i hi).toSharedH hD (hw₀ _ (List.getElem_mem hi)) (hw₁ _ (List.getElem_mem (by omega))))
  | .bot he₀ he₁ _ hc hwN, _, _, _, _ => .bot he₀ he₁ hc.symm
      hwN
  | .mutLoanDeadLeft he₀ he₁ hd h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .mutLoanDeadLeft rfl rfl hd (h.toSharedH hD (Value.WellFormedL.mutLoan_iff.mp hw₀) hw₁)
  | .shrLoanDeadLeft he₀ he₁ _ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .shrLoanLeft rfl rfl (h.toSharedH hD (Value.WellFormedL.shrLoan_iff.mp hw₀) hw₁)
  | .mutLoanRight he₀ he₁ h _, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl (h.toSharedH hD hw₀ (Value.WellFormedL.mutLoan_iff.mp hw₁))
  | .mutLoanSame he₀ he₁ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .mutLoanRight rfl rfl ((h.toSharedH hD hw₀ (Value.WellFormedL.mutLoan_iff.mp hw₁)).transport
        (Nat.le_refl _) (Ctx.Le.kill_self _ _))
  | .shrLoanRight he₀ he₁ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .shrLoanRight rfl rfl (h.toSharedH hD hw₀ (Value.WellFormedL.shrLoan_iff.mp hw₁))
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hwN' hwN, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.adt_iff] at hw₀ hw₁
      exact .adt rfl rfl hd hlenα hα hlenτ
        (fun j hj => (h j hj).toSharedH hD (hw₀.2 _ (List.getElem_mem hj))
          (hw₁.2 _ (List.getElem_mem (by omega)))) hcall
        hwN'
        hwN
  | .cons he₀ he₁ hlenτ hc hlenυ h hwN', hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      rw [Value.WellFormedL.cons_iff] at hw₀ hw₁
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => (h k hk).toSharedH hD
        (hw₀.2.2 _ (List.getElem_mem hk)) (hw₁.2.2 _ (List.getElem_mem (by omega))))
        hwN'
  | .consAdt he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hf hlenυ h, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁; subst hf
      rw [Value.WellFormedL.cons_iff] at hw₀
      exact .consAdt rfl rfl hd hlenα hlenτ hc hcs hwf hn rfl hlenυ (fun k hk => (h k hk).toSharedH hD
        (hw₀.2.2 _ (List.getElem_mem hk)) (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  | .adtStruct he₀ he₁ hd hlenα hone hlenτ hc hf hlenυ h hcN hwN hwN', hw₀, hw₁, _, _ => by
      subst he₀; subst he₁; subst hf
      rw [Value.WellFormedL.cons_iff] at hw₁
      exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ (fun k hk => (h k hk).toSharedH hD
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk) (hw₁.2.2 _ (List.getElem_mem (by omega))))
        hcN
        hwN
        hwN'
  | .adtStructAdt he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf h hcN hwN, hw₀, hw₁, _, _ => by
      subst he₀; subst he₁
      exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc hcs hwf (fun k hk => (h k hk).toSharedH hD
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)))
        hcN
        hwN
  | .fnPtr he₀ he₁ hcs hcs' hlen L hc hs h hwN, hw₀, hw₁, hc₀, hc₁ => by
      subst he₀; subst he₁
      refine .fnPtr rfl rfl hcs hcs' hlen L hc (fun γ hγ βs hfr k hk => ?_) (fun γ hγ βs hfr => ?_)
        hwN
      · obtain ⟨h₀, -⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₀ hw₀ hfr.1
        obtain ⟨h₁, -⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₁ hw₁ hfr.1
        exact (hs γ hγ βs hfr k hk).toSharedH hD (h₁ _ (List.getElem_mem _)).2
          (h₀ _ (List.getElem_mem hk)).2 (h₁ _ (List.getElem_mem _)).1
          (h₀ _ (List.getElem_mem hk)).1
      · obtain ⟨-, h₀⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₀ hw₀ hfr.1
        obtain ⟨-, h₁⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₁ hw₁ hfr.1
        exact (h γ hγ βs hfr).toSharedH hD h₀.2 h₁.2 h₀.1 h₁.1

private theorem SubtypeVDTFH.toSharedH {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {Γ : LftCtx} {q : Variance} {τ τ' : Value}
    (hder : SubtypeVDTFH D Δ n Γ q τ τ') (hwf₀ : τ.WellFormedL D Δ) (hwf₁ : τ'.WellFormedL D Δ)
    (hcl₀ : τ.Closed := by lcv_close) (hcl₁ : τ'.Closed := by lcv_close) :
    SharedVDTFH D Δ n Γ q τ τ' :=
  match hder, hwf₀, hwf₁, hcl₀, hcl₁ with
  | .covariant h, h₀, h₁, _, _ => .covariant (h.toSharedH hD h₀ h₁)
  | .contravariant h, h₀, h₁, _, _ => .contravariant (h.toSharedH hD h₁ h₀)
  | .invariant h h', h₀, h₁, _, _ => .invariant (h.toSharedH hD h₀ h₁) (h'.toSharedH hD h₁ h₀)

end

/-! ### Composition packages -/

/-- Every regular and every shared certificate of height `n` composes, on
    either side, with any partner. -/
def DTFHComposable (D : DeclCtx) (Δ : TyVarCtx) (n : Nat) : Prop :=
  (∀ {Γ : LftCtx} {Α : LftSet} {a b : Value},
    SubtypeDTFH D Δ n Γ Α a b →
    (a.WellFormedL D Δ → ∀ {c : Value}, a.Closed → c.Closed →
      SubtypeDTF D Δ Γ Α b c → SubtypeDTF D Δ Γ Α a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Value}, c.Closed → b.Closed →
      SubtypeDTF D Δ Γ Α c a → SubtypeDTF D Δ Γ Α c b)) ∧
  (∀ {Γ : LftCtx} {a b : Value},
    SharedDTFH D Δ n Γ a b →
    (a.WellFormedL D Δ → ∀ {c : Value}, a.Closed → c.Closed →
      SharedDTF D Δ Γ b c → SharedDTF D Δ Γ a c) ∧
    (b.WellFormedL D Δ → ∀ {c : Value}, c.Closed → b.Closed →
      SharedDTF D Δ Γ c a → SharedDTF D Δ Γ c b))

private theorem SubtypeVDTFH.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SubtypeVDTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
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
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z hΓ hla hlz hbz
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w hΓ hlw hlb hwa'
      exact ((ih _ (by omega)).1 (h.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z hΓ hlb hlz haz
      exact ((ih _ (by omega)).1 (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w hΓ hlw hla hwb'
      exact ((ih _ (by omega)).1 (h'.transport (Nat.le_refl _) hΓ AlphaRetarget.empty)).2 hwa hlw hla hwb'

private theorem SharedVDTFH.comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SharedVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SharedVDTF.Comp D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z hΓ hla hlz hbz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwa hla hlz hbz
    · intro hq Γ' w hΓ hlw hlb hwa'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwb hlw hlb hwa'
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
    · intro hq Γ' z hΓ hlb hlz haz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwb hlb hlz haz
    · intro hq Γ' w hΓ hlw hla hwb'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z hΓ hla hlz hbz
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).1 hwa hla hlz hbz
    · intro hq Γ' w hΓ hlw hlb hwa'
      exact ((ih _ (by omega)).2 (h.transport (Nat.le_refl _) hΓ)).2 hwb hlw hlb hwa'
    · intro hq Γ' z hΓ hlb hlz haz
      exact ((ih _ (by omega)).2 (h'.transport (Nat.le_refl _) hΓ)).1 hwb hlb hlz haz
    · intro hq Γ' w hΓ hlw hla hwb'
      exact ((ih _ (by omega)).2 (h'.transport (Nat.le_refl _) hΓ)).2 hwa hlw hla hwb'

/-- A regular premise of smaller height gives the shared composition package. -/
private theorem SubtypeVDTFH.scomp_of_smaller {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) (hca : a.Closed := by lcv_close)
    (hcb : b.Closed := by lcv_close) :
    SharedVDTF.Comp D Δ Γ q a b :=
  (h.toSharedH hD hwa hwb).comp_of_smaller ih hk hwa hwb

private theorem SubtypeVDTFH.compX_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SubtypeVDTF.CompX D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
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
    · intro hq Γ' Α z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' Α z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwa hla hlz hbz
    · intro hq Γ' Α w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)).1 ((h.transportX hΓ hA.1 hA.2.1 hA.2.2 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwb hlw hlb hwa'
    · intro hq Γ' Α z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)).1 ((h'.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).1 hwb hlb hlz haz
    · intro hq Γ' Α w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)).1 ((h'.transportX hΓ hA.1 hA.2.2 hA.2.1 LftSet.lifetimes_empty).retarget AlphaRetarget.empty)).2 hwa hlw hla hwb'

private theorem SharedVDTFH.compX_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SharedVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) :
    SharedVDTF.CompX D Δ Γ q a b := by
  cases h with
  | covariant h =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).1 hwa hla hlz hbz
    · intro hq Γ' w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).2 hwb hlw hlb hwa'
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
    · intro hq Γ' z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.2 hA.2.1)).1 hwb hlb hlz haz
    · intro hq Γ' w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.2 hA.2.1)).2 hwa hlw hla hwb'
  | invariant h h' =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hq Γ' z Z hΓ hA hla hlz hbz
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).1 hwa hla hlz hbz
    · intro hq Γ' w Z hΓ hA hlw hlb hwa'
      exact ((ih _ (by omega)).2 (h.transportX hΓ hA.1 hA.2.1 hA.2.2)).2 hwb hlw hlb hwa'
    · intro hq Γ' z Z hΓ hA hlb hlz haz
      exact ((ih _ (by omega)).2 (h'.transportX hΓ hA.1 hA.2.2 hA.2.1)).1 hwb hlb hlz haz
    · intro hq Γ' w Z hΓ hA hlw hla hwb'
      exact ((ih _ (by omega)).2 (h'.transportX hΓ hA.1 hA.2.2 hA.2.1)).2 hwa hlw hla hwb'

/-- A regular premise of smaller height gives the shared composition package, in
    weakenings except on avoided lifetimes. -/
private theorem SubtypeVDTFH.scompX_of_smaller {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n k : Nat} (ih : ∀ m < n, DTFHComposable D Δ m)
    {Γ : LftCtx} {q : Variance} {a b : Value}
    (h : SubtypeVDTFH D Δ k Γ q a b) (hk : k < n)
    (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ) (hca : a.Closed := by lcv_close)
    (hcb : b.Closed := by lcv_close) :
    SharedVDTF.CompX D Δ Γ q a b :=
  (h.toSharedH hD hwa hwb).compX_of_smaller ih hk hwa hwb

theorem SubtypeVDTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVDTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ) (hc : a.Closed := by lcv_close) :
    Compat D a b := by
  cases h with
  | covariant h => exact h.toCompat hD hw
  | contravariant h => exact (h.toCompat_target hD hw).symm
  | invariant h h' => exact h.toCompat hD hw

private theorem SubtypeDTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstWfOk D T_d Δ τs τs' := by
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hcτ : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp hc.2
  have hcτ' : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    have hcj := hcτ _ (List.getElem_mem hj0)
    have hs := (ht j hj0).toSubtypeV
    generalize T_d.tyVarVariance j = p at hs
    cases hs with
    | covariant h => exact (h.closed_iff hD).mp hcj
    | contravariant h => exact (h.closed_iff hD).mpr hcj
    | invariant h _ => exact (h.closed_iff hD).mp hcj
  have hb : ∀ v ∈ τs', v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    exact (((ht j hj0).toSubtypeV).wellFormedL_iff hD (hcτ _ (List.getElem_mem hj0))).mp
      (ha _ (List.getElem_mem hj0))
  have hn₁ : T_d.typeVars.length = τs'.length := by omega
  have hcl : (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed := ⟨hcτ, hcτ'⟩
  exact ⟨hD, hn₀, hn₁, ha, hb, SubtypeVDTF.map_shape hlenτ ht, hcl.1, hcl.2⟩

theorem SubtypeDTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (ht : ∀ j (hj : j < τs.length), SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubtypeDTF D Δ Γ Α (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  (TypeDecl.fieldTypes_subtypeDTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd)
    (SubtypeDTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall)
    hlenα hα hlenτ ht hcall hwτ hwτ' k hk).of_empty_alpha

private theorem SubstHdrD.of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' (fun _ => true) := by
  have ht : ∀ j (hj : j < τs.length),
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).erase
  have hok := SubtypeDTF.adt_args_wf hD hd hw hlenα hα hlenτ ht hcall
  have hc : ∀ j (hj : j < τs.length),
      SubtypeVDTF.CompX D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).compX_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  have hs : ∀ j (hj : j < τs.length),
      SharedVDTF.CompX D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).scompX_of_smaller hD ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  exact SubstHdrD.ofPositional (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1
    hok hlenα hα hlenτ hcall hwτ hwτ' (fun j hj _ => ht j hj)
    (fun j hj => ((hτ j hj).toSharedH hD (hok.args _ (List.getElem_mem hj))
      (hok.args' _ (List.getElem_mem (by omega)))).erase)
    (fun j hj _ => (hc j hj).2.1) (fun j hj _ => (hc j hj).2.2.2)
    (fun j hj _ => (hc j hj).1) (fun j hj _ => (hc j hj).2.2.1)
    hs

theorem SubtypeDTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SubtypeVDTF.Comp D Δ Γ .covariant (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  simp only [List.length_map] at hnα
  have hf := WfDeclTyG.ofTrue (TypeDecl.headerTemplate_wf hd)
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' Α z hΓ hla hlz hz
    have hdr := SubstHdrD.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
      (by rw [he₀]; exact hla) hlz
    simpa only [he₀] using ht
  · intro hq Γ' Α w hΓ hlw hlb hw'
    have hdr := SubstHdrD.of_smaller hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm hlw
      (by rw [he₁]; exact hlb)
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)


/-! ### Shared ADT helpers -/

theorem SharedVDTF.compat {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SharedVDTF D Δ Γ p a b)
    (hD : D.WellFormed) (hw : a.WellFormedL D Δ) (hc : a.Closed := by lcv_close) :
    Compat D a b := by
  cases h with
  | covariant h => exact h.toShared.toCompatRec hD hw
  | contravariant h => exact (h.toShared.toCompatRec_target hD hw).symm
  | invariant h _ => exact h.toShared.toCompatRec hD hw

/-- The premises of `SharedSubtype-Adt` relate well-formed argument lists of
    the declared arity. -/
private theorem SharedDTF.adt_args_wf {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstWfOk D T_d Δ τs τs' := by
  obtain ⟨⟨T₀, hd₀, _, hn₀⟩, ha⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  have hcτ : ∀ v ∈ τs, v.Closed := Values.LC_iff.mp hc.2
  have hcτ' : ∀ v ∈ τs', v.Closed := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    have hcj := hcτ _ (List.getElem_mem hj0)
    have hs := (hτ j hj0).toSharedV
    generalize T_d.tyVarVariance j = p at hs
    cases hs with
    | covariant h => exact (h.closed_iff hD).mp hcj
    | contravariant h => exact (h.closed_iff hD).mpr hcj
    | invariant h _ => exact (h.closed_iff hD).mp hcj
  have hb : ∀ v ∈ τs', v.WellFormedL D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have hj0 : j < τs.length := by omega
    exact (((hτ j hj0).toSharedV).wellFormedL_iff hD (hcτ _ (List.getElem_mem hj0))).mp
      (ha _ (List.getElem_mem hj0))
  have hn₁ : T_d.typeVars.length = τs'.length := by omega
  have hcl : (∀ v ∈ τs, v.Closed) ∧ ∀ v ∈ τs', v.Closed := ⟨hcτ, hcτ'⟩
  refine ⟨hD, hn₀, hn₁, ha, hb, ?_, hcl.1, hcl.2⟩
  refine List.ext_getElem (by simp [hlenτ]) (fun j h₀ _ => ?_)
  simp only [List.length_map] at h₀
  simp only [List.getElem_map]
  exact (hτ j h₀).toSharedV.toShape

theorem SharedDTF.adt_fields {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (i k : Nat) (hk : k < (T_d.fieldTypes i αs τs).length)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SharedDTF D Δ Γ (T_d.fieldTypes i αs τs)[k]
      ((T_d.fieldTypes i αs' τs')[k]'(by
        simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) :=
  TypeDecl.fieldTypes_sharedDTF (hD.consistent hd) (hD.wfVarianceCond hd)
    (hD.wellFormedCtors hd)
    (SharedDTF.adt_args_wf hD hd hw hlenα hα hlenτ hτ hcall) hlenα hα hlenτ hτ hcall
    hwτ hwτ' k hk

/-- The shared header built from the premises of `SharedSubtype-Adt` at a
    smaller height. -/
private theorem SubstHdrD.of_smallerS {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hc : (Value.adt T (αs.map LftVar.ofOpt) τs).Closed := by lcv_close) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' (fun _ => false) := by
  have hok := SharedDTF.adt_args_wf hD hd hw hlenα hα hlenτ (fun j hj => (hτ j hj).erase) hcall
  have hs : ∀ j (hj : j < τs.length),
      SharedVDTF.CompX D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j] :=
    fun j hj => (hτ j hj).compX_of_smaller ih hk
      (hok.args _ (List.getElem_mem hj)) (hok.args' _ (List.getElem_mem (by omega)))
  exact SubstHdrD.ofPositional (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1
    hok hlenα hα hlenτ hcall hwτ hwτ' (fun _ _ hG => Bool.noConfusion hG) (fun j hj => (hτ j hj).erase)
    (fun _ _ hG => Bool.noConfusion hG) (fun _ _ hG => Bool.noConfusion hG)
    (fun _ _ hG => Bool.noConfusion hG) (fun _ _ hG => Bool.noConfusion hG)
    hs

theorem SharedDTF.adt_comp_of_smaller {D : DeclCtx} {Δ : TyVarCtx}
    {n k : Nat} (hD : D.WellFormed) (ih : ∀ m < n, DTFHComposable D Δ m)
    (hk : k < n) {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d) (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTFH D Δ k Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hwτ : ∀ v ∈ τs, v.WellFormed D Δ) (hwτ' : ∀ v ∈ τs', v.WellFormed D Δ) :
    SharedVDTF.Comp D Δ Γ .covariant (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨⟨T₀, hd₀, hnα, hnτ⟩, _⟩ := Value.WellFormedL.adt_iff.mp hw
  obtain rfl := hd.unique hd₀
  simp only [List.length_map] at hnα
  have hf : WfDeclTyS D .covariant T_d (T_d.headerTemplate T) :=
    ⟨(TypeDecl.headerTemplate_wf hd).shared_mono⟩
  have he₀ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα.symm hnτ.symm
  have hnα' : αs'.length = T_d.lifetimes.length := by omega
  have hnτ' : τs'.length = T_d.typeVars.length := by omega
  have he₁ := TypeDecl.headerTemplate_subst (T := T)
    (hD.consistent hd).2.2.2.1 (hD.consistent hd).2.2.2.2.1 hnα' hnτ'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hq Γ' z hΓ hla hlz hz
    have hdr := SubstHdrD.of_smallerS hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hz.substDeclTrans hD hdr hΓ hf).2.2.1 Variance.le_refl he₁.symm
      (by rw [he₀]; exact hla) hlz
    simpa only [he₀] using ht
  · intro hq Γ' w hΓ hlw hlb hw'
    have hdr := SubstHdrD.of_smallerS hD ih hk hd hw hlenα hα hlenτ hτ hcall hwτ hwτ'
    have ht := (hw'.substDeclTrans hD hdr hΓ hf).1 Variance.le_refl he₀.symm hlw
      (by rw [he₁]; exact hlb)
    simpa only [he₁] using ht
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)
  · intro hq
    exact False.elim (Variance.contravariant_not_le_covariant hq)

end BorrowCheck.BC

end
