/-
  BorrowCheck.BC.Proofs.DeepTF.Variance — variance soundness for the deep
  trans-free forms: the two instantiations of a well-varianced declared type are
  related by `SubtypeVDTF` / `SharedVDTF` (`WfVariance.substDeclBothD`, the deep
  mirror of `WfVariance.substDeclBoth`), and the instantiated field types of a
  declaration are related accordingly (`TypeDecl.fieldTypes_subtypeDTF`,
  `TypeDecl.fieldTypes_sharedDTF`). Also: every deep regular derivation is a deep
  shared derivation (`SubtypeDTF.toShared`).
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Basic

@[expose] public section

namespace BorrowCheck.BC

/-! ### Variance-indexed smart constructors for `SharedVDTF` -/

private theorem SharedVDTF.adt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {U_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), U_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), U_d.callableClause j = false →
      SharedVDTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SharedVDTF D Δ Γ p (.adt U αs τs) (.adt U αs' τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτc hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj hc
      exact SubtypeVDTF.of_reverse (hτc j (by omega) hc)
    · intro j hj hc
      exact SharedVDTF.of_reverse (hτ j (by omega) hc)
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj hc => SubtypeVDTF.of_le Variance.le_invariant (hτc j hj hc)
    · exact fun j hj hc => SharedVDTF.of_le Variance.le_invariant (hτ j hj hc)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj hc =>
        SubtypeVDTF.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeVDTF.of_le Variance.le_invariant (hτc j (by omega) hc))
    · exact fun j hj hc =>
        SharedVDTF.of_reverse (p := U_d.tyVarVariance j)
          (SharedVDTF.of_le Variance.le_invariant (hτ j (by omega) hc))

private theorem SharedVDTF.tupleV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SharedVDTF D Δ Γ p τs[i] τs'[i]) :
    SharedVDTF D Δ Γ p (.tuple τs) (.tuple τs') := by
  cases p
  · exact .covariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_cov)
  · exact .contravariant
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_contra)
  · exact .invariant (.tuple rfl rfl hlen fun i hi => (h i hi).out_inv.1)
      (.tuple rfl rfl hlen.symm fun i hi => (h i (by omega)).out_inv.2)

private theorem SharedVDTF.boxV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Value} (h : SharedVDTF D Δ Γ p τ τ') :
    SharedVDTF D Δ Γ p (.box τ) (.box τ') := by
  cases p
  · exact .covariant (.box rfl rfl h.out_cov)
  · exact .contravariant (.box rfl rfl h.out_contra)
  · exact .invariant (.box rfl rfl h.out_inv.1) (.box rfl rfl h.out_inv.2)

private theorem SharedVDTF.fnPtrV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τs τs' : List Value} {τ τ' : Value} (hlen : τs.length = τs'.length)
    (hs : ∀ k (hk : k < τs.length), SubtypeVDTF D Δ Γ p.reverse τs[k] τs'[k])
    (h : SubtypeVDTF D Δ Γ p τ τ') :
    SharedVDTF D Δ Γ p (.fnPtr τs τ) (.fnPtr τs' τ') := by
  cases p
  · exact .covariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_contra) h.out_cov)
  · exact .contravariant
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_cov) h.out_contra)
  · exact .invariant (.fnPtr rfl rfl hlen (fun k hk => (hs k hk).out_inv.2) h.out_inv.1)
      (.fnPtr rfl rfl hlen.symm (fun k hk => (hs k (by omega)).out_inv.1) h.out_inv.2)

private theorem SharedVDTF.mutBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Value}
    (hlft : LftComp Γ p α β)
    (hp : SharedVDTF D Δ Γ p.reverse τ_p τ'_p)
    (hc : SharedVDTF D Δ Γ p τ_c τ'_c) :
    SharedVDTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov)
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1)
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2)

private theorem SharedVDTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : Compat D τ_p τ'_p)
    (hc : SharedVDTF D Δ Γ p τ_c τ'_c) (hf : SharedVDTF D Δ Γ p τ_f τ'_f) :
    SharedVDTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp hc.out_cov hf.out_cov)
  | contravariant => exact .contravariant (.resLoan rfl rfl hα hβ hp.symm hc.out_contra hf.out_contra)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp hc.out_inv.1 hf.out_inv.1)
        (.resLoan rfl rfl hα.1 hβ.2 hp.symm hc.out_inv.2 hf.out_inv.2)

private theorem SharedVDTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SharedVDTF D Δ Γ p τ_p τ'_p) (hf : SharedVDTF D Δ Γ p.reverse τ_f τ'_f) :
    SharedVDTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov hf.out_contra)
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra hf.out_cov)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1 hf.out_inv.2)
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2 hf.out_inv.1)

private theorem SharedVDTF.shrBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedVDTF D Δ Γ p τ τ') :
    SharedVDTF D Δ Γ p (.shrBorrow α τ) (.shrBorrow β τ') := by
  cases p
  · exact .covariant (.shrBorrow rfl rfl hlft h.out_cov)
  · exact .contravariant (.shrBorrow rfl rfl hlft h.out_contra)
  · exact .invariant (.shrBorrow rfl rfl hlft.2 h.out_inv.1)
      (.shrBorrow rfl rfl hlft.1 h.out_inv.2)

private theorem SharedVDTF.mutLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SharedVDTF D Δ Γ p τ τ') :
    SharedVDTF D Δ Γ p (.mutLoan α τ) (.mutLoan β τ') := by
  cases p
  · exact .covariant (.mutLoan rfl rfl hlft h.out_cov)
  · exact .contravariant (.mutLoan rfl rfl hlft h.out_contra)
  · exact .invariant (.mutLoan rfl rfl hlft.1 h.out_inv.1)
      (.mutLoan rfl rfl hlft.2 h.out_inv.2)

private theorem SharedVDTF.shrLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (h : SharedVDTF D Δ Γ p τ τ') :
    SharedVDTF D Δ Γ p (.shrLoan α τ) (.shrLoan β τ') := by
  cases p
  · exact .covariant (.shrLoan rfl rfl h.out_cov)
  · exact .contravariant (.shrLoan rfl rfl h.out_contra)
  · exact .invariant (.shrLoan rfl rfl h.out_inv.1) (.shrLoan rfl rfl h.out_inv.2)

private theorem SharedVDTF.consV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {U : String} {n : Nat}
    {τs τs' υs υs' : List Value}
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SharedVDTF D Δ Γ p υs[k] υs'[k]) :
    SharedVDTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_cov)
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        fun k hk => (h k (by omega)).out_contra)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen fun k hk => (h k hk).out_inv.1)
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm fun k hk => (h k (by omega)).out_inv.2)

private theorem SharedVDTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) :
    SharedVDTF D Δ Γ p (.bot a) (.bot b) :=
  SharedVDTF.of_both
    (.bot rfl rfl (Compat.bot rfl hc))
    (.bot rfl rfl (Compat.bot rfl (Compat.symm hc)))


/-! ### Regular to shared -/

/-- Every deep trans-free subtyping derivation between well-formed types is a
    deep trans-free shared derivation; mirror of `Subtype.toShared`. -/
private theorem SubtypeDTF.toShared {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ Α v₀ v₁)
    (hw₀ : v₀.WellFormed D Δ) (hw₁ : v₁.WellFormed D Δ) : SharedDTF D Δ Γ v₀ v₁ := by
  refine SubtypeDTF.rec
    (motive_1 := fun Γ _ v₀ v₁ _ =>
      v₀.WellFormed D Δ → v₁.WellFormed D Δ → SharedDTF D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ =>
      τ.WellFormed D Δ → τ'.WellFormed D Δ → SharedVDTF D Δ Γ p τ τ')
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?covariant ?contravariant ?invariant
    ?srefl ?sliteralValue ?smutBorrow ?sshrBorrow ?smutLoan ?sshrLoan ?sresBorrow ?sresLoan
    ?ssymbolicLeft ?sresBorrowLeft ?sresBorrowRightF ?sresLoanLeft ?sresLoanRightF
    ?sbox ?stuple ?sbot ?smutLoanDeadLeft ?sshrLoanLeft ?smutLoanRight ?sshrLoanRight
    ?sadt ?scons ?sconsAdt ?sadtStruct ?sadtStructAdt ?sfnPtr ?ssymbolicElim
    ?ssymbolicSubtype ?sifThenElse ?scovariant ?scontravariant ?sinvariant h hw₀ hw₁
  case refl => intros; rename_i he _ _; exact .refl he
  case literalValue => intros; rename_i he₀ he₁ _ _; exact .literalValue he₀ he₁
  case symbolicElim => intros; rename_i he₀ he₁ _ _; exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih _ _
    exact .symbolicSubtype he₀ he₁ (ih (by simp) (by simp))
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.ifThenElse_iff] at hw₀ hw₁
    exact .ifThenElse rfl rfl (ih₀ hw₀.2.1 hw₁.2.1) (ih₁ hw₀.2.2 hw₁.2.2)
  case symbolicLeft =>
    intros; rename_i he _ ih _ hw₁
    exact .symbolicLeft he (ih (by simp) hw₁)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp hw₁.2.1 hw₀.2.1) (ihc hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs _ _ _
    exact .shrBorrow he₀ he₁ hle hs
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.mutLoan_iff] at hw₀ hw₁
    exact .mutLoan rfl rfl hle (ih hw₀ hw₁)
  case shrLoan =>
    intros; rename_i he₀ he₁ _ _ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.shrLoan_iff] at hw₀ hw₁
    exact .shrLoan rfl rfl (ih hw₀ hw₁)
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.toSubtype.toCompat hD hw₁.2.2.1).symm
      (ihc hw₀.2.2.2.1 hw₁.2.2.2.1) (ihf hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp hw₀.2.1 hw₁.2.1) (ihf hw₁.2.2 hw₀.2.2)
  case resLoanLeft =>
    intros; rename_i he hpc hcf _ _ _ _ ih hw₀ hw₁
    subst he
    exact .resLoanLeft rfl hpc hcf
      (ih (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw₀).2.2.2.2) hw₁)
  case resBorrowLeft =>
    intros; rename_i he hd _ ih hw₀ hw₁
    subst he
    have hr := Value.WellFormed.resBorrow_iff.mp hw₀
    exact .resBorrowLeft rfl hd
      (ih (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) hw₁)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih hw₀ hw₁
    subst he
    exact .resLoanRightF rfl hd hpc hcf
      (ih hw₀ (Value.WellFormed.mutLoan_iff.mpr (Value.WellFormed.resLoan_iff.mp hw₁).2.2.2.2))
  case resBorrowRight =>
    intros; rename_i he _ ih hw₀ hw₁
    subst he
    have hr := Value.WellFormed.resBorrow_iff.mp hw₁
    exact .resBorrowRightF rfl
      (ih hw₀ (Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ _ _ _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanLeft rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw₀) hw₁)
  case box =>
    intros; rename_i he₀ he₁ _ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.box_iff] at hw₀ hw₁
    exact .box rfl rfl (ih hw₀ hw₁)
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.tuple_iff] at hw₀ hw₁
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (hw₀ _ (List.getElem_mem hi)) (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
    intros; rename_i he₀ he₁ _ hc _ _
    exact .bot he₀ he₁ hc.symm
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanDeadLeft rfl rfl hd (ih (Value.WellFormed.mutLoan_iff.mp hw₀) hw₁)
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ _ _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanLeft rfl rfl (ih (Value.WellFormed.shrLoan_iff.mp hw₀) hw₁)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanRight rfl rfl (ih hw₀ (Value.WellFormed.mutLoan_iff.mp hw₁))
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanRight rfl rfl
      ((ih hw₀ (Value.WellFormed.mutLoan_iff.mp hw₁)).mono (Ctx.Le.kill_self _ _))
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanRight rfl rfl (ih hw₀ (Value.WellFormed.shrLoan_iff.mp hw₁))
  case adt =>
    intros; rename_i he₀ he₁ hd hlenα hl hlenτ hτ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hl hlenτ (fun j hj _ => hτ j hj)
      (fun j hj _ => ih j hj (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega))))
  case cons =>
    intros; rename_i he₀ he₁ hlenτ hc hlenυ _ ih hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormed.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => ih k hk (hw₀.2.2 _ (List.getElem_mem hk))
      (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
    intros; rename_i he₀ he₁ hd hlenα hlenτ hc hn hf hlenυ _ ih hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormed.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ
      (fun k hk => ih k hk (hw₀.2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormed hD hd hw₁ k (by omega)))
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hlenα hone hlenτ hc hf hlenυ _ ih hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormed.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ
      (fun k hk => ih k hk (TypeDecl.fieldTypes_wellFormed hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hc _ ih hw₀ hw₁
    subst he₀; subst he₁
    exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc
      (fun k hk => ih k hk (TypeDecl.fieldTypes_wellFormed hD hd hw₀ k hk)
        (TypeDecl.fieldTypes_wellFormed hD hd hw₁ k (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)))
  case fnPtr =>
    intros; rename_i he₀ he₁ hlen hs h _ _ _ _
    exact .fnPtr he₀ he₁ hlen hs h
  case covariant => intros; rename_i ih hw₀ hw₁; exact .covariant (ih hw₀ hw₁)
  case contravariant => intros; rename_i ih hw₀ hw₁; exact .contravariant (ih hw₁ hw₀)
  case invariant =>
    intros; rename_i ih ih' hw₀ hw₁
    exact .invariant (ih hw₀ hw₁) (ih' hw₁ hw₀)
  case srefl | sliteralValue | smutBorrow | sshrBorrow | smutLoan | sshrLoan | sresBorrow
    | sresLoan | ssymbolicLeft | sresBorrowLeft | sresBorrowRightF | sresLoanLeft
    | sresLoanRightF | sbox | stuple | sbot | smutLoanDeadLeft | sshrLoanLeft | smutLoanRight
    | sshrLoanRight | sadt | scons | sconsAdt | sadtStruct | sadtStructAdt | sfnPtr
    | ssymbolicElim | ssymbolicSubtype | sifThenElse | scovariant | scontravariant
    | sinvariant => intros; trivial

/-! ### Variance soundness -/

/-- The binder-indexed shared-subtyping hypothesis on the type arguments. -/
def VarSharedHypD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length),
    SharedVDTF D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- The binder-indexed subtyping hypothesis on the type arguments of the type
    variables in `X`. -/
def VarSubHypD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
    SubtypeVDTF D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

private theorem VarSubHypD.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : VarSubHypD D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSubHypD D Δ Γ T_d τs τs' Y :=
  fun j hj hm => h j hj (hXY hm)

/-- The shared half of variance soundness: instantiating `τ` with type
    arguments related by shared subtyping — and by regular subtyping for the
    type variables used inside a function pointer — is monotone. -/
def SubstDeclSharedStmtD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHypD D Δ Γ T_d τs τs' →
    VarSubHypD D Δ Γ T_d τs τs' (τ.fnVars D) →
    SubstWfOk D T_d Δ τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    SharedVDTF D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

/-- The regular half of variance soundness: the type variables of `τ` must be
    related by regular subtyping. -/
def SubstDeclStmtD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSubHypD D Δ Γ T_d τs τs' τ.tyvars →
    VarSharedHypD D Δ Γ T_d τs τs' →
    SubstWfOk D T_d Δ τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    SubtypeVDTF D Δ Γ p (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs')

private theorem mem_fnVars_union_leftD {D : DeclCtx} {a : String} {τ₀ τ₁ : Value}
    (h : a ∈ τ₀.fnVars D) : a ∈ τ₀.fnVars D ∪ τ₁.fnVars D :=
  Finset.mem_union_left _ h

/-- Variance soundness, both halves at once: the shared half of a function
    pointer, and of the arguments an ADT marks as callable, needs the regular
    half, which needs the shared half below a shared borrow. -/
theorem WfVariance.substDeclBothD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    SubstDeclSharedStmtD D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmtD D Δ Γ T_d p τ) := by
  induction h with
  | @resLoan _ _ _ _ α β τ_p τ_c τ_f i j hi hj heq hαname hβname hαle hβle _ _ _ ihp ihc ihf =>
      subst heq; subst hαname; subst hβname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hw ha
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SharedVDTF.resLoanV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (Value.compat_substDecl hok hw.2.2.1 ha.1)
          (ihc.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl (.inr hm))
            hok hw.2.2.2.1 ha.2.1)
          (ihf.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm)
            hok hw.2.2.2.2 ha.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SubtypeVDTF.resLoanV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          ((ihp hsh).2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            hτsh hok hw.2.2.1 ha.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            hτsh hok hw.2.2.2.1 ha.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            hτsh hok hw.2.2.2.2 ha.2.2)
  | @resBorrow _ _ _ _ α β τ_p τ_f i j hi hj heq hαname hβname hαle hβle _ _ ihp ihf =>
      subst heq; subst hαname; subst hβname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hw ha
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SharedVDTF.resBorrowV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (ihp.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1)
          (ihf.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm) hok hw.2.2 ha.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.substDecl, Option.bind_some]
        exact SubtypeVDTF.resBorrowV (LftComp.of_le hαle (hα i hi))
          (LftComp.of_le hβle (hα j hj))
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hw.2.1 ha.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hw.2.2 ha.2)
  | lit heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SharedVDTF.refl_self
      · intro _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeVDTF.refl_self
  | bot heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ hok hwfτ haτ
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SharedVDTF.botV (Value.compat_substDecl hok hwfτ haτ)
      · intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeVDTF.botV (Value.compat_substDecl hok hwfτ haτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ hτsh _ _ _ _
        simp only [Value.substDecl]
        exact SharedVDTF.of_le hle (hτsh i hi)
      · intro _ _ _ _ _ _ _ hτ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeVDTF.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedVDTF.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').1 hs hα hτsh
          (hτc.mono (by
            simp only [Value.fnVars]
            exact Values.fnVars_sub (List.getElem_mem hi')))
          hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').2 hsh hs hα
          (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          hτsh hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
  | @fnPtr _ _ _ _ vs v₀ heq _ _ ihs ih =>
      subst heq
      have hfn : (Value.fnPtr vs v₀).fnVars D = (Value.fnPtr vs v₀).tyvars := by
        simp only [Value.fnVars]
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [hfn] at hτc
        rw [Value.WellFormed.fnPtr_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedVDTF.fnPtrV (by simp) (fun k hk => ?_)
          ((ih.2 rfl) hs hα (hτc.mono Value.tyvars_fnPtr_out_sub) hτsh hok hwfτ.2 haτ.2)
        have hk' : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (ihs k hk').2 rfl hs hα
          (hτc.mono (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk'))) hτsh hok
          (hwfτ.1 vs[k] (List.getElem_mem hk')) (haτ.1.get k hk')
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.fnPtr_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.fnPtrV (by simp) (fun k hk => ?_)
          ((ih.2 rfl) hs hα (hτ.mono Value.tyvars_fnPtr_out_sub) hτsh hok hwfτ.2 haτ.2)
        have hk' : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        exact (ihs k hk').2 rfl hs hα
          (hτ.mono (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk'))) hτsh hok
          (hwfτ.1 vs[k] (List.getElem_mem hk')) (haτ.1.get k hk')
  | @box _ _ _ _ v₀ heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        exact SharedVDTF.boxV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        exact SubtypeVDTF.boxV (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          hτsh hok hwfτ haτ)
  | @mutBorrow _ _ _ _ α τ_p τ_c i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        exact SharedVDTF.mutBorrowV (LftComp.of_le hle (hα i hi))
          (ihp.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1 haτ.1)
          (ihc.1 hs hα hτsh (hτc.mono fun _ hm => by
            simp only [Value.fnVars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2 haτ.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        exact SubtypeVDTF.mutBorrowV (LftComp.of_le hle (hα i hi))
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hwfτ.2.1 haτ.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hwfτ.2.2 haτ.2)
  | @shrBorrow _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        exact SharedVDTF.shrBorrowV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        exact SubtypeVDTF.shrBorrowV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh (hτ.mono (by
            simp only [Value.tyvars]; exact Value.fnVars_sub_tyvars τ₀)) hok hwfτ haτ)
  | @mutLoan _ _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        exact SharedVDTF.mutLoanV (LftComp.of_le hle (hα i hi))
          (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        exact SubtypeVDTF.mutLoanV (LftComp.of_le hle (hα i hi))
          (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ haτ)
  | @shrLoanRegular _ _ _ α τ₀ i hi heq hname hle _ ih =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SharedVDTF.shrLoanV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        simp only [Value.substDecl, Option.bind_some]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SubtypeVDTF.shrLoanV (LftComp.of_le hle (hα i hi))
          (ih.2 rfl hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ haτ)
  | @shrLoanShared _ _ _ α τ₀ heq _ ih =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        simp only [Value.substDecl]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        exact SharedVDTF.shrLoanV (ih.1 hs hα hτsh hτc hok hwfτ haτ)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt shared p T_d _ U U_d as ts heq hd _ hlftarg _ _ ihf =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro αs αs' τs τs' hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SharedVDTF.adt hd (by simp) ?_ (by simp) ?_ ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
          simp only [List.getElem_map, hasi, Option.bind_some]
          exact LftComp.of_le hlei (hα l hl)
        · intro j hj hc
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 (by simp only [hc, Bool.not_true, Bool.and_false]) hs hα
            (hτc.mono (Value.tyvars_sub_fnVars_adt hd hj' hc)) hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
        · intro j hj hc
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hs hα hτsh
            (hτc.mono (Value.fnVars_sub_fnVars_adt hd hj' hc)) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
      · intro hsh αs αs' τs τs' hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl]
        refine SubtypeVDTF.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          obtain ⟨l, hl, hasi, hlei⟩ := hlftarg i hi
          simp only [List.getElem_map, hasi, Option.bind_some]
          exact LftComp.of_le hlei (hα l hl)
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 (by simp only [hsh, Bool.false_and]) hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
  | @cons _ _ _ _ _ _ _ υs heq _ ihf =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hτc hok hwfτ haτ
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SharedVDTF.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
            (hArityArgs.get j (by simpa using hj))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').1 hs hα hτsh
            (hτc.mono (by
              simp only [Value.fnVars]
              exact Values.fnVars_sub (List.getElem_mem hk'))) hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
            (hArityArgs.get j (by simpa using hj))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').2 hsh hs hα
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hτsh hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')


private theorem SubtypeVDTF.toShared {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeVDTF D Δ Γ p τ τ')
    (h₀ : τ.WellFormed D Δ) (h₁ : τ'.WellFormed D Δ) : SharedVDTF D Δ Γ p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.toShared hD h₀ h₁)
  | contravariant h => exact .contravariant (h.toShared hD h₁ h₀)
  | invariant h h' => exact .invariant (h.toShared hD h₀ h₁) (h'.toShared hD h₁ h₀)

/-! ### Variance soundness for the instantiated field types -/

/-- The type-argument bridge at a single binder, for `SubtypeVDTF`. -/
private theorem TypeDecl.tyArg_bridgeAtD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SubtypeVDTF D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) := by
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SubtypeVDTF.refl_self

/-- The type-argument bridge at a single binder, for `SharedVDTF`. -/
private theorem TypeDecl.tyArg_bridgeSharedAtD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    {j : Nat} (hj : j < T_d.typeVars.length)
    (hτ : ∀ hj' : j < τs.length,
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    SharedVDTF D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)) := by
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact hτ hlt
  · rw [List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact SharedVDTF.refl_self

/-- The premises of `SharedSubtype-Adt` give the shared hypothesis on every type
    argument. -/
private theorem TypeDecl.varSharedHyp_of_splitD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs')
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    VarSharedHypD D Δ Γ T_d τs τs' := by
  intro j hj
  refine TypeDecl.tyArg_bridgeSharedAtD hnd hlenτ hj (fun hj' => ?_)
  cases hc : T_d.callableClause j with
  | true =>
      exact (hτc j hj' hc).toShared hok.decls (hok.args _ (List.getElem_mem hj'))
        (hok.args' _ (List.getElem_mem (by omega)))
  | false => exact hτ j hj' hc

/-- The premises of `SharedSubtype-Adt` give the regular hypothesis on the type
    variables used inside a function pointer in a field. -/
private theorem TypeDecl.varSubHyp_of_splitD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs τs' : List Value} (hlenτ : τs.length = τs'.length)
    {X : Finset String}
    (hX : ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name ∈ X → T_d.callableClause j = true)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    VarSubHypD D Δ Γ T_d τs τs' X :=
  fun j hj hm => TypeDecl.tyArg_bridgeAtD hnd hlenτ hj (fun hj' => hτc j hj' (hX j hj hm))

/-- A constructor index that has fields is in range. -/
theorem TypeDecl.lt_of_fieldTypes {T_d : TypeDecl} {n : Nat} {k : Nat}
    (hk : k < (T_d.ctor n).fields.length) : n < T_d.constructors.length := by
  by_contra hn
  have hempty : T_d.ctor n = ⟨[]⟩ := by
    simp only [TypeDecl.ctor,
      List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Option.getD_none]
  rw [hempty] at hk
  simp at hk

/-- **Deep trans-free declared-field-type transport** (regular). -/
theorem TypeDecl.fieldTypes_subtypeDTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeDTF D Δ Γ ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := TypeDecl.lt_of_fieldTypes hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHypD D Δ Γ T_d τs τs' := fun j hj =>
    TypeDecl.tyArg_bridgeSharedAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' =>
      (hτ j hj').toShared hok.decls (hok.args _ (List.getElem_mem hj'))
        (hok.args' _ (List.getElem_mem (by omega))))
  have hsub : VarSubHypD D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).tyvars) :=
    fun j hj _ => TypeDecl.tyArg_bridgeAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' => hτ j hj')
  exact (hwf.substDeclBothD.2 rfl hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    hsub hsh hok hwff (Value.WellFormed.arityOk hwff)).out_cov

/-- **Deep trans-free declared-field-type transport** (shared). -/
theorem TypeDecl.fieldTypes_sharedDTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    (hcall : ∀ Ctor ∈ T_d.constructors, ∀ τ ∈ Ctor.fields,
      ∀ j (hj : j < T_d.typeVars.length),
        (T_d.typeVars[j]).name ∈ τ.fnVars D → T_d.callableClause j = true)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτc : ∀ j (hj : j < τs.length), T_d.callableClause j = true →
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hτ : ∀ j (hj : j < τs.length), T_d.callableClause j = false →
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedDTF D Δ Γ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := TypeDecl.lt_of_fieldTypes hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHypD D Δ Γ T_d τs τs' :=
    TypeDecl.varSharedHyp_of_splitD hcons.2.2.2.2.1 hok hlenτ hτc hτ
  have hsub : VarSubHypD D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).fnVars D) :=
    TypeDecl.varSubHyp_of_splitD hcons.2.2.2.2.1 hlenτ
      (hcall _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)) hτc
  exact (hwf.substDeclBothD.1 hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh hsub hok hwff
    (Value.WellFormed.arityOk hwff)).out_cov

end BorrowCheck.BC

end
