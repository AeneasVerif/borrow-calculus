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
    (hτ : ∀ j (hj : j < τs.length),
      SharedVDTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SharedVDTF D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SharedVDTF.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_)
    · exact fun i hi => LftComp.of_le Variance.le_invariant (hα i hi)
    · exact fun j hj => SharedVDTF.of_le Variance.le_invariant (hτ j hj)
    · exact fun i hi =>
        LftComp.of_reverse (p := U_d.lftVariance i)
          (LftComp.of_le Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SharedVDTF.of_reverse (p := U_d.tyVarVariance j)
          (SharedVDTF.of_le Variance.le_invariant (hτ j (by omega)))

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
theorem SubtypeDTF.toShared {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : SubtypeDTF D Δ Γ Α v₀ v₁)
    (hw₀ : v₀.WellFormedL D Δ) (hw₁ : v₁.WellFormedL D Δ) (hc₀ : v₀.Closed := by lcv_close)
    (hc₁ : v₁.Closed := by lcv_close) : SharedDTF D Δ Γ v₀ v₁ := by
  refine SubtypeDTF.rec
    (motive_1 := fun Γ _ v₀ v₁ _ =>
      v₀.Closed → v₁.Closed → v₀.WellFormedL D Δ → v₁.WellFormedL D Δ → SharedDTF D Δ Γ v₀ v₁)
    (motive_2 := fun Γ p τ τ' _ =>
      τ.Closed → τ'.Closed → τ.WellFormedL D Δ → τ'.WellFormedL D Δ → SharedVDTF D Δ Γ p τ τ')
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
    ?ssymbolicSubtype ?sifThenElse ?scovariant ?scontravariant ?sinvariant h hc₀ hc₁ hw₀ hw₁
  case refl => intros; rename_i he _ _ _ _; exact .refl he
  case literalValue => intros; rename_i he₀ he₁ _ _ _ _; exact .literalValue he₀ he₁
  case symbolicElim => intros; rename_i he₀ he₁ _ _ _ _; exact .symbolicElim he₀ he₁
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih _ _ _ _
    exact .symbolicSubtype he₀ he₁ (ih (by lcv_close) (by lcv_close) (by simp) (by simp))
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
    exact .ifThenElse rfl rfl (ih₀ (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1) (ih₁ (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case symbolicLeft =>
    intros; rename_i he _ ih _ _ _ hw₁
    exact .symbolicLeft he (ih (by lcv_close) (by lcv_close) (by simp) hw₁)
  case mutBorrow =>
    intros; rename_i he₀ he₁ hle _ _ ihp ihc _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1) (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
    intros; rename_i he₀ he₁ hle hs _ _ _ _ _
    exact .shrBorrow he₀ he₁ hle hs
  case mutLoan =>
    intros; rename_i he₀ he₁ hle _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
    exact .mutLoan rfl rfl hle (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoan =>
    intros; rename_i he₀ he₁ _ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
    exact .shrLoan rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.toSubtype.toCompatRec hD hw₁.2.2.1).symm
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1) (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1) (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2)
  case resLoanLeft =>
    intros; rename_i he hpc hcf _ _ _ _ ih _ _ hw₀ hw₁
    subst he
    exact .resLoanLeft rfl hpc hcf
      (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₀).2.2.2.2) hw₁)
  case resBorrowLeft =>
    intros; rename_i he hd _ ih _ _ hw₀ hw₁
    subst he
    have hr := Value.WellFormedL.resBorrow_iff.mp hw₀
    exact .resBorrowLeft rfl hd
      (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) hw₁)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ ih _ _ hw₀ hw₁
    subst he
    exact .resLoanRightF rfl hd hpc hcf
      (ih (by lcv_close) (by lcv_close) hw₀ (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₁).2.2.2.2))
  case resBorrowRight =>
    intros; rename_i he _ ih _ _ hw₀ hw₁
    subst he
    have hr := Value.WellFormedL.resBorrow_iff.mp hw₁
    exact .resBorrowRightF rfl
      (ih (by lcv_close) (by lcv_close) hw₀ (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
  case shrLoanSubsumed =>
    intros; rename_i he₀ he₁ _ _ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.shrLoan_iff.mp hw₀) hw₁)
  case box =>
    intros; rename_i he₀ he₁ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.box_iff] at hw₀ hw₁
    exact .box rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case tuple =>
    intros; rename_i he₀ he₁ hlen _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.tuple_iff] at hw₀ hw₁
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (by lcv_close) (by lcv_close) (hw₀ _ (List.getElem_mem hi)) (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
    intros; rename_i he₀ he₁ _ hc _ _ _ _
    exact .bot he₀ he₁ hc.symm
  case mutLoanDeadLeft =>
    intros; rename_i he₀ he₁ hd _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanDeadLeft rfl rfl hd (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.mutLoan_iff.mp hw₀) hw₁)
  case shrLoanDeadLeft =>
    intros; rename_i he₀ he₁ _ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.shrLoan_iff.mp hw₀) hw₁)
  case mutLoanRight =>
    intros; rename_i he₀ he₁ _ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ (Value.WellFormedL.mutLoan_iff.mp hw₁))
  case mutLoanSame =>
    intros; rename_i he₀ he₁ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .mutLoanRight rfl rfl
      ((ih (by lcv_close) (by lcv_close) hw₀ (Value.WellFormedL.mutLoan_iff.mp hw₁)).mono (Ctx.Le.kill_self _ _))
  case shrLoanRight =>
    intros; rename_i he₀ he₁ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .shrLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ (Value.WellFormedL.shrLoan_iff.mp hw₁))
  case adt =>
    intros; rename_i he₀ he₁ hd hlenα hl hlenτ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hl hlenτ
      (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega))))
  case cons =>
    intros; rename_i he₀ he₁ hlenτ hc hlenυ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => ih k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
      (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
    intros; rename_i he₀ he₁ hd hlenα hlenτ hc hn hf hlenυ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormedL.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hc hn rfl hlenυ
      (fun k hk => ih k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hlenα hone hlenτ hc hf hlenυ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormedL.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ
      (fun k hk => ih k hk (by lcv_close) (by lcv_close) (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hc _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc
      (fun k hk => ih k hk (by lcv_close) (by lcv_close) (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)))
  case fnPtr =>
    intro Γ Α v₀ v₁ n C C' τs τs' τ τ' he₀ he₁ hlen L hc _ _ ihs ih hc₀ hc₁ hw₀ hw₁
    subst he₀ he₁
    refine .fnPtr rfl rfl hlen L hc (fun βs hfr k hk => ?_) (fun βs hfr => ?_)
    · obtain ⟨hcl₀, -⟩ := Value.fnPtr_openBody_closed hc₀ hfr.1
      obtain ⟨hcl₁, -⟩ := Value.fnPtr_openBody_closed hc₁ hfr.1
      obtain ⟨-, hw₀s, -⟩ := Value.WellFormedL.fnPtr_open hD hw₀ hc₀ (βs.map some)
        (by simp [hfr.1])
      obtain ⟨-, hw₁s, -⟩ := Value.WellFormedL.fnPtr_open hD hw₁ hc₁ (βs.map some)
        (by simp [hfr.1])
      exact ihs βs hfr k hk (hcl₁ _ (List.getElem_mem _)) (hcl₀ _ (List.getElem_mem hk))
        (hw₁s _ (List.getElem_mem _)) (hw₀s _ (List.getElem_mem hk))
    · obtain ⟨-, hcl₀⟩ := Value.fnPtr_openBody_closed hc₀ hfr.1
      obtain ⟨-, hcl₁⟩ := Value.fnPtr_openBody_closed hc₁ hfr.1
      obtain ⟨-, -, hw₀'⟩ := Value.WellFormedL.fnPtr_open hD hw₀ hc₀ (βs.map some)
        (by simp [hfr.1])
      obtain ⟨-, -, hw₁'⟩ := Value.WellFormedL.fnPtr_open hD hw₁ hc₁ (βs.map some)
        (by simp [hfr.1])
      exact ih βs hfr hcl₀ hcl₁ hw₀' hw₁'
  case covariant => intros; rename_i ih _ _ hw₀ hw₁; exact .covariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case contravariant => intros; rename_i ih _ _ hw₀ hw₁; exact .contravariant (ih (by lcv_close) (by lcv_close) hw₁ hw₀)
  case invariant =>
    intros; rename_i ih ih' _ _ hw₀ hw₁
    exact .invariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁) (ih' (by lcv_close) (by lcv_close) hw₁ hw₀)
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
    arguments related by shared subtyping is monotone. -/
def SubstDeclSharedStmtD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (p : Variance) (τ : Value) : Prop :=
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarSharedHypD D Δ Γ T_d τs τs' →
    SubstWfOk D T_d Δ τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedVDTF D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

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
    τ.noEmptyLifetime →
    SubtypeVDTF D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-! ### Function pointers instantiated at two argument lists (deep forms) -/

/-- The deep, cofinite counterpart of `SharedSubtype.fnPtr_substDecl`: at every `γ⃗`
    fresh for `L`, the context and both instantiations, the opened components are
    compared at the extended declaration, in the context extended with the target's
    constraints. -/
theorem SharedDTF.fnPtr_substDeclD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed)
    (hprem : ∀ γs, Fresh n γs (L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      (∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
      (∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
        LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
          (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
          (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs))) ∧
        LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
          (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs)))
          (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))) ∧
      (∀ k (hk : k < fs.length),
        SharedDTF D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
          ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)
          ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)) ∧
      SharedDTF D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)) :
    SharedDTF D Δ Γ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  obtain ⟨hCv, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := fs) (τ := f₀)
  simp only [Value.substDecl] at hprem ⊢
  refine SharedDTF.fnPtr rfl rfl (by simp) L (fun γs hfr => ?_) (fun γs hfr k hk => ?_)
    (fun γs hfr => ?_)
  · obtain ⟨hT, hγ, hcl, hlft, -, -⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    refine ⟨LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αt,
      LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αs, ?_⟩
    rw [LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hsat := LftCtx.extend_satisfies_of_mem Γ γs
      (List.mem_map_of_mem (f := LftOptConstraint.substArgs (T_d.extendLfts γs)
        (T_d.extendArgsOpt αt γs)) hc₀)
    exact .trans (.trans (hlft c₀ hc₀).1 hsat) (hlft c₀ hc₀).2
  · obtain ⟨hT, hγ, hcl, -, hargs, -⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    have hk' : k < fs.length := by simpa using hk
    simp only [List.getElem_map]
    rw [Value.substDecl_openBody_extendOpt hT
        (fun γ hb hm => hγ γ hb (hfsv _ (List.getElem_mem hk') γ hm)) αt hct,
      Value.substDecl_openBody_extendOpt hT
        (fun γ hb hm => hγ γ hb (hfsv _ (List.getElem_mem hk') γ hm)) αs hcs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl, -, -, hret⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    rw [Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αt hct,
      Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αs hcs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    exact hret

/-- `SharedDTF.fnPtr_substDeclD`, for regular subtyping. -/
theorem SubtypeDTF.fnPtr_substDeclD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed)
    (hprem : ∀ γs, Fresh n γs (L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      (∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) ∧
      (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
      LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
      (∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
        LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
          (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
          (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs))) ∧
        LftLe (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs))))
          (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αt γs)))
          (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))) ∧
      (∀ k (hk : k < fs.length),
        SubtypeDTF D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
            (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs)))) ∅
          ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)
          ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
            ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)) ∧
      SubtypeDTF D Δ (Γ.extend γs ((LftVarConstraint.openFree (γs.map some) C).map
          (LftOptConstraint.substArgs (T_d.extendLfts γs) (T_d.extendArgsOpt αt γs)))) ∅
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
        ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
          ((T_d.extendArgsOpt αt γs).map LftVar.ofOpt) τt)) :
    SubtypeDTF D Δ Γ Α ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  obtain ⟨hCv, hfsv, hf₀v⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := fs) (τ := f₀)
  simp only [Value.substDecl] at hprem ⊢
  refine SubtypeDTF.fnPtr rfl rfl (by simp) L (fun γs hfr => ?_) (fun γs hfr k hk => ?_)
    (fun γs hfr => ?_)
  · obtain ⟨hT, hγ, hcl, hlft, -, -⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    refine ⟨LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αt,
      LftVarConstraint.closed_openBody_substConstraints_extendOpt hT hC hcl αs, ?_⟩
    rw [LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hsat := LftCtx.extend_satisfies_of_mem Γ γs
      (List.mem_map_of_mem (f := LftOptConstraint.substArgs (T_d.extendLfts γs)
        (T_d.extendArgsOpt αt γs)) hc₀)
    exact .trans (.trans (hlft c₀ hc₀).1 hsat) (hlft c₀ hc₀).2
  · obtain ⟨hT, hγ, hcl, -, hargs, -⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    have hk' : k < fs.length := by simpa using hk
    simp only [List.getElem_map]
    rw [Value.substDecl_openBody_extendOpt hT
        (fun γ hb hm => hγ γ hb (hfsv _ (List.getElem_mem hk') γ hm)) αt hct,
      Value.substDecl_openBody_extendOpt hT
        (fun γ hb hm => hγ γ hb (hfsv _ (List.getElem_mem hk') γ hm)) αs hcs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    exact hargs k hk'
  · obtain ⟨hT, hγ, hcl, -, -, hret⟩ := hprem γs hfr
    have hC : ∀ γ ∈ γs, γ ∉ LftVarConstraint.lifetimes C := fun γ hb hm => hγ γ hb (hCv γ hm)
    rw [Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αt hct,
      Value.substDecl_openBody_extendOpt hT (fun γ hb hm => hγ γ hb (hf₀v γ hm)) αs hcs,
      LftVarConstraint.openFree_substConstraints_extendOpt hT hC hcl αt]
    exact hret

/-- Both halves of variance soundness, for every context and declaration. -/
def SubstDeclBothStmtD (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {shared : Bool} {p : Variance},
    WfVariance D shared p T_d τ →
    SubstDeclSharedStmtD D Δ Γ T_d p τ ∧ (shared = false → SubstDeclStmtD D Δ Γ T_d p τ)

/-- The function-pointer case of `WfVariance.substDeclBothD_nodes`: the components
    are compared opened, at the extended declaration, at every fresh opening. -/
private theorem WfVariance.substDeclBothD_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    (IH : ∀ τ : Value, τ.nodes < N → SubstDeclBothStmtD D Δ τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hN : (Value.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {p : Variance} (hwv : WfVariance D shared p T_d (.fnPtr n C fs f₀)) :
    SubstDeclSharedStmtD D Δ Γ T_d p (.fnPtr n C fs f₀) ∧
      (shared = false → SubstDeclStmtD D Δ Γ T_d p (.fnPtr n C fs f₀)) := by
  simp only [Value.nodes] at hN
  have key : ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      VarSharedHypD D Δ Γ T_d τs τs' →
      SubstWfOk D T_d Δ τs τs' →
      (Value.fnPtr n C fs f₀).WellFormed D T_d.boundTyVarCtx →
      (Value.fnPtr n C fs f₀).ArityOk D →
      (Value.fnPtr n C fs f₀).noEmptyLifetime →
      SharedVDTF D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
          ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs') ∧
        (shared = false → VarSubHypD D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
          SubtypeVDTF D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
            ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
    intro αs αs' τs τs' hs hα hτsh hok hw ha hne
    let L : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset
    simp only [Value.ArityOk] at ha
    simp only [Value.noEmptyLifetime] at hne
    -- everything needed at one fresh opening
    have gen : ∀ γs, Fresh n γs (L ∪ Γ.lifetimes) →
        (∀ γ ∈ γs, γ ∉ T_d.boundLifetimes) ∧
        (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
        (∀ (C'' : List LftOptConstraint) c,
          c ∈ LftVarConstraint.openFree (γs.map some) C →
          LftComp (Γ.extend γs C'') p.reverse
              (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
              (c.shorter.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs))) ∧
            LftComp (Γ.extend γs C'') p
              (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)))
              (c.longer.bind ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs)))) ∧
        (∀ (C'' : List LftOptConstraint) k (hk : k < fs.length),
          SharedVDTF D Δ (Γ.extend γs C'') p.reverse
              ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
              ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
            (shared = false → VarSubHypD D Δ Γ T_d τs τs' fs[k].tyvars →
              SubtypeVDTF D Δ (Γ.extend γs C'') p.reverse
                ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
                ((fs[k].openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs'))) ∧
        (∀ (C'' : List LftOptConstraint),
          SharedVDTF D Δ (Γ.extend γs C'') p
              ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
              ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
            (shared = false → VarSubHypD D Δ Γ T_d τs τs' f₀.tyvars →
              SubtypeVDTF D Δ (Γ.extend γs C'') p
                ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
                ((f₀.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs'))) := by
      intro γs hγ
      have hγT : ∀ γ ∈ γs, γ ∉ T_d.boundLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [L, Finset.mem_union]; tauto)
      have hγP : ∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes := fun γ hb hm =>
        hγ.not_mem hb (by simp only [L, Finset.mem_union]; tauto)
      have hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live := fun γ hb hm =>
        hγ.not_mem hb (by
          have := LftCtx.live_sub_lifetimes Γ γ hm
          simp only [Finset.mem_union]; tauto)
      have hγα : ∀ γ ∈ γs, some γ ∉ αs := fun γ hb hm =>
        hγ.not_mem hb (by
          have : γ ∈ (αs.filterMap id).toFinset :=
            List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
          simp only [L, Finset.mem_union]; tauto)
      have hγα' : ∀ γ ∈ γs, some γ ∉ αs' := fun γ hb hm =>
        hγ.not_mem hb (by
          have : γ ∈ (αs'.filterMap id).toFinset :=
            List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
          simp only [L, Finset.mem_union]; tauto)
      have hγτ : ∀ γ ∈ γs, ∀ v ∈ τs, γ ∉ v.allLifetimes := fun γ hb v hv hm =>
        hγ.not_mem hb (by
          have : γ ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
          simp only [L, Finset.mem_union]; tauto)
      have hγτ' : ∀ γ ∈ γs, ∀ v ∈ τs', γ ∉ v.allLifetimes := fun γ hb v hv hm =>
        hγ.not_mem hb (by
          have : γ ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
          simp only [L, Finset.mem_union]; tauto)
      obtain ⟨hfs', hf₀', hcl', hC'⟩ := WfVariance.fnPtr_forall hwv (βs' := γs)
        (hγ.mono fun x hx => by simp only [L, Finset.mem_union] at hx ⊢; tauto)
      obtain ⟨-, hwfs, hwf₀⟩ := Value.WellFormed.fnPtr_at hok.decls hw hγ.1
      have hαE : ∀ (C'' : List LftOptConstraint) l
          (hl : l < (T_d.extendLfts γs).lifetimes.length),
          LftComp (Γ.extend γs C'') ((T_d.extendLfts γs).lifetimes[l]).variance
            ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs γs)
              ((T_d.extendLfts γs).lifetimes[l]).name)
            ((T_d.extendLfts γs).lftArg (T_d.extendArgsOpt αs' γs)
              ((T_d.extendLfts γs).lifetimes[l]).name) := by
        intro C'' l hl
        have hle := Ctx.LeExcept.extend_self Γ (βs := γs) C''
        by_cases hl₀ : l < T_d.lifetimes.length
        · have hget : (T_d.extendLfts γs).lifetimes[l] = T_d.lifetimes[l] := by
            simp only [TypeDecl.extendLfts, List.getElem_append_left hl₀]
          have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
            simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
            exact ⟨_, List.getElem_mem hl₀, rfl⟩
          rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt, if_pos hb,
            if_pos hb]
          refine LftComp.leExcept hle (hα l hl₀) ?_ ?_
          · intro z hz heq
            exact hγα z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
          · intro z hz heq
            exact hγα' z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
        · have hl' : l < T_d.lifetimes.length + γs.length := by
            simpa [TypeDecl.extendLfts] using hl
          have hj : l - T_d.lifetimes.length < γs.length := by omega
          have hget : (T_d.extendLfts γs).lifetimes[l] =
              ⟨γs[l - T_d.lifetimes.length], .invariant⟩ := by
            simp only [TypeDecl.extendLfts,
              List.getElem_append_right (Nat.le_of_not_lt hl₀), List.getElem_map]
          have hmem := List.getElem_mem hj
          rw [hget, TypeDecl.lftArg_extendArgsOpt, TypeDecl.lftArg_extendArgsOpt]
          simp only [if_neg (hγT _ hmem), if_pos hmem]
          exact LftComp.refl_self
      have hgetD : ∀ {ρs : List Value}, (∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.allLifetimes) →
          ∀ γ ∈ γs, ∀ a, γ ∉ ((T_d.tyArg ρs a).getD (.var a)).allLifetimes := by
        intro ρs hρ γ hb a
        cases h : T_d.tyArg ρs a with
        | none => simp [Value.allLifetimes]
        | some v => simpa using hρ γ hb v (TypeDecl.tyArg_some_mem h)
      have hZ : ∀ z ∈ γs.toFinset, z ∉ Γ.live := fun z hz => hγΓ z (List.mem_toFinset.mp hz)
      have hshE : ∀ C'' : List LftOptConstraint,
          VarSharedHypD D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs' :=
        fun C'' j hj => (hτsh j hj).weakenX (Ctx.LeExcept.extend_self Γ C'') hZ
          (fun z hz => hgetD hγτ z (List.mem_toFinset.mp hz) _)
          (fun z hz => hgetD hγτ' z (List.mem_toFinset.mp hz) _)
      have hsubE : ∀ (C'' : List LftOptConstraint) (X : Finset String),
          VarSubHypD D Δ Γ T_d τs τs' X →
          VarSubHypD D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs' X :=
        fun C'' X hX j hj hm => (hX j hj hm).weakenX (Ctx.LeExcept.extend_self Γ C'') hZ
          (fun z hz => hgetD hγτ z (List.mem_toFinset.mp hz) _)
          (fun z hz => hgetD hγτ' z (List.mem_toFinset.mp hz) _)
      have ihc : ∀ (x : Value) (q : Variance) (C'' : List LftOptConstraint), x.nodes < N →
          WfVariance D shared q T_d (x.openBody (γs.map some)) →
          (x.openBody (γs.map some)).WellFormed D T_d.boundTyVarCtx →
          x.ArityOk D → x.noEmptyLifetime →
          SharedVDTF D Δ (Γ.extend γs C'') q
              ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
              ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs') ∧
            (shared = false → VarSubHypD D Δ Γ T_d τs τs' x.tyvars →
              SubtypeVDTF D Δ (Γ.extend γs C'') q
                ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs γs).map LftVar.ofOpt) τs)
                ((x.openBody (γs.map some)).substDecl (T_d.extendLfts γs)
                  ((T_d.extendArgsOpt αs' γs).map LftVar.ofOpt) τs')) := by
        intro x q C'' hxN hxv hxw hxa hxe
        have hN' : (x.openBody (γs.map some)).nodes < N := by
          rw [Value.nodes_openBody]; exact hxN
        have ih := IH _ hN' (Γ := Γ.extend γs C'')
          (WfVariance.extendLfts (γs := γs) _ _ (Nat.lt_succ_self _) hxv)
        have hxa' : (x.openBody (γs.map some)).ArityOk D :=
          (Value.ArityOk.openLft_iff _ x 0).mpr hxa
        have hxe' : (x.openBody (γs.map some)).noEmptyLifetime :=
          Value.noEmptyLifetime_openLft γs x 0 hxe
        have hokE : SubstWfOk D (T_d.extendLfts γs) Δ τs τs' :=
          ⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩
        refine ⟨ih.1 hs (hαE C'') (hshE C'') hokE hxw hxa' hxe', fun hsh hX => ?_⟩
        have hX' := hsubE C'' _ hX
        rw [← Value.tyvars_openLft_eq (γs.map some) x 0] at hX'
        exact (ih.2 hsh) hs (hαE C'') hX' (hshE C'') hokE hxw hxa' hxe'
      refine ⟨hγT, hγP, hcl', fun C'' c hc => ⟨WfVarLft.lftComp (hC' c hc).1.extendLfts (hαE C''),
          WfVarLft.lftComp (hC' c hc).2.extendLfts (hαE C'')⟩,
        fun C'' k hk => ihc fs[k] p.reverse C''
          (by have := Values.nodes_getElem_le fs k hk; omega) (hfs' k hk)
          (hwfs _ (List.getElem_mem hk)) (ha.1.get k hk) (hne.2.1 _ (List.getElem_mem hk)),
        fun C'' => ihc f₀ p C'' (by omega) hf₀' hwf₀ ha.2 hne.2.2⟩
    have hsubF : ∀ k (hk : k < fs.length), fs[k].tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars :=
      fun k hk => by
        simp only [Value.tyvars]
        exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
    have hsubR : f₀.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars := by
      simp only [Value.tyvars]
      exact Finset.subset_union_right
    have hfr : ∀ {γs : List Lifetime} {A B : Finset Lifetime},
        Fresh n γs (L ∪ Γ.lifetimes ∪ A ∪ B) → Fresh n γs (L ∪ Γ.lifetimes) :=
      fun h => h.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
    cases p with
    | covariant =>
        refine ⟨.covariant (SharedDTF.fnPtr_substDeclD L hok.closed hok.closed' fun γs hγ => ?_),
          fun hsh hX => .covariant (SubtypeDTF.fnPtr_substDeclD L hok.closed hok.closed'
            fun γs hγ => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_contra, (ihf₀ _).1.out_cov⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX.mono (hsubF k hk))).out_contra,
            ((ihf₀ _).2 hsh (hX.mono hsubR)).out_cov⟩
    | contravariant =>
        refine ⟨.contravariant (SharedDTF.fnPtr_substDeclD L hok.closed' hok.closed
            fun γs hγ => ?_),
          fun hsh hX => .contravariant (SubtypeDTF.fnPtr_substDeclD L hok.closed' hok.closed
            fun γs hγ => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_cov, (ihf₀ _).1.out_contra⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX.mono (hsubF k hk))).out_cov,
            ((ihf₀ _).2 hsh (hX.mono hsubR)).out_contra⟩
    | invariant =>
        refine ⟨.invariant (SharedDTF.fnPtr_substDeclD L hok.closed hok.closed' fun γs hγ => ?_)
            (SharedDTF.fnPtr_substDeclD L hok.closed' hok.closed fun γs hγ => ?_),
          fun hsh hX => .invariant
            (SubtypeDTF.fnPtr_substDeclD L hok.closed hok.closed' fun γs hγ => ?_)
            (SubtypeDTF.fnPtr_substDeclD L hok.closed' hok.closed fun γs hγ => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.2, (ihf₀ _).1.out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.1, (ihf₀ _).1.out_inv.2⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX.mono (hsubF k hk))).out_inv.2,
            ((ihf₀ _).2 hsh (hX.mono hsubR)).out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := gen γs (hfr hγ)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX.mono (hsubF k hk))).out_inv.1,
            ((ihf₀ _).2 hsh (hX.mono hsubR)).out_inv.2⟩
  refine ⟨?_, ?_⟩
  · intro _ _ _ _ hs hα hτsh hok hw ha hne
    exact (key hs hα hτsh hok hw ha hne).1
  · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
    exact (key hs hα hτsh hok hw ha hne).2 hsh hτ

private theorem WfVariance.substDeclBothD_nodes {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (N : Nat) (τ : Value), τ.nodes < N → SubstDeclBothStmtD D Δ τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ T_d shared p h
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := fun hs => IH τ_p (by omega) (Γ := Γ) (hp hs)
      have ihc := IH τ_c (by omega) (Γ := Γ) hc
      have ihf := IH τ_f (by omega) (Γ := Γ) hf
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedVDTF.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (Value.compat_substDecl hok hw.2.2.1)
          (ihc.1 hs hα hτsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.1 hs hα hτsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeVDTF.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          ((ihp hsh).2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            hτsh hok hw.2.2.1 ha.1 hne.2.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            hτsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            hτsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp
      have ihf := IH τ_f (by omega) (Γ := Γ) hf
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedVDTF.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.1 hs hα hτsh hok hw.2.1 ha.1 hne.2.2.1)
          (ihf.1 hs hα hτsh hok hw.2.2.1 ha.2 hne.2.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeVDTF.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hw.2.1 ha.1
            hne.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hw.2.2.1 ha.2
            hne.2.2.2)
  | lit heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SharedVDTF.refl_self
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeVDTF.refl_self
  | bot heq =>
      subst heq
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ hok hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SharedVDTF.botV (Value.compat_substDecl hok hwfτ)
      · intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeVDTF.botV (Value.compat_substDecl hok hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ hτsh _ _ _ _
        simp only [Value.substDecl]
        exact SharedVDTF.of_le hle (hτsh i hi)
      · intro _ _ _ _ _ _ _ hτ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeVDTF.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), _ := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (hvs i hi)
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SharedVDTF.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').1 hs hα hτsh
          hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.tuple_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.tupleV (by simp) ?_
        intro i hi
        have hi' : i < vs.length := by simpa using hi
        simp only [List.getElem_map]
        exact (ih i hi').2 hsh hs hα
          (hτ.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
          hτsh hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      exact WfVariance.substDeclBothD_fnPtr IH hN (.fnPtr rfl hfr₀ hfs hf₀ hcl₀ hC₀)
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH v₀ (by omega) (Γ := Γ) hv₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.boxV (ih.1 hs hα hτsh hok hwfτ haτ hne)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.boxV (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          hτsh hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp
      have ihc := IH τ_c (by omega) (Γ := Γ) hc
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.mutBorrowV (hℓ.lftComp hα)
          (ihp.1 hs hα hτsh hok hwfτ.2.1 haτ.1 hne.2.1)
          (ihc.1 hs hα hτsh hok hwfτ.2.2.1 haτ.2 hne.2.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.mutBorrowV (hℓ.lftComp hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hτsh hok hwfτ.2.1
            haτ.1 hne.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hτsh hok hwfτ.2.2.1
            haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hs hα hτsh hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα _ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.mutLoanV (hℓ.lftComp hα)
          (ih.1 hs hα hτsh hok hwfτ.1 haτ hne.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.mutLoanV (hℓ.lftComp hα)
          (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ.1 haτ
            hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrLoanV (ih.1 hs hα hτsh hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.shrLoanV (hℓ.lftComp hα)
          (ih.2 rfl hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) hτsh hok hwfτ.1 haτ
            hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrLoanV (ih.1 hs hα hτsh hok hwfτ.1 haτ hne.2)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), _ := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (hts j hj)
      refine ⟨?_, ?_⟩
      · intro αs αs' τs τs' hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
        refine SharedVDTF.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hs hα hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
      · intro hsh αs αs' τs τs' hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.adt_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, hαLC⟩ := hwfτ
        have heq := hd.unique hd'
        subst U_d'
        obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
        have heq := hd.unique hd'
        subst U_d'
        simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
        refine SubtypeVDTF.adt hd (by simp) ?_ (by simp) ?_
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 hsh hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hτsh hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), _ := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (hυs k hk)
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SharedVDTF.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').1 hs hα hτsh
            hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.consV (by simp) ?_ (by simp) ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').2 hsh hs hα
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hτsh hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))

theorem WfVariance.substDeclBothD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) :
    SubstDeclSharedStmtD D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmtD D Δ Γ T_d p τ) :=
  WfVariance.substDeclBothD_nodes (τ.nodes + 1) τ (Nat.lt_succ_self _) h

private theorem SubtypeVDTF.toShared {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {τ τ' : Value} (h : SubtypeVDTF D Δ Γ p τ τ')
    (h₀ : τ.WellFormedL D Δ) (h₁ : τ'.WellFormedL D Δ) (hc₀ : τ.Closed := by lcv_close)
    (hc₁ : τ'.Closed := by lcv_close) : SharedVDTF D Δ Γ p τ τ' := by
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
    hsub hsh hok hwff (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

/-- **Deep trans-free declared-field-type transport** (shared). -/
theorem TypeDecl.fieldTypes_sharedDTF {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} (hcons : T_d.Consistent) (hvar : T_d.WfVarianceCond D)
    (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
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
  have hsh : VarSharedHypD D Δ Γ T_d τs τs' := fun j hj =>
    TypeDecl.tyArg_bridgeSharedAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' => hτ j hj')
  exact (hwf.substDeclBothD.1 hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh hok hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

end BorrowCheck.BC

end
