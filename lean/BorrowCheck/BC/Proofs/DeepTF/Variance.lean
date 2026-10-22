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
public import BorrowCheck.BC.Proofs.DeepTF.ReplaceDead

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
      SharedVDTF D Δ Γ (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), U_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.adt U (αs.map LftVar.ofOpt) τs) (.adt U (αs'.map LftVar.ofOpt) τs') := by
  have hcall' := Value.Callable.adtArgs_symm hlenτ hcall
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hα hlenτ hτ hcall w' w)
  · refine .contravariant (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ hcall' w w')
    · intro i hi
      exact LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SharedVDTF.of_reverse (hτ j (by omega))
  · refine .invariant (.adt rfl rfl hd hlenα ?_ hlenτ ?_ hcall w' w)
      (.adt rfl rfl hd hlenα.symm ?_ hlenτ.symm ?_ hcall' w w')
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
    (hc : SharedVDTF D Δ Γ p τ_c τ'_c)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases p
  · exact .covariant (.mutBorrow rfl rfl hlft hp.out_contra hc.out_cov wp')
  · exact .contravariant (.mutBorrow rfl rfl hlft hp.out_cov hc.out_contra wp)
  · exact .invariant
      (.mutBorrow rfl rfl hlft.2 hp.out_inv.2 hc.out_inv.1 wp')
      (.mutBorrow rfl rfl hlft.1 hp.out_inv.1 hc.out_inv.2 wp)

private theorem SharedVDTF.resLoanV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hα : LftComp Γ p α α') (hβ : LftComp Γ p.reverse β β')
    (hp : Compat D τ_p τ'_p)
    (hc : SharedVDTF D Δ Γ p τ_c τ'_c) (hf : SharedVDTF D Δ Γ p τ_f τ'_f)
    (wp : τ_p.WellFormed D Δ) (wp' : τ'_p.WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resLoan rfl rfl hα hβ hp hc.out_cov hf.out_cov wp')
  | contravariant =>
      exact .contravariant (.resLoan rfl rfl hα hβ hp.symm hc.out_contra hf.out_contra wp)
  | invariant =>
      exact .invariant
        (.resLoan rfl rfl hα.2 hβ.1 hp hc.out_inv.1 hf.out_inv.1 wp')
        (.resLoan rfl rfl hα.1 hβ.2 hp.symm hc.out_inv.2 hf.out_inv.2 wp)

private theorem SharedVDTF.resBorrowV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hα : LftComp Γ p.reverse α α') (hβ : LftComp Γ p β β')
    (hp : SharedVDTF D Δ Γ p τ_p τ'_p) (hf : SharedVDTF D Δ Γ p.reverse τ_f τ'_f)
    (wf : τ_f.WellFormed D Δ) (wf' : τ'_f.WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f) := by
  cases p with
  | covariant => exact .covariant (.resBorrow rfl rfl hα hβ hp.out_cov hf.out_contra wf')
  | contravariant => exact .contravariant (.resBorrow rfl rfl hα hβ hp.out_contra hf.out_cov wf)
  | invariant =>
      exact .invariant (.resBorrow rfl rfl hα.1 hβ.2 hp.out_inv.1 hf.out_inv.2 wf')
        (.resBorrow rfl rfl hα.2 hβ.1 hp.out_inv.2 hf.out_inv.1 wf)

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
    (h : ∀ k (hk : k < υs.length), SharedVDTF D Δ Γ p υs[k] υs'[k])
    (w : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (w' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.cons U n τs υs) (.cons U n τs' υs') := by
  cases p with
  | covariant =>
      exact .covariant (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_cov) w')
  | contravariant =>
      exact .contravariant (.cons rfl rfl hlenτ.symm
        (fun j hj => (hτ j (by omega)).symm) hlen.symm
        (fun k hk => (h k (by omega)).out_contra) w)
  | invariant =>
      exact .invariant
        (.cons rfl rfl hlenτ hτ hlen (fun k hk => (h k hk).out_inv.1) w')
        (.cons rfl rfl hlenτ.symm (fun j hj => (hτ j (by omega)).symm)
          hlen.symm (fun k hk => (h k (by omega)).out_inv.2) w)

private theorem SharedVDTF.botV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (hc : Compat D a b) (wa : a.WellFormed D Δ) (wb : b.WellFormed D Δ) :
    SharedVDTF D Δ Γ p (.bot a) (.bot b) :=
  SharedVDTF.of_both
    (.bot rfl rfl (Compat.bot rfl hc) wb)
    (.bot rfl rfl (Compat.bot rfl (Compat.symm hc)) wa)


/-! ### Regular to shared -/

/-- The opened components of a function pointer whose free lifetimes are mapped by `g`
    are closed and well formed. -/
theorem Value.fnPtr_mapOpt_open_wf {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (g : Option Lifetime → Option Lifetime)
    (hc : (Value.fnPtr n C τs τ).Closed) (hw : (Value.fnPtr n C τs τ).WellFormedL D Δ)
    {βs : List Lifetime} (hβ : βs.length = n) :
    (∀ τ₀ ∈ τs, ((τ₀.mapOptLifetimes g).openBody (βs.map some)).Closed ∧
        ((τ₀.mapOptLifetimes g).openBody (βs.map some)).WellFormedL D Δ) ∧
      ((τ.mapOptLifetimes g).openBody (βs.map some)).Closed ∧
        ((τ.mapOptLifetimes g).openBody (βs.map some)).WellFormedL D Δ := by
  have he : (Value.fnPtr n C τs τ).mapOptLifetimes g = Value.fnPtr n
      (LftVarConstraint.mapFree g C) (τs.map (Value.mapOptLifetimes g))
      (τ.mapOptLifetimes g) := by
    simp [Value.mapOptLifetimes]
  have hcm := (Value.closedIn_mapOptLifetimes_iff g (Value.fnPtr n C τs τ) (A := [])).mpr hc
  have hwm := (Value.WellFormedL.mapOptLifetimes_iff hD _ g hc).mpr hw
  rw [he] at hcm hwm
  obtain ⟨hcl, hclr⟩ := Value.fnPtr_openBody_closed hcm hβ
  obtain ⟨-, hws, hwr⟩ := Value.WellFormedL.fnPtr_open hD hwm hcm (βs.map some) (by simp [hβ])
  exact ⟨fun τ₀ h₀ => ⟨hcl _ (List.mem_map_of_mem h₀), hws _ (List.mem_map_of_mem h₀)⟩,
    hclr, hwr⟩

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
    intros; rename_i he₀ he₁ hle _ _ hwN ihp ihc _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1)
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2) hwN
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
    intros; rename_i he₀ he₁ hα hβ hp _ _ hwN _ ihc ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.toSubtype.toCompatRec hD hw₁.2.2.1).symm
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2) hwN
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ hwN ihp ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2) hwN
  case resLoanLeft =>
    intros; rename_i he hpc hcf _ _ _ _ hwN ih _ _ hw₀ hw₁
    subst he
    exact .resLoanLeft rfl hpc hcf
      (ih (by lcv_close) (by lcv_close)
        (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₀).2.2.2.2) hw₁)
      (.inr ⟨_, Compat.refl rfl, hwN⟩)
  case resBorrowLeft =>
    intros; rename_i he hd _ ih _ _ hw₀ hw₁
    subst he
    have hr := Value.WellFormedL.resBorrow_iff.mp hw₀
    exact .resBorrowLeft rfl hd
      (ih (by lcv_close) (by lcv_close) (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) hw₁)
  case resLoanRight =>
    intros; rename_i he hd hpc hcf _ hwp hwc ih _ _ hw₀ hw₁
    subst he
    exact .resLoanRightF rfl hd hpc hcf
      (ih (by lcv_close) (by lcv_close) hw₀
        (Value.WellFormedL.mutLoan_iff.mpr (Value.WellFormedL.resLoan_iff.mp hw₁).2.2.2.2)) hwp hwc
  case resBorrowRight =>
    intros; rename_i he _ _ ih _ _ hw₀ hw₁
    subst he
    have hr := Value.WellFormedL.resBorrow_iff.mp hw₁
    exact .resBorrowRightF rfl
      (ih (by lcv_close) (by lcv_close) hw₀
        (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩))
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
    intros; rename_i he₀ he₁ _ hc hwN _ _ _ _
    exact .bot he₀ he₁ hc.symm hwN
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
    intros; rename_i he₀ he₁ hd hlenα hl hlenτ _ hcall hwN' hwN ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hl hlenτ
      (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega)))) hcall hwN' hwN
  case cons =>
    intros; rename_i he₀ he₁ hlenτ hc hlenυ _ hwN' ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [Value.WellFormedL.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hc hlenυ
      (fun k hk => ih k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (hw₁.2.2 _ (List.getElem_mem (by omega)))) hwN'
  case consAdt =>
    intros; rename_i he₀ he₁ hd hlenα hlenτ hc hcs hwf hn hf hlenυ _ ih _ _ hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormedL.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hc hcs hwf hn rfl hlenυ
      (fun k hk => ih k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
    intros; rename_i he₀ he₁ hd hlenα hone hlenτ hc hf hlenυ _ hcN hwN hwN' ih _ _ hw₀ hw₁
    subst he₀; subst he₁; subst hf
    rw [Value.WellFormedL.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hc rfl hlenυ
      (fun k hk => ih k hk (by lcv_close) (by lcv_close)
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega)))) hcN hwN hwN'
  case adtStructAdt =>
    intros; rename_i he₀ he₁ hd hone hlenα hlenα' hlenτ hc hcs hwf _ hcN hwN ih _ _ hw₀ hw₁
    subst he₀; subst he₁
    exact .adtStructAdt rfl rfl hd hone hlenα hlenα' hlenτ hc hcs hwf
      (fun k hk => ih k hk (by lcv_close) (by lcv_close)
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk))) hcN hwN
  case fnPtr =>
    intro Γ Α v₀ v₁ n C C' τs τs' τ τ' he₀ he₁ hcs hcs' hlen L hc _ _ hwN ihs ih hc₀ hc₁ hw₀ hw₁
    subst he₀ he₁
    refine .fnPtr rfl rfl hcs hcs' hlen L hc (fun γ hγ βs hfr k hk => ?_) (fun γ hγ βs hfr => ?_)
      hwN
    · obtain ⟨h₀, -⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₀ hw₀ hfr.1
      obtain ⟨h₁, -⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₁ hw₁ hfr.1
      exact ihs γ hγ βs hfr k hk (h₁ _ (List.getElem_mem _)).1 (h₀ _ (List.getElem_mem hk)).1
        (h₁ _ (List.getElem_mem _)).2 (h₀ _ (List.getElem_mem hk)).2
    · obtain ⟨-, h₀⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₀ hw₀ hfr.1
      obtain ⟨-, h₁⟩ := Value.fnPtr_mapOpt_open_wf hD (Γ.substDead γ) hc₁ hw₁ hfr.1
      exact ih γ hγ βs hfr h₀.1 h₁.1 h₀.2 h₁.2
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

/-- The binder-indexed shared-subtyping hypothesis on the type arguments of the type
    variables in `X` (those outside the layout annotations: a variable occurring only in an
    annotation may be instantiated by a type with loans, which `replace_dead` does not
    transport). -/
def VarSharedHypD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (τs τs' : List Value) (X : Finset String) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X →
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

private theorem VarSharedHypD.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X Y : Finset String} (h : VarSharedHypD D Δ Γ T_d τs τs' X)
    (hXY : Y ⊆ X) : VarSharedHypD D Δ Γ T_d τs τs' Y :=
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
    VarSharedHypD D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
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
    VarSharedHypD D Δ Γ T_d τs τs' τ.tyvars →
    SubstWfOkC D T_d Δ τs τs' →
    τ.WellFormed D T_d.tyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeVDTF D Δ Γ p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-! ### Function pointers instantiated at two argument lists (deep forms) -/

/-- The premises of the old-shape comparison of two instantiations of a declared function
    pointer at one opening `γ⃗`, in the context `X` (proof-only): the opened components are
    compared at the extended declaration, in `X` extended with the target's constraints,
    and the endpoints of each constraint are compared. -/
def FnPrem (P : LftCtx → Value → Value → Prop) (X : LftCtx) (T : TypeDecl) (n : Nat)
    (C : List LftVarConstraint) (fs : List Value) (f₀ : Value)
    (αs αt : List (Option Lifetime)) (τs τt : List Value) (γs : List Lifetime) : Prop :=
  (∀ γ ∈ γs, γ ∉ T.boundLifetimes) ∧
  (∀ γ ∈ γs, γ ∉ (Value.fnPtr n C fs f₀).allLifetimes) ∧
  LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
  (∀ c ∈ LftVarConstraint.openFree (γs.map some) C,
    LftLe (X.extend γs (fnCx T C γs αt))
      (c.shorter.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αs γs)))
      (c.shorter.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αt γs))) ∧
    LftLe (X.extend γs (fnCx T C γs αt))
      (c.longer.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αt γs)))
      (c.longer.bind ((T.extendLfts γs).lftArg (T.extendArgsOpt αs γs)))) ∧
  (∀ k (hk : k < fs.length),
    P (X.extend γs (fnCx T C γs αt)) (fnFx T fs[k] γs αt τt) (fnFx T fs[k] γs αs τs)) ∧
  P (X.extend γs (fnCx T C γs αt)) (fnFx T f₀ γs αs τs) (fnFx T f₀ γs αt τt)

/-- **Function pointers instantiated at two argument lists, deep forms** (any judgement `P`
    with the shape of the function-pointer premises). With `η⃗` the free lifetimes of the
    pointer that are not binders of `T_d`, the premises of the FnPtr rule at a fresh `γ`
    (components after `replace_dead(Γ, γ, ·)`, in `Γ.freshBelow γ`) are the old-shape
    premises (`FnPrem`) of the instantiations at the replaced arguments
    (`Value.substDecl_mapOpt_repl`), in `T_d` extended by `η⃗`. -/
theorem fnPtr_substDecl_prems (P : LftCtx → Value → Value → Prop) {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value}
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime) (γ : Lifetime) (βs : List Lifetime)
    (hprem : FnPrem P (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
      (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) βs) :
    let v₀ := (Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs
    let v₁ := (Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt
    ∀ {C₀ C₁ : List LftVarConstraint} {τs₀ τs₁ : List Value} {τ₀ τ₁ : Value},
      v₀ = .fnPtr n C₀ τs₀ τ₀ → v₁ = .fnPtr n C₁ τs₁ τ₁ →
      (LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)) ∧
        LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₀)) ∧
        ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁))).SatisfiesList
          (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C₀))) ∧
      (∀ k (hk : k < τs₀.length) (hk' : k < τs₁.length),
        P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
            (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
          ((τs₁[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
          ((τs₀[k].mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))) ∧
      P ((Γ.freshBelow γ).extend βs (LftVarConstraint.openFree (βs.map some)
          (LftVarConstraint.mapFree (Γ.substDead γ) C₁)))
        ((τ₀.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some))
        ((τ₁.mapOptLifetimes (Γ.substDead γ)).openBody (βs.map some)) := by
  intro v₀ v₁ C₀ C₁ τs₀ τs₁ τ₀ τ₁ he₀ he₁
  obtain ⟨hT, hγ, hcl, hlft, hargs, hret⟩ := hprem
  -- the replaced pointers are the instantiations at the replaced arguments
  have hpieces : ∀ {as : List (Option Lifetime)} {ts : List Value} {C' : List LftVarConstraint}
      {τs' : List Value} {τ' : Value},
      (Value.fnPtr n C fs f₀).substDecl T_d (as.map LftVar.ofOpt) ts = .fnPtr n C' τs' τ' →
      LftVarConstraint.mapFree (Γ.substDead γ) C' =
          (T_d.extendLfts ηs).substConstraints
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0))) C ∧
        τs'.map (Value.mapOptLifetimes (Γ.substDead γ)) =
          fs.map (fun x => x.substDecl (T_d.extendLfts ηs)
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0)))
            ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0))) ∧
        τ'.mapOptLifetimes (Γ.substDead γ) =
          f₀.substDecl (T_d.extendLfts ηs)
            (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map
              (·.map (LftVar.shift 0)))
            ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0)) := by
    intro as ts C' τs' τ' he
    have h := Value.substDecl_mapOpt_repl (ηs := ηs) (Γ.substDead γ) hne hS as ts
    rw [he, Value.substDecl_fnPtr_eq] at h
    simp only [Value.mapOptLifetimes] at h
    injection h with _ hC hfs hf
    exact ⟨hC, hfs, hf⟩
  obtain ⟨hC₀, hfs₀, hf₀⟩ := hpieces he₀
  obtain ⟨hC₁, hfs₁, hf₁⟩ := hpieces he₁
  have hcs' : ∀ v ∈ τs.map (Value.mapOptLifetimes (Γ.substDead γ)), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff _ u).mpr (hcs u hu)
  have hct' : ∀ v ∈ τt.map (Value.mapOptLifetimes (Γ.substDead γ)), v.Closed := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff _ u).mpr (hct u hu)
  obtain ⟨hCx₀, hcl₀, hfx₀, hfr₀⟩ := fnPtr_inst_rw hT hγ hcl (T_d.replArgs ηs (Γ.substDead γ) αs) hcs'
  obtain ⟨hCx₁, hcl₁, hfx₁, hfr₁⟩ := fnPtr_inst_rw hT hγ hcl (T_d.replArgs ηs (Γ.substDead γ) αt) hct'
  have hcomp : ∀ {τs' : List Value} {as : List (Option Lifetime)} {ts : List Value}
      (hm : τs'.map (Value.mapOptLifetimes (Γ.substDead γ)) =
        fs.map (fun x => x.substDecl (T_d.extendLfts ηs)
          (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0))))
      (k : Nat) (hk : k < τs'.length) (hk' : k < fs.length),
      τs'[k].mapOptLifetimes (Γ.substDead γ) =
        fs[k].substDecl (T_d.extendLfts ηs)
          (((T_d.replArgs ηs (Γ.substDead γ) as).map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
          ((ts.map (Value.mapOptLifetimes (Γ.substDead γ))).map (Value.shiftLft 0)) := by
    intro τs' as ts hm k hk hk'
    have h := congrArg (fun l => l[k]?) hm
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk',
      Option.map_some, Option.some.injEq] at h
    exact h
  have hlen₀ : τs₀.length = fs.length := by simpa using congrArg List.length hfs₀
  have hlen₁ : τs₁.length = fs.length := by simpa using congrArg List.length hfs₁
  refine ⟨⟨?_, ?_, ?_⟩, fun k hk hk' => ?_, ?_⟩
  · rw [hC₁]; exact hcl₁
  · rw [hC₀]; exact hcl₀
  · rw [hC₀, hC₁, hCx₀, hCx₁]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have hsat := LftCtx.extend_satisfies_of_mem (Γ.freshBelow γ) βs
      (List.mem_map_of_mem (f := LftOptConstraint.substArgs ((T_d.extendLfts ηs).extendLfts βs)
        ((T_d.extendLfts ηs).extendArgsOpt (T_d.replArgs ηs (Γ.substDead γ) αt) βs)) hc₀)
    exact .trans (.trans (hlft c₀ hc₀).1 hsat) (hlft c₀ hc₀).2
  · have hkf : k < fs.length := hlen₀ ▸ hk
    rw [hC₁, hCx₁, hcomp hfs₁ k hk' hkf, hcomp hfs₀ k hk hkf, hfx₁ _ (List.getElem_mem hkf),
      hfx₀ _ (List.getElem_mem hkf)]
    exact hargs k hkf
  · rw [hC₁, hCx₁, hf₀, hf₁, hfr₀, hfr₁]
    exact hret

/-- The deep, cofinite counterpart of `SharedSubtype.fnPtr_substDecl`: the premises of
    `SharedSubtype-FnPtr` at a fresh `γ` are the old-shape premises (`FnPrem`) of the
    instantiations at the replaced arguments, in `Γ.freshBelow γ`
    (`fnPtr_substDecl_prems`). -/
theorem SharedDTF.fnPtr_substDeclD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime)
    (hc₀ : ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hc₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).Callable D Δ)
    (hw₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).WellFormed D Δ)
    (hprem : ∀ γ, γ ∉ L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes → ∀ γs,
      Fresh n γs (L ∪ (Γ.freshBelow γ).lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      FnPrem (SharedDTF D Δ) (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs f₀
        (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) γs) :
    SharedDTF D Δ Γ ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  refine SharedDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
    (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hc₀ hc₁ (by simp) L
    (fun γ hγ βs hfr => ?_) (fun γ hγ βs hfr k hk => ?_) (fun γ hγ βs hfr => ?_) hw₁
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).1
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).2.1
      k hk (by simpa using hk)
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).2.2

/-- `SharedDTF.fnPtr_substDeclD`, for regular subtyping. -/
theorem SubtypeDTF.fnPtr_substDeclD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    {αs αt : List (Option Lifetime)} {τs τt : List Value} (L : Finset Lifetime)
    (hcs : ∀ v ∈ τs, v.Closed) (hct : ∀ v ∈ τt, v.Closed) {ηs : List Lifetime}
    (hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime)
    (hc₀ : ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).Callable D Δ)
    (hc₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).Callable D Δ)
    (hw₁ : ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).WellFormed D Δ)
    (hprem : ∀ γ, γ ∉ L ∪ Γ.lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes → ∀ γs,
      Fresh n γs (L ∪ (Γ.freshBelow γ).lifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs).allLifetimes ∪
        ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt).allLifetimes) →
      FnPrem (fun X a b => SubtypeDTF D Δ X ∅ a b) (Γ.freshBelow γ) (T_d.extendLfts ηs) n C fs
        f₀ (T_d.replArgs ηs (Γ.substDead γ) αs) (T_d.replArgs ηs (Γ.substDead γ) αt)
        (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
        (τt.map (Value.mapOptLifetimes (Γ.substDead γ))) γs) :
    SubtypeDTF D Δ Γ Α ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
      ((Value.fnPtr n C fs f₀).substDecl T_d (αt.map LftVar.ofOpt) τt) := by
  refine SubtypeDTF.fnPtr (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)
    (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) hc₀ hc₁ (by simp) L
    (fun γ hγ βs hfr => ?_) (fun γ hγ βs hfr k hk => ?_) (fun γ hγ βs hfr => ?_) hw₁
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).1
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).2.1
      k hk (by simpa using hk)
  · exact (fnPtr_substDecl_prems _ hcs hct hS hne γ βs (hprem γ hγ βs hfr)
      (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _) (Value.substDecl_fnPtr_eq _ _ _ _ _ _ _)).2.2

/-- Both halves of variance soundness, for every context and declaration. -/
def SubstDeclBothStmtD (D : DeclCtx) (Δ : TyVarCtx) (τ : Value) : Prop :=
  ∀ {Γ : LftCtx} {T_d : TypeDecl} {shared : Bool} {p : Variance},
    WfVariance D shared p T_d τ → τ.OutermostCS D T_d.tyVarCtx →
    SubstDeclSharedStmtD D Δ Γ T_d p τ ∧ (shared = false → SubstDeclStmtD D Δ Γ T_d p τ)

/-! ### Transport of the argument hypotheses along `replace_dead` (R4) -/

theorem TypeDecl.tyArg_isSome_of_lt {T_d : TypeDecl} {τs : List Value} {j : Nat}
    (hj : j < T_d.typeVars.length) (hlen : T_d.typeVars.length = τs.length) :
    ∃ v, T_d.tyArg τs (T_d.typeVars[j]).name = some v := by
  unfold TypeDecl.tyArg
  cases h : T_d.typeVars.findIdx? (fun b => b.name = (T_d.typeVars[j]).name) with
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at h
      simpa using h _ (List.getElem_mem hj)
  | some k =>
      have hk : k < τs.length := hlen ▸ (List.findIdx?_eq_some_iff_getElem.mp h).1
      exact ⟨τs[k], by simp [List.getElem?_eq_getElem hk]⟩

/-- The shared hypothesis on the arguments at `Callable` type variables, along
    `replace_dead(Γ, γ, ·)` (`SharedVDTF.replaceDead`). -/
theorem VarSharedHypD.replaceDead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String} (h : VarSharedHypD D Δ Γ T_d τs τs' X)
    (hX : ∀ a ∈ X, TyVarCallable T_d.tyVarCtx a) (hok : SubstWfOkC D T_d Δ τs τs')
    {γ : Lifetime} (hγ : γ ∉ Γ.lifetimes) (hγs : ∀ v ∈ τs, γ ∉ v.allLifetimes)
    (hγs' : ∀ v ∈ τs', γ ∉ v.allLifetimes) (ηs : List Lifetime) :
    VarSharedHypD D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X := by
  intro j hj hm
  have hj' : j < T_d.typeVars.length := hj
  show SharedVDTF D Δ (Γ.freshBelow γ) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt,
    Option.getD_map_mapOpt]
  obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len
  obtain ⟨v', hv'⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len'
  have hm' : (T_d.typeVars[j]'hj').name ∈ X := hm
  have hc := hok.callable _ (hX _ hm')
  have hc' := hok.callable' _ (hX _ hm')
  have h₀ := h j hj' hm'
  rw [hv, Option.getD_some] at hc h₀ ⊢
  rw [hv', Option.getD_some] at hc' h₀ ⊢
  exact SharedVDTF.replaceDead hok.decls h₀
    (fresh_join hγ (hγs v (TypeDecl.tyArg_some_mem hv)) (hγs' v' (TypeDecl.tyArg_some_mem hv')))
    hc hc' (hok.argsWF v (TypeDecl.tyArg_some_mem hv)) (hok.argsWF' v' (TypeDecl.tyArg_some_mem hv'))

/-- `VarSharedHypD.replaceDead`, for regular subtyping. -/
theorem VarSubHypD.replaceDead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {τs τs' : List Value} {X : Finset String} (h : VarSubHypD D Δ Γ T_d τs τs' X)
    (hX : ∀ a ∈ X, TyVarCallable T_d.tyVarCtx a) (hok : SubstWfOkC D T_d Δ τs τs')
    {γ : Lifetime} (hγ : γ ∉ Γ.lifetimes) (hγs : ∀ v ∈ τs, γ ∉ v.allLifetimes)
    (hγs' : ∀ v ∈ τs', γ ∉ v.allLifetimes) (ηs : List Lifetime) :
    VarSubHypD D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
      (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
      (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) X := by
  intro j hj hm
  have hj' : j < T_d.typeVars.length := hj
  show SubtypeVDTF D Δ (Γ.freshBelow γ) (T_d.typeVars[j]).variance
    ((T_d.tyArg (τs.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
    ((T_d.tyArg (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (T_d.typeVars[j]).name).getD
      (.var (T_d.typeVars[j]).name))
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt,
    Option.getD_map_mapOpt]
  obtain ⟨v, hv⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len
  obtain ⟨v', hv'⟩ := TypeDecl.tyArg_isSome_of_lt hj' hok.len'
  have hm' : (T_d.typeVars[j]'hj').name ∈ X := hm
  have hc := hok.callable _ (hX _ hm')
  have hc' := hok.callable' _ (hX _ hm')
  have h₀ := h j hj' hm'
  rw [hv, Option.getD_some] at hc h₀ ⊢
  rw [hv', Option.getD_some] at hc' h₀ ⊢
  exact SubtypeVDTF.replaceDead hok.decls h₀
    (fresh_join hγ (hγs v (TypeDecl.tyArg_some_mem hv)) (hγs' v' (TypeDecl.tyArg_some_mem hv')))
    hc hc' (hok.argsWF v (TypeDecl.tyArg_some_mem hv)) (hok.argsWF' v' (TypeDecl.tyArg_some_mem hv'))

/-- The side conditions on the arguments survive a map of their lifetimes. -/
theorem SubstWfOkC.mapOpt {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx} {τs τs' : List Value}
    (hok : SubstWfOkC D T_d Δ τs τs') (g : Option Lifetime → Option Lifetime)
    (ηs : List Lifetime) :
    SubstWfOkC D (T_d.extendLfts ηs) Δ (τs.map (Value.mapOptLifetimes g))
      (τs'.map (Value.mapOptLifetimes g)) := by
  have hwl : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.WellFormed D Δ) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.WellFormedL D Δ := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact ((h u hu).mapOpt hok.decls g).toL
  have hwf : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.WellFormed D Δ) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.WellFormed D Δ := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (h u hu).mapOpt hok.decls g
  have hcl : ∀ {ρs : List Value}, (∀ v ∈ ρs, v.Closed) →
      ∀ v ∈ ρs.map (Value.mapOptLifetimes g), v.Closed := by
    intro ρs h v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    exact (Value.closedIn_mapOptLifetimes_iff g u).mpr (h u hu)
  have hcall : ∀ {ρs : List Value}, VarCallableHyp D Δ T_d ρs →
      VarCallableHyp D Δ (T_d.extendLfts ηs) (ρs.map (Value.mapOptLifetimes g)) := by
    intro ρs h a ha
    show ((T_d.tyArg (ρs.map (Value.mapOptLifetimes g)) a).getD (.var a)).Callable D Δ
    rw [TypeDecl.tyArg_map_ext, Option.getD_map_mapOpt]
    exact (h a ha).mapOpt g
  refine ⟨⟨hok.decls, (List.length_map _).symm ▸ hok.len, (List.length_map _).symm ▸ hok.len',
    hwl hok.argsWF,
    hwl hok.argsWF', ?_, hcl hok.closed, hcl hok.closed'⟩, hcall hok.callable,
    hcall hok.callable', hwf hok.argsWF, hwf hok.argsWF'⟩
  simp only [List.map_map, Function.comp_def, Value.shape_mapOptLifetimes]
  exact hok.shape

/-- The old-shape premises of the function-pointer case of `WfVariance.substDeclBothD_nodes`
    in a context `Γ`: the components are compared opened, at the extended declaration, at
    every opening fresh for the arguments. -/
private theorem WfVariance.substDeclBothD_fnPtrAt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    (IH : ∀ τ : Value, τ.nodes < N → SubstDeclBothStmtD D Δ τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hN : (Value.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {p : Variance} (hwv : WfVariance D shared p T_d (.fnPtr n C fs f₀))
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hs : τs.map Value.shape = τs'.map Value.shape)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : VarSharedHypD D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars)
    (hok : SubstWfOkC D T_d Δ τs τs')
    (hw : (Value.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx)
    (ha : (Value.fnPtr n C fs f₀).ArityOk D)
    (hne : (Value.fnPtr n C fs f₀).noEmptyLifetime) :
    let L : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset
    ∀ γs, Fresh n γs (L ∪ Γ.lifetimes) →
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
  simp only [Value.nodes] at hN
  intro L
  simp only [Value.ArityOk] at ha
  simp only [Value.noEmptyLifetime] at hne
  have hsubF : ∀ k (hk : k < fs.length), fs[k].tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars :=
    fun k hk => by
      simp only [Value.tyvars]
      exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
  have hsubR : f₀.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars := by
    simp only [Value.tyvars]
    exact Finset.subset_union_right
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
      VarSharedHypD D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs'
        (Value.fnPtr n C fs f₀).tyvars :=
    fun C'' j hj hm => (hτsh j hj hm).weakenX (Ctx.LeExcept.extend_self Γ C'') hZ
      (fun z hz => hgetD hγτ z (List.mem_toFinset.mp hz) _)
      (fun z hz => hgetD hγτ' z (List.mem_toFinset.mp hz) _)
  have hsubE : ∀ (C'' : List LftOptConstraint) (X : Finset String),
      VarSubHypD D Δ Γ T_d τs τs' X →
      VarSubHypD D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs' X :=
    fun C'' X hX j hj hm => (hX j hj hm).weakenX (Ctx.LeExcept.extend_self Γ C'') hZ
      (fun z hz => hgetD hγτ z (List.mem_toFinset.mp hz) _)
      (fun z hz => hgetD hγτ' z (List.mem_toFinset.mp hz) _)
  have ihc : ∀ (x : Value) (q : Variance) (C'' : List LftOptConstraint), x.nodes < N →
      x.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars →
      WfVariance D shared q T_d (x.openBody (γs.map some)) →
      (x.openBody (γs.map some)).WellFormed D T_d.tyVarCtx →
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
    intro x q C'' hxN hxsub hxv hxw hxa hxe
    have hN' : (x.openBody (γs.map some)).nodes < N := by
      rw [Value.nodes_openBody]; exact hxN
    have hocsx : (x.openBody (γs.map some)).OutermostCS D
        (T_d.extendLfts γs).tyVarCtx :=
      hxw.toCS.outermostCS
    have ih := IH _ hN' (Γ := Γ.extend γs C'')
      (WfVariance.extendLfts (γs := γs) _ _ (Nat.lt_succ_self _) hxv) hocsx
    have hxa' : (x.openBody (γs.map some)).ArityOk D :=
      (Value.ArityOk.openLft_iff _ x 0).mpr hxa
    have hxe' : (x.openBody (γs.map some)).noEmptyLifetime :=
      Value.noEmptyLifetime_openLft γs x 0 hxe
    have hokE : SubstWfOkC D (T_d.extendLfts γs) Δ τs τs' :=
      ⟨⟨hok.decls, hok.len, hok.len', hok.args, hok.args', hok.shape, hok.closed, hok.closed'⟩,
        hok.callable, hok.callable', hok.argsWF, hok.argsWF'⟩
    have hsh' : VarSharedHypD D Δ (Γ.extend γs C'') (T_d.extendLfts γs) τs τs'
        (x.openBody (γs.map some)).tyvars :=
      (hshE C'').mono (by rw [Value.openBody, Value.tyvars_openLft_eq]; exact hxsub)
    refine ⟨ih.1 hs (hαE C'') hsh' hokE hxw hxa' hxe', fun hsh hX => ?_⟩
    have hX' := hsubE C'' _ hX
    rw [← Value.tyvars_openLft_eq (γs.map some) x 0] at hX'
    exact (ih.2 hsh) hs (hαE C'') hX' hsh' hokE hxw hxa' hxe'
  refine ⟨hγT, hγP, hcl', fun C'' c hc => ⟨WfVarLft.lftComp (hC' c hc).1.extendLfts (hαE C''),
      WfVarLft.lftComp (hC' c hc).2.extendLfts (hαE C'')⟩,
    fun C'' k hk => ihc fs[k] p.reverse C''
      (by have := Values.nodes_getElem_le fs k hk; omega) (hsubF k hk) (hfs' k hk)
      (hwfs _ (List.getElem_mem hk)) (ha.1.get k hk) (hne.2.1 _ (List.getElem_mem hk)),
    fun C'' => ihc f₀ p C'' (by omega) hsubR hf₀' hwf₀ ha.2 hne.2.2⟩

/-- The function-pointer case of `WfVariance.substDeclBothD_nodes` (R4). At a fresh `γ` the
    hypotheses on the arguments are transported along `replace_dead(Γ, γ, ·)` (the arguments
    at the type variables of the pointer are `callable`: `VarSharedHypD.replaceDead`), and the
    old-shape premises are obtained at the replaced arguments in `Γ.freshBelow γ`, in `T_d`
    extended by the other free lifetimes `η⃗` of the pointer
    (`WfVariance.substDeclBothD_fnPtrAt`); `{Shared,Subtype}DTF.fnPtr_substDeclD` conclude. -/
private theorem WfVariance.substDeclBothD_fnPtr {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    (IH : ∀ τ : Value, τ.nodes < N → SubstDeclBothStmtD D Δ τ)
    {n : Nat} {C : List LftVarConstraint} {fs : List Value} {f₀ : Value}
    (hN : (Value.fnPtr n C fs f₀).nodes < N + 1) {Γ : LftCtx} {T_d : TypeDecl}
    {shared : Bool} {p : Variance} (hwv : WfVariance D shared p T_d (.fnPtr n C fs f₀)) :
    SubstDeclSharedStmtD D Δ Γ T_d p (.fnPtr n C fs f₀) ∧
      (shared = false → SubstDeclStmtD D Δ Γ T_d p (.fnPtr n C fs f₀)) := by
  have hsubF : ∀ k (hk : k < fs.length), fs[k].tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars :=
    fun k hk => by
      simp only [Value.tyvars]
      exact fun x hx => Finset.mem_union_left _ (foldl_union_sub (List.getElem_mem hk) hx)
  have hsubR : f₀.tyvars ⊆ (Value.fnPtr n C fs f₀).tyvars := by
    simp only [Value.tyvars]
    exact Finset.subset_union_right
  have key : ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
      τs.map Value.shape = τs'.map Value.shape →
      (∀ l (hl : l < T_d.lifetimes.length),
        LftComp Γ (T_d.lifetimes[l]).variance
          (T_d.lftArg αs (T_d.lifetimes[l]).name)
          (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
      VarSharedHypD D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
      SubstWfOkC D T_d Δ τs τs' →
      (Value.fnPtr n C fs f₀).WellFormed D T_d.tyVarCtx →
      (Value.fnPtr n C fs f₀).ArityOk D →
      (Value.fnPtr n C fs f₀).noEmptyLifetime →
      SharedVDTF D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
          ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs') ∧
        (shared = false → VarSubHypD D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
          SubtypeVDTF D Δ Γ p ((Value.fnPtr n C fs f₀).substDecl T_d (αs.map LftVar.ofOpt) τs)
            ((Value.fnPtr n C fs f₀).substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
    intro αs αs' τs τs' hs hα hτsh hok hw ha hne
    -- the free lifetimes of the pointer outside the binders of `T_d`
    let ηs : List Lifetime := ((Value.fnPtr n C fs f₀).allLifetimes \ T_d.boundLifetimes).toList
    have hηT : ∀ η ∈ ηs, η ∉ T_d.boundLifetimes :=
      fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).2
    have hηP : ∀ η ∈ ηs, η ∈ (Value.fnPtr n C fs f₀).allLifetimes :=
      fun η hη => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hη)).1
    have hS : (Value.fnPtr n C fs f₀).allLifetimes ⊆ T_d.boundLifetimes ∪ ηs.toFinset := by
      intro x hx
      by_cases hb : x ∈ T_d.boundLifetimes
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, hb⟩)))
    have hcallF : (Value.fnPtr n C fs f₀).Callable D T_d.tyVarCtx :=
      hw.toCS.outermostCS.fnPtr
    have hXc := hcallF.tyVarCallable_of_mem
    have hc₀ := hcallF.substDeclHyp αs hok.closed hok.callable
    have hc₁ := hcallF.substDeclHyp αs' hok.closed' hok.callable'
    have hw₀ := hok.wfInst (αs := αs) hw
    have hw₁ := hok.wfInst' (αs := αs') hw
    let L' : Finset Lifetime := T_d.boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
      (αs.filterMap id).toFinset ∪ (αs'.filterMap id).toFinset ∪
      (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset ∪
      (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset
    have hτL : ∀ v ∈ τs, ∀ x ∈ v.allLifetimes, x ∈ L' := fun v hv x hx => by
      have : x ∈ (τs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hx⟩)
      simp only [L', Finset.mem_union]; tauto
    have hτL' : ∀ v ∈ τs', ∀ x ∈ v.allLifetimes, x ∈ L' := fun v hv x hx => by
      have : x ∈ (τs'.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hx⟩)
      simp only [L', Finset.mem_union]; tauto
    -- the replaced arguments at a fresh `γ`
    have hα₁ : ∀ γ, ∀ l (hl : l < (T_d.extendLfts ηs).lifetimes.length),
        LftComp (Γ.freshBelow γ) ((T_d.extendLfts ηs).lifetimes[l]).variance
          ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.substDead γ) αs)
            ((T_d.extendLfts ηs).lifetimes[l]).name)
          ((T_d.extendLfts ηs).lftArg (T_d.replArgs ηs (Γ.substDead γ) αs')
            ((T_d.extendLfts ηs).lifetimes[l]).name) := by
      intro γ l hl
      by_cases hl₀ : l < T_d.lifetimes.length
      · have hget : (T_d.extendLfts ηs).lifetimes[l] = T_d.lifetimes[l] := by
          simp only [TypeDecl.extendLfts, List.getElem_append_left hl₀]
        have hb : (T_d.lifetimes[l]).name ∈ T_d.boundLifetimes := by
          simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
          exact ⟨_, List.getElem_mem hl₀, rfl⟩
        rw [hget, TypeDecl.lftArg_replArgs _ _ (.inl hb), TypeDecl.lftArg_replArgs _ _ (.inl hb)]
        exact LftComp.replaceDead (hα l hl₀) γ
      · have hl' : l < T_d.lifetimes.length + ηs.length := by
          simpa [TypeDecl.extendLfts] using hl
        have hj : l - T_d.lifetimes.length < ηs.length := by omega
        have hget : (T_d.extendLfts ηs).lifetimes[l] =
            ⟨ηs[l - T_d.lifetimes.length], .invariant⟩ := by
          simp only [TypeDecl.extendLfts,
            List.getElem_append_right (Nat.le_of_not_lt hl₀), List.getElem_map]
        have hmem := List.getElem_mem hj
        rw [hget, TypeDecl.lftArg_replArgs _ _ (.inr ⟨hmem, hηT _ hmem⟩),
          TypeDecl.lftArg_replArgs _ _ (.inr ⟨hmem, hηT _ hmem⟩),
          TypeDecl.lftArg_eq_none_of_not_bound (hηT _ hmem),
          TypeDecl.lftArg_eq_none_of_not_bound (hηT _ hmem)]
        exact LftComp.refl_self
    have hfresh : ∀ γ, γ ∉ L' ∪ Γ.lifetimes →
        γ ∉ Γ.lifetimes ∧ (∀ v ∈ τs, γ ∉ v.allLifetimes) ∧ (∀ v ∈ τs', γ ∉ v.allLifetimes) :=
      fun γ hγ => ⟨fun hm => hγ (Finset.mem_union_right _ hm),
        fun v hv hm => hγ (Finset.mem_union_left _ (hτL v hv γ hm)),
        fun v hv hm => hγ (Finset.mem_union_left _ (hτL' v hv γ hm))⟩
    have GEN := fun (γ : Lifetime) (hγ : γ ∉ L' ∪ Γ.lifetimes) =>
      WfVariance.substDeclBothD_fnPtrAt IH hN (Γ := Γ.freshBelow γ) (T_d := T_d.extendLfts ηs)
        (WfVariance.extendLfts (γs := ηs) _ _ (Nat.lt_succ_self _) hwv)
        (αs := T_d.replArgs ηs (Γ.substDead γ) αs) (αs' := T_d.replArgs ηs (Γ.substDead γ) αs')
        (by simp only [List.map_map, Function.comp_def, Value.shape_mapOptLifetimes]; exact hs)
        (hα₁ γ) (hτsh.replaceDead hXc hok (hfresh γ hγ).1 (hfresh γ hγ).2.1 (hfresh γ hγ).2.2 ηs)
        (hok.mapOpt (Γ.substDead γ) ηs) hw ha hne
    have hsubX : ∀ γ, γ ∉ L' ∪ Γ.lifetimes → shared = false →
        VarSubHypD D Δ Γ T_d τs τs' (Value.fnPtr n C fs f₀).tyvars →
        VarSubHypD D Δ (Γ.freshBelow γ) (T_d.extendLfts ηs)
          (τs.map (Value.mapOptLifetimes (Γ.substDead γ)))
          (τs'.map (Value.mapOptLifetimes (Γ.substDead γ))) (Value.fnPtr n C fs f₀).tyvars :=
      fun γ hγ _ hX =>
        hX.replaceDead hXc hok (hfresh γ hγ).1 (hfresh γ hγ).2.1 (hfresh γ hγ).2.2 ηs
    -- freshness of an opening for the replaced data
    have hL₁ : ∀ γ, ∀ x, x ∈ (T_d.extendLfts ηs).boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs).filterMap id).toFinset ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs').filterMap id).toFinset ∪
            ((τs.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪
            ((τs'.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes →
        x ∈ L' ∪ (Γ.freshBelow γ).lifetimes := by
      intro γ x hx
      have hγΓ := LftCtx.mem_lifetimes_freshBelow Γ γ
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id, List.mem_flatMap,
        Finset.mem_toList, List.mem_map] at hx
      simp only [L', Finset.mem_union, List.mem_toFinset, List.mem_filterMap, id,
        List.mem_flatMap, Finset.mem_toList]
      rcases hx with (((((hx | hx) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨_, ⟨v, hv, rfl⟩, hx⟩) |
          ⟨_, ⟨v, hv, rfl⟩, hx⟩) | hx
      · simp only [TypeDecl.boundLifetimes, TypeDecl.extendLfts, List.map_append, List.map_map,
          List.mem_toFinset, List.mem_append, List.mem_map, Function.comp_def] at hx
        rcases hx with ⟨b, hb, rfl⟩ | ⟨η, hη, rfl⟩
        · exact .inl (.inl (.inl (.inl (.inl (.inl (by
            simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
            exact ⟨b, hb, rfl⟩))))))
        · exact .inl (.inl (.inl (.inl (.inl (.inr (hηP _ hη))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hx)))))
      · rcases TypeDecl.mem_replArgs_substDead ha with h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inl (.inl (.inr ⟨_, h, rfl⟩))))
      · rcases TypeDecl.mem_replArgs_substDead ha with h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inl (.inr ⟨_, h, rfl⟩)))
      · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hx) with
          h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inl (.inr ⟨v, hv, h⟩))
      · rcases Finset.mem_insert.mp (Value.allLifetimes_mapOpt_substDead_subset Γ γ v hx) with
          h | h
        · exact .inr (h ▸ hγΓ)
        · exact .inl (.inr ⟨v, hv, h⟩)
      · exact .inr hx
    have hfr : ∀ γ {γs : List Lifetime} {A B : Finset Lifetime},
        Fresh n γs (L' ∪ (Γ.freshBelow γ).lifetimes ∪ A ∪ B) →
        Fresh n γs ((T_d.extendLfts ηs).boundLifetimes ∪ (Value.fnPtr n C fs f₀).allLifetimes ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs).filterMap id).toFinset ∪
            ((T_d.replArgs ηs (Γ.substDead γ) αs').filterMap id).toFinset ∪
            ((τs.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪
            ((τs'.map (Value.mapOptLifetimes (Γ.substDead γ))).flatMap
              (fun v => v.allLifetimes.toList)).toFinset ∪ (Γ.freshBelow γ).lifetimes) :=
      fun γ _ _ _ h => h.mono fun x hx => by
        have := hL₁ γ x hx
        simp only [Finset.mem_union] at this ⊢
        tauto
    have hγL : ∀ {γ : Lifetime} {A B : Finset Lifetime}, γ ∉ L' ∪ Γ.lifetimes ∪ A ∪ B →
        γ ∉ L' ∪ Γ.lifetimes := fun h hm => h (by
      simp only [Finset.mem_union] at hm ⊢
      tauto)
    simp only [Value.ArityOk] at ha
    cases p with
    | covariant =>
        refine ⟨.covariant (SharedDTF.fnPtr_substDeclD L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
            fun γ hγ γs hγs => ?_),
          fun hsh hX => .covariant (SubtypeDTF.fnPtr_substDeclD L' hok.closed hok.closed' hS hne
            hc₀ hc₁ hw₁ fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_contra, (ihf₀ _).1.out_cov⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_contra,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_cov⟩
    | contravariant =>
        refine ⟨.contravariant (SharedDTF.fnPtr_substDeclD L' hok.closed' hok.closed hS hne hc₁ hc₀
            hw₀ fun γ hγ γs hγs => ?_),
          fun hsh hX => .contravariant (SubtypeDTF.fnPtr_substDeclD L' hok.closed' hok.closed hS
            hne hc₁ hc₀ hw₀ fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => (ihfs _ k hk).1.out_cov, (ihf₀ _).1.out_contra⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1, (hcmp _ c hc).2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_cov,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_contra⟩
    | invariant =>
        refine ⟨.invariant (SharedDTF.fnPtr_substDeclD L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
              fun γ hγ γs hγs => ?_)
            (SharedDTF.fnPtr_substDeclD L' hok.closed' hok.closed hS hne hc₁ hc₀ hw₀
              fun γ hγ γs hγs => ?_),
          fun hsh hX => .invariant
            (SubtypeDTF.fnPtr_substDeclD L' hok.closed hok.closed' hS hne hc₀ hc₁ hw₁
              fun γ hγ γs hγs => ?_)
            (SubtypeDTF.fnPtr_substDeclD L' hok.closed' hok.closed hS hne hc₁ hc₀ hw₀
              fun γ hγ γs hγs => ?_)⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.2, (ihf₀ _).1.out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => (ihfs _ k hk).1.out_inv.1, (ihf₀ _).1.out_inv.2⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ := GEN γ (hγL hγ) γs (hfr γ hγs)
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.1, (hcmp _ c hc).2.2⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_inv.2,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_inv.1⟩
        · obtain ⟨hT, hP, hcl, hcmp, ihfs, ihf₀⟩ :=
            GEN γ (hγL hγ) γs (hfr γ (hγs.mono fun x hx => by
              simp only [Finset.mem_union] at hx ⊢; tauto))
          have hX₁ := hsubX γ (hγL hγ) hsh hX
          exact ⟨hT, hP, hcl, fun c hc => ⟨(hcmp _ c hc).1.2, (hcmp _ c hc).2.1⟩,
            fun k hk => ((ihfs _ k hk).2 hsh (hX₁.mono (hsubF k hk))).out_inv.1,
            ((ihf₀ _).2 hsh (hX₁.mono hsubR)).out_inv.2⟩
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
  intro τ hN Γ T_d shared p h hocs
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := fun hs => IH τ_p (by omega) (Γ := Γ) (hp hs) (hocs.child (by simp [Value.outermostChildren]))
      have ihc := IH τ_c (by omega) (Γ := Γ) hc (hocs.child (by simp [Value.outermostChildren]))
      have ihf := IH τ_f (by omega) (Γ := Γ) hf (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedVDTF.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (Value.compat_substDecl hok.toSubstWfOk hw.2.2.1.toLayoutBound)
          (ihc.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resLoan_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeVDTF.resLoanV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          ((ihp hsh).2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm))
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inl hm)) hok hw.2.2.1 ha.1 hne.2.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm))
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl (.inr hm)) hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm)
            (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp (hocs.child (by simp [Value.outermostChildren]))
      have ihf := IH τ_f (by omega) (Γ := Γ) hf (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SharedVDTF.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1 hne.2.2.1)
          (ihf.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2 hne.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hw ha hne
        rw [Value.WellFormed.resBorrow_iff] at hw
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        exact SubtypeVDTF.resBorrowV (hℓ.lftComp hα)
          (hℓ'.lftComp hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
            hne.2.2.1)
          (ihf.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
            hne.2.2.2)
          (hok.wfInst hw.2.2.1) (hok.wfInst' hw.2.2.1)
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
        exact SharedVDTF.botV (Value.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
          (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
      · intro _ _ _ _ _ _ _ _ _ hok hwfτ haτ _
        rw [Value.WellFormed.bot_iff] at hwfτ
        simp only [Value.substDecl]
        exact SubtypeVDTF.botV (Value.compat_substDecl hok.toSubstWfOk hwfτ.toLayout.toBound)
          (hok.wfInst hwfτ) (hok.wfInst' hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ hτsh _ _ _ _
        simp only [Value.substDecl]
        exact SharedVDTF.of_le hle (hτsh i hi (by simp [Value.tyvars]))
      · intro _ _ _ _ _ _ _ hτ _ _ _ _ _
        simp only [Value.substDecl]
        exact SubtypeVDTF.of_le hle (hτ i hi (by simp [Value.tyvars]))
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), _ := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (hvs i hi) (hocs.child (by simp [Value.outermostChildren]))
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
        exact (ih i hi').1 hs hα (hτsh.mono (Value.tyvars_tuple_sub (List.getElem_mem hi')))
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
          (hτsh.mono (Value.tyvars_tuple_sub (List.getElem_mem hi'))) hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
          (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      exact WfVariance.substDeclBothD_fnPtr IH hN (.fnPtr rfl hfr₀ hfs hf₀ hcl₀ hC₀)
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH v₀ (by omega) (Γ := Γ) hv₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.boxV (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ haτ hne)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl]
        rw [Value.WellFormed.box_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.boxV (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl))
          (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp := IH τ_p (by omega) (Γ := Γ) hp (hocs.child (by simp [Value.outermostChildren]))
      have ihc := IH τ_c (by omega) (Γ := Γ) hc (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.mutBorrowV (hℓ.lftComp hα)
          (ihp.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1 haτ.1 hne.2.1)
          (ihc.1 hs hα (hτsh.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2.1 haτ.2 hne.2.2)
          (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.mutBorrowV (hℓ.lftComp hα)
          (ihp.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inl hm) hok hwfτ.2.1
            haτ.1 hne.2.1)
          (ihc.2 hsh hs hα (hτ.mono fun _ hm => by
            simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) (hτsh.mono fun _ hm => by simp only [Value.tyvars, Finset.mem_union]; exact .inr hm) hok hwfτ.2.2.1
            haτ.2 hne.2.2)
          (hok.wfInst hwfτ.2.1) (hok.wfInst' hwfτ.2.1)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα _ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrBorrow_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.shrBorrowV (hℓ.lftComp hα)
          (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.mutLoanV (hℓ.lftComp hα)
          (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.mutLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.mutLoanV (hℓ.lftComp hα)
          (ih.2 hsh hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ
            hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrLoanV (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro _ _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SubtypeVDTF.shrLoanV (hℓ.lftComp hα)
          (ih.2 rfl hs hα (hτ.mono (by simp only [Value.tyvars]; rfl)) (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ
            hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih := IH τ₀ (by omega) (Γ := Γ) h₀ (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        simp only [Value.substDecl, TypeDecl.substLftVar_bind]
        rw [Value.WellFormed.shrLoan_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        exact SharedVDTF.shrLoanV (ih.1 hs hα (hτsh.mono (by simp only [Value.tyvars]; rfl)) hok hwfτ.1 haτ hne.2)
      · intro hsh
        exact absurd hsh (by simp)
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), _ := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (hts j hj) (hocs.child (by simp [Value.outermostChildren]))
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
        refine SharedVDTF.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
        rotate_right 3
        · intro j hj hcj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          have hcs := hocs.adt hd hj' hcj
          exact ⟨hcs.substDeclHyp αs hok.closed hok.callable,
            hcs.substDeclHyp αs' hok.closed' hok.callable'⟩
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (αs := αs) (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (αs := αs') (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').1 hs hα (hτsh.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hok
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
        refine SubtypeVDTF.adt hd (by simp) ?_ (by simp) ?_ ?_ ?_ ?_
        rotate_right 3
        · intro j hj hcj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          have hcs := hocs.adt hd hj' hcj
          exact ⟨hcs.substDeclHyp αs hok.closed hok.callable,
            hcs.substDeclHyp αs' hok.closed' hok.callable'⟩
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (αs := αs) (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (αs := αs') (hwfArgs _ (List.getElem_mem (by simpa using hj)))
        · intro i hi
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact (hlftarg i hi).lftComp hα
        · intro j hj
          have hj' : j < ts.length := by simpa using hj
          simp only [List.getElem_map]
          exact (ihf j hj').2 hsh hs hα
            (hτ.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) (hτsh.mono (Value.tyvars_adt_sub (List.getElem_mem hj'))) hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), _ := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (hυs k hk) (hocs.child (by simp [Value.outermostChildren]))
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ hs hα hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SharedVDTF.consV (by simp) ?_ (by simp) ?_ ?_ ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok.toSubstWfOk
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').1 hs hα (hτsh.mono (Value.tyvars_cons_sub (List.getElem_mem hk')))
            hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro hsh _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
        rw [Value.WellFormed.cons_iff] at hwfτ
        simp only [Value.noEmptyLifetime] at hne
        simp only [Value.ArityOk] at haτ
        obtain ⟨U_d, hd, harity, hArityArgs, hArityFields⟩ := haτ
        simp only [Value.substDecl]
        refine SubtypeVDTF.consV (by simp) ?_ (by simp) ?_ ?_ ?_
        · intro j hj
          simp only [List.getElem_map]
          exact Value.compat_substDecl hok.toSubstWfOk
            (hwfτ.1 _ (List.getElem_mem (by simpa using hj))).toLayout.toBound
        · intro k hk
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          exact (ihf k hk').2 hsh hs hα
            (hτ.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) (hτsh.mono (Value.tyvars_cons_sub (List.getElem_mem hk'))) hok
            (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
            (hne.2 _ (List.getElem_mem hk'))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
        · intro j hj
          simpa only [List.getElem_map] using
            hok.wfInst' (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))

theorem WfVariance.substDeclBothD {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {shared : Bool} {p : Variance} {τ : Value}
    (h : WfVariance D shared p T_d τ) (hocs : τ.OutermostCS D T_d.tyVarCtx) :
    SubstDeclSharedStmtD D Δ Γ T_d p τ ∧
      (shared = false → SubstDeclStmtD D Δ Γ T_d p τ) :=
  WfVariance.substDeclBothD_nodes (τ.nodes + 1) τ (Nat.lt_succ_self _) h hocs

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
      SubtypeVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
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
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHypD D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).tyvars) := fun j hj _ =>
    TypeDecl.tyArg_bridgeSharedAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' =>
      (hτ j hj').toShared hok.decls (hok.args _ (List.getElem_mem hj'))
        (hok.args' _ (List.getElem_mem (by omega))))
  have hsub : VarSubHypD D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).tyvars) :=
    fun j hj _ => TypeDecl.tyArg_bridgeAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' => hτ j hj')
  exact ((hwf.substDeclBothD hwff.toCS.outermostCS).2
    rfl hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα)
    hsub hsh (SubstWfOkC.of_positional hcons.2.2.2.2.1 hok hlenτ hcall hargs hargs') hwff (Value.WellFormed.arityOk hwff)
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
      SharedVDTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ ∧ τs'[j].Callable D Δ)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hargs' : ∀ v ∈ τs', v.WellFormed D Δ) :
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
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.tyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hsh : VarSharedHypD D Δ Γ T_d τs τs' (((T_d.ctor n).fields[k]'hk).tyvars) := fun j hj _ =>
    TypeDecl.tyArg_bridgeSharedAtD hcons.2.2.2.2.1 hlenτ hj (fun hj' => hτ j hj')
  exact ((hwf.substDeclBothD hwff.toCS.outermostCS).1
    hok.shape
    (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) hsh
    (SubstWfOkC.of_positional hcons.2.2.2.2.1 hok hlenτ hcall hargs hargs') hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov

end BorrowCheck.BC

end
