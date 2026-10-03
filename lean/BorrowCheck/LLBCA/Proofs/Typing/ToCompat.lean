module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeWeak

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Literal.toBC_compat (D : BC.DeclCtx) (lv : Literal) :
    BC.Compat D (.lit lv.toBC) (.lit (.val lv.lit)) := by
  obtain ⟨transparent, lit⟩ := lv
  cases transparent with
  | false => exact (BC.Compat.literalValue rfl rfl).symm
  | true => exact .refl rfl

theorem Value.literal_toBC_compat (D : BC.DeclCtx)
    (q : Option (SymbolId × Bool)) (lv : Literal) :
    BC.Compat D (Value.lit q lv).toBC (.lit (.val lv.lit)) := by
  cases q with
  | none => simpa only [Value.toBC] using lv.toBC_compat D
  | some tag =>
      obtain ⟨s, vis⟩ := tag
      cases vis with
      | false => simpa only [Value.toBC] using lv.toBC_compat D
      | true => exact .symbolic (s := s) (by simp only [Value.toBC]) (lv.toBC_compat D)

/-- Every raw ADT converts to a BC value whose `Shape` is
    `BC.Shape.adt` over the type arguments: `BC.Value.shape` gives a
    constructor application the shape of its ADT, so neither the constructor index
    nor the fields play any role. -/
private theorem Value.adt_toBC_shape {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value} :
    (Value.adt T n cons αs τs vs).toBC.shape
      = BC.Shape.adt T (τs.map BC.Value.shape) := by
  cases cons with
  | true => simp only [Value.toBC, BC.Value.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Value.shape]
      | some αs => simp only [Value.toBC, BC.Value.shape]

private theorem compatArgs_shape {D : BC.DeclCtx} {τs τs' : List BC.Value}
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) :
    τs.map BC.Value.shape = τs'.map BC.Value.shape := by
  apply List.ext_getElem
  · simpa only [List.length_map] using hlen
  · intro j hj hj'
    simpa only [List.getElem_map] using (hc j (by simpa using hj)).toShape

/-- Both branches of `Value.toBC` on a mutable loan produce a BC value with the
    shape of the loan's latest future view: `toBC`'s visible-ML case wraps that view
    in a BC mutable loan, `toBC`'s hidden-ML case exposes it directly, and
    `BC.Value.shape` erases the loan wrapper. -/
private theorem Value.mutLoan_toBC_shape {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).toBC.shape
      = (latestFuture τ_f τs).shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

/-- The cyclic analogue of `Value.mutLoan_toBC_shape`. -/
private theorem Value.cyclicMutLoan_toBC_shape {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.cyclicMutLoan vis ℓ α τ_f τs).toBC.shape
      = (latestFuture τ_f τs).shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

/-- Both branches of `Value.toBC` on a shared loan produce a BC value with the
    shape of the payload: `toBC`'s visible-SL case wraps it in a BC shared loan,
    which `BC.Value.shape` erases, and `toBC`'s hidden-SL case exposes it
    directly. -/
private theorem Value.shrLoan_toBC_shape {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

/-- Ordinary LLBCα subtyping preserves the image shape of a consistent source.
    Unchecked reserved visibility changes need not preserve shape. -/
theorem Subtype.toBC_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v')
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) :
    v.toBC.shape = v'.toBC.shape :=
  (hsub.weak_compat hD hw).2.toShape

/-- Ordinary LLBCα subtyping preserves compatibility with BC types. -/
theorem CompatType.subtype {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    (hD : D.WellFormed)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hwf' : v'.WellFormed D Δ Γwf Αwf allowDead) :
    CompatType D v' τ := by
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := by
    exact (BC.Compat.wellFormed_iff hD hcompat).mp hwf.toBC
  exact BC.Compat.ofShape hwf'.toBC hwfτ
    ((hsub.toBC_shape hD (hwf.weak hD)).symm.trans hcompat.toShape)

theorem CompatType.compat {v : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ) (hτ : BC.Compat D τ τ') :
    CompatType D v τ' := by
  exact BC.Compat.trans hcompat hτ

private theorem subtypeSequence.mem_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    τ_f.shape = τ.shape := by
  induction τs generalizing τ_f with
  | nil =>
      simp at hτ
      subst τ
      rfl
  | cons τ₁ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · rfl
      · exact hseq.1.toShape.trans (ih hseq.2 hτ)

private theorem SharedSubtypeVT.toBC_shape {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ v τ) :
    v.toBC.shape = τ.shape := by
  revert hwf
  induction h generalizing Γwf Αwf allowDead with
  | lit hv hτ hs =>
      intro hwf
      subst_vars
      rename_i Γ₀ transparent lit τ_lit
      exact (Value.literal_toBC_compat D none ⟨transparent, lit⟩).toShape.trans hs.toShape
  | symbolicElim hv hτ hi ih | symbolicSubtype hv hτ hi ih =>
      intro hwf
      subst_vars
      rename_i Γ s vis lv τlit
      cases vis with
      | false =>
          simpa only [Value.toBC, BC.Value.shape] using
            ih (Γwf := Γwf) (Αwf := Αwf) (allowDead := allowDead) trivial
      | true =>
          simpa only [Value.toBC, BC.Value.shape] using
            ih (Γwf := Γwf) (Αwf := Αwf) (allowDead := allowDead) trivial
  | ifThenElseTrue hv hτ hi ht ih =>
      intro hwf
      subst_vars
      simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using ih hwf.1
  | ifThenElseFalse hv hτ ht hi ih =>
      intro hwf
      subst_vars
      simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using ht.toShape
  | @ifThenElseElim Γ source inner τ τ' s b hv hi ht ih =>
      intro hwf
      subst source
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using ht.toShape
      | true => simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using ih hwf.1
  | var hv hτ hcontains =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
  | tuple hv hτ hlen hsubs ih =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using
          ih i (by simpa using hi) (Values.WellFormed.get hwf _ (by simpa using hi))
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hpromise.toShape
        (ih hwf.2.2.1)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hpromise.toShape
        hcurrent.toShape
  | cyclicMutBorrow hv hτ hdead hpromise hcurrent =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hpromise.toShape
        hcurrent.toShape
  | deadMutBorrowSkip hv hinner ih =>
      rename_i Γ₀ v₀ τ₀ α τ_p τ_c v_inner
      intro hwf
      subst_vars
      have hcompat := hwf.2.2.1
      have hinnerShape :
          v_inner.toBC.shape =
            (BC.Value.mutBorrow α τ_p τ_c).shape :=
        hcompat.toShape
      simpa only [Value.toBC] using
        hinnerShape.symm.trans (ih hwf.2.2.2.2.1)
  | shrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using
        hwf.2.1.toShape.symm.trans hshared.toShape
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using hshared.toShape
  | deadShrBorrowSkip hv hinner ih =>
      rename_i Γ₀ v₀ τ₀ α τ_b v_inner
      intro hwf
      subst_vars
      have hcompat := hwf.2.1
      have hinnerShape :
          v_inner.toBC.shape = (BC.Value.shrBorrow α τ_b).shape :=
        hcompat.toShape
      simpa only [Value.toBC] using
        hinnerShape.symm.trans (ih hwf.2.2.2.1)
  | mutLoan hv hα hmem hshared =>
      rename_i Γ₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      intro hwf
      subst_vars
      have hlatest :
          (latestFuture τ_f τ_seq).shape = τ_view.shape :=
        (subtypeSequence.mem_shape hwf.2.2.1
          (latestFuture_mem τ_f τ_seq)).symm.trans
          (subtypeSequence.mem_shape hwf.2.2.1 hmem)
      have htarget : τ_view.shape = τ₀.shape := by
        simpa only [BC.Value.shape] using hshared.toShape
      /- SharedSubtype-MutableLoan treats the visibility flag as a pass-through, and
         both `toBC` ML equations give the shape of the latest future view. -/
      simp only [Value.mutLoan_toBC_shape]
      exact hlatest.trans htarget
  | cyclicMutLoan hv hmem hshared =>
      rename_i Γ₀ v₀ τ₀ vis ℓ α β τ_f τ_view τ_seq
      intro hwf
      subst_vars
      have hlatest :
          (latestFuture τ_f τ_seq).shape = τ_view.shape :=
        (subtypeSequence.mem_shape hwf.2.1
          (latestFuture_mem τ_f τ_seq)).symm.trans
          (subtypeSequence.mem_shape hwf.2.1 hmem)
      have htarget : τ_view.shape = τ₀.shape := by
        simpa only [BC.Value.shape] using hshared.toShape
      simp only [Value.cyclicMutLoan_toBC_shape]
      exact hlatest.trans htarget
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      rename_i Γ₀ v₀ v_c τ₀ τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ α₀ β₀ α α' β β'
      intro hwf
      subst_vars
      obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
      have ht := hshared.toShape
      simp only [BC.Value.shape] at ht
      cases res with
      | false =>
          have he := hs.latestFuture_shape.trans
            (hpf.toShape.symm.trans (hcp.toShape.symm.trans ((ih hc).trans ht)))
          cases vis with
          | false => simpa only [Value.toBC] using he
          | true => simpa only [Value.toBC, BC.Value.shape] using he
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact (ih hc).trans ht
  | resBorrow hv ha hb hmem hf hshared =>
      intro hwf
      subst_vars
      have hs := hwf.2.2.2.2.1
      have hc := hs.latestFuture_shape.trans (subtypeSequence.mem_shape hs hmem)
      have ht := hshared.toShape
      simp only [BC.Value.shape] at ht
      simp only [Value.resBorrow_toBC_shape]
      exact (congrArg₂ BC.Shape.mutBorrow hf.toShape hc).trans ht
  | cyclicResLoan hv hb hmem hshared =>
      rename_i Γ₀ v₀ v_c τ₀ τ_f τ_view τs vis ℓ β₀ β β'
      intro hwf
      subst_vars
      have hs := hwf.2.2.1
      have he := hs.latestFuture_shape.trans (subtypeSequence.mem_shape hs hmem)
      have ht := hshared.toShape
      simp only [BC.Value.shape] at ht
      cases vis with
      | false => simpa only [Value.toBC] using he.trans ht
      | true => simpa only [Value.toBC, BC.Value.shape] using he.trans ht
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      intro hwf
      subst_vars
      have hs := hwf.2.2.1
      have he := hs.latestFuture_shape.trans
        ((subtypeSequence.mem_shape hs hmem).trans hcurrent.toShape)
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape he
  | activatedResLoan hv hτ hd hp hc hi ih =>
      intro hwf
      subst_vars
      simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  | activatedResBorrow hv hτ hi ih =>
      intro hwf
      subst_vars
      have he := hwf.2.2.toShape.symm.trans (ih hwf.2.1)
      simpa only [Value.toBC, BC.Value.shape] using he
  | activatedResLoanSkip hv hi ih =>
      intro hwf
      subst_vars
      have hr := hwf.2.1
      simp only [BC.Value.WellFormed] at hr
      have he := (hr.1.symm.trans hr.2.1).toShape
      have ht := hwf.2.2.2.toShape
      simp only [BC.Value.shape] at ht
      simpa only [Value.toBC, BC.Value.shape] using
        he.trans (ht.symm.trans (ih hwf.2.2.1))
  | activatedResBorrowSkip hv hi ih =>
      intro hwf
      subst_vars
      have he := hwf.2.2.toShape.symm.trans (ih hwf.2.1)
      simpa only [Value.toBC, BC.Value.shape] using he
  | virtualMutLoan hv hα hmem hshared =>
      rename_i Γ₀ v₀ τ₀ α₀ α β v_inner τ_f τ_view τ_seq
      intro hwf
      subst_vars
      have hlatest :
          (latestFuture τ_f τ_seq).shape = τ_view.shape :=
        (subtypeSequence.mem_shape hwf.2.2.2.1
          (latestFuture_mem τ_f τ_seq)).symm.trans
          (subtypeSequence.mem_shape hwf.2.2.2.1 hmem)
      have htarget : τ_view.shape = τ₀.shape := by
        simpa only [BC.Value.shape] using hshared.toShape
      simpa [Value.toBC, BC.Value.shape] using
        hlatest.trans htarget
  | fakeMutLoan hv hτ hα hinner ih =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using ih hwf
  | virtualMutLoanSkip hv hinner ih =>
      rename_i Γ₀ v₀ τ₀ α₀ α v_inner τ_f τ_seq
      intro hwf
      subst_vars
      have hbase := hwf.2.2.1
      have hinnerBase :
          v_inner.toBC.shape = τ_f.shape :=
        hbase.toShape
      have hbaseLatest :
          τ_f.shape = (latestFuture τ_f τ_seq).shape :=
        subtypeSequence.mem_shape hwf.2.2.2.1
          (latestFuture_mem τ_f τ_seq)
      simpa [Value.toBC, BC.Value.shape] using
        hbaseLatest.symm.trans (hinnerBase.symm.trans (ih hwf.1))
  | fakeMutLoanSkip hv hinner ih =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using ih hwf
  | shrLoan hv hτ hinner ih =>
      intro hwf
      subst_vars
      simp only [Value.shrLoan_toBC_shape, BC.Value.shape]
      exact ih hwf.2
  | box hv hτ hinner ih =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using ih hwf
  | botBot hv hτ hcompat =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using hcompat.toShape
  | botEnter hv hinner ih =>
      rename_i Γ₀ v₀ τ₀ v_inner τ_b
      intro hwf
      subst_vars
      have hcompat := hwf.2.1
      have hinnerShape : v_inner.toBC.shape = τ_b.shape :=
        hcompat.toShape
      simpa [Value.toBC, BC.Value.shape] using
        hinnerShape.symm.trans (ih hwf.2.2.1)
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using hcompat.toShape
  | shrLoanLeft hv hinner ih =>
      intro hwf
      subst_vars
      simp only [Value.shrLoan_toBC_shape]
      exact ih hwf.2
  | mutLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      simpa [BC.Value.shape] using ih hwf
  | shrLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      simpa [BC.Value.shape] using ih hwf
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      exact hcompat.toShape
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      exact hcompat.toShape
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro hwf
      subst hτ
      have hi := ih hwf
      simp only [BC.Value.shape] at hi ⊢
      exact hi.trans hcf.toShape.symm
  | resBorrowDeadRight hτ hinner ih =>
      intro hwf
      subst hτ
      simpa only [BC.Value.shape] using ih hwf
  | adt hv hτ hd hlenα hlenτ hcompat hm hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      /- The value converts to a BC value shaped `BC.Shape.adt` over its own type
         arguments, so the goal is that they agree shape-wise with the target's.
         The pointwise metadata compatibility gives these shape equalities. -/
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
        compatArgs_shape hlenτ hcompat
  | cons hv hτ hlenτ hcompat hlen hfields ih =>
      intro hwf
      subst_vars
      /- `SharedSubtype-Cons`'s compatibility premise is shape equality of the
         two argument vectors, and `BC.Value.shape` gives a constructor
         application the shape of its ADT, so the target being a constructor
         application rather than an ADT changes nothing. -/
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
        compatArgs_shape hlenτ hcompat

/-- Every shared BC view of a well-formed LLBCα value is itself a well-formed BC
type. Together with `Value.WellFormed.toBC` this discharges both sides of the
`BC.Compat.ofShape` obligation in `SharedSubtypeVT.toCompat`. -/
theorem SharedSubtypeVT.wellFormed {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ v τ) :
    BC.Value.WellFormed D Δ.toBC τ := by
  revert hwf
  induction h generalizing Γwf Αwf allowDead with
  | lit hv hτ hs =>
      intro hwf
      subst_vars
      simp only [BC.Value.WellFormed]
  | symbolicElim hv hτ hi ih | symbolicSubtype hv hτ hi ih =>
      intro hwf
      subst_vars
      simp only [BC.Value.WellFormed]
  | ifThenElseTrue hv hτ hi ht ih =>
      intro hwf
      subst_vars
      have hactual := ih hwf.1
      have halternative := (ht.wellFormed_iff hD).mp hwf.2.1
      have hshape := (hi.toBC_shape hwf.1).symm.trans
        (hwf.2.2.toShape.trans ht.toShape)
      simp only [BC.Value.WellFormed]
      exact ⟨BC.Compat.ofShape hactual halternative hshape, hactual, halternative⟩
  | ifThenElseFalse hv hτ ht hi ih =>
      intro hwf
      subst_vars
      have hactual := ih hwf.1
      have halternative := (ht.wellFormed_iff hD).mp hwf.2.1
      have hshape := ht.toShape.symm.trans
        (hwf.2.2.toShape.symm.trans (hi.toBC_shape hwf.1))
      simp only [BC.Value.WellFormed]
      exact ⟨BC.Compat.ofShape halternative hactual hshape, halternative, hactual⟩
  | ifThenElseElim hv hi ht ih =>
      intro hwf
      subst_vars
      exact ih hwf.1
  | var hv hτ hcontains =>
      intro _
      subst_vars
      simpa only [BC.Value.WellFormed.var_iff, TyVarCtx.toBC, Set.mem_ofPred_eq]
        using hcontains
  | tuple hv hτ hlen hsubs ih =>
      intro hwf
      subst_vars
      refine BC.Value.WellFormed.tuple_iff.mpr (fun μ hμ => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hμ
      exact ih i (by omega) (Values.WellFormed.get hwf _ (by omega))
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro hwf
      subst_vars
      have hvc := hwf.2.1
      have hwfp := (BC.Compat.wellFormed_iff hD hpromise).mp hwf.2.2.2
      have hwfc := ih hwf.2.2.1
      refine BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShape hwfp hwfc ?_, hwfp, hwfc⟩
      exact hpromise.toShape.symm.trans
        (hvc.toShape.symm.trans (hcurrent.toBC_shape hwf.2.2.1))
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      obtain ⟨hpc, hwfp, hwfc⟩ := deadMutBorrow_wf_inv hwf
      exact BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.trans hpromise.symm
          (BC.Compat.trans hpc (hcurrent.toCompat hD hwfc)),
         (BC.Compat.wellFormed_iff hD hpromise).mp hwfp,
         (hcurrent.wellFormed_iff hD).mp hwfc⟩
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      /- Same argument as `deadMutBorrow`: the two stored types are compatible
         and BC sees nothing else. -/
      exact BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.trans hpromise.symm
          (BC.Compat.trans hwf.1 (hcurrent.toCompat hD hwf.2.2.2.2.2)),
         (BC.Compat.wellFormed_iff hD hpromise).mp hwf.2.2.2.2.1,
         (hcurrent.wellFormed_iff hD).mp hwf.2.2.2.2.2⟩
  | deadMutBorrowSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.2.2.1
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      rename_i Γ₀ v₀ v_c τ₀ τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ α₀ β₀ α α' β β'
      intro hwf
      subst_vars
      obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormed D Δ.toBC := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hwf
        · exact hts _ hm
      have hwp' := (BC.Compat.wellFormed_iff hD hp).mp hwp
      have hwc' := ih hc
      have hguard : (BC.Value.resLoan α' τ'_p τ'_c β' τ_view).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨BC.Compat.ofShape hwp' hwc'
            (hp.toShape.symm.trans (hcp.toShape.symm.trans (hcurrent.toBC_shape hc))),
          BC.Compat.ofShape hwp' hwview
            (hp.toShape.symm.trans (hpf.toShape.trans (subtypeSequence.mem_shape hs hmem))),
          hwp', hwc', hwview⟩
      exact (hshared.wellFormed_iff hD).mp hguard
  | resBorrow hv ha hb hmem hf hshared =>
      rename_i Γ₀ v₀ τ₀ τ_p τ_f τ'_f τ_view τs res ℓ α₀ α β₀ α' β β'
      intro hwf
      subst_vars
      obtain ⟨ha₀, hb₀, hab, hres, hs, hc, hp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormed D Δ.toBC := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hp
        · exact hts _ hm
      have hwf' := (BC.Compat.wellFormed_iff hD hf).mp hwf
      have hguard : (BC.Value.resBorrow α' τ_view β' τ'_f).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨BC.Compat.ofShape hwview hwf'
            ((subtypeSequence.mem_shape hs hmem).symm.trans
              (hs.latestFuture_shape.symm.trans (hc.toShape.trans hf.toShape))),
          hwview, hwf'⟩
      exact (hshared.wellFormed_iff hD).mp hguard
  | cyclicResLoan hv hb hmem hshared =>
      intro hwf
      subst_vars
      have hwview := (by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hwf.2.2.2.2.2.1
        · exact hwf.2.2.2.2.2.2 _ hm : BC.Value.WellFormed D Δ.toBC _)
      exact (hshared.wellFormed_iff hD).mp (by
        simpa only [BC.Value.WellFormed] using hwview)
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      intro hwf
      subst_vars
      have hwview := (by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact hwf.2.2.2.2.1
        · exact hwf.2.2.2.2.2 _ hm : BC.Value.WellFormed D Δ.toBC _)
      have hwf' := (BC.Compat.wellFormed_iff hD hf).mp hwf.2.2.2.1
      have hwc' := (hcurrent.wellFormed_iff hD).mp hwview
      simp only [BC.Value.WellFormed]
      exact ⟨BC.Compat.ofShape hwf' hwc'
          (hf.toShape.symm.trans (hwf.2.1.toShape.trans
            (hwf.2.2.1.latestFuture_shape.trans
              ((subtypeSequence.mem_shape hwf.2.2.1 hmem).trans hcurrent.toShape)))),
        hwf', hwc'⟩
  | activatedResLoan hv hτ hd hp hc hinner ih =>
      intro hwf
      subst_vars
      have hr := hwf.2.1
      simp only [BC.Value.WellFormed] at hr
      have hwp := (BC.Compat.wellFormed_iff hD hp).mp hr.2.2.1
      have hwc := (hc.wellFormed_iff hD).mp hr.2.2.2.1
      have hwf' := ih hwf.2.2.1
      simp only [BC.Value.WellFormed] at hwf'
      have hs := hinner.toBC_shape hwf.2.2.1
      have ht := hwf.2.2.2.toShape
      simp only [BC.Value.shape] at hs ht
      simp only [BC.Value.WellFormed]
      exact ⟨BC.Compat.ofShape hwp hwc (hp.toShape.symm.trans (hr.1.toShape.trans hc.toShape)),
        BC.Compat.ofShape hwp hwf'
          (hp.toShape.symm.trans (hr.2.1.toShape.trans (ht.symm.trans hs))),
        hwp, hwc, hwf'⟩
  | activatedResBorrow hv hτ hinner ih =>
      intro hwf
      subst_vars
      have hr := ih hwf.2.1
      simp only [BC.Value.WellFormed] at hr ⊢
      exact ⟨hr.1.symm, hr.2.2, hr.2.1⟩
  | activatedResLoanSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.1
  | activatedResBorrowSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.1
  | shrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.shrBorrow_iff.mpr
        ((hshared.wellFormed_iff hD).mp hwf.2.2.1)
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.shrBorrow_iff.mpr
        ((hshared.wellFormed_iff hD).mp (deadShrBorrow_wf_inv hwf))
  | deadShrBorrowSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.2.1
  | mutLoan hv hα hmem hshared =>
      intro hwf
      subst_vars
      refine (hshared.wellFormed_iff hD).mp
        (BC.Value.WellFormed.mutLoan_iff.mpr ?_)
      rcases List.mem_cons.mp hmem with heq | hmem'
      · rw [heq]; exact hwf.2.2.2.1
      · exact hwf.2.2.2.2 _ hmem'
  | cyclicMutLoan hv hmem hshared =>
      intro hwf
      subst_vars
      refine (hshared.wellFormed_iff hD).mp
        (BC.Value.WellFormed.mutLoan_iff.mpr ?_)
      rcases List.mem_cons.mp hmem with heq | hmem'
      · rw [heq]; exact hwf.2.2.1
      · exact hwf.2.2.2 _ hmem'
  | virtualMutLoan hv hα hmem hshared =>
      intro hwf
      subst_vars
      refine (hshared.wellFormed_iff hD).mp
        (BC.Value.WellFormed.mutLoan_iff.mpr ?_)
      rcases List.mem_cons.mp hmem with heq | hmem'
      · rw [heq]; exact hwf.2.2.2.2.2.1
      · exact hwf.2.2.2.2.2.2 _ hmem'
  | fakeMutLoan hv hτ hα hinner ih =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.mutLoan_iff.mpr (ih hwf)
  | virtualMutLoanSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.1
  | fakeMutLoanSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf
  | shrLoan hv hτ hinner ih =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.shrLoan_iff.mpr (ih hwf.2)
  | box hv hτ hinner ih =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.box_iff.mpr (ih hwf)
  | botBot hv hτ hcompat =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.bot_iff.mpr
        ((BC.Compat.wellFormed_iff hD hcompat).mp (bot_wf_inv hwf))
  | botEnter hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.1
  | adt hv hτ hd hlenα hlenτ hcompat hm hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd₀, _, _, ht, _⟩, _, hargs⟩ := hwf
      obtain rfl := hd₀.unique hd
      refine BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨T_d, hd, hlenα.symm, ht.symm.trans hlenτ⟩, ?_⟩
      intro τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (BC.Compat.wellFormed_iff hD (hcompat j (by omega))).mp
        (hargs _ (List.getElem_mem (by omega)))
  | cons hv hτ hlenτ hcompat hlen hfields ih =>
      rename_i Γ₀ v₀ τ₀ T n cons αs? τs τs' vs μs
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd, hshape, hα, ht, hmlt, hrest⟩, hvs, hargs⟩ := hwf
      obtain ⟨hlenf, hcompatf, _⟩ := hrest _ rfl
      have hargs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (BC.Compat.wellFormed_iff hD (hcompat j (by omega))).mp
          (hargs _ (List.getElem_mem (by omega)))
      have hwft : BC.Value.WellFormed D Δ.toBC
          (.adt T (List.replicate T_d.lifetimes.length none) τs') :=
        BC.Value.WellFormed.adt_iff.mpr
          ⟨⟨T_d, hd, by simp, ht.symm.trans hlenτ⟩, hargs'⟩
      have hwfadt : BC.Value.WellFormed D Δ.toBC
          (.adt T (αs?.getD (List.replicate T_d.lifetimes.length none)) τs) := by
        refine BC.Value.WellFormed.adt_iff.mpr ⟨⟨T_d, hd, ?_, ht.symm⟩, hargs⟩
        cases αs? with
        | none => simp
        | some αs => exact (hα αs rfl).symm
      refine BC.Value.WellFormed.cons_iff.mpr
        ⟨hargs', ⟨T_d, hd, ht.symm.trans hlenτ, hmlt, ?_, ?_⟩, ?_⟩
      · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
        omega
      · intro k hk hk'
        have hkvs := lt_of_lt_of_eq hk' hlen.symm
        have hkf := lt_of_lt_of_eq hkvs hlenf
        refine BC.Compat.ofShape
          (BC.TypeDecl.fieldTypes_wellFormed hD hd hwft k hk)
          (ih k hkvs (Values.WellFormed.get hvs _ hkvs)) ?_
        have hc := hcompatf k hkvs hkf
        refine ((BC.TypeDecl.fieldTypes_compat hD hd hwft hwfadt (compatArgs_shape hlenτ hcompat).symm
          k hk hkf).toShape).trans (hc.toShape.symm.trans ?_)
        exact (hfields k hkvs).toBC_shape (Values.WellFormed.get hvs _ hkvs)
      · intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact ih k (by omega) (Values.WellFormed.get hvs _ (by omega))
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.bot_iff.mpr
        ((BC.Compat.wellFormed_iff hD hcompat).mp hwf.toBC)
  | shrLoanLeft hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2
  | mutLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.mutLoan_iff.mpr (ih hwf)
  | shrLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      exact BC.Value.WellFormed.shrLoan_iff.mpr (ih hwf)
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      exact (BC.Compat.wellFormed_iff hD hcompat).mp hwf.toBC
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      exact (BC.Compat.wellFormed_iff hD hcompat).mp hwf.toBC
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro hwf
      subst hτ
      have hwfF := ih hwf
      simp only [BC.Value.WellFormed] at hwfF ⊢
      have hwfC := (BC.Compat.wellFormed_iff hD hcf).mpr hwfF
      have hwfP := (BC.Compat.wellFormed_iff hD hpc).mpr hwfC
      exact ⟨hpc, hpc.trans hcf, hwfP, hwfC, hwfF⟩
  | resBorrowDeadRight hτ hinner ih =>
      intro hwf
      subst hτ
      have hwfB := ih hwf
      simp only [BC.Value.WellFormed] at hwfB ⊢
      exact ⟨hwfB.1.symm, hwfB.2.2, hwfB.2.1⟩

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ v τ) :
    CompatType D v τ :=
  BC.Compat.ofShape hwf.toBC (h.wellFormed hD hwf) (h.toBC_shape hwf)

/-- LLBCα typing implies compatibility with the observed BC type. -/
private theorem HasType.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf)
    (h : HasType D Δ Γ Α v τ) :
    CompatType D v τ :=
  BC.Subtype.toCompat hD h hwf.toBC

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
private theorem Subtype.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf) (hwf' : v'.WellFormed D Δ Γwf Αwf)
    (h : Subtype D Δ Γ Α Λ v v') :
    Compat D v v' :=
  BC.Compat.ofShape hwf.toBC hwf'.toBC (h.toBC_shape hD (hwf.weak hD))

end BorrowCheck.LLBCA

end
