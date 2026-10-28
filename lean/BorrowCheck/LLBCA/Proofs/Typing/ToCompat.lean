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
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} :
    (Value.adt T n cons αs τs vs ηs).toBC.shape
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
    (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).toBC.shape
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
theorem Subtype.toBC_shape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v')
    (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ) :
    v.toBC.shape = v'.toBC.shape :=
  (hsub.weak_compat hD hw).2.toShape

/-- Ordinary LLBCα subtyping preserves compatibility with BC types. -/
theorem CompatType.subtype {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    (hD : D.WellFormed)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hwf' : v'.WellFormed D Δ Γwf Αwf allowDead) :
    CompatType D v' τ := by
  have hwfτ : BC.Value.WellFormedL D Δ.toBC τ := by
    exact (BC.Compat.wellFormedL_iff hD hcompat).mp hwf.toBC
  exact BC.Compat.ofShapeRec hwf'.toBC hwfτ (hwf'.weak hD).toBC_closed
    ((BC.Compat.closed_iff hD hcompat).mp (hwf.weak hD).toBC_closed)
    ((hsub.toBC_shape hD (hwf.weak hD)).symm.trans hcompat.toShape)

theorem CompatType.compat {v : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ) (hτ : BC.Compat D τ τ') :
    CompatType D v τ' := by
  exact BC.Compat.trans hcompat hτ

private theorem subtypeSequence.mem_shape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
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

private theorem SharedSubtypeVT.toBC_shape {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    v.toBC.shape = τ.shape := by
  revert hwf
  induction h generalizing Γwf Αwf allowDead with
  | lit hv hτ hs =>
      intro hwf
      subst_vars
      rename_i Γ₀ m₀ transparent lit τ_lit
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
      simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using
        (pinned_toShape hwf.2.2.2.1).symm.trans (pinned_toShape ht)
  | var hv hτ hcontains =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
  | fnPtr hv hτ' hs =>
      intro hwf
      subst hv
      simpa only [Value.toBC] using hwf.fnPtr_pin.1.toShape.symm.trans hs.toShape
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
      exact congrArg₂ BC.Shape.mutBorrow (hwf.2.2.1.toShape.trans hpromise.toShape.symm)
        (ih hwf.2.2.2.1)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow
        (hwf.2.2.2.2.1.toShape.trans hpromise.toShape.symm)
        ((pinned_toShape hwf.2.2.2.2.2.1).symm.trans (pinned_toShape hcurrent))
  | cyclicMutBorrow hv hτ hdead hpromise hcurrent =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow
        (hwf.2.2.2.2.2.2.1.toShape.trans hpromise.toShape.symm)
        ((pinned_toShape hwf.2.2.2.2.2.2.2.1).symm.trans (pinned_toShape hcurrent))
  | shrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      have hs := hshared.toShape
      simp only [BC.Value.shape, BC.Shape.shrBorrow.injEq] at hs
      have h₀ := hwf.1.toShape
      simp only [BC.Value.shape, BC.Shape.shrBorrow.injEq] at h₀
      simpa [Value.toBC, BC.Value.shape] using h₀.symm.trans hs
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      have hs := hshared.toShape
      simp only [BC.Value.shape, BC.Shape.shrBorrow.injEq] at hs
      have h₀ := hwf.1.toShape
      simp only [BC.Value.shape, BC.Shape.shrBorrow.injEq] at h₀
      simpa [Value.toBC, BC.Value.shape] using h₀.symm.trans hs
  | mutLoan hv hα hmem hshared =>
      rename_i Γ₀ m₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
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
      rename_i Γ₀ m₀ v₀ τ₀ vis ℓ Α_c α β τ_f τ_view τ_seq
      intro hwf
      subst_vars
      have hlatest :
          (latestFuture τ_f τ_seq).shape = τ_view.shape :=
        (subtypeSequence.mem_shape hwf.2.2.1
          (latestFuture_mem τ_f τ_seq)).symm.trans
          (subtypeSequence.mem_shape hwf.2.2.1 hmem)
      have htarget : τ_view.shape = τ₀.shape := by
        simpa only [BC.Value.shape] using hshared.toShape
      simp only [Value.cyclicMutLoan_toBC_shape]
      exact hlatest.trans htarget
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      rename_i Γ₀ m₀ v₀ v_c τ₀ τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ α₀ β₀ α α' β β'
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
      exact (congrArg₂ BC.Shape.mutBorrow
        (hwf.2.2.2.2.2.2.1.toShape.trans hf.toShape.symm) hc).trans ht
  | cyclicResLoan hv hb hmem hshared =>
      rename_i Γ₀ m₀ v₀ v_c τ₀ τ_f τ_view τs vis ℓ Α_c β₀ β β'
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
      have hs := hwf.2.2.2.2.1
      have he := hs.latestFuture_shape.trans
        ((subtypeSequence.mem_shape hs hmem).trans hcurrent.toShape)
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow (hwf.2.2.2.1.toShape.trans hf.toShape.symm) he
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
      have hr := BC.Value.WellFormedL.resLoan_iff.mp hwf.2.1.toL
      have he := (hr.1.symm.trans hr.2.1).toShape
      have ht := hwf.2.2.2.toShape
      simp only [BC.Value.shape] at ht
      simpa only [Value.toBC, BC.Value.shape] using
        he.trans (ht.symm.trans (ih hwf.2.2.1))
  | ghost hv hi ih =>
      intro hwf
      subst_vars
      simpa only [Value.toBC] using ih hwf
  | activatedResBorrowSkip hv hi ih =>
      intro hwf
      subst_vars
      have he := hwf.2.2.toShape.symm.trans (ih hwf.2.1)
      simpa only [Value.toBC, BC.Value.shape] using he
  | virtualMutLoan hv hα hmem hshared =>
      rename_i Γ₀ m₀ v₀ τ₀ α₀ α β v_inner τ_f τ_view τ_seq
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
      rename_i Γ₀ m₀ v₀ τ₀ α₀ α v_inner τ_f τ_seq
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
      rename_i Γ₀ m₀ v₀ τ₀ v_inner τ_b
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
  | mutLoanRightExists hτ hm hinner hs ih =>
      intro hwf
      subst_vars
      exact (ih hwf).trans hs.toShape
  | resBorrowRightExists hτ hm hinner hs ih =>
      intro hwf
      subst_vars
      exact (ih hwf).trans hs.toShape
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro hwf
      subst hτ
      have hi := ih hwf
      simp only [BC.Value.shape] at hi ⊢
      exact hi.trans hcf.toShape.symm
  | resBorrowRight hτ hinner ih =>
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
  | mutBorrowExists hv hτ hm hγ hβ hcp hcur hs ih =>
      intro hwf
      subst_vars
      have ht := hs.toShape
      simp only [BC.Value.shape] at ht
      simp only [Value.toBC, BC.Value.shape]
      exact (congrArg₂ BC.Shape.mutBorrow (hwf.2.2.1.toShape.trans hcp.toShape)
        (ih hwf.2.2.2.1)).trans ht
  | cyclicMutBorrowExists hv hτ hm hβ hcp hX =>
      intro hwf
      subst_vars
      have ht := pinned_toShape hX
      simp only [BC.Value.shape, BC.Shape.mutBorrow.injEq] at ht
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow (hwf.2.2.2.2.2.2.1.toShape.trans ht.1)
        ((pinned_toShape hwf.2.2.2.2.2.2.2.1).symm.trans ht.2)
  | deadMutBorrowExists hv hτ hm hβ hcp hX =>
      intro hwf
      subst_vars
      have ht := pinned_toShape hX
      simp only [BC.Value.shape, BC.Shape.mutBorrow.injEq] at ht
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow (hwf.2.2.2.2.1.toShape.trans ht.1)
        ((pinned_toShape hwf.2.2.2.2.2.1).symm.trans ht.2)
  | mutLoanExists hv hm hle hmem hshared =>
      intro hwf
      subst_vars
      have hlatest := (subtypeSequence.mem_shape hwf.2.2.1 (latestFuture_mem _ _)).symm.trans
        (subtypeSequence.mem_shape hwf.2.2.1 hmem)
      have htarget := hshared.toShape
      simp only [BC.Value.shape] at htarget
      simp only [Value.mutLoan_toBC_shape]
      exact hlatest.trans htarget
  | virtualMutLoanExists hv hm hle hmem hshared =>
      intro hwf
      subst_vars
      have hlatest := (subtypeSequence.mem_shape hwf.2.2.2.1 (latestFuture_mem _ _)).symm.trans
        (subtypeSequence.mem_shape hwf.2.2.2.1 hmem)
      have htarget := hshared.toShape
      simp only [BC.Value.shape] at htarget
      simpa [Value.toBC, BC.Value.shape] using hlatest.trans htarget
  | fakeMutLoanExists hv hτ hm hle hinner ih =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using ih hwf
  | resBorrowExists hv hm ha hb hmem hcf hshared =>
      intro hwf
      subst_vars
      have hs := hwf.2.2.2.2.1
      have hc := hs.latestFuture_shape.trans (subtypeSequence.mem_shape hs hmem)
      have ht := hshared.toShape
      simp only [BC.Value.shape] at ht
      simp only [Value.resBorrow_toBC_shape]
      exact (congrArg₂ BC.Shape.mutBorrow
        (hwf.2.2.2.2.2.2.1.toShape.trans hcf.toShape) hc).trans ht
  | cyclicResBorrowExists hv hτ hm hb hmem hcf hs' =>
      intro hwf
      subst_vars
      have ht := hs'.toShape
      simp only [BC.Value.shape, BC.Shape.mutBorrow.injEq] at ht
      have hs := hwf.2.2.2.2.1
      have he := hs.latestFuture_shape.trans ((subtypeSequence.mem_shape hs hmem).trans ht.2)
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow (hwf.2.2.2.1.toShape.trans ht.1) he
  | resLoanExists hv hm ha hb hp hcurrent hmem hshared ih =>
      rename_i res vis ℓ α₀ β₀ α α' β β'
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
  | cyclicResLoanExists hv hm hb hmem hshared =>
      rename_i vis ℓ Α_c β₀ β β'
      intro hwf
      subst_vars
      have hs := hwf.2.2.1
      have he := hs.latestFuture_shape.trans (subtypeSequence.mem_shape hs hmem)
      have ht := hshared.toShape
      simp only [BC.Value.shape] at ht
      cases vis with
      | false => simpa only [Value.toBC] using he.trans ht
      | true => simpa only [Value.toBC, BC.Value.shape] using he.trans ht
  | adtView hv hτ hm hd hlenα hlenτ hcompat hn hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using
        compatArgs_shape hlenτ hcompat

/-! ### Closedness of the BC views -/

private theorem closed_mutBorrow {β : Option Lifetime} {p c : BC.Value} :
    (BC.Value.mutBorrow β p c).Closed ↔ p.Closed ∧ c.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_mutLoan {β : Option Lifetime} {τ : BC.Value} :
    (BC.Value.mutLoan β τ).Closed ↔ τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_shrBorrow {β : Option Lifetime} {τ : BC.Value} :
    (BC.Value.shrBorrow β τ).Closed ↔ τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_shrLoan {β : Option Lifetime} {τ : BC.Value} :
    (BC.Value.shrLoan β τ).Closed ↔ τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_resLoan {α β : Option Lifetime} {p c f : BC.Value} :
    (BC.Value.resLoan α p c β f).Closed ↔ p.Closed ∧ c.Closed ∧ f.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_resBorrow {α β : Option Lifetime} {p f : BC.Value} :
    (BC.Value.resBorrow α p β f).Closed ↔ p.Closed ∧ f.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.LC_ofOpt, true_and]

private theorem closed_box {τ : BC.Value} : (BC.Value.box τ).Closed ↔ τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn]

private theorem closed_bot {τ : BC.Value} : (BC.Value.bot τ).Closed ↔ τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn]

private theorem closed_ifThenElse {s : SymbolId} {τ₀ τ₁ : BC.Value} :
    (BC.Value.ifThenElse s τ₀ τ₁).Closed ↔ τ₀.Closed ∧ τ₁.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn]

private theorem closed_tuple {τs : List BC.Value} :
    (BC.Value.tuple τs).Closed ↔ ∀ τ ∈ τs, τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff]

private theorem closed_adt {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value} :
    (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).Closed ↔ ∀ τ ∈ τs, τ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff, List.forall_mem_map,
    BC.LftVar.LC_ofOpt, implies_true, true_and]

private theorem closed_cons {T : String} {n : Nat} {τs υs : List BC.Value} :
    (BC.Value.cons T n τs υs).Closed ↔ (∀ τ ∈ τs, τ.Closed) ∧ ∀ υ ∈ υs, υ.Closed := by
  simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff]

/-- A BC type that is well formed is structurally well formed and closed. -/
private theorem wfc {Δ : BC.TyVarCtx} {τ : BC.Value} (h : BC.Value.WellFormed D Δ τ) :
    τ.WellFormedL D Δ ∧ τ.Closed :=
  ⟨h.toL, BC.Value.WellFormed.closed _ h⟩

/-- Shared subtyping transports structural well-formedness and closedness forward. -/
private theorem sharedFwd (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hs : BC.ExtSubtype D Δ Γ Α m a b) (h : a.WellFormedL D Δ ∧ a.Closed) :
    b.WellFormedL D Δ ∧ b.Closed :=
  ⟨(hs.wellFormedL_iff hD h.2).mp h.1, (hs.closed_iff hD).mp h.2⟩

/-- `sharedFwd` for a pinned view. -/
private theorem sharedFwdPinned (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hs : Pin D Δ Γ Α m a b)
    (h : a.WellFormedL D Δ.toBC ∧ a.Closed) :
    b.WellFormedL D Δ.toBC ∧ b.Closed :=
  hs.induction (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed) h
    (fun _ _ _ hab hwa => sharedFwd hD hab hwa)

/-- Shared subtyping transports structural well-formedness and closedness backward. -/
theorem sharedBwd (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (hs : BC.ExtSubtype D Δ Γ Α m a b) (h : b.WellFormedL D Δ ∧ b.Closed) :
    a.WellFormedL D Δ ∧ a.Closed :=
  ⟨(hs.wellFormedL_iff hD ((hs.closed_iff hD).mpr h.2)).mpr h.1, (hs.closed_iff hD).mpr h.2⟩

/-- Compatibility transports structural well-formedness and closedness. -/
private theorem compatFwd (hD : D.WellFormed) {Δ : BC.TyVarCtx} {a b : BC.Value}
    (hc : BC.Compat D a b) (h : a.WellFormedL D Δ ∧ a.Closed) :
    b.WellFormedL D Δ ∧ b.Closed :=
  ⟨(BC.Compat.wellFormedL_iff hD hc).mp h.1, (BC.Compat.closed_iff hD hc).mp h.2⟩

/-- The stored type of a well-formed bottom value is well formed. -/
private theorem bot_wf_full {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {τ₀ : BC.Value} {v? : Option Value}
    (h : (Value.bot v? τ₀).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ₀ := by
  cases v? with
  | none => exact h
  | some _ => exact h.2.2.2

/-- Every shared BC view of a well-formed LLBCα value is well formed and closed. -/
private theorem SharedSubtypeVT.wellFormed_closed {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode}
    {Αwf : BC.LftSet} {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    BC.Value.WellFormedL D Δ.toBC τ ∧ τ.Closed := by
  revert hwf
  induction h generalizing Γwf Αwf allowDead with
  | lit hv hτ hs =>
      intro hwf
      subst_vars
      exact ⟨by simp only [BC.Value.WellFormedL], trivial⟩
  | fnPtr hv hτ' hs =>
      intro hwf
      subst hv
      obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
        hγ, hss, hw₀, hshape⟩ := hwf
      exact sharedFwd hD hs (wfc hw₀)
  | symbolicElim hv hτ hi ih | symbolicSubtype hv hτ hi ih =>
      intro hwf
      subst_vars
      exact ⟨by simp only [BC.Value.WellFormedL], trivial⟩
  | ifThenElseTrue hv hτ hi ht ih =>
      intro hwf
      subst_vars
      have hactual := ih hwf.1
      have halternative := sharedFwdPinned hD ht (wfc hwf.2.2.2.2)
      have hshape := (hi.toBC_shape hwf.1).symm.trans
        (hwf.2.2.1.toShape.trans ((pinned_toShape hwf.2.2.2.1).symm.trans
          (pinned_toShape ht)))
      refine ⟨?_, closed_ifThenElse.mpr ⟨hactual.2, halternative.2⟩⟩
      simp only [BC.Value.WellFormedL]
      exact ⟨BC.Compat.ofShapeRec hactual.1 halternative.1 hactual.2 halternative.2 hshape,
        hactual.1, halternative.1⟩
  | ifThenElseFalse hv hτ ht hi ih =>
      intro hwf
      subst_vars
      have hactual := ih hwf.1
      have halternative := sharedFwdPinned hD ht (wfc hwf.2.2.2.2)
      have hshape := (pinned_toShape ht).symm.trans ((pinned_toShape hwf.2.2.2.1).trans
        (hwf.2.2.1.toShape.symm.trans (hi.toBC_shape hwf.1)))
      refine ⟨?_, closed_ifThenElse.mpr ⟨halternative.2, hactual.2⟩⟩
      simp only [BC.Value.WellFormedL]
      exact ⟨BC.Compat.ofShapeRec halternative.1 hactual.1 halternative.2 hactual.2 hshape,
        halternative.1, hactual.1⟩
  | var hv hτ hcontains =>
      intro _
      subst_vars
      refine ⟨?_, trivial⟩
      simpa only [BC.Value.WellFormedL.var_iff, TyVarCtx.toBC, Set.mem_ofPred_eq]
        using hcontains
  | tuple hv hτ hlen hsubs ih =>
      intro hwf
      subst_vars
      refine ⟨BC.Value.WellFormedL.tuple_iff.mpr (fun μ hμ => ?_),
        closed_tuple.mpr (fun μ hμ => ?_)⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hμ
        exact (ih i (by omega) (Values.WellFormed.get hwf _ (by omega))).1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hμ
        exact (ih i (by omega) (Values.WellFormed.get hwf _ (by omega))).2
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨_, hvc, hsub, hwfv, hwfp⟩ := hwf
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2⟩
      have hp := sharedBwd hD hpromise hpin
      have hc := ih hwfv
      refine ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2 ?_, hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
      exact (hpromise.toShape.trans hsub.toShape.symm).trans
        (hvc.toShape.symm.trans (hcurrent.toBC_shape hwfv))
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨hpc, _, hwfp, _, hsub, hshr, hwfc₀⟩ := hwf
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.1⟩
      have hp := sharedBwd hD hpromise hpin
      have hc := sharedFwdPinned hD hcurrent (wfc hwfc₀)
      exact ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2
          (hpromise.toShape.trans (hsub.toShape.symm.trans (hpc.toShape.trans
            ((pinned_toShape hshr).symm.trans hcurrent.toShape)))), hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      /- Same argument as `deadMutBorrow`: the pinned views bound the two stored
         types, which are compatible, and BC sees nothing else. -/
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨hpc, _, _, _, hwfp, _, hsub, hshr, hwfc₀⟩ := hwf
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.2.2.1⟩
      have hp := sharedBwd hD hpromise hpin
      have hc := sharedFwdPinned hD hcurrent (wfc hwfc₀)
      exact ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2
          (hpromise.toShape.trans (hsub.toShape.symm.trans (hpc.toShape.trans
            ((pinned_toShape hshr).symm.trans hcurrent.toShape)))), hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
  | resLoan hv ha hb hp hcurrent hmem hshared ih =>
      rename_i Γ₀ m₀ v₀ v_c τ₀ τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ α₀ β₀ α α' β β'
      intro hwf
      subst_vars
      obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormedL D Δ.toBC ∧ τ_view.Closed := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact wfc hwf
        · exact wfc (hts _ hm)
      have hwp' := compatFwd hD hp (wfc hwp)
      have hwc' := ih hc
      have hguard : (BC.Value.resLoan α' τ'_p τ'_c β' τ_view).WellFormedL D Δ.toBC := by
        rw [BC.Value.WellFormedL.resLoan_iff]
        exact ⟨BC.Compat.ofShapeRec hwp'.1 hwc'.1 hwp'.2 hwc'.2
            (hp.toShape.symm.trans (hcp.toShape.symm.trans (hcurrent.toBC_shape hc))),
          BC.Compat.ofShapeRec hwp'.1 hwview.1 hwp'.2 hwview.2
            (hp.toShape.symm.trans (hpf.toShape.trans (subtypeSequence.mem_shape hs hmem))),
          hwp'.1, hwc'.1, hwview.1⟩
      exact sharedFwd hD hshared ⟨hguard, closed_resLoan.mpr ⟨hwp'.2, hwc'.2, hwview.2⟩⟩
  | resBorrow hv ha hb hmem hf hshared =>
      rename_i Γ₀ m₀ v₀ τ₀ τ_p τ_f₀ τ_f τ'_f τ_view τs res ℓ α₀ α β₀ α' β β'
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨ha₀, hb₀, hab, hres, hs, hc, hpin, hp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormedL D Δ.toBC ∧ τ_view.Closed := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact wfc hp
        · exact wfc (hts _ hm)
      have hpin' : _ ∧ _ := ⟨(hpin.wellFormedL_iff hD).mp hwf.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.1⟩
      have hwf' := sharedBwd hD hf hpin'
      have hguard : (BC.Value.resBorrow α' τ_view β' τ'_f).WellFormedL D Δ.toBC := by
        rw [BC.Value.WellFormedL.resBorrow_iff]
        exact ⟨BC.Compat.ofShapeRec hwview.1 hwf'.1 hwview.2 hwf'.2
            ((subtypeSequence.mem_shape hs hmem).symm.trans
              (hs.latestFuture_shape.symm.trans
                (hc.toShape.trans (hpin.toShape.trans hf.toShape.symm)))),
          hwview.1, hwf'.1⟩
      exact sharedFwd hD hshared ⟨hguard, closed_resBorrow.mpr ⟨hwview.2, hwf'.2⟩⟩
  | cyclicResLoan hv hb hmem hshared =>
      intro hwf
      subst_vars
      have hwview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr
          ⟨wfc hwf.2.2.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2.2.2 t ht)⟩
      have hv := hwview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | cyclicResBorrow hv hτ hb hmem hf hcurrent =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨_, _, hcl, hsub, hseq, hwff, hwfp, hts⟩ := hwf
      have hwview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr ⟨wfc hwfp, fun t ht => wfc (hts t ht)⟩
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwff.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.1⟩
      have hwf' := sharedBwd hD hf hpin
      have hwc' := sharedFwd hD hcurrent (hwview _ hmem)
      exact ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hwf'.1 hwc'.1 hwf'.2 hwc'.2
          ((hf.toShape.trans hsub.toShape.symm).trans (hcl.toShape.trans
            (hseq.latestFuture_shape.trans
              ((subtypeSequence.mem_shape hseq hmem).trans hcurrent.toShape)))),
          hwf'.1, hwc'.1⟩,
        closed_mutBorrow.mpr ⟨hwf'.2, hwc'.2⟩⟩
  | activatedResLoan hv hτ hd hp hc hinner ih =>
      intro hwf
      subst_vars
      have hr := BC.Value.WellFormedL.resLoan_iff.mp hwf.2.1.toL
      have hrc := closed_resLoan.mp (BC.Value.WellFormed.closed _ hwf.2.1)
      have hwp := compatFwd hD hp ⟨hr.2.2.1, hrc.1⟩
      have hwc := sharedFwd hD hc ⟨hr.2.2.2.1, hrc.2.1⟩
      have hwf' := ih hwf.2.2.1
      have hwfL := BC.Value.WellFormedL.mutLoan_iff.mp hwf'.1
      have hwfC := closed_mutLoan.mp hwf'.2
      have hs := hinner.toBC_shape hwf.2.2.1
      have ht := hwf.2.2.2.toShape
      simp only [BC.Value.shape] at hs ht
      refine ⟨?_, closed_resLoan.mpr ⟨hwp.2, hwc.2, hwfC⟩⟩
      simp only [BC.Value.WellFormedL]
      exact ⟨BC.Compat.ofShapeRec hwp.1 hwc.1 hwp.2 hwc.2
          (hp.toShape.symm.trans (hr.1.toShape.trans hc.toShape)),
        BC.Compat.ofShapeRec hwp.1 hwfL hwp.2 hwfC
          (hp.toShape.symm.trans (hr.2.1.toShape.trans (ht.symm.trans hs))),
        hwp.1, hwc.1, hwfL⟩
  | activatedResBorrow hv hτ hinner ih =>
      intro hwf
      subst_vars
      have hr := ih hwf.2.1
      have h₁ := BC.Value.WellFormedL.mutBorrow_iff.mp hr.1
      have h₂ := closed_mutBorrow.mp hr.2
      exact ⟨BC.Value.WellFormedL.resBorrow_iff.mpr ⟨h₁.1.symm, h₁.2.2, h₁.2.1⟩,
        closed_resBorrow.mpr ⟨h₂.2, h₂.1⟩⟩
  | activatedResLoanSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.1
  | ghost hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf
  | activatedResBorrowSkip hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.1
  | shrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      have h0 := wfc hwf.2.2.1
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.shrBorrow_iff.mpr h0.1, closed_shrBorrow (β := some _) |>.mpr h0.2⟩
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      have h0 := wfc hwf.2.2.2
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.shrBorrow_iff.mpr h0.1, closed_shrBorrow.mpr h0.2⟩
  | mutLoan hv hα hmem hshared =>
      intro hwf
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr ⟨wfc hwf.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2 t ht)⟩
      have hv := hview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | cyclicMutLoan hv hmem hshared =>
      intro hwf
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr ⟨wfc hwf.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2 t ht)⟩
      have hv := hview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | virtualMutLoan hv hα hmem hshared =>
      intro hwf
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr
          ⟨wfc hwf.2.2.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2.2.2 t ht)⟩
      have hv := hview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | fakeMutLoan hv hτ hα hinner ih =>
      intro hwf
      subst_vars
      have h := ih hwf
      exact ⟨BC.Value.WellFormedL.mutLoan_iff.mpr h.1, closed_mutLoan.mpr h.2⟩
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
      have h := ih hwf.2
      exact ⟨BC.Value.WellFormedL.shrLoan_iff.mpr h.1, closed_shrLoan.mpr h.2⟩
  | box hv hτ hinner ih =>
      intro hwf
      subst_vars
      have h := ih hwf
      exact ⟨BC.Value.WellFormedL.box_iff.mpr h.1, closed_box.mpr h.2⟩
  | botBot hv hτ hcompat =>
      intro hwf
      subst_vars
      have h := compatFwd hD hcompat (wfc (bot_wf_full hwf))
      exact ⟨BC.Value.WellFormedL.bot_iff.mpr h.1, closed_bot.mpr h.2⟩
  | botEnter hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2.2.1
  | adt hv hτ hd hlenα hlenτ hcompat hm hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd₀, _, _, ht, _⟩, _, hargs⟩ := hwf
      obtain rfl := hd₀.unique hd
      refine ⟨BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simpa using hlenα.symm, ht.symm.trans hlenτ⟩, fun τ hτ => ?_⟩,
        closed_adt.mpr (fun τ hτ => ?_)⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (compatFwd hD (hcompat j (by omega))
          (wfc (hargs _ (List.getElem_mem (by omega))))).1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (compatFwd hD (hcompat j (by omega))
          (wfc (hargs _ (List.getElem_mem (by omega))))).2
  | cons hv hτ hlenτ hcompat hlen hfields ih =>
      rename_i Γ₀ m₀ v₀ τ₀ T n cons αs? τs τs' vs ηs μs
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd, hshape, hα, ht, hmlt, -, hrest⟩, hvs, hargs⟩ := hwf
      obtain ⟨hlenf, hcompatf, _⟩ := hrest _ rfl
      have hargs' : ∀ τ ∈ τs', BC.Value.WellFormedL D Δ.toBC τ ∧ τ.Closed := by
        intro τ hτ
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact compatFwd hD (hcompat j (by omega)) (wfc (hargs _ (List.getElem_mem (by omega))))
      have hwft : BC.Value.WellFormedL D Δ.toBC
          (.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs') :=
        BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simp, ht.symm.trans hlenτ⟩, fun τ hτ => (hargs' τ hτ).1⟩
      have hwfadt : BC.Value.WellFormedL D Δ.toBC
          (.adt T ((αs?.getD (List.replicate T_d.lifetimes.length none)).map BC.LftVar.ofOpt)
            τs) := by
        refine BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, ?_, ht.symm⟩, (fun _x _hx => (hargs _x _hx).toL)⟩
        cases αs? with
        | none => simp
        | some αs => simpa using (hα αs rfl).symm
      have hτsC : ∀ τ ∈ τs, τ.Closed := fun τ hτ => BC.Value.WellFormed.closed _ (hargs τ hτ)
      have hτs'C : ∀ τ ∈ τs', τ.Closed := fun τ hτ => (hargs' τ hτ).2
      have hμ : ∀ k (hk : k < μs.length),
          BC.Value.WellFormedL D Δ.toBC μs[k] ∧ μs[k].Closed := fun k hk =>
        ih k (by omega) (Values.WellFormed.get hvs _ (by omega))
      refine ⟨BC.Value.WellFormedL.cons_iff.mpr
        ⟨fun τ hτ => (hargs' τ hτ).1, ⟨T_d, hd, ht.symm.trans hlenτ, hmlt, ?_, ?_⟩, ?_⟩,
        closed_cons.mpr ⟨hτs'C, fun υ hυ => ?_⟩⟩
      · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
        omega
      · intro k hk hk'
        have hkvs := lt_of_lt_of_eq hk' hlen.symm
        have hkf := lt_of_lt_of_eq hkvs hlenf
        refine BC.Compat.ofShapeRec
          (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwft k hk)
          (hμ k hk').1
          (BC.TypeDecl.fieldTypes_closed hD hd hτs'C _ (List.getElem_mem hk))
          (hμ k hk').2 ?_
        have hc := hcompatf k hkvs hkf
        refine ((BC.TypeDecl.fieldTypes_compatRec hD hd hwft hwfadt
          (compatArgs_shape hlenτ hcompat).symm hτs'C hτsC k hk hkf).toShape).trans
          (hc.toShape.symm.trans ?_)
        exact (hfields k hkvs).toBC_shape (Values.WellFormed.get hvs _ hkvs)
      · intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact (hμ k hk).1
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact (hμ k hk).2
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      have h := compatFwd hD hcompat ⟨hwf.toBC, (hwf.weak hD).toBC_closed⟩
      exact ⟨BC.Value.WellFormedL.bot_iff.mpr h.1, closed_bot.mpr h.2⟩
  | shrLoanLeft hv hinner ih =>
      intro hwf
      subst_vars
      exact ih hwf.2
  | mutLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      have h := ih hwf
      exact ⟨BC.Value.WellFormedL.mutLoan_iff.mpr h.1, closed_mutLoan.mpr h.2⟩
  | shrLoanRight hτ hinner ih =>
      intro hwf
      subst_vars
      have h := ih hwf
      exact ⟨BC.Value.WellFormedL.shrLoan_iff.mpr h.1, closed_shrLoan.mpr h.2⟩
  | mutLoanRightExists hτ hm hinner hs ih =>
      intro hwf
      subst_vars
      exact sharedFwd hD hs (ih hwf)
  | resBorrowRightExists hτ hm hinner hs ih =>
      intro hwf
      subst_vars
      exact sharedFwd hD hs (ih hwf)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      intro hwf
      subst hτ
      have hF := ih hwf
      have hwfF := BC.Value.WellFormedL.mutLoan_iff.mp hF.1
      have hcF := closed_mutLoan.mp hF.2
      have hC := (BC.Compat.closed_iff hD hcf).mpr hcF
      have hwfC := (BC.Compat.wellFormedL_iff hD hcf).mpr hwfF
      have hwfP := (BC.Compat.wellFormedL_iff hD hpc).mpr hwfC
      exact ⟨BC.Value.WellFormedL.resLoan_iff.mpr ⟨hpc, hpc.trans hcf, hwfP, hwfC, hwfF⟩,
        closed_resLoan.mpr ⟨(BC.Compat.closed_iff hD hpc).mpr hC, hC, hcF⟩⟩
  | resBorrowRight hτ hinner ih =>
      intro hwf
      subst hτ
      have hB := ih hwf
      have h₁ := BC.Value.WellFormedL.mutBorrow_iff.mp hB.1
      have h₂ := closed_mutBorrow.mp hB.2
      exact ⟨BC.Value.WellFormedL.resBorrow_iff.mpr ⟨h₁.1.symm, h₁.2.2, h₁.2.1⟩,
        closed_resBorrow.mpr ⟨h₂.2, h₂.1⟩⟩
  | mutBorrowExists hv hτ hm hγ hβ hcp hcur hs ih =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨_, hvc, hsub, hwfv, hwfp⟩ := hwf
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2⟩
      have hp := compatFwd hD hcp hpin
      have hc := ih hwfv
      exact sharedFwd hD hs ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2
          ((hcp.toShape.symm.trans hsub.toShape.symm).trans
            (hvc.toShape.symm.trans (hcur.toBC_shape hwfv))), hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
  | cyclicMutBorrowExists hv hτ hm hβ hcp hX =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨hpc, _, _, _, hwfp, _, hsub, hshr, hwfc₀⟩ := hwf
      have hp : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.2.2.1⟩
      have hc := wfc hwfc₀
      exact sharedFwdPinned hD hX ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2
          (hsub.toShape.symm.trans (hpc.toShape.trans (pinned_toShape hshr).symm)), hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
  | deadMutBorrowExists hv hτ hm hβ hcp hX =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨hpc, _, hwfp, _, hsub, hshr, hwfc₀⟩ := hwf
      have hp : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwfp.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.1⟩
      have hc := wfc hwfc₀
      exact sharedFwdPinned hD hX ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hp.1 hc.1 hp.2 hc.2
          (hsub.toShape.symm.trans (hpc.toShape.trans (pinned_toShape hshr).symm)), hp.1, hc.1⟩,
        closed_mutBorrow.mpr ⟨hp.2, hc.2⟩⟩
  | mutLoanExists hv hm hle hmem hshared =>
      intro hwf
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr ⟨wfc hwf.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2 t ht)⟩
      have hv := hview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | virtualMutLoanExists hv hm hle hmem hshared =>
      intro hwf
      subst_vars
      have hview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr
          ⟨wfc hwf.2.2.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2.2.2 t ht)⟩
      have hv := hview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | fakeMutLoanExists hv hτ hm hle hinner ih =>
      intro hwf
      subst_vars
      have h := ih hwf
      exact ⟨BC.Value.WellFormedL.mutLoan_iff.mpr h.1, closed_mutLoan.mpr h.2⟩
  | resBorrowExists hv hm ha hb hmem hcf hshared =>
      rename_i τ_f₀ τ_f τ'_f τ_view τs res ℓ α₀ α β₀ α' β β'
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨ha₀, hb₀, hab, hres, hs, hc, hpin, hp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormedL D Δ.toBC ∧ τ_view.Closed := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact wfc hp
        · exact wfc (hts _ hm)
      have hpin' : _ ∧ _ := ⟨(hpin.wellFormedL_iff hD).mp hwf.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.2.1⟩
      have hwf' := compatFwd hD hcf hpin'
      have hguard : (BC.Value.resBorrow α' τ_view β' τ'_f).WellFormedL D Δ.toBC := by
        rw [BC.Value.WellFormedL.resBorrow_iff]
        exact ⟨BC.Compat.ofShapeRec hwview.1 hwf'.1 hwview.2 hwf'.2
            ((subtypeSequence.mem_shape hs hmem).symm.trans
              (hs.latestFuture_shape.symm.trans
                (hc.toShape.trans (hpin.toShape.trans hcf.toShape)))),
          hwview.1, hwf'.1⟩
      exact sharedFwd hD hshared ⟨hguard, closed_resBorrow.mpr ⟨hwview.2, hwf'.2⟩⟩
  | cyclicResBorrowExists hv hτ hm hb hmem hcf hs' =>
      intro hwf
      subst_vars
      have hwk := Value.WellFormed.weak hwf hD
      obtain ⟨_, _, hcl, hsub, hseq, hwff, hwfp, hts⟩ := hwf
      have hwview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr ⟨wfc hwfp, fun t ht => wfc (hts t ht)⟩
      have hpin : _ ∧ _ := ⟨(hsub.wellFormedL_iff hD).mp hwff.toL,
        BC.Value.WellFormed.closed _ hwk.2.2.2.1⟩
      have hwc := hwview _ hmem
      exact sharedFwd hD hs' ⟨BC.Value.WellFormedL.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShapeRec hpin.1 hwc.1 hpin.2 hwc.2
          (hsub.toShape.symm.trans (hcl.toShape.trans (hseq.latestFuture_shape.trans
            (subtypeSequence.mem_shape hseq hmem)))), hpin.1, hwc.1⟩,
        closed_mutBorrow (β := some _) |>.mpr ⟨hpin.2, hwc.2⟩⟩
  | resLoanExists hv hm ha hb hp hcurrent hmem hshared ih =>
      rename_i τ_p τ'_p τ'_c τ_f τ_view τs res vis ℓ α₀ β₀ α α' β β'
      intro hwf
      subst_vars
      obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
      have hwview : τ_view.WellFormedL D Δ.toBC ∧ τ_view.Closed := by
        rcases List.mem_cons.mp hmem with rfl | hm
        · exact wfc hwf
        · exact wfc (hts _ hm)
      have hwp' := compatFwd hD hp (wfc hwp)
      have hwc' := ih hc
      have hguard : (BC.Value.resLoan α' τ'_p τ'_c β' τ_view).WellFormedL D Δ.toBC := by
        rw [BC.Value.WellFormedL.resLoan_iff]
        exact ⟨BC.Compat.ofShapeRec hwp'.1 hwc'.1 hwp'.2 hwc'.2
            (hp.toShape.symm.trans (hcp.toShape.symm.trans (hcurrent.toBC_shape hc))),
          BC.Compat.ofShapeRec hwp'.1 hwview.1 hwp'.2 hwview.2
            (hp.toShape.symm.trans (hpf.toShape.trans (subtypeSequence.mem_shape hs hmem))),
          hwp'.1, hwc'.1, hwview.1⟩
      exact sharedFwd hD hshared ⟨hguard, closed_resLoan.mpr ⟨hwp'.2, hwc'.2, hwview.2⟩⟩
  | cyclicResLoanExists hv hm hb hmem hshared =>
      intro hwf
      subst_vars
      have hwview : ∀ t ∈ _ :: _, BC.Value.WellFormedL D Δ.toBC t ∧ t.Closed :=
        List.forall_mem_cons.mpr
          ⟨wfc hwf.2.2.2.2.2.1, fun t ht => wfc (hwf.2.2.2.2.2.2 t ht)⟩
      have hv := hwview _ hmem
      exact sharedFwd hD hshared
        ⟨BC.Value.WellFormedL.mutLoan_iff.mpr hv.1, closed_mutLoan.mpr hv.2⟩
  | adtView hv hτ hm hd hlenα hlenτ hcompat hn hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd₀, _, _, ht, _⟩, _, hargs⟩ := hwf
      obtain rfl := hd₀.unique hd
      refine ⟨BC.Value.WellFormedL.adt_iff.mpr
          ⟨⟨T_d, hd, by simpa using hlenα.symm, ht.symm.trans hlenτ⟩, fun τ hτ => ?_⟩,
        closed_adt.mpr (fun τ hτ => ?_)⟩
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (compatFwd hD (hcompat j (by omega))
          (wfc (hargs _ (List.getElem_mem (by omega))))).1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
        exact (compatFwd hD (hcompat j (by omega))
          (wfc (hargs _ (List.getElem_mem (by omega))))).2

/-- Every shared BC view of a well-formed LLBCα value is itself a well-formed BC
type. Together with `Value.WellFormed.toBC` this discharges both sides of the
`BC.Compat.ofShape` obligation in `SharedSubtypeVT.toCompat`. -/
theorem SharedSubtypeVT.wellFormed {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    BC.Value.WellFormedL D Δ.toBC τ :=
  (h.wellFormed_closed hD hwf).1

/-- Every shared BC view of a well-formed LLBCα value is closed. -/
theorem SharedSubtypeVT.closed {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    τ.Closed :=
  (h.wellFormed_closed hD hwf).2

/-- `SharedSubtypeVT.mono_strict` for a well-formed value (in any context): its target is
    then well formed. -/
theorem SharedSubtypeVT.mono_of_wf {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVT D Δ Γ' .sharedStrict v τ :=
  h.mono_strict hD hΓΓ' ((h.wellFormed hD hwf).toWF (h.closed hD hwf))

/-- `SharedSubtypeVT.mono` for a well-formed value (in any context), in any shared mode. -/
theorem SharedSubtypeVT.mono_of_wf_shared {Δ : TyVarCtx} {Γ Γ' Γwf : LftCtx}
    {m : BC.ExtSubtypeMode} {Αwf : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : SharedSubtypeVT D Δ Γ m v τ) (hm : m.IsShared) :
    SharedSubtypeVT D Δ Γ' m v τ :=
  h.mono hD hm hΓΓ' ((h.wellFormed hD hwf).toWF (h.closed hD hwf))

/-- Every shared BC view of a well-formed LLBCα value is well formed. -/
theorem SharedSubtypeVT.wellFormedWF {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    BC.Value.WellFormed D Δ.toBC τ :=
  (h.wellFormed hD hwf).toWF (h.closed hD hwf)

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {m : BC.ExtSubtypeMode} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ m v τ) :
    CompatType D v τ :=
  BC.Compat.ofShapeRec hwf.toBC (h.wellFormed hD hwf) (hwf.weak hD).toBC_closed (h.closed hD hwf)
    (h.toBC_shape hwf)

/-- LLBCα typing implies compatibility with the observed BC type. -/
private theorem HasType.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf)
    (h : HasType D Δ Γ Α v τ) :
    CompatType D v τ :=
  h.toCompatRec hD hwf.toBC

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
private theorem Subtype.toCompat {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γwf : LftCtx}
    {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf) (hwf' : v'.WellFormed D Δ Γwf Αwf)
    (h : Subtype D Δ Γ Α Λ v v') :
    Compat D v v' :=
  BC.Compat.ofShapeRec hwf.toBC hwf'.toBC (hwf.weak hD).toBC_closed (hwf'.weak hD).toBC_closed
    (h.toBC_shape hD (hwf.weak hD))

end BorrowCheck.LLBCA

end
