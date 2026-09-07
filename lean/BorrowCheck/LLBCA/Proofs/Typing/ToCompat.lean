module

public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Both branches of `Value.toBC` on an ADT produce a BC value whose `Shape` is
    `BC.Shape.adt` over the type arguments: `BC.Value.shape` gives a
    constructor application the shape of its ADT, so neither the constructor index
    nor the fields play any role. -/
private theorem Value.adt_toBC_shape {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value} :
    (Value.adt T n? cons αs τs vs).toBC.shape
      = BC.Shape.adt T (τs.map BC.Value.shape) := by
  match n?, cons with
  | some n, true => simp only [Value.toBC, BC.Value.shape]
  | some n, false => simp only [Value.toBC, BC.Value.shape]
  | none, _ => simp only [Value.toBC, BC.Value.shape]

/-- Both branches of `Value.toBC` on a mutable loan produce a BC value with the
    shape of the loan's latest future view: `ToBc-MutLoan-Visible` wraps that view
    in a BC mutable loan, `ToBc-MutLoan-Hidden` exposes it directly, and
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
    shape of the payload: `ToBc-SharedLoan-Visible` wraps it in a BC shared loan,
    which `BC.Value.shape` erases, and `ToBc-SharedLoan-Hidden` exposes it
    directly. -/
private theorem Value.shrLoan_toBC_shape {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem latestFuture_eq_getElem? (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs = (τ_f :: τs)[τs.length] := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture, List.length_cons]
      simpa using ih τ

/-- Ordinary LLBCα subtyping preserves the shape of deterministic conversion. -/
theorem Subtype.toBC_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {v v' : Value} (hsub : Subtype D Δ Γ Α Λ v v') :
    v.toBC.shape = v'.toBC.shape := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ =>
      v.toBC.shape = v'.toBC.shape)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    rfl
  case transRule =>
    intros
    exact (by assumption : _ = _).trans (by assumption : _ = _)
  case mutBorrow =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    exact congrArg₂ BC.Shape.mutBorrow
      (BC.Subtype.toShape (by assumption)).symm
      (by assumption)
  case deadMutBorrow =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    exact congrArg₂ BC.Shape.mutBorrow
      (BC.Subtype.toShape (by assumption)).symm
      (BC.Subtype.toShape (by assumption))
  case shrBorrow =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.SharedSubtype.toShape (by assumption)
  case cyclicMutBorrow =>
    intros
    subst_vars
    /- Both sides convert to a BC mutable borrow over the stored types, and
       `Subtype-CyclicMutableBorrow` relates those by subtyping: contravariantly
       on the promise, covariantly on the current view. -/
    simp only [Value.toBC, BC.Value.shape]
    exact congrArg₂ BC.Shape.mutBorrow
      (BC.Subtype.toShape (by assumption)).symm
      (BC.Subtype.toShape (by assumption))
  case deadShrBorrow =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.SharedSubtype.toShape (by assumption)
  case mutBorrowDeadRight =>
    intros
    subst_vars
    simp only [Value.toBC]
    rcases (by assumption : CompatType D _ _) with ⟨τ_v, hto, hcompat⟩
    exact (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
  case shrBorrowDeadRight =>
    intros
    subst_vars
    simp only [Value.toBC]
    rcases (by assumption : CompatType D _ _) with ⟨τ_v, hto, hcompat⟩
    exact (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
  case mutLoan =>
    intros
    subst_vars
    /- Subtype-MutableLoan leaves the two visibilities unconstrained, but both
       ToBc-MutLoan rules yield the shape of the latest future view. -/
    simp only [Value.mutLoan_toBC_shape]
    exact subtypeSequence.prefixLatest_shape
      (by assumption) (by assumption)
  case cyclicMutLoan =>
    intros
    subst_vars
    simp only [Value.cyclicMutLoan_toBC_shape]
    exact subtypeSequence.prefixLatest_shape
      (by assumption) (by assumption)
  case virtualMutLoan =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    exact subtypeSequence.prefixLatest_shape
      (by assumption) (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast hsubs htos ihSubs
    subst v
    simp only [Value.toBC, BC.Value.shape]
    let stored := τ_f :: τ_seq
    have hj : τ_seq.length < stored.length := by
      simp [stored]
    have hto := htos τ_seq.length hj
    change (latestFuture τ_f τ_seq).shape = v'.toBC.shape
    calc
      (latestFuture τ_f τ_seq).shape =
          (vl[τ_seq.length + 1]'(by
            simp only [List.length_cons] at hlen
            omega)).toBC.shape := by
        rw [hto.toBC_eq]
        rw [latestFuture_eq_getElem?]
      _ = v'.toBC.shape := by
        have hlast' :
            vl[τ_seq.length + 1]'(by
              simp only [List.length_cons] at hlen
              omega) = v' := by
          simpa using hlast
        exact congrArg (fun w => w.toBC.shape) hlast'
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case shrLoan =>
    intros
    subst_vars
    simp only [Value.shrLoan_toBC_shape]
    assumption
  case shrLoanDeadLeft =>
    intros
    subst_vars
    simp only [Value.shrLoan_toBC_shape]
    assumption
  case box =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hsubs ih
    subst v
    subst v'
    simp only [Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
    apply List.ext_getElem
    · simpa using hlen
    · intro i hi hi'
      simpa only [List.getElem_map] using ih i (by simpa using hi)
  case bot =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    rcases (by assumption : CompatType D _ _) with ⟨τ_v, hto, hcompat⟩
    exact (by assumption : _ = _).trans
      ((congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape)
  case botBotEmpty =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.Compat.toShape (by assumption)
  case botBotValue =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.Compat.toShape (by assumption)
  case virtualMutLoanRight =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    have hto := (by assumption : ToBC _ _)
    have hbase := (by assumption : BC.Subtype _ _ _ _ _ _)
    have hseq := (by assumption : subtypeSequence _ _ _ _ _ _)
    exact (by assumption : _ = _).trans
      ((congrArg BC.Value.shape hto.toBC_eq).trans
        (hbase.toShape.trans
          (hseq.latestFuture_shape).symm))
  case fakeMutLoanRight =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case shrLoanRight =>
    intros
    subst_vars
    simp only [Value.shrLoan_toBC_shape]
    assumption
  case adt =>
    intro Α Λ v v' T n? cons cons' αs αs' τs τs' vs vs'
      hv hv' hsub hlen hsubs ih hcons hcons'
    subst v
    subst v'
    -- both sides convert to a BC value whose shape is `BC.Shape.adt` over the
    -- type arguments, and `Subtype-Adt` relates those directly
    rw [Value.adt_toBC_shape, Value.adt_toBC_shape]
    simpa only [BC.Value.shape] using hsub.toShape
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

public meta section
/-- Discharges the `Value.ConsIndexedDeep` side condition of `CompatType.subtype` and
    `Subtype.toCompat` from a well-formedness hypothesis in the context. -/
macro "consdeep" : tactic => `(tactic| first
  | assumption
  | (apply Value.ConsIndexedDeep.toConsIndexed; assumption)
  | (apply Value.WellFormed.consIndexedDeep; assumption)
  | (apply Value.WellFormed.consIndexedDeep; simp_all only []; assumption)
  | (apply Value.WellFormed.consIndexedDeep; tauto))

end

public meta section
/-- Discharges the `Value.ConsIndexed` side condition of `ToBC.total` from a
    well-formedness hypothesis in the context. -/
macro "consindexed" : tactic => `(tactic| first
  | assumption
  | (apply Value.WellFormed.consIndexed; assumption)
  | (apply Value.ConsIndexedDeep.toConsIndexed; assumption)
  | (apply Value.WellFormed.consIndexed
     first
       | assumption
       | (simp_all only []; assumption)
       | tauto)
  | (apply Value.ConsIndexedDeep.toConsIndexed
     apply Value.WellFormed.consIndexedDeep
     first | assumption | tauto))

end

/-- Ordinary LLBCα subtyping preserves compatibility with BC types. -/
theorem CompatType.subtype {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool}
    (hD : D.WellFormed)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Α Λ v v')
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (hwf' : v'.WellFormed D Δ Γwf Αwf allowDead)
    (hv : v.ConsIndexedDeep) :
    CompatType D v' τ := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ := by
    refine (BC.Compat.wellFormed_iff hD hcompat).mp ?_
    rw [← hto.toBC_eq]
    exact hwf.toBC
  refine ⟨v'.toBC,
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ (hsub.consIndexedDeep hv)),
    BC.Compat.ofShape hwf'.toBC hwfτ ?_⟩
  exact (hsub.toBC_shape).symm.trans
    (hto.toBC_eq ▸ hcompat.toShape)

theorem CompatType.compat {v : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ) (hτ : BC.Compat D τ τ') :
    CompatType D v τ' := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  exact ⟨τ_v, hto, BC.Compat.trans hcompat hτ⟩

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
  | lit hv hτ =>
      intro hwf
      subst_vars
      simp only [Value.toBC]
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
      obtain ⟨τ_v, hto, hcompat⟩ := hwf.2.2.1
      have hinnerShape :
          v_inner.toBC.shape =
            (BC.Value.mutBorrow α τ_p τ_c).shape :=
        (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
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
      obtain ⟨τ_v, hto, hcompat⟩ := hwf.2.1
      have hinnerShape :
          v_inner.toBC.shape = (BC.Value.shrBorrow α τ_b).shape :=
        (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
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
         both ToBc-MutLoan rules give the shape of the latest future view. -/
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
      obtain ⟨τ_v, hto, hbase⟩ := hwf.2.2.1
      have hinnerBase :
          v_inner.toBC.shape = τ_f.shape :=
        (congrArg BC.Value.shape hto.toBC_eq).trans hbase.toShape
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
      obtain ⟨τ_v, hto, hcompat⟩ := hwf.2.1
      have hinnerShape : v_inner.toBC.shape = τ_b.shape :=
        (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
      simpa [Value.toBC, BC.Value.shape] using
        hinnerShape.symm.trans (ih hwf.2.2.1)
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hcompat⟩ := hcompat
      simpa [Value.toBC, BC.Value.shape, hto.toBC_eq] using hcompat.toShape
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
      obtain ⟨τ_v, hto, hcompat⟩ := hcompat
      simpa [hto.toBC_eq] using hcompat.toShape
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hcompat⟩ := hcompat
      simpa [hto.toBC_eq] using hcompat.toShape
  | adt hv hτ hd hcompat hidx hm hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      /- The value converts to a BC value shaped `BC.Shape.adt` over its own type
         arguments, so the goal is that they agree shape-wise with the target's.
         That is exactly `SharedSubtype-Adt`'s compatibility premise: `Compat`
         at an ADT is shape equality of the arguments. -/
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape] using hcompat.toShape
  | cons hv hτ hcompat hlen hfields ih =>
      intro hwf
      subst_vars
      /- `SharedSubtype-Cons`'s compatibility premise is shape equality of the
         two argument vectors, and `BC.Value.shape` gives a constructor
         application the shape of its ADT, so the target being a constructor
         application rather than an ADT changes nothing. -/
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape] using hcompat.toShape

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
  | lit hv hτ =>
      intro _
      subst_vars
      simp [BC.Literal.Val.toType]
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
      obtain ⟨τ_v, hto, hvc⟩ := hwf.2.1
      have hwfp := (BC.Compat.wellFormed_iff hD hpromise).mp hwf.2.2.2
      have hwfc := ih hwf.2.2.1
      refine BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShape hwfp hwfc ?_, hwfp, hwfc⟩
      exact hpromise.toShape.symm.trans
        (hvc.toShape.symm.trans
          ((congrArg BC.Value.shape hto.toBC_eq).symm.trans
            (hcurrent.toBC_shape hwf.2.2.1)))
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
  | adt hv hτ hd hcompat hidx hm hfieldTypes hlen hfields ih =>
      intro hwf
      subst_vars
      /- The value's own well-formedness gives
         `BC.Value.WellFormed D Δ.toBC (adt T ᾱ τ̄)`, and `SharedSubtype-Adt`'s
         compatibility premise transports well-formedness across compatible
         values. -/
      exact (BC.Compat.wellFormed_iff hD hcompat).mp hwf.2.2
  | cons hv hτ hcompat hlen hfields ih =>
      intro hwf
      subst_vars
      obtain ⟨⟨T_d, hd, _, _, m, hidx, hmlt, hrest⟩, hvs, hwfadt⟩ := hwf
      injection hidx with hidx
      subst hidx
      obtain ⟨hlenf, hcompatf, _⟩ := hrest _ rfl
      have hwft := (BC.Compat.wellFormed_iff hD hcompat).mp hwfadt
      have hshape := BC.Compat.toShape hcompat
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at hshape
      refine BC.Value.WellFormed.cons_iff.mpr ⟨hwft, ⟨T_d, hd, hmlt, ?_, ?_⟩, ?_⟩
      · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
        omega
      · intro k hk hk'
        have hkvs := lt_of_lt_of_eq hk' hlen.symm
        have hkf := lt_of_lt_of_eq hkvs hlenf
        refine BC.Compat.ofShape
          (BC.TypeDecl.fieldTypes_wellFormed hD hd hwft k hk)
          (ih k hkvs (Values.WellFormed.get hvs _ hkvs)) ?_
        obtain ⟨τ_v, hto, hc⟩ := hcompatf k hkvs hkf
        refine ((BC.TypeDecl.fieldTypes_compat hD hd hwft hwfadt hshape.2.symm
          k hk hkf).toShape).trans (hc.toShape.symm.trans ?_)
        rw [← hto.toBC_eq]
        exact (hfields k hkvs).toBC_shape (Values.WellFormed.get hvs _ hkvs)
      · intro υ hυ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
        exact ih k (by omega) (Values.WellFormed.get hvs _ (by omega))
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hc⟩ := hcompat
      refine BC.Value.WellFormed.bot_iff.mpr
        ((BC.Compat.wellFormed_iff hD hc).mp ?_)
      rw [← hto.toBC_eq]
      exact hwf.toBC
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
      obtain ⟨τ_v, hto, hc⟩ := hcompat
      refine (BC.Compat.wellFormed_iff hD hc).mp ?_
      rw [← hto.toBC_eq]
      exact hwf.toBC
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hc⟩ := hcompat
      refine (BC.Compat.wellFormed_iff hD hc).mp ?_
      rw [← hto.toBC_eq]
      exact hwf.toBC

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf : BC.LftSet}
    {allowDead : Bool}
    (hD : D.WellFormed) {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (h : SharedSubtypeVT D Δ Γ v τ) :
    CompatType D v τ :=
  ⟨v.toBC, ToBC.total (Value.WellFormed.consIndexed _ hwf),
    BC.Compat.ofShape hwf.toBC (h.wellFormed hD hwf) (h.toBC_shape hwf)⟩

/-- LLBCα typing implies compatibility with the observed BC type. -/
private theorem HasType.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γwf Αwf)
    (h : HasType D Δ Γ Α v τ) :
    CompatType D v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  refine ⟨τ_v, hto, hsub.toCompat hD ?_⟩
  rw [← hto.toBC_eq]
  exact hwf.toBC

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
private theorem Subtype.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Α Αwf : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value}
    (hwf : v.WellFormed D Δ Γwf Αwf) (hwf' : v'.WellFormed D Δ Γwf Αwf)
    (h : Subtype D Δ Γ Α Λ v v') (hv : v.ConsIndexedDeep) :
    Compat D v v' :=
  ⟨v.toBC, v'.toBC,
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ hv),
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ (h.consIndexedDeep hv)),
    BC.Compat.ofShape hwf.toBC hwf'.toBC (h.toBC_shape)⟩

end BorrowCheck.LLBCA

end
