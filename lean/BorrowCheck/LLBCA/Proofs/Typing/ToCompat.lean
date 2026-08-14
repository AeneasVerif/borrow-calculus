import BorrowCheck.LLBCA.Proofs.WellFormed
import BorrowCheck.LLBCA.Proofs.Typing.ToBC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Both branches of `Value.toBC` on an ADT produce a BC value whose `Shape` is
    `BC.Shape.adt` over the *current* type arguments: `BC.Value.shape` gives a
    constructor application the shape of its ADT, so neither the constructor index
    nor the fields play any role. -/
theorem Value.adt_toBC_shape {T : String} {n? : Option Nat} {cons : Bool}
    {αs βs : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value} :
    (Value.adt T n? cons αs τs βs τs' vs).toBC.shape
      = BC.Shape.adt T (τs'.map BC.Value.shape) := by
  match n?, cons with
  | some n, true => simp only [Value.toBC, BC.Value.shape]
  | some n, false => simp only [Value.toBC, BC.Value.shape]
  | none, _ => simp only [Value.toBC, BC.Value.shape]

theorem latestFuture_eq_getElem? (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs = (τ_f :: τs)[τs.length] := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture, List.length_cons]
      simpa using ih τ

/-- Ordinary LLBCα subtyping preserves the shape of deterministic conversion. -/
theorem Subtype.toBC_shape {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
    (hD : D.WellFormed)
    {v v' : Value} (hsub : Subtype D Δ Γ Λ v v') :
    v.toBC.shape = v'.toBC.shape := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ v v' _ =>
      v.toBC.shape = v'.toBC.shape)
    (motive_2 := fun _ _ _ => True)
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
      (BC.Subtype.toCompat (by assumption)).toShape.symm
      (by assumption)
  case deadMutBorrow =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    exact congrArg₂ BC.Shape.mutBorrow
      (BC.Subtype.toCompat (by assumption)).toShape.symm
      (BC.Subtype.toCompat (by assumption)).toShape
  case shrBorrow =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.SharedSubtype.toCompat (by assumption) |>.toShape
  case deadShrBorrow =>
    intros
    subst_vars
    simpa [Value.toBC, BC.Value.shape] using
      BC.SharedSubtype.toCompat (by assumption) |>.toShape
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
    simp only [Value.toBC, BC.Value.shape]
    exact (subtypeSequence.prefixLatest hD
      (by assumption) (by assumption)).toCompat.toShape
  case virtualMutLoan =>
    intros
    subst_vars
    simp only [Value.toBC, BC.Value.shape]
    exact (subtypeSequence.prefixLatest hD
      (by assumption) (by assumption)).toCompat.toShape
  case fakeMutLoan =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case virtualMutLoanDeadLeft =>
    intro Λ v v' v_inner α₀ α τ_f τ_seq vl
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
    simp_all [Value.toBC, BC.Value.shape]
  case shrLoanDeadLeft =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case box =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case tuple =>
    intro Λ v v' vs vs' hv hv' hlen hsubs ih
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
    have hbase := (by assumption : BC.Subtype _ _ _ _ _)
    have hseq := (by assumption : subtypeSequence _ _ _ _ _)
    exact (by assumption : _ = _).trans
      ((congrArg BC.Value.shape hto.toBC_eq).trans
        (hbase.toCompat.toShape.trans
          (hseq.baseToLatest (hD := hD)).toCompat.toShape))
  case fakeMutLoanRight =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case shrLoanRight =>
    intros
    subst_vars
    simp_all [Value.toBC, BC.Value.shape]
  case adt =>
    intro Λ v v' T n? cons cons' αs τs βs βs' τs' τs'' vs vs'
      hv hv' hsub hlen hsubs htyped hcons ih
    subst v
    subst v'
    -- both sides convert to a BC value whose shape is `BC.Shape.adt` over the
    -- current type arguments, and `Subtype-Adt` relates those directly
    rw [Value.adt_toBC_shape, Value.adt_toBC_shape]
    simpa only [BC.Value.shape] using hsub.toCompat.toShape
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

/-- Discharges the `Value.ConsIndexedDeep` side condition of `CompatType.subtype` and
    `Subtype.toCompat` from a well-formedness hypothesis in the context. -/
macro "consdeep" : tactic => `(tactic| first
  | assumption
  | (apply Value.ConsIndexedDeep.toConsIndexed; assumption)
  | (apply Value.WellFormed.consIndexedDeep; assumption)
  | (apply Value.WellFormed.consIndexedDeep; simp_all only []; assumption)
  | (apply Value.WellFormed.consIndexedDeep; tauto))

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

/-- Ordinary LLBCα subtyping preserves compatibility with BC types. -/
theorem CompatType.subtype {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId}
    (hD : D.WellFormed)
    {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hsub : Subtype D Δ Γ Λ v v')
    (hv : v.ConsIndexedDeep) :
    CompatType D v' τ := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  refine ⟨v'.toBC,
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ (hsub.consIndexedDeep hv)),
    BC.Compat.ofShape ?_⟩
  exact (hsub.toBC_shape (hD := hD)).symm.trans
    (hto.toBC_eq ▸ hcompat.toShape)

theorem CompatType.compat {v : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ) (hτ : BC.Compat D τ τ') :
    CompatType D v τ' := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  exact ⟨τ_v, hto, BC.Compat.trans hcompat hτ⟩

private theorem subtypeSequence.mem_shape {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ τ_f τs)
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
      · exact hseq.1.toCompat.toShape.trans (ih hseq.2 hτ)

private theorem SharedSubtypeVT.toBC_shape {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf) (h : SharedSubtypeVT D Δ Γ v τ) :
    v.toBC.shape = τ.shape := by
  revert hwf
  induction h generalizing Γwf with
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
        (ih hwf.2.2)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      intro hwf
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hpromise.toShape
        hcurrent.toCompat.toShape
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
        hinnerShape.symm.trans (ih hwf.2.2.2.2)
  | shrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using
        hwf.2.toCompat.toShape.symm.trans hshared.toCompat.toShape
  | deadShrBorrow hv hτ hα hshared =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using hshared.toCompat.toShape
  | deadShrBorrowSkip hv hinner ih =>
      rename_i Γ₀ v₀ τ₀ α τ_b v_inner
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hcompat⟩ := hwf.2.1
      have hinnerShape :
          v_inner.toBC.shape = (BC.Value.shrBorrow α τ_b).shape :=
        (congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape
      simpa only [Value.toBC] using
        hinnerShape.symm.trans (ih hwf.2.2.2)
  | mutLoan hv hα hmem hshared =>
      rename_i Γ₀ v₀ τ₀ ℓ α₀ α β τ_f τ_view τ_seq
      intro hwf
      subst_vars
      have hlatest :
          (latestFuture τ_f τ_seq).shape = τ_view.shape :=
        (subtypeSequence.mem_shape hwf.2
          (latestFuture_mem τ_f τ_seq)).symm.trans
          (subtypeSequence.mem_shape hwf.2 hmem)
      have htarget : τ_view.shape = τ₀.shape := by
        simpa only [BC.Value.shape] using hshared.toCompat.toShape
      simpa [Value.toBC, BC.Value.shape] using
        hlatest.trans htarget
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
        simpa only [BC.Value.shape] using hshared.toCompat.toShape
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
        (congrArg BC.Value.shape hto.toBC_eq).trans hbase.toCompat.toShape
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
      simpa [Value.toBC, BC.Value.shape] using ih hwf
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
        hinnerShape.symm.trans (ih hwf.2.2)
  | bot hτ hcompat =>
      intro hwf
      subst_vars
      obtain ⟨τ_v, hto, hcompat⟩ := hcompat
      simpa [Value.toBC, BC.Value.shape, hto.toBC_eq] using hcompat.toShape
  | shrLoanLeft hv hinner ih =>
      intro hwf
      subst_vars
      simpa [Value.toBC, BC.Value.shape] using ih hwf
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
  | adt hv hτ hshared =>
      intro hwf
      subst_vars
      -- the value converts to a BC value shaped `BC.Shape.adt` over its *current*
      -- type arguments; well-formedness relates those to the *shared* arguments,
      -- which `SharedSubtype-Adt` relates to the target's
      obtain ⟨⟨_, _, _, _, hcur, _⟩, _⟩ := hwf
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape] using
        (hcur.toCompat.toShape.symm.trans hshared.toCompat.toShape)
  | cons hv hτ hshared hlen hfields ih =>
      intro hwf
      subst_vars
      -- same as the `adt` case: `BC.Value.shape` gives a constructor application
      -- the shape of its ADT, so the target being `BC.Value.cons` changes nothing
      obtain ⟨⟨_, _, _, _, hcur, _⟩, _⟩ := hwf
      rw [Value.adt_toBC_shape]
      simpa only [BC.Value.shape] using
        (hcur.toCompat.toShape.symm.trans hshared.toCompat.toShape)

/-- A well-formed LLBCα value is compatible with each of its shared BC views. -/
theorem SharedSubtypeVT.toCompat {Δ : TyVarCtx} {Γ Γwf : LftCtx}
    {v : Value} {τ : BC.Value}
    (hwf : v.WellFormed D Δ Γwf) (h : SharedSubtypeVT D Δ Γ v τ) :
    CompatType D v τ :=
  ⟨v.toBC, ToBC.total (Value.WellFormed.consIndexed _ hwf),
    BC.Compat.ofShape (h.toBC_shape hwf)⟩

/-- LLBCα typing implies compatibility with the observed BC type. -/
theorem HasType.toCompat {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ v τ) :
    CompatType D v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v, hto, hsub.toCompat⟩

/-- LLBCα value subtyping preserves the value's BC memory layout. -/
theorem Subtype.toCompat {Δ : TyVarCtx} {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hD : D.WellFormed)
    (h : Subtype D Δ Γ Λ v v') (hv : v.ConsIndexedDeep) :
    Compat D v v' :=
  ⟨v.toBC, v'.toBC,
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ hv),
    ToBC.total (Value.ConsIndexedDeep.toConsIndexed _ (h.consIndexedDeep hv)),
    BC.Compat.ofShape (h.toBC_shape (hD := hD))⟩

end BorrowCheck.LLBCA
