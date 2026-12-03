module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.DocGen.Attr
public import BorrowCheck.BC.Proofs.Declarations

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

private theorem foldLoanSet_mono {Λ Λ' : Finset LoanId}
    (vs : List Value) (hΛ : Λ ⊆ Λ') :
    vs.foldl (fun loans v => loans ∪ v.loanSet) Λ ⊆
      vs.foldl (fun loans v => loans ∪ v.loanSet) Λ' := by
  induction vs generalizing Λ Λ' with
  | nil => exact hΛ
  | cons v vs ih =>
      exact ih (Finset.union_subset_union hΛ subset_rfl)

private theorem accumulatedLoanSet_mono {Λ Λ' : Finset LoanId}
    {vs : List Value} {i : Nat} (hΛ : Λ ⊆ Λ') :
    accumulatedLoanSet Λ vs i ⊆ accumulatedLoanSet Λ' vs i := by
  exact foldLoanSet_mono (vs.take i) hΛ

attribute [aesop safe]
  SharedSubtypeVT.lit SharedSubtypeVT.var SharedSubtypeVT.tuple
  SharedSubtypeVT.mutBorrow SharedSubtypeVT.deadMutBorrow
  SharedSubtypeVT.cyclicMutBorrow SharedSubtypeVT.cyclicMutLoan
  SharedSubtypeVT.shrBorrow SharedSubtypeVT.deadShrBorrow
  SharedSubtypeVT.mutLoan
  SharedSubtypeVT.virtualMutLoan
  SharedSubtypeVT.fakeMutLoan
  SharedSubtypeVT.virtualMutLoanSkip
  SharedSubtypeVT.fakeMutLoanSkip
  SharedSubtypeVT.shrLoan SharedSubtypeVT.box SharedSubtypeVT.botBot
  SharedSubtypeVT.botEnter SharedSubtypeVT.bot
  SharedSubtypeVT.shrLoanLeft SharedSubtypeVT.mutLoanRight
  SharedSubtypeVT.shrLoanRight

theorem Subtype.narrowLoans {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ Λ' : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ' v v')
    (hΛ : Λ ⊆ Λ') :
    Subtype D Δ Γ Α Λ v v' := by
  revert Λ
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Α Λ' v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype D Δ Γ Α Λ v v')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    exact .refl rfl
  case transRule =>
    intro Α Λ' v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Λ hΛ
    exact .transRule
      (ih₀₁ Λ hΛ)
      (ih₁₂ (Λ ∪ v₀.loanSet)
        (Finset.union_subset_union hΛ subset_rfl))
  case literalValue =>
    intros
    exact .literalValue (by assumption) (by assumption)
  case mutBorrow =>
    intros
    subst_vars
    exact .mutBorrow rfl rfl (by assumption) (by assumption)
      (by aesop)
  case deadMutBorrow =>
    intros
    subst_vars
    exact .deadMutBorrow rfl rfl (by assumption) (by assumption)
      (by assumption)
  case cyclicMutBorrow =>
    intros
    subst_vars
    exact .cyclicMutBorrow rfl rfl (by assumption) (by assumption) (by assumption)
  case cyclicMutLoan =>
    intros
    subst_vars
    exact .cyclicMutLoan rfl rfl (by assumption)
      (by assumption) (by assumption) (by assumption)
  case shrBorrow =>
    intros
    subst_vars
    exact .shrBorrow rfl rfl (by assumption) (by assumption)
  case deadShrBorrow =>
    intros
    subst_vars
    exact .deadShrBorrow rfl rfl (by assumption) (by assumption)
  case mutLoan =>
    intros
    subst_vars
    exact .mutLoan rfl rfl (by assumption)
      (by assumption) (by assumption) (by assumption)
  case virtualMutLoan =>
    intros
    subst_vars
    exact .virtualMutLoan rfl rfl (by assumption) (by assumption)
      (by aesop) (by assumption) (by assumption)
      (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    exact .fakeMutLoan rfl rfl (by assumption) (by aesop)
  case virtualMutLoanDeadLeft =>
    intro Α Λ' v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih Λ hΛ
    subst v
    exact .virtualMutLoanDeadLeft vl rfl hdead hlen
      hfirst hlast (fun i hi =>
        ih i hi (accumulatedLoanSet Λ vl i)
          (accumulatedLoanSet_mono hΛ)) htos
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    exact .fakeMutLoanDeadLeft rfl (by assumption) (by aesop)
  case shrLoan =>
    intros
    subst_vars
    exact .shrLoan rfl rfl (by assumption) (by assumption) (by aesop)
  case shrLoanDeadLeft =>
    intros
    subst_vars
    exact .shrLoanDeadLeft rfl (by assumption) (by aesop)
  case box =>
    intros
    subst_vars
    exact .box rfl rfl (by aesop)
  case fnPtr =>
    intros
    subst_vars
    exact .fnPtr rfl rfl rfl (by assumption)
  case tuple =>
    intro Α Λ' v v' vs vs' hv hv' hlen hsubs ih Λ hΛ
    subst v
    subst v'
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi
        ((Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (vs'.take i)).loanSet)
        (Finset.union_subset_union
          (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
  case bot =>
    intros
    subst_vars
    exact .bot rfl rfl (by aesop) (by assumption) (by assumption)
  case deadMutBorrowValue =>
    intro Α Λ' v v' vi wi α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hαβ hp hc _ hf hct ih _ Λ hΛ
    exact .deadMutBorrowValue hv hv' hαβ hp hc (ih Λ hΛ) hf hct
  case deadShrBorrowValue =>
    intro Α Λ' v v' vi wi α β τ₀ τ τ' hv hv' hαβ hs _ hf hct ih _ Λ hΛ
    exact .deadShrBorrowValue hv hv' hαβ hs (ih Λ hΛ) hf hct
  case mutBorrowDeadRight =>
    intro Α Λ' v v' v'_inner α τ_p τ_c hv' hdead _ hforget hcompat hcompatv ih _ Λ hΛ
    exact .mutBorrowDeadRight hv' hdead (ih Λ hΛ) hforget hcompat hcompatv
  case shrBorrowDeadRight =>
    intro Α Λ' v v' v'_inner α τ hv' hdead _ hforget hcompatv ih _ Λ hΛ
    exact .shrBorrowDeadRight hv' hdead (ih Λ hΛ) hforget hcompatv
  case botBotEmpty =>
    intros
    subst_vars
    exact .botBotEmpty rfl rfl (by assumption)
  case botBotValue =>
    intros
    subst_vars
    exact .botBotValue rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption)
  case virtualMutLoanRight =>
    intros
    subst_vars
    exact .virtualMutLoanRight rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption) (by assumption)
  case fakeMutLoanRight =>
    intros
    subst_vars
    exact .fakeMutLoanRight rfl rfl (by aesop)
  case shrLoanRight =>
    intro Α Λ' v v' v_inner v'_inner vis ℓ α hv hv' hfresh hfreshValue
      hhidden hinner ih Λ hΛ
    subst v
    subst v'
    exact .shrLoanRight rfl rfl
      (fun hmem => hfresh (hΛ hmem))
      hfreshValue
      hhidden
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ))
  case adt =>
    intro Α Λ' v v' T n cons cons' αs? αs'? τs τs' vs vs'
      hv hv' hshape hshape' hlenτ hcompat hsub hlen hsubs htyped ih Λ hΛ
    subst v
    subst v'
    exact .adt rfl rfl hshape hshape' hlenτ hcompat hsub hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
      htyped
  case variants =>
    intro Α Λ' v v' T T_d n τs τs' vs vs' V V' σ hv hv' hT hlenτ harity hτs hVV hV' hnone hincl
      hlenμ hμ hσ hlnew hcnew hlen hsubs ih Λ hΛ
    subst v
    subst v'
    exact .variants rfl rfl hT hlenτ harity hτs hVV hV' hnone hincl hlenμ hμ hσ hlnew hcnew hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
  case consVariants =>
    intro Α Λ' v v' T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hsubs ih Λ hΛ
    subst v
    subst v'
    exact .consVariants rfl rfl hT hn hV hnone hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
  case variantsCons =>
    intro Α Λ' v v' T T_d n τs vs vs' V hv hv' hT hn hV hlen hsubs ih Λ hΛ
    subst v
    subst v'
    exact .variantsCons rfl rfl hT hn hV hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
  case variantsAdt =>
    intro Α Λ' v v' T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hsubs hT hα hn hσ
      htyped ih Λ hΛ
    subst v
    subst v'
    exact .variantsAdt rfl rfl hlenτ hcompat hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
      hT hα hn hσ htyped
  case symbolicElim =>
    intros
    exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intro Α Λ' v v' s vis v_lit v'_lit hv hv' hsub ih Λ hΛ
    exact .symbolicSubtype hv hv' (ih Λ hΛ)
  case ifThenElse =>
    intro Α Λ' source target v v' s b τ_i_0 τ τ' hsource htarget hsub hτ ih Λ hΛ
    exact .ifThenElse hsource htarget (ih Λ hΛ) hτ
  case lit => intros; trivial
  case resLoan =>
    intro Α Λ' v v' v_c v'_c res res' vis vis' ℓ α₀ β₀ α α' β β'
      τ_p τ'_p τ_f τs τs' hv hv' ha hb hp hc hs hseq hd hf ht hvis ih ihf Λ hΛ
    exact .resLoan hv hv' ha hb hp
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ)) hs hseq hd hf ht hvis
  case resBorrow =>
    intros
    exact .resBorrow (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption)
  case cyclicResLoan =>
    intros
    exact .cyclicResLoan (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
  case cyclicResBorrow =>
    intros
    exact .cyclicResBorrow (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
  case activatedResLoan =>
    intros
    exact .activatedResLoan (by assumption) (by assumption) (by assumption)
      (by assumption) (by aesop) (by assumption)
  case activatedResBorrow =>
    intros
    exact .activatedResBorrow (by assumption) (by assumption) (by assumption)
      (by aesop) (by assumption)
  case activatedResLoanLeft =>
    intros
    exact .activatedResLoanLeft (by assumption) (by assumption) (by assumption)
      (by aesop) (by assumption)
  case activatedResBorrowLeft =>
    intros
    exact .activatedResBorrowLeft (by assumption) (by assumption)
      (by aesop) (by assumption)
  case activatedResLoanRight =>
    intros
    exact .activatedResLoanRight (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption)
  case activatedResBorrowRight =>
    intros
    exact .activatedResBorrowRight (by assumption) (by assumption)
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case deadMutBorrow => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case fnPtr => intros; trivial
  case ifThenElse => intros; trivial

theorem subtypedValSequence.exists_chain {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value}
    {τ_seq : List BC.Ty}
    (h : subtypedValSequence D Δ Γ Α Λ v τ_seq v_f) :
    ∃ vl : List Value,
      ∃ hlen : vl.length = τ_seq.length + 1,
        vl[0] = v ∧
        vl[τ_seq.length] = v_f ∧
        (∀ i (hi : i < τ_seq.length),
          Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i)
            vl[i] vl[i + 1]) ∧
        (∀ i (hi : i < τ_seq.length),
          vl[i + 1].toBC = τ_seq[i]) := by
  induction τ_seq generalizing Λ v with
  | nil =>
      simp [subtypedValSequence] at h
      subst v_f
      exact ⟨[v], by simp, by simp⟩
  | cons τ τ_seq ih =>
      simp only [subtypedValSequence] at h
      obtain ⟨v', hle, hto, _hvalid, hrest⟩ := h
      obtain ⟨vl, hlen, hfirst, hlast, hles, htos⟩ := ih hrest
      refine ⟨v :: vl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp
      · simpa [hlen] using hlast
      · intro i hi
        cases i with
        | zero =>
            change Subtype D Δ Γ Α Λ v vl[0]
            simpa [hfirst] using hle
        | succ i =>
            have hi' : i < τ_seq.length := Nat.succ_lt_succ_iff.mp hi
            simpa [accumulatedLoanSet] using hles i hi'
      · intro i hi
        cases i with
        | zero => simpa [hfirst] using hto
        | succ i =>
            have hi' : i < τ_seq.length := Nat.succ_lt_succ_iff.mp hi
            simpa only [List.getElem_cons_succ] using htos i hi'

/-- Canonical presentation of Subtype-VirtualMutableLoan-Dead-Left. -/
theorem Subtype.virtualMutLoanDeadLeftRule {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' v_inner : Value}
    {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τ_s : List BC.Ty}
    (hv : v = .virtualMutLoan α₀ α v_inner τ_f τ_s)
    (hdead : LftDead Γ (some α))
    (hseq : subtypedValSequence D Δ Γ Α Λ v_inner
      (τ_f :: τ_s) v') :
    Subtype D Δ Γ Α Λ v v' := by
  obtain ⟨vl, hlen, hfirst, hlast, hsub, hto⟩ :=
    subtypedValSequence.exists_chain hseq
  exact .virtualMutLoanDeadLeft vl hv hdead hlen hfirst
    hlast hsub hto

/-! ### DocGen annotations -/
attribute [docRule "VirtualMutableLoan-Dead-Left"] Subtype.virtualMutLoanDeadLeftRule


/-- A field type of constructor `n`, instantiated by `T_d.substParams αs τs`, is the
    corresponding entry of `T_d.fieldTypes n αs τs` (rewrites the `σ` form of the
    rules into the `fieldTypes` form). -/
theorem _root_.BorrowCheck.BC.TypeDecl.subst_field_getElem {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} (h : k < (T_d.ctor n).fields.length) :
    BC.Ty.subst (T_d.substParams αs τs) ((T_d.ctor n).fields[k]'h).type =
      (T_d.fieldTypes n αs τs)[k]'(by grind) := by
  simp only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map]

/-- `SharedSubtype-Adt` with the field premises stated over the instantiated
    field types `T_d.fieldTypes n αs' τs'` (legacy form). -/
theorem SharedSubtypeVT.adtOld {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ : BC.Ty} {T : String} {T_d : BC.TypeDecl} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Ty}
    {αs' : List (Option Lifetime)} {τs' τf : List BC.Ty} {vs : List Value}
    (hv : v = .adt T n cons αs? τs vs) (hτ : τ = .adt T (αs'.map BC.LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hτf : T_d.fieldTypes n αs' τs' = τf)
    (hlen : vs.length = τf.length)
    (hfields : ∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVT D Δ Γ vs[k] τf[k]) :
    SharedSubtypeVT D Δ Γ v τ := by
  subst hτf
  refine .adt hv hτ hd hlenα hlenτ hcompat hn rfl
    (by simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hlen)
    fun k hk => ?_
  have h := hfields k hk (by grind)
  simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using h

/-- `SharedSubtype-Variants-Adt` with the field premises stated over the instantiated
    field types `T_d.fieldTypes n αs' τs'` (as `SharedSubtypeVT.adtOld`). -/
theorem SharedSubtypeVT.variantsAdtOld {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {τ : BC.Ty} {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))}
    {αs' : List (Option Lifetime)} {τs' τf : List BC.Ty} {vs : List Value}
    (hv : v = .variants T n τs vs V) (hτ : τ = .adt T (αs'.map BC.LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hτf : T_d.fieldTypes n αs' τs' = τf)
    (hlen : vs.length = τf.length)
    (hfields : ∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVT D Δ Γ vs[k] τf[k]) :
    SharedSubtypeVT D Δ Γ v τ := by
  subst hτf
  refine .variantsAdt hv hτ hd hlenα hlenτ hcompat hn rfl
    (by simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hlen)
    fun k hk => ?_
  have h := hfields k hk (by grind)
  simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using h

/-- The field premises of `SharedSubtype-Adt`, restated over the instantiated
    field types `T_d.fieldTypes n αs' τs'` (legacy form). -/
theorem SharedSubtypeVT.adt_fieldsOld {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    {σ : BC.Subst} {vs : List Value}
    (hσ : σ = T_d.substParams αs' τs') (hlen : vs.length = (T_d.ctor n).fields.length)
    (hfields : ∀ k (hk : k < vs.length),
      SharedSubtypeVT D Δ Γ vs[k] (BC.Ty.subst σ (T_d.ctor n).fields[k])) :
    vs.length = (T_d.fieldTypes n αs' τs').length ∧
      ∀ k (hk : k < vs.length) (hk' : k < (T_d.fieldTypes n αs' τs').length),
        SharedSubtypeVT D Δ Γ vs[k] (T_d.fieldTypes n αs' τs')[k] := by
  subst hσ
  refine ⟨by simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.length_map] using hlen,
    fun k hk _ => ?_⟩
  simpa only [BC.TypeDecl.fieldTypes, BC.Constructor.types, List.getElem_map] using hfields k hk

end BorrowCheck.LLBCA

end
