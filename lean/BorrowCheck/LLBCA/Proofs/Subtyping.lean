module

public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.DocGen.Attr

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
  SharedSubtypeVT.deadMutBorrowSkip
  SharedSubtypeVT.shrBorrow SharedSubtypeVT.deadShrBorrow
  SharedSubtypeVT.deadShrBorrowSkip
  SharedSubtypeVT.mutLoan
  SharedSubtypeVT.virtualMutLoan
  SharedSubtypeVT.fakeMutLoan
  SharedSubtypeVT.virtualMutLoanSkip
  SharedSubtypeVT.fakeMutLoanSkip
  SharedSubtypeVT.shrLoan SharedSubtypeVT.box SharedSubtypeVT.botBot
  SharedSubtypeVT.botEnter SharedSubtypeVT.bot
  SharedSubtypeVT.shrLoanLeft SharedSubtypeVT.mutLoanRight
  SharedSubtypeVT.shrLoanRight
  SharedSubtypeVT.mutBorrowDeadRight SharedSubtypeVT.shrBorrowDeadRight

theorem Subtype.narrowLoans {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ Λ' : Finset LoanId} {S : SymbolFacts} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ' S v v')
    (hΛ : Λ ⊆ Λ') :
    Subtype D Δ Γ Α Λ S v v' := by
  revert Λ
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Α Λ' S v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype D Δ Γ Α Λ S v v')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    exact .refl rfl
  case transRule =>
    intro Α Λ' S v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Λ hΛ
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
    exact .deadMutBorrow rfl rfl (by assumption)
      (by assumption) (by assumption)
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
    intro Α Λ' S v v' v_inner α₀ α τ_f τs vl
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
  case tuple =>
    intro Α Λ' S v v' vs vs' hv hv' hlen hsubs ih Λ hΛ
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
  case botBotEmpty =>
    intros
    subst_vars
    exact .botBotEmpty rfl rfl (by assumption)
  case botBotValue =>
    intros
    subst_vars
    exact .botBotValue rfl rfl (by assumption) (by aesop)
      (by assumption) (by assumption)
  case mutBorrowDeadRight =>
    intros
    subst_vars
    exact .mutBorrowDeadRight rfl (by assumption)
      (by assumption) (by assumption) (by assumption)
  case shrBorrowDeadRight =>
    intros
    subst_vars
    exact .shrBorrowDeadRight rfl (by assumption)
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
    intro Α Λ' S v v' v_inner v'_inner vis ℓ α hv hv' hfresh hfreshValue
      hhidden hinner ih Λ hΛ
    subst v
    subst v'
    exact .shrLoanRight rfl rfl
      (fun hmem => hfresh (hΛ hmem))
      hfreshValue
      hhidden
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ))
  case adt =>
    intro Α Λ' S v v' T n cons cons' αs? αs'? τs τs' vs vs'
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
  case symbolicElim =>
    intros
    exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intro Α Λ' S v v' s vis v_lit v'_lit hv hv' hsub ih Λ hΛ
    exact .symbolicSubtype hv hv' (ih Λ hΛ)
  case ifThenElse =>
    intro Α Λ' S source target v v' s b τ τ' hsource htarget hsub hτ ih Λ hΛ
    exact .ifThenElse hsource htarget (ih Λ hΛ) hτ
  case ifThenElseElim =>
    intro Α Λ' S source v v' s b τ hsource hsub hτ ih Λ hΛ
    exact .ifThenElseElim hsource (ih Λ hΛ) hτ
  case ifThenElseKnownElim =>
    intro Α Λ' S source v v' s b τ hsource hguard hsub ih Λ hΛ
    exact .ifThenElseKnownElim hsource hguard (ih Λ hΛ)
  case ifThenElseKnownIntro =>
    intro Α Λ' S v v' target s b τ' htarget hguard hsub hcompat hwf hvalid ih Λ hΛ
    exact .ifThenElseKnownIntro htarget hguard (ih Λ hΛ) hcompat hwf hvalid
  case lit => intros; trivial
  case resLoan =>
    intro Α Λ' S v v' v_c v'_c res res' vis vis' ℓ α₀ β₀ α α' β β'
      τ_p τ'_p τ_f τs τs' hv hv' ha hb hp hc hs hseq hd hf ht hvis ih ihf Λ hΛ
    exact .resLoan hv hv' ha hb hp
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ)) hs hseq hd hf ht hvis
  case resBorrow =>
    intros
    exact .resBorrow (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)
  case cyclicResLoan =>
    intros
    exact .cyclicResLoan (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
  case cyclicResBorrow =>
    intros
    exact .cyclicResBorrow (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (by assumption)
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
    exact .activatedResBorrowRight (by assumption) (by assumption) (by assumption)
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
  case ifThenElse => intros; trivial

theorem subtypedValSequence.exists_chain {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {S : SymbolFacts} {v v_f : Value}
    {τ_seq : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ S v τ_seq v_f) :
    ∃ vl : List Value,
      ∃ hlen : vl.length = τ_seq.length + 1,
        vl[0] = v ∧
        vl[τ_seq.length] = v_f ∧
        (∀ i (hi : i < τ_seq.length),
          Subtype D Δ Γ Α (accumulatedLoanSet Λ vl i) S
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
      obtain ⟨v', hle, hto, hrest⟩ := h
      obtain ⟨vl, hlen, hfirst, hlast, hles, htos⟩ := ih hrest
      refine ⟨v :: vl, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp
      · simpa [hlen] using hlast
      · intro i hi
        cases i with
        | zero =>
            change Subtype D Δ Γ Α Λ S v vl[0]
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
    {Α : BC.LftSet} {Λ : Finset LoanId} {S : SymbolFacts} {v v' v_inner : Value}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τ_seq : List BC.Value}
    (hv : v = .virtualMutLoan α₀ α v_inner τ_f τ_seq)
    (hdead : LftDead Γ (some α))
    (hseq : subtypedValSequence D Δ Γ Α Λ S v_inner
      (τ_f :: τ_seq) v') :
    Subtype D Δ Γ Α Λ S v v' := by
  obtain ⟨vl, hlen, hfirst, hlast, hsub, hto⟩ :=
    subtypedValSequence.exists_chain hseq
  exact .virtualMutLoanDeadLeft vl hv hdead hlen hfirst
    hlast hsub hto

/-! ### DocGen annotations -/
attribute [docRule "VirtualMutableLoan-Dead-Left"] Subtype.virtualMutLoanDeadLeftRule

end BorrowCheck.LLBCA

end
