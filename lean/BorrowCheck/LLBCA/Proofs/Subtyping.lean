import BorrowCheck.LLBCA.Subtyping
import BorrowCheck.LLBCA.Proofs.Env
import BorrowCheck.LLBCA.Proofs.ToBC
import BorrowCheck.DocGen.Attr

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
    {Γ : LftCtx} {Λ Λ' : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ' v v')
    (hΛ : Λ ⊆ Λ') :
    Subtype D Δ Γ Λ v v' := by
  revert Λ
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Λ' v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype D Δ Γ Λ v v')
    (motive_2 := fun _ _ _ => True)
  case refl =>
    intros
    subst_vars
    exact .refl rfl
  case transRule =>
    intro Λ' v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Λ hΛ
    exact .transRule
      (ih₀₁ Λ hΛ)
      (ih₁₂ (Λ ∪ v₀.loanSet)
        (Finset.union_subset_union hΛ subset_rfl))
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
      (by assumption) (by assumption)
  case virtualMutLoan =>
    intros
    subst_vars
    exact .virtualMutLoan rfl rfl (by assumption) (by assumption)
      (by aesop) (by assumption) (by assumption)
      (by assumption) (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    exact .fakeMutLoan rfl rfl (by assumption) (by aesop)
  case virtualMutLoanDeadLeft =>
    intro Λ' v v' v_inner α₀ α τ_f τs vl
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
    exact .shrLoan rfl rfl (by assumption) (by aesop)
  case shrLoanDeadLeft =>
    intros
    subst_vars
    exact .shrLoanDeadLeft rfl (by assumption) (by aesop)
  case box =>
    intros
    subst_vars
    exact .box rfl rfl (by aesop)
  case tuple =>
    intro Λ' v v' vs vs' hv hv' hlen hsubs ih Λ hΛ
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
      (by assumption) (by assumption) (by assumption) (by assumption)
  case fakeMutLoanRight =>
    intros
    subst_vars
    exact .fakeMutLoanRight rfl rfl (by aesop)
  case shrLoanRight =>
    intro Λ' v v' v_inner v'_inner ℓ α hv hv' hfresh hfreshValue
      hinner ih Λ hΛ
    subst v
    subst v'
    exact .shrLoanRight rfl rfl
      (fun hmem => hfresh (hΛ hmem))
      hfreshValue
      (ih (insert ℓ Λ) (Finset.insert_subset_insert ℓ hΛ))
  case adt =>
    intro Λ' v v' T n? cons cons' T_d αs τs βs βs' τs' τs'' vs vs'
      hv hv' hlookup hsub hlen hsubs htyped ih Λ hΛ
    subst v
    subst v'
    exact .adt rfl rfl hlookup hsub hlen
      (fun k hk =>
        ih k hk
          ((Λ ∪ (Value.tuple (vs.take k ++ vs.drop (k + 1))).loanSet) ∪
            (Value.tuple (vs'.take k)).loanSet)
          (Finset.union_subset_union
            (Finset.union_subset_union hΛ subset_rfl) subset_rfl))
      htyped
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case mutBorrowEndable => intros; trivial
  case adt => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial

/-- Subtyping preserves convertibility to BC, *except* on ADT values.

    BLOCKER (genuine, with counterexample) for the ADT case: `Subtype-Adt`
    (doc/Proofs/llbca.typ) relates `Adt T n? cons …` to `Adt T n? cons' …`
    with `cons` and `cons'` completely unrelated, so the target may be
    `Adt T ∅ true …`, the one shape for which neither `ToBc-Adt` (which needs
    `cons = false`) nor `ToBc-Cons` (which needs a constructor index) applies.

    Counterexample: let `ᴰ` declare `T` with no constructor.  Then
      `v  = Adt T ∅ false [] [] [] [] []`  (convertible, to `T⟨⟩`)
      `v' = Adt T ∅ true  [] [] [] [] []`  (not convertible)
    and `Subtype-Adt` derives `ᴰ, Δ, Γ, Λ ⊢ v ≤ v'` — every premise is
    vacuous or reflexive.

    Ruling this out would require a `cons = true ⇒ n?.isSome` side condition on
    `Subtype-Adt`, i.e. a change to the rules. -/
theorem Subtype.consIndexed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Λ v v') (hv : v.ConsIndexed) : v'.ConsIndexed := by
  sorry

theorem subtypedValSequence.exists_chain {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {v v_f : Value}
    {τ_seq : List BC.Value}
    (h : subtypedValSequence D Δ Γ Λ v τ_seq v_f) :
    ∃ vl : List Value,
      ∃ hlen : vl.length = τ_seq.length + 1,
        vl[0] = v ∧
        vl[τ_seq.length] = v_f ∧
        (∀ i (hi : i < τ_seq.length),
          Subtype D Δ Γ (accumulatedLoanSet Λ vl i)
            vl[i] vl[i + 1]) ∧
        (∀ i (hi : i < τ_seq.length),
          ToBC vl[i + 1] τ_seq[i]) := by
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
            change Subtype D Δ Γ Λ v vl[0]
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
    {Λ : Finset LoanId} {v v' v_inner : Value}
    {α₀ α : Lifetime} {τ_f : BC.Value}
    {τ_seq : List BC.Value}
    (hv : v = .virtualMutLoan α₀ α v_inner τ_f τ_seq)
    (hdead : LftDead Γ (some α))
    (hseq : subtypedValSequence D Δ Γ Λ v_inner
      (τ_f :: τ_seq) v') :
    Subtype D Δ Γ Λ v v' := by
  obtain ⟨vl, hlen, hfirst, hlast, hsub, hto⟩ :=
    subtypedValSequence.exists_chain hseq
  exact .virtualMutLoanDeadLeft vl hv hdead hlen hfirst
    hlast hsub hto

/-! ### DocGen annotations -/
attribute [docRule "VirtualMutableLoan-Dead-Left"] Subtype.virtualMutLoanDeadLeftRule

end BorrowCheck.LLBCA
