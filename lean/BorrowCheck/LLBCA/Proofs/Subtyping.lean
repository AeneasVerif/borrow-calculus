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
    (motive := fun Α Λ' v v' _ =>
      ∀ Λ, Λ ⊆ Λ' → Subtype D Δ Γ Α Λ v v')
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
  case pinnedMutBorrow =>
    intros
    subst_vars
    exact .pinnedMutBorrow rfl rfl (by assumption) (by assumption) (by assumption)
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
    intro Α Λ' v v' vi wi α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hαβ hp hc _ hf hct ih Λ hΛ
    exact .deadMutBorrowValue hv hv' hαβ hp hc (ih Λ hΛ) hf hct
  case deadShrBorrowValue =>
    intro Α Λ' v v' vi wi α β τ₀ τ τ' hv hv' hαβ hs _ hf hct ih Λ hΛ
    exact .deadShrBorrowValue hv hv' hαβ hs (ih Λ hΛ) hf hct
  case mutBorrowDeadRight =>
    intro Α Λ' v v' v'_inner α τ_p τ_c hv' hdead _ hforget hcompat hcompatv ih Λ hΛ
    exact .mutBorrowDeadRight hv' hdead (ih Λ hΛ) hforget hcompat hcompatv
  case shrBorrowDeadRight =>
    intro Α Λ' v v' v'_inner α τ hv' hdead _ hforget hcompatv ih Λ hΛ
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
    intro Α Λ' v v' T n cons cons' αs? αs'? τs τs' vs vs' ηs ζ ζ' φ φ'
      hv hv' hshape hshape' hlenτ hcompat hsub hη hφ hζ hex hlen hsubs htyped ih Λ hΛ
    subst v
    subst v'
    exact .adt rfl rfl hshape hshape' hlenτ hcompat hsub hη hφ hζ hex hlen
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
    intro Α Λ' v v' T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hsubs hT hα hn hex hσ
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
      hT hα hn hex hσ htyped
  case symbolicElim =>
    intros
    exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intro Α Λ' v v' s vis v_lit v'_lit hv hv' hsub ih Λ hΛ
    exact .symbolicSubtype hv hv' (ih Λ hΛ)
  case ifThenElse =>
    intro Α Λ' source target v v' s b τ_i_0 τ τ' hsource htarget hsub hτ ih Λ hΛ
    exact .ifThenElse hsource htarget (ih Λ hΛ) hτ
  case resLoan =>
    intro Α Λ' v v' v_c v'_c res res' vis vis' ℓ α₀ β₀ α α' β β'
      τ_p τ'_p τ_f τs τs' hv hv' ha hb hp hc hs hseq hd hf ht hvis ih Λ hΛ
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

/-- Recursion on LLBCα forgettability at a fixed lifetime context `Γ`, with a motive that
    does not depend on the derivation. `Forgettable-Adt` checks the fields in the extended
    context `Γ_h`, so its case receives induction hypotheses for the fields only under
    `Γ_h = Γ`; every other recursive premise stays at `Γ`. -/
theorem Forgettable.recFixed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {motive : BC.LftSet → Bool → Value → Prop}
    (var : ∀ {Α : BC.LftSet} {inside : Bool} {v v_inner : Value} {name : String},
      v = .var name v_inner → TyVarForget Δ name → motive Α inside v)
    (lit : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {q : Option (SymbolicId × Bool)}
      {lv : Literal}, v = .lit q lv → motive Α inside v)
    (deadMutBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value},
      v = .deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c v? →
      BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ τ_c τ_p → motive Α inside v)
    (mutLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {vis : Bool} {ℓ : LoanId}
      {β₀ β : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .mutLoan vis ℓ β₀ β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      motive Α inside v)
    (cyclicMutLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {vis : Bool}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_f : BC.Ty}
      {τ_seq : List BC.Ty},
      v = .cyclicMutLoan vis ℓ Α_c β τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture τ_f τ_seq)) →
      motive Α inside v)
    (cyclicMutBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v v_c : Value} {ℓ : LoanId}
      {Α_c : BC.LftSet} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c →
      BC.Subtype D Δ.toBC Γ ∅ τ_c τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true v_c →
      motive (BC.LftSet.filterLe Γ α Α) true v_c → motive Α inside v)
    (pinnedMutBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v v_c : Value} {ℓ : LoanId}
      {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty},
      v = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c →
      BC.Subtype D Δ.toBC (Γ.killOpt β_c) ∅ τ_c τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ β_c Α) true v_c →
      motive (BC.LftSet.filterLe Γ β_c Α) true v_c → motive Α inside v)
    (virtualMutLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_inner : Value}
      {β₀ β : Lifetime} {τ_f : BC.Ty} {τ_seq : List BC.Ty},
      v = .virtualMutLoan β₀ β v_inner τ_f τ_seq →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan (some β) (latestFuture τ_f τ_seq)) →
      Forgettable D Δ Γ Α inside v_inner → motive Α inside v_inner → motive Α inside v)
    (fakeMutLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_inner : Value}
      {β : Option Lifetime},
      v = .fakeMutLoan β v_inner → (inside = true ∨ LftDead Γ β) →
      Forgettable D Δ Γ Α inside v_inner → motive Α inside v_inner → motive Α inside v)
    (shrLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_inner : Value} {vis : Bool}
      {ℓ : LoanId} {β : Option Lifetime},
      v = .shrLoan vis ℓ β v_inner →
      (vis = true → inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) →
      Forgettable D Δ Γ (if vis = true then insert β Α else Α) inside v_inner →
      motive (if vis = true then insert β Α else Α) inside v_inner → motive Α inside v)
    (shrBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {ℓ : LoanId}
      {β₀ : Lifetime} {τ₀ : BC.Ty} {β : Option Lifetime} {τ : BC.Ty},
      v = .shrBorrow ℓ β₀ τ₀ β τ → motive Α inside v)
    (deadShrBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {β : Option Lifetime}
      {τ₀ τ : BC.Ty} {v? : Option Value}, v = .deadShrBorrow β τ₀ τ v? → motive Α inside v)
    (resBorrow : ∀ {Α : BC.LftSet} {inside res : Bool} {v : Value} {ℓ : LoanId}
      {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Ty}
      {τs : List BC.Ty},
      v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      motive Α inside v)
    (activatedResBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v v_b : Value}
      {α β : Option Lifetime} {τ_p τ_f : BC.Ty},
      v = .activatedResBorrow α τ_p β τ_f v_b →
      BC.Forgettable D Δ.toBC Γ Α inside (.resBorrow α τ_p β τ_f) →
      Forgettable D Δ Γ Α inside v_b → motive Α inside v_b → motive Α inside v)
    (cyclicResBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {ℓ : LoanId}
      {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty}
      {τs : List BC.Ty},
      v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) →
      motive Α inside v)
    (resLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_c : Value} {res vis : Bool}
      {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
      {τs : List BC.Ty},
      v = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs →
      BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ v_c.toBC τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true v_c →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan β (latestFuture τ_f τs)) →
      motive (BC.LftSet.filterLe Γ α Α) true v_c → motive Α inside v)
    (activatedResLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_l : Value}
      {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty},
      v = .activatedResLoan α τ_p τ_c β τ_f v_l →
      BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ τ_c τ_p →
      Forgettable D Δ Γ Α inside v_l → motive Α inside v_l → motive Α inside v)
    (cyclicResLoan : ∀ {Α : BC.LftSet} {inside : Bool} {v v_c : Value} {vis : Bool}
      {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty},
      v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c →
      BC.Forgettable D Δ.toBC Γ Α inside (.mutLoan (some β) (latestFuture τ_f τs)) →
      motive Α inside v)
    (box : ∀ {Α : BC.LftSet} {inside : Bool} {v v_inner : Value},
      v = .box v_inner → Forgettable D Δ Γ Α true v_inner → motive Α true v_inner →
      motive Α inside v)
    (bot : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {v_inner : Option Value}
      {τ : BC.Ty}, v = .bot v_inner τ → motive Α inside v)
    (fnPtr : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {f : String}
      {τs : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty},
      v = .fnPtr f τs τ_fn τ_fn_0 → motive Α inside v)
    (tuple : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {vs : List Value},
      v = .tuple vs →
      (∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i]) →
      (∀ i (hi : i < vs.length), motive Α inside vs[i]) → motive Α inside v)
    (mutBorrow : ∀ {Α : BC.LftSet} {inside : Bool} {v v_c : Value} {ℓ : LoanId}
      {β₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p : BC.Ty},
      v = .mutBorrow ℓ β₀ β τ_p_0 τ_p v_c →
      BC.Subtype D Δ.toBC (Γ.killOpt β) ∅ v_c.toBC τ_p →
      Forgettable D Δ Γ (BC.LftSet.filterLe Γ β Α) true v_c →
      motive (BC.LftSet.filterLe Γ β Α) true v_c → motive Α inside v)
    (adt : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {T : String} {T_d : BC.TypeDecl}
      {n : Nat} {cons : Bool} {αs? : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {Γ_h : LftCtx},
      v = .adt T n cons αs? τs vs ηs ζ φ →
      D.HasTypeDecl T T_d →
      (cons = true ↔ αs? = none) →
      T_d.typeVars.length = τs.length →
      n < T_d.constructors.length →
      vs.length = (T_d.ctor n).fields.length →
      (cons = false ∧ φ = false →
        ∃ αs θ₀, αs? = some (αs, θ₀) ∧ T_d.lifetimes.length = αs.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) →
      Γ_h = Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) →
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ_h Α inside vs[k]) →
      (∀ k (hk : k < vs.length), Γ_h = Γ → motive Α inside vs[k]) →
      motive Α inside v)
    (variants : ∀ {Α : BC.LftSet} {inside : Bool} {v : Value} {T : String} {n : Nat}
      {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))},
      v = .variants T n τs vs V →
      (∀ k (hk : k < vs.length), Forgettable D Δ Γ Α inside vs[k]) →
      BC.Forgettable D Δ.toBC Γ Α inside (.variants T τs V) →
      (∀ k (hk : k < vs.length), motive Α inside vs[k]) →
      motive Α inside v)
    (ifThenElse : ∀ {Α : BC.LftSet} {inside : Bool} {source v : Value} {s : SymbolicId}
      {b : Bool} {τ_i_0 τ : BC.Ty},
      source = .ifThenElse s b v τ_i_0 τ →
      Forgettable D Δ Γ Α inside v → BC.Forgettable D Δ.toBC Γ Α inside τ →
      motive Α inside v → motive Α inside source)
    {Α : BC.LftSet} {inside : Bool} {v : Value} (t : Forgettable D Δ Γ Α inside v) :
    motive Α inside v := by
  suffices h : ∀ Γ', Forgettable D Δ Γ' Α inside v → Γ' = Γ → motive Α inside v from
    h Γ t rfl
  intro Γ' t'
  clear t
  induction t' with
  | var hv h => intro hΓ; subst hΓ; exact var hv h
  | lit hv => intro hΓ; subst hΓ; exact lit hv
  | deadMutBorrow hv h => intro hΓ; subst hΓ; exact deadMutBorrow hv h
  | mutLoan hv h => intro hΓ; subst hΓ; exact mutLoan hv h
  | cyclicMutLoan hv h => intro hΓ; subst hΓ; exact cyclicMutLoan hv h
  | cyclicMutBorrow hv h₁ h₂ ih => intro hΓ; subst hΓ; exact cyclicMutBorrow hv h₁ h₂ (ih rfl)
  | pinnedMutBorrow hv h₁ h₂ ih => intro hΓ; subst hΓ; exact pinnedMutBorrow hv h₁ h₂ (ih rfl)
  | virtualMutLoan hv h₁ h₂ ih =>
      intro hΓ; subst hΓ; exact virtualMutLoan hv h₁ h₂ (ih rfl)
  | fakeMutLoan hv h₁ h₂ ih => intro hΓ; subst hΓ; exact fakeMutLoan hv h₁ h₂ (ih rfl)
  | shrLoan hv h₁ h₂ ih => intro hΓ; subst hΓ; exact shrLoan hv h₁ h₂ (ih rfl)
  | shrBorrow hv => intro hΓ; subst hΓ; exact shrBorrow hv
  | deadShrBorrow hv => intro hΓ; subst hΓ; exact deadShrBorrow hv
  | resBorrow hv h => intro hΓ; subst hΓ; exact resBorrow hv h
  | activatedResBorrow hv h₁ h₂ ih =>
      intro hΓ; subst hΓ; exact activatedResBorrow hv h₁ h₂ (ih rfl)
  | cyclicResBorrow hv h => intro hΓ; subst hΓ; exact cyclicResBorrow hv h
  | resLoan hv h₁ h₂ h₃ ih => intro hΓ; subst hΓ; exact resLoan hv h₁ h₂ h₃ (ih rfl)
  | activatedResLoan hv h₁ h₂ ih =>
      intro hΓ; subst hΓ; exact activatedResLoan hv h₁ h₂ (ih rfl)
  | cyclicResLoan hv h => intro hΓ; subst hΓ; exact cyclicResLoan hv h
  | box hv h ih => intro hΓ; subst hΓ; exact box hv h (ih rfl)
  | bot hv => intro hΓ; subst hΓ; exact bot hv
  | fnPtr hv => intro hΓ; subst hΓ; exact fnPtr hv
  | tuple hv h ih => intro hΓ; subst hΓ; exact tuple hv h (fun i hi => ih i hi rfl)
  | mutBorrow hv h₁ h₂ ih => intro hΓ; subst hΓ; exact mutBorrow hv h₁ h₂ (ih rfl)
  | adt hv hd hshape hlenτ hn hlenvs hclause hΓh hfields ih =>
      intro hΓ; subst hΓ; exact adt hv hd hshape hlenτ hn hlenvs hclause hΓh hfields ih
  | variants hv h₁ h₂ ih =>
      intro hΓ; subst hΓ; exact variants hv h₁ h₂ (fun k hk => ih k hk rfl)
  | ifThenElse hv h₁ h₂ ih => intro hΓ; subst hΓ; exact ifThenElse hv h₁ h₂ (ih rfl)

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
    {αs? : Option AdtHeader} {τs : List BC.Ty}
    {αs' : List (Option Lifetime)} {τs' τf : List BC.Ty} {vs : List Value} {φ : Bool}
    (hv : v = .adt T n cons αs? τs vs [] none φ) (hτ : τ = .adt T (αs'.map BC.LftVar.ofOpt) τs')
    (hd : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length) (hcompat : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hτf : T_d.fieldTypes n αs' τs' = τf)
    (hlen : vs.length = τf.length)
    (hfields : ∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVT D Δ Γ vs[k] τf[k]) :
    SharedSubtypeVT D Δ Γ v τ := by
  subst hτf
  refine .adt hv hτ hd hlenα hlenτ hcompat hn hex rfl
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
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hτf : T_d.fieldTypes n αs' τs' = τf)
    (hlen : vs.length = τf.length)
    (hfields : ∀ k (hk : k < vs.length) (hk' : k < τf.length), SharedSubtypeVT D Δ Γ vs[k] τf[k]) :
    SharedSubtypeVT D Δ Γ v τ := by
  subst hτf
  refine .variantsAdt hv hτ hd hlenα hlenτ hcompat hn hex rfl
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

/-- The field premise of `Subtype-Adt` (`σ` form, `σ = T_d.substParamsExists n αs τs γs`) from
    its former `fieldTypesExists` form. -/
theorem fieldsσ_of_fieldTypesExists {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {m : Nat}
    {P : (k : Nat) → k < m → BC.Ty → Prop}
    (h : ∀ τf, T_d.fieldTypesExists n αs τs γs = τf →
      ∀ k (hk : k < m) (hk' : k < τf.length), P k hk τf[k]) :
    ∀ σ, σ = T_d.substParamsExists n αs τs γs →
      ∀ k (hk : k < m) (hk' : k < (T_d.ctor n).fields.length),
        P k hk (BC.Ty.subst σ (T_d.ctor n).fields[k]) := by
  intro σ hσ k hk hk'
  subst hσ
  have := h _ rfl k hk (by simpa [BC.TypeDecl.fieldTypesExists, BC.Constructor.types] using hk')
  simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using this

/-- The field premise of `Subtype-Adt` in its former `fieldTypesExists` form. -/
theorem fieldTypesExists_of_fieldsσ {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {γs : List (Option Lifetime)} {m : Nat}
    {P : (k : Nat) → k < m → BC.Ty → Prop}
    (h : ∀ σ, σ = T_d.substParamsExists n αs τs γs →
      ∀ k (hk : k < m) (hk' : k < (T_d.ctor n).fields.length),
        P k hk (BC.Ty.subst σ (T_d.ctor n).fields[k])) :
    ∀ τf, T_d.fieldTypesExists n αs τs γs = τf →
      ∀ k (hk : k < m) (hk' : k < τf.length), P k hk τf[k] := by
  intro τf hτf k hk hk'
  subst hτf
  have := h _ rfl k hk (by simpa [BC.TypeDecl.fieldTypesExists, BC.Constructor.types] using hk')
  simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using this

end BorrowCheck.LLBCA

end
