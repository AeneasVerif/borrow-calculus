/-
  BorrowCheck.LLBCA.Proofs.Typing.SubtypeHiddenLists — LLBCα subtyping only adds
  hidden lists of hidden lifetimes

  `Subtype.hiddenLists_subset`: if `Γ, Α, Λ ⊢ v ≤ v'` then
  `lists(v') ⊆ lists(v) ∪ Γ.hidden`. The only rule that creates a hidden list is
  Subtype-Adt, whose `hidden_step(Γ, cons, η⃗, cons', η⃗')` premise takes the new list
  from `Γ.hidden`; every other target sub-value comes from a source sub-value.
-/
module

public import BorrowCheck.LLBCA.Proofs.HiddenLists
public import BorrowCheck.LLBCA.Proofs.GhostStep
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `hidden_step` takes the new hidden list from the old one or from `Γ.hidden`. -/
theorem LftCtx.HiddenStep.mem {Γ : LftCtx} {cons cons' : Bool} {ηs ηs' : List Lifetime}
    (h : Γ.HiddenStep cons ηs cons' ηs') {η : Lifetime} (hη : η ∈ ηs') :
    η ∈ ηs ∨ η ∈ Γ.hidden := by
  rcases h with ⟨-, -, he | he | ⟨-, hsub, -, -⟩⟩ | ⟨-, -, -, hsub, -, -⟩ | ⟨-, -, he⟩ |
      ⟨-, -, he, -⟩
  · subst he
    exact Or.inl hη
  · subst he
    cases hη
  · exact Or.inr (hsub (List.mem_toFinset.mpr hη))
  · exact Or.inr (hsub (List.mem_toFinset.mpr hη))
  · subst he
    exact Or.inl hη
  · subst he
    cases hη

private theorem subset_union_trans {A B C H : Finset Lifetime}
    (h₁₂ : C ⊆ B ∪ H) (h₀₁ : B ⊆ A ∪ H) : C ⊆ A ∪ H :=
  h₁₂.trans (Finset.union_subset h₀₁ Finset.subset_union_right)

private theorem subset_union_of_le {A B C H : Finset Lifetime}
    (h : C ⊆ B ∪ H) (hBA : B ⊆ A) : C ⊆ A ∪ H :=
  h.trans (Finset.union_subset_union hBA subset_rfl)

/-- **LLBCα subtyping only adds hidden lists drawn from `Γ.hidden`**:
    `lists(v') ⊆ lists(v) ∪ Γ.hidden`. -/
theorem Subtype.hiddenLists_subset {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.hiddenLists ⊆ v.hiddenLists ∪ Γ.hidden := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ v v' _ => v'.hiddenLists ⊆ v.hiddenLists ∪ Γ.hidden)
    (motive_2 := fun _ _ _ _ _ => True)
  case ghost =>
    intro Γ Α Λ v v' _ hstep
    rw [hstep.hiddenLists_eq]
    exact Finset.subset_union_left
  case refl =>
    intros
    subst_vars
    exact Finset.subset_union_left
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂
    exact subset_union_trans ih₁₂ ih₀₁
  case literalValue =>
    intro Γ Α Λ v v' lit hv hv'
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inl ⟨_, _, rfl⟩)]
    exact Finset.empty_subset _
  case symbolicElim =>
    intro Γ Α Λ v v' s v_lit hv hv'
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inl ⟨_, _, rfl⟩)]
    exact Finset.empty_subset _
  case symbolicSubtype =>
    intro Γ Α Λ v v' s vis v_lit v'_lit hv hv' hsubLit ih
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inl ⟨_, _, rfl⟩)]
    exact Finset.empty_subset _
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hs
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl ⟨_, _, _, _, rfl⟩)))))))))]
    exact Finset.empty_subset _
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_ifThenElse, Value.hiddenLists_ifThenElse]
    exact ih
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c hv hv' hα hpromise hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_mutBorrow, Value.hiddenLists_mutBorrow]
    exact ih
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hα hpromise hcurrent
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩))]
    exact Finset.empty_subset _
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hα hshared
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, _, rfl⟩)))))]
    exact Finset.empty_subset _
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, rfl⟩))))))]
    exact Finset.empty_subset _
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix hseq hdead
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩)))]
    exact Finset.empty_subset _
  case cyclicMutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs' hv hv' hα hprefix hseq hdead
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, rfl⟩))))]
    exact Finset.empty_subset _
  case cyclicMutBorrow =>
    intro Γ Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hv hv' hα hpromise hcurrent
    subst hv
    subst hv'
    rw [Value.hiddenLists_cyclicMutBorrow, Value.hiddenLists_cyclicMutBorrow]
    exact Finset.subset_union_left
  case virtualMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α₀ α β τ_f τs τs' hv hv' hα hprefix hsubInner hseq
      hbase hforget ih _
    subst hv
    subst hv'
    rw [Value.hiddenLists_virtualMutLoan, Value.hiddenLists_virtualMutLoan]
    exact ih
  case fakeMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_fakeMutLoan, Value.hiddenLists_fakeMutLoan]
    exact ih
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α hv hdead hsubInner ih
    subst hv
    rw [Value.hiddenLists_fakeMutLoan]
    exact ih
  case shrLoan =>
    intro Γ Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hhidden hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_shrLoan, Value.hiddenLists_shrLoan]
    exact ih
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih
    subst hv
    rw [Value.hiddenLists_shrLoan]
    exact ih
  case box =>
    intro Γ Α Λ v v' v_inner v'_inner hv hv' hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_box, Value.hiddenLists_box]
    exact ih
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hsubs ih
    subst hv
    subst hv'
    refine Value.hiddenLists_tuple_subset (fun i hi => ?_)
    exact subset_union_of_le (ih i (by omega)) (Value.hiddenLists_tuple_get i (by omega))
  case bot =>
    intro Γ Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner hforget hcompat ih _
    subst hv
    subst hv'
    rw [Value.hiddenLists_botSome]
    exact ih
  case botBotEmpty =>
    intro Γ Α Λ v v' τ τ_b hv hv' hcompat
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨_, rfl⟩)))))))))]
    exact Finset.empty_subset _
  case botBotValue =>
    intro Γ Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner hforget hinnerCompat ih _
    subst hv
    subst hv'
    rw [Value.hiddenLists_botSome, Value.hiddenLists_botSome]
    exact ih
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α τ_f τs hv hv' hlive hsubInner hforget hbase hseq ih _
    subst hv
    subst hv'
    rw [Value.hiddenLists_virtualMutLoan]
    exact ih
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_fakeMutLoan]
    exact ih
  case shrLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh hvalueFresh hhidden hsubInner ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_shrLoan]
    exact ih
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α₀ α τ_f τ_seq vl hv hdead hlen hfirst hlast hsubs htos ih
    subst hv
    rw [Value.hiddenLists_virtualMutLoan]
    have hchain : ∀ i (hi : i ≤ (τ_f :: τ_seq).length),
        vl[i].hiddenLists ⊆ v_inner.hiddenLists ∪ Γ.hidden := by
      intro i hi
      induction i with
      | zero =>
          rw [hfirst]
          exact Finset.subset_union_left
      | succ i ihIndex =>
          exact subset_union_trans (ih i (Nat.lt_of_succ_le hi))
            (ihIndex (Nat.le_of_succ_le hi))
    have hl := hchain (τ_f :: τ_seq).length (Nat.le_refl _)
    rw [hlast] at hl
    exact hl
  case adt =>
    intro Γ Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenττ' hcompatτ hbcsub hpinCons hpin hlen hfieldsub
      hfieldTypes ih
    subst hv
    subst hv'
    refine Value.hiddenLists_adt_subset (fun η hη => ?_) (fun k hk => ?_)
    · rcases hhid.mem hη with h | h
      · exact Finset.mem_union_left _ (Value.mem_hiddenLists_adt h)
      · exact Finset.mem_union_right _ h
    · exact subset_union_of_le (ih k (by omega)) (Value.hiddenLists_adt_get k (by omega))
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hf ht hvis ih ihf
    subst hv
    subst hv'
    rw [Value.hiddenLists_resLoan, Value.hiddenLists_resLoan]
    exact ih
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩)))))))]
    exact Finset.empty_subset _
  case cyclicResLoan =>
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd
    subst hv
    subst hv'
    rw [Value.hiddenLists_cyclicResLoan, Value.hiddenLists_cyclicResLoan]
    exact Finset.subset_union_left
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs
    subst hv'
    rw [Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))))))]
    exact Finset.empty_subset _
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_activatedResLoan, Value.hiddenLists_activatedResLoan]
    exact ih
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih
    subst hv
    subst hv'
    rw [Value.hiddenLists_activatedResBorrow, Value.hiddenLists_activatedResBorrow]
    exact ih
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hd hi ht ih
    subst hv
    rw [Value.hiddenLists_activatedResLoan]
    exact ih
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih
    subst hv
    rw [Value.hiddenLists_activatedResBorrow]
    exact ih
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht
    subst hv
    rw [Value.hiddenLists_activatedResLoan]
    exact Finset.subset_union_left
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht
    subst hv
    rw [Value.hiddenLists_activatedResBorrow]
    exact Finset.subset_union_left
  case lit => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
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
  case ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
