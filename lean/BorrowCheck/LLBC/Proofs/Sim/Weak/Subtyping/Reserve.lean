module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Basic
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem values_loans_append (vs ws : List Value) :
    Values.loans (vs ++ ws) = Values.loans vs ++ Values.loans ws := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.cons_append, Values.loans, ih, List.append_assoc]

private theorem fold_loanSet (vs : List Value) (Λ : Finset LoanId) :
    vs.foldl (fun loans v => loans ∪ v.loanSet) Λ = Λ ∪ (Values.loans vs).toFinset := by
  induction vs generalizing Λ with
  | nil => simp [Values.loans]
  | cons v vs ih =>
      rw [List.foldl_cons, ih]
      simp only [Values.loans, List.toFinset_append, Value.loanSet, Finset.union_assoc]

private theorem tuple_source_cover {vs : List Value} {i : Nat} (hi : i < vs.length) :
    (Value.tuple vs).loanSet ⊆
      (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet ∪ vs[i].loanSet := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => simp [Value.loanSet, Value.loans, Values.loans, Finset.union_comm]
      | succ i =>
          have ht := ih (by simpa using hi)
          have hu := Finset.union_subset_union (Finset.Subset.refl v.loanSet) ht
          simpa [Value.loanSet, Value.loans, Values.loans, Finset.union_assoc] using hu

private theorem saturated_component_subset {Λ S O T C : Finset LoanId}
    (h : S ⊆ O ∪ C) : ((Λ ∪ S) ∪ O) ∪ T ⊆ ((Λ ∪ O) ∪ T) ∪ C := by
  intro ℓ hℓ
  have hh : ℓ ∈ S → ℓ ∈ O ∨ ℓ ∈ C := fun hm => Finset.mem_union.mp (h hm)
  simp only [Finset.mem_union] at hℓ ⊢
  tauto

theorem Subtype.reserve_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    (h : Subtype D Δ Γ Α Λ v w) : Subtype D Δ Γ Α (Λ ∪ v.loanSet) v w := by
  apply Subtype.rec (t := h)
    (motive_1 := fun Α Λ v w _ => Subtype D Δ Γ Α (Λ ∪ v.loanSet) v w)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue =>
    intro Α Λ v w lit hv hw
    exact .literalValue hv hw
  case fnPtr =>
    intro Α Λ v w f τs τ_fn τ'_fn τ_fn_0 n C' τs' τ' hv hw hshape hs
    exact .fnPtr hv hw hshape hs
  case fnPtr => intros; trivial
  case symbolicElim =>
    intro Α Λ v w s lv hv hw
    exact .symbolicElim hv hw
  case symbolicSubtype =>
    intro Α Λ v w s vis lv lv' hv hw hs ih
    subst v; subst w
    simp only [Value.loanSet, Value.loans] at ih ⊢
    exact .symbolicSubtype rfl rfl ih
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi ho ih
    subst source; subst target
    simp only [Value.loanSet, Value.loans] at ih ⊢
    exact .ifThenElse rfl rfl ih ho
  case refl =>
    intro Α Λ v w he
    exact .refl he
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    apply Subtype.transRule ih₀
    simpa [Finset.union_assoc] using h₁
  case resBorrow =>
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' hα hβ hpre hseq hf hres
    exact .resBorrow hv hv' hα hβ hpre hseq hf hres
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ A β₀ β β' f₀ f f' p ts ts' hv hv' hβ hpre hf hseq
    exact .cyclicResBorrow hv hv' hβ hpre hf hseq
  case activatedResBorrow =>
    intro Α Λ v v' vb vb' α α' β β' p p' f f' hv hv' hmeta hsub ht ih
    subst v; subst v'
    exact .activatedResBorrow rfl rfl hmeta ih ht
  case activatedResBorrowLeft =>
    intro Α Λ v v' vb α β p f hv hd hsub ht ih
    subst v
    exact .activatedResBorrowLeft rfl hd ih ht
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht
    exact .activatedResBorrowRight hv ht
  case resLoan =>
    intro Α Λ v v' vc vc' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' hα hβ hp hsub hpre hseq hd hf ht hvis ih ihf
    subst v; subst v'
    apply Subtype.resLoan rfl rfl hα hβ hp
    · simpa [Value.loanSet, Value.loans, Finset.insert_union] using ih
    · exact hpre
    · exact hseq
    · exact hd
    · exact hf
    · exact ht
    · exact hvis
  case cyclicResLoan =>
    intro Α Λ v v' vc vis vis' ℓ A β₀ β β' f ts ts' hv hv' hβ hpre hseq hd
    exact .cyclicResLoan hv hv' hβ hpre hseq hd
  case activatedResLoan =>
    intro Α Λ v v' vl vl' α α' β β' p p' c c' f f' hv hv' hmeta hd hsub ht ih
    subst v; subst v'
    exact .activatedResLoan rfl rfl hmeta hd ih ht
  case activatedResLoanLeft =>
    intro Α Λ v v' vl α β p c f hv hf hd hsub ht ih
    subst v
    exact .activatedResLoanLeft rfl hf hd ih ht
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv hd hpc hcf ht
    exact .activatedResLoanRight hv hd hpc hcf ht
  case mutBorrow =>
    intro Α Λ v w ℓ α₀ α β tp₀ tp tp' vc vc' hv hw hα hp hs ih
    subst v; subst w
    apply Subtype.mutBorrow rfl rfl hα hp
    simpa [Value.loanSet, Value.loans, Finset.insert_union] using ih
  case cyclicMutBorrow =>
    intro Α Λ v w ℓ A α β tp₀ tp tc₀ tc tp' tc' vc hv hw hα hp hc
    exact .cyclicMutBorrow hv hw hα hp hc
  case deadMutBorrow =>
    intro Α Λ v w α β τ_p_0 tp tp' τ_c_0 tc tc' v? hv hw hα hp hc
    exact .deadMutBorrow hv hw hα hp hc
  case deadMutBorrowValue =>
    intro Α Λ v w vc vc' α β τ_p_0 tp tp' τ_c_0 tc tc' hv hw hα hp hc hs hf ht ih ihf
    subst v; subst w
    exact .deadMutBorrowValue rfl rfl hα hp hc ih hf ht
  case shrBorrow =>
    intro Α Λ v w ℓ α₀ τ₀ α β τ τ' hv hw hα hc
    exact .shrBorrow hv hw hα hc
  case deadShrBorrow =>
    intro Α Λ v w α β τ₀ τ τ' v? hv hw hα hc
    exact .deadShrBorrow hv hw hα hc
  case deadShrBorrowValue =>
    intro Α Λ v w vc vc' α β τ₀ τ τ' hv hw hα hc hs hf ht ih ihf
    subst v; subst w
    exact .deadShrBorrowValue rfl rfl hα hc ih hf ht
  case mutLoan =>
    intro Α Λ v w vis vis' ℓ α₀ α β tf ts ts' hv hw hα hprefix hseq hdead
    exact .mutLoan hv hw hα hprefix hseq hdead
  case cyclicMutLoan =>
    intro Α Λ v w vis vis' ℓ A α β tf ts ts' hv hw hα hprefix hseq hdead
    exact .cyclicMutLoan hv hw hα hprefix hseq hdead
  case virtualMutLoan =>
    intro Α Λ v w vc vc' α₀ α β tf ts ts' hv hw hα hprefix hs hseq hb hf ih ihf
    subst v; subst w
    apply Subtype.virtualMutLoan rfl rfl hα hprefix
    · simpa only [Value.loanSet_virtualMutLoan] using ih
    · exact hseq
    · exact hb
    · exact hf
  case fakeMutLoan =>
    intro Α Λ v w vc vc' α β hv hw hα hs ih
    subst v; subst w
    exact .fakeMutLoan rfl rfl hα ih
  case virtualMutLoanDeadLeft =>
    intro Α Λ v w vc α₀ α tf ts vl hv hd hlen hfirst hlast hsteps hviews ih
    subst v
    refine .virtualMutLoanDeadLeft vl rfl hd hlen hfirst hlast ?_ hviews
    intro i hi
    have hmem : vc ∈ vl.take (i + 1) := by
      apply List.mem_of_getElem? (i := 0)
      simp [List.getElem?_eq_getElem (by omega : 0 < vl.length), hfirst]
    have hcover : vc.loanSet ⊆ (Value.tuple (vl.take (i + 1))).loanSet := by
      intro ℓ hℓ
      simpa [Value.loanSet, Value.loans] using
        Values.loans_of_mem hmem (by simpa [Value.loanSet] using hℓ)
    have hcover' : vc.loanSet ⊆
        (Value.tuple (vl.take i)).loanSet ∪ vl[i].loanSet := by
      rw [List.take_succ_eq_append_getElem (by omega : i < vl.length)] at hcover
      simpa only [Value.loanSet, Value.loans, values_loans_append, Values.loans,
        List.append_nil, List.toFinset_append] using hcover
    apply (ih i hi).narrowLoans
    simp only [Value.loanSet_virtualMutLoan, accumulatedLoanSet, fold_loanSet]
    intro ℓ hℓ
    have hh : ℓ ∈ vc.loanSet →
        ℓ ∈ (Values.loans (vl.take i)).toFinset ∨ ℓ ∈ vl[i].loanSet :=
      fun hm => Finset.mem_union.mp (hcover' hm)
    simp only [Finset.mem_union] at hℓ ⊢
    tauto
  case fakeMutLoanDeadLeft =>
    intro Α Λ v w vc α hv hd hs ih
    subst v
    exact .fakeMutLoanDeadLeft rfl hd ih
  case shrLoan =>
    intro Α Λ v w vc vc' vis vis' ℓ α β hv hw hα hh hs ih
    subst v; subst w
    apply Subtype.shrLoan rfl rfl hα hh
    simpa [Value.loanSet, Value.loans, Finset.insert_union] using ih
  case shrLoanDeadLeft =>
    intro Α Λ v w vc vis ℓ α hv hd hs ih
    subst v
    apply Subtype.shrLoanDeadLeft rfl hd
    simpa [Value.loanSet, Value.loans, Finset.insert_union] using ih
  case box =>
    intro Α Λ v w vc vc' hv hw hs ih
    subst v; subst w
    exact .box rfl rfl ih
  case tuple =>
    intro Α Λ v w vs ws hv hw hlen hs ih
    subst v; subst w
    apply Subtype.tuple rfl rfl hlen
    intro i hi
    exact (ih i hi).narrowLoans (saturated_component_subset (tuple_source_cover hi))
  case adt =>
    intro Α Λ v w T n cons cons' αs αs' ts ts' vs ws
      hv hw hshape hshape' hlents hargs hh hlen hs hf ih
    subst v; subst w
    apply Subtype.adt rfl rfl hshape hshape' hlents hargs hh hlen
    · intro i hi
      apply (ih i hi).narrowLoans
      simpa only [Value.loanSet, Value.loans] using
        saturated_component_subset (Λ := Λ) (T := (Value.tuple (ws.take i)).loanSet)
          (tuple_source_cover hi)
    · exact hf
  case variants =>
    intro Α Λ v w T T_d n ts ts' vs ws V V' σ hv hw hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone
      hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hs ih
    subst v; subst w
    apply Subtype.variants rfl rfl hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀
      hlnew₀ hcnew₀ hlen
    intro i hi
    apply (ih i hi).narrowLoans
    simpa only [Value.loanSet, Value.loans] using
      saturated_component_subset (Λ := Λ) (T := (Value.tuple (ws.take i)).loanSet)
        (tuple_source_cover hi)
  case variants => intros; trivial
  case consVariants =>
    intro Α Λ v w T T_d n ts vs ws V hv hw hd hn hV hnone hlen hs ih
    subst v; subst w
    apply Subtype.consVariants rfl rfl hd hn hV hnone hlen
    intro i hi
    apply (ih i hi).narrowLoans
    simpa only [Value.loanSet, Value.loans] using
      saturated_component_subset (Λ := Λ) (T := (Value.tuple (ws.take i)).loanSet)
        (tuple_source_cover hi)
  case variantsCons =>
    intro Α Λ v w T T_d n ts vs ws V hv hw hd hn hV hlen hs ih
    subst v; subst w
    apply Subtype.variantsCons rfl rfl hd hn hV hlen
    intro i hi
    apply (ih i hi).narrowLoans
    simpa only [Value.loanSet, Value.loans] using
      saturated_component_subset (Λ := Λ) (T := (Value.tuple (ws.take i)).loanSet)
        (tuple_source_cover hi)
  case variantsAdt =>
    intro Α Λ v w T T_d n ts ts' αs' σ vs ws V hv hw hlenτ hcompat hlen hs hd hα hn hσ htyped ih
    subst v; subst w
    refine Subtype.variantsAdt rfl rfl hlenτ hcompat hlen ?_ hd hα hn hσ htyped
    · intro i hi
      apply (ih i hi).narrowLoans
      simpa only [Value.loanSet, Value.loans] using
        saturated_component_subset (Λ := Λ) (T := (Value.tuple (ws.take i)).loanSet)
          (tuple_source_cover hi)
  case bot =>
    intro Α Λ v w vc vc' τ hv hw hs hf hc ih ihf
    subst v; subst w
    exact .bot rfl rfl ih hf hc
  case mutBorrowDeadRight =>
    intro Α Λ v w wc α τ_p τ_c hw hd hs hf hpc hct ih ihf
    exact .mutBorrowDeadRight hw hd ih hf hpc hct
  case shrBorrowDeadRight =>
    intro Α Λ v w wc α τ hw hd hs hf hct ih ihf
    exact .shrBorrowDeadRight hw hd ih hf hct
  case botBotEmpty =>
    intro Α Λ v w τ τ' hv hw hc
    exact .botBotEmpty hv hw hc
  case botBotValue =>
    intro Α Λ v w vc vc' τ τ' hv hw hc hs hf ht ih ihf
    subst v; subst w
    exact .botBotValue rfl rfl hc ih hf ht
  case virtualMutLoanRight =>
    intro Α Λ v w vc vc' α tf ts hv hw hl hs hf ht hseq ih ihf
    subst v; subst w
    exact .virtualMutLoanRight rfl rfl hl ih hf ht hseq
  case fakeMutLoanRight =>
    intro Α Λ v w vc vc' α hv hw hs ih
    subst v; subst w
    exact .fakeMutLoanRight rfl rfl ih
  case shrLoanRight =>
    intro Α Λ v w vc vc' vis ℓ α hv hw hf hvf hh hs ih
    subst v; subst w
    apply Subtype.shrLoanRight rfl rfl
    · simpa only [Finset.mem_union, not_or] using And.intro hf hvf
    · exact hvf
    · exact hh
    · simpa [Finset.insert_union] using ih
  case var | lit | tuple | mutBorrow | deadMutBorrow | mutLoan
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | shrLoan | box | bot | adt
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | ifThenElse =>
    intros
    trivial

end BorrowCheck.LLBCA

end
