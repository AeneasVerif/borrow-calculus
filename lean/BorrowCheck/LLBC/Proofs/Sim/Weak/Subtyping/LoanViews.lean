module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Links
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

/- An observation used only for transporting ordinary mutable-loan reads.
   Physical unary wrappers, including conditional payloads, do not distinguish
   branches; tuple and ADT fields do. Symbolic literals contain no loans. -/
def Value.mutLoanView (v : Value) (Q : List Nat) : Option (LoanId × BC.Ty) :=
  match v with
  | .mutLoan _ ℓ _ _ τ _ =>
      match Q with
      | [] => some (ℓ, τ)
      | _ :: _ => none
  | .var _ u | .mutBorrow _ _ _ _ _ u | .cyclicMutBorrow _ Α_c _ _ _ _ _ u
  | .pinnedMutBorrow _ _ _ _ _ _ u
  | .virtualMutLoan _ _ u _ _ | .fakeMutLoan _ u | .shrLoan _ _ _ u | .box u
  | .activatedResBorrow _ _ _ _ u | .activatedResLoan _ _ _ _ _ u
  | .resLoan _ _ _ _ _ u _ _ _ _ _ | .cyclicResLoan _ _ Α_c _ _ _ _ u
  | .ifThenElse _ _ u _ _ =>
      u.mutLoanView Q
  | .deadMutBorrow _ _ _ _ _ (some u) | .deadShrBorrow _ _ _ (some u) | .bot (some u) _ =>
      u.mutLoanView Q
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ =>
      match Q with
      | [] => none
      | i :: Q =>
          if hi : i < vs.length then vs[i].mutLoanView Q else none
  | .lit .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ | .fnPtr .. => none
termination_by sizeOf v
decreasing_by
  all_goals
    first
    | decreasing_tactic
    | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec, Value.variants.sizeOf_spec]
      omega

theorem Read.mutLoanView {v : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ : BC.Ty} {ts : List BC.Ty}
    (h : Read v P (.mutLoan vis ℓ α₀ α τ ts)) :
    v.mutLoanView (PathElems.branches P) = some (ℓ, τ) := by
  cases h with
  | base hP hv => subst_vars; simp [Value.mutLoanView, PathElems.branches]
  | var hv hP hr | derefBox hv hP hr | derefMutBorrow hv hP hr
  | virtualMutLoan hv hP hr | fakeMutLoan hv hP hr | bot hv hP hr
  | deadMutBorrow hv hP hr | deadShrBorrow hv hP hr
  | shrLoan hv hP hr | cyclicMutBorrow hv hP hr | pinnedMutBorrow hv hP hr
  | activatedResBorrow hv hP hr | activatedResLoan hv hP hr | resLoan hv hP hr | cyclicResLoan hv hP hr
  | ifThenElse hv hP hr =>
      subst v; subst P
      simpa only [Value.mutLoanView, PathElems.branches, List.filterMap_cons,
        PathElem.branch?] using Read.mutLoanView hr
  | fieldTuple hv hg hP hr | fieldAdt hv hg hP hr | fieldVariants hv hg hP hr =>
      subst v; subst P
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
      subst_vars
      simpa only [PathElems.branches, List.filterMap_cons, PathElem.branch?,
        Value.mutLoanView, dif_pos hi] using Read.mutLoanView hr
termination_by P.length
decreasing_by
  all_goals remove_invImage_assumptions; subst_vars; simp

theorem Value.mutLoanView_read {v : Value} {Q : List Nat} {ℓ : LoanId} {τ : BC.Ty}
    (h : v.mutLoanView Q = some (ℓ, τ)) :
    ∃ P vis α₀ α ts, Read v P (.mutLoan vis ℓ α₀ α τ ts) ∧
      PathElems.branches P = Q := by
  cases v with
  | mutLoan vis k α₀ α tf ts =>
      cases Q with
      | nil =>
          simp only [mutLoanView, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], vis, α₀, α, ts, .base rfl rfl, rfl⟩
      | cons i Q => simp [mutLoanView] at h
  | var a u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.var :: P, vis, α₀, α, ts, .var rfl rfl hr, hP⟩
  | ifThenElse s b u τ_i_0 t =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.ifThenElse :: P, vis, α₀, α, ts, .ifThenElse rfl rfl hr, hP⟩
  | box u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.deref :: P, vis, α₀, α, ts, .derefBox rfl rfl hr, hP⟩
  | mutBorrow k β₀ β tp₀ tp u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.deref :: P, vis, α₀, α, ts, .derefMutBorrow rfl rfl hr, hP⟩
  | cyclicMutBorrow k Α_c β τ_p_0 tp τ_c_0 tc u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.cycle :: P, vis, α₀, α, ts, .cyclicMutBorrow rfl rfl hr, hP⟩
  | pinnedMutBorrow k β₀ β_c tp₀ tp tc u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.deref :: P, vis, α₀, α, ts, .pinnedMutBorrow rfl rfl hr, hP⟩
  | virtualMutLoan β₀ β u tf ts₀ =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .virtualMutLoan rfl rfl hr, hP⟩
  | fakeMutLoan β u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .fakeMutLoan rfl rfl hr, hP⟩
  | activatedResBorrow β p γ f u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .activatedResBorrow rfl rfl hr, hP⟩
  | activatedResLoan β p c γ f u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .activatedResLoan rfl rfl hr, hP⟩
  | resLoan res₀ k β₀ β p u vis₀ γ₀ γ f ts₀ =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .resLoan rfl rfl hr, hP⟩
  | cyclicResLoan vis₀ k Α_c β₀ β f ts₀ u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .cyclicResLoan rfl rfl hr, hP⟩
  | shrLoan vis₀ k β u =>
      simp only [mutLoanView] at h
      obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
      exact ⟨.loan :: P, vis, α₀, α, ts, .shrLoan rfl rfl hr, hP⟩
  | deadMutBorrow β τ_p_0 tp τ_c_0 tc ov =>
      cases ov with
      | none => simp [mutLoanView] at h
      | some u =>
          simp only [mutLoanView] at h
          obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
          exact ⟨.bot :: P, vis, α₀, α, ts, .deadMutBorrow rfl rfl hr, hP⟩
  | deadShrBorrow β τ₀ tb ov =>
      cases ov with
      | none => simp [mutLoanView] at h
      | some u =>
          simp only [mutLoanView] at h
          obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
          exact ⟨.bot :: P, vis, α₀, α, ts, .deadShrBorrow rfl rfl hr, hP⟩
  | bot ov tb =>
      cases ov with
      | none => simp [mutLoanView] at h
      | some u =>
          simp only [mutLoanView] at h
          obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read (v := u) h
          exact ⟨.bot :: P, vis, α₀, α, ts, .bot rfl rfl hr, hP⟩
  | tuple vs =>
      cases Q with
      | nil => simp [mutLoanView] at h
      | cons i Q =>
          by_cases hi : i < vs.length
          · simp only [mutLoanView, dif_pos hi] at h
            obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read h
            exact ⟨.field i :: P, vis, α₀, α, ts,
              .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr,
              congrArg (i :: ·) hP⟩
          · simp [mutLoanView, hi] at h
  | adt T n cons αs τs vs =>
      cases Q with
      | nil => simp [mutLoanView] at h
      | cons i Q =>
          by_cases hi : i < vs.length
          · simp only [mutLoanView, dif_pos hi] at h
            obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read h
            exact ⟨.field i :: P, vis, α₀, α, ts,
              .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr,
              congrArg (i :: ·) hP⟩
          · simp [mutLoanView, hi] at h
  | variants T n τs vs V =>
      cases Q with
      | nil => simp [mutLoanView] at h
      | cons i Q =>
          by_cases hi : i < vs.length
          · simp only [mutLoanView, dif_pos hi] at h
            obtain ⟨P, vis, α₀, α, ts, hr, hP⟩ := mutLoanView_read h
            exact ⟨.field i :: P, vis, α₀, α, ts,
              .fieldVariants rfl (List.getElem?_eq_getElem hi) rfl hr,
              congrArg (i :: ·) hP⟩
          · simp [mutLoanView, hi] at h
  | lit tag l | cyclicMutLoan vis k Α_c α tf ts
  | shrBorrow k α₀ τ₀ α τ | resBorrow | cyclicResBorrow | fnPtr =>
      simp [mutLoanView] at h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
    | decreasing_tactic
    | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec, Value.variants.sizeOf_spec]
      omega

theorem Subtype.mutLoanView_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ v v') :
    ∀ Q, v.mutLoanView Q = v'.mutLoanView Q := by
  apply Subtype.rec (t := h)
    (motive := fun _ _ v v' _ => ∀ Q, v.mutLoanView Q = v'.mutLoanView Q)
  case refl =>
    intro Α Λ v v' he Q
    subst v'
    rfl
  case fnPtr =>
    intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' _ hs Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ Q
    exact (ih₀ Q).trans (ih₁ Q)
  case literalValue =>
    intro Α Λ v v' lit hv hv' Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case symbolicElim =>
    intro Α Λ v v' s lit hv hv' Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case symbolicSubtype =>
    intro Α Λ v v' s visible lit lit' hv hv' hs ih Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hs ht ih Q
    subst source; subst target
    simpa only [Value.mutLoanView] using ih Q
  case resBorrow =>
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' hα hβ hpre hseq hf hres Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ A β₀ β β' f₀ f f' p ts ts' hv hv' hβ hpre hf hseq Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case activatedResBorrow =>
    intro Α Λ v v' vb vb' α α' β β' p p' f f' hv hv' hmeta hsub ht ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case activatedResBorrowLeft =>
    intro Α Λ v v' vb α β p f hv hd hsub ht ih Q
    subst v
    simpa only [Value.mutLoanView] using ih Q
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht Q
    subst v'
    simp only [Value.mutLoanView]
  case resLoan =>
    intro Α Λ v v' vc vc' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts' hv hv' hα hβ hp hsub
      hpre hseq hd hf ht hvis ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case cyclicResLoan =>
    intro Α Λ v v' vc vis vis' ℓ A β₀ β β' f ts ts' hv hv' hβ hpre hseq hd Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case activatedResLoan =>
    intro Α Λ v v' vl vl' α α' β β' p p' c c' f f' hv hv' hmeta hd hsub ht ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case activatedResLoanLeft =>
    intro Α Λ v v' vl α β p c f hv hf hd hsub ht ih Q
    subst v
    simpa only [Value.mutLoanView] using ih Q
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv hd hpc hcf ht Q
    subst v'
    simp only [Value.mutLoanView]
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β tp₀ tp tp' vc vc' hv hv' hα hp hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case cyclicMutBorrow =>
    intro Α Λ v v' ℓ A α β tp₀ tp tc₀ tc tp' tc' vc hv hv' hα hp hc Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case pinnedMutBorrow =>
    intro Α Λ v v' ℓ α₀ β_c β'_c tp₀ tp tp' tc tc' vc hv hv' hβ hp hc Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p_0 tp tp' τ_c_0 tc tc' ov hv hv' hα hp hc Q
    subst v; subst v'
    cases ov with
    | none => simp only [Value.mutLoanView]
    | some u => simp only [Value.mutLoanView]
  case deadMutBorrowValue =>
    intro Α Λ v v' vc vc' α β τ_p_0 tp tp' τ_c_0 tc tc' hv hv' hα hp hc hs hf ht ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hα hc Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' ov hv hv' hα hc Q
    subst v; subst v'
    cases ov with
    | none => simp only [Value.mutLoanView]
    | some u => simp only [Value.mutLoanView]
  case deadShrBorrowValue =>
    intro Α Λ v v' vc vc' α β τ₀ τ τ' hv hv' hα hc hs hf ht ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case mutBorrowDeadRight =>
    intro Α Λ v v' vc' α tp tc hv' hd hs hf hc ht ih Q
    subst v'
    simpa only [Value.mutLoanView] using ih Q
  case shrBorrowDeadRight =>
    intro Α Λ v v' vc' α τ hv' hd hs hf ht ih Q
    subst v'
    simpa only [Value.mutLoanView] using ih Q
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β tf ts ts' hv hv' hα hprefix hseq hdead Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q => simp only [Value.mutLoanView]
  case cyclicMutLoan =>
    intro Α Λ v v' vis vis' ℓ A α β tf ts ts' hv hv' hα hprefix hseq hdead Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case virtualMutLoan =>
    intro Α Λ v v' vc vc' α₀ α β tf ts ts' hv hv' hα hprefix hs hseq hb hf ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case fakeMutLoan =>
    intro Α Λ v v' vc vc' α β hv hv' hα hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' vc α₀ α tf ts vl hv hd hlen hfirst hlast hsteps hviews ih Q
    subst v
    have hwalk : ∀ i (hi : i ≤ (tf :: ts).length),
        vc.mutLoanView Q = (vl[i]'(by omega)).mutLoanView Q := by
      intro i
      induction i with
      | zero =>
          intro hi
          rw [hfirst]
      | succ i ihwalk =>
          intro hi
          exact (ihwalk (by omega)).trans (ih i (by omega) Q)
    simpa only [Value.mutLoanView, hlast] using hwalk (tf :: ts).length (by omega)
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' vc α hv hd hs ih Q
    subst v
    simpa only [Value.mutLoanView] using ih Q
  case shrLoan =>
    intro Α Λ v v' vc vc' vis vis' ℓ α β hv hv' hα hh hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case shrLoanDeadLeft =>
    intro Α Λ v v' vc vis ℓ α hv hd hs ih Q
    subst v
    simpa only [Value.mutLoanView] using ih Q
  case box =>
    intro Α Λ v v' vc vc' hv hv' hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hs ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case adt =>
    intro Α Λ v v' T n cons cons' αs αs' ts ts' vs vs' ηs ζ ζ' φ φ'
      hv hv' hshape hshape' hlents hargs hheader hη hφ hζ hex hlen hs hf ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case variants =>
    intro Α Λ v v' T T_d n τs τs' vs vs' V V' σ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen hs ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case consVariants =>
    intro Α Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ _ hlen hs ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case variantsCons =>
    intro Α Λ v v' T T_d n τs vs vs' V hv hv' _ _ _ hlen hs ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case variantsAdt =>
    intro Α Λ v v' T T_d n τs τs' αs' σ vs vs' V hv hv' _ _ hlen hs _ _ _ _ _ _ ih Q
    subst v; subst v'
    cases Q with
    | nil => simp only [Value.mutLoanView]
    | cons i Q =>
        by_cases hi : i < vs.length
        · have hi' : i < vs'.length := by omega
          simpa only [Value.mutLoanView, dif_pos hi, dif_pos hi'] using ih i hi Q
        · have hi' : ¬ i < vs'.length := by omega
          simp only [Value.mutLoanView, dif_neg hi, dif_neg hi']
  case bot =>
    intro Α Λ v v' vc vc' τ hv hv' hs hf hc ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case botBotEmpty =>
    intro Α Λ v v' τ τ' hv hv' hc Q
    subst v; subst v'
    simp only [Value.mutLoanView]
  case botBotValue =>
    intro Α Λ v v' vc vc' τ τ' hv hv' hc hs hf ht ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case virtualMutLoanRight =>
    intro Α Λ v v' vc vc' α tf ts hv hv' hl hs hf ht hseq ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case fakeMutLoanRight =>
    intro Α Λ v v' vc vc' α hv hv' hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q
  case shrLoanRight =>
    intro Α Λ v v' vc vc' vis ℓ α hv hv' hf hvf hh hs ih Q
    subst v; subst v'
    simpa only [Value.mutLoanView] using ih Q

theorem EnvSubtype.mutLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ π₀ vis₀ β₀ β τs₀, EnvRead Ω π₀ (.mutLoan vis₀ ℓ β₀ β τ_f τs₀) ∧
      π₀.pos = π.pos ∧ PathElems.branches π₀.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hview := (hsub.mutLoanView_eq _).trans hr.mutLoanView
      obtain ⟨P, vis₀, β₀, β, ts, hread, hbranches⟩ := Value.mutLoanView_read hview
      exact ⟨⟨π.pos, P⟩, vis₀, β₀, β, ts, .base hv hread, rfl, hbranches⟩

theorem EnvSubtype.mutLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω')
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hr : EnvRead Ω π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ π' vis' β₀ β τs', EnvRead Ω' π' (.mutLoan vis' ℓ β₀ β τ_f τs') ∧
      π'.pos = π.pos ∧ PathElems.branches π'.projs = PathElems.branches π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hview := (hsub.mutLoanView_eq _).symm.trans hr.mutLoanView
      obtain ⟨P, vis', β₀, β, ts, hread, hbranches⟩ := Value.mutLoanView_read hview
      exact ⟨⟨π.pos, P⟩, vis', β₀, β, ts, .base hv' hread, rfl, hbranches⟩

end BorrowCheck.LLBCA

end
