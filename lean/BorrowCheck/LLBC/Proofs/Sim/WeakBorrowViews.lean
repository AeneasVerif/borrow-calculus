module

public import BorrowCheck.LLBC.Proofs.Sim.WeakLoanViews

@[expose] public section

namespace BorrowCheck.LLBCA

mutual

def Value.mutBorrowViews : Value → List (LoanId × BC.Shape)
  | .mutBorrow ℓ _ _ τ v => (ℓ, τ.shape) :: v.mutBorrowViews
  | .var _ v | .box v | .cyclicMutBorrow _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ _ _ _ _ _ v
  | .ifThenElse _ _ v _ =>
      v.mutBorrowViews
  | .deadMutBorrow _ _ _ (some v) | .deadShrBorrow _ _ (some v) | .bot (some v) _ =>
      v.mutBorrowViews
  | .tuple vs | .adt _ _ _ _ _ vs => Values.mutBorrowViews vs
  | .lit _ _ | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow ..
  | .resBorrow .. | .cyclicResBorrow ..
  | .deadMutBorrow _ _ _ none | .deadShrBorrow _ _ none | .bot none _ => []
termination_by v => sizeOf v

def Values.mutBorrowViews : List Value → List (LoanId × BC.Shape)
  | [] => []
  | v :: vs => v.mutBorrowViews ++ Values.mutBorrowViews vs
termination_by vs => sizeOf vs

end

theorem Values.mem_mutBorrowViews {vs : List Value} {p : LoanId × BC.Shape} :
    p ∈ Values.mutBorrowViews vs ↔ ∃ v ∈ vs, p ∈ v.mutBorrowViews := by
  induction vs with
  | nil => simp [mutBorrowViews]
  | cons v vs ih => simp [mutBorrowViews, ih, or_and_right, exists_or]

private theorem values_mutBorrowViews_eq {vs ws : List Value}
    (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].mutBorrowViews = ws[i].mutBorrowViews) :
    Values.mutBorrowViews vs = Values.mutBorrowViews ws := by
  induction vs generalizing ws with
  | nil =>
      cases ws with
      | nil => rfl
      | cons w ws => simp at hlen
  | cons v vs ih =>
      cases ws with
      | nil => simp at hlen
      | cons w ws =>
          have hhead := h 0 (by simp)
          have htail : vs.length = ws.length := by simpa using hlen
          have he := ih htail (fun i hi => h (i + 1) (by simpa using hi))
          simp only [List.getElem_cons_zero] at hhead
          simp only [Values.mutBorrowViews, hhead, he]

theorem Read.mem_mutBorrowViews {v : Value} {P : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ : BC.Value} {u : Value}
    (h : Read v P (.mutBorrow ℓ α₀ α τ u)) :
    (ℓ, τ.shape) ∈ v.mutBorrowViews := by
  cases h with
  | base hP hv => subst_vars; simp [Value.mutBorrowViews]
  | var hv hP hr | derefBox hv hP hr | deadMutBorrow hv hP hr
  | deadShrBorrow hv hP hr | virtualMutLoan hv hP hr | fakeMutLoan hv hP hr
  | bot hv hP hr | shrLoan hv hP hr | cyclicMutBorrow hv hP hr
  | activatedResBorrow hv hP hr | activatedResLoan hv hP hr | resLoan hv hP hr
  | cyclicResLoan hv hP hr | ifThenElse hv hP hr =>
      subst v
      simp only [Value.mutBorrowViews]
      exact Read.mem_mutBorrowViews hr
  | derefMutBorrow hv hP hr =>
      subst v
      simp only [Value.mutBorrowViews]
      exact List.mem_cons_of_mem _ (Read.mem_mutBorrowViews hr)
  | fieldTuple hv hg hP hr | fieldAdt hv hg hP hr =>
      subst v
      simp only [Value.mutBorrowViews]
      exact Values.mem_mutBorrowViews.mpr
        ⟨_, List.mem_of_getElem? hg, Read.mem_mutBorrowViews hr⟩
termination_by P.length
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp

theorem Value.mutBorrowViews_read {v : Value} {ℓ : LoanId} {s : BC.Shape}
    (h : (ℓ, s) ∈ v.mutBorrowViews) :
    ∃ P α₀ α τ u, Read v P (.mutBorrow ℓ α₀ α τ u) ∧ τ.shape = s := by
  cases v with
  | mutBorrow k β₀ β tp u =>
      simp only [mutBorrowViews, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, hs⟩ | h
      · exact ⟨[], β₀, β, tp, u, .base rfl rfl, hs.symm⟩
      · obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read h
        exact ⟨.deref :: P, α₀, α, τ, w, .derefMutBorrow rfl rfl hr, ht⟩
  | var a u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.var :: P, α₀, α, τ, w, .var rfl rfl hr, ht⟩
  | ifThenElse s b u other =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.ifThenElse :: P, α₀, α, τ, w, .ifThenElse rfl rfl hr, ht⟩
  | box u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.deref :: P, α₀, α, τ, w, .derefBox rfl rfl hr, ht⟩
  | cyclicMutBorrow k β tp tc u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.cycle :: P, α₀, α, τ, w, .cyclicMutBorrow rfl rfl hr, ht⟩
  | virtualMutLoan β₀ β u tf ts =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .virtualMutLoan rfl rfl hr, ht⟩
  | fakeMutLoan β u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .fakeMutLoan rfl rfl hr, ht⟩
  | activatedResBorrow β p γ f u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .activatedResBorrow rfl rfl hr, ht⟩
  | activatedResLoan β p c γ f u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .activatedResLoan rfl rfl hr, ht⟩
  | resLoan res k β₀ β p u vis γ₀ γ f ts =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .resLoan rfl rfl hr, ht⟩
  | cyclicResLoan vis k β₀ β f ts u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .cyclicResLoan rfl rfl hr, ht⟩
  | shrLoan vis k β u =>
      simp only [mutBorrowViews] at h
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
      exact ⟨.loan :: P, α₀, α, τ, w, .shrLoan rfl rfl hr, ht⟩
  | deadMutBorrow β tp tc ov =>
      cases ov with
      | none => simp [mutBorrowViews] at h
      | some u =>
          simp only [mutBorrowViews] at h
          obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
          exact ⟨.bot :: P, α₀, α, τ, w, .deadMutBorrow rfl rfl hr, ht⟩
  | deadShrBorrow β tb ov =>
      cases ov with
      | none => simp [mutBorrowViews] at h
      | some u =>
          simp only [mutBorrowViews] at h
          obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
          exact ⟨.bot :: P, α₀, α, τ, w, .deadShrBorrow rfl rfl hr, ht⟩
  | bot ov tb =>
      cases ov with
      | none => simp [mutBorrowViews] at h
      | some u =>
          simp only [mutBorrowViews] at h
          obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read (v := u) h
          exact ⟨.bot :: P, α₀, α, τ, w, .bot rfl rfl hr, ht⟩
  | tuple vs =>
      simp only [mutBorrowViews] at h
      obtain ⟨u, hu, hm⟩ := Values.mem_mutBorrowViews.mp h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read hm
      exact ⟨.field i :: P, α₀, α, τ, w,
        .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr, ht⟩
  | adt T n cons αs ts vs =>
      simp only [mutBorrowViews] at h
      obtain ⟨u, hu, hm⟩ := Values.mem_mutBorrowViews.mp h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨P, α₀, α, τ, w, hr, ht⟩ := mutBorrowViews_read hm
      exact ⟨.field i :: P, α₀, α, τ, w,
        .fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr, ht⟩
  | lit tag l | mutLoan vis k α₀ α tf ts | cyclicMutLoan vis k α tf ts
  | shrBorrow k P α₀ τ₀ α τ | resBorrow | cyclicResBorrow => simp [mutBorrowViews] at h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    decreasing_tactic

theorem Subtype.mutBorrowViews_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : Subtype D Δ Γ Α Λ S v v') : v.mutBorrowViews = v'.mutBorrowViews := by
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ _ v v' _ => v.mutBorrowViews = v'.mutBorrowViews)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ S v v' he
    subst v'
    rfl
  case transRule =>
    intro Α Λ S v₀ v₁ v₂ h₀ h₁ ih₀ ih₁
    exact ih₀.trans ih₁
  case literalValue =>
    intro Α Λ S v v' lit hv hv'
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case symbolicElim =>
    intro Α Λ S v v' s lit hv hv'
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case symbolicSubtype =>
    intro Α Λ S v v' s vis lit lit' hv hv' hs ih
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case ifThenElse =>
    intro Α Λ S source target v v' s b τ τ' hv hv' hs ht ih
    subst source; subst target
    simpa only [Value.mutBorrowViews] using ih
  case ifThenElseElim =>
    intro Α Λ S source v v' s b τ hv hs ht ih
    subst source
    simpa only [Value.mutBorrowViews] using ih
  case ifThenElseKnownElim =>
    intro Α Λ S source v v' s b τ hv hg hs ih
    subst source
    simpa only [Value.mutBorrowViews] using ih
  case ifThenElseKnownIntro =>
    intro Α Λ S v v' target s b τ' hv' hg hs hcompat hwf hvalid ih
    subst target
    simpa only [Value.mutBorrowViews] using ih
  case resBorrow =>
    intro Α Λ S v v' res res' ℓ α₀ α α' β₀ β β' p f f' ts ts' hv hv' hα hβ hpre hseq hf hres
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case cyclicResBorrow =>
    intro Α Λ S v v' ℓ β₀ β β' f f' p ts ts' hv hv' hβ hpre hf hseq
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case activatedResBorrow =>
    intro Α Λ S v v' vb vb' α α' β β' p p' f f' hv hv' hmeta hsub ht ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case activatedResBorrowLeft =>
    intro Α Λ S v v' vb α β p f hv hd hsub ht ih
    subst v
    simpa only [Value.mutBorrowViews] using ih
  case activatedResBorrowRight =>
    intro Α Λ S v v' α β p f hv hd ht
    subst v'
    simp only [Value.mutBorrowViews]
  case resLoan =>
    intro Α Λ S v v' vc vc' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' hα hβ hp hsub hpre hseq hd hf ht hvis ih ihf
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case cyclicResLoan =>
    intro Α Λ S v v' vc vis vis' ℓ β₀ β β' f ts ts' hv hv' hβ hpre hseq hd
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case activatedResLoan =>
    intro Α Λ S v v' vl vl' α α' β β' p p' c c' f f' hv hv' hmeta hd hsub ht ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case activatedResLoanLeft =>
    intro Α Λ S v v' vl α β p c f hv hf hd hsub ht ih
    subst v
    simpa only [Value.mutBorrowViews] using ih
  case activatedResLoanRight =>
    intro Α Λ S v v' α β p c f hv hd hpc hcf ht
    subst v'
    simp only [Value.mutBorrowViews]
  case mutBorrow =>
    intro Α Λ S v v' ℓ α₀ α β tp tp' vc vc' hv hv' hα hp hs ih
    subst v; subst v'
    simp only [Value.mutBorrowViews, hp.toShape, ih]
  case cyclicMutBorrow =>
    intro Α Λ S v v' ℓ α β tp tc tp' tc' vc hv hv' hα hp hc
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case deadMutBorrow =>
    intro Α Λ S v v' α β tp tp' tc tc' ov hv hv' hα hp hc
    subst v; subst v'
    cases ov with
    | none => simp only [Value.mutBorrowViews]
    | some u => simp only [Value.mutBorrowViews]
  case shrBorrow =>
    intro Α Λ S v v' ℓ P α₀ τ₀ α β τ τ' hv hv' hα hc
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case deadShrBorrow =>
    intro Α Λ S v v' α β τ τ' ov hv hv' hα hc
    subst v; subst v'
    cases ov with
    | none => simp only [Value.mutBorrowViews]
    | some u => simp only [Value.mutBorrowViews]
  case mutLoan =>
    intro Α Λ S v v' vis vis' ℓ α₀ α β tf ts ts' hv hv' hα hprefix hseq hdead
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case cyclicMutLoan =>
    intro Α Λ S v v' vis vis' ℓ α β tf ts ts' hv hv' hα hprefix hseq hdead
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case virtualMutLoan =>
    intro Α Λ S v v' vc vc' α₀ α β tf ts ts' hv hv' hα hprefix hs hseq hb hf ih ihf
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case fakeMutLoan =>
    intro Α Λ S v v' vc vc' α β hv hv' hα hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case virtualMutLoanDeadLeft =>
    intro Α Λ S v v' vc α₀ α tf ts vl hv hd hlen hfirst hlast hsteps hviews ih
    subst v
    have hwalk : ∀ i (hi : i ≤ (tf :: ts).length),
        vc.mutBorrowViews = (vl[i]'(by omega)).mutBorrowViews := by
      intro i
      induction i with
      | zero =>
          intro hi
          rw [hfirst]
      | succ i ihwalk =>
          intro hi
          exact (ihwalk (by omega)).trans (ih i (by omega))
    simpa only [Value.mutBorrowViews, hlast] using hwalk (tf :: ts).length (by omega)
  case fakeMutLoanDeadLeft =>
    intro Α Λ S v v' vc α hv hd hs ih
    subst v
    simpa only [Value.mutBorrowViews] using ih
  case shrLoan =>
    intro Α Λ S v v' vc vc' vis vis' ℓ α β hv hv' hα hh hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case shrLoanDeadLeft =>
    intro Α Λ S v v' vc vis ℓ α hv hd hs ih
    subst v
    simpa only [Value.mutBorrowViews] using ih
  case box =>
    intro Α Λ S v v' vc vc' hv hv' hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case tuple =>
    intro Α Λ S v v' vs vs' hv hv' hlen hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using values_mutBorrowViews_eq hlen ih
  case adt =>
    intro Α Λ S v v' T n cons cons' αs αs' ts ts' vs vs'
      hv hv' hshape hshape' hlents hargs hheader hlen hs hf ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using values_mutBorrowViews_eq hlen ih
  case bot =>
    intro Α Λ S v v' vc vc' τ hv hv' hs hf hc ih ihf
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case botBotEmpty =>
    intro Α Λ S v v' τ τ' hv hv' hc
    subst v; subst v'
    simp only [Value.mutBorrowViews]
  case botBotValue =>
    intro Α Λ S v v' vc vc' τ τ' hv hv' hc hs hf ht ih ihf
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case mutBorrowDeadRight =>
    intro Α Λ S v v' α tp tc hv hd hf hc ht ih
    subst v'
    simp only [Value.mutBorrowViews]
  case shrBorrowDeadRight =>
    intro Α Λ S v v' α τ hv hd hf ht ih
    subst v'
    simp only [Value.mutBorrowViews]
  case virtualMutLoanRight =>
    intro Α Λ S v v' vc vc' α tf ts hv hv' hl hs hf ht hseq ih ihf
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case fakeMutLoanRight =>
    intro Α Λ S v v' vc vc' α hv hv' hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case shrLoanRight =>
    intro Α Λ S v v' vc vc' vis ℓ α hv hv' hf hvf hh hs ih
    subst v; subst v'
    simpa only [Value.mutBorrowViews] using ih
  case var | lit | tuple | mutBorrow | deadMutBorrow | mutLoan
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
  | shrBorrow | deadShrBorrow | shrLoan | box | bot | adt
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | ifThenElse =>
    intros
    trivial

theorem EnvSubtype.mutBorrow_origin_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ S Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {u : Value} (hr : EnvRead Ω' π (.mutBorrow ℓ α₀ α τ u)) :
    ∃ π₀ β₀ β σ w, EnvRead Ω π₀ (.mutBorrow ℓ β₀ β σ w) ∧ BC.Compat D σ τ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v, Λ, hv, hΛ, hsub⟩ := h.lookup hl
      have hm : (ℓ, τ.shape) ∈ v.mutBorrowViews := by
        rw [hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hv (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ, w, .base hv hread,
        BC.Compat.ofShape (hw.read hread).2.2 (hw'.read hr).2.2 hshape⟩

theorem EnvSubtype.mutBorrow_target_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnvSubtype D Δ Γ S Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {u : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ u)) :
    ∃ π' β₀ β σ w, EnvRead Ω' π' (.mutBorrow ℓ β₀ β σ w) ∧ BC.Compat D τ σ := by
  cases hr with
  | base hl hr =>
      obtain ⟨v', Λ, hv', hΛ, hsub⟩ := h.lookup_source hl
      have hm : (ℓ, τ.shape) ∈ v'.mutBorrowViews := by
        rw [← hsub.mutBorrowViews_eq]
        exact hr.mem_mutBorrowViews
      obtain ⟨P, β₀, β, σ, w, hread, hshape⟩ := Value.mutBorrowViews_read hm
      have hw := hs.read (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
      have hw' := hw.subtype hs.declsWf hsub
      exact ⟨⟨π.pos, P⟩, β₀, β, σ, w, .base hv' hread,
        BC.Compat.ofShape (hw.read hr).2.2 (hw'.read hread).2.2 hshape.symm⟩

theorem EnvSubtype.weak_mlToMb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ S Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hr : EnvRead Ω' π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    ∃ π_b β₀ β τ_p v_c,
      EnvRead Ω' π_b (.mutBorrow ℓ β₀ β τ_p v_c) ∧ BC.Compat D τ_f τ_p := by
  obtain ⟨π₀, vis₀, γ₀, γ, ts, hl, hpos, hbranches⟩ := h.mutLoan_origin hr
  obtain ⟨π_b, β₀, β, tp, v, hb, hc⟩ := hs.mlToMb hl
  obtain ⟨π_b', β'₀, β', tp', v', hb', hcompat⟩ := h.mutBorrow_target_compat hs hb
  exact ⟨π_b', β'₀, β', tp', v', hb', hc.trans hcompat⟩

theorem EnvSubtype.weak_mbToMl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ S Ω Ω') (hs : Ω.WeakWellFormed D Δ Γ)
    {π : Path} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hr : EnvRead Ω' π (.mutBorrow ℓ β₀ β τ_p v_c)) :
    ∃ π_l vis α₀ α τ_f τs,
      EnvRead Ω' π_l (.mutLoan vis ℓ α₀ α τ_f τs) ∧ BC.Compat D τ_f τ_p := by
  obtain ⟨π₀, γ₀, γ, tp, v, hb, hcompat⟩ := h.mutBorrow_origin_compat hs hr
  obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := hs.mbToMl hb
  obtain ⟨π_l', vis', α'₀, α', ts', hl', hpos, hbranches⟩ := h.mutLoan_target hl
  exact ⟨π_l', vis', α'₀, α', tf, ts', hl', hc.trans hcompat⟩

end BorrowCheck.LLBCA

end
