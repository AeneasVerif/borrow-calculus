module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.CompatClosed

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem Value.resBorrow_toBC_shape (res : Bool) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_p : BC.Value) (τs : List BC.Value)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Value) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.shape =
      .mutBorrow τ_f.shape (latestFuture τ_p τs).shape := by
  cases res with
  | false => simp only [Value.toBC, BC.Value.shape]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (h : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormed D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := h.1.wf_fwd hD hw
      have hc := h.1.wf_compat hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hwu, hcu⟩ := ih h.2 ht u hu
        exact ⟨hwu, hc.trans hcu⟩

private theorem mutLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α τ ts).WeakWellFormed D Δ) :
    (Value.mutLoan vis ℓ α₀ α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFutureWF h.1 h.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Value.shape] using he

private theorem cyclicMutLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ ts).WeakWellFormed D Δ) :
    (Value.cyclicMutLoan vis ℓ Α_c α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFutureWF h.1 h.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Value.shape] using he

private theorem resLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Value} {ts : List BC.Value} {c : Value}
    (h : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).WeakWellFormed D Δ) :
    (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).toBC.shape = p.shape := by
  cases res with
  | false =>
      have he := (weak_latestFutureWF h.2.2.2.2.1 h.2.2.2.2.2).2.toShape.symm
      cases vis with
      | false => simpa only [Value.toBC] using he.trans h.2.2.1.toShape.symm
      | true => simpa only [Value.toBC, BC.Value.shape] using he.trans h.2.2.1.toShape.symm
  | true => simpa only [Value.toBC, BC.Value.shape] using h.2.1.toShape

private theorem cyclicResLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Value}
    {ts : List BC.Value} {c : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts c).WeakWellFormed D Δ) :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts c).toBC.shape = f.shape := by
  have he := (weak_latestFutureWF h.2.1 h.2.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Value.shape] using he

private theorem shrLoan_shape {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem bot_compat {D : BC.DeclCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl rfl)).symm

private theorem latest_get (f : BC.Value) (ts : List BC.Value) :
    (f :: ts)[ts.length] = latestFuture f ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => simpa only [latestFuture, List.length_cons, List.getElem_cons_succ] using ih t

private theorem adt_shape {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {ts : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} :
    (Value.adt T n cons αs ts vs ηs τ_h_0?).toBC.shape = .adt T (ts.map BC.Value.shape) := by
  cases cons with
  | true => simp only [Value.toBC, BC.Value.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Value.shape]
      | some as => simp only [Value.toBC, BC.Value.shape]

/-- Source annotation consistency is propagated together with compatibility,
    so a transitive derivation never applies shape reflection to an unchecked
    intermediate reserved view. -/
theorem Subtype.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  revert hw
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ v v' _ =>
      v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC)
    (motive_2 := fun Γ _ _ _ _ => True)
  case refl =>
    intro Γ Α Λ v v' he hw
    subst v'
    exact ⟨hw, .refl rfl⟩
  case ghost =>
    intro Γ Α Λ v v' _ hstep hw
    cases hstep
    case deadMutBorrow hv hv' hc _ hwf' =>
      subst hv hv'
      exact ⟨⟨hw.1.trans hc, hw.2.1, hwf', hw.2.2.2.1, hw.2.2.2.2.1, .refl rfl, hwf'⟩,
        by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl (.refl rfl) hc⟩
    case cyclicMutBorrow hv hv' hc _ hwf' =>
      subst hv hv'
      exact ⟨⟨hw.1.trans hc, hw.2.1.trans hc, hw.2.2.1, hw.2.2.2.1, hwf', hw.2.2.2.2.2.1,
        hw.2.2.2.2.2.2.1, .refl rfl, hwf'⟩,
        by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl (.refl rfl) hc⟩
    case activatedResLoan α β τ_p τ_c τ'_c τ_f v_l hv hv' hc _ hwf' =>
      subst hv hv'
      have hr := hw.1
      rw [BC.Value.WellFormed.resLoan_iff] at hr
      have hcf := hr.1.symm.trans hr.2.1
      have hnew : BC.Compat D (Value.activatedResLoan α τ_p τ'_c β τ_f v_l).toBC τ_c := by
        simpa only [Value.toBC] using
          BC.Compat.resLoan rfl (hr.1.trans hc) (hc.symm.trans hcf) hc.symm
      refine ⟨⟨?_, hw.2.1, hw.2.2⟩, ?_⟩
      · rw [BC.Value.WellFormed.resLoan_iff]
        exact ⟨hr.1.trans hc, hr.2.1, hr.2.2.1, hwf', hr.2.2.2.2⟩
      · simpa only [Value.toBC] using BC.Compat.resLoan rfl hr.1 hcf hnew.symm
    case ifThenElse s b inner τ_i_0 τ τ' hv hv' hc _ hwf' =>
      subst hv hv'
      have hnew : (Value.ifThenElse s b inner τ' τ').WeakWellFormed D Δ :=
        ⟨hw.1, hwf', hw.2.2.1.trans hc, .refl rfl, hwf'⟩
      refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
      cases b with
      | false =>
          simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using hc.toShape
      | true => simp only [Value.toBC, ↓reduceIte, BC.Value.shape]
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw
    obtain ⟨hm, hc₀⟩ := ih₀ hw
    obtain ⟨hf, hc₁⟩ := ih₁ hm
    exact ⟨hf, hc₀.trans hc₁⟩
  case literalValue =>
    intros
    subst_vars
    simp only [Value.toBC, Literal.toBC]
    exact ⟨trivial, .literalValue rfl rfl⟩
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hτ' hs hw
    subst hv; subst hv'
    simp only [Value.toBC]
    obtain ⟨hτs, hτ, f_d, hf, ⟨n, κs, hc⟩, hlτ, hc₀, hw₀⟩ := hw
    have hc' := hs.wf_compat hD hτ
    exact ⟨⟨hτs, hs.wf_fwd hD hτ, f_d, hf, ⟨n, κs, hc.1, hc.2.trans hc'⟩, hlτ,
      hc₀.trans hc', hw₀⟩, hc'⟩
  case fnPtr => intros; trivial
  case symbolicElim =>
    intros
    subst_vars
    simp only [Value.toBC]
    exact ⟨trivial, .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
    intro Γ Α Λ source target s vis l l' he he' h ih hw
    subst source; subst target
    have hc := (ih trivial).2
    simp only [Value.toBC] at hc
    cases vis with
    | false =>
        simp only [Value.toBC]
        exact ⟨trivial, hc⟩
    | true =>
        simp only [Value.toBC]
        exact ⟨trivial, (BC.Compat.symbolic rfl hc).trans
          (BC.Compat.symbolic rfl (.refl rfl)).symm⟩
  case ifThenElse =>
    intro Γ Α Λ source target inner inner' s b τ_i_0 τ τ' hv hw' hr ht ih hw
    subst source; subst target
    obtain ⟨hinner, hchild⟩ := ih hw.1
    have hc := ht.wf_compat hD hw.2.1
    have hnew : (Value.ifThenElse s b inner' τ_i_0 τ').WeakWellFormed D Δ :=
      ⟨hinner, ht.wf_fwd hD hw.2.1,
        hchild.symm.trans (hw.2.2.1.trans hc), hw.2.2.2.1.trans hc, hw.2.2.2.2⟩
    refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
    cases b with
    | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using hc.toShape
    | true => simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using hchild.toShape
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β p₀ p p' c c' hv hv' ha hp hi ih hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.1
    obtain ⟨hc', hcc⟩ := ih hw.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    exact ⟨⟨hcc.symm.trans (hw.1.trans hpc), hc', hwp, hpc.symm.trans hw.2.2.2.1, hw.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case cyclicMutBorrow =>
    intro Γ Α Λ v v' ℓ Α_c α β p₀ p c₀ c p' c' inner hv hv' ha hp hc hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    have hcc := hc.wf_compat hD hw.2.2.2.2.1
    exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hw.2.1.trans hcc, hw.2.2.1,
      hwp, hc.wf_fwd hD hw.2.2.2.2.1, hpc.symm.trans hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1.trans hcc, hw.2.2.2.2.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β p₀ p p' c₀ c c' hv hv' ha hp hc hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    have hcc := hc.wf_compat hD hw.2.2.1
    exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hwp,
      hc.wf_fwd hD hw.2.2.1, hpc.symm.trans hw.2.2.2.1, hw.2.2.2.2.1,
      hw.2.2.2.2.2.1.trans hcc, hw.2.2.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' ha hs hw
    subst v; subst v'
    have hc := hs.wf_compat hD hw.2.2
    exact ⟨⟨hw.1.trans hc, hw.2.1, hs.wf_fwd hD hw.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' ha hs hw
    subst v; subst v'
    have hc := hs.wf_compat hD hw.1
    exact ⟨⟨hs.wf_fwd hD hw.1, hw.2.1.trans hc, hw.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.mutLoan vis' ℓ α₀ β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((mutLoan_shape hw).trans (mutLoan_shape hn).symm)⟩
  case cyclicMutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicMutLoan vis' ℓ Α_c β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((cyclicMutLoan_shape hw).trans (cyclicMutLoan_shape hn).symm)⟩
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hforget ht hvis ih ihf hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.2.1
    obtain ⟨hc, hcc⟩ := ih hw.1
    have hpc := (hp.wf_compat hD hwp).symm
    have hn : (Value.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts').WeakWellFormed D Δ :=
      ⟨hc, hcc.symm.trans (hw.2.1.trans hpc), hpc.symm.trans hw.2.2.1, hwp,
        hw.2.2.2.2.1, sequence_weak hD hs hw.2.2.2.2.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((resLoan_shape hw).trans (hpc.toShape.trans (resLoan_shape hn).symm))⟩
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres hw
    subst v; subst v'
    have hwf := hf.wf_bwd hD hw.2.2.1
    have hfc := (hf.wf_compat hD hwf).symm
    have hts := sequence_weak hD hs hw.2.1
    have hn : (Value.resBorrow res' ℓ α₀ α' p ts' β₀ β' f₀ f').WeakWellFormed D Δ :=
      ⟨hw.1.trans hfc, hw.2.1, hwf, hfc.symm.trans hw.2.2.2.1, hw.2.2.2.2.1, hts⟩
    have hc := (weak_latestFutureWF hw.2.1 hw.2.2.2.2.2).2.symm.trans
      (weak_latestFutureWF hw.2.1 hts).2
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simp only [Value.resBorrow_toBC_shape]
    exact congrArg₂ BC.Shape.mutBorrow hfc.toShape hc.toShape
  case cyclicResLoan =>
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' c).WeakWellFormed D Δ :=
      ⟨hw.1, hw.2.1, sequence_weak hD hs hw.2.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((cyclicResLoan_shape hw).trans (cyclicResLoan_shape hn).symm)⟩
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs hw
    subst v; subst v'
    have hwf := hf.wf_bwd hD hw.2.1
    have hfc := (hf.wf_compat hD hwf).symm
    have hts := sequence_weak hD hs hw.2.2.2.2.1
    have hc := (weak_latestFutureWF hw.2.2.2.2.1 hw.2.2.2.2.2).2.symm.trans
      (weak_latestFutureWF hw.2.2.2.2.1 hts).2
    exact ⟨⟨hfc.symm.trans hw.1, hwf, hfc.symm.trans hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hts⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hfc hc⟩
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hw
    subst v; subst v'
    obtain ⟨hl, hc⟩ := ih hw.2.1
    exact ⟨⟨hs.wf_fwd hD hw.1, hl, ht.wf_compat hD hl.toBCWF⟩,
      by simpa only [Value.toBC] using hs.wf_compat hD hw.1⟩
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hw
    subst v; subst v'
    obtain ⟨hb, hc⟩ := ih hw.2.1
    exact ⟨⟨hs.wf_fwd hD hw.1, hb, ht.wf_compat hD hb.toBCWF⟩,
      by simpa only [Value.toBC] using hs.wf_compat hD hw.1⟩
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    have hr := hw.1
    rw [BC.Value.WellFormed.resLoan_iff] at hr
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, ht, BC.Value.shape] using (hr.1.symm.trans hr.2.1).toShape
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.resBorrow rfl (.refl ht.symm)⟩
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht hw
    subst v'
    have hf : f.WellFormed D Δ.toBC :=
      (BC.Value.WellFormed.mutLoan_iff.mp (ht.wf_fwd hD hw.toBCWF)).1
    have hc := hcf.wf_bwd hD hf
    have hp := hpc.wf_bwd hD hc
    have hr : (BC.Value.resLoan α p c β f).WellFormed D Δ.toBC :=
      .resLoan rfl hpc (hpc.trans hcf) hp hc hf
    have hn : (Value.activatedResLoan α p c β f v).WeakWellFormed D Δ :=
      ⟨hr, hw, ht.wf_compat hD hw.toBCWF⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    exact ht.toShape.trans (by simpa only [Value.toBC, BC.Value.shape] using hcf.toShape.symm)
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht hw
    subst v'
    have hr := ht.wf_fwd hD hw.toBCWF
    rw [BC.Value.WellFormed.mutBorrow_iff] at hr
    have hn : (Value.activatedResBorrow α p β f v).WeakWellFormed D Δ :=
      ⟨.resBorrow rfl hr.1.symm hr.2.2.1 hr.2.1,
        hw, ht.wf_compat hD hw.toBCWF⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using ht.toShape
  case virtualMutLoan =>
    intro Γ Α Λ v v' inner inner' α₀ α β f ts ts' hv hv' ha hpre hi hs ht hf ih ihf hw
    subst v; subst v'
    obtain ⟨hc, hcc⟩ := ih hw.1
    have hts := sequence_weak hD hs hw.2.2.1
    have hn : (Value.virtualMutLoan α₀ β inner' f ts').WeakWellFormed D Δ :=
      ⟨hc, ht.wf_compat hD hc.toBCWF, hw.2.2.1, hts⟩
    have he := (weak_latestFutureWF hw.2.2.1 hw.2.2.2).2.symm.trans
      (weak_latestFutureWF hw.2.2.1 hts).2
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using he.toShape
  case fakeMutLoan =>
    intro Γ Α Λ v v' inner inner' α β hv hv' ha hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan β inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih hw
    subst v
    have hchain : ∀ i (hi : i < vs.length), vs[i].WeakWellFormed D Δ := by
      intro i
      induction i with
      | zero => intro hi; rw [hfirst]; exact hw.1
      | succ i ihi => intro hi; exact (ih i (by omega) (ihi (by omega))).1
    have hn := hchain (f :: ts).length (by omega)
    rw [hlast] at hn
    have he : v'.toBC = latestFuture f ts := by
      have hlastView := ht ts.length (by simp)
      have hend : vs[ts.length + 1]'(by simp at hlen; omega) = v' := by simpa using hlast
      rw [hend] at hlastView
      exact hlastView.trans (latest_get f ts)
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simp only [Value.toBC, BC.Value.shape, he]
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' inner α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoan =>
    intro Γ Α Λ v v' inner inner' vis vis' ℓ α β hv hv' ha hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis' ℓ β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis' ℓ β inner') hn)
      (shrLoan_shape.trans (hc.toShape.trans shrLoan_shape.symm))⟩
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' inner vis ℓ α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      (shrLoan_shape.trans hc.toShape)⟩
  case box =>
    intro Γ Α Λ v v' inner inner' hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.box rfl rfl hc⟩
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hs ih hw
    subst v; subst v'
    have hn : Values.WeakWellFormed D Δ vs' := by
      apply Values.WeakWellFormed.of_mem
      intro w hw'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw'
      exact (ih i (by omega) (hw.get (List.getElem?_eq_getElem (by omega)))).1
    refine ⟨hn, ?_⟩
    simp only [Value.toBC]
    refine .tuple rfl rfl (by simpa using hlen) ?_
    intro i hi
    simp only [List.length_map] at hi
    simpa only [List.getElem_map] using (ih i hi (hw.get (List.getElem?_eq_getElem hi))).2
  case adt =>
    intro Γ Α Λ v v' T n cons cons' as? as'? ts ts' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenτ hargs hboth hpinCons hpin hlen hfields htyped ih hw
    subst v; subst v'
    have hsrc := hw
    obtain ⟨⟨Td, hd, hshape₀, hα, ht, hn, hf⟩, hvs, hargsWf, hpinWf, hpinNone⟩ := hw
    have hα' : ∀ as, as'? = some as → as.length = Td.lifetimes.length := by
      intro as he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [hshape'.mp rfl] at he
      obtain ⟨Td', as', he', hd', hlenA, hn', ht'⟩ := htyped hc
      have hae : as = as' := Option.some.inj (he.symm.trans he')
      subst as'
      obtain rfl := hd.unique hd'
      exact hlenA
    have hchoose : ∀ as? : Option (List (Option Lifetime)),
        (∀ as, as? = some as → as.length = Td.lifetimes.length) →
        (as?.getD (List.replicate Td.lifetimes.length none)).length = Td.lifetimes.length := by
      intro as? ha
      cases as? with
      | none => simp
      | some as => exact ha as rfl
    have hargsWf' : ∀ t ∈ ts', t.WellFormed D Δ.toBC := by
      intro t hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact (hargs i (by omega)).wf_fwd hD (hargsWf _ (List.getElem_mem (by omega)))
    have hheader : (BC.Value.adt T ((as?.getD (List.replicate Td.lifetimes.length none)).map
        BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
      BC.Value.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using (hchoose as? hα).symm, ht.symm⟩, fun t h => (hargsWf t h).toL⟩
    have hheader' : (BC.Value.adt T ((as'?.getD (List.replicate Td.lifetimes.length none)).map
        BC.LftVar.ofOpt) ts').WellFormedL D Δ.toBC :=
      BC.Value.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using (hchoose as'? hα').symm, (hlenτ.symm.trans ht).symm⟩,
          fun t h => (hargsWf' t h).toL⟩
    have hshapes : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
      apply List.ext_getElem
      · simpa using hlenτ
      · intro i hi hi'
        simpa only [List.getElem_map] using (hargs i (by simpa using hi)).toShape
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    have hpinWf' : ∀ αs', as'? = some αs' ∧ cons' = false ∧ ηs' ≠ [] →
        ∀ τ ∈ τ'_h_0?, BC.Value.WellFormed D Δ.toBC τ := by
      rintro αs' ⟨hαs', hc', hne⟩ τ hτ
      have hp := hpin αs' ⟨hαs', hc'⟩
      cases cons with
      | true =>
          simp only [↓reduceIte, ne_eq, hne, not_false_eq_true] at hp
          rw [hp, Option.mem_def, Option.some.injEq] at hτ
          subst hτ
          refine BC.Value.WellFormed.adt_iff.mpr ⟨⟨Td, hd, ?_, (hlenτ.symm.trans ht).symm⟩,
            hargsWf', lftClosed_coes αs'⟩
          rw [length_coe]
          exact (hα' αs' hαs').symm
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          rw [hp] at hτ
          have hηeq : ηs' = ηs := by
            rcases hhid with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, he⟩ | ⟨-, h1, -⟩
            · cases h1
            · cases h1
            · exact he
            · rw [hc'] at h1
              cases h1
          subst hηeq
          cases as? with
          | none => simp at hshape₀
          | some as => exact hpinWf as ⟨rfl, rfl, hne⟩ τ hτ
    have hn' : (Value.adt T n cons' as'? ts' vs' ηs' τ'_h_0?).WeakWellFormed D Δ := by
      refine ⟨⟨Td, hd, hshape', hα', hlenτ.symm.trans ht, hn, ?_⟩, ?_,
        hargsWf', hpinWf', Subtype.adt_pin_none hshape' hhid hpinCons hpin hpinNone⟩
      · dsimp only
        intro fields he
        subst fields
        obtain ⟨hlenf, hfc⟩ := hf _ rfl
        have hlens : (Td.fieldTypes n (as?.getD (List.replicate Td.lifetimes.length none)) ts
              (Td.emptyExistsArgs n)).length =
            (Td.fieldTypes n (as'?.getD (List.replicate Td.lifetimes.length none)) ts'
              (Td.emptyExistsArgs n)).length := by
          simp [BC.TypeDecl.fieldTypes]
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n (as?.getD (List.replicate Td.lifetimes.length none)) ts
            (Td.emptyExistsArgs n)).length := by omega
        have hc := BC.TypeDecl.fieldTypes_compatRec hD hd hheader hheader' hshapes
          (fun t h => (hargsWf t h).closed) (fun t h => (hargsWf' t h).closed) i hif' hif
        exact (hchildren i hiv).2.symm.trans ((hfc i hiv hif').trans hc)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
    rw [adt_shape, adt_shape]
    exact congrArg (BC.Shape.adt T) hshapes
  case bot =>
    intro Γ Α Λ v v' inner inner' τ hv hv' hi hf hc ih ihf hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw
    exact ⟨⟨hc, hn, hc.wf_fwd hD hn.toBCWF⟩,
      by simpa only [Value.toBC] using hcomp.trans (hc.trans (BC.Compat.bot rfl (.refl rfl)).symm)⟩
  case botBotEmpty =>
    intro Γ Α Λ v v' τ τ' hv hv' hc hw
    subst v; subst v'
    exact ⟨hc.wf_fwd hD hw,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case botBotValue =>
    intro Γ Α Λ v v' inner inner' τ τ' hv hv' hc hi hf ht ih ihf hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw.2.1
    exact ⟨⟨ht, hn, hc.wf_fwd hD hw.2.2⟩,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' inner inner' α f ts hv hv' hl hi hf ht hs ih ihf hw
    subst v; subst v'
    obtain ⟨hc, hcomp⟩ := ih hw
    have hbase := ht.wf_compat hD hc.toBCWF
    have hwf := ht.wf_fwd hD hc.toBCWF
    have hts := sequence_weak hD hs hwf
    have hn : (Value.virtualMutLoan α α inner' f ts).WeakWellFormed D Δ := ⟨hc, hbase, hwf, hts⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using
      (hcomp.trans (hbase.trans (weak_latestFutureWF hwf hts).2)).toShape
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' inner inner' α hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan α inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoanRight =>
    intro Γ Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis ℓ α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis ℓ α inner') hn)
      (hc.toShape.trans shrLoan_shape.symm)⟩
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
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
