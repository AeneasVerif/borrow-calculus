module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem Value.resBorrow_toBC_shape (res : Bool) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_p : BC.Value) (τs : List BC.Value)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Value) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f).toBC.shape =
      .mutBorrow τ_f.shape (latestFuture τ_p τs).shape := by
  cases res with
  | false => simp only [Value.toBC, BC.Value.shape]
  | true => simp only [Value.toBC, BC.Value.shape]

private theorem sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (h : subtypeSequence D Δ Γ Α τ ts)
    (hw : τ.WellFormed D Δ.toBC) :
    ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t := by
  induction ts generalizing τ with
  | nil => simp
  | cons t ts ih =>
      have ht := (h.1.wellFormed_iff hD).mp hw
      have hc := h.1.toCompat hD hw
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨ht, hc⟩
      · obtain ⟨hwu, hcu⟩ := ih h.2 ht u hu
        exact ⟨hwu, hc.trans hcu⟩

private theorem mutLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α τ ts).WeakWellFormed D Δ) :
    (Value.mutLoan vis ℓ α₀ α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFuture h.1 h.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Value.shape] using he

private theorem cyclicMutLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Value} {ts : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ α τ ts).WeakWellFormed D Δ) :
    (Value.cyclicMutLoan vis ℓ α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFuture h.1 h.2).2.toShape.symm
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
      have he := (weak_latestFuture h.2.2.2.2.1 h.2.2.2.2.2).2.toShape.symm
      cases vis with
      | false => simpa only [Value.toBC] using he.trans h.2.2.1.toShape.symm
      | true => simpa only [Value.toBC, BC.Value.shape] using he.trans h.2.2.1.toShape.symm
  | true => simpa only [Value.toBC, BC.Value.shape] using h.2.1.toShape

private theorem cyclicResLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Value}
    {ts : List BC.Value} {c : Value}
    (h : (Value.cyclicResLoan vis ℓ β₀ β f ts c).WeakWellFormed D Δ) :
    (Value.cyclicResLoan vis ℓ β₀ β f ts c).toBC.shape = f.shape := by
  have he := (weak_latestFuture h.2.1 h.2.2).2.toShape.symm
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
    {αs : Option (List (Option Lifetime))} {ts : List BC.Value} {vs : List Value} :
    (Value.adt T n cons αs ts vs).toBC.shape = .adt T (ts.map BC.Value.shape) := by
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
    {Γ : BC.LftCtx} {S : SymbolFacts} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ S v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  revert hw
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ _ v v' _ =>
      v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro Α Λ S₀ v v' he hw
    subst v'
    exact ⟨hw, .refl rfl⟩
  case transRule =>
    intro Α Λ S₀ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw
    obtain ⟨hm, hc₀⟩ := ih₀ hw
    obtain ⟨hf, hc₁⟩ := ih₁ hm
    exact ⟨hf, hc₀.trans hc₁⟩
  case literalValue =>
    intros
    subst_vars
    simp only [Value.toBC, Literal.toBC]
    exact ⟨trivial, .literalValue rfl rfl⟩
  case symbolicElim =>
    intros
    subst_vars
    simp only [Value.toBC]
    exact ⟨trivial, .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
    intro Α Λ S₀ source target s vis l l' he he' h ih hw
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
    intro Α Λ S₀ source target inner inner' s b τ τ' hv hw' hr ht ih hw
    subst source; subst target
    obtain ⟨hinner, hchild⟩ := ih hw.1
    have hc := ht.toCompat hD hw.2.1
    have hnew : (Value.ifThenElse s b inner' τ').WeakWellFormed D Δ :=
      ⟨hinner, (ht.wellFormed_iff hD).mp hw.2.1,
        hchild.symm.trans (hw.2.2.trans hc)⟩
    refine ⟨hnew, BC.Compat.ofShape hw.toBC hnew.toBC ?_⟩
    cases b with
    | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using hc.toShape
    | true => simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using hchild.toShape
  case ifThenElseElim =>
    intro Α Λ S₀ source inner target s b τ hv hr ht ih hw
    subst source
    obtain ⟨hnew, hchild⟩ := ih hw.1
    have hc := ht.toCompat hD hw.2.1
    refine ⟨hnew, ?_⟩
    cases b with
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
        exact .ifThenElse rfl hc hchild
    | true =>
        simp only [Value.toBC, ↓reduceIte]
        exact .ifThenElse rfl hchild hc
  case ifThenElseKnownElim =>
    intro Α Λ S₀ source inner target s b τ hv hg hr ih hw
    subst source
    obtain ⟨hnew, hchild⟩ := ih hw.1
    have hc : BC.Compat D τ target.toBC := (hchild.symm.trans hw.2.2).symm
    refine ⟨hnew, ?_⟩
    cases b with
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
        exact .ifThenElse rfl hc hchild
    | true =>
        simp only [Value.toBC, ↓reduceIte]
        exact .ifThenElse rfl hchild hc
  case ifThenElseKnownIntro =>
    intro Α Λ S₀ source inner target s b τ' ht hg hr hcτ hwτ hav ih hw
    subst target
    obtain ⟨hinner, hchild⟩ := ih hw
    have hτ : BC.Compat D τ' source.toBC := hcτ.symm.trans hchild.symm
    refine ⟨⟨hinner, hwτ, hcτ⟩, ?_⟩
    cases b with
    | false =>
        simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
        exact (BC.Compat.ifThenElse rfl hτ hchild.symm).symm
    | true =>
        simp only [Value.toBC, ↓reduceIte]
        exact (BC.Compat.ifThenElse rfl hchild.symm hτ).symm
  case mutBorrow =>
    intro Α Λ S₀ v v' ℓ α₀ α β p p' c c' hv hv' ha hp hi ih hw
    subst v; subst v'
    obtain ⟨hc', hcc⟩ := ih hw.2.1
    have hwp := (hp.wellFormed_iff hD).mpr hw.2.2
    have hpc := (hp.toCompat hD hwp).symm
    exact ⟨⟨hcc.symm.trans (hw.1.trans hpc), hc', hwp⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case cyclicMutBorrow =>
    intro Α Λ S₀ v v' ℓ α β p c p' c' inner hv hv' ha hp hc hw
    subst v; subst v'
    have hwp := (hp.wellFormed_iff hD).mpr hw.2.2.2.1
    have hpc := (hp.toCompat hD hwp).symm
    have hcc := hc.toCompat hD hw.2.2.2.2
    exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hw.2.1.trans hcc, hw.2.2.1,
      hwp, (hc.wellFormed_iff hD).mp hw.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case deadMutBorrow =>
    intro Α Λ S₀ v v' α β p p' c c' inner hv hv' ha hp hc hw
    subst v; subst v'
    cases inner with
    | none =>
        have hwp := (hp.wellFormed_iff hD).mpr hw.2.1
        have hpc := (hp.toCompat hD hwp).symm
        have hcc := hc.toCompat hD hw.2.2
        exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hwp,
          (hc.wellFormed_iff hD).mp hw.2.2⟩,
          by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
    | some inner =>
        have hwp := (hp.wellFormed_iff hD).mpr hw.2.2.2.1
        have hpc := (hp.toCompat hD hwp).symm
        have hcc := hc.toCompat hD hw.2.2.2.2
        have hbc : BC.Compat D (.mutBorrow α p c) (.mutBorrow β p' c') :=
          .mutBorrow rfl rfl hpc hcc
        exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hw.2.1.trans hbc,
          hw.2.2.1, hwp, (hc.wellFormed_iff hD).mp hw.2.2.2.2⟩,
          by simpa only [Value.toBC] using hbc⟩
  case shrBorrow =>
    intro Α Λ S₀ v v' ℓ P α₀ τ₀ α β τ τ' hv hv' ha hs hw
    subst v; subst v'
    have hc := hs.toCompat hD hw.2.2
    exact ⟨⟨hw.1.trans hc, hw.2.1, (hs.wellFormed_iff hD).mp hw.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
  case deadShrBorrow =>
    intro Α Λ S₀ v v' α β τ τ' inner hv hv' ha hs hw
    subst v; subst v'
    cases inner with
    | none =>
        exact ⟨(hs.wellFormed_iff hD).mp hw,
          by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl (hs.toCompat hD hw)⟩
    | some inner =>
        have hc : BC.Compat D (.shrBorrow α τ) (.shrBorrow β τ') :=
          .shrBorrow rfl rfl (hs.toCompat hD hw.2.2)
        exact ⟨⟨hw.1.trans hc, hw.2.1, (hs.wellFormed_iff hD).mp hw.2.2⟩,
          by simpa only [Value.toBC] using hc⟩
  case mutLoan =>
    intro Α Λ S₀ v v' vis vis' ℓ α₀ α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.mutLoan vis' ℓ α₀ β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC
      ((mutLoan_shape hw).trans (mutLoan_shape hn).symm)⟩
  case cyclicMutLoan =>
    intro Α Λ S₀ v v' vis vis' ℓ α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicMutLoan vis' ℓ β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC
      ((cyclicMutLoan_shape hw).trans (cyclicMutLoan_shape hn).symm)⟩
  case resLoan =>
    intro Α Λ S₀ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hforget ht hvis ih ihf hw
    subst v; subst v'
    obtain ⟨hc, hcc⟩ := ih hw.1
    have hwp := (hp.wellFormed_iff hD).mpr hw.2.2.2.1
    have hpc := (hp.toCompat hD hwp).symm
    have hn : (Value.resLoan res' ℓ α₀ α' p' c' vis' β₀ β' f ts').WeakWellFormed D Δ :=
      ⟨hc, hcc.symm.trans (hw.2.1.trans hpc), hpc.symm.trans hw.2.2.1, hwp,
        hw.2.2.2.2.1, sequence_weak hD hs hw.2.2.2.2.1⟩
    exact ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC
      ((resLoan_shape hw).trans (hpc.toShape.trans (resLoan_shape hn).symm))⟩
  case resBorrow =>
    intro Α Λ S₀ v v' res res' ℓ α₀ α α' β₀ β β' p f f' ts ts' hv hv' ha hb hpre hs hf hres hw
    subst v; subst v'
    have hwf := (hf.wellFormed_iff hD).mpr hw.2.2.1
    have hfc := (hf.toCompat hD hwf).symm
    have hts := sequence_weak hD hs hw.2.1
    have hn : (Value.resBorrow res' ℓ α₀ α' p ts' β₀ β' f').WeakWellFormed D Δ :=
      ⟨hw.1.trans hfc, hw.2.1, hwf, hts⟩
    have hc := (weak_latestFuture hw.2.1 hw.2.2.2).2.symm.trans
      (weak_latestFuture hw.2.1 hts).2
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simp only [Value.resBorrow_toBC_shape]
    exact congrArg₂ BC.Shape.mutBorrow hfc.toShape hc.toShape
  case cyclicResLoan =>
    intro Α Λ S₀ v v' c vis vis' ℓ β₀ β β' f ts ts' hv hv' hb hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicResLoan vis' ℓ β₀ β' f ts' c).WeakWellFormed D Δ :=
      ⟨hw.1, hw.2.1, sequence_weak hD hs hw.2.1⟩
    exact ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC
      ((cyclicResLoan_shape hw).trans (cyclicResLoan_shape hn).symm)⟩
  case cyclicResBorrow =>
    intro Α Λ S₀ v v' ℓ β₀ β β' f f' p ts ts' hv hv' hb hpre hf hs hw
    subst v; subst v'
    have hwf := (hf.wellFormed_iff hD).mpr hw.2.1
    have hfc := (hf.toCompat hD hwf).symm
    have hts := sequence_weak hD hs hw.2.2.1
    have hc := (weak_latestFuture hw.2.2.1 hw.2.2.2).2.symm.trans
      (weak_latestFuture hw.2.2.1 hts).2
    exact ⟨⟨hfc.symm.trans hw.1, hwf, hw.2.2.1, hts⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hfc hc⟩
  case activatedResLoan =>
    intro Α Λ S₀ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hw
    subst v; subst v'
    obtain ⟨hl, hc⟩ := ih hw.2.1
    exact ⟨⟨(hs.wellFormed_iff hD).mp hw.1, hl, ht.toCompat hD hl.toBC⟩,
      by simpa only [Value.toBC] using hs.toCompat hD hw.1⟩
  case activatedResBorrow =>
    intro Α Λ S₀ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hw
    subst v; subst v'
    obtain ⟨hb, hc⟩ := ih hw.2.1
    exact ⟨⟨(hs.wellFormed_iff hD).mp hw.1, hb, ht.toCompat hD hb.toBC⟩,
      by simpa only [Value.toBC] using hs.toCompat hD hw.1⟩
  case activatedResLoanLeft =>
    intro Α Λ S₀ v v' l α β p c f hv hf hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    have hr := hw.1
    simp only [BC.Value.WellFormed] at hr
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simpa only [Value.toBC, ht, BC.Value.shape] using (hr.1.symm.trans hr.2.1).toShape
  case activatedResBorrowLeft =>
    intro Α Λ S₀ v v' b α β p f hv hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.resBorrow rfl (.refl ht.symm)⟩
  case activatedResLoanRight =>
    intro Α Λ S₀ v v' α β p c f hv hd hpc hcf ht hw
    subst v'
    have hf : f.WellFormed D Δ.toBC := by
      simpa only [BC.Value.WellFormed] using (ht.wellFormed_iff hD).mp hw.toBC
    have hc := (BC.Compat.wellFormed_iff hD hcf).mpr hf
    have hp := (BC.Compat.wellFormed_iff hD hpc).mpr hc
    have hr : (BC.Value.resLoan α p c β f).WellFormed D Δ.toBC := by
      simp only [BC.Value.WellFormed]
      exact ⟨hpc, hpc.trans hcf, hp, hc, hf⟩
    have hn : (Value.activatedResLoan α p c β f v).WeakWellFormed D Δ :=
      ⟨hr, hw, ht.toCompat hD hw.toBC⟩
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    exact ht.toShape.trans (by simpa only [Value.toBC, BC.Value.shape] using hcf.toShape.symm)
  case activatedResBorrowRight =>
    intro Α Λ S₀ v v' α β p f hv hd ht hw
    subst v'
    have hr := (ht.wellFormed_iff hD).mp hw.toBC
    simp only [BC.Value.WellFormed] at hr
    have hn : (Value.activatedResBorrow α p β f v).WeakWellFormed D Δ :=
      ⟨by simp only [BC.Value.WellFormed]; exact ⟨hr.1.symm, hr.2.2, hr.2.1⟩,
        hw, ht.toCompat hD hw.toBC⟩
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using ht.toShape
  case virtualMutLoan =>
    intro Α Λ S₀ v v' inner inner' α₀ α β f ts ts' hv hv' ha hpre hi hs ht hf ih ihf hw
    subst v; subst v'
    obtain ⟨hc, hcc⟩ := ih hw.1
    have hts := sequence_weak hD hs hw.2.2.1
    have hn : (Value.virtualMutLoan α₀ β inner' f ts').WeakWellFormed D Δ :=
      ⟨hc, ht.toCompat hD hc.toBC, hw.2.2.1, hts⟩
    have he := (weak_latestFuture hw.2.2.1 hw.2.2.2).2.symm.trans
      (weak_latestFuture hw.2.2.1 hts).2
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using he.toShape
  case fakeMutLoan =>
    intro Α Λ S₀ v v' inner inner' α β hv hv' ha hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShape hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan β inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case virtualMutLoanDeadLeft =>
    intro Α Λ S₀ v v' inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih hw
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
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simp only [Value.toBC, BC.Value.shape, he]
  case fakeMutLoanDeadLeft =>
    intro Α Λ S₀ v v' inner α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoan =>
    intro Α Λ S₀ v v' inner inner' vis vis' ℓ α β hv hv' ha hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShape hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis' ℓ β inner') hn)
      (shrLoan_shape.trans (hc.toShape.trans shrLoan_shape.symm))⟩
  case shrLoanDeadLeft =>
    intro Α Λ S₀ v v' inner vis ℓ α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC (shrLoan_shape.trans hc.toShape)⟩
  case box =>
    intro Α Λ S₀ v v' inner inner' hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.box rfl rfl hc⟩
  case tuple =>
    intro Α Λ S₀ v v' vs vs' hv hv' hlen hs ih hw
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
    intro Α Λ S₀ v v' T n cons cons' as? as'? ts ts' vs vs'
      hv hv' hshape hshape' hlenτ hargs hboth hlen hfields htyped ih hw
    subst v; subst v'
    have hsrc := hw
    obtain ⟨⟨Td, hd, hshape₀, hα, ht, hn, hf⟩, hvs, hargsWf⟩ := hw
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
      exact (BC.Compat.wellFormed_iff hD (hargs i (by omega))).mp
        (hargsWf _ (List.getElem_mem (by omega)))
    have hheader : (BC.Value.adt T (as?.getD (List.replicate Td.lifetimes.length none)) ts).WellFormed D Δ.toBC :=
      BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨Td, hd, (hchoose as? hα).symm, ht.symm⟩, hargsWf⟩
    have hheader' : (BC.Value.adt T (as'?.getD (List.replicate Td.lifetimes.length none)) ts').WellFormed D Δ.toBC :=
      BC.Value.WellFormed.adt_iff.mpr
        ⟨⟨Td, hd, (hchoose as'? hα').symm, (hlenτ.symm.trans ht).symm⟩, hargsWf'⟩
    have hshapes : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
      apply List.ext_getElem
      · simpa using hlenτ
      · intro i hi hi'
        simpa only [List.getElem_map] using (hargs i (by simpa using hi)).toShape
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    have hn' : (Value.adt T n cons' as'? ts' vs').WeakWellFormed D Δ := by
      refine ⟨⟨Td, hd, hshape', hα', hlenτ.symm.trans ht, hn, ?_⟩, ?_, hargsWf'⟩
      · dsimp only
        intro fields he
        subst fields
        obtain ⟨hlenf, hfc⟩ := hf _ rfl
        have hlens : (Td.fieldTypes n (as?.getD (List.replicate Td.lifetimes.length none)) ts).length =
            (Td.fieldTypes n (as'?.getD (List.replicate Td.lifetimes.length none)) ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n (as?.getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
        have hc := BC.TypeDecl.fieldTypes_compat hD hd hheader hheader' hshapes i hif' hif
        exact (hchildren i hiv).2.symm.trans ((hfc i hiv hif').trans hc)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShape hsrc.toBC hn'.toBC ?_⟩
    rw [adt_shape, adt_shape]
    exact congrArg (BC.Shape.adt T) hshapes
  case bot =>
    intro Α Λ S₀ v v' inner inner' τ hv hv' hi hf hc ih ihf hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw
    exact ⟨⟨hc, hn, (BC.Compat.wellFormed_iff hD hc).mp hn.toBC⟩,
      by simpa only [Value.toBC] using hcomp.trans (hc.trans (BC.Compat.bot rfl (.refl rfl)).symm)⟩
  case botBotEmpty =>
    intro Α Λ S₀ v v' τ τ' hv hv' hc hw
    subst v; subst v'
    exact ⟨(BC.Compat.wellFormed_iff hD hc).mp hw,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case botBotValue =>
    intro Α Λ S₀ v v' inner inner' τ τ' hv hv' hc hi hf ht ih ihf hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw.2.1
    exact ⟨⟨ht, hn, (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case mutBorrowDeadRight =>
    intro Α Λ S₀ v v' α p c hv hd hf hpc hc ihf hw
    subst v'
    have ht := (BC.Compat.wellFormed_iff hD hc).mp hw.toBC
    simp only [BC.Value.WellFormed] at ht
    exact ⟨⟨hpc, hc, hw, ht.2.1, ht.2.2⟩, by simpa only [Value.toBC, CompatType] using hc⟩
  case shrBorrowDeadRight =>
    intro Α Λ S₀ v v' α τ hv hd hf hc ihf hw
    subst v'
    have ht := (BC.Compat.wellFormed_iff hD hc).mp hw.toBC
    exact ⟨⟨hc, hw, by simpa only [BC.Value.WellFormed] using ht⟩,
      by simpa only [Value.toBC, CompatType] using hc⟩
  case virtualMutLoanRight =>
    intro Α Λ S₀ v v' inner inner' α f ts hv hv' hl hi hf ht hs ih ihf hw
    subst v; subst v'
    obtain ⟨hc, hcomp⟩ := ih hw
    have hbase := ht.toCompat hD hc.toBC
    have hwf := (ht.wellFormed_iff hD).mp hc.toBC
    have hts := sequence_weak hD hs hwf
    have hn : (Value.virtualMutLoan α α inner' f ts).WeakWellFormed D Δ := ⟨hc, hbase, hwf, hts⟩
    refine ⟨hn, BC.Compat.ofShape hw.toBC hn.toBC ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using
      (hcomp.trans (hbase.trans (weak_latestFuture hwf hts).2)).toShape
  case fakeMutLoanRight =>
    intro Α Λ S₀ v v' inner inner' α hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShape hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan α inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  case shrLoanRight =>
    intro Α Λ S₀ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShape hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis ℓ α inner') hn)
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
