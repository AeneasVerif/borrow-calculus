module

public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.VariantsWeak
public import BorrowCheck.LLBCA.Proofs.Typing.VariantsTransport
public import BorrowCheck.BC.Proofs.CompatClosed

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The singleton set of variants of a constructor at its declared fields (at `∅` lifetimes)
    is well formed. -/
theorem _root_.BorrowCheck.BC.Ty.WellFormed.variants_singleton_decl {D : BC.DeclCtx}
    {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat} {τs : List BC.Ty}
    {V : List (Option (List BC.Ty))} (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d)
    (hlenτ : T_d.typeVars.length = τs.length) (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hlenV : T_d.constructors.length = V.length) (hnone : ∀ m, BC.Variants.lookup V m = none)
    (hn : n < T_d.constructors.length) :
    (BC.Ty.variants T τs (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs)))).WellFormed
      D Δ := by
  have hnV : n < V.length := hlenV ▸ hn
  have hm : ∀ m υs,
      BC.Variants.lookup (V.set n (some (T_d.fieldTypes n T_d.emptyLftArgs τs))) m = some υs →
        m = n ∧ υs = T_d.fieldTypes n T_d.emptyLftArgs τs := by
    intro m υs h
    by_cases hmn : m = n
    · subst hmn
      rw [BC.Variants.lookup_set_self hnV] at h
      exact ⟨rfl, (Option.some.inj h).symm⟩
    · rw [BC.Variants.lookup_set_ne hmn, hnone m] at h
      cases h
  refine .variants rfl (fun j hj => hargs _ (List.getElem_mem hj)) hd hlenτ
    (by rw [List.length_set]; exact hlenV) rfl ?_ ?_ ?_
  · intro m υs h
    obtain ⟨rfl, rfl⟩ := hm m υs h
    exact (BC.TypeDecl.length_fieldTypes _ _ _ _).symm
  · intro m υs h k hk hk'
    obtain ⟨rfl, rfl⟩ := hm m υs h
    rw [BC.TypeDecl.getElem_fieldTypes hk hk']
    exact .refl
  · intro m υs h k hk
    obtain ⟨rfl, rfl⟩ := hm m υs h
    exact BC.TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenτ hargs k hk


@[simp] theorem Value.resBorrow_toBC_shape (res : Bool) (ℓ : LoanId)
    (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty) :
    (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.shape =
      .mutBorrow τ_f.shape (latestFuture τ_p τs).shape := by
  cases res with
  | false => simp only [Value.toBC, BC.Ty.shape]
  | true => simp only [Value.toBC, BC.Ty.shape]

private theorem sequence_weak {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {τ : BC.Ty} {ts : List BC.Ty}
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
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Ty} {ts : List BC.Ty}
    (h : (Value.mutLoan vis ℓ α₀ α τ ts).WeakWellFormed D Δ) :
    (Value.mutLoan vis ℓ α₀ α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFutureWF h.1 h.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Ty.shape] using he

private theorem cyclicMutLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Ty} {ts : List BC.Ty}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ ts).WeakWellFormed D Δ) :
    (Value.cyclicMutLoan vis ℓ Α_c α τ ts).toBC.shape = τ.shape := by
  have he := (weak_latestFutureWF h.1 h.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Ty.shape] using he

private theorem resLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (h : (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).WeakWellFormed D Δ) :
    (Value.resLoan res ℓ α₀ α p c vis β₀ β f ts).toBC.shape = p.shape := by
  cases res with
  | false =>
      have he := (weak_latestFutureWF h.2.2.2.2.1 h.2.2.2.2.2).2.toShape.symm
      cases vis with
      | false => simpa only [Value.toBC] using he.trans h.2.2.1.toShape.symm
      | true => simpa only [Value.toBC, BC.Ty.shape] using he.trans h.2.2.1.toShape.symm
  | true => simpa only [Value.toBC, BC.Ty.shape] using h.2.1.toShape

private theorem cyclicResLoan_shape {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Ty}
    {ts : List BC.Ty} {c : Value}
    (h : (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts c).WeakWellFormed D Δ) :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts c).toBC.shape = f.shape := by
  have he := (weak_latestFutureWF h.2.1 h.2.2).2.toShape.symm
  cases vis with
  | false => simpa only [Value.toBC] using he
  | true => simpa only [Value.toBC, BC.Ty.shape] using he

private theorem shrLoan_shape {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value} :
    (Value.shrLoan vis ℓ α v).toBC.shape = v.toBC.shape := by
  cases vis with
  | false => simp only [Value.toBC]
  | true => simp only [Value.toBC, BC.Ty.shape]

private theorem bot_compat {D : BC.DeclCtx} {τ τ' : BC.Ty}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl)).symm

private theorem latest_get (f : BC.Ty) (ts : List BC.Ty) :
    (f :: ts)[ts.length] = latestFuture f ts := by
  induction ts generalizing f with
  | nil => rfl
  | cons t ts ih => simpa only [latestFuture, List.length_cons, List.getElem_cons_succ] using ih t

private theorem adt_shape {T : String} {n : Nat} {cons : Bool}
    {αs : Option AdtHeader} {ts : List BC.Ty} {vs : List Value} :
    (Value.adt T n cons αs ts vs ηs ζ φ).toBC.shape = .adt T (ts.map BC.Ty.shape) := by
  cases cons with
  | true => simp only [Value.toBC, BC.Ty.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨as, θ₀⟩ := hdr
          simp only [Value.toBC, BC.Ty.shape]

/-- Source annotation consistency is propagated together with compatibility,
    so a transitive derivation never applies shape reflection to an unchecked
    intermediate reserved view. -/
theorem Subtype.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC := by
  revert hw
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ v v' _ =>
      v.WeakWellFormed D Δ → v'.WeakWellFormed D Δ ∧ BC.Compat D v.toBC v'.toBC)
  case refl =>
    intro Α Λ v v' he hw
    subst v'
    exact ⟨hw, .refl⟩
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hw
    obtain ⟨hm, hc₀⟩ := ih₀ hw
    obtain ⟨hf, hc₁⟩ := ih₁ hm
    exact ⟨hf, hc₀.trans hc₁⟩
  case literalValue =>
    intros
    subst_vars
    simp only [Value.toBC, Literal.toBC]
    exact ⟨trivial, .literalValue rfl rfl⟩
  case fnPtr =>
    intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hτ' hs hw
    subst hv; subst hv'
    simp only [Value.toBC]
    obtain ⟨hτs, hτ, f_d, hf, ⟨n, κs, hc⟩, hlτ, hc₀, hw₀⟩ := hw
    have hc' := hs.wf_compat hD hτ
    exact ⟨⟨hτs, hs.wf_fwd hD hτ, f_d, hf, ⟨n, κs, hc.1, hc.2.trans hc'⟩, hlτ,
      hc₀.trans hc', hw₀⟩, hc'⟩
  case symbolicElim =>
    intros
    subst_vars
    simp only [Value.toBC]
    exact ⟨trivial, .symbolic rfl (.refl)⟩
  case symbolicSubtype =>
    intro Α Λ source target s vis l l' he he' h ih hw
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
          (BC.Compat.symbolic rfl (.refl)).symm⟩
  case ifThenElse =>
    intro Α Λ source target inner inner' s b τ_i_0 τ τ' hv hw' hr ht ih hw
    subst source; subst target
    obtain ⟨hinner, hchild⟩ := ih hw.1
    have hc := ht.wf_compat hD hw.2.1
    have hnew : (Value.ifThenElse s b inner' τ_i_0 τ').WeakWellFormed D Δ :=
      ⟨hinner, ht.wf_fwd hD hw.2.1,
        hchild.symm.trans (hw.2.2.1.trans hc), hw.2.2.2.1.trans hc, hw.2.2.2.2⟩
    refine ⟨hnew, BC.Compat.ofShapeRec hw.toBC hnew.toBC hw.toBC_closed hnew.toBC_closed ?_⟩
    cases b with
    | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.shape] using hc.toShape
    | true => simpa only [Value.toBC, ↓reduceIte, BC.Ty.shape] using hchild.toShape
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β p₀ p p' c c' hv hv' ha hp hi ih hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.1
    obtain ⟨hc', hcc⟩ := ih hw.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    exact ⟨⟨hcc.symm.trans (hw.1.trans hpc), hc', hwp, hpc.symm.trans hw.2.2.2.1, hw.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case cyclicMutBorrow =>
    intro Α Λ v v' ℓ Α_c α β p₀ p c₀ c p' c' inner hv hv' ha hp hc hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    have hcc := hc.wf_compat hD hw.2.2.2.2.1
    exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hw.2.1.trans hcc, hw.2.2.1,
      hwp, hc.wf_fwd hD hw.2.2.2.2.1, hpc.symm.trans hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1.trans hcc, hw.2.2.2.2.2.2.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case pinnedMutBorrow =>
    intro Α Λ v v' ℓ α₀ β_c β'_c p₀ p p' c c' inner hv hv' hβ hp hc hw
    subst v; subst v'
    have hwp := hp.wf_bwd hD hw.2.2.2.1
    have hpc := (hp.wf_compat hD hwp).symm
    have hcc := hc.wf_compat hD hw.2.2.2.2.1
    exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hw.2.1.trans hcc, hw.2.2.1,
      hwp, hc.wf_fwd hD hw.2.2.2.2.1, hpc.symm.trans hw.2.2.2.2.2.1, hw.2.2.2.2.2.2⟩,
      by simp only [Value.toBC]; exact BC.Compat.mutBorrow rfl rfl hpc hcc⟩
  case deadMutBorrow =>
    intro Α Λ v v' α β p₀ p p' c₀ c c' v? hv hv' ha hp hc hw
    subst v; subst v'
    cases v? with
    | none =>
        have hwp := hp.wf_bwd hD hw.2.1
        have hpc := (hp.wf_compat hD hwp).symm
        have hcc := hc.wf_compat hD hw.2.2.1
        exact ⟨⟨hpc.symm.trans (hw.1.trans hcc), hwp,
          hc.wf_fwd hD hw.2.2.1, hpc.symm.trans hw.2.2.2.1, hw.2.2.2.2.1,
          hw.2.2.2.2.2.1.trans hcc, hw.2.2.2.2.2.2⟩,
          by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hpc hcc⟩
    | some w =>
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hct, hww⟩ := hw
        have hwp := hp.wf_bwd hD h₂
        have hpc := (hp.wf_compat hD hwp).symm
        have hcc := hc.wf_compat hD h₃
        have hb : BC.Compat D (BC.Ty.mutBorrow α p c) (BC.Ty.mutBorrow β p' c') :=
          BC.Compat.mutBorrow rfl rfl hpc hcc
        exact ⟨⟨hpc.symm.trans (h₁.trans hcc), hwp,
          hc.wf_fwd hD h₃, hpc.symm.trans h₄, h₅,
          h₆.trans hcc, h₇, hct.trans hb, hww⟩,
          by simpa only [Value.toBC] using hb⟩
  case deadMutBorrowValue =>
    intro Α Λ v v' inner inner' α β p₀ p p' c₀ c c' hv hv' ha hp hc hi hf ht ih hw
    subst v; subst v'
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, hct, hww⟩ := hw
    obtain ⟨hn, -⟩ := ih hww
    have hwp := hp.wf_bwd hD h₂
    have hpc := (hp.wf_compat hD hwp).symm
    have hcc := hc.wf_compat hD h₃
    have hb : BC.Compat D (BC.Ty.mutBorrow α p c) (BC.Ty.mutBorrow β p' c') :=
      BC.Compat.mutBorrow rfl rfl hpc hcc
    exact ⟨⟨hpc.symm.trans (h₁.trans hcc), hwp,
      hc.wf_fwd hD h₃, hpc.symm.trans h₄, h₅,
      h₆.trans hcc, h₇, ht, hn⟩,
      by simpa only [Value.toBC] using hb⟩
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' ha hs hw
    subst v; subst v'
    have hc := hs.wf_compat hD hw.2.2
    exact ⟨⟨hw.1.trans hc, hw.2.1, hs.wf_fwd hD hw.2.2⟩,
      by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' v? hv hv' ha hs hw
    subst v; subst v'
    cases v? with
    | none =>
        have hc := hs.wf_compat hD hw.1
        exact ⟨⟨hs.wf_fwd hD hw.1, hw.2.1.trans hc, hw.2.2⟩,
          by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
    | some w =>
        obtain ⟨h₁, h₂, h₃, hct, hww⟩ := hw
        have hc := hs.wf_compat hD h₁
        have hb : BC.Compat D (BC.Ty.shrBorrow α τ) (BC.Ty.shrBorrow β τ') :=
          BC.Compat.shrBorrow rfl rfl hc
        exact ⟨⟨hs.wf_fwd hD h₁, h₂.trans hc, h₃, hct.trans hb, hww⟩,
          by simpa only [Value.toBC] using hb⟩
  case deadShrBorrowValue =>
    intro Α Λ v v' inner inner' α β τ₀ τ τ' hv hv' ha hs hi hf ht ih hw
    subst v; subst v'
    obtain ⟨h₁, h₂, h₃, hct, hww⟩ := hw
    obtain ⟨hn, -⟩ := ih hww
    have hc := hs.wf_compat hD h₁
    exact ⟨⟨hs.wf_fwd hD h₁, h₂.trans hc, h₃, ht, hn⟩,
      by simpa only [Value.toBC] using BC.Compat.shrBorrow rfl rfl hc⟩
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.mutLoan vis' ℓ α₀ β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((mutLoan_shape hw).trans (mutLoan_shape hn).symm)⟩
  case cyclicMutLoan =>
    intro Α Λ v v' vis vis' ℓ Α_c α β f ts ts' hv hv' ha hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicMutLoan vis' ℓ Α_c β f ts').WeakWellFormed D Δ :=
      ⟨hw.1, sequence_weak hD hs hw.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((cyclicMutLoan_shape hw).trans (cyclicMutLoan_shape hn).symm)⟩
  case resLoan =>
    intro Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hs hd hforget ht hvis ih hw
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
    intro Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hs hf hres hw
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
    intro Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hs hd hw
    subst v; subst v'
    have hn : (Value.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' c).WeakWellFormed D Δ :=
      ⟨hw.1, hw.2.1, sequence_weak hD hs hw.2.1⟩
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      ((cyclicResLoan_shape hw).trans (cyclicResLoan_shape hn).symm)⟩
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hs hw
    subst v; subst v'
    have hwf := hf.wf_bwd hD hw.2.1
    have hfc := (hf.wf_compat hD hwf).symm
    have hts := sequence_weak hD hs hw.2.2.2.2.1
    have hc := (weak_latestFutureWF hw.2.2.2.2.1 hw.2.2.2.2.2).2.symm.trans
      (weak_latestFutureWF hw.2.2.2.2.1 hts).2
    exact ⟨⟨hfc.symm.trans hw.1, hwf, hfc.symm.trans hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hts⟩,
      by simpa only [Value.toBC] using BC.Compat.mutBorrow rfl rfl hfc hc⟩
  case activatedResLoan =>
    intro Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hs hd hi ht ih hw
    subst v; subst v'
    obtain ⟨hl, hc⟩ := ih hw.2.1
    exact ⟨⟨hs.wf_fwd hD hw.1, hl, ht.wf_compat hD hl.toBCWF⟩,
      by simpa only [Value.toBC] using hs.wf_compat hD hw.1⟩
  case activatedResBorrow =>
    intro Α Λ v v' b b' α α' β β' p p' f f' hv hv' hs hi ht ih hw
    subst v; subst v'
    obtain ⟨hb, hc⟩ := ih hw.2.1
    exact ⟨⟨hs.wf_fwd hD hw.1, hb, ht.wf_compat hD hb.toBCWF⟩,
      by simpa only [Value.toBC] using hs.wf_compat hD hw.1⟩
  case activatedResLoanLeft =>
    intro Α Λ v v' l α β p c f hv hf hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    have hr := hw.1
    rw [BC.Ty.WellFormed.resLoan_iff] at hr
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, ht, BC.Ty.shape] using (hr.1.symm.trans hr.2.1).toShape
  case activatedResBorrowLeft =>
    intro Α Λ v v' b α β p f hv hd hi ht ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw.2.1
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.resBorrow rfl (.reflOld ht.symm)⟩
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv hd hpc hcf ht hw
    subst v'
    have hf : f.WellFormed D Δ.toBC :=
      (BC.Ty.WellFormed.mutLoan_iff.mp (ht.wf_fwd hD hw.toBCWF)).1
    have hc := hcf.wf_bwd hD hf
    have hp := hpc.wf_bwd hD hc
    have hr : (BC.Ty.resLoan α p c β f).WellFormed D Δ.toBC :=
      .resLoan rfl hpc (hpc.trans hcf) hp hc hf
    have hn : (Value.activatedResLoan α p c β f v).WeakWellFormed D Δ :=
      ⟨hr, hw, ht.wf_compat hD hw.toBCWF⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    exact ht.toShape.trans (by simpa only [Value.toBC, BC.Ty.shape] using hcf.toShape.symm)
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv ht hw
    subst v'
    have hr := ht.wf_fwd hD hw.toBCWF
    rw [BC.Ty.WellFormed.mutBorrow_iff] at hr
    have hn : (Value.activatedResBorrow α p β f v).WeakWellFormed D Δ :=
      ⟨.resBorrow rfl hr.1.symm hr.2.2.1 hr.2.1,
        hw, ht.wf_compat hD hw.toBCWF⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using ht.toShape
  case virtualMutLoan =>
    intro Α Λ v v' inner inner' α₀ α β f ts ts' hv hv' ha hpre hi hs ht hf ih hw
    subst v; subst v'
    obtain ⟨hc, hcc⟩ := ih hw.1
    have hts := sequence_weak hD hs hw.2.2.1
    have hn : (Value.virtualMutLoan α₀ β inner' f ts').WeakWellFormed D Δ :=
      ⟨hc, ht.wf_compat hD hc.toBCWF, hw.2.2.1, hts⟩
    have he := (weak_latestFutureWF hw.2.2.1 hw.2.2.2).2.symm.trans
      (weak_latestFutureWF hw.2.2.1 hts).2
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using he.toShape
  case fakeMutLoan =>
    intro Α Λ v v' inner inner' α β hv hv' ha hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan β inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' inner α₀ α f ts vs hv hd hlen hfirst hlast hs ht ih hw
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
    simp only [Value.toBC, BC.Ty.shape, he]
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' inner α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  case shrLoan =>
    intro Α Λ v v' inner inner' vis vis' ℓ α β hv hv' ha hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis' ℓ β inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis' ℓ β inner') hn)
      (shrLoan_shape.trans (hc.toShape.trans shrLoan_shape.symm))⟩
  case shrLoanDeadLeft =>
    intro Α Λ v v' inner vis ℓ α hv hd hi ih hw
    subst v
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed
      (shrLoan_shape.trans hc.toShape)⟩
  case box =>
    intro Α Λ v v' inner inner' hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, by simpa only [Value.toBC] using BC.Compat.box rfl rfl hc⟩
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hs ih hw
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
    intro Α Λ v v' T n cons cons' as? as'? ts ts' vs vs' ηs ζ ζ' φ φ'
      hv hv' hshape hshape' hlenτ hargs hboth hη hφ hζ hex hlen hfields htyped ih hw
    subst v; subst v'
    have hsrc := hw
    obtain ⟨⟨Td, hd, hshape₀, hα, ht, hn, -, hf⟩, hvs, hargsWf⟩ := hw
    have hargsWf' : ∀ t ∈ ts', t.WellFormed D Δ.toBC := by
      intro t hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact (hargs i (by omega)).wf_fwd hD (hargsWf _ (List.getElem_mem (by omega)))
    have hα' : ∀ as θ, as'? = some (as, θ) → as.length = Td.lifetimes.length ∧
        (∃ (αs₀ : List (Option Lifetime)) (τs₀ : List BC.Ty),
          θ = .adt T (αs₀.map BC.LftVar.ofOpt) τs₀ ∧
          αs₀.length = Td.lifetimes.length ∧ τs₀.length = Td.typeVars.length) ∧
        θ.WellFormed D Δ.toBC ∧ BC.Compat D θ (.adt T (as.map BC.LftVar.ofOpt) ts') := by
      intro as θ he
      have hc : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [hshape'.mp rfl] at he
      obtain ⟨Td', as', θ', he', hfold, hd', hlenA, hn', ht'⟩ := htyped hc
      have hae : (as, θ) = (as', θ') := Option.some.inj (he.symm.trans he')
      simp only [Prod.mk.injEq] at hae
      obtain ⟨rfl, rfl⟩ := hae
      obtain rfl := hd.unique hd'
      cases hcs : cons with
      | true =>
          rw [hfold hcs]
          exact ⟨hlenA, ⟨as, ts', rfl, hlenA, hlenτ.symm.trans ht⟩,
            adtHeader_wellFormed hd hlenA (hlenτ.symm.trans ht) hargsWf', .reflOld rfl⟩
      | false =>
          cases hs : as? with
          | none => simp [hshape₀.mpr hs] at hcs
          | some p =>
              obtain ⟨a₀, t₀⟩ := p
              obtain ⟨rfl, hsub⟩ := hboth a₀ t₀ as θ hs he
              obtain ⟨hl₀, hsh, hwθ, hcθ⟩ := hα a₀ θ hs
              have hc := hsub.toCompat hD
                (by rw [coeLft_eq_map]; exact adtHeader_wellFormed hd hl₀ ht hargsWf)
              rw [coeLft_eq_map, coeLft_eq_map] at hc
              exact ⟨hlenA, hsh, hwθ, hcθ.trans hc⟩
    have hchoose : ∀ as? : Option AdtHeader,
        (∀ as θ, as? = some (as, θ) → as.length = Td.lifetimes.length) →
        ((as?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length = Td.lifetimes.length := by
      intro as? ha
      cases as? with
      | none => simp
      | some p =>
          obtain ⟨as, θ⟩ := p
          exact ha as θ rfl
    have hheader : (BC.Ty.adt T (((as?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map
        BC.LftVar.ofOpt) ts).WellFormedL D Δ.toBC :=
      BC.Ty.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using (hchoose as? (fun a t h => (hα a t h).1)).symm, ht.symm⟩,
          fun t h => (hargsWf t h).toL⟩
    have hheader' : (BC.Ty.adt T (((as'?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map
        BC.LftVar.ofOpt) ts').WellFormedL D Δ.toBC :=
      BC.Ty.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using (hchoose as'? (fun a t h => (hα' a t h).1)).symm,
          (hlenτ.symm.trans ht).symm⟩,
          fun t h => (hargsWf' t h).toL⟩
    have hshapes : ts.map BC.Ty.shape = ts'.map BC.Ty.shape := by
      apply List.ext_getElem
      · simpa using hlenτ
      · intro i hi hi'
        simpa only [List.getElem_map] using (hargs i (by simpa using hi)).toShape
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    have hn' : (Value.adt T n cons' as'? ts' vs' ηs ζ' φ').WeakWellFormed D Δ := by
      refine ⟨⟨Td, hd, hshape', hα', hlenτ.symm.trans ht, hn, ?_, ?_⟩, ?_,
        hargsWf'⟩
      · intro hc'
        have hη' : ηs = [] := by
          by_contra hne
          exact Bool.false_ne_true ((hη hne).2.symm.trans hc')
        exact ⟨hη', by simp [hζ, hc'], by simp [hφ, hc']⟩
      · dsimp only
        intro fields he
        subst fields
        obtain ⟨hlenf, hfc⟩ := hf _ rfl
        have hlens : (Td.fieldTypes n ((as?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length =
            (Td.fieldTypes n ((as'?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n ((as?.map Prod.fst).getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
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
  case variants =>
    intro Α Λ source target T T_d n τs τs' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀
      hnone' hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hs ih hw
    subst source; subst target
    have hsrc := hw
    obtain ⟨hnone, ⟨Td, hd, hn, hV, hf⟩, hvs⟩ := hw
    obtain rfl : T_d = Td := hT₀.unique hd
    subst hσ₀
    have hV' := BC.Ty.WellFormed.variants_subtype_retarget hD hV hT₀ hn hnone hlenτ₀ hτs₀ hVV₀
      hlenμ₀ hμ₀ hlnew₀ hcnew₀
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    obtain ⟨hh, hcl⟩ := hV.variants_header hd
    obtain ⟨hh', hcl'⟩ := hV'.variants_header hd
    have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      refine List.ext_getElem (by simp [hlenτ₀]) fun i hi hi' => ?_
      simp only [List.getElem_map]
      exact (hτs₀ i (by simpa using hi)).toShape
    have hn' : (Value.variants T n τs' vs' V').WeakWellFormed D Δ := by
      refine ⟨hnone', ⟨T_d, hd, hn, hV', fun τf he => ?_⟩, ?_⟩
      · subst τf
        exact Values.fields_retarget hD hd hh hh' hshapes hcl hcl' (hf _ rfl) hlen
          (fun i hi _ => (hchildren i hi).2)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
    rw [Value.variants_toBC_shape, Value.variants_toBC_shape]
    exact congrArg (BC.Shape.adt T) hshapes
  case consVariants =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hnone hlen hs ih hw
    subst source; subst target
    have hsrc := hw
    obtain ⟨⟨Td, hd, -, -, ht, -, -, hf⟩, hvs, hargsWf⟩ := hw
    obtain rfl := hd.unique hT
    simp only [Option.map_none, Option.getD_none] at hf
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    have hVwf :=
      BC.Ty.WellFormed.variants_singleton_decl hD hd ht.symm hargsWf hV.symm hnone hn
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hn' : (Value.variants T n τs vs' V).WeakWellFormed D Δ := by
      refine ⟨hnone n, ⟨Td, hd, hn, hVwf, fun τf he => ?_⟩, ?_⟩
      · subst τf
        exact Values.fields_retarget hD hd hh hh rfl hcl hcl (hf _ rfl) hlen
          (fun i hi _ => (hchildren i hi).2)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
    rw [adt_shape, Value.variants_toBC_shape]
  case variantsCons =>
    intro Α Λ source target T T_d n τs vs vs' V hv hv' hT hn hV hlen hs ih hw
    subst source; subst target
    have hsrc := hw
    obtain ⟨-, ⟨Td, hd, hn₀, hVwf, hf⟩, hvs⟩ := hw
    obtain rfl := hd.unique hT
    obtain ⟨-, ⟨Td', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    obtain rfl := hd.unique hd'
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hn' : (Value.adt T n true none τs vs' [] none false).WeakWellFormed D Δ := by
      refine ⟨⟨Td, hd, by simp, (fun _ _ h => nomatch h), hτlen.symm, hn,
        fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩, ?_, fun t ht => hVwf.variants_inv.1 t ht⟩
      · simp only [Option.map_none, Option.getD_none]
        intro τf he
        subst τf
        exact Values.fields_retarget hD hd hh hh rfl hcl hcl (hf _ rfl) hlen
          (fun i hi _ => (hchildren i hi).2)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
    rw [adt_shape, Value.variants_toBC_shape]
  case variantsAdt =>
    intro Α Λ source target T T_d n τs τs' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hs hT hα
      hn hex hσ htyped ih hw
    subst source; subst target
    have hsrc := hw
    obtain ⟨-, ⟨Td, hd, hn₀, hVwf, hf⟩, hvs⟩ := hw
    obtain rfl := hd.unique hT
    obtain ⟨-, ⟨Td', hd', hτlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
    obtain rfl := hd.unique hd'
    have hchildren : ∀ i (hi : i < vs.length),
        vs'[i].WeakWellFormed D Δ ∧ BC.Compat D vs[i].toBC vs'[i].toBC :=
      fun i hi => ih i hi (hvs.get (List.getElem?_eq_getElem hi))
    obtain ⟨hh, hcl⟩ := hVwf.variants_header hd
    have hargsWf' : ∀ t ∈ τs', t.WellFormed D Δ.toBC := by
      intro t hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact (hcompat i (by omega)).wf_fwd hD (hVwf.variants_inv.1 _ (List.getElem_mem (by omega)))
    have hh' : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').WellFormedL D Δ.toBC :=
      BC.Ty.WellFormedL.adt_iff.mpr
        ⟨⟨Td, hd, by simpa using hα.symm, by omega⟩, fun t h => (hargsWf' t h).toL⟩
    have hshapes : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      apply List.ext_getElem
      · simpa using hlenτ
      · intro i hi hi'
        simpa only [List.getElem_map] using (hcompat i (by simpa using hi)).toShape
    have hn' : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' vs' []
        none false).WeakWellFormed D Δ := by
      refine ⟨⟨Td, hd, by simp, fun as θ₀ he => ?_, by omega, hn, (fun h => nomatch h), ?_⟩, ?_,
        hargsWf'⟩
      · cases he
        exact ⟨hα, ⟨αs', τs', rfl, hα, by omega⟩,
          BC.Ty.WellFormed.adt_iff.mpr ⟨⟨Td, hd, by simpa using hα.symm, by omega⟩, hargsWf',
            fun a ha => by
              obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
              cases b with
              | none => trivial
              | some _ => trivial⟩, .refl⟩
      · simp only [Option.map_some, Option.getD_some]
        intro τf he
        subst τf
        exact Values.fields_retarget hD hd hh hh' hshapes hcl
          (fun t h => (hargsWf' t h).closed) (hf _ rfl) hlen
          (fun i hi _ => (hchildren i hi).2)
      · apply Values.WeakWellFormed.of_mem
        intro w hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (hchildren i (by omega)).1
    refine ⟨hn', BC.Compat.ofShapeRec hsrc.toBC hn'.toBC hsrc.toBC_closed hn'.toBC_closed ?_⟩
    rw [adt_shape, Value.variants_toBC_shape]
    exact congrArg (BC.Shape.adt T) hshapes
  case bot =>
    intro Α Λ v v' inner inner' τ hv hv' hi hf hc ih hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw
    exact ⟨⟨hc, hn, hc.wf_fwd hD hn.toBCWF⟩,
      by simpa only [Value.toBC] using hcomp.trans (hc.trans (BC.Compat.bot rfl (.refl)).symm)⟩
  case mutBorrowDeadRight =>
    intro Α Λ v v' inner' α p c hv' hd hi hf hpc hct ih hw
    subst v'
    obtain ⟨hn, hcomp⟩ := ih hw
    have hwb := BC.Ty.WellFormed.mutBorrow_iff.mp (hct.wf_fwd hD hn.toBCWF)
    exact ⟨⟨hpc, hwb.2.1, hwb.2.2.1, .refl, hwb.2.1, .refl, hwb.2.2.1, hct, hn⟩,
      by simpa only [Value.toBC] using hcomp.trans hct⟩
  case shrBorrowDeadRight =>
    intro Α Λ v v' inner' α τ hv' hd hi hf hct ih hw
    subst v'
    obtain ⟨hn, hcomp⟩ := ih hw
    have hwb := BC.Ty.WellFormed.shrBorrow_iff.mp (hct.wf_fwd hD hn.toBCWF)
    exact ⟨⟨hwb.1, .refl, hwb.1, hct, hn⟩,
      by simpa only [Value.toBC] using hcomp.trans hct⟩
  case botBotEmpty =>
    intro Α Λ v v' τ τ' hv hv' hc hw
    subst v; subst v'
    exact ⟨hc.wf_fwd hD hw,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case botBotValue =>
    intro Α Λ v v' inner inner' τ τ' hv hv' hc hi hf ht ih hw
    subst v; subst v'
    obtain ⟨hn, hcomp⟩ := ih hw.2.1
    exact ⟨⟨ht, hn, hc.wf_fwd hD hw.2.2⟩,
      by simpa only [Value.toBC] using bot_compat hc⟩
  case virtualMutLoanRight =>
    intro Α Λ v v' inner inner' α f ts hv hv' hl hi hf ht hs ih hw
    subst v; subst v'
    obtain ⟨hc, hcomp⟩ := ih hw
    have hbase := ht.wf_compat hD hc.toBCWF
    have hwf := ht.wf_fwd hD hc.toBCWF
    have hts := sequence_weak hD hs hwf
    have hn : (Value.virtualMutLoan α α inner' f ts).WeakWellFormed D Δ := ⟨hc, hbase, hwf, hts⟩
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC hn.toBC hw.toBC_closed hn.toBC_closed ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using
      (hcomp.trans (hbase.trans (weak_latestFutureWF hwf hts).2)).toShape
  case fakeMutLoanRight =>
    intro Α Λ v v' inner inner' α hv hv' hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    refine ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .fakeMutLoan α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .fakeMutLoan α inner') hn) ?_⟩
    simpa only [Value.toBC, BC.Ty.shape] using hc.toShape
  case shrLoanRight =>
    intro Α Λ v v' inner inner' vis ℓ α hv hv' hfresh hfreshv hh hi ih hw
    subst v; subst v'
    obtain ⟨hn, hc⟩ := ih hw
    exact ⟨hn, BC.Compat.ofShapeRec hw.toBC
      (Value.WeakWellFormed.toBC (v := .shrLoan vis ℓ α inner') hn) hw.toBC_closed
      (Value.WeakWellFormed.toBC_closed (v := .shrLoan vis ℓ α inner') hn)
      (hc.toShape.trans shrLoan_shape.symm)⟩

end BorrowCheck.LLBCA

end
