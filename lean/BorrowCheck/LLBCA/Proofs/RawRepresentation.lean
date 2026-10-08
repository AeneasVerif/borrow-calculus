module

public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EqModCompList.forall₂ {D : BC.DeclCtx} {vs ws : List Value}
    (h : EqModCompList D vs ws) : List.Forall₂ (EqModComp D) vs ws := by
  cases h with
  | nil hv hw => subst vs; subst ws; exact .nil
  | cons hv h hd hw => subst vs; subst ws; exact .cons h hd.forall₂
termination_by vs.length

theorem EqModCompOpt.optionRel {D : BC.DeclCtx} {v w : Option Value}
    (h : EqModCompOpt D v w) : Option.Rel (EqModComp D) v w := by
  cases h with
  | none hv hw => subst v; subst w; exact .none
  | some hv h hw => subst v; subst w; exact .some h

private theorem repr_loan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Value} (h : BC.Compat D τ τ') :
    BC.Compat D (.mutLoan α τ) (.mutLoan β τ') :=
  (BC.Compat.mutLoan rfl h).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm

private theorem repr_shrLoan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Value} (h : BC.Compat D τ τ') :
    BC.Compat D (.shrLoan α τ) (.shrLoan β τ') :=
  (BC.Compat.shrLoan rfl h).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm

private theorem repr_bot_compat {D : BC.DeclCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl rfl)).symm

private theorem repr_futures {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ τ' : BC.Value} {ts ts' : List BC.Value} (hD : D.WellFormed)
    (hc : BC.Compat D τ τ') (ht : ∀ t ∈ ts', BC.Compat D τ' t)
    (hw : τ.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormed D Δ.toBC ∧ BC.Compat D τ t) :
    (τ'.WellFormed D Δ.toBC ∧
      ∀ t ∈ ts', t.WellFormed D Δ.toBC ∧ BC.Compat D τ' t) ∧
      BC.Compat D (latestFuture τ ts) (latestFuture τ' ts') := by
  have hw' := (BC.Compat.wellFormed_iff hD hc).mp hw.1
  have hts : ∀ t ∈ ts', t.WellFormed D Δ.toBC ∧ BC.Compat D τ' t := by
    intro t hm
    exact ⟨(BC.Compat.wellFormed_iff hD (ht t hm)).mp hw', ht t hm⟩
  exact ⟨⟨hw', hts⟩, (weak_latestFuture hw.1 hw.2).2.symm.trans
    (hc.trans (weak_latestFuture hw' hts).2)⟩

private theorem repr_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))}
    {ts : List BC.Value} {vs : List Value}
    (hd : D.HasTypeDecl T Td)
    (hw : (Value.adt T n cons αs? ts vs).WeakWellFormed D Δ) :
    BC.Compat D (Value.adt T n cons αs? ts vs).toBC
      (.adt T (αs?.getD (List.replicate Td.lifetimes.length none)) ts) := by
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, hf⟩, hvs, hargs⟩ := hw
  obtain rfl := hd.unique hd'
  cases cons with
  | false =>
      cases αs? with
      | none => simp at hshape
      | some αs =>
          simp only [Value.toBC, Option.getD_some]
          exact .refl rfl
  | true =>
      have hnone := hshape.mp rfl
      subst αs?
      simp only [Option.getD_none] at hf ⊢
      obtain ⟨hlen, hf⟩ := hf _ rfl
      simp only [Value.toBC]
      refine .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl) hn rfl ?_ ?_
      · simpa only [List.length_map] using hlen
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map, CompatType] using hf i hi (by omega)

private theorem repr_literal_compat {D : BC.DeclCtx} {lit : BC.Literal.Val}
    {transparent transparent' : Bool} :
    BC.Compat D (.lit (Literal.toBC ⟨transparent, lit⟩))
      (.lit (Literal.toBC ⟨transparent', lit⟩)) := by
  cases transparent with
  | false =>
      cases transparent' with
      | false => exact .refl rfl
      | true => exact (BC.Compat.literalValue rfl rfl).symm
  | true =>
      cases transparent' with
      | false => exact .literalValue rfl rfl
      | true => exact .refl rfl

mutual

theorem EqModComp.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v w : Value} (h : EqModComp D v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    w.WeakWellFormed D Δ ∧ BC.Compat D v.toBC w.toBC := by
  cases h with
  | @lit v w q transparent transparent' lit hv hw' =>
      subst v; subst w
      have hc := repr_literal_compat (D := D) (transparent := transparent)
        (transparent' := transparent') (lit := lit)
      cases q with
      | none =>
          simp only [Value.toBC]
          exact ⟨trivial, hc⟩
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact ⟨trivial, hc⟩
          | true =>
              simp only [Value.toBC]
              exact ⟨trivial, (BC.Compat.symbolic rfl hc).trans
                (BC.Compat.symbolic rfl (.refl rfl)).symm⟩
  | @ifThenElse v w inner inner' s b τ τ' hv hw' hr hc =>
      subst v; subst w
      obtain ⟨hinner, hchild⟩ := hr.weak_compat hD hw.1
      have hnew : (Value.ifThenElse s b inner' τ').WeakWellFormed D Δ :=
        ⟨hinner, (BC.Compat.wellFormed_iff hD hc).mp hw.2.1,
          hchild.symm.trans (hw.2.2.trans hc)⟩
      refine ⟨hnew, BC.Compat.ofShape hw.toBC hnew.toBC ?_⟩
      cases b with
      | false => simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.shape] using hc.toShape
      | true => simpa only [Value.toBC, ↓reduceIte, BC.Value.shape] using hchild.toShape
  | var hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hv
      exact ⟨⟨τ, hl, ht, hcomp.symm.trans hc, hnew⟩, .refl rfl⟩
  | tuple hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      refine ⟨hnew, .tuple rfl rfl hcomp.length_eq ?_⟩
      intro i hi
      exact hcomp.get hi (by simpa only [← hcomp.length_eq] using hi)
  | box hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      exact ⟨hnew, .box rfl rfl hcomp⟩
  | mutLoan hv hc ht hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := repr_futures hD hc ht hw
      refine ⟨hnew, ?_⟩
      rename_i vis ℓ α₀ α tf tf' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat (α := some α) (β := some α) hcomp
  | mutBorrow hv hc hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.1
      exact ⟨⟨hcomp.symm.trans (hw.1.trans hc), hnew,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.1, hc.symm.trans hw.2.2.2.1, hw.2.2.2.2⟩,
        .mutBorrow rfl rfl hc hcomp⟩
  | @deadMutBorrow v w ov ow α tp tp' tc tc' hv hp hc hr hw' =>
      subst v; subst w
      have hcomp : BC.Compat D (.mutBorrow α tp tc) (.mutBorrow α tp' tc') :=
        .mutBorrow rfl rfl hp hc
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            (BC.Compat.wellFormed_iff hD hp).mp hw.2.1,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, hcomp⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.1
          exact ⟨⟨hp.symm.trans (hw.1.trans hc),
            hchild.symm.trans (hw.2.1.trans hcomp), hnew,
            (BC.Compat.wellFormed_iff hD hp).mp hw.2.2.2.1,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, hcomp⟩
  | cyclicMutLoan hv hc ht hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := repr_futures hD hc ht hw
      refine ⟨hnew, ?_⟩
      rename_i vis ℓ _ α tf tf' ts ts'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_loan_compat (α := α) (β := α) hcomp
  | cyclicMutBorrow hv hp hc hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.2.1
      exact ⟨⟨hp.symm.trans (hw.1.trans hc), hchild.symm.trans (hw.2.1.trans hc),
        hnew, (BC.Compat.wellFormed_iff hD hp).mp hw.2.2.2.1,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2.2.2⟩, .mutBorrow rfl rfl hp hc⟩
  | virtualMutLoan hv hr hc ht hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.1
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hc ht hw.2.2
      exact ⟨⟨hnew, hchild.symm.trans (hw.2.1.trans hc), hfuture⟩,
        repr_loan_compat hcomp⟩
  | resLoan hv hw' hp hf hs hr =>
      subst v; subst w
      rename_i v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ'_p τ_f τ'_f τs τs'
      have hbc := hw.toBC
      obtain ⟨hc, hcp, hpf, hwp, hwf, hts⟩ := hw
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hc
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hf hs ⟨hwf, hts⟩
      have hnew : (Value.resLoan res ℓ α₀ α τ'_p v'_c vis β₀ β τ'_f τs').WeakWellFormed D Δ :=
        ⟨hcurrent, hchild.symm.trans (hcp.trans hp), hp.symm.trans (hpf.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hwp, hfuture⟩
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      cases res with
      | false =>
          cases vis with
          | false => simpa only [Value.toBC] using hcomp.toShape
          | true => simpa only [Value.toBC, BC.Value.shape] using hcomp.toShape
      | true => simpa only [Value.toBC, BC.Value.shape] using hchild.toShape
  | resBorrow hv hw' hp hf hs =>
      subst v; subst w
      rename_i res_b ℓ α₀ α β₀ β τ_p τ'_p τ_f_0 τ_f τ'_f τs τs'
      have hbc := hw.toBC
      obtain ⟨hpf, hwp, hwf, hfpin, hwfpin, hts⟩ := hw
      obtain ⟨hcurrent, hcomp⟩ := repr_futures hD hp hs ⟨hwp, hts⟩
      have hnew : (Value.resBorrow res_b ℓ α₀ α τ'_p τs' β₀ β τ_f_0 τ'_f).WeakWellFormed D Δ :=
        ⟨hp.symm.trans (hpf.trans hf), hcurrent.1,
          (BC.Compat.wellFormed_iff hD hf).mp hwf, hf.symm.trans hfpin, hwfpin, hcurrent.2⟩
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      cases res_b with
      | false =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact congrArg₂ BC.Shape.mutBorrow hf.toShape hcomp.toShape
  | activatedResLoan hv hw' hp hc hf hr =>
      subst v; subst w
      rename_i v_l v'_l α β τ_p τ'_p τ_c τ'_c τ_f τ'_f
      have hbc := hw.toBC
      have hsrcBC := hw.1
      simp only [BC.Value.WellFormed] at hsrcBC
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.2.1
      have hnewBC : (BC.Value.resLoan α τ'_p τ'_c β τ'_f).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hp.symm.trans (hsrcBC.1.trans hc), hp.symm.trans (hsrcBC.2.1.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hsrcBC.2.2.1,
          (BC.Compat.wellFormed_iff hD hc).mp hsrcBC.2.2.2.1,
          (BC.Compat.wellFormed_iff hD hf).mp hsrcBC.2.2.2.2⟩
      have hnew : (Value.activatedResLoan α τ'_p τ'_c β τ'_f v'_l).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent, hchild.symm.trans (hw.2.2.trans (repr_loan_compat hf))⟩
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      simpa only [Value.toBC, BC.Value.shape] using hc.toShape
  | activatedResBorrow hv hw' hp hf hr =>
      subst v; subst w
      rename_i v_b v'_b α β τ_p τ'_p τ_f τ'_f
      have hbc := hw.toBC
      have hsrcBC := hw.1
      simp only [BC.Value.WellFormed] at hsrcBC
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.2.1
      have hnewBC : (BC.Value.resBorrow α τ'_p β τ'_f).WellFormed D Δ.toBC := by
        simp only [BC.Value.WellFormed]
        exact ⟨hp.symm.trans (hsrcBC.1.trans hf),
          (BC.Compat.wellFormed_iff hD hp).mp hsrcBC.2.1,
          (BC.Compat.wellFormed_iff hD hf).mp hsrcBC.2.2⟩
      have hnew : (Value.activatedResBorrow α τ'_p β τ'_f v'_b).WeakWellFormed D Δ :=
        ⟨hnewBC, hcurrent,
          hchild.symm.trans (hw.2.2.trans (.mutBorrow rfl rfl hf hp))⟩
      refine ⟨hnew, BC.Compat.ofShape hbc hnew.toBC ?_⟩
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hf.toShape hp.toShape
  | cyclicResLoan hv hw' hf hs hr =>
      subst v; subst w
      obtain ⟨hcurrent, hchild⟩ := hr.weak_compat hD hw.1
      obtain ⟨hfuture, hcomp⟩ := repr_futures hD hf hs hw.2
      refine ⟨⟨hcurrent, hfuture⟩, ?_⟩
      rename_i v_c v'_c vis ℓ _ β₀ β τ_f τ'_f τs τs'
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true =>
          simpa only [Value.toBC] using
            repr_loan_compat (α := some β) (β := some β) hcomp
  | cyclicResBorrow hv hw' hp hf hs =>
      subst v; subst w
      obtain ⟨hfp, hwf, hfpin, hwfpin, hwp, hts⟩ := hw
      obtain ⟨hcurrent, hcomp⟩ := repr_futures hD hp hs ⟨hwp, hts⟩
      refine ⟨⟨hf.symm.trans (hfp.trans hp),
        (BC.Compat.wellFormed_iff hD hf).mp hwf, hf.symm.trans hfpin, hwfpin, hcurrent⟩, ?_⟩
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl hf hcomp
  | fakeMutLoan hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan hv hr hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      refine ⟨hnew, ?_⟩
      rename_i v v' vis vis' ℓ α
      cases vis with
      | false =>
          cases vis' with
          | false => simpa only [Value.toBC] using hcomp
          | true =>
              simp only [Value.toBC]
              exact (BC.Compat.shrLoan rfl hcomp.symm).symm
      | true =>
          cases vis' with
          | false =>
              simp only [Value.toBC]
              exact BC.Compat.shrLoan rfl hcomp
          | true =>
              simpa only [Value.toBC] using repr_shrLoan_compat (α := α) (β := α) hcomp
  | shrBorrow hv h₀ hc hw' =>
      subst v; subst w
      simp only [Value.toBC]
      exact ⟨⟨h₀.symm.trans (hw.1.trans hc),
        (BC.Compat.wellFormed_iff hD h₀).mp hw.2.1,
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, .shrBorrow rfl rfl hc⟩
  | @deadShrBorrow v w ov ow α τ τ' hv hc hr hw' =>
      subst v; subst w
      have hcomp : BC.Compat D (.shrBorrow α τ) (.shrBorrow α τ') :=
        .shrBorrow rfl rfl hc
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨(BC.Compat.wellFormed_iff hD hc).mp hw, hcomp⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.1
          exact ⟨⟨hchild.symm.trans (hw.1.trans hcomp), hnew,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, hcomp⟩
  | @adt v w T n cons cons' αs? αs'? ts ts' vs ws
      hv hshape hshape' harities hboth hlen hargs hr hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.1
      obtain ⟨⟨Td, hd, _, hα, ht, hn, hf⟩, hvs, hargsWf⟩ := hw
      have hα' : ∀ αs, αs'? = some αs → αs.length = Td.lifetimes.length := by
        intro αs he
        obtain ⟨Td', hd', hlenα⟩ := harities αs'? (by simp) αs he
        obtain rfl := hd.unique hd'
        exact hlenα
      have hchoose : ∀ as? : Option (List (Option Lifetime)),
          (∀ as, as? = some as → as.length = Td.lifetimes.length) →
          (as?.getD (List.replicate Td.lifetimes.length none)).length =
            Td.lifetimes.length := by
        intro as? ha
        cases as? with
        | none => simp
        | some as => exact ha as rfl
      have hheader : BC.Compat D
          (.adt T (αs?.getD (List.replicate Td.lifetimes.length none)) ts)
          (.adt T (αs'?.getD (List.replicate Td.lifetimes.length none)) ts') :=
        .adt rfl rfl ((hchoose αs? hα).trans (hchoose αs'? hα').symm) hlen hargs
      have hheaderSrc : BC.Value.WellFormed D Δ.toBC
          (.adt T (αs?.getD (List.replicate Td.lifetimes.length none)) ts) :=
        BC.Value.WellFormed.adt_iff.mpr
          ⟨⟨Td, hd, (hchoose αs? hα).symm, ht.symm⟩, hargsWf⟩
      have hheaderWf := (BC.Compat.wellFormed_iff hD hheader).mp hheaderSrc
      have hshapes : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
        have hs := hheader.toShape
        simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using hs
      have hw' : (Value.adt T n cons' αs'? ts' ws).WeakWellFormed D Δ := by
        refine ⟨⟨Td, hd, hshape', hα', hlen.symm.trans ht, hn, ?_⟩, hnew,
          (BC.Value.WellFormed.adt_iff.mp hheaderWf).2⟩
        dsimp only
        intro fields he
        subst fields
        obtain ⟨hlenf, hf⟩ := hf _ rfl
        have hlenf' :
            (Td.fieldTypes n (αs?.getD (List.replicate Td.lifetimes.length none)) ts).length =
            (Td.fieldTypes n (αs'?.getD (List.replicate Td.lifetimes.length none)) ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        have hlenv := hr.forall₂.length_eq
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n
            (αs?.getD (List.replicate Td.lifetimes.length none)) ts).length := by omega
        have hfield := BC.TypeDecl.fieldTypes_compat hD hd hheaderSrc hheaderWf hshapes i hif' hif
        have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
        simp only [List.get_eq_getElem, List.getElem_map] at hchild
        exact hchild.symm.trans ((hf i hiv hif').trans hfield)
      have hw : (Value.adt T n cons αs? ts vs).WeakWellFormed D Δ :=
        ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hargsWf⟩
      exact ⟨hw', (repr_adt_fold hd hw).trans (hheader.trans (repr_adt_fold hd hw').symm)⟩
  | bot hv hc hr hw' =>
      subst v; subst w
      cases hr with
      | none hv hw' =>
          subst_vars
          simp only [Value.toBC]
          exact ⟨(BC.Compat.wellFormed_iff hD hc).mp hw, repr_bot_compat hc⟩
      | some hv hr hw' =>
          subst_vars
          simp only [Value.toBC]
          obtain ⟨hnew, hchild⟩ := hr.weak_compat hD hw.2.1
          exact ⟨⟨hchild.symm.trans (hw.1.trans hc), hnew,
            (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, repr_bot_compat hc⟩
termination_by sizeOf v

theorem EqModCompList.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs ws : List Value} (h : EqModCompList D vs ws) (hD : D.WellFormed)
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ ws ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (ws.map Value.toBC) := by
  cases h with
  | nil hv hw' => subst vs; subst ws; exact ⟨trivial, .nil⟩
  | cons hv h hd hw' =>
      subst vs; subst ws
      obtain ⟨hnew, hc⟩ := h.weak_compat hD hw.1
      obtain ⟨hnews, hcs⟩ := hd.weak_compat hD hw.2
      exact ⟨⟨hnew, hnews⟩, .cons hc hcs⟩
termination_by sizeOf vs

end

end BorrowCheck.LLBCA

end
