module

public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

theorem RawCyclicReprList.forall₂ {D : BC.DeclCtx} {vs ws : List Value}
    (h : RawCyclicReprList D vs ws) : List.Forall₂ (RawCyclicRepr D) vs ws := by
  cases h with
  | nil hv hw => subst vs; subst ws; exact .nil
  | cons hv h hd hw => subst vs; subst ws; exact .cons h hd.forall₂
termination_by vs.length

theorem RawCyclicReprOpt.optionRel {D : BC.DeclCtx} {v w : Option Value}
    (h : RawCyclicReprOpt D v w) : Option.Rel (RawCyclicRepr D) v w := by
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
    {T : String} {n : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {ts : List BC.Value} {vs : List Value}
    (hw : (Value.adt T n cons αs ts vs).WeakWellFormed D Δ) :
    BC.Compat D (Value.adt T n cons αs ts vs).toBC (.adt T αs ts) := by
  cases cons with
  | false => simp only [Value.toBC]; exact .refl rfl
  | true =>
      obtain ⟨⟨Td, hd, hα, ht, hn, hf⟩, hvs, hh⟩ := hw
      obtain ⟨hlen, hf⟩ := hf (Td.fieldTypes n αs ts) rfl
      simp only [Value.toBC]
      refine .consAdt rfl rfl hd (.refl rfl) hn rfl ?_ ?_
      · simpa only [List.length_map] using hlen
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map, CompatType] using hf i hi (by omega)

mutual

theorem RawCyclicRepr.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v w : Value} (h : RawCyclicRepr D v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    w.WeakWellFormed D Δ ∧ BC.Compat D v.toBC w.toBC := by
  cases h with
  | lit hv hw' =>
      subst v; subst w
      exact ⟨trivial, .refl rfl⟩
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
        (BC.Compat.wellFormed_iff hD hc).mp hw.2.2⟩, .mutBorrow rfl rfl hc hcomp⟩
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
      rename_i vis ℓ α tf tf' ts ts'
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
  | fakeMutLoan hv hr hw' =>
      subst v; subst w
      simp only [Value.toBC]
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      exact ⟨hnew, repr_loan_compat hcomp⟩
  | shrLoan hv hr hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw
      refine ⟨hnew, ?_⟩
      rename_i v v' vis ℓ α
      cases vis with
      | false => simpa only [Value.toBC] using hcomp
      | true => simpa only [Value.toBC] using repr_shrLoan_compat (α := α) (β := α) hcomp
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
  | @adt v w T n cons cons' αs ts ts' vs ws hv hlen hargs hr hw' =>
      subst v; subst w
      obtain ⟨hnew, hcomp⟩ := hr.weak_compat hD hw.2.1
      have hheader : BC.Compat D (.adt T αs ts) (.adt T αs ts') :=
        .adt rfl rfl rfl hlen hargs
      have hheaderWf := (BC.Compat.wellFormed_iff hD hheader).mp hw.2.2
      have hshape : ts.map BC.Value.shape = ts'.map BC.Value.shape := by
        have hs := hheader.toShape
        simpa only [BC.Value.shape, BC.Shape.adt.injEq, true_and] using hs
      have hw' : (Value.adt T n cons' αs ts' ws).WeakWellFormed D Δ := by
        obtain ⟨⟨Td, hd, hα, ht, hn, hf⟩, hvs, hh⟩ := hw
        refine ⟨⟨Td, hd, hα, hlen.symm.trans ht, hn, ?_⟩, hnew, hheaderWf⟩
        intro fields he
        subst fields
        obtain ⟨hlenf, hf⟩ := hf (Td.fieldTypes n αs ts) rfl
        have hlenf' : (Td.fieldTypes n αs ts).length = (Td.fieldTypes n αs ts').length := by
          simp [BC.TypeDecl.fieldTypes]
        have hlenv := hr.forall₂.length_eq
        refine ⟨by omega, ?_⟩
        intro i hi hif
        have hiv : i < vs.length := by omega
        have hif' : i < (Td.fieldTypes n αs ts).length := by omega
        have hfield := BC.TypeDecl.fieldTypes_compat hD hd hh hheaderWf hshape i hif' hif
        have hchild := hcomp.get (by simpa using hiv) (by simpa using hi)
        simp only [List.get_eq_getElem, List.getElem_map] at hchild
        exact hchild.symm.trans ((hf i hiv hif').trans hfield)
      exact ⟨hw', (repr_adt_fold hw).trans (hheader.trans (repr_adt_fold hw').symm)⟩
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

theorem RawCyclicReprList.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs ws : List Value} (h : RawCyclicReprList D vs ws) (hD : D.WellFormed)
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
