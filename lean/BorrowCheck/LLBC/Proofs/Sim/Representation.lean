module

public import BorrowCheck.LLBCA.Proofs.RawRepresentationEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.TotalSubstitution
public import BorrowCheck.LLBC.Proofs.Sim.Erasure

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem repr_annotation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ τ' τ_l : BC.Value} (hD : D.WellFormed) (hw : τ.WellFormed D Δ.toBC)
    (hc : BC.Compat D τ τ') (hr : BC.Compat D (τ.subst Δ.layoutSubst) τ_l) :
    BC.Compat D (τ'.subst Δ.layoutSubst) τ_l :=
  (Call.compat_subst hD hw.arityOk hc).symm.trans hr

private theorem EqModComp.literal_data_eq {D : BC.DeclCtx} {lv lv' : Literal}
    (h : EqModComp D (.lit lv) (.lit lv')) : lv'.lit = lv.lit := by
  cases h with
  | lit hs ht => cases hs; cases ht; rfl
  | var hs | tuple hs | box hs | mutLoan hs | mutBorrow hs | deadMutBorrow hs
  | cyclicMutLoan hs | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs
  | shrLoan hs | shrBorrow hs | deadShrBorrow hs | resBorrow hs | activatedResBorrow hs
  | cyclicResBorrow hs | resLoan hs | activatedResLoan hs | cyclicResLoan hs
  | adt hs | bot hs | symbolic hs | ifThenElse hs => cases hs

mutual

theorem EqModComp.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w : LLBC.Value}
    (h : EqModComp D v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hr : ToLLBC D Δ v w) : ToLLBC D Δ v' w := by
  cases h with
  | symbolic hv hv' hl =>
      subst v; subst v'
      apply ToLLBC.symbolic rfl
      simpa only [hl.literal_data_eq] using ToLLBC.cases_iff.mp hr
  | ifThenElse hv hv' hi hc =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      exact hi.toLLBC hD hw.1 hr
  | resBorrow hv hv' hp hf hs =>
      subst v; subst v'
      obtain ⟨τ, he, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .resBorrow rfl (repr_annotation hD hw.2.1 hp hc) he
  | cyclicResBorrow hv hv' hp hf hs =>
      subst v; subst v'
      obtain ⟨τ, he, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .cyclicResBorrow rfl (repr_annotation hD hw.2.2.1 hp hc) he
  | activatedResBorrow hv hv' hp hf he =>
      subst v; subst v'
      exact .activatedResBorrow rfl (he.toLLBC hD hw.2.1 (ToLLBC.cases_iff.mp hr))
  | activatedResLoan hv hv' hp hc hf he =>
      subst v; subst v'
      exact .activatedResLoan rfl (he.toLLBC hD hw.2.1 (ToLLBC.cases_iff.mp hr))
  | resLoan hv hv' hp hf hs he =>
      subst v; subst v'
      obtain ⟨τ, wc, hew, hrc, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .resLoan rfl (he.toLLBC hD hw.1 hrc)
        (repr_annotation hD hw.2.2.2.2.1 hf hc) hew
  | cyclicResLoan hv hv' hf hs he =>
      subst v; subst v'
      obtain ⟨τ, wc, hew, hrc, hc⟩ := ToLLBC.cases_iff.mp hr
      exact .cyclicResLoan rfl (he.toLLBC hD hw.1 hrc)
        (repr_annotation hD hw.2.1 hf hc) hew
  | lit hv hv' =>
      subst v; subst v'
      exact ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hr)
  | var hv hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τ, hl, ht, hv, hw⟩ := hw
      exact hc.toLLBC hD hw hr
  | tuple hv hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨ws, he, ht⟩ := hr
      exact ⟨ws, he, hc.toLLBC hD hw ht⟩
  | box hv hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨w, he, ht⟩ := hr
      exact ⟨w, he, hc.toLLBC hD hw ht⟩
  | mutLoan hv hc ht hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τ, he, hτ⟩ := hr
      exact ⟨τ, he, repr_annotation hD hw.1 hc hτ⟩
  | mutBorrow hv hp hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨w, he, ht⟩ := hr
      exact ⟨w, he, hc.toLLBC hD hw.2.1 ht⟩
  | @deadMutBorrow v v' ov ov' α tp tp' tc tc' hv hp hc ho hv' =>
      subst v; subst v'
      cases ho with
      | none hv hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          obtain ⟨τ, he, hτ⟩ := hr
          have htype : (BC.Value.mutBorrow α tp tc).WellFormed D Δ.toBC := by
            simpa only [Value.toBC] using hw.toBC
          exact ⟨τ, he, repr_annotation hD htype (.mutBorrow rfl rfl hp hc) hτ⟩
      | some hv hc hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          exact hc.toLLBC hD hw.2.2.1 hr
  | cyclicMutLoan hv hc ht hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τ, he, hτ⟩ := hr
      exact ⟨τ, he, repr_annotation hD hw.1 hc hτ⟩
  | @cyclicMutBorrow v v' vc vc' ℓ α tp tp' tc tc' hv hp hc hchild hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τ, w, he, hτ, ht⟩ := hr
      have htype : (BC.Value.mutBorrow α tp tc).WellFormed D Δ.toBC := by
        simpa only [Value.toBC] using hw.toBC
      exact ⟨τ, w, he, repr_annotation hD htype (.mutBorrow rfl rfl hp hc) hτ,
        hchild.toLLBC hD hw.2.2.1 ht⟩
  | virtualMutLoan hv hchild hc ht hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      exact hchild.toLLBC hD hw.1 hr
  | fakeMutLoan hv hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      exact hc.toLLBC hD hw hr
  | shrLoan hv hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨w, he, ht⟩ := hr
      exact ⟨w, he, hc.toLLBC hD hw ht⟩
  | shrBorrow hv h₀ hc hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨τ, he, hτ⟩ := hr
      exact ⟨τ, he, repr_annotation hD hw.2.2 hc hτ⟩
  | @deadShrBorrow v v' ov ov' α τ τ' hv hc ho hv' =>
      subst v; subst v'
      cases ho with
      | none hv hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          obtain ⟨τ_l, he, hτ⟩ := hr
          have htype : (BC.Value.shrBorrow α τ).WellFormed D Δ.toBC := by
            simpa only [Value.toBC] using hw.toBC
          exact ⟨τ_l, he, repr_annotation hD htype
            (.shrBorrow rfl rfl hc) hτ⟩
      | some hv hc hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          exact hc.toLLBC hD hw.2.1 hr
  | @adt v v' T n cons cons' αs αs' ts ts' vs vs'
      hv hshape hshape' hα heqlife hlen hc hchildren hv' =>
      subst v; subst v'
      rw [ToLLBC.cases_iff] at hr ⊢
      obtain ⟨ts_l, ws, he, ht, hvs⟩ := hr
      have hargs := hw.2.2
      refine ⟨ts_l, ws, he, ?_, hchildren.toLLBC hD hw.2.1 hvs⟩
      apply List.forall₂_of_length_eq_of_get (hlen.symm.trans ht.length_eq)
      intro i hi hil
      have his : i < ts.length := by omega
      exact repr_annotation hD (hargs _ (List.getElem_mem his))
        (hc i his) (ht.get his hil)
  | bot hv hc ho hv' =>
      subst v; subst v'
      cases ho with
      | none hv hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          obtain ⟨τ, he, hτ⟩ := hr
          exact ⟨τ, he, repr_annotation hD hw hc hτ⟩
      | some hv hc hv' =>
          subst_vars
          rw [ToLLBC.cases_iff] at hr ⊢
          exact hc.toLLBC hD hw.2.1 hr
termination_by sizeOf v

theorem EqModCompList.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs vs' : List Value} {ws : List LLBC.Value}
    (h : EqModCompList D vs vs') (hD : D.WellFormed)
    (hw : Values.WeakWellFormed D Δ vs) (hr : List.Forall₂ (ToLLBC D Δ) vs ws) :
    List.Forall₂ (ToLLBC D Δ) vs' ws := by
  cases h with
  | nil hv hv' => subst vs; subst vs'; cases hr; exact .nil
  | cons hv hc hcs hv' =>
      subst vs; subst vs'
      cases hr with
      | cons ht hts => exact .cons (hc.toLLBC hD hw.1 ht) (hcs.toLLBC hD hw.2 hts)
termination_by sizeOf vs

end

theorem EnvEqModComp.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env}
    (h : EnvEqModComp D Ω Ω') (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hr : EnvToLLBC D Δ Ω Ω_l) : EnvToLLBC D Δ Ω' Ω_l := by
  induction h generalizing Ω_l with
  | empty hΩ hΩ' =>
      subst hΩ; subst hΩ'
      exact hr
  | @frame Ω Ω' Ω₀ Ω'₀ hΩ hrepr hΩ' ih =>
      subst hΩ; subst hΩ'
      cases hr with
      | empty he hΩ_l => cases he
      | frame he hΩ_l hr =>
          rename_i Ωtail Ωtail_l
          simp only [Env.pushFrame, Env.mk.injEq, List.cons.injEq, true_and] at he
          have he' : Ω₀ = Ωtail := congrArg Env.mk he
          subst he'
          exact .frame rfl hΩ_l (ih hw hr)
      | binding he hΩ_l hv hr => cases he
  | @binding Ω Ω' Ω₀ Ω'₀ b v v' hΩ hrepr htail hΩ' ih =>
      subst hΩ; subst hΩ'
      cases hr with
      | empty he hΩ_l => cases he
      | frame he hΩ_l hr => cases he
      | binding he hΩ_l hv hr =>
          rename_i Ωtail Ωtail_l b' v₀ w
          simp only [Env.mk.injEq, List.cons.injEq, EnvElem.binding.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, he⟩ := he
          have he' : Ω₀ = Ωtail := congrArg Env.mk he
          subst he'
          have hhead := hw (b, v) (by simp [Env.bindings])
          refine .binding rfl hΩ_l (hrepr.toLLBC hD hhead hv) (ih ?_ hr)
          intro p hp
          exact hw p (by simpa [Env.bindings] using Or.inr hp)

end BorrowCheck.LLBCA

end
