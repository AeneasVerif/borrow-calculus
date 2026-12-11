module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem copy_list_witness {D : BC.DeclCtx} {Δ : TyVarCtx}
    {ws : List LLBC.Value} {vs' : List Value}
    (h : List.Forall₂ (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs') :
    ∃ ws', List.Forall₂ (LLBC.Copy D) ws ws' ∧ List.Forall₂ (ToLLBC D Δ) vs' ws' := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons h hs ih =>
      obtain ⟨w', hc, ht⟩ := h
      obtain ⟨ws', hcs, hts⟩ := ih
      exact ⟨w' :: ws', .cons hc hcs, .cons ht hts⟩

/-- Copy preserves arbitrary supplied target layouts, including the SB view adjustment. -/
theorem Copy.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (hΔc : Δ.TypesClosed) (h : Copy D Δ Γ v v') :
    D.WellFormed → ∀ {w : LLBC.Value},
      v.WeakWellFormed D Δ → ToLLBC D Δ v w →
      ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w' := by
  induction h with
  | literalValue hv hv' =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      subst w
      exact ⟨_, .lit rfl rfl, .lit rfl rfl⟩
  | symbolicElim hv hv' hc ih =>
      intro hD w hw he
      subst hv; subst hv'
      exact ih hD trivial (ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he))
  | ifThenElseSkip hv hc ih =>
      intro hD w hw he
      subst hv
      exact ih hD hw.1 (ToLLBC.cases_iff.mp he)
  | ifThenElse hv hv' hi hcompat hvalid ih =>
      intro hD w hw he
      subst hv; subst hv'
      obtain ⟨w', hc, ht⟩ := ih hD hw.1 (ToLLBC.cases_iff.mp he)
      exact ⟨w', hc, .ifThenElse rfl ht⟩
  | lit hv hv' =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      subst w
      exact ⟨_, .lit rfl rfl, .lit rfl rfl⟩
  | fnPtr hv hv' =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      exact ⟨_, .fnPtr rfl rfl, .fnPtr rfl hτs rfl⟩
  | var hv hv' hc h ih =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, ht, hτ, htype, hwv⟩ := hw
      obtain ⟨w', hc', he'⟩ := ih hD hwv he
      exact ⟨w', hc', .var rfl he'⟩
  | @shrBorrow v v' ℓ α₀ β α τ₀ τ τ' hv hv' hsub hl =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, rfl, hAnn⟩ := he
      obtain ⟨hcurrent, hw₀, hwcur⟩ := hw
      have hc := Call.compat_layout (Δ := Δ) hD hw₀.arityOk
        hcurrent
      have hc' := Call.compat_layout (Δ := Δ) hD hw₀.arityOk
        (hsub.toCompatRec hD hw₀.toL)
      exact ⟨.shrBorrow ℓ τ_w, .shrBorrow rfl rfl (.refl),
        .shrBorrow rfl (hc'.symm.trans (hc.trans hAnn)) rfl⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, hs⟩ := he
      simp only [Value.WeakWellFormed] at hw
      have hfields : List.Forall₂
          (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
        apply List.forall₂_of_length_eq_of_get (hs.length_eq.symm.trans hlen)
        intro i hiw hiv'
        have hiv : i < vs.length := by simpa only [hs.length_eq] using hiw
        exact ih i hiv hD (hw.get (List.getElem?_eq_getElem hiv)) (hs.get hiv hiw)
      obtain ⟨ws', hcopies, hrels⟩ := copy_list_witness hfields
      refine ⟨.tuple ws', .tuple rfl rfl hcopies.length_eq ?_, ?_⟩
      · intro i hi
        exact hcopies.get hi (by simpa only [← hcopies.length_eq] using hi)
      · rw [ToLLBC.cases_iff]
        exact ⟨ws', rfl, hrels⟩
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' φ φ' hv hv' hlen hc hd hshape' hex hφ
      hlenτ hcompat hfold ih =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs₁, ws, rfl, hτs, hs⟩ := he
      simp only [Value.WeakWellFormed] at hw
      have hfields : List.Forall₂
          (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
        apply List.forall₂_of_length_eq_of_get (hs.length_eq.symm.trans hlen)
        intro i hiw hiv'
        have hiv : i < vs.length := by simpa only [hs.length_eq] using hiw
        exact ih i hiv hD (hw.2.1.get (List.getElem?_eq_getElem hiv)) (hs.get hiv hiw)
      obtain ⟨ws', hcopies, hrels⟩ := copy_list_witness hfields
      /- The copy may re-annotate the type arguments with compatible ones, which
         are therefore still compatible with the LLBC layout arguments. -/
      have hτs' : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ') τs' τs₁ := by
        apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hτs.length_eq)
        intro j hj hj₁
        have hj₀ : j < τs.length := by omega
        have harity := (hw.2.2 _ (List.getElem_mem hj₀)).toL.arityOk
        exact (Call.compat_layout hD harity (hcompat j hj₀)).symm.trans
          (hτs.get hj₀ hj₁)
      refine ⟨.adt T n τs₁ ws', .adt rfl rfl hcopies.length_eq ?_, ?_⟩
      · intro i hi
        exact hcopies.get hi (by simpa only [← hcopies.length_eq] using hi)
      · rw [ToLLBC.cases_iff]
        exact ⟨τs₁, ws', rfl, hτs', hrels⟩
  | @adtVariants v v' T T_d n cons αs? τs τs' vs vs' V' σ φ hv hv' hlen hc hd hcons hlenτ
      hcompat hV'len hlookupNone hσ hlens hcompats hvalid ih =>
      intro hD w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs₁, ws, rfl, hτs, hs⟩ := he
      simp only [Value.WeakWellFormed] at hw
      have hfields : List.Forall₂
          (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
        apply List.forall₂_of_length_eq_of_get (hs.length_eq.symm.trans hlen)
        intro i hiw hiv'
        have hiv : i < vs.length := by simpa only [hs.length_eq] using hiw
        exact ih i hiv hD (hw.2.1.get (List.getElem?_eq_getElem hiv)) (hs.get hiv hiw)
      obtain ⟨ws', hcopies, hrels⟩ := copy_list_witness hfields
      have hτs' : List.Forall₂ (fun τ τ' => BC.Compat D (τ.subst Δ.layoutSubst) τ') τs' τs₁ := by
        apply List.forall₂_of_length_eq_of_get (hlenτ.symm.trans hτs.length_eq)
        intro j hj hj₁
        have hj₀ : j < τs.length := by omega
        have harity := (hw.2.2 _ (List.getElem_mem hj₀)).toL.arityOk
        exact (Call.compat_layout hD harity (hcompat j hj₀)).symm.trans
          (hτs.get hj₀ hj₁)
      refine ⟨.adt T n τs₁ ws', .adt rfl rfl hcopies.length_eq ?_, ?_⟩
      · intro i hi
        exact hcopies.get hi (by simpa only [← hcopies.length_eq] using hi)
      · rw [ToLLBC.cases_iff]
        exact ⟨τs₁, ws', rfl, hτs', hrels⟩
  | variantsSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hD hw.variants_cons.1 (ToLLBC.cases_iff.mpr he)
  | shrLoan hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w₀, rfl, he⟩ := he
      simp only [Value.WeakWellFormed] at hw
      obtain ⟨w', hc, ht⟩ := ih hD hw he
      exact ⟨w', .shrLoan rfl hc, ht⟩
  | virtualMutLoanSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WeakWellFormed] at hw
      exact ih hD hw.1 he
  | fakeMutLoanSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WeakWellFormed] at hw
      exact ih hD hw he
  | activatedResBorrowSkip hv h ih | activatedResLoanSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hD hw.2.1 he
  | botSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hD hw.2.1 he
  | deadMutBorrowSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hD hw.2.2.2.2.2.2.2.2 he
  | deadShrBorrowSkip hv h ih =>
      intro hD w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      exact ih hD hw.2.2.2.2 he

theorem _root_.BorrowCheck.LLBC.SimInv.copy_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} {π : Path} {v v' : Value} {w : LLBC.Value}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hc : Copy D Δ Γ' v v') (he : ToLLBC D Δ v w) :
    ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w' := by
  exact Copy.toLLBC hinv.1.tyVarsWf.typesClosed hc hinv.1.declsWf (hinv.1.read hr) he

end BorrowCheck.LLBCA

end
