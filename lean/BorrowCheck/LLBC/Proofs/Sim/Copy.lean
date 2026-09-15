module

public import BorrowCheck.LLBC.Proofs.Sim.Layout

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
    {v v' : Value} (h : Copy D Δ Γ v v') :
    D.WellFormed → ∀ {Α : BC.LftSet} {allowDead : Bool} {w : LLBC.Value},
      v.WellFormed D Δ Γ Α allowDead → ToLLBC D Δ v w →
      ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w' := by
  induction h with
  | lit hv hv' =>
      intro hD Α allowDead w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      subst w
      exact ⟨_, .lit rfl rfl, .lit rfl rfl⟩
  | var hv hv' hc h ih =>
      intro hD Α allowDead w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      obtain ⟨τ, ht, hwv, htype, hf, hτ, hforget⟩ := hw
      obtain ⟨w', hc', he'⟩ := ih hD hwv he
      exact ⟨w', hc', .var rfl he'⟩
  | @shrBorrow v v' ℓ P α₀ β α τ₀ τ τ' hv hv' hsub hl =>
      intro hD Α allowDead w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, rfl, hAnn⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨hle, hcurrent, hw₀, hwcur⟩ := hw
      have hc := Call.compat_subst (σ := Δ.layoutSubst) hD hw₀.arityOk
        (hcurrent.toCompat hD hw₀)
      have hc' := Call.compat_subst (σ := Δ.layoutSubst) hD hw₀.arityOk
        (hsub.toCompat hD hw₀)
      exact ⟨.shrBorrow ℓ P τ_w, .shrBorrow rfl rfl (.refl rfl),
        .shrBorrow rfl (hc'.symm.trans (hc.trans hAnn)) rfl⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro hD Α allowDead w hw he
      subst hv; subst hv'
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, hs⟩ := he
      simp only [Value.WellFormed] at hw
      have hfields : List.Forall₂
          (fun w v' => ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w') ws vs' := by
        apply List.forall₂_of_length_eq_of_get (hs.length_eq.symm.trans hlen)
        intro i hiw hiv'
        have hiv : i < vs.length := by simpa only [hs.length_eq] using hiw
        exact ih i hiv hD (Values.WellFormed.get hw i hiv) (hs.get hiv hiw)
      obtain ⟨ws', hcopies, hrels⟩ := copy_list_witness hfields
      refine ⟨.tuple ws', .tuple rfl rfl hcopies.length_eq ?_, ?_⟩
      · intro i hi
        exact hcopies.get hi (by simpa only [← hcopies.length_eq] using hi)
      · rw [ToLLBC.cases_iff]
        exact ⟨ws', rfl, hrels⟩
  | shrLoan hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨w₀, rfl, he⟩ := he
      simp only [Value.WellFormed] at hw
      obtain ⟨w', hc, ht⟩ := ih hD hw.2 he
      exact ⟨w', .shrLoan rfl hc, ht⟩
  | virtualMutLoanSkip hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      exact ih hD hw.1 he
  | fakeMutLoanSkip hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      exact ih hD hw he
  | deadMutBorrowSkip hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      exact ih hD hw.2.2.2.2.1 he
  | deadShrBorrowSkip hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      exact ih hD hw.2.2.2.1 he
  | botSkip hv h ih =>
      intro hD Α allowDead w hw he
      subst hv
      rw [ToLLBC.cases_iff] at he
      simp only [Value.WellFormed] at hw
      exact ih hD hw.2.2.1 he

theorem _root_.BorrowCheck.LLBC.SimInv.copy_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v v' : Value} {w : LLBC.Value}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hc : Copy D Δ Γ v v') (he : ToLLBC D Δ v w) :
    ∃ w', LLBC.Copy D w w' ∧ ToLLBC D Δ v' w' := by
  obtain ⟨Α, hw⟩ := hinv.toWellFormed.readValue hr
  exact hc.toLLBC hinv.declsWf hw he

end BorrowCheck.LLBCA

end
