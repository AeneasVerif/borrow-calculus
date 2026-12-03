module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α_w : BC.LftSet} {inside allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (h : Forgettable D Δ Γ Α inside v)
    (hw : v.WellFormed D Δ Γ Α_w allowDead) {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv) :
    Forgettable D Δ Γ ∅ true v := by
  have hb : BC.Forgettable D Δ.toBC Γ Α true v.toBC := by
    cases inside with
    | false => exact (h.toBC hw).inside_true
    | true => exact h.toBC hw
  have hb' : BC.Forgettable D Δ.toBC Γ Α_w true v.toBC := hb.change_alpha_inside
  exact (Forgettable.of_toBC hD hw hval rfl hb').change_alpha_inside

theorem Env.WellFormed.read_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    {π : Path} {source target : Value} {P : PathElems}
    (henv : EnvRead Ω π source)
    (hf : Forgettable D Δ Γ ∅ true source)
    (hr : Read source P target) :
    Forgettable D Δ Γ ∅ true target := by
  induction hr generalizing π with
  | base hp he => subst_vars; exact hf
  | ifThenElse hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc ht =>
          cases hv
          exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | box hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | var hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      obtain ⟨τ, hlookup, hw, ht, hfr, hτ, hforget, -⟩ := hlocal
      cases hf with
      | ifThenElse hv => cases hv
      | var hv hc =>
          cases hv
          exact ih (henv.append (.var rfl rfl (.base rfl rfl)))
            ((hforget hc).inside_empty hwf.declsWf hw (hval.read henv :))
      | lit hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | box hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | derefBox hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hc => cases hv; exact ih (henv.append (.derefBox rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | derefMutBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv hs hc =>
          cases hv
          exact ih (henv.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
            hc.change_alpha_inside
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | cyclicMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv hs hc =>
          cases hv
          have hvc := (hval.read henv).2.2.2.2.2.2
          have hbc := BC.Forgettable.of_subtypeRecCS hlocal.2.2.1 hc.change_alpha_inside
          exact ih (henv.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
            (Forgettable.of_toBC_inside hwf.declsWf hlocal.2.2.2.1 hvc rfl hbc)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | virtualMutLoan hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.virtualMutLoan rfl rfl (.base rfl rfl))) hlocal.2.2.2.2.1
  | fakeMutLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | fakeMutLoan hv ha hc => cases hv; exact ih (henv.append (.fakeMutLoan rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | bot hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.bot rfl rfl (.base rfl rfl)))
        (hlocal.1.inside_empty hwf.declsWf hlocal.2.2.1 (hval.read henv :))
  | deadMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hlocal.2.2.2.2.2.2.2.1.inside_empty hwf.declsWf hlocal.2.2.2.2.2.2.2.2.2
          (hval.read henv).2.2.2.2.2)
  | deadShrBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hlocal.2.2.2.2.1.inside_empty hwf.declsWf hlocal.2.2.2.2.2.2
          (hval.read henv).2.2.2)
  | shrLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | shrLoan hv ha hc =>
          cases hv
          exact ih (henv.append (.shrLoan rfl rfl (.base rfl rfl))) hc.change_alpha_inside
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | resLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv ht hc hl =>
          cases hv
          exact ih (henv.append (.resLoan rfl rfl (.base rfl rfl))) hc.change_alpha_inside
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
          | fnPtr hv
      | variants hv => cases hv
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      exact ih (henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))) (hwf.crlCurrentForgettable henv)
  | activatedResLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResLoan hv ht hc =>
          cases hv; exact ih (henv.append (.activatedResLoan rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
      | variants hv => cases hv
  | activatedResBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv ht hc =>
          cases hv; exact ih (henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
      | variants hv => cases hv
  | fieldTuple hv hg hp hi ih =>
      subst_vars
      obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
      subst he
      cases hf with
      | ifThenElse hv => cases hv
      | tuple hv hs =>
          cases hv; exact ih (henv.append (.fieldTuple rfl hg rfl (.base rfl rfl))) (hs _ i)
      | lit hv | var hv | activatedResBorrow hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
      | variants hv => cases hv
  | fieldAdt hv hg hp hi ih =>
      subst_vars
      obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
      subst he
      cases hf with
      | ifThenElse hv => cases hv
      | adt hv hd hα hτ hcons hlen hfold hs =>
          cases hv; exact ih (henv.append (.fieldAdt rfl hg rfl (.base rfl rfl))) (hs _ i)
      | lit hv | var hv | activatedResBorrow hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | tuple hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
      | variants hv => cases hv
  | fieldVariants hv hg hp hi ih =>
      subst_vars
      obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
      subst he
      cases hf with
      | ifThenElse hv => cases hv
      | variants hv hs hbc =>
          cases hv
          exact ih (henv.append (.fieldVariants rfl hg rfl (.base rfl rfl))) (hs _ i)
      | lit hv | var hv | activatedResBorrow hv | mutLoan hv | box hv | deadMutBorrow hv
      | cyclicMutLoan hv | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv
      | shrBorrow hv | deadShrBorrow hv | tuple hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv
      | adt hv => cases hv

theorem Env.WellFormed.crb_base_forgettable_of_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    (hclosed : Ω.ClosedCycles)
    {π_b : Path} {ℓ : LoanId} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τ_s : List BC.Ty}
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_0 τ_f τ_p τ_s)) :
    BC.Forgettable D Δ.toBC Γ ∅ true τ_p := by
  obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hl, hpre⟩ := hclosed.2 hb
  have hchild := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
  obtain ⟨P, he, hi⟩ := hchild.read_of_prefix hb hpre
  have hforget := hwf.read_forgettable hval hchild (hwf.crlCurrentForgettable hl) hi
  obtain ⟨Α, hw⟩ := hwf.wellFormed_read hb
  cases hforget with
  | ifThenElse hv => cases hv
  | cyclicResBorrow hv hf =>
      cases hv
      have hbw := hw.toBC.toWF hw.toBC_closed
      simp only [Value.toBC] at hbw
      obtain ⟨-, hc⟩ := hf.mutBorrow_inv hwf.declsWf hbw
      have hp := hw.2.2.2.2.1.baseToLatest
      exact (BC.Forgettable.of_subtype hp hc.change_alpha_inside).change_alpha_inside
  | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
  | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
  | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | fnPtr hv
  | variants hv =>
      cases hv

end BorrowCheck.LLBCA

end
