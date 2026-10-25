module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α_w : BC.LftSet} {inside allowDead : Bool} {v : Value}
    (hD : D.WellFormed) (h : Forgettable₀ D Δ (.ext Γ) Α inside v)
    (hw : v.WellFormed D Δ Γ Α_w allowDead) {Γv : LftCtx} (hval : v.AllValidLifetimes Γv) :
    Forgettable₀ D Δ (.ext Γ) ∅ true v := by
  have hb : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α true v.toBC := by
    cases inside with
    | false => exact (h.toBC hw).inside_true
    | true => exact h.toBC hw
  have hb' : BC.ExtForgettable D Δ.toBC (.ext Γ) none Α_w true v.toBC :=
    hb.change_alpha_inside
  exact (Forgettable.of_toBC hD hw hval rfl hb').change_alpha (fun _ _ => Or.inl rfl)

theorem Env.WellFormed.read_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {Γv : LftCtx} (hval : Env.AllValidLifetimes Γv Ω)
    {π : Path} {source target : Value} {P : PathElems}
    (henv : EnvRead Ω π source)
    (hf : Forgettable₀ D Δ (.ext Γ) ∅ true source)
    (hr : Read source P target) :
    Forgettable₀ D Δ (.ext Γ) ∅ true target := by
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
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | var hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      obtain ⟨τ, hlookup, hw, ht, hfr, hτ, hforget⟩ := hlocal
      cases hf with
      | ifThenElse hv => cases hv
      | var hv hc =>
          cases hv
          exact ih (henv.append (.var rfl rfl (.base rfl rfl)))
            ((hforget hc).inside_empty hwf.declsWf hw (hval.read henv :))
      | lit hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | box hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefBox hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hc => cases hv; exact ih (henv.append (.derefBox rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefMutBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv hs hc =>
          cases hv
          -- TODO(exadt-w3): `Forgettable-MutableBorrow` now checks the content at
          -- `μ^? = β^?`; reading on needs the content forgettable at `μ^? = ∅`
          -- (the index only changes the `μ^? ≤ η⃗` context of `Forgettable-Adt`).
          sorry
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv hs hc =>
          cases hv
          -- TODO(exadt-w3): `Forgettable-CyclicMutableBorrow` now gives extended
          -- forgettability of `τ_c` at `μ^? = α^?` in the context binding the hidden
          -- lifetimes of the content; transporting it to the content at `μ^? = ∅`
          -- in `ext(Γ)` needs the extended `of_subtypeRecCS`.
          sorry
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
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
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | bot hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.bot rfl rfl (.base rfl rfl)))
        (hlocal.1.inside_empty hwf.declsWf hlocal.2.2.1 (hval.read henv :))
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
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | resLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv ht hc hl =>
          cases hv
          -- TODO(exadt-w3): as for `mutBorrow`: the current value is forgettable at
          -- `μ^? = α^?`, reading on needs `μ^? = ∅`.
          sorry
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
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
      | resLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv ht hc =>
          cases hv; exact ih (henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hc
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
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
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | fieldAdt hv hg hp hi ih =>
      subst_vars
      obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hg
      subst he
      cases hf with
      | ifThenElse hv => cases hv
      | adt hv hd hα hτ hcons hlen hfold hΓ' hs =>
          cases hv
          -- TODO(exadt-w3): the fields are forgettable in `ext(Γ)` extended by
          -- `∅ ≤ η⃗` (`Forgettable-Adt`); reading on needs them in `ext(Γ)`.
          sorry
      | lit hv | var hv | activatedResBorrow hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | tuple hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv

end BorrowCheck.LLBCA

end
