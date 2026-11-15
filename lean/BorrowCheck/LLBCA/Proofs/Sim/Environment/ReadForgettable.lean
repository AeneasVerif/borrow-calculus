module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem bcForgettable_inside_true {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside τ) : BC.Forgettable D Δ Γ Α true τ := by
  cases inside with
  | false => exact h.inside_true
  | true => exact h

/-- A value forgettable outside every indirection is forgettable inside one. -/
theorem Forgettable.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) : Forgettable D Δ Γ Α true v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Α _ v _ => Forgettable D Δ Γ Α true v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he _ ih
      exact .ifThenElse he ih
  case refl => intros; trivial
  case ghost => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit =>
    intros
    rename_i hv
    exact .lit hv
  case var =>
    intros
    rename_i hv hconstraint
    exact .var hv hconstraint
  case tuple =>
    intros
    rename_i hv _ ih
    exact .tuple hv ih
  case mutBorrow =>
    intros
    rename_i hv hnl hV hHl hloc hgv hpre hsub hc _
    exact .mutBorrow hv hnl hV hHl hloc hgv hpre hsub hc
  case deadMutBorrow =>
    intros
    rename_i hv
    exact .deadMutBorrow hv
  case mutLoan =>
    intros
    rename_i hv hbc
    exact .mutLoan hv (bcForgettable_inside_true hbc)
  case cyclicMutLoan =>
    intros
    rename_i hv hbc
    exact .cyclicMutLoan hv (bcForgettable_inside_true hbc)
  case cyclicMutBorrow =>
    intros
    rename_i hv
    exact .cyclicMutBorrow hv
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih
    exact .virtualMutLoan hv (bcForgettable_inside_true hbc) ih
  case fakeMutLoan =>
    intros
    rename_i hv _ _ ih
    exact .fakeMutLoan hv (Or.inl rfl) ih
  case shrLoan =>
    intros
    rename_i hv _ _ ih
    exact .shrLoan hv (fun _ => Or.inl rfl) ih
  case shrBorrow =>
    intros
    rename_i hv
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv
    exact .deadShrBorrow hv
  case resLoan =>
    intros
    rename_i hv hnl hV hHl hloc hgv hpre ht hc hbc _
    exact .resLoan hv hnl hV hHl hloc hgv hpre ht hc (bcForgettable_inside_true hbc)
  case resBorrow =>
    intros
    rename_i hv hf
    exact .resBorrow hv (bcForgettable_inside_true hf)
  case activatedResLoan =>
    intros
    rename_i hv hf _ ih
    exact .activatedResLoan hv (bcForgettable_inside_true hf) ih
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih
    exact .activatedResBorrow hv (bcForgettable_inside_true hf) ih
  case cyclicResLoan =>
    intros
    rename_i hv hf
    exact .cyclicResLoan hv (bcForgettable_inside_true hf)
  case cyclicResBorrow =>
    intros
    rename_i hv hf
    exact .cyclicResBorrow hv (bcForgettable_inside_true hf)
  case box =>
    intros
    rename_i hv hi _
    exact .box hv hi
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause _ ih
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, bcForgettable_inside_true hforget⟩)
      ih
  case bot =>
    intros
    rename_i hv
    exact .bot hv

theorem Forgettable.inside_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v) : Forgettable D Δ Γ ∅ true v :=
  h.inside_true.change_alpha_inside

theorem Env.WellFormed.read_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {source target : Value} {P : PathElems}
    (henv : EnvRead Ω π source)
    (hf : Forgettable D Δ Γ ∅ true source)
    (hr : Read source P target) (hP : PathElem.cycle ∉ P) :
    Forgettable D Δ Γ ∅ true target := by
  induction hr generalizing π with
  | base hp he => subst_vars; exact hf
  | ifThenElse hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv hc =>
          cases hv
          exact ih (henv.append (.ifThenElse rfl rfl (.base rfl rfl))) hc fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | box hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | var hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      obtain ⟨τ, hlookup, hw, ht, hfr, hτ, hforget, -⟩ := hlocal
      cases hf with
      | ifThenElse hv => cases hv
      | var hv hc =>
          cases hv
          exact ih (henv.append (.var rfl rfl (.base rfl rfl)))
            (hforget hc).inside_empty fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | box hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefBox hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | box hv hc => cases hv; exact ih (henv.append (.derefBox rfl rfl (.base rfl rfl))) hc fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | mutBorrow hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | derefMutBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | mutBorrow hv _ _ _ _ _ hpre hs hc =>
          cases hv
          exact ih (henv.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
            (Forgettable.of_extendC hc).change_alpha_inside fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      cases hf with
      | ifThenElse hv => cases hv
      | cyclicMutBorrow hv => exact absurd List.mem_cons_self hP
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | virtualMutLoan hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.virtualMutLoan rfl rfl (.base rfl rfl))) hlocal.2.2.2.2.1 fun h => hP (List.mem_cons_of_mem _ h)
  | fakeMutLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | fakeMutLoan hv ha hc => cases hv; exact ih (henv.append (.fakeMutLoan rfl rfl (.base rfl rfl))) hc fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | shrLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | bot hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read henv
      exact ih (henv.append (.bot rfl rfl (.base rfl rfl)))
        hlocal.1.inside_empty fun h => hP (List.mem_cons_of_mem _ h)
  | shrLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | shrLoan hv ha hc =>
          cases hv
          exact ih (henv.append (.shrLoan rfl rfl (.base rfl rfl))) hc.change_alpha_inside fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | resLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | resLoan hv _ _ _ _ _ hpre ht hc hl =>
          cases hv
          exact ih (henv.append (.resLoan rfl rfl (.base rfl rfl))) (Forgettable.of_extendC hc).change_alpha_inside fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | cyclicResLoan hv hp hi ih =>
      subst_vars
      exact ih (henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))) (hwf.crlCurrentForgettable henv) fun h => hP (List.mem_cons_of_mem _ h)
  | activatedResLoan hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResLoan hv ht hc =>
          cases hv; exact ih (henv.append (.activatedResLoan rfl rfl (.base rfl rfl))) hc fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | tuple hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | adt hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv
  | activatedResBorrow hv hp hi ih =>
      subst_vars
      cases hf with
      | ifThenElse hv => cases hv
      | activatedResBorrow hv ht hc =>
          cases hv; exact ih (henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hc fun h => hP (List.mem_cons_of_mem _ h)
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
          cases hv; exact ih (henv.append (.fieldTuple rfl hg rfl (.base rfl rfl))) (hs _ i) fun h => hP (List.mem_cons_of_mem _ h)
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
      | adt hv hd hα hτ hcons hlen hfold hs =>
          cases hv; exact ih (henv.append (.fieldAdt rfl hg rfl (.base rfl rfl))) (hs _ i) fun h => hP (List.mem_cons_of_mem _ h)
      | lit hv | var hv | activatedResBorrow hv | mutLoan hv | box hv | deadMutBorrow hv | cyclicMutLoan hv
      | mutBorrow hv | virtualMutLoan hv | cyclicMutBorrow hv | fakeMutLoan hv | shrBorrow hv
      | deadShrBorrow hv | tuple hv | bot hv | shrLoan hv | resBorrow hv
      | resLoan hv | activatedResLoan hv | cyclicResLoan hv | cyclicResBorrow hv | fnPtr hv => cases hv

theorem Env.WellFormed.crb_base_forgettable_of_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hclosed : Ω.ClosedCycles)
    {π_b : Path} {ℓ : LoanId} {β₀ : Lifetime} {β_b : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τ_s : List BC.Value}
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_0 τ_f τ_p τ_s))
    (hnc : PathElem.cycle ∉ π_b.projs) :
    BC.Forgettable D Δ.toBC Γ ∅ true τ_p := by
  obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hl, hpre⟩ := hclosed.2 hb
  have hchild := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
  obtain ⟨P, he, hi⟩ := hchild.read_of_prefix hb hpre
  have hforget := hwf.read_forgettable hchild (hwf.crlCurrentForgettable hl) hi
    fun hc => hnc (he ▸ List.mem_append_right _ hc)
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
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | fnPtr hv =>
      cases hv

end BorrowCheck.LLBCA

end
