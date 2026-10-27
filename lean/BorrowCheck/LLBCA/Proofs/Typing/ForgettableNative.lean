module

public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

@[expose] public section

/-! LLBCα-native transports of forgettability (`reports/exadt-dropwrite.md` §2): forgettability
is moved along value transformations without the round trip through the BC image (which is
false as soon as the value hides a lifetime). -/

namespace BorrowCheck.LLBCA

/-- `BC.ExtForgettable.inside_true` at an arbitrary `inside`. -/
private theorem xf_inside_true {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ Γ μ Α inside τ) :
    BC.ExtForgettable D Δ Γ μ Α true τ := by
  cases inside with
  | false => exact h.inside_true
  | true => exact h

/-- **Forgettability outside a borrow implies forgettability inside one** (LLBCα): the
    counterpart of `BC.ExtForgettable.inside_true`. -/
theorem Forgettable.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ μ Α Y true v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ μ Α Y _ v _ => Forgettable D Δ Γ μ Α Y true v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
    intros
    rename_i hv _ hbc ih
    exact .ifThenElse hv ih (xf_inside_true hbc)
  case refl => intros; trivial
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
  case ghost => intros; trivial
  case lit =>
    intros
    rename_i hv
    exact .lit hv
  case var =>
    intros
    rename_i hv htv
    exact .var hv htv
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund _ ih
    exact .tuple hv hlenY hsumY hfund ih
  case mutBorrow =>
    intros
    rename_i hv hch hc _
    exact .mutBorrow hv hch hc
  case deadMutBorrow =>
    intros
    rename_i hv hnf
    exact .deadMutBorrow hv hnf
  case mutLoan =>
    intros
    rename_i hv hbc
    exact .mutLoan hv (xf_inside_true hbc)
  case cyclicMutLoan =>
    intros
    rename_i hv hbc
    exact .cyclicMutLoan hv (xf_inside_true hbc)
  case cyclicMutBorrow =>
    intros
    rename_i hv hch hin _
    exact .cyclicMutBorrow hv hch hin
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih
    exact .virtualMutLoan hv (xf_inside_true hbc) ih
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
    rename_i hv hch hc hbc _
    exact .resLoan hv hch hc (xf_inside_true hbc)
  case resBorrow =>
    intros
    rename_i hv hbc
    exact .resBorrow hv (xf_inside_true hbc)
  case activatedResLoan =>
    intros
    rename_i hv hnf hbc _ ih
    exact .activatedResLoan hv hnf (xf_inside_true hbc) ih
  case ghost =>
    intros
    rename_i hv _ ih
    exact .ghost hv ih
  case activatedResBorrow =>
    intros
    rename_i hv hbc _ ih
    exact .activatedResBorrow hv (xf_inside_true hbc) ih
  case cyclicResLoan =>
    intros
    rename_i hv hbc
    exact .cyclicResLoan hv (xf_inside_true hbc)
  case cyclicResBorrow =>
    intros
    rename_i hv hbc
    exact .cyclicResBorrow hv (xf_inside_true hbc)
  case box =>
    intros
    rename_i hv hin _
    exact .box hv hin
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause hΓ' hlenY hconsY hnconsY _ ih
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, (xf_inside_true hforget)⟩)
      hΓ' hlenY hconsY hnconsY ih
  case bot =>
    intros
    rename_i hv
    exact .bot hv

/-- Forgettability at `inside = true` and the empty index from forgettability at any
    `inside` and index (`reports/exadt-dropwrite.md` §2, N2). -/
theorem Forgettable.inside_true_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ μ ∅ Y true v :=
  h.inside_true.change_alpha_inside

private theorem forgettable_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {vs : List Value}
    {Ys : List LftMultiset} {i : Nat} {x : Value} {y : LftMultiset}
    (h : ∀ j (hj : j < vs.length) (hj' : j < Ys.length),
      Forgettable D Δ Γ μ Α Ys[j] inside vs[j])
    (hx : Forgettable D Δ Γ μ Α y inside x) :
    ∀ j (hj : j < (vs.set i x).length) (hj' : j < (Ys.set i y).length),
      Forgettable D Δ Γ μ Α (Ys.set i y)[j] inside (vs.set i x)[j] := by
  intro j hj hj'
  rw [List.getElem_set, List.getElem_set]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij]
    exact hx
  · rw [if_neg hij, if_neg hij]
    exact h j (by simpa only [List.length_set] using hj) (by simpa only [List.length_set] using hj')

/-- **Forgettability along a write** (`reports/exadt-dropwrite.md` §2, N1): replacing a
    subvalue `old` by `new` with the same BC image and the same hidden lifetimes keeps the
    forgettability of the whole value, provided `new` is forgettable wherever `old` is. The
    chain premises of the borrows crossed keep their source image and budget, and the funded
    splits of the tuples / ADTs crossed stay funded. -/
theorem Forgettable.write {D : BC.DeclCtx} {Δ : TyVarCtx} {source target old new : Value}
    {P : PathElems} (hwrite : Write source P new target) (hread : Read source P old)
    (himg : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hsub : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool},
      Forgettable D Δ Γ μ Α Y inside old → Forgettable D Δ Γ μ Α Y inside new) :
    ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool},
      Forgettable D Δ Γ μ Α Y inside source → Forgettable D Δ Γ μ Α Y inside target := by
  induction hwrite generalizing old with
  | base hP hout =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst hold
      exact hsub hf
  | var hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      cases hf with
      | var hv' htv =>
          cases hv'
          exact .var rfl htv
      | lit hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv' | cyclicMutBorrow hv'
      | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv' | shrBorrow hv' | deadShrBorrow hv'
      | resBorrow hv' | activatedResBorrow hv' | cyclicResBorrow hv' | resLoan hv'
      | activatedResLoan hv' | cyclicResLoan hv' | box hv' | bot hv' | fnPtr hv' | tuple hv'
      | mutBorrow hv' | adt hv' | ifThenElse hv' | ghost hv' => cases hv'
  | derefBox hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | box hv' hin =>
          cases hv'
          exact .box rfl (ih hr himg hadt hret hsub hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv' | ifThenElse hv' | ghost hv' => cases hv'
  | derefMutBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      have hbc := hinner.toBC_congr hr himg
      have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
      cases hf with
      | mutBorrow hv' hch hc =>
          cases hv'
          refine .mutBorrow rfl ?_ (ih hr himg hadt hret hsub hc)
          rw [hbc]
          exact hch
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | adt hv' | ifThenElse hv' | ghost hv' => cases hv'
  | cyclicMutBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
      cases hf with
      | cyclicMutBorrow hv' hch hin =>
          cases hv'
          exact .cyclicMutBorrow rfl (hch.mono_budget (LftMultiset.count_le_of_le hhid))
            ((ih hr himg hadt hret hsub hin).mono_budget (LftMultiset.count_le_of_le hhid))
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | virtualMutLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | virtualMutLoan hv' hbc hin =>
          cases hv'
          exact .virtualMutLoan rfl hbc (ih hr himg hadt hret hsub hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | fakeMutLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | fakeMutLoan hv' hor hin =>
          cases hv'
          exact .fakeMutLoan rfl hor (ih hr himg hadt hret hsub hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | bot hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | shrLoan hv' hguard hin =>
          cases hv'
          exact .shrLoan rfl hguard (ih hr himg hadt hret hsub hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | activatedResBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
      cases hf with
      | activatedResBorrow hv' hbc hin =>
          cases hv'
          exact .activatedResBorrow rfl hbc
            ((ih hr himg hadt hret hsub hin).mono_budget (LftMultiset.count_le_of_le hhid))
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | resLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      have hbc := hinner.toBC_congr hr himg
      have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
      cases hf with
      | resLoan hv' hch hc hfut =>
          cases hv'
          refine .resLoan rfl ?_ (ih hr himg hadt hret hsub hc) hfut
          rw [hbc]
          exact hch
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | ghost hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | ghost hv' hin =>
          cases hv'
          exact .ghost rfl (ih hr himg hadt hret hsub hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' => cases hv'
  | activatedResLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
      cases hf with
      | activatedResLoan hv' hnf hbc hin =>
          cases hv'
          exact .activatedResLoan rfl hnf hbc
            ((ih hr himg hadt hret hsub hin).mono_budget (LftMultiset.count_le_of_le hhid))
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | cyclicResLoan hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      cases hf with
      | cyclicResLoan hv' hbc =>
          cases hv'
          exact .cyclicResLoan rfl hbc
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | fieldTuple hv hget hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      cases hf with
      | tuple hv' hlenY hsumY hfund hfields =>
          cases hv'
          rename_i Ys
          have hiY : _ < Ys.length := hlenY ▸ hi
          have hx := hfund _ hi hiY
          rw [hvi, ← hinner.hiddenOf_congr hr hadt hret] at hx
          refine .tuple rfl (Ys := Ys.set _ (Ys[_]'hiY)) (by rw [List.length_set, List.length_set]; exact hlenY)
            (by rw [List.set_getElem_self]; exact hsumY) (Value.funded_set hfund hx)
            (forgettable_set hfields ?_)
          have hfi := hfields _ hi hiY
          rw [hvi] at hfi
          exact ih hr himg hadt hret hsub hfi
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | fieldAdt hv hget hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      cases hf with
      | adt hv' hd hshape hlenτ hm hlenvs hclause hΓ' hlenY hconsY hnconsY hfields =>
          cases hv'
          rename_i _ _ υ' _ _ cons _ _ _ _ f _ _ _ Ys
          have hiY : _ < Ys.length := hlenY ▸ hi
          have hhid := hinner.hiddenOf_mono hr hadt.symm.subset hret.symm.le
          have hfi := hfields _ hi hiY
          rw [hvi] at hfi
          have hnew := ih hr himg hadt hret hsub hfi
          cases cons with
          | true =>
              refine .adt rfl hd hshape hlenτ hm (by rw [List.length_set]; exact hlenvs) hclause
                hΓ' (Ys := Ys.set _ (Ys[_]'hiY)) (by rw [List.length_set, List.length_set]; exact hlenY)
                (fun hc => ⟨by rw [List.set_getElem_self]; exact (hconsY hc).1,
                  Value.funded_set (hconsY hc).2 (by
                    have hx := (hconsY hc).2 _ hi hiY
                    rw [hvi, ← hinner.hiddenOf_congr hr hadt hret] at hx
                    exact hx)⟩)
                (fun hc => by cases hc) (forgettable_set hfields hnew)
          | false =>
              refine .adt rfl hd hshape hlenτ hm (by rw [List.length_set]; exact hlenvs) hclause
                hΓ' (Ys := Ys.set f (υ'.hiddenOf : LftMultiset))
                (by rw [List.length_set, List.length_set]; exact hlenY)
                (fun hc => by cases hc) (fun _ k hk hk' => ?_)
                (forgettable_set hfields (hnew.mono_budget ?_))
              · by_cases hik : f = k
                · simp only [List.getElem_set, if_pos hik]
                · simp only [List.getElem_set, if_neg hik]
                  exact hnconsY rfl k (by simpa only [List.length_set] using hk)
                    (by simpa only [List.length_set] using hk')
              · rw [hnconsY rfl _ hi hiY, hvi]
                exact LftMultiset.count_le_of_le hhid
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | ifThenElse hv hP hout hinner ih =>
      intro Γ μ Α Y inside hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | ifThenElse hv' hin hbc =>
          cases hv'
          exact .ifThenElse rfl (ih hr himg hadt hret hsub hin) hbc
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv' | ghost hv' => cases hv'

/-- A dead mutable borrow at the empty lifetime is forgettable in any plain context
    (Forgettable-DeadMutableBorrow, Fix A: only `β^? ∉ forbidden` is checked, and `ext(Γ)`
    forbids nothing). This is what ending a mutable borrow at a dead lifetime, or ending a cyclic
    mutable borrow, writes. -/
theorem Forgettable.deadMutBorrow_of_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} :
    Forgettable D Δ (.ext Γ) μ Α Y inside (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) :=
  .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)

/-- The BC forgettability premise of a reserved borrow. -/
theorem Forgettable.resBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  cases h with
  | resBorrow hv hbc =>
      cases hv
      exact hbc
  | lit hv | var hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
  | shrBorrow hv | deadShrBorrow hv | activatedResBorrow hv
  | cyclicResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | box hv | bot hv | fnPtr hv | tuple hv | mutBorrow hv | adt hv
  | ifThenElse hv | ghost hv => cases hv

/-- The BC forgettability premise of a cyclic reserved borrow. -/
theorem Forgettable.cyclicResBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)) :
    BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  cases h with
  | cyclicResBorrow hv hbc =>
      cases hv
      exact hbc
  | lit hv | var hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
  | shrBorrow hv | deadShrBorrow hv | activatedResBorrow hv
  | resBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | box hv | bot hv | fnPtr hv | tuple hv | mutBorrow hv | adt hv
  | ifThenElse hv | ghost hv => cases hv

/-- A reserved borrow made cyclic (ReorgEnd-ReservedBorrow-Cyclic) keeps the BC
    forgettability premise of the reserved borrow. -/
theorem Forgettable.cyclicResBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ Γ μ Α Y inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :=
  .cyclicResBorrow rfl h.resBorrow_inv

/-- Activating a value whose BC forgettability is that of a mutable borrow `β τ_f τ_p`:
    the activated reserved borrow's BC premise follows by BC ExtForgettable-ReservedBorrow. -/
theorem Forgettable.activatedResBorrow_of {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (hbc : BC.ExtForgettable D Δ.toBC Γ μ Α inside (.mutBorrow β τ_f τ_p))
    (hb : Forgettable D Δ Γ μ Α (v_b.hiddenOf : LftMultiset) inside v_b) :
    Forgettable D Δ Γ μ Α Y inside (.activatedResBorrow α τ_p β τ_f v_b) :=
  .activatedResBorrow rfl (.resBorrow rfl hbc) hb

/-- A reserved borrow whose returned value has the BC image of its latest promised type is
    forgotten, once returned (ReorgEnd-ReservedBorrow-Activate), as a mutable borrow: the
    chain is the single BC step of the reserved borrow's premise, and the returned value is
    forgotten by transporting the BC forgettability of its image back. -/
theorem Forgettable.mutBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : LftMultiset} {inside res allowDead : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value} {returned : Value} (hD : D.WellFormed)
    (hw : returned.WellFormed D Δ Γ Αw allowDead) (hto : returned.toBC = latestFuture τ_p τs)
    (hdist : returned.HiddenDistinct) (hY : (returned.hiddenOf : LftMultiset) ⊆ Y)
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ (.ext Γ) μ Α Y inside (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned) := by
  obtain ⟨hsub, hc⟩ := xf_mutBorrow_inv h.resBorrow_inv
  refine .mutBorrow rfl ?_ ((Forgettable.of_toBC_inside hD hw hdist hto hc).mono_budget hY)
  rw [hto]
  exact Chain.of_ext hsub

/-- The value written over a reserved borrow by ReorgEnd-ReservedBorrow-Cyclic (an activated
    reserved borrow over a cyclic reserved borrow, or the cyclic reserved borrow alone) is
    forgettable wherever the reserved borrow is. -/
theorem Forgettable.resBorrow_makeCyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : LftMultiset} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ Γ μ Α Y inside
      (if res then
        .activatedResBorrow (some α) (latestFuture τ_p τs) β τ_f
          (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
      else .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) := by
  cases res with
  | false => exact h.cyclicResBorrow_of_resBorrow
  | true =>
      exact Forgettable.activatedResBorrow_of h.resBorrow_inv
        (.cyclicResBorrow rfl h.resBorrow_inv)

/-- The value written over a reserved borrow by ReorgEnd-ReservedBorrow-Activate (the
    returned value under a mutable borrow, possibly under an activated reserved borrow) is
    forgettable wherever the reserved borrow is. -/
theorem Forgettable.resBorrow_activate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y : LftMultiset} {inside res allowDead : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value} {returned : Value} (hD : D.WellFormed)
    (hw : returned.WellFormed D Δ Γ Αw allowDead) (hto : returned.toBC = latestFuture τ_p τs)
    (hdist : returned.HiddenDistinct) (hY : (returned.hiddenOf : LftMultiset) ⊆ Y)
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ (.ext Γ) μ Α Y inside
      (if res then
        .activatedResBorrow (some α) (latestFuture τ_p τs) β τ_f
          (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned)
      else .mutBorrow ℓ β₀ β τ_f_0 τ_f returned) := by
  cases res with
  | false => exact h.mutBorrow_of_resBorrow hD hw hto hdist hY
  | true =>
      exact Forgettable.activatedResBorrow_of h.resBorrow_inv
        ((Forgettable.resBorrow (Y := _) (res := true) (α₀ := α₀) (α := α) rfl
          h.resBorrow_inv).mutBorrow_of_resBorrow hD hw hto hdist
          (by simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained]; exact fun _ => le_refl _))

end BorrowCheck.LLBCA

end
