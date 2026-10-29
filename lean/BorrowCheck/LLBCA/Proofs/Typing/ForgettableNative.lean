module

public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableInside
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews

@[expose] public section

/-! LLBCα-native transports of forgettability (`reports/exadt-dropwrite.md` §2): forgettability
is moved along value transformations without the round trip through the BC image (which is
false as soon as the value hides a lifetime). -/

namespace BorrowCheck.LLBCA

private theorem forgettable_set {D : BC.DeclCtx} {Δ : TyVarCtx} {G : Nat → BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {vs : List Value}
    {Ys Us : List (Multiset Lifetime)} {i : Nat} {x : Value}
    (h : ∀ j (hj : j < vs.length) (hj' : j < Ys.length) (hj'' : j < Us.length),
      ForgettableU D Δ (G j) μ Α Ys[j] Us[j] inside vs[j])
    (hx : ∀ (hi : i < Ys.length) (hi' : i < Us.length),
      ForgettableU D Δ (G i) μ Α Ys[i] Us[i] inside x) :
    ∀ j (hj : j < (vs.set i x).length) (hj' : j < Ys.length) (hj'' : j < Us.length),
      ForgettableU D Δ (G j) μ Α Ys[j] Us[j] inside (vs.set i x)[j] := by
  intro j hj hj' hj''
  rw [List.getElem_set]
  by_cases hij : i = j
  · rw [if_pos hij]
    subst hij
    exact hx hj' hj''
  · rw [if_neg hij]
    exact h j (by simpa only [List.length_set] using hj) hj' hj''

private theorem funded_set_eq {vs : List Value} {Ys : List (Multiset Lifetime)} {i : Nat}
    {x : Value} (h : ∀ j (hj : j < vs.length) (hj' : j < Ys.length), vs[j].hiddenOf ≤ Ys[j])
    (hi : i < vs.length) (hx : x.hiddenOf = vs[i].hiddenOf) :
    ∀ j (hj : j < (vs.set i x).length) (hj' : j < Ys.length), (vs.set i x)[j].hiddenOf ≤ Ys[j] := by
  intro j hj hj'
  rw [List.getElem_set]
  by_cases hij : i = j
  · rw [if_pos hij]
    subst hij
    rw [hx]
    exact h i hi hj'
  · rw [if_neg hij]
    exact h j (by simpa only [List.length_set] using hj) hj'

/-- **Forgettability along a write** (`reports/exadt-dropwrite.md` §2, N1): replacing a
    subvalue `old` by `new` with the same BC image and the same hidden lifetimes keeps the
    forgettability of the whole value, provided `new` is forgettable wherever `old` is. The
    chain premises of the borrows crossed keep their source image and budget, and the funded
    splits of the tuples / ADTs crossed stay funded. -/
theorem ForgettableU.write_in {D : BC.DeclCtx} {Δ : TyVarCtx} {source target old new : Value}
    {P : PathElems} {R : BC.ExtLftCtx → Prop}
    (hR : ∀ {Γ : BC.ExtLftCtx} (c : List BC.LftOptConstraint) (cons : Bool), R Γ →
      R ((Γ.extendC c).withConsumed (if cons then (Γ.extendC c).consumed else ∅)))
    (hwrite : Write source P new target) (hread : Read source P old)
    (himg : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hsub : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool},
      R Γ → ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new) :
    ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool},
      R Γ → ForgettableU D Δ Γ μ Α Y U inside source → ForgettableU D Δ Γ μ Α Y U inside target := by
  induction hwrite generalizing old with
  | base hP hout =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst hold
      exact hsub hRΓ hf
  | var hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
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
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | box hv' hin =>
          cases hv'
          exact .box rfl (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv' | ifThenElse hv' | ghost hv' => cases hv'
  | derefMutBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      have hbc := hinner.toBC_congr hr himg
      cases hf with
      | mutBorrow hv' hY₁ hcs hch hnf hc =>
          cases hv'
          refine .mutBorrow rfl hY₁ hcs ?_ ?_ (ih hr himg hadt hret hsub hRΓ hc)
          · rw [hbc]
            exact hch
          · rw [hbc]
            exact hnf
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | adt hv' | ifThenElse hv' | ghost hv' => cases hv'
  | cyclicMutBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | cyclicMutBorrow hv' hY₁ hcs hch hin =>
          cases hv'
          refine .cyclicMutBorrow rfl hY₁ hcs hch ?_
          rw [hinner.hiddenOf_congr hr hadt hret]
          exact ih hr himg hadt hret hsub hRΓ hin
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | virtualMutLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | virtualMutLoan hv' hbc hin =>
          cases hv'
          exact .virtualMutLoan rfl hbc (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | fakeMutLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | fakeMutLoan hv' hor hin =>
          cases hv'
          exact .fakeMutLoan rfl hor (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | bot hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | shrLoan hv' hguard hin =>
          cases hv'
          exact .shrLoan rfl hguard (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | activatedResBorrow hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | activatedResBorrow hv' hbc hin =>
          cases hv'
          exact .activatedResBorrow rfl hbc (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | resLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      have hbc := hinner.toBC_congr hr himg
      cases hf with
      | resLoan hv' hY₁ hcs hch hnf hc hfut =>
          cases hv'
          refine .resLoan rfl hY₁ hcs ?_ ?_ (ih hr himg hadt hret hsub hRΓ hc) hfut
          · rw [hbc]
            exact hch
          · rw [hbc]
            exact hnf
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | ghost hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | ghost hv' hin =>
          cases hv'
          exact .ghost rfl (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' => cases hv'
  | activatedResLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | activatedResLoan hv' hnf hbc hin =>
          cases hv'
          exact .activatedResLoan rfl hnf hbc (ih hr himg hadt hret hsub hRΓ hin)
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | cyclicResLoan hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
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
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      cases hf with
      | tuple hv' hlenY hsumY hfund hlenU hsumU hUs hfields =>
          cases hv'
          rename_i Ys Us
          have hfi : ∀ (hiY : _ < Ys.length) (hiU : _ < Us.length), _ :=
            fun hiY hiU => hfields _ hi hiY hiU
          refine .tuple rfl (by rw [List.length_set]; exact hlenY) hsumY
            (funded_set_eq hfund hi (by rw [hinner.hiddenOf_congr hr hadt hret, hvi]))
            (by rw [List.length_set]; exact hlenU) hsumU hUs
            (forgettable_set hfields (fun hiY hiU => ?_))
          have hfi' := hfi hiY hiU
          rw [hvi] at hfi'
          exact ih hr himg hadt hret hsub hRΓ hfi'
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | mutBorrow hv' | adt hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | fieldAdt hv hget hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      cases hf with
      | adt hv' hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs
          hfields =>
          cases hv'
          rename_i _ _ υ' _ _ cons _ _ _ _ f _ _ _ _ Ys Us
          have hhid := (hinner.hiddenOf_congr hr hadt hret).trans
            (congrArg Value.hiddenOf hvi).symm
          refine .adt rfl hd hshape hlenτ hm (by rw [List.length_set]; exact hlenvs) hclause
            hnil hγ hγcs hΓ' (by rw [List.length_set]; exact hlenY) (by rw [List.length_set]; exact hlenU)
            (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, funded_set_eq (hconsY hc).2.2 hi hhid⟩)
            (fun hc k hk hk' => ?_) hUs (forgettable_set hfields (fun hiY hiU => ?_))
          · rw [hnconsY hc k (by simpa only [List.length_set] using hk) hk', List.getElem_set]
            by_cases hik : f = k
            · rw [if_pos hik]
              subst hik
              exact hhid.symm
            · rw [if_neg hik]
          · have hfi := hfields _ hi hiY hiU
            rw [hvi] at hfi
            exact ih hr himg hadt hret hsub (by rw [hΓ']; exact hR _ cons hRΓ) hfi
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv'
      | ifThenElse hv' | ghost hv' => cases hv'
  | ifThenElse hv hP hout hinner ih =>
      intro Γ μ Α Y U inside hRΓ hf
      subst_vars
      have hr := hread.after_child rfl
      cases hf with
      | ifThenElse hv' hin hbc =>
          cases hv'
          exact .ifThenElse rfl (ih hr himg hadt hret hsub hRΓ hin) hbc
      | lit hv' | var hv' | deadMutBorrow hv' | mutLoan hv' | cyclicMutLoan hv'
      | cyclicMutBorrow hv' | virtualMutLoan hv' | fakeMutLoan hv' | shrLoan hv'
      | shrBorrow hv' | deadShrBorrow hv' | resBorrow hv' | activatedResBorrow hv'
      | cyclicResBorrow hv' | resLoan hv' | activatedResLoan hv' | cyclicResLoan hv'
      | box hv' | bot hv' | fnPtr hv' | tuple hv' | mutBorrow hv' | adt hv' | ghost hv' => cases hv'

/-- `ForgettableU.write_in` with no restriction on the contexts. -/
theorem ForgettableU.write {D : BC.DeclCtx} {Δ : TyVarCtx} {source target old new : Value}
    {P : PathElems} (hwrite : Write source P new target) (hread : Read source P old)
    (himg : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hsub : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool},
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (h : ForgettableU D Δ Γ μ Α Y U inside source) : ForgettableU D Δ Γ μ Α Y U inside target :=
  ForgettableU.write_in (R := fun _ => True) (fun _ _ _ => trivial) hwrite hread himg hadt hret
    (fun _ hf => hsub hf) trivial h

/-- `ForgettableU.write_in` in contexts binding and consuming nothing: Forgettable keeps the
    context of a value for its parts, and the field contexts of Forgettable-Adt consume at most
    the context's consumed lifetimes. -/
theorem ForgettableU.write_extLike {D : BC.DeclCtx} {Δ : TyVarCtx} {source target old new : Value}
    {P : PathElems} (hwrite : Write source P new target) (hread : Read source P old)
    (himg : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hsub : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool},
      Γ.exists = ∅ → Γ.consumed = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (hΓe : Γ.exists = ∅) (hΓc : Γ.consumed = ∅)
    (h : ForgettableU D Δ Γ μ Α Y U inside source) : ForgettableU D Δ Γ μ Α Y U inside target := by
  refine ForgettableU.write_in (R := fun Γ => Γ.exists = ∅ ∧ Γ.consumed = ∅) ?_ hwrite hread himg
    hadt hret (fun hR hf => hsub hR.1 hR.2 hf) ⟨hΓe, hΓc⟩ h
  intro Γ c cons hR
  constructor
  · simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hR.1]
  · cases cons with
    | true => simp [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hR.2]
    | false => simp [BC.ExtLftCtx.withConsumed]

/-- `ForgettableU.inside_true` at `U = Y`. -/
theorem Forgettable.inside_true {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) :
    Forgettable D Δ Γ μ Α Y true v :=
  ForgettableU.inside_true h

/-- `ForgettableU.write` at `U = Y`. -/
theorem Forgettable.write {D : BC.DeclCtx} {Δ : TyVarCtx} {source target old new : Value}
    {P : PathElems} (hwrite : Write source P new target) (hread : Read source P old)
    (himg : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hsub : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool},
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} (h : Forgettable D Δ Γ μ Α Y inside source) :
    Forgettable D Δ Γ μ Α Y inside target :=
  ForgettableU.write hwrite hread himg hadt hret hsub h

/-- A dead mutable borrow at the empty lifetime is forgettable in any plain context
    (Forgettable-DeadMutableBorrow, Fix A: only `β^? ∉ forbidden` is checked, and `ext(Γ)`
    forbids nothing). This is what ending a mutable borrow at a dead lifetime, or ending a cyclic
    mutable borrow, writes. -/
theorem Forgettable.deadMutBorrow_of_ext {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} :
    Forgettable D Δ (.ext Γ) μ Α Y inside (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηs) :=
  .deadMutBorrow rfl (BC.ExtLftCtx.notForbidden_ext _ _)

/-- The premises of a reserved borrow's forgettability (Forgettable-ReservedBorrow):
    `chain_forget` of its image, `resBorrow α latest β τ_f` when `res = true` and
    `&β mut τ_f latest` when `res = false`. -/
theorem ForgettableU.resBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    (res = true →
      chainForget D Δ Γ μ Α U inside (.resBorrow (some α) (latestFuture τ_p τs) β τ_f)) ∧
    (res = false →
      chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f (latestFuture τ_p τs))) := by
  cases h with
  | resBorrow hv hbcT hbcF =>
      cases hv
      exact ⟨hbcT, hbcF⟩
  | lit hv | var hv | deadMutBorrow hv | mutLoan hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
  | shrBorrow hv | deadShrBorrow hv | activatedResBorrow hv
  | cyclicResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | box hv | bot hv | fnPtr hv | tuple hv | mutBorrow hv | adt hv
  | ifThenElse hv | ghost hv => cases hv

/-- `ForgettableU.resBorrow_inv` at `U = Y`. -/
theorem Forgettable.resBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    (res = true →
      chainForget D Δ Γ μ Α Y inside (.resBorrow (some α) (latestFuture τ_p τs) β τ_f)) ∧
    (res = false →
      chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f (latestFuture τ_p τs))) :=
  ForgettableU.resBorrow_inv h

/-- The BC forgettability premise of a cyclic reserved borrow. -/
theorem ForgettableU.cyclicResBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)) :
    chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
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

/-- `ForgettableU.cyclicResBorrow_inv` at `U = Y`. -/
theorem Forgettable.cyclicResBorrow_inv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : Forgettable D Δ Γ μ Α Y inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)) :
    chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f (latestFuture τ_p τs)) :=
  ForgettableU.cyclicResBorrow_inv h

/-- `chain_forget` is closed under a step of the chain context prepended to its chain (the
    step binds nothing). -/
theorem chainForget.cons {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ₀ τ : BC.Value} (hstep : BC.ExtSubtype D Δ.toBC Γ Α .regular τ₀ τ)
    (h : chainForget D Δ Γ μ Α Y inside τ) :
    chainForget D Δ Γ μ Α Y inside τ₀ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ', hY, hc, Chain.cons hstep hch, hf⟩

/-- `chain_forget` in `ext(Γ)` is closed under BC subtyping on the left. -/
theorem chainForget.of_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ₀ τ : BC.Value} (hsub : BC.Subtype D Δ.toBC Γ Α τ₀ τ)
    (h : chainForget D Δ (.ext Γ) μ Α Y inside τ) :
    chainForget D Δ (.ext Γ) μ Α Y inside τ₀ :=
  h.cons hsub.toExt

/-- `chain_forget` of a mutable-borrow image from that of the reserved-borrow image it is
    below: the chain is prefixed by ExtSubtype-ReservedBorrow-Right
    (`&β mut τ_f τ_p ≤ resBorrow α τ_p β τ_f`, with `α` and `β` not forbidden). -/
theorem chainForget.mutBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (h : chainForget D Δ Γ μ Α Y inside (.resBorrow α τ_p β τ_f)) :
    chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f τ_p) := by
  exact h.cons (.resBorrowRight rfl rfl hnf)

/-- A reserved borrow is forgettable as the mutable borrow `&β mut τ_f latest(τ_p, τ⃗)` it
    stands for: directly when `res = false`, through `chainForget.mutBorrow_of_resBorrow` when
    `res = true` (the reservation lifetime `α` and `β` not forbidden). -/
theorem ForgettableU.resBorrow_mutBorrowImage {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : ForgettableU D Δ Γ μ Α Y U inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  cases res with
  | false => exact h.resBorrow_inv.2 rfl
  | true => exact (h.resBorrow_inv.1 rfl).mutBorrow_of_resBorrow (hnf rfl)

/-- `ForgettableU.resBorrow_mutBorrowImage` at `U = Y`. -/
theorem Forgettable.resBorrow_mutBorrowImage {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f (latestFuture τ_p τs)) :=
  ForgettableU.resBorrow_mutBorrowImage hnf h

/-- A reserved borrow made cyclic (ReorgEnd-ReservedBorrow-Cyclic) keeps the
    forgettability of the mutable borrow the reserved borrow stands for. -/
theorem ForgettableU.cyclicResBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : ForgettableU D Δ Γ μ Α Y U inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    ForgettableU D Δ Γ μ Α Y U inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :=
  .cyclicResBorrow rfl (h.resBorrow_mutBorrowImage hnf)

/-- `ForgettableU.cyclicResBorrow_of_resBorrow` at `U = Y`. -/
theorem Forgettable.cyclicResBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ Γ μ Α Y inside (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :=
  ForgettableU.cyclicResBorrow_of_resBorrow hnf h

/-- `chain_forget` of a reserved-borrow image from that of the mutable-borrow image it
    stands for, when the reservation lifetime `α` is dead: the chain is prefixed by
    ExtSubtype-ReservedBorrow-Activate. Without `α` dead this is FALSE (session 2026-10-27u: a
    chain from `&β mut τ_f τ_p` may fold the content `τ_p` binding a lifetime before forgetting,
    which no chain from `resBorrow α τ_p β τ_f` can replay — its content steps are sealed). -/
theorem chainForget.resBorrow_of_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (hdead : BC.LftDead Γ.ctx α) (hnf : Γ.NotForbidden β)
    (h : chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f τ_p)) :
    chainForget D Δ Γ μ Α Y inside (.resBorrow α τ_p β τ_f) := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ', hY, hc, Chain.cons (.resBorrowActivate rfl rfl (by decide) hdead hnf) hch,
    hf⟩

/-- Activating a value whose `chain_forget` is that of a mutable borrow `β τ_f τ_p`, with a
    dead reservation lifetime `α`: the activated reserved borrow's premise follows by
    `chainForget.resBorrow_of_mutBorrow`. -/
theorem ForgettableU.activatedResBorrow_of {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (hdead : BC.LftDead Γ.ctx α) (hnf : Γ.NotForbidden β)
    (hbc : chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f τ_p))
    (hb : ForgettableU D Δ Γ μ Α Y U inside v_b) :
    ForgettableU D Δ Γ μ Α Y U inside (.activatedResBorrow α τ_p β τ_f v_b) :=
  .activatedResBorrow rfl (hbc.resBorrow_of_mutBorrow hdead hnf) hb

/-- `ForgettableU.activatedResBorrow_of` at `U = Y`. -/
theorem Forgettable.activatedResBorrow_of {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v_b : Value}
    (hdead : BC.LftDead Γ.ctx α) (hnf : Γ.NotForbidden β)
    (hbc : chainForget D Δ Γ μ Α Y inside (.mutBorrow β τ_f τ_p))
    (hb : Forgettable D Δ Γ μ Α Y inside v_b) :
    Forgettable D Δ Γ μ Α Y inside (.activatedResBorrow α τ_p β τ_f v_b) :=
  ForgettableU.activatedResBorrow_of hdead hnf hbc hb

/-- A reserved borrow whose returned value has the BC image of its latest promised type is
    forgotten, once returned (ReorgEnd-ReservedBorrow-Activate), as a mutable borrow: the
    chain is the single BC step of the reserved borrow's premise, and the returned value is
    forgotten by transporting the BC forgettability of its image back. The returned value's
    hidden lifetimes are funded by `H`, apart from the budget `Y` the reserved borrow's chain
    binds (a single budget for both is FALSE, `ChainTransport`, TransportChainForget.lean).
    The proof is N3 at the mutable borrow (`ChainTransportW.mutBorrow` with the global
    `chainTransportW`), whose side conditions are the hypotheses: the well-formedness of the
    mutable borrow (at `Αw`, retargeted into `Α` with witnesses outside `S`), the budget `Y` of
    hidden lifetimes and `Α`, `μ^?` not hidden (`HiddenBudget`), the lifetimes read in the
    mutable borrow not hidden (`TransportSide`), and the hidden lifetimes of `returned` hidden. -/
theorem Forgettable.mutBorrow_of_resBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y H : Multiset Lifetime} {inside res allowDead : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value} {returned : Value} {S : Finset Lifetime} (hD : D.WellFormed)
    (hw : (Value.mutBorrow ℓ β₀ β τ_f_0 τ_f returned).WellFormed D Δ Γ Αw allowDead)
    (hto : returned.toBC = latestFuture τ_p τs)
    (hdist : returned.HiddenDistinct) (hH : returned.hiddenOf ≤ H)
    (hret : AlphaRetargetHidden Γ S Αw Α) (hS : ∀ a ∈ H + Y, a ∈ S)
    (hSv : ∀ a ∈ returned.hiddenOf, a ∈ S) (hHH : ∀ a ∈ returned.hiddenOf, a ∈ Γ.hidden)
    (hb : HiddenBudget Γ μ Α Y) (hside : TransportSide Γ (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned))
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ (.ext Γ) μ Α (H + Y) inside (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned) := by
  have hc : chainForget D Δ (.ext Γ) μ Α Y inside
      (Value.mutBorrow ℓ β₀ β τ_f_0 τ_f returned).toBC := by
    rw [Value.toBC, hto]
    exact h.resBorrow_mutBorrowImage
      (fun _ => ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩)
  have hhid : (Value.mutBorrow ℓ β₀ β τ_f_0 τ_f returned).hiddenOf = returned.hiddenOf := by
    simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]
  have hdist' : (Value.mutBorrow ℓ β₀ β τ_f_0 τ_f returned).HiddenDistinct := by
    simpa [Value.HiddenDistinct, Value.hiddenAdtM] using hdist
  exact chainTransportW hD _ _ (Nat.lt_succ_self _) μ Α Αw S H Y inside allowDead hw hret hS
    (by rw [hhid]; exact hSv) (by rw [hhid]; exact hHH) hb hside
    (by rw [hhid]; exact (Multiset.sub_le_self _ _).trans hH) hdist' hc

/-- The value written over a reserved borrow by ReorgEnd-ReservedBorrow-Cyclic (an activated
    reserved borrow over a cyclic reserved borrow, or the cyclic reserved borrow alone) is
    forgettable wherever the reserved borrow is. -/
theorem ForgettableU.resBorrow_makeCyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : ForgettableU D Δ Γ μ Α Y U inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    ForgettableU D Δ Γ μ Α Y U inside
      (if res then
        .activatedResBorrow (some α) (latestFuture τ_p τs) β τ_f
          (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
      else .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) := by
  cases res with
  | false => exact h.cyclicResBorrow_of_resBorrow hnf
  | true =>
      exact .activatedResBorrow rfl (h.resBorrow_inv.1 rfl) (h.cyclicResBorrow_of_resBorrow hnf)

/-- `ForgettableU.resBorrow_makeCyclic` at `U = Y`. -/
theorem Forgettable.resBorrow_makeCyclic {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside res : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value}
    (hnf : res = true → Γ.NotForbidden (some α) ∧ Γ.NotForbidden β)
    (h : Forgettable D Δ Γ μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ Γ μ Α Y inside
      (if res then
        .activatedResBorrow (some α) (latestFuture τ_p τs) β τ_f
          (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs)
      else .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :=
  ForgettableU.resBorrow_makeCyclic hnf h

/-- The value written over a reserved borrow by ReorgEnd-ReservedBorrow-Activate (the
    returned value under a mutable borrow, possibly under an activated reserved borrow) is
    forgettable wherever the reserved borrow is, with the returned value's hidden lifetimes
    funded by `H` apart from the reserved borrow's budget `Y` (side conditions of
    `Forgettable.mutBorrow_of_resBorrow`). -/
theorem Forgettable.resBorrow_activate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {μ : Option Lifetime} {Α Αw : BC.LftSet} {Y H : Multiset Lifetime} {inside res allowDead : Bool} {ℓ : LoanId}
    {α₀ α β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value}
    {τs : List BC.Value} {returned : Value} {S : Finset Lifetime} (hD : D.WellFormed)
    (hw : (Value.mutBorrow ℓ β₀ β τ_f_0 τ_f returned).WellFormed D Δ Γ Αw allowDead)
    (hto : returned.toBC = latestFuture τ_p τs)
    (hdist : returned.HiddenDistinct) (hH : returned.hiddenOf ≤ H)
    (hret : AlphaRetargetHidden Γ S Αw Α) (hS : ∀ a ∈ H + Y, a ∈ S)
    (hSv : ∀ a ∈ returned.hiddenOf, a ∈ S) (hHH : ∀ a ∈ returned.hiddenOf, a ∈ Γ.hidden)
    (hb : HiddenBudget Γ μ Α Y) (hside : TransportSide Γ (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned))
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)) :
    Forgettable D Δ (.ext Γ) μ Α (H + Y) inside
      (if res then
        .activatedResBorrow (some α) (latestFuture τ_p τs) β τ_f
          (.mutBorrow ℓ β₀ β τ_f_0 τ_f returned)
      else .mutBorrow ℓ β₀ β τ_f_0 τ_f returned) := by
  cases res with
  | false => exact h.mutBorrow_of_resBorrow hD hw hto hdist hH hret hS hSv hHH hb hside
  | true =>
      exact .activatedResBorrow rfl
        ((h.resBorrow_inv.1 rfl).mono_budget (Multiset.le_add_left Y H))
        (h.mutBorrow_of_resBorrow hD hw hto hdist hH hret hS hSv hHH hb hside)

end BorrowCheck.LLBCA

end
