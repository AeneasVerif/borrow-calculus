module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

public import BorrowCheck.BC.Proofs.HR.LCv
@[expose] public section

namespace BorrowCheck.BC


/-- Constructor-sensitive shared observation heads, including reserved future
    and borrow views but excluding opaque ended borrows. -/
def Value.ConstructorHead : Value → Prop
  | .mutLoan none τ | .shrLoan _ τ => τ.ConstructorHead
  | .resLoan _ _ _ none τ => τ.ConstructorHead
  | .resBorrow _ _ (some _) _ => True
  | τ => τ.ObservationHead

private theorem Value.ConstructorHead.resLoan_inner {α β : Option LftVar} {p c f : Value}
    (h : (Value.resLoan α p c β f).ConstructorHead) :
    (Value.mutLoan β f).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

private theorem Value.ConstructorHead.resBorrow_inner {α β : Option LftVar} {p f : Value}
    (h : (Value.resBorrow α p β f).ConstructorHead) :
    (Value.mutBorrow β f p).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

theorem ConstructorRefines.eq_of_not_head
    {D : DeclCtx} {old new : Value} (h : ConstructorRefines D old new)
    (hn : ¬ old.ConstructorHead) : new = old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      simp only [Value.ConstructorHead, Value.ObservationHead, not_true_eq_false] at hn
  case h_4 =>
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_5 =>
      obtain ⟨rfl, h⟩ := h
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_9 =>
      obtain ⟨rfl, rfl, rfl, h⟩ := h
      have he := h.eq_of_not_head hn
      cases he
      rfl
  case h_10 =>
      simp only [Value.ConstructorHead, not_true_eq_false] at hn
  case h_11 => exact h
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem ConstructorRefines.head_of_ne
    {D : DeclCtx} {old new : Value} (h : ConstructorRefines D old new)
    (hne : new ≠ old) : old.ConstructorHead := by
  by_contra hn
  exact hne (h.eq_of_not_head hn)

private theorem toFree?_none : LftVar.toFree? none = none := rfl

private theorem Value.constructorHead_of_observed
    {Γ : LftCtx} {v : Value} (hl : v.AllValidLifetimes Γ)
    (hh : LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs)) : v.ConstructorHead := by
  classical
  cases v with
  | box | tuple | adt | cons => trivial
  | mutBorrow α p c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | shrBorrow α c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | mutLoan α c =>
      cases α with
      | none =>
          apply Value.constructorHead_of_observed hl.unfoldStep.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using hh
      | some α =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some α)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | shrLoan α c =>
      apply Value.constructorHead_of_observed (v := c) hl.unfoldStep.2
      simpa only [LLBCA.sharedAdtHead, accessFields] using hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          apply Value.constructorHead_of_observed (v := f) hl.unfoldStep.2.2.2.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using hh
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp)
          rcases hh with hh | ⟨kind, γ, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | resBorrow α p β f =>
      cases β with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, γ, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.empty, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | lit | var | bot | symbolic | ifThenElse | fnPtr =>
      rcases hh with hh | ⟨kind, β, vs, hh⟩
      · cases hh
      · cases hh
termination_by sizeOf v

private theorem Value.constructorHead_observed
    {Γ : LftCtx} {v : Value} (hl : v.AllValidLifetimes Γ)
    (hh : v.ConstructorHead) :
    LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs) := by
  classical
  cases v with
  | mutLoan α c =>
      cases α with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using
            Value.constructorHead_observed hl.unfoldStep.2 hh
      | some => exact hh.elim
  | shrLoan α c =>
      simpa only [LLBCA.sharedAdtHead, accessFields] using
        Value.constructorHead_observed hl.unfoldStep.2 hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.empty, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.empty, ↓reduceIte] using
            Value.constructorHead_observed (v := f) hl.unfoldStep.2.2.2.2 hh
      | some => exact hh.elim
  | resBorrow α p β f =>
      cases β with
      | none => exact hh.elim
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp)
          exact .inr ⟨2, LftVar.toFree? (some β), [p],
            by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
      exact SharedSubtype.observed_head (D := .empty) (Δ := .empty) hh hl (.refl rfl)
termination_by sizeOf v

private theorem SharedSubtype.constructor_observed
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    LLBCA.sharedAdtHead Γ source = true ∨
      ∃ kind α vs, accessFields kind Γ source = some (α, vs) := by
  rcases target.constructorHead_observed hl hh with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (LLBCA.sharedAdtHead_back h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

theorem SharedSubtype.constructor_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target) :
    ∀ {α : Option LftVar} {inner : Value}, source = .mutLoan α inner →
      target.AllValidLifetimes Γ → target.ConstructorHead →
      LftDead Γ (LftVar.toFree? α) := by
  intro α inner hs hl hh
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, β, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_resLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    {α β : Option LftVar} {p c f : Value}
    (hs : source = .resLoan α p c β f)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    LftDead Γ (LftVar.toFree? β) := by
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hh with ho | ⟨kind, γ, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hsl : source.AllValidLifetimes Γ)
    (htl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    source.ConstructorHead :=
  Value.constructorHead_of_observed hsl (h.constructor_observed htl hh)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- A type whose accessible root is blocked has no constructor-sensitive head. -/
private theorem extAccessBlocked_not_constructorHead {Γ : BC.LftCtx} {checkCurrent : Bool} :
    ∀ {τ : BC.Value}, extAccessBlocked Γ checkCurrent τ → τ.AllValidLifetimes Γ →
      τ.ConstructorHead → False
  | .mutLoan none τ, hb, hl, hh =>
      extAccessBlocked_not_constructorHead (hb .empty) hl.unfoldStep.2 hh
  | .shrLoan _ τ, hb, hl, hh =>
      extAccessBlocked_not_constructorHead (τ := τ) hb hl.unfoldStep.2 hh
  | .resLoan _ _ _ none f, hb, hl, hh =>
      extAccessBlocked_not_constructorHead (hb.2 .empty) hl.unfoldStep.2.2.2.2 hh
  | .resBorrow _ _ (some _) _, hb, hl, _ =>
      BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.2.1 (by simp) hb
  | .mutBorrow (some _) _ _, hb, hl, _ =>
      BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp) hb
  | .shrBorrow (some _) _, hb, hl, _ =>
      BC.LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp) hb
  | .box _, hb, _, _ | .tuple _, hb, _, _ | .adt .., hb, _, _ | .cons .., hb, _, _ => hb
  | .mutLoan (some _) _, _, _, hh | .resLoan _ _ _ (some _) _, _, _, hh
  | .resBorrow _ _ none _, _, _, hh | .mutBorrow none _ _, _, _, hh
  | .shrBorrow none _, _, _, hh | .lit .., _, _, hh | .var .., _, _, hh | .bot .., _, _, hh
  | .symbolic .., _, _, hh | .ifThenElse .., _, _, hh | .fnPtr .., _, _, hh => hh

/-- A mutable loan seen through extended subtyping in a live shared mode as a
    constructor-sensitive head has a dead lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.constructor_mutLoan_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {β : Option Lifetime} {τ σ : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ) σ)
    (hl : σ.AllValidLifetimes Γ) (hh : σ.ConstructorHead) : BC.LftDead Γ β := by
  by_contra hd
  refine extAccessBlocked_not_constructorHead
    (extAccessBlocked_transport hm true h ?_) hl hh
  simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift]
  exact fun hdead => (hd hdead).elim

/-- A reserved loan seen through extended subtyping in a live shared mode as a
    constructor-sensitive head has a dead future lifetime. -/
theorem _root_.BorrowCheck.BC.ExtSubtype.constructor_resLoan_dead
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m) {α β : Option Lifetime} {p c f σ : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.resLoan α p c β f) σ)
    (hl : σ.AllValidLifetimes Γ) (hh : σ.ConstructorHead) : BC.LftDead Γ β := by
  by_contra hd
  refine extAccessBlocked_not_constructorHead
    (extAccessBlocked_transport hm false h ?_) hl hh
  simp only [extAccessBlocked, BC.LftVar.toFree?_monadLift, Bool.false_eq_true, if_false,
    true_and]
  exact fun hdead => (hd hdead).elim

theorem SharedSubtypeVT.constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {Α : BC.LftSet} {allow : Bool} {e : PathElem} {child : Value},
      ExtModeLive Γ m →
      v.preparationChild = some (e, child) →
      v.WellFormed D Δ Γ Α allow → v.AllValidLifetimes Γ →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ m child τ := by
  induction h with
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | virtualMutLoan hv hle hmem hs =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      exact (not_dead_of_live_le hvl.1 hle (hs.constructor_mutLoan_dead hm htl hh)).elim
  | virtualMutLoanExists hv hρ hle hmem hs =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      exact (hm.2 _ rfl (BC.LftDead.leDead (hs.constructor_mutLoan_dead hm htl hh) hle)).elim
  | fakeMutLoan hv ht hle hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      rename_i α β inner τ'
      cases β with
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          rw [hm.1.strict_eq] at hs
          exact .mutLoanRight rfl hs
  | fakeMutLoanExists hv ht hρ hle hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      rename_i ρ α β inner τ'
      cases β with
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          exact .mutLoanRight rfl hs
  | shrLoan hv ht hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact .shrLoanRight rfl hs
  | mutLoanRight ht hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      cases ht
      rename_i α inner
      cases α with
      | none =>
          exact .mutLoanRight rfl
            (ih (ExtModeLive.sharedStrict _) hdesc hw hvl htl.unfoldStep.2 hh)
      | some α => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      cases ht
      exact .shrLoanRight rfl (ih hm hdesc hw hvl htl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih hm hdesc hw hvl (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      cases ht
      exact .resBorrowRight rfl
        (ih hm hdesc hw hvl (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
  | mutLoanRightExists ht hρ hs hb ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists: the intermediate type
      -- `τ₁` of the view is only related to the constructor-sensitive target by
      -- extended subtyping, so the induction hypothesis (which needs `τ₁` to be a
      -- valid constructor-sensitive head) does not apply; needs "an extended subtype
      -- of a constructor-sensitive head in a live shared mode is one, or a dead loan".
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro Α allow e child hm hdesc hw hvl htl hh
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists): the intermediate type
      -- `τ₁` of the view is only related to the constructor-sensitive target by
      -- extended subtyping, so the induction hypothesis (which needs `τ₁` to be a
      -- valid constructor-sensitive head) does not apply; needs "an extended subtype
      -- of a constructor-sensitive head in a live shared mode is one, or a dead loan".
      sorry
  | botBot hv ht hc | bot ht hc =>
      intro Α allow e child hm hdesc hw hvl htl hh
      cases ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | lit | var | tuple | mutBorrow | mutBorrowExists | cyclicMutBorrow | cyclicMutBorrowExists
  | deadMutBorrow | deadMutBorrowExists | shrBorrow | deadShrBorrow | mutLoan | mutLoanExists
  | cyclicMutLoan | box | adt | adtView | cons | fnPtr | symbolicElim | symbolicSubtype
  | ifThenElseTrue | ifThenElseFalse
  | resLoan | resLoanExists | resBorrow | resBorrowExists | cyclicResLoan | cyclicResLoanExists
  | cyclicResBorrow | cyclicResBorrowExists | activatedResLoan | activatedResBorrow
  | activatedResLoanSkip | activatedResBorrowSkip | ghost =>
      intro Α allow e child hm hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, reduceCtorEq] at hdesc

theorem SharedSubtypeVT.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      ExtModeLive Γ m →
      v = .cyclicMutLoan vis ℓ Α_c α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m future τ := by
  induction h with
  | cyclicMutLoan hv hmem hs =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases hv
      cases he
      have hb := BC.ExtSubtype.shared_change_alpha BC.ExtSubtypeMode.isShared_sharedStrict
        (BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
          (hw.2.2.1.mem_subtype hmem)) ∅
      refine BC.ExtSubtype.trans_ext ?_ hs
      refine .sharedMutLoanRight rfl rfl hm.1 (BC.ExtLftCtx.notForbidden_ext _ _) ?_
      rw [BC.ExtLftCtx.seal_kill_ext]
      exact hb.mono_ext hD (BC.Ctx.Le.kill_self _ _) hw.2.2.2.1
  | mutLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          refine .sharedMutLoanRight rfl rfl hm.1 (BC.ExtLftCtx.notForbidden_ext _ _) ?_
          rw [BC.ExtLftCtx.seal_kill_ext]
          exact ih (ExtModeLive.sharedStrict _) he hw hD hl.unfoldStep.2 hh
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases ht
      refine .shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_
      rw [BC.ExtLftCtx.restrict_ext]
      exact (ih hm he hw hD hl.unfoldStep.2 hh).shared_change_alpha hm.1 _
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases ht
      exact BC.ExtSubtype.trans_ext
        (ih hm he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl hm.1.ne_fnptr hd (BC.ExtLftCtx.notForbidden_ext _ _)
          (BC.ExtLftCtx.noForbidden_ext _ _) (BC.ExtLftCtx.noForbidden_ext _ _) hpc hcf)
  | resBorrowRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases ht
      exact BC.ExtSubtype.trans_ext
        (ih hm he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (.resBorrowRight rfl rfl
          ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩)
  | mutLoanRightExists ht hρ hs hb ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists: the induction
      -- hypothesis at the intermediate type `τ₁` needs `τ₁` to be a valid
      -- constructor-sensitive head, which extended subtyping into the target does not
      -- give (see `constructor_child`).
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists): the induction
      -- hypothesis at the intermediate type `τ₁` needs `τ₁` to be a valid
      -- constructor-sensitive head, which extended subtyping into the target does not
      -- give (see `constructor_child`).
      sorry
  | bot ht hc =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv | botBot hv
  | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | resLoan hv | resLoanExists hv | resBorrow hv | resBorrowExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | ghost hv =>
      intro vis ℓ Α_c α future suffix Α allow hm he hw hD hl hh
      subst hv
      cases he

def Value.reservedViewBase : Value → Option BC.Value
  | .resBorrow _ _ α₀ _ p _ β₀ _ f₀ _ => some (.resBorrow (some α₀) p (some β₀) f₀)
  | .cyclicResBorrow _ _ β₀ _ f₀ _ p _ => some (.mutBorrow (some β₀) f₀ p)
  | _ => none

theorem SharedSubtypeVT.reservedViewBase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} {τ : BC.Value} {Α : BC.LftSet} {allow : Bool}
    (he : v.reservedViewBase = some τ) (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeVT D Δ Γ m v τ := by
  cases v with
  | ifThenElse => cases he
  | resBorrow =>
      cases Option.some.inj he
      exact .resBorrow rfl (.refl rfl) (.refl rfl) List.mem_cons_self
        (BC.ExtSubtype.refl_ext _) (BC.ExtSubtype.refl_ext _)
  | cyclicResBorrow =>
      cases Option.some.inj he
      exact .cyclicResBorrow rfl rfl (.refl rfl) List.mem_cons_self
        (BC.ExtSubtype.refl_ext _) (BC.ExtSubtype.refl_ext _)
  | lit | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan
  | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow | adt | bot | fnPtr
  | ghost => cases he

theorem SharedSubtypeVT.reserved_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {base : BC.Value} {Α : BC.LftSet} {allow : Bool},
      ExtModeLive Γ m →
      v.reservedViewBase = some base → v.WellFormed D Δ Γ Α allow →
      D.WellFormed → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m base τ := by
  induction h with
  | resBorrow hv hα hβ hmem hf hs =>
      intro base Α allow hm he hw hD hl hh
      subst hv
      cases Option.some.inj he
      have hp := BC.ExtSubtype.regular_to_shared hm.1.strict_isShared
        (hw.2.2.2.2.1.mem_subtype hmem)
      refine BC.ExtSubtype.trans_ext ?_ hs
      refine .resBorrow rfl rfl hα hβ ⟨BC.ExtLftCtx.notForbidden_ext _ _,
        BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
        BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_ ?_
      · rw [BC.ExtLftCtx.seal_ext]
        exact hp.shared_change_alpha hm.1.strict_isShared _
      · rw [BC.ExtLftCtx.seal_ext]
        exact hf
  | cyclicResBorrow hv ht hβ hmem hf hs =>
      intro base Α allow hm he hw hD hl hh
      subst hv; subst ht
      cases Option.some.inj he
      have hp := BC.ExtSubtype.regular_to_shared hm.1.strict_isShared
        (hw.2.2.2.2.1.mem_subtype hmem)
      refine .mutBorrow rfl rfl hβ ⟨BC.ExtLftCtx.notForbidden_ext _ _,
        BC.ExtLftCtx.notForbidden_ext _ _⟩ ?_ ?_
      · rw [BC.ExtLftCtx.seal_ext]
        exact hf
      · exact (BC.ExtSubtype.trans_ext (hp.shared_change_alpha hm.1.strict_isShared ∅)
          hs).shared_change_alpha hm.1.strict_isShared _
  | resBorrowExists hv hρ hα hβ hmem hc hs =>
      intro base Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Exists: relate the stored base
      -- `res-borrow(α₀, τ_p, β₀, τ_f,0)` to the view `res-borrow(α', τ_view, β', τ'_f)`
      -- by ExtSubtype-Shared-ReservedBorrow-Exists (`ρ ≤ α'`, `β₀ ≥ β'`), which needs
      -- `compat(τ_p, τ_view)` from the stored sequence.
      sorry
  | cyclicResBorrowExists hv ht hρ hβ hmem hc hs =>
      intro base Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-CyclicReservedBorrow-Exists: the premise relates
      -- `mut-borrow(β₀, τ_f,0, τ_view)` to the target; the stored base has the current
      -- `τ_p` in place of `τ_view` (needs `τ_p ≤ τ_view` lifted through the
      -- `MutableBorrow-Exists` premise in mode `m`).
      sorry
  | mutLoanRight ht hs ih =>
      intro base Α allow hm he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          refine .sharedMutLoanRight rfl rfl hm.1 (BC.ExtLftCtx.notForbidden_ext _ _) ?_
          rw [BC.ExtLftCtx.seal_kill_ext]
          exact ih (ExtModeLive.sharedStrict _) he hw hD hl.unfoldStep.2 hh
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro base Α allow hm he hw hD hl hh
      cases ht
      refine .shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext _ _) ?_
      rw [BC.ExtLftCtx.restrict_ext]
      exact (ih hm he hw hD hl.unfoldStep.2 hh).shared_change_alpha hm.1 _
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro base Α allow hm he hw hD hl hh
      cases ht
      exact BC.ExtSubtype.trans_ext
        (ih hm he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl hm.1.ne_fnptr hd (BC.ExtLftCtx.notForbidden_ext _ _)
          (BC.ExtLftCtx.noForbidden_ext _ _) (BC.ExtLftCtx.noForbidden_ext _ _) hpc hcf)
  | resBorrowRight ht hs ih =>
      intro base Α allow hm he hw hD hl hh
      cases ht
      exact BC.ExtSubtype.trans_ext
        (ih hm he hw hD (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (.resBorrowRight rfl rfl
          ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩)
  | mutLoanRightExists ht hρ hs hb ih =>
      intro base Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro base Α allow hm he hw hD hl hh
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists) (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | bot ht hc =>
      intro base Α allow hm he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | resLoan hv | resLoanExists hv | cyclicResLoan hv | cyclicResLoanExists hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | ghost hv =>
      intro base Α allow hm he hw hD hl hh
      subst hv
      cases he

private def Value.reservedEntryChild : Value → Option Value
  | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child _
  | .activatedResBorrow _ _ _ _ child => some child
  | _ => none

private theorem SharedSubtypeVT.constructor_reserved_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {child : Value}, ExtModeLive Γ m → v.reservedEntryChild = some child →
      v.AllValidLifetimes Γ → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ m child τ := by
  induction h with
  | resLoan hv hge hle hc hs hmem hb ih =>
      intro child hm he hvl htl hh htw
      cases hv
      exact (not_dead_of_live_le hvl.2.2.1 hle (hb.constructor_resLoan_dead hm htl hh)).elim
  | resLoanExists hv hρ hge hle hc hs hmem hb ih =>
      intro child hm he hvl htl hh htw
      subst_vars
      exact (hm.2 _ rfl (BC.LftDead.leDead (hb.constructor_resLoan_dead hm htl hh) hle)).elim
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child hm he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact hs
  | mutLoanRight ht hs ih =>
      intro child hm he hvl htl hh htw
      cases ht
      rename_i α inner
      cases α with
      | none =>
          exact .mutLoanRight rfl (ih (ExtModeLive.sharedStrict _) he hvl
            htl.unfoldStep.2 hh (BC.Value.WellFormed.mutLoan_iff.mp htw).1)
      | some => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child hm he hvl htl hh htw
      cases ht
      exact .shrLoanRight rfl (ih hm he hvl htl.unfoldStep.2 hh
        (BC.Value.WellFormed.shrLoan_iff.mp htw).1)
  | activatedResLoan hv ht hd hc hs hp ih =>
      intro child hm he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      cases ht
      have hr := BC.Value.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hr.1 (hr.1.symm.trans hr.2.1) hp
  | activatedResBorrow hv ht hs ih =>
      intro child hm he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child hm he hvl htl hh htw
      cases ht
      have hr := BC.Value.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih hm he hvl (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩))
  | resBorrowRight ht hs ih =>
      intro child hm he hvl htl hh htw
      cases ht
      have hr := BC.Value.WellFormed.resBorrow_iff.mp htw
      exact .resBorrowRight rfl
        (ih hm he hvl (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | mutLoanRightExists ht hρ hs hb ih =>
      intro child hm he hvl htl hh htw
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro child hm he hvl htl hh htw
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists) (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | bot ht hc =>
      intro child hm he hvl htl hh htw
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | resBorrow hv | resBorrowExists hv | cyclicResLoan hv | cyclicResLoanExists hv
  | cyclicResBorrow hv | cyclicResBorrowExists hv | ghost hv =>
      intro child hm he hvl htl hh htw
      cases hv
      cases he

theorem SharedSubtypeVT.conditional_constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {child}, ((∃ s b pin other, v = .ifThenElse s b child pin other) ∨
        ∃ ηs, v = .ghost child ηs) →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ m child τ := by
  induction h with
  | ifThenElseTrue hv ht hc ho ih | ifThenElseFalse hv ht ho hc ih =>
      intro child he hl hh
      cases ht
      exact hh.elim
  | ghost hv hs ih =>
      intro child he hl hh
      subst hv
      rcases he with ⟨s, b, pin, other, he⟩ | ⟨ηs, he⟩
      · cases he
      · cases he
        exact hs
  | mutLoanRight ht hs ih =>
      intro child he hl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.unfoldStep.2 hh)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hl hh
      cases ht
      exact .shrLoanRight rfl (ih he hl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro child he hl hh
      cases ht
      exact .resBorrowRight rfl
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
  | mutLoanRightExists ht hρ hs hb ih =>
      intro child he hl hh
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro child he hl hh
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists) (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | bot ht hc =>
      intro child he hl hh
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | box hv | adt hv | adtView hv | cons hv
  | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv | cyclicMutBorrowExists hv
  | deadMutBorrow hv | deadMutBorrowExists hv | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | mutLoanExists hv | virtualMutLoan hv | virtualMutLoanExists hv
  | cyclicMutLoan hv | fakeMutLoan hv | fakeMutLoanExists hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | shrLoanLeft hv
  | resLoan hv | resLoanExists hv | resBorrow hv | resBorrowExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | botBot hv | botEnter hv | symbolicElim hv
  | symbolicSubtype hv | fnPtr hv =>
      intro child he hl hh
      subst hv
      rcases he with ⟨s, b, pin, other, he⟩ | ⟨ηs, he⟩
      · cases he
      · cases he

/-- Constructor-sensitive shared observations move forward along an actual
    transparent continuation. This does not claim arbitrary shared-view
    determinism or a reverse image bound. -/
theorem PlaceEval.constructor_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hm : ExtModeLive Γ m)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ m v τ)
    (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead) :
    SharedSubtypeVT D Δ Γ m out τ := by
  induction hp with
  | ifThenElse hv hp ih =>
      cases hv
      exact ih hP (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hs.conditional_constructor_child (.inl ⟨_, _, _, _, rfl⟩) htl hh)
  | enterGhost hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.ghost rfl rfl (.base rfl rfl)))
        (hs.conditional_constructor_child (.inr ⟨_, rfl⟩) htl hh)
  | base hQ hv => cases hv; exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih =>
      cases hP
      cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
  | enterSharedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child hm rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualMutLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child hm rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterFakeMutLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child hm rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualBottom hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (hs.constructor_child hm rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterReservedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.resLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child hm rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | enterActivatedResLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child hm rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | enterActivatedResBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child hm rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base hm rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hwf.declsWf htl hh
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf
      have himage := hwf.toWellFormed.cml_payload_view hr hb List.mem_cons_self
      have hbound := BC.ExtSubtype.trans_ext (BC.SharedSubtype.toExt hm.1 himage) hbase
      refine ih hP hrchild (SharedSubtypeVT.trans hm.1 hwf.declsWf hcw (Γs := Γ) ?hshc
        (hwf.sharedSubtype_refl Γ hm.1 ?hshc hrchild rfl) hbound)
      case hshc =>
        exact Value.sharedHiddenConstraints_hyp_cases hm.1 (fun ρ hρ => by
          /- TODO(exadt-w3): S-ADT. The cyclic content's shared view in the observation mode
             `m = shared-exists(ρ)` needs `Γ ⊢ η ≥ ρ` for the folded ADT values of the content
             (`shared_hidden_constraints(Γ, m, ·)`); not carried by the observation's
             hypotheses. -/
          sorry)

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

private def accessReady (kind : Nat) (Γ : LftCtx) : Value → Prop
  | .box _ => kind = 0
  | .tuple _ => kind = 1
  | .mutBorrow α _ _ => kind = 2 ∧ ¬ LftDead Γ (LftVar.toFree? α)
  | .shrBorrow α _ => kind = 3 ∧ ¬ LftDead Γ (LftVar.toFree? α)
  | .mutLoan α v => LftDead Γ (LftVar.toFree? α) ∧ accessReady kind Γ v
  | .shrLoan _ v => accessReady kind Γ v
  | .resLoan _ _ _ β f => LftDead Γ (LftVar.toFree? β) ∧ accessReady kind Γ f
  | .resBorrow α _ β _ => kind = 2 ∧ LftDead Γ (LftVar.toFree? α) ∧ ¬ LftDead Γ (LftVar.toFree? β)
  | _ => False

private theorem SharedSubtype.accessReady_back
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (kind : Nat) :
    accessReady kind Γ w → accessReady kind Γ v := by
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ => accessReady kind Γ w → accessReady kind Γ v)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ hr
    obtain ⟨_, _, _, rfl⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    simp only [accessReady] at hr
  case literalValue =>
    intros; subst_vars
    simp_all only [Literal.Val.toType, accessReady]
  case symbolicElim | symbolicSubtype | ifThenElse =>
    intros; subst_vars
    simp_all only [accessReady]
  case refl => intro Γ _ v w he hh; simpa only [he] using hh
  case transRule => intro Γ _ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case sharedResLoan =>
      intros; rename_i hv hw _ hβ _ _ _ _ ihf hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hβ, ihf hh.2⟩
  case sharedResLoanActivate | resLoanDeadRight | resLoanActivate =>
      intros; subst_vars; assumption
  case resBorrow =>
      intros; rename_i hv hw hα hβ _ _ _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, .leDead hh.2.1 hα, fun hd => hh.2.2 (.leDead hd hβ)⟩
  case resBorrowActivate =>
      intros; rename_i hv hw hd hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hd, hh.2⟩
  case resBorrowRight =>
      intros; rename_i hv hw hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, hh.2.2⟩
  case mutBorrow =>
      intros; rename_i hv hw hl _ _ _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case shrBorrow =>
      intros; rename_i hv hw hl _ _ hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case box =>
      intros; rename_i hv hw _ _ hh
      subst hv; subst hw
      exact hh
  case tuple =>
      intros; rename_i hv hw _ _ _ hh
      subst hv; subst hw
      exact hh
  case sharedBot =>
      intros; rename_i hw _ hh
      subst hw
      exact hh.elim
  case mutLoan =>
      intros; rename_i hv hw hl _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hl, ih hh.2⟩
  case shrLoan =>
      intros; rename_i hv hw _ _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanDeadLeft =>
      intros; rename_i hv hw hd _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨hd, ih hh⟩
  case sharedShrLoanLeft =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case sharedMutLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      have he := LftCtx.kill_eq_of_dead hh.1
      have hb := ih (by simpa only [he] using hh.2)
      simpa only [he] using hb
  case shrLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case adt | cons | consAdt | adtStruct =>
      intros; subst_vars
      simp_all only [accessReady]
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case shrLoanSubsumed =>
      intros; rename_i hv hw _ _ _ ih hh
      subst hv; subst hw
      exact ih hh
  case shrLoanDeadLeft =>
      intros; rename_i hv hw _ _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanSame =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      simp only [accessReady] at hh
      exact ih hh.2
  case mutLoanRight =>
      intros; rename_i hv hw _ _ ih hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      have he := LftCtx.kill_eq_of_dead hh.1
      have hb := ih (by simpa only [he] using hh.2)
      simpa only [he] using hb
  case bot =>
      intros; rename_i hw _ _ hh
      subst hw
      exact hh.elim
  case resLoan =>
      intros; rename_i hv hw _ hβ _ _ _ _ _ ihf hh
      subst hv; subst hw
      simp only [accessReady, LftVar.toFree?_monadLift] at hh ⊢
      exact ⟨.leDead hh.1 hβ, ihf hh.2⟩

def accessHead : Value → Value
  | .mutLoan _ v | .shrLoan _ v => accessHead v
  | .resLoan _ _ _ _ f => accessHead f
  | .resBorrow _ p β f => .mutBorrow β f p
  | v => v

private theorem accessHead_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {kind : Nat} {v : Value}
    (hw : v.WellFormed D Δ) (hr : accessReady kind Γ v) :
    SharedSubtype D Δ Γ v (accessHead v) := by
  have hcl : v.LCv [] := Value.ClosedIn.toLCvIn v [] hw.closed
  cases v with
  | mutLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .mutLoanDeadLeft rfl rfl (by decide) hr.1
        (accessHead_subtype (Value.WellFormed.mutLoan_iff.mp hw).1 hr.2)
  | shrLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      exact .sharedShrLoanLeft rfl rfl rfl
        (accessHead_subtype (Value.WellFormed.shrLoan_iff.mp hw).1 hr)
  | resLoan α p c β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      have hw := Value.WellFormed.resLoan_iff.mp hw
      exact .transRule
        (.resLoan (α' := none) rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
          (.refl rfl) (.refl rfl))
        (.transRule (.sharedResLoanActivate rfl rfl rfl .empty hw.1 (hw.1.symm.trans hw.2.1))
          (.mutLoanDeadLeft rfl rfl (by decide) hr.1 (accessHead_subtype hw.2.2.2.2.1 hr.2)))
  | resBorrow α p β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .resBorrowActivate rfl rfl (by decide) hr.2.1
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact .refl rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_fields {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) :
    ∀ k, accessFields k Γ (accessHead v) = accessFields k Γ v := by
  classical
  cases v with
  | mutLoan α v =>
      intro k
      simpa only [accessHead, accessFields, if_pos hr.1] using accessHead_fields hr.2 k
  | shrLoan α v =>
      intro k
      exact accessHead_fields (v := v) hr k
  | resLoan α p c β f =>
      intro k
      simpa only [accessHead, accessFields, if_pos hr.1] using accessHead_fields hr.2 k
  | resBorrow α p β f =>
      intro k
      simp only [accessHead, accessFields]
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => intro k; rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_promiseField {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) :
    promiseField Γ (accessHead v) = promiseField Γ v := by
  classical
  cases v with
  | mutLoan α v =>
      simpa only [accessHead, promiseField, if_pos hr.1] using accessHead_promiseField hr.2
  | shrLoan α v =>
      exact accessHead_promiseField (v := v) hr
  | resLoan α p c β f =>
      simpa only [accessHead, promiseField, if_pos hr.1] using accessHead_promiseField hr.2
  | resBorrow α p β f =>
      simp only [accessHead, promiseField]
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => rfl
termination_by sizeOf v

private def AccessHeadForm (Γ : LftCtx) (kind : Nat) (v : Value) : Prop :=
  match kind with
  | 0 => ∃ c, v = .box c
  | 1 => ∃ fs, v = .tuple fs
  | 2 => ∃ (α : Lifetime) (p c : Value), v = .mutBorrow (some (.free α)) p c ∧ ¬ LftDead Γ (some α)
  | 3 => ∃ (α : Lifetime) (c : Value), v = .shrBorrow (some (.free α)) c ∧ ¬ LftDead Γ (some α)
  | _ => False

private theorem accessHead_form {Γ : LftCtx} {v : Value} {kind : Nat}
    (hr : accessReady kind Γ v) : AccessHeadForm Γ kind (accessHead v) := by
  cases v with
  | box c => cases hr; exact ⟨c, rfl⟩
  | tuple fs => cases hr; exact ⟨fs, rfl⟩
  | mutBorrow α p c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd .empty).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, p, c, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | shrBorrow α c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd .empty).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, c, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | resBorrow α p β f =>
      obtain ⟨rfl, _, hd⟩ := hr
      cases β with
      | none => exact (hd .empty).elim
      | some β =>
          cases β with
          | free b => exact ⟨b, f, p, rfl, hd⟩
          | bound b => exact (hd .empty).elim
  | mutLoan α c => exact accessHead_form (v := c) hr.2
  | shrLoan α c => exact accessHead_form (v := c) hr
  | resLoan α p c β f => exact accessHead_form (v := f) hr.2
  | lit | var | adt | cons | bot | symbolic | ifThenElse | fnPtr => exact hr.elim
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem SharedSubtype.accessFields_compare
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    {kind : Nat} {α β : Option Lifetime} {fs gs : List Value}
    (h : SharedSubtype D Δ Γ source target)
    (hs : accessFields kind Γ source = some (α, fs))
    (ht : accessFields kind Γ target = some (β, gs)) :
    LftGe Γ α β ∧ List.Forall₂ (SharedSubtype D Δ Γ) fs gs := by
  obtain ⟨α', fs', he, hge, hfields⟩ := h.preserves_accessFields kind β gs ht
  have heq := Option.some.inj (hs.symm.trans he)
  cases heq
  exact ⟨hge, hfields⟩

theorem SharedSubtype.box_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (hw : source.WellFormed D Δ)
    (h : SharedSubtype D Δ Γ source (.box target)) :
    ∃ c, accessHead source = .box c ∧ SharedSubtype D Δ Γ source (.box c) ∧
      SharedSubtype D Δ Γ c target := by
  have hr := h.accessReady_back 0 rfl
  obtain ⟨c, he⟩ := accessHead_form hr
  have ha : accessFields 0 Γ source = some (none, [c]) := by
    rw [← accessHead_fields hr 0, he]
    rfl
  have hs := (h.accessFields_compare ha rfl).2
  exact ⟨c, he, he ▸ accessHead_subtype hw hr, hs.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.tuple_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value} {target : List Value}
    (hw : source.WellFormed D Δ)
    (h : SharedSubtype D Δ Γ source (.tuple target)) :
    ∃ fs, accessHead source = .tuple fs ∧ SharedSubtype D Δ Γ source (.tuple fs) ∧
      List.Forall₂ (SharedSubtype D Δ Γ) fs target := by
  have hr := h.accessReady_back 1 rfl
  obtain ⟨fs, he⟩ := accessHead_form hr
  have ha : accessFields 1 Γ source = some (none, fs) := by
    rw [← accessHead_fields hr 1, he]
    rfl
  exact ⟨fs, he, he ▸ accessHead_subtype hw hr, (h.accessFields_compare ha rfl).2⟩

theorem SharedSubtype.mutBorrow_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Value} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some (.free β)) promise target)) :
    ∃ (α : Lifetime) (p c : Value), accessHead source = .mutBorrow (some (.free α)) p c ∧
      SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ c target := by
  classical
  have hdβ : ¬ LftDead Γ (some β) := LftLiveOpt.not_dead hl
  have hr := h.accessReady_back 2 ⟨rfl, hdβ⟩
  obtain ⟨α, p, c, he, hdα⟩ := accessHead_form hr
  have hn : SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) :=
    he ▸ accessHead_subtype hw hr
  have ha : accessFields 2 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 2, he]
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdα, ↓reduceIte]
  have hb : accessFields 2 Γ (.mutBorrow (some (.free β)) promise target) =
      some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  obtain ⟨p₀, hp₀, hpromise⟩ := h.preserves_promiseField promise
    (by simp only [promiseField, LftVar.toFree?, hdβ, ↓reduceIte])
  rw [← accessHead_promiseField hr, he] at hp₀
  simp only [promiseField, LftVar.toFree?, hdα, ↓reduceIte, Option.some.injEq] at hp₀
  subst hp₀
  exact ⟨α, p, c, he, hn, hge, hpromise, hfields.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.shrBorrow_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some (.free β)) target)) :
    ∃ (α : Lifetime) (c : Value), accessHead source = .shrBorrow (some (.free α)) c ∧
      SharedSubtype D Δ Γ source (.shrBorrow (some (.free α)) c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ c target := by
  have hdβ : ¬ LftDead Γ (some β) := LftLiveOpt.not_dead hl
  have hr := h.accessReady_back 3 ⟨rfl, hdβ⟩
  obtain ⟨α, c, he, hdα⟩ := accessHead_form hr
  have ha : accessFields 3 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 3, he]
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdα, ↓reduceIte]
  have hb : accessFields 3 Γ (.shrBorrow (some (.free β)) target) =
      some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, LftVar.toFree?, hdβ, ↓reduceIte]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  exact ⟨α, c, he, he ▸ accessHead_subtype hw hr, hge,
    hfields.get (i := 0) (by simp) (by simp)⟩

theorem Value.accessHead_LC {A : List Nat} {v : Value}
    (h : v.ClosedIn A) : (accessHead v).ClosedIn A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LC (v := c) h.2
  | resLoan α p c β f => exact accessHead_LC (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- `Value.accessHead_LC` outside the layout annotations. -/
theorem Value.accessHead_LCv {A : List Nat} {v : Value}
    (h : v.LCv A) : (accessHead v).LCv A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LCv (v := c) h.2
  | resLoan α p c β f => exact accessHead_LCv (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_allLive {Γ : LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (accessHead v).AllValidLifetimes Γ := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_allLive (v := c) h.unfoldStep.2
  | resLoan α p c β f => exact accessHead_allLive (v := f) h.unfoldStep.2.2.2.2
  | resBorrow α p β f => exact (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.2.1, h.unfoldStep.2.2.2, h.unfoldStep.2.2.1⟩)
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_size_le (v : Value) : sizeOf (accessHead v) ≤ sizeOf v := by
  cases v with
  | mutLoan α c | shrLoan α c =>
      have hi := Value.accessHead_size_le c
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resLoan α p c β f =>
      have hi := Value.accessHead_size_le f
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resBorrow α p β f =>
      simp only [accessHead]
      simp
      omega
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
      exact Nat.le_refl _
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_size_lt_resLoan {α β : Option LftVar} {p c f : Value} :
    sizeOf (accessHead (.resLoan α p c β f)) < sizeOf (Value.resLoan α p c β f) := by
  have hi := Value.accessHead_size_le f
  simp only [accessHead]
  simp at ⊢
  omega

private theorem constructorHead_ready {Γ : LftCtx} {v : Value}
    (hl : v.AllValidLifetimes Γ) (hh : v.ObservationHead) :
    LLBCA.sharedAdtHead Γ v = true ∨ ∃ kind, accessReady kind Γ v := by
  cases v with
  | box => exact .inr ⟨0, rfl⟩
  | tuple => exact .inr ⟨1, rfl⟩
  | mutBorrow α p c =>
      cases α with
      | none => exact hh.elim
      | some α => exact .inr ⟨2, rfl, LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)⟩
  | shrBorrow α c =>
      cases α with
      | none => exact hh.elim
      | some α => exact .inr ⟨3, rfl, LftLiveOptV.not_dead_toFree hl.unfoldStep.1 (by simp)⟩
  | adt | cons => exact .inl rfl
  | lit | var | resBorrow | resLoan | mutLoan | shrLoan | bot | symbolic | ifThenElse | fnPtr => exact hh.elim

theorem SharedSubtype.constructor_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option LftVar} {p f target : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ObservationHead) :
    LftDead Γ (LftVar.toFree? α) := by
  rcases constructorHead_ready hl hh with ha | ⟨kind, hr⟩
  · have hn := LLBCA.sharedAdtHead_back h ha
    cases hn
  · exact (h.accessReady_back kind hr).2.1

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private def activatedChild : Value → Option Value
  | .activatedResLoan _ _ _ _ _ v _ | .activatedResBorrow _ _ _ _ v => some v
  | _ => none

private theorem SharedSubtypeVT.activated_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    ∀ {child}, activatedChild v = some child →
      τ.AllValidLifetimes Γ → τ.ConstructorHead → τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ m child τ := by
  induction h with
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, Option.some.injEq] at he
      subst child
      exact hs
  | activatedResLoan hv ht hd hp hc hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      cases ht
      have hr := BC.Value.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hr.1 (hr.1.symm.trans hr.2.1) hs
  | activatedResBorrow hv ht hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hl hh htw
      cases ht
      have hr := BC.Value.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩))
  | resBorrowRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      have hr := BC.Value.WellFormed.resBorrow_iff.mp htw
      exact .resBorrowRight rfl
        (ih he (BC.Value.AllValidLifetimes.ofUnfoldStep
          ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | mutLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      rename_i α current
      cases α with
      | none =>
          exact .mutLoanRight rfl
            (ih he hl.unfoldStep.2 hh (BC.Value.WellFormed.mutLoan_iff.mp htw).1)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      exact .shrLoanRight rfl
        (ih he hl.unfoldStep.2 hh (BC.Value.WellFormed.shrLoan_iff.mp htw).1)
  | mutLoanRightExists ht hρ hs hb ih =>
      intro child he hl hh htw
      -- TODO(exadt-w3): SharedSubtype-MutableLoan-Right-Exists (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | resBorrowRightExists ht hρ hs hb ih =>
      intro child he hl hh htw
      -- TODO(exadt-w3): SharedSubtype-ReservedBorrow-Right-Exists (as for MutableLoan-Right-Exists) (as in
      -- `constructor_child`): the intermediate type `τ₁` is not known to be a
      -- constructor-sensitive head.
      sorry
  | bot ht hc =>
      intro child he hl hh htw
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | mutBorrow hv | mutBorrowExists hv | cyclicMutBorrow hv
  | cyclicMutBorrowExists hv | deadMutBorrow hv | deadMutBorrowExists hv
  | shrBorrow hv | deadShrBorrow hv | mutLoan hv | mutLoanExists hv
  | virtualMutLoan hv | virtualMutLoanExists hv | cyclicMutLoan hv | fakeMutLoan hv
  | fakeMutLoanExists hv | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | box hv
  | botBot hv | botEnter hv | adt hv | adtView hv | cons hv | shrLoanLeft hv | fnPtr hv
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | resLoan hv | resLoanExists hv | resBorrow hv | resBorrowExists hv | cyclicResLoan hv
  | cyclicResLoanExists hv | cyclicResBorrow hv | cyclicResBorrowExists hv | ghost hv =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, reduceCtorEq] at he

theorem SharedSubtypeVT.activatedResLoan_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {α β : Option Lifetime} {p c f target : BC.Value} {v : Value}
    (h : SharedSubtypeVT D Δ Γ m (.activatedResLoan α p c β f v ηr₃) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ m v target :=
  h.activated_child rfl hl hh htw

theorem SharedSubtypeVT.activatedResBorrow_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {α β : Option Lifetime} {p f target : BC.Value} {v : Value}
    (h : SharedSubtypeVT D Δ Γ m (.activatedResBorrow α p β f v) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ m v target :=
  h.activated_child rfl hl hh htw

end BorrowCheck.LLBCA

end
