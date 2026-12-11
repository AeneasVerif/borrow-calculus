module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

public import BorrowCheck.BC.Proofs.HR.LCv
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.BC.Proofs.SubtypingBase

@[expose] public section

namespace BorrowCheck.BC


/-- Constructor-sensitive shared observation heads, including reserved future
    and borrow views and sets of variants, but excluding opaque ended borrows. -/
def Ty.ConstructorHead : Ty → Prop
  | .mutLoan none τ | .shrLoan _ τ => τ.ConstructorHead
  | .resLoan _ _ _ none τ => τ.ConstructorHead
  | .resBorrow _ _ (some _) _ | .variants _ _ _ => True
  | τ => τ.ObservationHead

private theorem Ty.ConstructorHead.resLoan_inner {α β : Option LftVar} {p c f : Ty}
    (h : (Ty.resLoan α p c β f).ConstructorHead) :
    (Ty.mutLoan β f).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

private theorem Ty.ConstructorHead.resBorrow_inner {α β : Option LftVar} {p f : Ty}
    (h : (Ty.resBorrow α p β f).ConstructorHead) :
    (Ty.mutBorrow β f p).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

theorem ConstructorRefines.eq_of_not_head
    {D : DeclCtx} {old new : Ty} (h : ConstructorRefines D old new)
    (hn : ¬ old.ConstructorHead) : new = old := by
  unfold ConstructorRefines at h
  split at h
  case h_1 | h_2 | h_3 | h_6 | h_7 | h_8 =>
      simp only [Ty.ConstructorHead, Ty.ObservationHead, not_true_eq_false] at hn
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
  case h_10 | h_11 =>
      simp only [Ty.ConstructorHead, not_true_eq_false] at hn
  case h_12 => exact h
termination_by sizeOf new
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem ConstructorRefines.head_of_ne
    {D : DeclCtx} {old new : Ty} (h : ConstructorRefines D old new)
    (hne : new ≠ old) : old.ConstructorHead := by
  by_contra hn
  exact hne (h.eq_of_not_head hn)

private theorem toFree?_none : LftVar.toFree? none = none := rfl

private theorem Ty.constructorHead_of_observed
    {Γ : LftCtx} {v : Ty} (hl : v.ValidLifetimes Γ) (hlc : v.Closed)
    (hh : LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs)) : v.ConstructorHead := by
  classical
  cases v with
  | box | tuple | adt | variants | cons => trivial
  | mutBorrow α p c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | shrBorrow α c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | mutLoan α c =>
      cases α with
      | none =>
          apply Ty.constructorHead_of_observed hl.unfoldStep.2 hlc.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.emptyDead rfl, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte] using hh
      | some α =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some α)) :=
            LftValidV.not_dead_toFree hl.unfoldStep.1 (LftVar.toFree?_ne_none_of_closed hlc.1)
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | shrLoan α c =>
      apply Ty.constructorHead_of_observed (v := c) hl.unfoldStep.2 hlc.2
      simpa only [LLBCA.sharedAdtHead, accessFields] using hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          apply Ty.constructorHead_of_observed (v := f) hl.unfoldStep.2.2.2.2 hlc.2.2.2.2
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.emptyDead rfl, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte] using hh
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftValidV.not_dead_toFree hl.unfoldStep.2.1
              (LftVar.toFree?_ne_none_of_closed hlc.2.2.2.1)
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
          · simp only [accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte, ite_self, reduceCtorEq] at hh
  | lit | var | bot | symbolic | ifThenElse | fnPtr =>
      rcases hh with hh | ⟨kind, β, vs, hh⟩
      · cases hh
      · cases hh
termination_by sizeOf v

private theorem Ty.constructorHead_observed
    {Γ : LftCtx} {v : Ty} (hl : v.ValidLifetimes Γ) (hlc : v.Closed)
    (hh : v.ConstructorHead) :
    LLBCA.sharedAdtHead Γ v = true ∨
      ∃ kind α vs, accessFields kind Γ v = some (α, vs) := by
  classical
  cases v with
  | mutLoan α c =>
      cases α with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.emptyDead rfl, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte] using
            Ty.constructorHead_observed hl.unfoldStep.2 hlc.2 hh
      | some => exact hh.elim
  | shrLoan α c =>
      simpa only [LLBCA.sharedAdtHead, accessFields] using
        Ty.constructorHead_observed hl.unfoldStep.2 hlc.2 hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          simpa only [LLBCA.sharedAdtHead, toFree?_none, LftDead.emptyDead rfl, decide_true,
            Bool.true_and, accessFields, toFree?_none, LftDead.emptyDead rfl, ↓reduceIte] using
            Ty.constructorHead_observed (v := f) hl.unfoldStep.2.2.2.2 hlc.2.2.2.2 hh
      | some => exact hh.elim
  | resBorrow α p β f =>
      cases β with
      | none => exact hh.elim
      | some β =>
          have hd : ¬ LftDead Γ (LftVar.toFree? (some β)) :=
            LftValidV.not_dead_toFree hl.unfoldStep.2.1
              (LftVar.toFree?_ne_none_of_closed hlc.2.2.1)
          exact .inr ⟨2, LftVar.toFree? (some β), [p],
            by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
  | variants => exact .inl rfl
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse
  | fnPtr =>
      exact SharedSubtype.observed_head (D := .empty) (Δ := .empty) hh hl hlc .refl
termination_by sizeOf v

private theorem SharedSubtype.constructor_observed
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : SharedSubtype D Δ Γ source target)
    (hl : target.ValidLifetimes Γ) (hlc : target.Closed) (hh : target.ConstructorHead) :
    LLBCA.sharedAdtHead Γ source = true ∨
      ∃ kind α vs, accessFields kind Γ source = some (α, vs) := by
  rcases target.constructorHead_observed hl hlc hh with ht | ⟨kind, β, bs, ht⟩
  · exact Or.inl (LLBCA.sharedAdtHead_back h ht)
  · obtain ⟨α, as, ha, _, _⟩ := h.preserves_accessFields kind β bs ht
    exact Or.inr ⟨kind, α, as, ha⟩

theorem SharedSubtype.constructor_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : SharedSubtype D Δ Γ source target) :
    ∀ {α : Option LftVar} {inner : Ty}, source = .mutLoan α inner →
      target.ValidLifetimes Γ → target.Closed → target.ConstructorHead →
      LftDead Γ (LftVar.toFree? α) := by
  intro α inner hs hl hlc hh
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hlc hh with ho | ⟨kind, β, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_resLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : SharedSubtype D Δ Γ source target)
    {α β : Option LftVar} {p c f : Ty}
    (hs : source = .resLoan α p c β f)
    (hl : target.ValidLifetimes Γ) (hlc : target.Closed) (hh : target.ConstructorHead) :
    LftDead Γ (LftVar.toFree? β) := by
  subst source
  classical
  by_contra hd
  rcases h.constructor_observed hl hlc hh with ho | ⟨kind, γ, vs, ho⟩
  · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
      Bool.false_eq_true] at ho
  · simp only [accessFields, if_neg hd, reduceCtorEq] at ho

theorem SharedSubtype.constructor_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    (h : SharedSubtype D Δ Γ source target)
    (hsl : source.ValidLifetimes Γ) (hslc : source.Closed)
    (htl : target.ValidLifetimes Γ) (htlc : target.Closed) (hh : target.ConstructorHead) :
    source.ConstructorHead :=
  Ty.constructorHead_of_observed hsl hslc (h.constructor_observed htl htlc hh)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem ConstructorHead_not_dead_mutBorrow {Γ : BC.LftCtx} {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hd : BC.LftDead Γ α) (hl : (BC.Ty.mutBorrow α τ_p τ_c).ValidLifetimes Γ)
    (hh : (BC.Ty.mutBorrow α τ_p τ_c).ConstructorHead) : False := by
  cases α with
  | none =>
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none, BC.Ty.ConstructorHead,
        BC.Ty.ObservationHead] at hh
  | some a =>
      exact BC.LftValidV.not_dead_toFree hl.unfoldStep.1 (fun h => by cases h) hd

theorem ConstructorHead_not_dead_shrBorrow {Γ : BC.LftCtx} {α : Option Lifetime} {τ : BC.Ty}
    (hd : BC.LftDead Γ α) (hl : (BC.Ty.shrBorrow α τ).ValidLifetimes Γ)
    (hh : (BC.Ty.shrBorrow α τ).ConstructorHead) : False := by
  cases α with
  | none =>
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_none, BC.Ty.ConstructorHead,
        BC.Ty.ObservationHead] at hh
  | some a =>
      exact BC.LftValidV.not_dead_toFree hl.unfoldStep.1 (fun h => by cases h) hd

theorem SharedSubtypeVT.constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Α : BC.LftSet} {allow : Bool} {e : PathElem} {child : Value},
      v.preparationChild = some (e, child) →
      v.WellFormed D Δ Γ Α allow → v.AllValidLifetimes Γ →
      τ.ValidLifetimes Γ → τ.Closed → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | deadMutBorrowEnter hv hs ih | deadShrBorrowEnter hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | deadMutBorrow hv ht hge hc hs =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      rename_i α β p₀ p c₀ c p' c' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          exact (ConstructorHead_not_dead_mutBorrow (BC.LftDead.leDead hw.2.1 hge) htl hh).elim
  | deadShrBorrow hv ht hge hs =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      rename_i α β t₀ t t' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          exact (ConstructorHead_not_dead_shrBorrow (BC.LftDead.leDead hw.1 hge) htl hh).elim
  | virtualMutLoan hv hle hm hs =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      have hd := hs.constructor_mutLoan_dead rfl htl htlc hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.1 hle hd).elim
  | fakeMutLoan hv ht hle hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      rename_i α β original inner
      cases β with
      | some β => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          exact .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self _ none))
  | shrLoan hv ht hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact .shrLoanRight rfl hs
  | mutLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih hdesc hw hvl htl.unfoldStep.2 htlc.2 hh)
      | some α => simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_some,
          BC.Ty.ConstructorHead, BC.Ty.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      exact .shrLoanRight rfl (ih hdesc hw hvl htl.unfoldStep.2 htlc.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih hdesc hw hvl (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) ⟨htlc.2.2.2.1, htlc.2.2.2.2⟩ hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      exact .resBorrowRight rfl
        (ih hdesc hw hvl (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) ⟨htlc.2.2.1, htlc.2.2.2, htlc.2.1⟩ hh.resBorrow_inner)
  | mutBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd htl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd htl hh).elim
  | botBot hv ht hc | bot ht hc =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases ht
      simp only [BC.Ty.ConstructorHead,
          BC.Ty.ObservationHead] at hh
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | pinnedMutBorrow hv ht hge hc hs ih | folded hv ht hc
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | box hv ht hs ih | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | cons hv ht hlenτ hc hlen hs ih | fnPtr hv =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      subst_vars
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro Α allow e child hdesc hw hvl htl htlc hh
      cases hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc

theorem SharedSubtypeVT.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {future : BC.Ty}
      {suffix : List BC.Ty} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ Α_c α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed →
      τ.ValidLifetimes Γ → τ.ConstructorHead →
      BC.SharedSubtype D Δ.toBC Γ future τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
      have hb := (hw.2.2.1.mem_subtype hm).toSharedRec
      refine BC.SubtypeM.trans ?_ hs
      exact .sharedMutLoanRightOld rfl rfl rfl (hb.mono (BC.Ctx.Le.kill_self _ _))
  | mutLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none => exact .sharedMutLoanRightOld rfl rfl rfl (ih he hw hD hl.unfoldStep.2 hh)
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact .shrLoanRightOld rfl rfl (ih he hw hD hl.unfoldStep.2 hh).of_empty_alpha
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact BC.SubtypeM.trans (ih he hw hD (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl (by decide) hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact BC.SubtypeM.trans (ih he hw hD (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (BC.SubtypeM.trans (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  | bot ht hc =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd hl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd hl hh).elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | pinnedMutBorrow hv ht hge hc hs ih | folded hv ht hc
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | deadMutBorrowEnter hv hs ih | deadShrBorrowEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih | fnPtr hv =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro vis ℓ Α_c α future suffix Α allow he hw hD hl hh
      cases hv
      cases he

def Value.reservedViewBase : Value → Option BC.Ty
  | .resBorrow _ _ α₀ _ p _ β₀ _ f₀ _ => some (.resBorrow (some α₀) p (some β₀) f₀)
  | .cyclicResBorrow _ _ β₀ _ f₀ _ p _ => some (.mutBorrow (some β₀) f₀ p)
  | _ => none

theorem SharedSubtypeVT.reservedViewBase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} {Α : BC.LftSet} {allow : Bool}
    (he : v.reservedViewBase = some τ) (hw : v.WellFormed D Δ Γ Α allow) :
    SharedSubtypeVT D Δ Γ v τ := by
  cases v with
  | ifThenElse => cases he
  | resBorrow =>
      cases Option.some.inj he
      exact .resBorrow rfl (.refl) (.refl) (List.mem_cons_self) (.refl)
        (.refl)
  | cyclicResBorrow =>
      cases Option.some.inj he
      exact .cyclicResBorrow rfl rfl (.refl) (List.mem_cons_self) (.refl)
        (.refl)
  | lit | var | tuple | box | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan
  | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow | adt | variants | bot
      | fnPtr => cases he

theorem SharedSubtypeVT.reserved_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {base : BC.Ty} {Α : BC.LftSet} {allow : Bool},
      v.reservedViewBase = some base → v.WellFormed D Δ Γ Α allow →
      D.WellFormed → τ.ValidLifetimes Γ → τ.ConstructorHead →
      BC.SharedSubtype D Δ.toBC Γ base τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he
  | resBorrow hv hα hβ hm hf hs =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact BC.SubtypeM.trans (.resBorrow rfl rfl hα hβ hp.of_empty_alpha hf) hs
  | cyclicResBorrow hv ht hβ hm hf hs =>
      intro base Α allow he hw hD hl hh
      subst hv; subst ht
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toSharedRec
      exact .mutBorrow rfl rfl hβ hf (BC.SubtypeM.trans hp.of_empty_alpha hs.of_empty_alpha)
  | mutLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none => exact .sharedMutLoanRightOld rfl rfl rfl (ih he hw hD hl.unfoldStep.2 hh)
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact .shrLoanRightOld rfl rfl (ih he hw hD hl.unfoldStep.2 hh).of_empty_alpha
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact BC.SubtypeM.trans (ih he hw hD (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
        (.resLoanDeadRight rfl rfl (by decide) hd hpc hcf)
  | resBorrowRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact BC.SubtypeM.trans (ih he hw hD (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
        (BC.SubtypeM.trans (.resBorrowRight rfl rfl)
          (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl) (.refl)))
  | bot ht hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd hl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd hl hh).elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | pinnedMutBorrow hv ht hge hc hs ih | folded hv ht hc
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | deadMutBorrowEnter hv hs ih | deadShrBorrowEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resLoan hv hge hle hc hs hm hb ih | cyclicResLoan hv hle hm hs
  | activatedResLoan hv ht hd hc hs hp ih | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih | fnPtr hv =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he

private def Value.reservedEntryChild : Value → Option Value
  | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child
  | .activatedResBorrow _ _ _ _ child => some child
  | _ => none

private theorem SharedSubtypeVT.constructor_reserved_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {child : Value}, v.reservedEntryChild = some child →
      v.AllValidLifetimes Γ → τ.ValidLifetimes Γ → τ.ConstructorHead →
      τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro child he hvl htl hh htw
      subst hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih =>
      intro child he hvl htl hh htw
      cases hv
      have hd := hb.constructor_resLoan_dead rfl htl htw.closed hh
      rw [BC.LftVar.toFree?_monadLift] at hd
      exact (not_dead_of_live_le hvl.2.2.1 hle hd).elim
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact hs
  | mutLoanRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hvl htl.unfoldStep.2 hh
          (BC.Ty.WellFormed.mutLoan_iff.mp htw).1)
      | some => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hvl htl.unfoldStep.2 hh (BC.Ty.WellFormed.shrLoan_iff.mp htw).1)
  | activatedResLoan hv ht hd hc hs hp ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      cases ht
      have hr := BC.Ty.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hr.1 (hr.1.symm.trans hr.2.1) hp
  | activatedResBorrow hv ht hs ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hvl htl hh htw
      cases ht
      have hr := BC.Ty.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he hvl (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩))
  | resBorrowRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      have hr := BC.Ty.WellFormed.resBorrow_iff.mp htw
      exact .resBorrowRight rfl
        (ih he hvl (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨htl.unfoldStep.2.1, htl.unfoldStep.2.2.2, htl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | bot ht hc =>
      intro child he hvl htl hh htw
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      intro child he hvl htl hh htw
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd htl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro child he hvl htl hh htw
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd htl hh).elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | pinnedMutBorrow hv ht hge hc hs ih | folded hv ht hc
  | deadMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | deadMutBorrowEnter hv hs ih | deadShrBorrowEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resBorrow hv hle hge hm hc hs | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs | fnPtr hv =>
      intro child he hvl htl hh htw
      cases hv
      cases he

private theorem SharedSubtypeVT.conditional_constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {s b child pin other}, v = .ifThenElse s b child pin other →
      τ.ValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | ifThenElseTrue hv ht hc ho ih | ifThenElseFalse hv ht ho hc ih =>
      intro s b child pin other he hl hh
      cases ht
      exact hh.elim
  | mutLoanRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.unfoldStep.2 hh)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .shrLoanRight rfl (ih he hl.unfoldStep.2 hh)
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner)
  | resBorrowRight ht hs ih =>
      intro s b child pin other he hl hh
      cases ht
      exact .resBorrowRight rfl
        (ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner)
  | bot ht hc =>
      intro s b child pin other he hl hh
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      intro s b child pin other he hl hh
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd hl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro s b child pin other he hl hh
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd hl hh).elim
  | lit hv | var hv | tuple hv | box hv | adt hv | cons hv
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv
  | pinnedMutBorrow hv | folded hv
  | shrBorrow hv | deadShrBorrow hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | shrLoanLeft hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | botBot hv | botEnter hv | symbolicElim hv
  | deadMutBorrowEnter hv | deadShrBorrowEnter hv
  | symbolicSubtype hv | fnPtr hv =>
      intro s b child pin other he hl hh
      cases hv
      cases he

/-- Constructor-sensitive shared observations move forward along an actual
    transparent continuation. This does not claim arbitrary shared-view
    determinism or a reverse image bound. -/
theorem PlaceEval.constructor_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v τ)
    (htl : τ.ValidLifetimes (Env.hctx Γ Ω)) (hh : τ.ConstructorHead) :
    SharedSubtypeVT D Δ (Env.hctx Γ Ω) out τ := by
  induction hp with
  | ifThenElse hv hp ih =>
      cases hv
      exact ih hP (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hs.conditional_constructor_child rfl htl hh)
  | base hQ hv => cases hv; exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefPinnedMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih | fieldVariants hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih =>
      cases hP
      cases hQ
  | derefShrBorrow hv hl hk hp ih => cases hP
  | enterSharedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterVirtualMutLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterFakeMutLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterVirtualBottom hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterDeadMutBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterDeadShrBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)
          (hwf.allLive_read_hctx hr) htl
          (hs.closed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)) hh)
  | enterReservedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.resLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_read_hctx hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | enterActivatedResLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_read_hctx hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | enterActivatedResBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_read_hctx hr) htl hh
          (hs.wellFormedWF hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf)))
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hwf.declsWf htl hh
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild hwf.declsWf
      obtain ⟨Α, hlw⟩ := hwf.toWellFormed.wellFormed_read_hctx hr
      obtain ⟨π_b', β', τ_p'_0, τ_p', τ_c'_0, τ_c', v', hb', ht⟩ := hwf.cmlToCmbH hr
      have hπ := hwf.cmbUnique hb hb'
      subst π_b'
      cases hb.det hb'
      have himage := BC.SubtypeM.trans (BC.Subtype.toSharedRec ht)
        (BC.Subtype.toSharedRec (hlw.2.2.1.mem_subtype (List.mem_cons_self)))
      have hbound := BC.SubtypeM.trans himage hbase
      exact ih hP hrchild (SharedSubtypeVT.trans hwf.declsWf hcw
        (hcw.shared_toBC hwf.declsWf)
        hbound)

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

private def accessReady (kind : Nat) (Γ : LftCtx) : Ty → Prop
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Ty}
    (h : SharedSubtype D Δ Γ v w) (kind : Nat) :
    accessReady kind Γ w → accessReady kind Γ v := by
  apply SharedSubtype.recShared (t := h)
    (motive_1 := fun Γ _ v w _ => accessReady kind Γ w → accessReady kind Γ v)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ hr
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₁
    simp only [accessReady] at hr
  case mutBorrowDeadRight =>
    intro Γ _ v₀ v₁ α τ_0 τ_p τ_c _ hw hd _ _ _ hh
    subst hw
    exact (hh.2 (by rw [LftVar.toFree?_monadLift]; exact hd)).elim
  case sharedMutBorrowDeadRight =>
    intro Γ _ v₀ v₁ α τ_0 τ_p τ_c _ hw hd _ hh
    subst hw
    exact (hh.2 (by rw [LftVar.toFree?_monadLift]; exact hd)).elim
  case shrBorrowDeadRight =>
    intro Γ _ v₀ v₁ α τ_0 τ _ hw hd _ _ hh
    subst hw
    exact (hh.2 (by rw [LftVar.toFree?_monadLift]; exact hd)).elim
  case sharedShrBorrowDeadRight =>
    intro Γ _ v₀ v₁ α τ_0 τ _ hw hd _ hh
    subst hw
    exact (hh.2 (by rw [LftVar.toFree?_monadLift]; exact hd)).elim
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
  case adt | variants | consVariants | variantsCons | variantsAdt | cons | consAdt | adtStruct =>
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
  case mutLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      simp only [accessReady] at hh
      exact ih hh.2
  case mutLoanRightForget =>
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

def accessHead : Ty → Ty
  | .mutLoan _ v | .shrLoan _ v => accessHead v
  | .resLoan _ _ _ _ f => accessHead f
  | .resBorrow _ p β f => .mutBorrow β f p
  | v => v

private theorem accessHead_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {kind : Nat} {v : Ty}
    (hw : v.WellFormed D Δ) (hr : accessReady kind Γ v) :
    SharedSubtype D Δ Γ v (accessHead v) := by
  have hcl : v.LCv [] := Ty.ClosedIn.toLCvIn v [] hw.closed
  cases v with
  | mutLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .mutLoanDeadLeftOld rfl rfl (by decide) hr.1
        (accessHead_subtype (Ty.WellFormed.mutLoan_iff.mp hw).1 hr.2)
  | shrLoan α v =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      exact .sharedShrLoanLeftOld rfl rfl rfl
        (accessHead_subtype (Ty.WellFormed.shrLoan_iff.mp hw).1 hr)
  | resLoan α p c β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      have hw := Ty.WellFormed.resLoan_iff.mp hw
      exact SubtypeM.trans
        (.resLoan (α' := none) rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl)
          (.refl) (.refl))
        (SubtypeM.trans (.sharedResLoanActivate rfl rfl rfl (.emptyDead rfl) hw.1 (hw.1.symm.trans hw.2.1))
          (.mutLoanDeadLeftOld rfl rfl (by decide) hr.1 (accessHead_subtype hw.2.2.2.2.1 hr.2)))
  | resBorrow α p β f =>
      obtain ⟨a, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.1
      obtain ⟨b, rfl⟩ := LftVar.exists_monadLift_of_closed hcl.2.2.1
      simp only [accessReady, LftVar.toFree?_monadLift] at hr
      exact .resBorrowActivate rfl rfl (by decide) hr.2.1
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => exact .refl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_fields {Γ : LftCtx} {v : Ty} {kind : Nat}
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
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => intro k; rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem accessHead_promiseField {Γ : LftCtx} {v : Ty} {kind : Nat}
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
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => rfl
termination_by sizeOf v

private def AccessHeadForm (Γ : LftCtx) (kind : Nat) (v : Ty) : Prop :=
  match kind with
  | 0 => ∃ c, v = .box c
  | 1 => ∃ fs, v = .tuple fs
  | 2 => ∃ (α : Lifetime) (p c : Ty), v = .mutBorrow (some (.free α)) p c ∧ ¬ LftDead Γ (some α)
  | 3 => ∃ (α : Lifetime) (c : Ty), v = .shrBorrow (some (.free α)) c ∧ ¬ LftDead Γ (some α)
  | _ => False

private theorem accessHead_form {Γ : LftCtx} {v : Ty} {kind : Nat}
    (hr : accessReady kind Γ v) : AccessHeadForm Γ kind (accessHead v) := by
  cases v with
  | box c => cases hr; exact ⟨c, rfl⟩
  | tuple fs => cases hr; exact ⟨fs, rfl⟩
  | mutBorrow α p c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd (.emptyDead rfl)).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, p, c, rfl, hd⟩
          | bound b => exact (hd (.emptyDead rfl)).elim
  | shrBorrow α c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd (.emptyDead rfl)).elim
      | some α =>
          cases α with
          | free a => exact ⟨a, c, rfl, hd⟩
          | bound b => exact (hd (.emptyDead rfl)).elim
  | resBorrow α p β f =>
      obtain ⟨rfl, _, hd⟩ := hr
      cases β with
      | none => exact (hd (.emptyDead rfl)).elim
      | some β =>
          cases β with
          | free b => exact ⟨b, f, p, rfl, hd⟩
          | bound b => exact (hd (.emptyDead rfl)).elim
  | mutLoan α c => exact accessHead_form (v := c) hr.2
  | shrLoan α c => exact accessHead_form (v := c) hr
  | resLoan α p c β f => exact accessHead_form (v := f) hr.2
  | lit | var | adt | variants | cons | bot | symbolic | ifThenElse | fnPtr => exact hr.elim
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private theorem SharedSubtype.accessFields_compare
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
    {kind : Nat} {α β : Option Lifetime} {fs gs : List Ty}
    (h : SharedSubtype D Δ Γ source target)
    (hs : accessFields kind Γ source = some (α, fs))
    (ht : accessFields kind Γ target = some (β, gs)) :
    LftGe Γ α β ∧ List.Forall₂ (SharedSubtype D Δ Γ) fs gs := by
  obtain ⟨α', fs', he, hge, hfields⟩ := h.preserves_accessFields kind β gs ht
  have heq := Option.some.inj (hs.symm.trans he)
  cases heq
  exact ⟨hge, hfields⟩

theorem SharedSubtype.box_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty}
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Ty} {target : List Ty}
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source promise target : Ty} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some (.free β)) promise target)) :
    ∃ (α : Lifetime) (p c : Ty), accessHead source = .mutBorrow (some (.free α)) p c ∧
      SharedSubtype D Δ Γ source (.mutBorrow (some (.free α)) p c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ promise p ∧
      SharedSubtype D Δ Γ c target := by
  classical
  have hdβ : ¬ LftDead Γ (some β) := LftValid.not_dead (BC.LftValid_some.mpr (hl))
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
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Ty} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some (.free β)) target)) :
    ∃ (α : Lifetime) (c : Ty), accessHead source = .shrBorrow (some (.free α)) c ∧
      SharedSubtype D Δ Γ source (.shrBorrow (some (.free α)) c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ c target := by
  have hdβ : ¬ LftDead Γ (some β) := LftValid.not_dead (BC.LftValid_some.mpr (hl))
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

theorem Ty.accessHead_LC {A : List Nat} {v : Ty}
    (h : v.ClosedIn A) : (accessHead v).ClosedIn A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LC (v := c) h.2
  | resLoan α p c β f => exact accessHead_LC (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

/-- `Ty.accessHead_LC` outside the layout annotations. -/
theorem Ty.accessHead_LCv {A : List Nat} {v : Ty}
    (h : v.LCv A) : (accessHead v).LCv A := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_LCv (v := c) h.2
  | resLoan α p c β f => exact accessHead_LCv (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Ty.accessHead_allLive {Γ : LftCtx} {v : Ty}
    (h : v.ValidLifetimes Γ) : (accessHead v).ValidLifetimes Γ := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_allLive (v := c) h.unfoldStep.2
  | resLoan α p c β f => exact accessHead_allLive (v := f) h.unfoldStep.2.2.2.2
  | resBorrow α p β f => exact (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.2.1, h.unfoldStep.2.2.2, h.unfoldStep.2.2.1⟩)
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot
  | symbolic | ifThenElse | fnPtr => exact h
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Ty.accessHead_size_le (v : Ty) : sizeOf (accessHead v) ≤ sizeOf v := by
  cases v with
  | mutLoan α c | shrLoan α c =>
      have hi := Ty.accessHead_size_le c
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resLoan α p c β f =>
      have hi := Ty.accessHead_size_le f
      simp only [accessHead] at *
      simp at ⊢
      omega
  | resBorrow α p β f =>
      simp only [accessHead]
      simp
      omega
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | variants | cons | bot | symbolic
  | ifThenElse | fnPtr =>
      exact Nat.le_refl _
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Ty.accessHead_size_lt_resLoan {α β : Option LftVar} {p c f : Ty} :
    sizeOf (accessHead (.resLoan α p c β f)) < sizeOf (Ty.resLoan α p c β f) := by
  have hi := Ty.accessHead_size_le f
  simp only [accessHead]
  simp at ⊢
  omega

private theorem constructorHead_ready {Γ : LftCtx} {v : Ty}
    (hl : v.ValidLifetimes Γ) (hlc : v.Closed) (hh : v.ObservationHead) :
    LLBCA.sharedAdtHead Γ v = true ∨ ∃ kind, accessReady kind Γ v := by
  cases v with
  | box => exact .inr ⟨0, rfl⟩
  | tuple => exact .inr ⟨1, rfl⟩
  | mutBorrow α p c =>
      cases α with
      | none => exact hh.elim
      | some α =>
          exact .inr ⟨2, rfl, LftValidV.not_dead_toFree hl.unfoldStep.1
            (LftVar.toFree?_ne_none_of_closed hlc.1)⟩
  | shrBorrow α c =>
      cases α with
      | none => exact hh.elim
      | some α =>
          exact .inr ⟨3, rfl, LftValidV.not_dead_toFree hl.unfoldStep.1
            (LftVar.toFree?_ne_none_of_closed hlc.1)⟩
  | adt | variants | cons => exact .inl rfl
  | lit | var | resBorrow | resLoan | mutLoan | shrLoan | bot | symbolic | ifThenElse | fnPtr => exact hh.elim

theorem SharedSubtype.constructor_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option LftVar} {p f target : Ty}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) target)
    (hl : target.ValidLifetimes Γ) (hlc : target.Closed) (hh : target.ObservationHead) :
    LftDead Γ (LftVar.toFree? α) := by
  rcases constructorHead_ready hl hlc hh with ha | ⟨kind, hr⟩
  · have hn := LLBCA.sharedAdtHead_back h ha
    cases hn
  · exact (h.accessReady_back kind hr).2.1

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private def activatedChild : Value → Option Value
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | _ => none

private theorem SharedSubtypeVT.activated_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Ty}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {child}, activatedChild v = some child →
      τ.ValidLifetimes Γ → τ.ConstructorHead → τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv =>
      intro child he hl hh htw
      subst hv
      cases he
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
      have hr := BC.Ty.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hr.1 (hr.1.symm.trans hr.2.1) hs
  | activatedResBorrow hv ht hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      exact .resBorrowRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hl hh htw
      cases ht
      have hr := BC.Ty.WellFormed.resLoan_iff.mp htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2.2⟩) hh.resLoan_inner
          (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩))
  | resBorrowRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      have hr := BC.Ty.WellFormed.resBorrow_iff.mp htw
      exact .resBorrowRight rfl
        (ih he (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.2.1, hl.unfoldStep.2.2.2, hl.unfoldStep.2.2.1⟩) hh.resBorrow_inner
          (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | mutLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      rename_i α current
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.unfoldStep.2 hh (BC.Ty.WellFormed.mutLoan_iff.mp htw).1)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hl.unfoldStep.2 hh (BC.Ty.WellFormed.shrLoan_iff.mp htw).1)
  | bot ht hc =>
      intro child he hl hh htw
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      intro child he hl hh htw
      cases ht
      exact (ConstructorHead_not_dead_mutBorrow hd hl hh).elim
  | shrBorrowDeadRight ht hd hc =>
      intro child he hl hh htw
      cases ht
      exact (ConstructorHead_not_dead_shrBorrow hd hl hh).elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | pinnedMutBorrow hv ht hge hc hs ih | folded hv ht hc
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | deadMutBorrow hv ht hge hc hs | deadShrBorrow hv ht hge hs
  | virtualMutLoan hv hle hm hs | fakeMutLoan hv ht hle hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | shrLoanLeft hv hs ih
  | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | deadMutBorrowEnter hv hs ih | deadShrBorrowEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih | cons hv ht hlenτ hc hlen hs ih
  | variants hv | consVariants hv | variantsAdt hv | variantsCons hv
  | resLoan hv hge hle hc hs hm hb ih | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs | cyclicResBorrow hv ht hge hm hc hs | fnPtr hv =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, reduceCtorEq] at he

theorem SharedSubtypeVT.activatedResLoan_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f target : BC.Ty} {v : Value}
    (h : SharedSubtypeVT D Δ Γ (.activatedResLoan α p c β f v) target)
    (hl : target.ValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ v target :=
  h.activated_child rfl hl hh htw

theorem SharedSubtypeVT.activatedResBorrow_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f target : BC.Ty} {v : Value}
    (h : SharedSubtypeVT D Δ Γ (.activatedResBorrow α p β f v) target)
    (hl : target.ValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ v target :=
  h.activated_child rfl hl hh htw

/-- The constructor head of a type is a set of variants without any variant: an
    uninhabited type. Loans, and conditional left alternatives, are looked through. -/
def _root_.BorrowCheck.BC.Ty.EmptyChoiceHead : BC.Ty → Prop
  | .variants _ _ V => ∀ m, BC.Variants.lookup V m = none
  | .mutLoan _ child | .shrLoan _ child | .ifThenElse _ child _ => child.EmptyChoiceHead
  | .resLoan _ _ _ _ future => future.EmptyChoiceHead
  | _ => False

/-- An empty constructor head that is a shared head (`sharedAdtHead`: no conditional, dead
    mutable loans, reserved loans with a dead reservation lifetime) is an empty set of variants
    under loans. -/
theorem _root_.BorrowCheck.BC.Ty.EmptyChoiceHead.emptyVariantsHead {Γ : BC.LftCtx} :
    ∀ {τ : BC.Ty}, τ.EmptyChoiceHead → sharedAdtHead Γ τ = true → τ.EmptyVariantsHead
  | .variants _ _ _, h, _ => by
      simpa only [BC.Ty.EmptyChoiceHead, BC.Ty.EmptyVariantsHead] using h
  | .mutLoan _ child, h, hh => by
      simp only [BC.Ty.EmptyChoiceHead] at h
      simp only [sharedAdtHead, Bool.and_eq_true] at hh
      exact BC.Ty.EmptyChoiceHead.emptyVariantsHead (τ := child) h hh.2
  | .shrLoan _ child, h, hh => by
      simp only [BC.Ty.EmptyChoiceHead] at h
      simp only [sharedAdtHead] at hh
      exact BC.Ty.EmptyChoiceHead.emptyVariantsHead (τ := child) h hh
  | .resLoan _ _ _ _ child, h, hh => by
      simp only [BC.Ty.EmptyChoiceHead] at h
      simp only [sharedAdtHead, Bool.and_eq_true] at hh
      exact BC.Ty.EmptyChoiceHead.emptyVariantsHead (τ := child) h hh.2
  | .ifThenElse _ _ _, _, hh => by
      simp only [sharedAdtHead, Bool.false_eq_true] at hh
  | .lit _, h, _ | .symbolic _ _, h, _ | .var _, h, _ | .tuple _, h, _
  | .mutBorrow _ _ _, h, _ | .shrBorrow _ _, h, _ | .resBorrow _ _ _ _, h, _
  | .box _, h, _ | .bot _, h, _ | .fnPtr _ _ _ _, h, _ | .adt _ _ _, h, _
  | .cons _ _ _ _, h, _ => by
      simp only [BC.Ty.EmptyChoiceHead] at h

/-- A partial constructor observation, not a physical path: every constructor
    the type may denote is `n`. Conditional left alternatives and loan futures
    determine it; folded structs have constructor zero. -/
def _root_.BorrowCheck.BC.Ty.ConsChoice (D : BC.DeclCtx) : BC.Ty → Nat → Prop
  | .cons _ m _ _, n => m = n
  | .adt T _ _, n => (∃ td, D.HasTypeDecl T td ∧ td.constructors.length = 1) ∧ n = 0
  | .variants _ _ V, n => ∀ m, BC.Variants.lookup V m ≠ none → m = n
  | .mutLoan _ child, n | .shrLoan _ child, n | .ifThenElse _ child _, n =>
      BC.Ty.ConsChoice D child n
  | .resLoan _ _ _ _ future, n => BC.Ty.ConsChoice D future n
  | _, _ => False

theorem _root_.BorrowCheck.BC.Ty.ConsChoice.unique {D : BC.DeclCtx} :
    ∀ {v : BC.Ty} {c n : Nat}, BC.Ty.ConsChoice D v c → BC.Ty.ConsChoice D v n →
      ¬ v.EmptyChoiceHead → c = n
  | .cons _ m _ _, c, n, hc, hn, _ => by
      simp only [BC.Ty.ConsChoice] at hc hn
      omega
  | .adt _ _ _, c, n, hc, hn, _ => by
      simp only [BC.Ty.ConsChoice] at hc hn
      omega
  | .variants _ _ V, c, n, hc, hn, hne => by
      simp only [BC.Ty.ConsChoice] at hc hn
      simp only [BC.Ty.EmptyChoiceHead, not_forall] at hne
      obtain ⟨m, hm⟩ := hne
      exact (hc m hm).symm.trans (hn m hm)
  | .mutLoan _ child, c, n, hc, hn, hne
  | .shrLoan _ child, c, n, hc, hn, hne
  | .ifThenElse _ child _, c, n, hc, hn, hne => by
      simp only [BC.Ty.ConsChoice] at hc hn
      simp only [BC.Ty.EmptyChoiceHead] at hne
      exact BC.Ty.ConsChoice.unique hc hn hne
  | .resLoan _ _ _ _ future, c, n, hc, hn, hne => by
      simp only [BC.Ty.ConsChoice] at hc hn
      simp only [BC.Ty.EmptyChoiceHead] at hne
      exact BC.Ty.ConsChoice.unique hc hn hne
  | .lit _, _, _, hc, _, _ | .symbolic _ _, _, _, hc, _, _ | .var _, _, _, hc, _, _
  | .tuple _, _, _, hc, _, _ | .mutBorrow _ _ _, _, _, hc, _, _
  | .shrBorrow _ _, _, _, hc, _, _ | .resBorrow _ _ _ _, _, _, hc, _, _
  | .box _, _, _, hc, _, _ | .bot _, _, _, hc, _, _ | .fnPtr _ _ _ _, _, _, hc, _, _ => by
      simp only [BC.Ty.ConsChoice] at hc

theorem _root_.BorrowCheck.BC.SharedSubtype.consChoice_back {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx}
    {v w : BC.Ty} (h : BC.SharedSubtype D Δ Γ v w) :
    D.WellFormed → v.WellFormedV D Δ → ∀ n,
      BC.Ty.ConsChoice D w n → BC.Ty.ConsChoice D v n := by
  apply BC.SharedSubtype.recShared (t := h)
    (motive_1 := fun _ _ v w _ => D.WellFormed → v.WellFormedV D Δ → ∀ n,
      BC.Ty.ConsChoice D w n → BC.Ty.ConsChoice D v n)
    (motive_2 := fun _ _ _ _ _ => True)
  case fnPtr =>
    intro Γ Γ_fb Γ' Γ''' _ v₀ v₁ γ δ n n' C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁
      _ _ _ _ _ _ _ _ _ _ _ _ hD _ k hk
    subst hΓ_fb
    unfold BC.Ty.replaceDead at hv₀ hv₁
    obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Ty.eq_fnPtr_of_mapOptLifetimes hv₁
    simp [BC.Ty.ConsChoice] at hk
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Γ _ v mid w hs ht ihs iht hD hw n hn
    exact ihs hD hw n (iht hD (hs.wf_fwd hD hw.toWF).toV n hn)
  case literalValue =>
    intro Γ _ v w lit hv hw hD hsrc n hn
    subst_vars
    cases lit with
    | bool | int => simp [BC.Literal.Val.toType, BC.Ty.ConsChoice] at hn
  case mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight | box | tuple
      | sharedBot | symbolicElim | symbolicSubtype | bot
      | mutBorrowDeadRight | shrBorrowDeadRight | sharedMutBorrowDeadRight
      | sharedShrBorrowDeadRight =>
    intros
    subst_vars
    rename_i hn
    simp only [BC.Ty.ConsChoice] at hn
  case mutLoan =>
    intro Γ _ v w a b child child' hv hw hab hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact ih hD (BC.Ty.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case shrLoan =>
    intro Γ _ v w a b child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedResLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact ihf hD (BC.Ty.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn
  case sharedResLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice.eq_def] at hn ⊢
    exact hn
  case resLoanDeadRight =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice.eq_def] at hn ⊢
    exact hn
  case mutLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw hd hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice]
    exact ih hD (BC.Ty.WellFormedV.mutLoan_iff.mp hsrc).1 n hn
  case sharedShrLoanLeft =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case sharedMutLoanRight | shrLoanRight | mutLoanRight =>
    intro Γ _ v w a child child' hv hw hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn
    exact ih hD hsrc n hn
  case mutLoanRightForget =>
    intro Γ _ v w a child child' hv hw hs _ ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn
    exact ih hD hsrc n hn
  case adt =>
    intro Γ _ v w T td as as' ts ts' hv hw hd hla hl hlt ht _ hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact hn
  case cons =>
    intro Γ _ v w T index ts ts' fields fields' hv hw hlt ht hlf hf ih hD hsrc n hn
    subst_vars
    rfl
  case consAdt =>
    intro Γ _ v w T td index as ts ts' fields typed hv hw hd hla hlt hargs hi hexc hf hlf hs ih harity
      hD hsrc n hn
    subst_vars
    simp only [BC.Ty.ConsChoice] at hn ⊢
    obtain ⟨⟨td', hd', hlen⟩, rfl⟩ := hn
    have he := hd.unique hd'
    subst td'
    omega
  case adtStruct =>
    intro Γ _ v w T td as ts ts' fields typed hv hw hd hla hone hexc hlt hargs hf hlf hs ih harity
      hD hsrc n hn
    subst_vars
    exact ⟨⟨td, hd, hone⟩, rfl⟩
  case variants =>
    intro Γ _ v w T td ts ts' V V' σ hv hw hd hlenτ hlt hc hlen hlen' hpres hlens hs hσ hnl hcm
      ih hD hsrc n hn
    subst_vars
    simp only [BC.Ty.ConsChoice] at hn ⊢
    exact fun m hm => hn m (hpres m hm)
  case consVariants =>
    intro Γ _ v w T td k ts υs V hv hw hd hlen hlk hnone hD hsrc n hn
    subst_vars
    simp only [BC.Ty.ConsChoice] at hn ⊢
    exact hn k (by simp only [hlk, ne_eq, reduceCtorEq, not_false_eq_true])
  case variantsCons =>
    intro Γ _ v w T td k ts ts' υs υs' V hv hw hd hlen hlenτ hc hlk hnone hlenυ hs ih hD hsrc
      n hn
    subst_vars
    intro m hm
    by_cases hmk : m = n
    · exact hmk
    · exact (hm (hnone m hmk)).elim
  case variantsAdt =>
    intro Γ _ v w T td αs' ts ts' V σ hv hw hd hla hlenτ hlt hc hlen hexv hσ hlens hs ih hD hsrc
      n hn
    subst_vars
    simp only [BC.Ty.ConsChoice] at hn ⊢
    obtain ⟨⟨td', hd', hone⟩, rfl⟩ := hn
    have he := hd.unique hd'
    subst td'
    intro m hm
    have hmlt : m < V.length := by
      by_contra hge
      apply hm
      simp only [BC.Variants.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hge),
        Option.join_none]
    omega
  case ifThenElse =>
    intro Γ _ v w left right left' right' s hv hw hl hr ihl ihr hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact ihl hD (BC.Ty.WellFormedV.ifThenElse_iff.mp hsrc).2.1 n hn
  case covariant | contravariant | invariant =>
    intros
    trivial
  case shrLoanSubsumed =>
    intro Γ _ v w a _ child child' hv hw hs _ _ ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case shrLoanDeadLeft =>
    intro Γ _ v w a child child' hv hw _ hs ih hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice]
    exact ih hD (BC.Ty.WellFormedV.shrLoan_iff.mp hsrc).1 n hn
  case resLoanActivate =>
    intro Γ _ v w a b p c f hv hw hd hpc hcf hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice.eq_def] at hn ⊢
    exact hn
  case resLoan =>
    intro Γ _ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc _ ihf hD hsrc n hn
    subst_vars
    rw [BC.Ty.ConsChoice] at hn ⊢
    exact ihf hD (BC.Ty.WellFormedV.resLoan_iff.mp hsrc).2.2.2.2.1 n hn

end BorrowCheck.LLBCA

end
