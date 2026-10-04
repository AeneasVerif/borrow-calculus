module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ObservationImage

@[expose] public section

namespace BorrowCheck.BC


/-- Constructor-sensitive shared observation heads, including reserved future
    and borrow views but excluding opaque ended borrows. -/
def Value.ConstructorHead : Value → Prop
  | .mutLoan none τ | .shrLoan _ τ => τ.ConstructorHead
  | .resLoan _ _ _ none τ => τ.ConstructorHead
  | .resBorrow _ _ (some _) _ => True
  | τ => τ.ObservationHead

private theorem Value.ConstructorHead.resLoan_inner {α β : Option Lifetime} {p c f : Value}
    (h : (Value.resLoan α p c β f).ConstructorHead) :
    (Value.mutLoan β f).ConstructorHead := by
  cases β with
  | none => exact h
  | some => exact h

private theorem Value.ConstructorHead.resBorrow_inner {α β : Option Lifetime} {p f : Value}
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
          · simp only [accessFields, if_pos LftDead.empty, ite_self, reduceCtorEq] at hh
  | shrBorrow α c =>
      cases α with
      | some => trivial
      | none =>
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · cases hh
          · simp only [accessFields, if_pos LftDead.empty, ite_self, reduceCtorEq] at hh
  | mutLoan α c =>
      cases α with
      | none =>
          apply Value.constructorHead_of_observed hl.2
          simpa only [LLBCA.sharedAdtHead, decide_eq_true LftDead.empty,
            Bool.true_and, accessFields, if_pos LftDead.empty] using hh
      | some α =>
          have hd : ¬ LftDead Γ (some α) := fun hd => hd.not_live hl.1
          rcases hh with hh | ⟨kind, β, vs, hh⟩
          · simp only [LLBCA.sharedAdtHead, decide_eq_false hd, Bool.false_and,
              Bool.false_eq_true] at hh
          · simp only [accessFields, if_neg hd, reduceCtorEq] at hh
  | shrLoan α c =>
      apply Value.constructorHead_of_observed (v := c) hl.2
      simpa only [LLBCA.sharedAdtHead, accessFields] using hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          apply Value.constructorHead_of_observed (v := f) hl.2.2.2.2
          simpa only [LLBCA.sharedAdtHead, decide_eq_true LftDead.empty,
            Bool.true_and, accessFields, if_pos LftDead.empty] using hh
      | some β =>
          have hd : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl.2.1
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
          · simp only [accessFields, if_pos LftDead.empty, ite_self, reduceCtorEq] at hh
  | lit | var | bot | symbolic | ifThenElse =>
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
          simpa only [LLBCA.sharedAdtHead, decide_eq_true LftDead.empty,
            Bool.true_and, accessFields, if_pos LftDead.empty] using
            Value.constructorHead_observed hl.2 hh
      | some => exact hh.elim
  | shrLoan α c =>
      simpa only [LLBCA.sharedAdtHead, accessFields] using
        Value.constructorHead_observed hl.2 hh
  | resLoan α p c β f =>
      cases β with
      | none =>
          simpa only [LLBCA.sharedAdtHead, decide_eq_true LftDead.empty,
            Bool.true_and, accessFields, if_pos LftDead.empty] using
            Value.constructorHead_observed (v := f) hl.2.2.2.2 hh
      | some => exact hh.elim
  | resBorrow α p β f =>
      cases β with
      | none => exact hh.elim
      | some β =>
          have hd : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl.2.1
          exact .inr ⟨2, some β, [p], by simp only [accessFields, ↓reduceIte, if_neg hd]⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse =>
      exact (SharedSubtype.refl (D := .empty) (Δ := .empty) rfl).observed_head hh hl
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
    ∀ {α : Option Lifetime} {inner : Value}, source = .mutLoan α inner →
      target.AllValidLifetimes Γ → target.ConstructorHead →
      LftDead Γ α := by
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
    {α β : Option Lifetime} {p c f : Value}
    (hs : source = .resLoan α p c β f)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    LftDead Γ β := by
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

/-- Resolution preserves constructor heads: it keeps every constructor-head
    constructor and only rewrites conditionals, which are never heads. -/
theorem Value.ConstructorHead.resolve (S : LLBCA.SymbolFacts) :
    (τ : Value) → τ.ConstructorHead → (S.resolve τ).ConstructorHead
  | .mutLoan none τ, h => by
      simp only [LLBCA.SymbolFacts.resolve, ConstructorHead] at h ⊢
      exact ConstructorHead.resolve S τ h
  | .shrLoan _ τ, h => by
      simp only [LLBCA.SymbolFacts.resolve, ConstructorHead] at h ⊢
      exact ConstructorHead.resolve S τ h
  | .resLoan _ _ _ none τ, h => by
      simp only [LLBCA.SymbolFacts.resolve, ConstructorHead] at h ⊢
      exact ConstructorHead.resolve S τ h
  | .mutLoan (some _) _, h | .resLoan _ _ _ (some _) _, h | .resBorrow _ _ none _, h
  | .mutBorrow none _ _, h | .shrBorrow none _, h | .lit _, h | .var _, h | .bot _, h
  | .symbolic _ _, h | .ifThenElse _ _ _, h => by
      simp only [ConstructorHead, ObservationHead] at h
  | .resBorrow _ _ (some _) _, _ | .mutBorrow (some _) _ _, _ | .shrBorrow (some _) _, _
  | .box _, _ | .tuple _, _ | .adt _ _ _, _ | .cons _ _ _ _, _ => by
      simp only [LLBCA.SymbolFacts.resolve, ConstructorHead, ObservationHead]

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {Α : BC.LftSet} {allow : Bool} {e : PathElem} {child : Value},
      v.preparationChild = some (e, child) →
      v.WellFormed D Δ Γ S Α allow → v.AllValidLifetimes Γ →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ S child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro Α allow e child hdesc hw hvl htl hh
      subst hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro Α allow e child hdesc hw hvl htl hh
      subst ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | deadMutBorrowSkip hv hs ih | deadShrBorrowSkip hv hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | deadMutBorrow hv ht hge hc hs hwt =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β promise promise' current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact ((BC.LftDead.leDead hw.2.1 hge).not_live htl.1).elim
  | deadShrBorrow hv ht hge hs hwt =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact ((BC.LftDead.leDead hw.1 hge).not_live htl.1).elim
  | virtualMutLoan hv hle hm hs hwt =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs
      have hd := hs.constructor_mutLoan_dead rfl
        (SymbolFacts.allValidLifetimes_resolve _ htl) (hh.resolve _ _)
      exact (UsableSharedLifetime.not_dead ⟨_, hvl.1, hle⟩ hd).elim
  | fakeMutLoan hv ht hle hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β original inner
      cases β with
      | some β => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          exact .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self _ none))
  | shrLoan hv ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact .shrLoanRight rfl hs
  | mutLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih hdesc hw hvl htl.2 hh)
      | some α => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .shrLoanRight rfl (ih hdesc hw hvl htl.2 hh)
  | mutBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      rename_i α promise current
      cases α with
      | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some α => exact (hd.not_live htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      rename_i α current
      cases α with
      | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some α => exact (hd.not_live htl.1).elim
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih hdesc hw hvl ⟨htl.2.1, htl.2.2.2.2⟩ hh.resLoan_inner)
  | resBorrowDeadRight ht hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      exact .resBorrowDeadRight rfl
        (ih hdesc hw hvl ⟨htl.2.1, htl.2.2.2, htl.2.2.1⟩ hh.resBorrow_inner)
  | botBot hv ht hc | bot ht hc =>
      intro Α allow e child hdesc hw hvl htl hh
      cases ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | box hv ht hs ih | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, reduceCtorEq] at hdesc
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hwr hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      cases hv
      simp only [Value.preparationChild, reduceCtorEq] at hdesc

theorem SharedSubtypeVT.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ α future suffix →
      v.WellFormed D Δ Γ S Α allow → D.WellFormed →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      ResolvedSharedSubtype D Δ.toBC Γ S future τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | cyclicMutLoan hv hm hs hwt =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
      have hb := (hw.2.1.mem_subtype hm).toShared hD hw.2.2.1
      exact BC.SharedSubtype.transRule
        (ResolvedSharedSubtype.of_sharedSubtype hD _
          (.mutLoanRight rfl rfl (hb.mono (BC.Ctx.Le.kill_self _ _))) hw.2.2.1) hs
  | mutLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          have hi := ih he hw hD hl.2 hh
          simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
          exact .mutLoanRight rfl rfl hi
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      have hi := ih he hw hD hl.2 hh
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .shrLoanRight rfl rfl hi
  | mutBorrowDeadRight ht hd hc =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β promise current
      cases β with
      | none => exact hh.elim
      | some β => exact (hd.not_live hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β current
      cases β with
      | none => exact hh.elim
      | some β => exact (hd.not_live hl.1).elim
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      subst he
      have htw := BC.Value.WellFormed.resLoan_iff.mp
        ((SharedSubtypeVT.resLoanDeadRight rfl hd hpc hcf hs).wellFormed hD hw)
      have hi := ih rfl hw hD ⟨hl.2.1, hl.2.2.2.2⟩ hh.resLoan_inner
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .transRule hi
        (.resLoanDeadRight rfl rfl hd
          (SymbolFacts.compat_resolve_both _ htw.2.2.1 htw.2.2.2.1 hpc)
          (SymbolFacts.compat_resolve_both _ htw.2.2.2.1 htw.2.2.2.2 hcf))
  | resBorrowDeadRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      have hi := ih he hw hD ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩ hh.resBorrow_inner
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .transRule hi
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | bot ht hc =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs | deadMutBorrowSkip hv hs ih
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs | deadShrBorrowSkip hv hs ih
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
  | resLoan hv hge hle hc hs hm hb ih
  | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs
  | activatedResLoan hv ht hd hc hs hwr hp ih
  | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih
  | activatedResBorrowSkip hv hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases hv
      cases he

def Value.reservedViewBase : Value → Option BC.Value
  | .resBorrow _ _ α₀ _ p _ β₀ _ f => some (.resBorrow (some α₀) p (some β₀) f)
  | .cyclicResBorrow _ β₀ _ f p _ => some (.mutBorrow (some β₀) f p)
  | _ => none

theorem Value.reservedViewBase_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {S : SymbolFacts} {Α : BC.LftSet} {allow : Bool}
    {v : Value} {τ : BC.Value} (he : v.reservedViewBase = some τ)
    (hw : v.WellFormed D Δ Γ S Α allow) : τ.WellFormed D Δ.toBC := by
  cases v with
  | ifThenElse => cases he
  | resBorrow =>
      cases Option.some.inj he
      exact BC.Value.WellFormed.resBorrow_iff.mpr
        ⟨BC.Compat.ofShape hw.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.1
          (hw.2.2.2.2.1.latestFuture_shape.symm.trans hw.2.2.2.2.2.1.toShape),
          hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1⟩
  | cyclicResBorrow =>
      cases Option.some.inj he
      exact BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.ofShape hw.2.2.2.1 hw.2.2.2.2.1
          (hw.2.1.toShape.trans hw.2.2.1.latestFuture_shape),
          hw.2.2.2.1, hw.2.2.2.2.1⟩
  | lit | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan
  | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow | adt | bot => cases he

theorem SharedSubtypeVT.reservedViewBase {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {S : SymbolFacts} {Α : BC.LftSet} {allow : Bool}
    {v : Value} {τ : BC.Value} (he : v.reservedViewBase = some τ)
    (hw : v.WellFormed D Δ Γ S Α allow) :
    SharedSubtypeVT D Δ Γ S v τ := by
  have hτ := Value.reservedViewBase_wellFormed he hw
  cases v with
  | ifThenElse => cases he
  | resBorrow =>
      cases Option.some.inj he
      exact .resBorrow rfl (.refl rfl) (.refl rfl) (List.mem_cons_self) (.refl rfl)
        (.refl rfl) hτ
  | cyclicResBorrow =>
      cases Option.some.inj he
      exact .cyclicResBorrow rfl rfl (.refl rfl) (List.mem_cons_self) (.refl rfl)
        (.refl rfl) hτ
  | lit | var | tuple | box | mutBorrow | cyclicMutBorrow | deadMutBorrow | shrBorrow
  | deadShrBorrow | mutLoan | virtualMutLoan | fakeMutLoan | shrLoan | cyclicMutLoan
  | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow | adt | bot => cases he

theorem SharedSubtypeVT.reserved_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {base : BC.Value} {Α : BC.LftSet} {allow : Bool},
      v.reservedViewBase = some base → v.WellFormed D Δ Γ S Α allow →
      D.WellFormed → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      ResolvedSharedSubtype D Δ.toBC Γ S base τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | resBorrow hv hα hβ hm hf hs hwt =>
      intro base Α allow he hw hD hl hh
      subst hv
      have hbw := Value.reservedViewBase_wellFormed he hw
      cases Option.some.inj he
      have hp := (hw.2.2.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.2.2.1
      exact .transRule
        (ResolvedSharedSubtype.of_sharedSubtype hD _ (.resBorrow rfl rfl hα hβ hp hf) hbw) hs
  | cyclicResBorrow hv ht hβ hm hf hs hwt =>
      intro base Α allow he hw hD hl hh
      subst hv; subst ht
      cases Option.some.inj he
      have hp := (hw.2.2.1.mem_subtype hm).toShared hD hw.2.2.2.2.1
      have hwt' := BC.Value.WellFormed.mutBorrow_iff.mp hwt
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hs ⊢
      exact .mutBorrow rfl rfl hβ (SymbolFacts.compat_resolve_both _ hw.2.2.2.1 hwt'.2.1 hf)
        (.transRule (ResolvedSharedSubtype.of_sharedSubtype hD _ hp hw.2.2.2.2.1) hs)
  | mutLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none =>
          have hi := ih he hw hD hl.2 hh
          simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
          exact .mutLoanRight rfl rfl hi
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      have hi := ih he hw hD hl.2 hh
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .shrLoanRight rfl rfl hi
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      have htw := BC.Value.WellFormed.resLoan_iff.mp
        ((SharedSubtypeVT.resLoanDeadRight rfl hd hpc hcf hs).wellFormed hD hw)
      have hi := ih he hw hD ⟨hl.2.1, hl.2.2.2.2⟩ hh.resLoan_inner
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .transRule hi
        (.resLoanDeadRight rfl rfl hd
          (SymbolFacts.compat_resolve_both _ htw.2.2.1 htw.2.2.2.1 hpc)
          (SymbolFacts.compat_resolve_both _ htw.2.2.2.1 htw.2.2.2.2 hcf))
  | resBorrowDeadRight ht hs ih =>
      intro base Α allow he hw hD hl hh
      cases ht
      have hi := ih he hw hD ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩ hh.resBorrow_inner
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hi ⊢
      exact .transRule hi
        (.transRule (.resBorrowDeadRight rfl rfl .empty)
          (.resBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl)))
  | mutBorrowDeadRight ht hd hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      rename_i β promise current
      cases β with
      | none => exact hh.elim
      | some β => exact (hd.not_live hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      rename_i β current
      cases β with
      | none => exact hh.elim
      | some β => exact (hd.not_live hl.1).elim
  | bot ht hc =>
      intro base Α allow he hw hD hl hh
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs | deadMutBorrowSkip hv hs ih
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs | deadShrBorrowSkip hv hs ih
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resLoan hv hge hle hc hs hm hb ih | cyclicResLoan hv hle hm hs
  | activatedResLoan hv ht hd hc hs hwr hp ih | activatedResBorrow hv ht hs ih
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro base Α allow he hw hD hl hh
      subst hv
      cases he

private def Value.reservedEntryChild : Value → Option Value
  | .resLoan _ _ _ _ _ child _ _ _ _ _
  | .activatedResLoan _ _ _ _ _ child
  | .activatedResBorrow _ _ _ _ child => some child
  | _ => none

private theorem SharedSubtypeVT.constructor_reserved_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {child : Value}, v.reservedEntryChild = some child →
      v.AllValidLifetimes Γ → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ S child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro child he hvl htl hh htw
      subst hv
      cases he
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro child he hvl htl hh htw
      cases ht
      exact hh.elim
  | resLoan hv hge hle hc hs hm hb hbw ih =>
      intro child he hvl htl hh htw
      cases hv
      simp only [ResolvedSharedSubtype, SymbolFacts.resolve] at hb
      have hd := hb.constructor_resLoan_dead rfl
        (SymbolFacts.allValidLifetimes_resolve _ htl) (hh.resolve _ _)
      exact (UsableSharedLifetime.not_dead ⟨_, hvl.2.2.1, hle⟩ hd).elim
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
      | none => exact .mutLoanRight rfl (ih he hvl htl.2 hh
          (BC.Value.WellFormed.mutLoan_iff.mp htw))
      | some => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hvl htl.2 hh (BC.Value.WellFormed.shrLoan_iff.mp htw))
  | mutBorrowDeadRight ht hd hc =>
      intro child he hvl htl hh htw
      cases ht
      rename_i α p c
      cases α with
      | none => exact hh.elim
      | some => exact (hd.not_live htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro child he hvl htl hh htw
      cases ht
      rename_i α c
      cases α with
      | none => exact hh.elim
      | some => exact (hd.not_live htl.1).elim
  | activatedResLoan hv ht hd hc hs hwr hp ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resLoanDeadRight rfl hd htw.1 (htw.1.symm.trans htw.2.1) hp
  | activatedResBorrow hv ht hs ih =>
      intro child he hvl htl hh htw
      cases hv
      cases Option.some.inj he
      exact .resBorrowDeadRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hvl htl hh htw
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he hvl ⟨htl.2.1, htl.2.2.2.2⟩ hh.resLoan_inner
          (BC.Value.WellFormed.mutLoan_iff.mpr htw.2.2.2.2))
  | resBorrowDeadRight ht hs ih =>
      intro child he hvl htl hh htw
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resBorrowDeadRight rfl
        (ih he hvl ⟨htl.2.1, htl.2.2.2, htl.2.2.1⟩ hh.resBorrow_inner
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨htw.1.symm, htw.2.2, htw.2.1⟩))
  | bot ht hc =>
      intro child he hvl htl hh htw
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs | deadMutBorrowSkip hv hs ih
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs | deadShrBorrowSkip hv hs ih
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih
  | cons hv ht hlenτ hc hlen hs ih | shrLoanLeft hv hs ih
  | resBorrow hv hle hge hm hc hs | cyclicResLoan hv hle hm hs
  | cyclicResBorrow hv ht hge hm hc hs =>
      intro child he hvl htl hh htw
      cases hv
      cases he

theorem SharedSubtypeVT.conditional_constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {s b child other}, v = .ifThenElse s b child other →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ S child τ := by
  induction h with
  | ifThenElseElim hv hc ho ih | ifThenElseKnownElim hv ho hc ih =>
      intro s b child other he hl hh
      cases hv
      cases he
      exact hc
  | ifThenElseTrue hv ht hc ho ih | ifThenElseFalse hv ht ho hc ih
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro s b child other he hl hh
      cases ht
      exact hh.elim
  | mutLoanRight ht hs ih =>
      intro s b child other he hl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.2 hh)
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro s b child other he hl hh
      cases ht
      exact .shrLoanRight rfl (ih he hl.2 hh)
  | mutBorrowDeadRight ht hd hc =>
      intro s b child other he hl hh
      cases ht
      rename_i α promise current
      cases α with
      | none => exact hh.elim
      | some α => exact (hd.not_live hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro s b child other he hl hh
      cases ht
      rename_i α current
      cases α with
      | none => exact hh.elim
      | some α => exact (hd.not_live hl.1).elim
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro s b child other he hl hh
      cases ht
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he ⟨hl.2.1, hl.2.2.2.2⟩ hh.resLoan_inner)
  | resBorrowDeadRight ht hs ih =>
      intro s b child other he hl hh
      cases ht
      exact .resBorrowDeadRight rfl
        (ih he ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩ hh.resBorrow_inner)
  | bot ht hc =>
      intro s b child other he hl hh
      cases ht
      exact hh.elim
  | lit hv | var hv | tuple hv | box hv | adt hv | cons hv
  | mutBorrow hv | cyclicMutBorrow hv | deadMutBorrow hv | deadMutBorrowSkip hv
  | shrBorrow hv | deadShrBorrow hv | deadShrBorrowSkip hv
  | mutLoan hv | virtualMutLoan hv | cyclicMutLoan hv | fakeMutLoan hv
  | virtualMutLoanSkip hv | fakeMutLoanSkip hv | shrLoan hv | shrLoanLeft hv
  | resLoan hv | resBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
  | activatedResLoan hv | activatedResBorrow hv | activatedResLoanSkip hv
  | activatedResBorrowSkip hv | botBot hv | botEnter hv | symbolicElim hv
  | symbolicSubtype hv =>
      intro s b child other he hl hh
      cases hv
      cases he

/-- Constructor-sensitive shared observations move forward along an actual
    transparent continuation. This does not claim arbitrary shared-view
    determinism or a reverse image bound. -/
theorem PlaceEval.constructor_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ S Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ S v τ)
    (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead) :
    SharedSubtypeVT D Δ Γ S out τ := by
  induction hp with
  | ifThenElse hv hp ih =>
      cases hv
      exact ih hP (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hs.conditional_constructor_child rfl htl hh)
  | base hQ hv => cases hv; exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih
  | cyclicResBorrow hv hQ hk hl hp ih =>
      cases hP
      cases hQ
  | derefShrBorrow hv hl hQ hk hp ih => cases hP
  | enterDeadMutBorrow hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterDeadShrBorrow hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterSharedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualMutLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterFakeMutLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterVirtualBottom hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) htl hh)
  | enterReservedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.resLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | enterActivatedResLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | enterActivatedResBorrow hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_reserved_child rfl (hwf.allLive_of_envRead hr) htl hh
          (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr) hwf.declsWf htl hh
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild
      have himage := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hb (List.mem_cons_self)
      have hbound : ResolvedSharedSubtype D Δ.toBC Γ S _ τ := BC.SharedSubtype.transRule
        (ResolvedSharedSubtype.of_sharedSubtype hwf.declsWf S himage hcw.toBC) hbase
      exact ih hP hrchild (SharedSubtypeVT.trans_resolved hwf.declsWf hcw
        (fun hread => by
          simp only [SymbolFacts.guard, hwf.toWellFormed.guardFacts (hrchild.append hread)])
        (hwf.sharedSubtype_refl hrchild rfl) hbound
        (hs.wellFormed hwf.declsWf (Env.wellFormed_read_at hwf.bindingsWf hr)))

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

private def accessReady (kind : Nat) (Γ : LftCtx) : Value → Prop
  | .box _ => kind = 0
  | .tuple _ => kind = 1
  | .mutBorrow α _ _ => kind = 2 ∧ ¬ LftDead Γ α
  | .shrBorrow α _ => kind = 3 ∧ ¬ LftDead Γ α
  | .mutLoan α v => LftDead Γ α ∧ accessReady kind Γ v
  | .shrLoan _ v => accessReady kind Γ v
  | .resLoan _ _ _ β f => LftDead Γ β ∧ accessReady kind Γ f
  | .resBorrow α _ β _ => kind = 2 ∧ LftDead Γ α ∧ ¬ LftDead Γ β
  | _ => False

private theorem SharedSubtype.accessReady_back
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype D Δ Γ v w) (kind : Nat) :
    accessReady kind Γ w → accessReady kind Γ v := by
  apply SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ => accessReady kind Γ w → accessReady kind Γ v)
    (motive_2 := fun _ _ _ _ _ => True)
  case literalValue =>
    intros; subst_vars
    simp_all only [Literal.Val.toType, accessReady]
  case symbolicElim | symbolicSubtype | ifThenElse =>
    intros; subst_vars
    simp_all only [accessReady]
  case ifThenElseElim =>
    /- TODO: `BorrowCheck.BC.accessReady_conditional_counterexample` in
    Proofs/Tests/SymbolicSimulationRefinementCounterexamples.lean gives an actual shared
    subtype from a conditional of two empty tuples to an empty tuple. Target
    readiness holds, while this frozen unique-head observer rejects the
    source. Changing the observer/contract requires owner approval. -/
    sorry
  case refl => intro Γ v w he hh; simpa only [he] using hh
  case transRule => intro Γ v u w h₀ h₁ ih₀ ih₁ hh; exact ih₀ (ih₁ hh)
  case resLoan =>
      intros; rename_i hv hw _ hβ _ _ _ _ ihf hh
      subst hv; subst hw
      exact ⟨.leDead hh.1 hβ, ihf hh.2⟩
  case resLoanActivate | resLoanDeadRight =>
      intros; subst_vars; assumption
  case resBorrow =>
      intros; rename_i hv hw hα hβ _ _ _ hh
      subst hv; subst hw
      exact ⟨hh.1, .leDead hh.2.1 hα, fun hd => hh.2.2 (.leDead hd hβ)⟩
  case resBorrowActivate =>
      intros; rename_i hv hw hd hh
      subst hv; subst hw
      exact ⟨hh.1, hd, hh.2⟩
  case resBorrowDeadRight =>
      intros; rename_i hv hw _ hh
      subst hv; subst hw
      exact ⟨hh.1, hh.2.2⟩
  case mutBorrow =>
      intros; rename_i hv hw hl _ _ _ hh
      subst hv; subst hw
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case shrBorrow =>
      intros; rename_i hv hw hl _ _ hh
      subst hv; subst hw
      exact ⟨hh.1, fun hd => hh.2 (.leDead hd hl)⟩
  case box =>
      intros; rename_i hv hw _ _ hh
      subst hv; subst hw
      exact hh
  case tuple =>
      intros; rename_i hv hw _ _ _ hh
      subst hv; subst hw
      exact hh
  case bot =>
      intros; rename_i hw _ hh
      subst hw
      exact hh.elim
  case mutBorrowDeadRight | shrBorrowDeadRight =>
      intros; rename_i hw hd _ hh
      subst hw
      exact (hh.2 hd).elim
  case mutLoan =>
      intros; rename_i hv hw hl _ ih hh
      subst hv; subst hw
      exact ⟨.leDead hh.1 hl, ih hh.2⟩
  case shrLoan =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanDeadLeft =>
      intros; rename_i hv hw hd _ ih hh
      subst hv; subst hw
      exact ⟨hd, ih hh⟩
  case shrLoanLeft =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
      exact ih hh
  case mutLoanRight =>
      intros; rename_i hv hw _ ih hh
      subst hv; subst hw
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

def accessHead : Value → Value
  | .mutLoan _ v | .shrLoan _ v => accessHead v
  | .resLoan _ _ _ _ f => accessHead f
  | .resBorrow _ p β f => .mutBorrow β f p
  | v => v

private theorem accessHead_subtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {kind : Nat} {v : Value}
    (hw : v.WellFormed D Δ) (hr : accessReady kind Γ v) :
    SharedSubtype D Δ Γ v (accessHead v) := by
  cases v with
  | mutLoan α v =>
      exact .mutLoanDeadLeft rfl rfl hr.1
        (accessHead_subtype (Value.WellFormed.mutLoan_iff.mp hw) hr.2)
  | shrLoan α v =>
      exact .shrLoanLeft rfl rfl (accessHead_subtype (Value.WellFormed.shrLoan_iff.mp hw) hr)
  | resLoan α p c β f =>
      have hw := Value.WellFormed.resLoan_iff.mp hw
      exact .transRule
        (.resLoan rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl))
        (.transRule (.resLoanActivate rfl rfl .empty hw.1 (hw.1.symm.trans hw.2.1))
          (.mutLoanDeadLeft rfl rfl hr.1 (accessHead_subtype hw.2.2.2.2 hr.2)))
  | resBorrow α p β f => exact .resBorrowActivate rfl rfl hr.2.1
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse => exact .refl rfl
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
  | symbolic | ifThenElse => intro k; rfl
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

private def AccessHeadForm (Γ : LftCtx) (kind : Nat) (v : Value) : Prop :=
  match kind with
  | 0 => ∃ c, v = .box c
  | 1 => ∃ fs, v = .tuple fs
  | 2 => ∃ α p c, v = .mutBorrow (some α) p c ∧ LftLive Γ α
  | 3 => ∃ α c, v = .shrBorrow (some α) c ∧ LftLive Γ α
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
          refine ⟨α, p, c, rfl, ?_⟩
          by_contra hn
          exact hd (.mem hn)
  | shrBorrow α c =>
      obtain ⟨rfl, hd⟩ := hr
      cases α with
      | none => exact (hd .empty).elim
      | some α =>
          refine ⟨α, c, rfl, ?_⟩
          by_contra hn
          exact hd (.mem hn)
  | resBorrow α p β f =>
      obtain ⟨rfl, _, hd⟩ := hr
      cases β with
      | none => exact (hd .empty).elim
      | some β =>
          refine ⟨β, f, p, rfl, ?_⟩
          by_contra hn
          exact hd (.mem hn)
  | mutLoan α c => exact accessHead_form (v := c) hr.2
  | shrLoan α c => exact accessHead_form (v := c) hr
  | resLoan α p c β f => exact accessHead_form (v := f) hr.2
  | lit | var | adt | cons | bot | symbolic | ifThenElse => exact hr.elim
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
    (hw : source.WellFormed D Δ) (h : SharedSubtype D Δ Γ source (.box target)) :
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
    (hw : source.WellFormed D Δ) (h : SharedSubtype D Δ Γ source (.tuple target)) :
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
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.mutBorrow (some β) promise target)) :
    ∃ α p c, accessHead source = .mutBorrow (some α) p c ∧
      SharedSubtype D Δ Γ source (.mutBorrow (some α) p c) ∧
      LftGe Γ (some α) (some β) ∧ Compat D p promise ∧ SharedSubtype D Δ Γ c target := by
  have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  have hr := h.accessReady_back 2 ⟨rfl, hdβ⟩
  obtain ⟨α, p, c, he, hlα⟩ := accessHead_form hr
  have hn : SharedSubtype D Δ Γ source (.mutBorrow (some α) p c) :=
    he ▸ accessHead_subtype hw hr
  have hdα : ¬ LftDead Γ (some α) := fun hd => hd.not_live hlα
  have ha : accessFields 2 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 2, he]
    simp only [accessFields, ↓reduceIte, if_neg hdα]
  have hb : accessFields 2 Γ (.mutBorrow (some β) promise target) = some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, if_neg hdβ]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  have hwn := Value.WellFormed.mutBorrow_iff.mp ((hn.wellFormed_iff hD).mp hw)
  have hwt := Value.WellFormed.mutBorrow_iff.mp ((h.wellFormed_iff hD).mp hw)
  have hshape : p.shape = promise.shape ∧ c.shape = target.shape := by
    simpa only [Value.shape, Shape.mutBorrow.injEq] using hn.toShape.symm.trans h.toShape
  exact ⟨α, p, c, he, hn, hge, Compat.ofShape hwn.2.1 hwt.2.1 hshape.1,
    hfields.get (i := 0) (by simp) (by simp)⟩

theorem SharedSubtype.shrBorrow_source_view
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value} {β : Lifetime}
    (hw : source.WellFormed D Δ) (hl : LftLive Γ β)
    (h : SharedSubtype D Δ Γ source (.shrBorrow (some β) target)) :
    ∃ α c, accessHead source = .shrBorrow (some α) c ∧
      SharedSubtype D Δ Γ source (.shrBorrow (some α) c) ∧
      LftGe Γ (some α) (some β) ∧ SharedSubtype D Δ Γ c target := by
  have hdβ : ¬ LftDead Γ (some β) := fun hd => hd.not_live hl
  have hr := h.accessReady_back 3 ⟨rfl, hdβ⟩
  obtain ⟨α, c, he, hlα⟩ := accessHead_form hr
  have hdα : ¬ LftDead Γ (some α) := fun hd => hd.not_live hlα
  have ha : accessFields 3 Γ source = some (some α, [c]) := by
    rw [← accessHead_fields hr 3, he]
    simp only [accessFields, ↓reduceIte, if_neg hdα]
  have hb : accessFields 3 Γ (.shrBorrow (some β) target) = some (some β, [target]) := by
    simp only [accessFields, ↓reduceIte, if_neg hdβ]
  obtain ⟨hge, hfields⟩ := h.accessFields_compare ha hb
  exact ⟨α, c, he, he ▸ accessHead_subtype hw hr, hge,
    hfields.get (i := 0) (by simp) (by simp)⟩

theorem Value.accessHead_allLive {Γ : LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) : (accessHead v).AllValidLifetimes Γ := by
  cases v with
  | mutLoan α c | shrLoan α c => exact accessHead_allLive (v := c) h.2
  | resLoan α p c β f => exact accessHead_allLive (v := f) h.2.2.2.2
  | resBorrow α p β f => exact ⟨h.2.1, h.2.2.2, h.2.2.1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot
  | symbolic | ifThenElse => exact h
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
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot | symbolic | ifThenElse =>
      exact Nat.le_refl _
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    decreasing_tactic

theorem Value.accessHead_size_lt_resLoan {α β : Option Lifetime} {p c f : Value} :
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
      | some α => exact .inr ⟨2, rfl, fun hd => hd.not_live hl.1⟩
  | shrBorrow α c =>
      cases α with
      | none => exact hh.elim
      | some α => exact .inr ⟨3, rfl, fun hd => hd.not_live hl.1⟩
  | adt | cons => exact .inl rfl
  | lit | var | resBorrow | resLoan | mutLoan | shrLoan | bot | symbolic | ifThenElse => exact hh.elim

theorem SharedSubtype.constructor_resBorrow_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {p f target : Value}
    (h : SharedSubtype D Δ Γ (.resBorrow α p β f) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ObservationHead) : LftDead Γ α := by
  rcases constructorHead_ready hl hh with ha | ⟨kind, hr⟩
  · have hn := LLBCA.sharedAdtHead_back h ha
    cases hn
  · exact (h.accessReady_back kind hr).2.1

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

private def activatedChild : Value → Option Value
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => some v
  | _ => none

private theorem SharedSubtypeVT.activated_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ S v τ) :
    ∀ {child}, activatedChild v = some child →
      τ.AllValidLifetimes Γ → τ.ConstructorHead → τ.WellFormed D Δ.toBC →
      SharedSubtypeVT D Δ Γ S child τ := by
  induction h with
  | symbolicElim hv | symbolicSubtype hv | ifThenElseTrue hv | ifThenElseFalse hv
  | ifThenElseElim hv | ifThenElseKnownElim hv =>
      intro child he hl hh htw
      subst hv
      cases he
  | ifThenElseKnownIntroTrue ht | ifThenElseKnownIntroFalse ht =>
      intro child he hl hh htw
      cases ht
      exact hh.elim
  | activatedResLoanSkip hv hs ih | activatedResBorrowSkip hv hs ih =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, Option.some.injEq] at he
      subst child
      exact hs
  | activatedResLoan hv ht hd hp hc hwr hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resLoanDeadRight rfl hd htw.1 (htw.1.symm.trans htw.2.1) hs
  | activatedResBorrow hv ht hs ih =>
      intro child he hl hh htw
      subst hv
      cases Option.some.inj he
      exact .resBorrowDeadRight ht hs
  | resLoanDeadRight ht hd hpc hcf hs ih =>
      intro child he hl hh htw
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resLoanDeadRight rfl hd hpc hcf
        (ih he ⟨hl.2.1, hl.2.2.2.2⟩ hh.resLoan_inner
          (BC.Value.WellFormed.mutLoan_iff.mpr htw.2.2.2.2))
  | resBorrowDeadRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      simp only [BC.Value.WellFormed] at htw
      exact .resBorrowDeadRight rfl
        (ih he ⟨hl.2.1, hl.2.2.2, hl.2.2.1⟩ hh.resBorrow_inner
          (BC.Value.WellFormed.mutBorrow_iff.mpr ⟨htw.1.symm, htw.2.2, htw.2.1⟩))
  | mutLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      rename_i α current
      cases α with
      | none => exact .mutLoanRight rfl (ih he hl.2 hh (BC.Value.WellFormed.mutLoan_iff.mp htw))
      | some α => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro child he hl hh htw
      cases ht
      exact .shrLoanRight rfl (ih he hl.2 hh (BC.Value.WellFormed.shrLoan_iff.mp htw))
  | mutBorrowDeadRight ht hd hc =>
      intro child he hl hh htw
      cases ht
      rename_i α promise current
      cases α with
      | none => exact hh.elim
      | some α => exact (hd.not_live hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro child he hl hh htw
      cases ht
      rename_i α current
      cases α with
      | none => exact hh.elim
      | some α => exact (hd.not_live hl.1).elim
  | bot ht hc =>
      intro child he hl hh htw
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | deadMutBorrow hv ht hge hc hs | deadShrBorrow hv ht hge hs
  | deadMutBorrowSkip hv hs ih | deadShrBorrowSkip hv hs ih
  | virtualMutLoan hv hle hm hs | fakeMutLoan hv ht hle hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | shrLoanLeft hv hs ih
  | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hα hlenτ hc hi hf hlen hs ih | cons hv ht hlenτ hc hlen hs ih
  | resLoan hv hge hle hc hs hm hb ih | resBorrow hv hle hge hm hc hs
  | cyclicResLoan hv hle hm hs | cyclicResBorrow hv ht hge hm hc hs =>
      intro child he hl hh htw
      subst hv
      simp only [activatedChild, reduceCtorEq] at he

theorem SharedSubtypeVT.activatedResLoan_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f target : BC.Value} {v : Value}
    (h : SharedSubtypeVT D Δ Γ S (.activatedResLoan α p c β f v) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ S v target :=
  h.activated_child rfl hl hh htw

theorem SharedSubtypeVT.activatedResBorrow_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f target : BC.Value} {v : Value}
    (h : SharedSubtypeVT D Δ Γ S (.activatedResBorrow α p β f v) target)
    (hl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead)
    (htw : target.WellFormed D Δ.toBC) :
    SharedSubtypeVT D Δ Γ S v target :=
  h.activated_child rfl hl hh htw

end BorrowCheck.LLBCA

end
