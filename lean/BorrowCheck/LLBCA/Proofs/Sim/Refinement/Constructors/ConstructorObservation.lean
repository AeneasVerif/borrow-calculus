module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicAccessPreparation

@[expose] public section

namespace BorrowCheck.BC


/-- Heads at which constructor-only information can change, including
    transparent initial-view loans but excluding opaque ended borrows. -/
def Value.ConstructorHead : Value → Prop
  | .mutLoan none τ | .shrLoan _ τ => τ.ConstructorHead
  | τ => τ.ObservationHead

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
  case h_9 => exact h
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
  | lit | var | bot =>
      rcases hh with hh | ⟨kind, β, vs, hh⟩
      · cases hh
      · cases hh
termination_by sizeOf v

theorem SharedSubtype.constructor_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target) :
    ∀ {α : Option Lifetime} {inner : Value}, source = .mutLoan α inner →
      target.AllValidLifetimes Γ → target.ConstructorHead →
      LftDead Γ α := by
  intro α inner hs hl hh
  subst source
  cases target with
  | mutLoan β τ =>
      cases β with
      | none =>
          have h' := SharedSubtype.transRule h (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          exact h'.constructor_mutLoan_dead rfl hl.2 hh
      | some => exact hh.elim
  | shrLoan β τ =>
      have h' := SharedSubtype.transRule h (.shrLoanLeft rfl rfl (.refl rfl))
      exact h'.constructor_mutLoan_dead rfl hl.2 hh
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot =>
      exact (h.observation_source hh hl).1
termination_by sizeOf target
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem SharedSubtype.constructor_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hsl : source.AllValidLifetimes Γ)
    (htl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    source.ConstructorHead := by
  cases target with
  | mutLoan α τ =>
      cases α with
      | none =>
          have h' := SharedSubtype.transRule h (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
          exact h'.constructor_head hsl htl.2 hh
      | some => exact hh.elim
  | shrLoan α τ =>
      have h' := SharedSubtype.transRule h (.shrLoanLeft rfl rfl (.refl rfl))
      exact h'.constructor_head hsl htl.2 hh
  | lit | var | tuple | mutBorrow | shrBorrow | box | adt | cons | bot =>
      exact Value.constructorHead_of_observed hsl (h.observed_head hh htl)
termination_by sizeOf target
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem SharedSubtypeVT.constructor_child
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {Α : BC.LftSet} {allow : Bool} {e : PathElem} {child : Value},
      v.preparationChild = some (e, child) →
      v.WellFormed D Δ Γ Α allow → v.AllValidLifetimes Γ →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | deadMutBorrowSkip hv hs ih | deadShrBorrowSkip hv hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | deadMutBorrow hv ht hge hc hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β promise promise' current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact ((BC.LftDead.leDead hw.2.1 hge).not_live htl.1).elim
  | deadShrBorrow hv ht hge hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      rename_i α β current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact ((BC.LftDead.leDead hw.1 hge).not_live htl.1).elim
  | virtualMutLoan hv hle hm hs =>
      intro Α allow e child hdesc hw hvl htl hh
      subst_vars
      have hd := hs.constructor_mutLoan_dead rfl htl hh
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

theorem SharedSubtypeVT.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      BC.SharedSubtype D Δ.toBC Γ future τ := by
  induction h with
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases hv
      cases he
      have hb := (hw.2.1.mem_subtype hm).toShared hD hw.2.2.1
      refine BC.SharedSubtype.trans hD hw.2.2.1 ?_ hs
      exact .mutLoanRight rfl rfl (hb.mono (BC.Ctx.Le.kill_self _ _))
  | mutLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      rename_i β inner
      cases β with
      | none => exact .mutLoanRight rfl rfl (ih he hw hD hl.2 hh)
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hl hh
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hl.2 hh)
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

/-- Constructor-sensitive shared observations move forward along an actual
    transparent continuation. This does not claim arbitrary shared-view
    determinism or a reverse image bound. -/
theorem PlaceEval.constructor_observation_forward
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v out : Value} {P : Projs} {k : Capa} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hp : PlaceEval Γ Ω pre v P k out π) (hP : P = [])
    (hr : EnvRead Ω pre v) (hs : SharedSubtypeVT D Δ Γ v τ)
    (htl : τ.AllValidLifetimes Γ) (hh : τ.ConstructorHead) :
    SharedSubtypeVT D Δ Γ out τ := by
  induction hp with
  | base hQ hv => cases hv; exact hs
  | derefBox hv hQ hp ih | derefMutBorrow hv hQ hk hp ih
  | derefMutBorrowDerefCapa hv hQ hk hle hp ih
  | fieldTuple hv hi hQ hp ih | fieldAdt hv hi hQ hp ih =>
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
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr) hwf.declsWf htl hh
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild
      have himage := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hb (List.mem_cons_self)
      have hbound := BC.SharedSubtype.trans hwf.declsWf hcw.toBC himage hbase
      exact ih hP hrchild (SharedSubtypeVT.trans hwf.declsWf hcw
        (hwf.sharedSubtype_refl hrchild rfl)
        hbound)

end BorrowCheck.LLBCA

end
