module

public import BorrowCheck.LLBCA.Proofs.Sim.CyclicAccessPreparation

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (LftCtxWellFormed)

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

theorem SharedSubtype.constructor_mutLoan_dead
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target) :
    ∀ {α : Option Lifetime} {inner : Value}, source = .mutLoan α inner →
      LftCtxWellFormed Γ → target.AllValidLifetimes Γ → target.ConstructorHead →
      LftDead Γ α := by
  cases h with
  | refl he =>
      intro α inner hs hΓ hl hh
      subst_vars
      cases α with
      | none => exact .empty
      | some α => simp only [Value.ConstructorHead, Value.ObservationHead] at hh
  | mutLoan hv ht hle hsub =>
      intro α inner hs hΓ hl hh
      cases hv
      cases ht
      cases hs
      rename_i sourceLife targetLife sourceInner targetInner
      cases targetLife with
      | none => exact .leDead (.empty) hle
      | some β => simp only [Value.ConstructorHead, Value.ObservationHead] at hh
  | mutLoanDeadLeft hv ht hd hsub =>
      intro α inner hs hΓ hl hh
      cases hv
      cases hs
      exact hd
  | mutLoanRight hv ht hsub =>
      intro α inner hs hΓ hl hh
      subst_vars
      rename_i β targetInner
      cases β with
      | none => exact hsub.constructor_mutLoan_dead rfl hΓ hl.2 hh
      | some β => simp only [Value.ConstructorHead, Value.ObservationHead] at hh
  | shrLoanRight hv ht hsub =>
      intro α inner hs hΓ hl hh
      subst_vars
      exact hsub.constructor_mutLoan_dead rfl hΓ hl.2 hh
  | mutBorrowDeadRight ht hd hc =>
      intro α inner hs hΓ hl hh
      cases ht
      rename_i β promise current
      cases β with
      | none => simp only [Value.ConstructorHead, Value.ObservationHead] at hh
      | some β => exact (hΓ.not_live_of_dead hd hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro α inner hs hΓ hl hh
      cases ht
      rename_i β current
      cases β with
      | none => simp only [Value.ConstructorHead, Value.ObservationHead] at hh
      | some β => exact (hΓ.not_live_of_dead hd hl.1).elim
  | mutBorrow hv ht hle hc hsub | shrBorrow hv ht hle hsub
  | shrLoan hv ht hsub | shrLoanLeft hv ht hsub | box hv ht hsub
  | tuple hv ht hlen hsub
  | adt hv ht hd hla ha hlt ht' | cons hv ht hh hlen hsub
  | consAdt hv ht hd hh hn hf hlen hsub
  | adtStruct hv ht hd hn hh hf hlen hsub =>
      intro α inner hs hΓ hl hh
      cases hv
      cases hs
  | bot hv ht hc =>
      intro α inner hs hΓ hl hh
      cases ht
      simp only [Value.ConstructorHead, Value.ObservationHead] at hh
termination_by sizeOf target
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf <;> omega

theorem SharedSubtype.constructor_head
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : SharedSubtype D Δ Γ source target)
    (hΓ : LftCtxWellFormed Γ) (hsl : source.AllValidLifetimes Γ)
    (htl : target.AllValidLifetimes Γ) (hh : target.ConstructorHead) :
    source.ConstructorHead := by
  cases h with
  | refl he => cases he; exact hh
  | box hv ht hs | tuple hv ht hlen hs | adt hv ht hd hla ha hlt ht'
  | cons hv ht hh' hlen hs | consAdt hv ht hd hh' hn hf hlen hs
  | adtStruct hv ht hd hn hh' hf hlen hs =>
      cases hv
      exact True.intro
  | mutBorrow hv ht hge hc hs =>
      cases hv
      cases ht
      rename_i α β promise promise' current current'
      cases α with
      | some α => exact True.intro
      | none =>
          cases β with
          | none => exact hh.elim
          | some β => exact (hΓ.not_le_none htl.1 hge).elim
  | shrBorrow hv ht hge hs =>
      cases hv
      cases ht
      rename_i α β current current'
      cases α with
      | some α => exact True.intro
      | none =>
          cases β with
          | none => exact hh.elim
          | some β => exact (hΓ.not_le_none htl.1 hge).elim
  | mutLoan hv ht hle hs =>
      cases hv
      cases ht
      rename_i α β current current'
      cases β with
      | some β => exact hh.elim
      | none =>
          cases α with
          | some α => exact (hΓ.not_le_none hsl.1 hle).elim
          | none => exact hs.constructor_head hΓ hsl.2 htl.2 hh
  | shrLoan hv ht hs =>
      cases hv
      cases ht
      exact hs.constructor_head hΓ hsl.2 htl.2 hh
  | mutLoanDeadLeft hv ht hd hs =>
      cases hv
      subst ht
      rename_i α current
      cases α with
      | none => exact hs.constructor_head hΓ hsl.2 htl hh
      | some α => exact (hΓ.not_live_of_dead hd hsl.1).elim
  | shrLoanLeft hv ht hs =>
      cases hv
      subst ht
      exact hs.constructor_head hΓ hsl.2 htl hh
  | mutLoanRight hv ht hs =>
      subst_vars
      rename_i α source' inner
      cases α with
      | none => exact hs.constructor_head hΓ hsl htl.2 hh
      | some α => exact hh.elim
  | shrLoanRight hv ht hs =>
      subst_vars
      exact hs.constructor_head hΓ hsl htl.2 hh
  | bot hv ht hc =>
      cases ht
      exact hh.elim
  | mutBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α promise current
      cases α with
      | none => exact hh.elim
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      cases ht
      rename_i α current
      cases α with
      | none => exact hh.elim
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim
termination_by sizeOf source + sizeOf target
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
      LftCtxWellFormed Γ → τ.AllValidLifetimes Γ → τ.ConstructorHead →
      SharedSubtypeVT D Δ Γ child τ := by
  induction h with
  | deadMutBorrowSkip hv hs ih | deadShrBorrowSkip hv hs ih
  | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | botEnter hv hs ih | shrLoanLeft hv hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact hs
  | deadMutBorrow hv ht hge hc hs =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      rename_i α β promise promise' current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact (hΓ.not_live_of_dead (.leDead hw.2.1 hge) htl.1).elim
  | deadShrBorrow hv ht hge hs =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      rename_i α β current current' cached
      cases cached with
      | none => simp only [Value.preparationChild, reduceCtorEq] at hdesc
      | some cached =>
          cases β with
          | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
          | some β => exact (hΓ.not_live_of_dead (.leDead hw.1 hge) htl.1).elim
  | virtualMutLoan hv hle hm hs =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      have hd := hs.constructor_mutLoan_dead rfl hΓ htl hh
      exact (UsableSharedLifetime.not_dead hΓ ⟨_, hvl.1, hle⟩ hd).elim
  | fakeMutLoan hv ht hle hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      rename_i α β original inner
      cases β with
      | some β => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | none =>
          simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
          obtain ⟨rfl, rfl⟩ := hdesc
          exact .mutLoanRight rfl (hs.mono (BC.Ctx.Le.kill_self _ none))
  | shrLoan hv ht hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      simp only [Value.preparationChild, Option.some.injEq, Prod.mk.injEq] at hdesc
      obtain ⟨rfl, rfl⟩ := hdesc
      exact .shrLoanRight rfl hs
  | mutLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      cases ht
      rename_i α inner
      cases α with
      | none => exact .mutLoanRight rfl (ih hdesc hw hvl hΓ htl.2 hh)
      | some α => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | shrLoanRight ht hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      cases ht
      exact .shrLoanRight rfl (ih hdesc hw hvl hΓ htl.2 hh)
  | mutBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      cases ht
      rename_i α promise current
      cases α with
      | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      cases ht
      rename_i α current
      cases α with
      | none => simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
      | some α => exact (hΓ.not_live_of_dead hd htl.1).elim
  | botBot hv ht hc | bot ht hc =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      cases ht
      simp only [BC.Value.ConstructorHead, BC.Value.ObservationHead] at hh
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | shrBorrow hv ht hge hs | mutLoan hv hle hm hs | cyclicMutLoan hv hm hs
  | box hv ht hs ih | adt hv ht hd hc hn hi hf hlen hs ih
  | cons hv ht hc hlen hs ih =>
      intro Α allow e child hdesc hw hvl hΓ htl hh
      subst_vars
      simp only [Value.preparationChild, reduceCtorEq] at hdesc

theorem SharedSubtypeVT.cml_constructor_base
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value} {τ : BC.Value}
    (h : SharedSubtypeVT D Δ Γ v τ) :
    ∀ {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {future : BC.Value}
      {suffix : List BC.Value} {Α : BC.LftSet} {allow : Bool},
      v = .cyclicMutLoan vis ℓ α future suffix →
      v.WellFormed D Δ Γ Α allow → D.WellFormed → LftCtxWellFormed Γ →
      τ.AllValidLifetimes Γ → τ.ConstructorHead →
      BC.SharedSubtype D Δ.toBC Γ future τ := by
  induction h with
  | cyclicMutLoan hv hm hs =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases hv
      cases he
      have hb := (hw.2.1.mem_subtype hm).toShared hD hw.2.2.1
      refine BC.SharedSubtype.trans hD hw.2.2.1 ?_ hs
      exact .mutLoanRight rfl rfl (hb.mono (BC.Ctx.Le.kill_self _ _))
  | mutLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases ht
      rename_i β inner
      cases β with
      | none => exact .mutLoanRight rfl rfl (ih he hw hD hΓ hl.2 hh)
      | some β => exact hh.elim
  | shrLoanRight ht hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases ht
      exact .shrLoanRight rfl rfl (ih he hw hD hΓ hl.2 hh)
  | mutBorrowDeadRight ht hd hc =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases ht
      rename_i β promise current
      cases β with
      | none => exact hh.elim
      | some β => exact (hΓ.not_live_of_dead hd hl.1).elim
  | shrBorrowDeadRight ht hd hc =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases ht
      rename_i β current
      cases β with
      | none => exact hh.elim
      | some β => exact (hΓ.not_live_of_dead hd hl.1).elim
  | bot ht hc =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
      cases ht
      exact hh.elim
  | lit hv ht | var hv ht hx | tuple hv ht hlen hs ih
  | mutBorrow hv ht hge hc hs ih | cyclicMutBorrow hv ht hge hc hs
  | deadMutBorrow hv ht hge hc hs | deadMutBorrowSkip hv hs ih
  | shrBorrow hv ht hge hs | deadShrBorrow hv ht hge hs | deadShrBorrowSkip hv hs ih
  | mutLoan hv hle hm hs | virtualMutLoan hv hle hm hs
  | fakeMutLoan hv ht hle hs ih | virtualMutLoanSkip hv hs ih | fakeMutLoanSkip hv hs ih
  | shrLoan hv ht hs ih | box hv ht hs ih | botBot hv ht hc | botEnter hv hs ih
  | adt hv ht hd hc hn hi hf hlen hs ih | cons hv ht hc hlen hs ih | shrLoanLeft hv hs ih =>
      intro vis ℓ α future suffix Α allow he hw hD hΓ hl hh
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
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | enterDeadShrBorrow hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | enterSharedLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.shrLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | enterVirtualMutLoan hv hk hp ih =>
      cases hv
      exact ih hP (hr.append (Read.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | enterFakeMutLoan hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | enterVirtualBottom hv hp ih =>
      cases hv
      exact ih hP (hr.append (Read.bot rfl rfl (.base rfl rfl)))
        (hs.constructor_child rfl (Env.wellFormed_read_at hwf.bindingsWf hr)
          (hwf.allLive_of_envRead hr) hwf.lftWf htl hh)
  | cyclicMutLoan hv hb hp ih =>
      cases hv
      have hbase := hs.cml_constructor_base rfl
        (Env.wellFormed_read_at hwf.bindingsWf hr) hwf.declsWf hwf.lftWf htl hh
      have hrchild := hb.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hcw := Env.wellFormed_read_at hwf.bindingsWf hrchild
      have himage := hwf.toWellFormed.cml_payload_view hwf.declsWf hr hb (List.mem_cons_self)
      have hbound := BC.SharedSubtype.trans hwf.declsWf hcw.toBC himage hbase
      exact ih hP hrchild (SharedSubtypeVT.trans hwf.declsWf hcw
        (hwf.sharedSubtype_refl hrchild (ToBC.total (Value.WellFormed.consIndexed _ hcw)))
        hbound)

end BorrowCheck.LLBCA

end
