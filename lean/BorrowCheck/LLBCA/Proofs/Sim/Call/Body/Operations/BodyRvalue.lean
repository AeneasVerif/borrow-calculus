module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyInstantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem mapped_getElem {α β : Type} {f : α → β} {xs : List α}
    {i : Nat} {y : β} (h : (xs.map f)[i]? = some y) :
    ∃ x, xs[i]? = some x ∧ f x = y := by
  cases hx : xs[i]? with
  | none => simp only [List.getElem?_map, hx, Option.map_none, reduceCtorEq] at h
  | some x =>
      exact ⟨x, rfl, by simpa only [List.getElem?_map, hx, Option.map_some,
        Option.some.injEq] using h⟩

/-- Substitution preserves callability, given that it maps live lifetimes to
    live lifetimes, ADT type arguments with live lifetimes to ones with live
    lifetimes, and callable type variables to callable types. -/
theorem callableAt_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {σ : BC.Subst}
    {live_d live : Option Lifetime → Prop} {allLive_d allLive : BC.Value → Prop}
    (hl : ∀ α, live_d α → live (α.map σ.lft))
    (ha : ∀ τ, allLive_d τ → allLive (τ.subst σ))
    (hv : ∀ a, BC.TyVarCallable Δ_d a → (σ.ty a).CallableAt D Δ live allLive) :
    ∀ τ : BC.Value, τ.CallableAt D Δ_d live_d allLive_d →
      (τ.subst σ).CallableAt D Δ live allLive := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.subst, BC.Value.CallableAt]
  | var a =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simpa only [BC.Value.subst] using hv a h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ⟨hl _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ⟨hl _ h.1, ih h.2⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hall, hτ⟩ := h
      simp only [BC.Value.subst, BC.Value.CallableAt]
      refine ⟨T_d, hT, hC, ?_, ?_, ?_⟩
      · intro β hβ
        obtain ⟨α, hα', rfl⟩ := List.mem_map.mp hβ
        exact hl α (hα α hα')
      · intro τ' hτ'
        obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
        exact ha τ (hall τ hτm)
      · intro j hj hc
        simp only [List.getElem_map]
        have hj' : j < τs.length := by simpa only [List.length_map] using hj
        exact ih _ (List.getElem_mem hj') (hτ j hj' hc)
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.subst, BC.Value.CallableAt, List.mem_map]
      refine ⟨?_, ih h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (h.1 τ' hτ')
  | mutLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | shrLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | resLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | resBorrow =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | bot =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | symbolic =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | ifThenElse =>
      intro h
      simp only [BC.Value.CallableAt] at h

/-- Renaming symbols preserves callability. -/
theorem callableAt_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {live : Option Lifetime → Prop} {allLive : BC.Value → Prop} (ρ : SymbolId → SymbolId)
    (ha : ∀ τ, allLive τ → allLive (τ.substSymbols ρ)) :
    ∀ τ : BC.Value, τ.CallableAt D Δ live allLive →
      (τ.substSymbols ρ).CallableAt D Δ live allLive := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.substSymbols, BC.Value.CallableAt]
  | var => intro h; simpa only [BC.Value.substSymbols] using h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ⟨h.1, ih h.2⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hall, hτ⟩ := h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt]
      refine ⟨T_d, hT, hC, hα, ?_, ?_⟩
      · intro τ' hτ'
        obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
        exact ha τ (hall τ hτm)
      · intro j hj hc
        simp only [List.getElem_map]
        have hj' : j < τs.length := by simpa only [List.length_map] using hj
        exact ih _ (List.getElem_mem hj') (hτ j hj' hc)
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h υ hυ)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.CallableAt] at h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map]
      refine ⟨?_, ih h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (h.1 τ' hτ')
  | mutLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | shrLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | resLoan =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | resBorrow =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | bot =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | symbolic =>
      intro h
      simp only [BC.Value.CallableAt] at h
  | ifThenElse =>
      intro h
      simp only [BC.Value.CallableAt] at h

/-- Callability does not depend on symbol names. -/
theorem callableAt_of_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {live : Option Lifetime → Prop} {allLive : BC.Value → Prop} (ρ : SymbolId → SymbolId)
    (ha : ∀ τ, allLive (τ.substSymbols ρ) → allLive τ) :
    ∀ τ : BC.Value, (τ.substSymbols ρ).CallableAt D Δ live allLive →
      τ.CallableAt D Δ live allLive := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.CallableAt]
  | var => intro h; simpa only [BC.Value.substSymbols] using h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact fun τ hτ => ih τ hτ (h _ ⟨τ, hτ, rfl⟩)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ⟨h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ⟨h.1, ih h.2⟩
  | box τ ih =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      simp only [BC.Value.CallableAt]
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
      obtain ⟨T_d, hT, hC, hα, hall, hτ⟩ := h
      simp only [BC.Value.CallableAt]
      refine ⟨T_d, hT, hC, hα, fun τ hτm => ha τ (hall _ (List.mem_map_of_mem hτm)), ?_⟩
      intro j hj hc
      have hj' : j < (τs.map (BC.Value.substSymbols ρ)).length := by
        simpa only [List.length_map] using hj
      have := hτ j hj' hc
      simp only [List.getElem_map] at this
      exact ih _ (List.getElem_mem hj) this
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact fun υ hυ => ihυ υ hυ (h _ ⟨υ, hυ, rfl⟩)
  | fnPtr τs τ ihs ih =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt, List.mem_map] at h
      simp only [BC.Value.CallableAt]
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 _ ⟨τ', hτ', rfl⟩), ih h.2⟩
  | mutLoan =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | shrLoan =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | resLoan =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | resBorrow =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | bot =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | symbolic =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h
  | ifThenElse =>
      intro h
      simp only [BC.Value.substSymbols, BC.Value.CallableAt] at h

/-- A callee type is callable after instantiation when the caller checked the
    callability clause of every instantiated type parameter, and every
    instantiated type parameter has live lifetimes (a callable ADT needs live
    lifetimes in *all* its type arguments, `doc/BC/09-callable.typ`). -/
theorem callee_callable_subst {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {τs : List BC.Value} {Ξ Γ Γ' : BC.LftCtx}
    {v : BC.Value}
    (hσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true → τ.Callable D Δ Γ)
    (hallSubst : ∀ τ : BC.Value, τ.AllLiveLifetimes Ξ → (τ.subst σ).AllLiveLifetimes Γ')
    (hcaller : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ' (σ.applyLft α))
    (h : v.Callable D f_d.tyVarCtx Ξ) : (v.subst σ).Callable D Δ Γ' := by
  apply callableAt_subst ?_ hallSubst ?_ v h
  · intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hlive α hα
  · intro a ha
    simp only [BC.TyVarCallable, BC.FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
    rcases ha with ⟨i, hi, hm, he⟩ | ⟨i, hi, hf, he⟩ | ⟨i, hi, hcl, he⟩
    · have hc := congrArg BC.TyVarConstraint.capability he
      cases hc
    · have hc := congrArg BC.TyVarConstraint.capability he
      cases hc
    · injection he with hn hc
      have hget := hσ i _ (List.getElem?_eq_getElem hi)
      rw [← hn] at hget
      refine BC.Value.CallableAt.mono (fun α hα => ?_)
        (fun τ hτ => BC.Value.AllLiveLifetimes.monoLive hcaller τ hτ) _
        (hargs i _ hget (by simp [BC.FunDecl.callableClause, hcl]))
      cases α with
      | none => exact hα.elim
      | some α => exact hcaller α hα

/-- Substituting an instantiated signature substitutes its arguments. -/
theorem sig_subst_of_wellFormed {D : BC.DeclCtx} {σ : BC.Subst}
    {f_d : BC.FunDecl} {αs : List Lifetime} {τs : List BC.Value}
    (hlen : f_d.typeVars.length ≤ τs.length)
    (hw : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      τ.WellFormed D f_d.tyVarCtx) :
    (f_d.sig (αs.map some) τs).type.subst σ =
      (f_d.sig ((αs.map σ.lft).map some) (τs.map (BC.Value.subst σ))).type := by
  have hone : ∀ τ : BC.Value, τ.WellFormed D f_d.tyVarCtx →
      (τ.substDecl f_d.binders (αs.map some) τs).subst σ =
        τ.substDecl f_d.binders ((αs.map σ.lft).map some) (τs.map (BC.Value.subst σ)) :=
    fun τ hτ => substFunDecl_subst_of_wellFormed hlen hτ
  simp only [BC.FunDecl.sig, BC.Value.subst]
  rw [List.map_map]
  congr 1
  · apply List.map_congr_left
    intro p hp
    exact hone p.2 (hw _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩)))
  · exact hone _ (hw _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem evalRv_subst {D : BC.DeclCtx} {Δ_d Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {σ : BC.Subst} {Ω Ω' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value}
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hwf : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hvalid : ∀ υ : BC.Value, υ.AllValidLifetimes Ξ → (υ.subst σ).AllValidLifetimes Γ)
    (hallLive : ∀ υ : BC.Value, υ.AllLiveLifetimes Ξ → (υ.subst σ).AllLiveLifetimes Γ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy Δ_d υ υ' → BC.Copy Δ (υ.subst σ) (υ'.subst σ))
    (hshared : ∀ υ υ' : BC.Value, υ.ArityOk D → υ'.ArityOk D →
      BC.SharedSubtype D Δ_d Ξ υ υ' → BC.SharedSubtype D Δ Γ (υ.subst σ) (υ'.subst σ))
    (hforget : ∀ (a : BC.Value) inside, a.WellFormed D Δ_d →
      BC.Forgettable D Δ_d Ξ ∅ inside a → BC.Forgettable D Δ Γ ∅ inside (a.subst σ))
    (hcallable : ∀ a : BC.Value, a.WellFormed D Δ_d → a.Callable D Δ_d Ξ →
      (a.subst σ).Callable D Δ Γ)
    (h : BC.EvalRv D Δ_d Ξ Ω rv τ Ω') (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_d) :
    BC.EvalRv D Δ Γ (substEnv σ Ω) (rv.subst σ) (τ.subst σ) (substEnv σ Ω') ∧
      τ.WellFormed D Δ_d ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ_d := by
  have hL : σ.lft = σ.applyLft := by rfl
  cases h with
  | op he hop =>
      subst he
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst]
      exact .op rfl hop'
  | mutBorrow he ha hc hvalidP hb hge hwrite hτ =>
      subst he; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwp := (BC.Compat.wellFormed_iff hD hc).mpr hwc
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.mutLoan rfl hc)⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .mutBorrow rfl ha' (compat_subst hD hwp.arityOk hc)
          (hvalid _ hvalidP) (hlive _ hb) (hm.le hge) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · simp only [BC.Value.WellFormed]
        exact ⟨hc, hwp, hwc⟩
  | resBorrow he hτ ha hα hβ hge hpc hpf hpLive hfLive hwrite =>
      subst he; subst hτ
      have hwc := envAccess_wellFormed hw ha
      have hwp := (BC.Compat.wellFormed_iff hD hpc).mpr hwc
      have hwf' := (BC.Compat.wellFormed_iff hD hpf).mp hwp
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.resLoan rfl hpc (hpc.symm.trans hpf) (.refl rfl))⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .resBorrow rfl rfl ha' (hlive _ hα) (hlive _ hβ) (hm.le hge)
          (compat_subst hD hwp.arityOk hpc) (compat_subst hD hwp.arityOk hpf)
          (hvalid _ hpLive) (hvalid _ hfLive) ?_
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · exact BC.Value.WellFormed.resBorrow_iff.mpr ⟨hpf, hwp, hwf'⟩
  | shrBorrowFresh he ha hb hge hss hvalidC hwrite hτ =>
      subst he; subst hτ
      have hwa := envAccess_wellFormed hw ha
      have hc := hss.toCompat hD hwa
      have hwc := (BC.Compat.wellFormed_iff hD hc).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa] at ha'
      refine ⟨?_, ?_, envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.shrLoan rfl (.refl rfl))⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        refine .shrBorrowFresh rfl ha' (hlive _ hb) (hm.le hge)
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) ?_ rfl
        simpa only [BC.Value.subst, Option.map_some, hL] using
          envWrite_subst (σ := σ) hwrite
      · simpa only [BC.Value.WellFormed] using hwc
  | shrBorrowBorrow he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      have hwl := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwl
      have hwa := read_wellFormed (access_read hproj) hwl
      have hwc := (BC.Compat.wellFormed_iff hD (hss.toCompat hD hwa)).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowBorrow rfl ha' (hlive _ hb) (hm.le hge) hp'
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · simpa only [BC.Value.WellFormed] using hwc
  | shrBorrowLoan he ha hb hge hproj hss hvalidC hτ hout =>
      subst he; subst hτ; subst hout
      have hwl := envAccess_wellFormed hw ha
      simp only [BC.Value.WellFormed] at hwl
      have hwa := read_wellFormed (access_read hproj) hwl
      have hwc := (BC.Compat.wellFormed_iff hD (hss.toCompat hD hwa)).mp hwa
      have ha' := envAccess_subst hm hlive ha
      simp only [substCapa, BC.Value.subst, Option.map_some, hL] at ha'
      have hp' := access_subst hm hlive hproj
      simp only [substCapa] at hp'
      refine ⟨?_, ?_, hw⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst, Option.map_some, hL]
        exact .shrBorrowLoan rfl ha' (hlive _ hb) (hm.le hge) hp'
          (hshared _ _ hwa.arityOk hwc.arityOk hss) (hvalid _ hvalidC) rfl rfl
      · simpa only [BC.Value.WellFormed] using hwc
  | boolNeg he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, hτ, hout⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .boolNeg rfl (by simpa only [BC.Value.subst] using hop') rfl
  | u32Add he hop₀ hop₁ hτ =>
      subst he; subst hτ
      obtain ⟨hop₀', hτ₀, hw₀⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₀ hw
      obtain ⟨hop₁', hτ₁, hw₁⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop₁ hw₀
      refine ⟨?_, hτ₁, hw₁⟩
      simp only [BC.Rvalue.subst, BC.Value.subst]
      exact .u32Add rfl (by simpa only [BC.Value.subst] using hop₀')
        (by simpa only [BC.Value.subst] using hop₁') rfl
  | new he hop hτ =>
      subst he; subst hτ
      obtain ⟨hop', hτ, hout⟩ := evalOp_subst hD hm hlive hwf hmove hcopy hop hw
      refine ⟨?_, ?_, hout⟩
      · simp only [BC.Rvalue.subst, BC.Value.subst]
        exact .new rfl hop' rfl
      · simpa only [BC.Value.WellFormed] using hτ
  | @fnPtr f f_d αs τs s τ_fn he hf hlα hlτ hs hsig hαs hτv hτw hcons hmv hfg hcl
      hcallsig hτ hΩ =>
      subst he; subst hτ; subst hΩ; subst hsig; subst hs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hdecltypes, -⟩ := hD.2 _ _ hf
      have hlen : f_d.typeVars.length ≤ τs.length := Nat.le_of_eq hlτ.symm
      have hsigWF : (f_d.sig (αs.map some) τs).type.WellFormed D Δ_d := by
        simp only [BC.FunDecl.sig, BC.Value.WellFormed.fnPtr_iff, List.mem_map]
        refine ⟨?_, substFunDecl_wellFormed hD hlτ hτw
          (hdecltypes _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
        rintro _ ⟨p, hp, rfl⟩
        exact substFunDecl_wellFormed hD hlτ hτw (hdecltypes _ (List.mem_append_left _
          (List.mem_map.mpr ⟨p, List.mem_append_left _ hp, rfl⟩)))
      have hsigEq := sig_subst_of_wellFormed (σ := σ) (αs := αs) hlen hdecltypes
      refine ⟨?_, hsigWF, hw⟩
      simp only [BC.Rvalue.subst]
      refine .fnPtr rfl hf (by simpa using hlα) (by simpa using hlτ) rfl hsigEq
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hsigEq ▸ hcallable _ hsigWF hcallsig) rfl rfl
      · intro α ha
        obtain ⟨β, hb, rfl⟩ := List.mem_map.mp ha
        exact hlive β (hαs β hb)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hallLive υ (hτv υ hυ)
      · intro τ hτ
        obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hτ
        exact hwf υ (hτw υ hυ)
      · rw [BC.FunDecl.satisfies_sig_map_some_iff] at hcons ⊢
        intro c hc
        rw [hL, lftSubst_map, lftSubst_map]
        exact hm.le (hcons c hc)
      · intro j τ hj hmj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hmove υ (hmv j υ hυ hmj)
      · intro j τ hj hfj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hforget υ false (hτw υ (List.mem_of_getElem? hυ)) (hfg j υ hυ hfj)
      · intro j τ hj hcj
        obtain ⟨υ, hυ, rfl⟩ := mapped_getElem hj
        exact hcallable υ (hτw υ (List.mem_of_getElem? hυ)) (hcl j υ hυ hcj)

end BorrowCheck.LLBCA.Call

end
