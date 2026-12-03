module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The source outcome of an actual outcome whose source outcomes are not unit outcomes;
    it is not pending, hence layout equivalent. -/
theorem SourceOutcomeWithSymbolicIds.preimage
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl} {Γ Ξ' : BC.LftCtx}
    {σ : BC.RenSubst} {ν ρ : SymbolicId → SymbolicId} {F K : Finset SymbolicId}
    {Out : Set BC.Outcome} {r : BC.Result} {Ω' : BC.Env}
    (h : SourceOutcomeWithSymbolicIds D Δ f_d Γ σ ν ρ F K Out (.state r Ξ' Ω'))
    (hr : ∀ Ξ Ω, BC.Outcome.state r Ξ Ω ∈ Out → r ≠ .unit) :
    ∃ Ξ Ω, .state r Ξ Ω ∈ Out ∧ Ξ' = liftContext Γ Ξ σ.applyLft ∧
      BC.Env.LayoutEquivalent D Ω' (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace F K (Ω.substSymbolicIds ρ) := by
  obtain ⟨o, ho, he, hw⟩ := h
  cases o with
  | state r' Ξ Ω =>
      obtain ⟨hr', hΞ, hΩ⟩ := he
      subst r'
      exact ⟨Ξ, Ω, ho, hΞ, hΩ.resolve_right fun hp => hr Ξ Ω ho hp.1,
        hw r Ξ Ω rfl⟩

theorem layout_lookupVar {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') {x : String} {τ' : BC.Ty}
    (hl : Ω'.lookupVar x = some τ') :
    ∃ τ, Ω.lookupVar x = some τ ∧ BC.Ty.LayoutEquivalent D τ τ' := by
  unfold BC.Env.lookupVar at hl ⊢
  unfold BC.Env.LayoutEquivalent at h
  generalize Ω.bindings = ps, Ω'.bindings = qs at *
  induction h with
  | nil => simp at hl
  | @cons p q ps qs hp htail ih =>
      by_cases hx : x = p.1
      · have hx' : x = q.1 := hx.trans hp.1
        simp only [List.find?_cons, hx', decide_true, Option.map_some,
          Option.some.injEq] at hl
        exact ⟨p.2, by simp [hx], hl ▸ hp.2⟩
      · have hx' : x ≠ q.1 := fun he => hx (he.trans hp.1.symm)
        simp only [List.find?_cons, hx', decide_false] at hl
        simpa only [List.find?_cons, hx, decide_false, Bool.false_eq_true,
          ↓reduceIte] using ih hl

theorem lookupVar_substSymbolicIds (Ω : BC.Env) (ρ : SymbolicId → SymbolicId) (x : String) :
    (Ω.substSymbolicIds ρ).lookupVar x = (Ω.lookupVar x).map (BC.Ty.substSymbolicIds ρ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [BC.Env.substSymbolicIds, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [BC.Env.substSymbolicIds, BC.Env.lookupVar, hxy]
          · simpa [BC.Env.substSymbolicIds, BC.Env.lookupVar, hxy] using ih

theorem actual_return_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hwv := hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  have hv := hwv.toBC
  have hvc : v.toBC.LCv [] :=
    BC.Ty.ClosedIn.toLCv (hwv.weak hi.core.wellFormedAndLive.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds hvc ν

theorem namespace_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {held : List Value} (hi : Env.SimInvariant D Δ Γ held Ω)
    (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings, p.2.Closed := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hw := hi.core.wellFormedAndLive
  have hmem := mem_consAnonList_of_mem (held := held) (Env.mem_bindings_of_mem_curFrame hm)
  have hv := ((hw.bindingsWf _ hmem).weak hw.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact BC.Ty.ClosedIn.substSymbolicIds ν hv

theorem lookupVar_closed {Ω : BC.Env} {x : String} {τ : BC.Ty}
    (hw : ∀ p ∈ Ω.bindings, p.2.Closed) (hl : Ω.lookupVar x = some τ) : τ.Closed := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

theorem lookupVar_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {x : String} {τ : BC.Ty}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hl : Ω.lookupVar x = some τ) : τ.WellFormedV D Δ := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

theorem lookupVar_wellFormedL {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {x : String} {τ : BC.Ty}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hl : Ω.lookupVar x = some τ) : τ.WellFormedL D Δ := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

/-- A symbol-free declared type can acquire semantic symbolic ids only from caller
    type images, including when it contains arbitrary layout annotations. -/
theorem declared_subst_symbolicIds {f_d : BC.FunDecl} {σ : BC.RenSubst}
    (saved : Env) {τ : BC.Ty}
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hτ : τ.symbolicIds = ∅) :
    (τ.subst σ).symbolicIds ⊆ sourceCallerSymbolicIds f_d σ saved := by
  intro s hs
  by_contra hn
  have himages : ∀ a, s ∉ (σ.applyTy a).symbolicIds := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · intro hs
      apply hn
      apply Finset.mem_union_right
      exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
        (Or.inr ⟨a, ha, hs⟩)
    · simp [hfallback a ha, BC.Ty.symbolicIds]
  exact value_subst_avoids himages τ (by simp [hτ]) hs

theorem return_bottom_lookup
    {D : BC.DeclCtx} {Ω : Env} {Ω_s : BC.Env}
    {ν ρ : SymbolicId → SymbolicId} {σ : BC.RenSubst} {x : String} {τ : BC.Ty}
    (h : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbolicIds ν)
      (substEnv σ (Ω_s.substSymbolicIds ρ)))
    (hl : Ω_s.lookupVar x = some (.bot τ)) :
    ∃ τ', Ω.toBC.lookupVar x = some (.bot τ') := by
  have hl' : (substEnv σ (Ω_s.substSymbolicIds ρ)).lookupVar x =
      some (.bot (τ.subst σ)) := by
    rw [substEnv_lookupVar, lookupVar_substSymbolicIds, hl]
    simp only [Option.map_some, BC.Ty.substSymbolicIds, BC.Ty.subst]
  obtain ⟨τ_actual, ha, hr⟩ := layout_lookupVar h hl'
  rw [Env.toBCWithSymbolicIds, lookupVar_substSymbolicIds] at ha
  obtain ⟨τ_raw, hraw, he⟩ := Option.map_eq_some_iff.mp ha
  have hb := hr.isBot
  rw [← he] at hb
  cases τ_raw with
  | bot τ' => exact ⟨τ', hraw⟩
  | lit | var | symbolic | ifThenElse | tuple | mutBorrow | shrBorrow
  | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | fnPtr | variants =>
      simp only [BC.Ty.substSymbolicIds, BC.Ty.isBot, Bool.false_eq_true] at hb

end BorrowCheck.LLBCA.Call
