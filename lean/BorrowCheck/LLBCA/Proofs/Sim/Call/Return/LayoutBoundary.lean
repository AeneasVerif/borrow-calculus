module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceResult
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem SourceOutcomeWithSymbols.preimage
    {D : BC.DeclCtx} {f_d : BC.FunDecl} {Γ Ξ' : BC.LftCtx}
    {σ : BC.Subst} {ν ρ : SymbolId → SymbolId} {F K : Finset SymbolId}
    {Out : Set BC.Outcome} {r : BC.Result} {Ω' : BC.Env}
    (h : SourceOutcomeWithSymbols D f_d Γ σ ν ρ F K Out (.state r Ξ' Ω')) :
    ∃ Ξ Ω, .state r Ξ Ω ∈ Out ∧ Ξ' = liftContext Γ Ξ σ.applyLft ∧
      BC.Env.LayoutEquivalent D Ω' (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) ∧
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace F K (Ω.substSymbols ρ) := by
  obtain ⟨o, ho, he, hw⟩ := h
  cases o with
  | abort => cases he
  | state r' Ξ Ω =>
      obtain ⟨hr, hΞ, hΩ⟩ := he
      subst r'
      exact ⟨Ξ, Ω, ho, hΞ, hΩ, hw r Ξ Ω rfl⟩

theorem layout_lookupVar {D : BC.DeclCtx} {Ω Ω' : BC.Env}
    (h : BC.Env.LayoutEquivalent D Ω Ω') {x : String} {τ' : BC.Value}
    (hl : Ω'.lookupVar x = some τ') :
    ∃ τ, Ω.lookupVar x = some τ ∧ BC.Value.LayoutEquivalent D τ τ' := by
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

theorem lookupVar_substSymbols (Ω : BC.Env) (ρ : SymbolId → SymbolId) (x : String) :
    (Ω.substSymbols ρ).lookupVar x = (Ω.lookupVar x).map (BC.Value.substSymbols ρ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [BC.Env.substSymbols, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [BC.Env.substSymbols, BC.Env.lookupVar, hxy]
          · simpa [BC.Env.substSymbols, BC.Env.lookupVar, hxy] using ih

theorem actual_return_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols ν).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hwv := hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  have hv := hwv.toBC
  have hvc : v.toBC.LCv [] :=
    BC.Value.ClosedIn.toLCv (hwv.weak hi.core.wellFormedAndLive.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols hvc ν

/-- The `callable` part of well-formedness of the actual bindings, renamed. -/
theorem actual_return_wellFormedCS {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols ν).bindings, p.2.WellFormedCS D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hwv := hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)
  have hcs := (hwv.weak hi.core.wellFormedAndLive.declsWf).toBC_CS
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact BC.Value.WellFormedCS.substSymbols ν _ hcs

theorem namespace_bindings_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {held : List Value} (hi : Env.SimInvariant D Δ Γ held Ω)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols ν).bindings, p.2.Closed := by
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
      exact BC.Value.ClosedIn.substSymbols ν hv

theorem lookupVar_closed {Ω : BC.Env} {x : String} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.Closed) (hl : Ω.lookupVar x = some τ) : τ.Closed := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

theorem lookupVar_wellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {x : String} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (hl : Ω.lookupVar x = some τ) : τ.WellFormedV D Δ := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

theorem lookupVar_wellFormedCS {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {x : String} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedCS D Δ)
    (hl : Ω.lookupVar x = some τ) : τ.WellFormedCS D Δ := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

theorem lookupVar_wellFormedL {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ω : BC.Env} {x : String} {τ : BC.Value}
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ)
    (hl : Ω.lookupVar x = some τ) : τ.WellFormedL D Δ := by
  obtain ⟨i, hf, hg⟩ := bc_lookupVar_resolve hl
  exact hw (x, τ) (List.mem_of_getElem? hg)

/-- A symbol-free declared type can acquire semantic symbols only from caller
    type images, including when it contains arbitrary layout annotations. -/
theorem declared_subst_symbols {f_d : BC.FunDecl} {σ : BC.Subst}
    (saved : Env) {τ : BC.Value}
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hτ : τ.symbols = ∅) :
    (τ.subst σ).symbols ⊆ sourceCallerSymbols f_d σ saved := by
  intro s hs
  by_contra hn
  have himages : ∀ a, s ∉ (σ.applyTy a).symbols := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · intro hs
      apply hn
      apply Finset.mem_union_right
      exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
        (Or.inr ⟨a, ha, hs⟩)
    · simp [hfallback a ha, BC.Value.symbols]
  exact value_subst_avoids himages τ (by simp [hτ]) hs

theorem return_bottom_lookup
    {D : BC.DeclCtx} {Ω : Env} {Ω_s : BC.Env}
    {ν ρ : SymbolId → SymbolId} {σ : BC.Subst} {x : String} {τ : BC.Value}
    (h : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν)
      (substEnv σ (Ω_s.substSymbols ρ)))
    (hl : Ω_s.lookupVar x = some (.bot τ)) :
    ∃ τ', Ω.toBC.lookupVar x = some (.bot τ') := by
  have hl' : (substEnv σ (Ω_s.substSymbols ρ)).lookupVar x =
      some (.bot (τ.subst σ)) := by
    rw [substEnv_lookupVar, lookupVar_substSymbols, hl]
    simp only [Option.map_some, BC.Value.substSymbols, BC.Value.subst]
  obtain ⟨τ_actual, ha, hr⟩ := layout_lookupVar h hl'
  rw [Env.toBCWithSymbols, lookupVar_substSymbols] at ha
  obtain ⟨τ_raw, hraw, he⟩ := Option.map_eq_some_iff.mp ha
  have hb := hr.isBot
  rw [← he] at hb
  cases τ_raw with
  | bot τ' => exact ⟨τ', hraw⟩
  | lit | var | symbolic | ifThenElse | tuple | mutBorrow | shrBorrow
  | mutLoan | shrLoan | resBorrow | resLoan | box | adt | cons | fnPtr =>
      simp only [BC.Value.substSymbols, BC.Value.isBot, Bool.false_eq_true] at hb

end BorrowCheck.LLBCA.Call
