module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem namespace_image_of_layout
    {D : BC.DeclCtx} {v w : BC.Value} {ν ρ : SymbolId → SymbolId}
    (hρ : Function.LeftInverse ρ ν)
    (hl : BC.Value.LayoutEquivalent D (v.substSymbols ν) w) :
    (w.substSymbols ρ).substSymbols ν = w := by
  rw [BC.Value.substSymbols_comp]
  calc
    w.substSymbols (ν ∘ ρ) = w.substSymbols id := by
      apply BC.Value.substSymbols_congr
      intro s hs
      rw [← hl.symbols, BC.Value.symbols_substSymbols] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact congrArg ν (hρ t)
    _ = w := BC.Value.substSymbols_id _

theorem return_bound_pullback_namespace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ν₀ ν : SymbolId → SymbolId} {support : Finset SymbolId}
    {x : String} {τ τ_out : BC.Value}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hν : Function.Injective ν) (ha : NamespaceAgrees support ν₀ ν)
    (hs : τ_out.symbols ⊆ support) (hcout : τ_out.Closed)
    (hl : (Ω.toBCWithSymbols ν).lookupVar x = some τ)
    (ht : BC.Subtype D Δ.toBC Γ ∅ τ (τ_out.substSymbols ν₀)) :
    ∃ τ_raw, Ω.toBC.lookupVar x = some τ_raw ∧
      BC.Subtype D Δ.toBC Γ ∅ τ_raw τ_out := by
  classical
  obtain ⟨ρ, hρ⟩ := hν.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hfixed : (τ_out.substSymbols ν₀).substSymbols ρ = τ_out := by
    rw [BC.Value.substSymbols_comp]
    calc
      τ_out.substSymbols (ρ ∘ ν₀) = τ_out.substSymbols id := by
        apply BC.Value.substSymbols_congr
        intro s hmem
        change ρ (ν₀ s) = s
        rw [← ha s (hs hmem)]
        exact hρ s
      _ = τ_out := BC.Value.substSymbols_id _
  have hw := lookupVar_wellFormedL (actual_return_wellFormed hi ν) hl
  have ht' := ht.substSymbols_of_compatRec hD
    (fun hw hl => hw.compat_substSymbols hl ρ) hw
    (lookupVar_closed (namespace_bindings_closed hi ν) hl)
    (BC.Value.ClosedIn.substSymbols ν₀ hcout)
    (lookupVar_wellFormedCS (actual_return_wellFormedCS hi ν) hl)
  rw [hfixed] at ht'
  refine ⟨τ.substSymbols ρ, ?_, ht'⟩
  have hl' := congrArg (Option.map (BC.Value.substSymbols ρ)) hl
  rw [← lookupVar_substSymbols] at hl'
  simpa only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, Option.map_some] using hl'


theorem callee_subtype_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {v w : BC.Value}
    (ν : SymbolId → SymbolId) (hν : Function.Injective ν)
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlen : τs.length = f_d.typeVars.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α)
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hlargs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hforget : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hcallargs : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (hwv : v.WellFormedV D f_d.tyVarCtx) (hww : w.WellFormed D f_d.tyVarCtx)
    (hs : BC.Subtype D f_d.tyVarCtx Ξ ∅ v w) :
    BC.Subtype D Δ (liftContext Γ Ξ σ.applyLft) ∅
      (instantiateValueWithSymbols ν σ v) (instantiateValueWithSymbols ν σ w) := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (sourceCallerSymbols f_d σ saved)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν := by
    apply BC.Value.substSymbols_congr
    intro s hmem
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hmem⟩)
  have hs₀ := hs.substSymbols_of_compatRec hD
    (fun hw hl => hw.compat_substSymbols hl η.symm) hwv.toL hwv.1
    (BC.Value.WellFormed.closed _ hww) hwv.toCS
  have hs₁ := callee_subtype_subst hD hσlft hσty hfresh hsig hwargs hlargs hforget hcallargs
    (hwv.substSymbols η.symm).toLayout (hwv.substSymbols η.symm).toCS hs₀
  simp only [Finset.image_empty] at hs₁
  have hwraw := subst_wellFormedL_of_full hD (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs hcallargs h)
    _ (hwv.toL.substSymbols hwv.1.toLCv η.symm)
  have hs₂ := hs₁.substSymbols_of_compatRec hD
    (fun hw hl => hw.compat_substSymbols hl η) hwraw
    (subst_wellFormedV_of_full (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs hcallargs h)
      _ (hwv.substSymbols η.symm)).1
    (BC.Value.WellFormed.closed _
      (callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs hcallargs (hww.substSymbols η.symm)))
    (subst_wellFormedV_of_full (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs hcallargs h)
      _ (hwv.substSymbols η.symm)).toCS
  rw [instantiate_value_conjugate_wellFormed σ ν η himages v hwv.toL,
    instantiate_value_conjugate_wellFormed σ ν η himages w hww.toL] at hs₂
  exact hs₂

/-- Instantiating a callee value at well-formed (and `callable` at the `Callable`-marked
    parameters) type arguments, with the caller's symbol namespace, keeps it well formed. -/
theorem callee_instantiate_wellFormedV
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {τs : List BC.Value} {v : BC.Value}
    (ν : SymbolId → SymbolId) (hν : Function.Injective ν)
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hcallargs : ∀ j τ, τs[j]? = some τ → f_d.callableClause j = true →
      τ.Callable D Δ)
    (hwv : v.WellFormedV D f_d.tyVarCtx) :
    (instantiateValueWithSymbols ν σ v).WellFormedV D Δ := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν
    (f_d.typeVars.foldl (fun acc a => acc ∪ (σ.applyTy a).symbols) ∅)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν := by
    apply BC.Value.substSymbols_congr
    intro s hmem
    exact hη s ((mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hmem⟩))
  rw [← instantiate_value_conjugate_wellFormed σ ν η himages v hwv.toL]
  exact (subst_wellFormedV_of_full
    (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs hcallargs h) _
    (hwv.substSymbols η.symm)).substSymbols η

theorem instantiate_lookupVar (Ω : BC.Env) (ν : SymbolId → SymbolId)
    (σ : BC.Subst) (x : String) :
    (instantiateEnvWithSymbols ν σ Ω).lookupVar x =
      (Ω.lookupVar x).map (instantiateValueWithSymbols ν σ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [instantiateEnvWithSymbols, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [instantiateEnvWithSymbols, BC.Env.lookupVar, hxy]
          · simpa [instantiateEnvWithSymbols, BC.Env.lookupVar, hxy] using ih

theorem return_bottom_lookup_namespace
    {D : BC.DeclCtx} {Ω : Env} {Ω_s : BC.Env}
    {ν₀ ν ρ : SymbolId → SymbolId} {σ : BC.Subst} {x : String} {τ : BC.Value}
    (h : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν)
      (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ)))
    (hl : Ω_s.lookupVar x = some (.bot τ)) :
    ∃ τ', Ω.toBC.lookupVar x = some (.bot τ') := by
  have hl' : (instantiateEnvWithSymbols ν₀ σ (Ω_s.substSymbols ρ)).lookupVar x =
      some (.bot (τ.subst σ)) := by
    rw [instantiate_lookupVar, lookupVar_substSymbols, hl]
    simp only [Option.map_some, BC.Value.substSymbols, instantiateValueWithSymbols]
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

/-- The bindings of the BC image of a simulated environment with held values are well
    formed. -/
theorem held_namespace_wellFormedV
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env} {held : List Value}
    (hi : Env.SimInvariant D Δ Γ held E) (ν : SymbolId → SymbolId) :
    ∀ p ∈ (E.toBCWithSymbols ν).bindings, p.2.WellFormedV D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))).toBC_V
      hi.core.wellFormedAndLive.declsWf
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols ν

theorem held_namespace_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env} {held : List Value}
    (hi : Env.SimInvariant D Δ Γ held E) (ν : SymbolId → SymbolId) :
    ∀ p ∈ (E.toBCWithSymbols ν).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hwv := hi.core.wellFormedAndLive.bindingsWf
    (b, v) (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))
  have hv := hwv.toBC
  have hvc : v.toBC.LCv [] :=
    BC.Value.ClosedIn.toLCv (hwv.weak hi.core.wellFormedAndLive.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols hvc ν

theorem store_held_result_namespace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {v : Value} {τ τ_dest : BC.Value} {p : BC.Place}
    {π_dest : BC.Path} {Ω_r' : BC.Env} {ν : SymbolId → SymbolId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hvars : ∀ b ∈ (Env.consAnonList [v] Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hto : v.toBCWithSymbols ν = τ) (hm : v.toBC.isMoveable D Δ.toBC)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ τ_dest)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π_dest τ Ω_r') :
    ∃ (old : Value) (π : Path) (Ω_w : Env),
      Place Γ Ω p .mut old π ∧ Forgettable D Δ Γ ∅ false old ∧
      Compat D v old ∧ EnvWrite Ω π v Ω_w ∧
      Env.SimInvariant D Δ Γ [] (Ω_w.pushAnon old) ∧
      (Ω_w.pushAnon old).toBCWithSymbols ν = Ω_r' ∧
      (Ω_w.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω_w.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hwτ : τ.WellFormedL D Δ.toBC := by
    rw [← hto]
    exact (held_value_wellFormed hinv (List.mem_singleton_self _)).toBC.substSymbols
      (held_value_closed hinv (List.mem_singleton_self _)).toLCv ν
  have hwdest := envAccess_wellFormedL (held_namespace_wellFormed hinv ν) hacc
  have hnew : τ.substSymbols ρ = v.toBC := by
    rw [← hto, Value.toBCWithSymbols, BC.Value.substSymbols_comp, hid,
      BC.Value.substSymbols_id]
  have hacc₀ := hacc.substSymbols ρ
  have hwr₀ := hwr.substSymbols ρ
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id] at hacc₀ hwr₀
  rw [hnew] at hwr₀
  have hldest := (envAccess_wellFormed (held_namespace_wellFormedV hinv ν) hacc).1
  have hdrop₀ := hdrop.substSymbols_of_compatRec hD
    (fun hw hl => hw.compat_substSymbols hl ρ) hwdest hldest
    (envAccess_wellFormed (held_namespace_wellFormedV hinv ν) hacc).toCS
  have hlτ : τ.LCv [] := by
    rw [← hto]
    exact BC.Value.ClosedIn.toLCv
      (BC.Value.ClosedIn.substSymbols ν (held_value_closed hinv (List.mem_singleton_self _)))
  have hcompat₀ := hcompat.substSymbolsRec hwτ hwdest hlτ hldest.toLCv ρ
  rw [hnew] at hcompat₀
  obtain ⟨old, π, Ω_w, hp, hd, hb, hc, hw, hi, he, hf, hv⟩ :=
    store_held_result hinv hvars rfl hm hacc₀ hdrop₀ hcompat₀ hwr₀
  have hback := hwr₀.substSymbols ν
  change BC.EnvWrite (Ω.toBCWithSymbols ν) π_dest (v.toBCWithSymbols ν)
    ((Ω_r'.substSymbols ρ).substSymbols ν) at hback
  rw [hto] at hback
  have hout := BC.EnvWrite.det hback hwr
  refine ⟨old, π, Ω_w, hp, hd, hc, hw, hi, ?_, hf, hv⟩
  rw [Env.toBCWithSymbols, he, hout]

end BorrowCheck.LLBCA.Call
