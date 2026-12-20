module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.LLBCA.Proofs.RenSubst


@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem namespace_image_of_layout
    {D : BC.DeclCtx} {v w : BC.Ty} {ν ρ : SymbolicId → SymbolicId}
    (hρ : Function.LeftInverse ρ ν)
    (hl : BC.Ty.LayoutEquivalent D (v.substSymbolicIds ν) w) :
    (w.substSymbolicIds ρ).substSymbolicIds ν = w := by
  rw [BC.Ty.substSymbolicIds_comp]
  calc
    w.substSymbolicIds (ν ∘ ρ) = w.substSymbolicIds id := by
      apply BC.Ty.substSymbolicIds_congr
      intro s hs
      rw [← hl.symbolicIds, BC.Ty.symbolicIds_substSymbolicIds] at hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact congrArg ν (hρ t)
    _ = w := BC.Ty.substSymbolicIds_id _

theorem return_bound_pullback_namespace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ν₀ ν : SymbolicId → SymbolicId} {support : Finset SymbolicId}
    {x : String} {τ τ_out : BC.Ty}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hν : Function.Injective ν) (ha : NamespaceAgrees support ν₀ ν)
    (hs : τ_out.symbolicIds ⊆ support) (hcout : τ_out.Closed)
    (hl : (Ω.toBCWithSymbolicIds ν).lookupVar x = some τ)
    (ht : BC.Subtype D Δ.toBC Γ ∅ τ (τ_out.substSymbolicIds ν₀)) :
    ∃ τ_raw, Ω.toBC.lookupVar x = some τ_raw ∧
      BC.Subtype D Δ.toBC Γ ∅ τ_raw τ_out := by
  classical
  obtain ⟨ρ, hρ⟩ := hν.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hfixed : (τ_out.substSymbolicIds ν₀).substSymbolicIds ρ = τ_out := by
    rw [BC.Ty.substSymbolicIds_comp]
    calc
      τ_out.substSymbolicIds (ρ ∘ ν₀) = τ_out.substSymbolicIds id := by
        apply BC.Ty.substSymbolicIds_congr
        intro s hmem
        change ρ (ν₀ s) = s
        rw [← ha s (hs hmem)]
        exact hρ s
      _ = τ_out := BC.Ty.substSymbolicIds_id _
  have hw := lookupVar_wellFormedL (actual_return_wellFormed hi ν) hl
  have ht' := ht.substSymbolicIds_of_compatRec hD
    (fun hw hl => hw.compat_substSymbolicIds hl ρ) hw
    (lookupVar_closed (namespace_bindings_closed hi ν) hl)
    (BC.Ty.ClosedIn.substSymbolicIds ν₀ hcout)
  rw [hfixed] at ht'
  refine ⟨τ.substSymbolicIds ρ, ?_, ht'⟩
  have hl' := congrArg (Option.map (BC.Ty.substSymbolicIds ρ)) hl
  rw [← lookupVar_substSymbolicIds] at hl'
  simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id, Option.map_some] using hl'


theorem callee_subtype_namespace
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {v w : BC.Ty}
    (ν : SymbolicId → SymbolicId) (hν : Function.Injective ν)
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlen : τs.length = f_d.typeVars.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α)
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hlargs : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (hforget : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwv : v.WellFormedV D f_d.tyVarCtx) (hww : w.WellFormed D f_d.tyVarCtx)
    (hs : BC.Subtype D f_d.tyVarCtx Ξ ∅ v w) :
    BC.Subtype D Δ (liftContext Γ Ξ σ.applyLft) ∅
      (instantiateValueWithSymbolicIds ν σ v) (instantiateValueWithSymbolicIds ν σ w) := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (sourceCallerSymbolicIds f_d σ saved)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν := by
    apply BC.Ty.substSymbolicIds_congr
    intro s hmem
    apply hη
    apply Finset.mem_union_right
    exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hmem⟩)
  have hs₀ := hs.substSymbolicIds_of_compatRec hD
    (fun hw hl => hw.compat_substSymbolicIds hl η.symm) hwv.toL hwv.1
    (BC.Ty.WellFormed.closed _ hww)
  have hs₁ := callee_subtype_subst hD hσlft hσty hfresh hsig hwargs hlargs hforget
    (hwv.substSymbolicIds η.symm).toLayout hs₀
  simp only [Finset.image_empty] at hs₁
  have hwraw := subst_wellFormedL_of_full hD (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen
      hσty hwargs h)
    _ (hwv.toL.substSymbolicIds hwv.1.toLCv η.symm)
  have hs₂ := hs₁.substSymbolicIds_of_compatRec hD
    (fun hw hl => hw.compat_substSymbolicIds hl η) hwraw
    (subst_wellFormedV_of_full (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs h)
      _ (hwv.substSymbolicIds η.symm)).1
    (BC.Ty.WellFormed.closed _
      (callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs (hww.substSymbolicIds η.symm)))
  rw [instantiate_value_conjugate_wellFormed σ ν η himages v hwv.toL,
    instantiate_value_conjugate_wellFormed σ ν η himages w hww.toL] at hs₂
  exact hs₂

/-- Instantiating a callee value at well-formed type arguments, with the caller's symbol
    namespace, keeps it well formed. -/
theorem callee_instantiate_wellFormedV
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl} {σ : BC.RenSubst}
    {τs : List BC.Ty} {v : BC.Ty}
    (ν : SymbolicId → SymbolicId) (hν : Function.Injective ν)
    (hD : D.WellFormed) (hwf : f_d.WellFormed D)
    (hlen : τs.length = f_d.typeVars.length)
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hwargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hwv : v.WellFormedV D f_d.tyVarCtx) :
    (instantiateValueWithSymbolicIds ν σ v).WellFormedV D Δ := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν
    (f_d.typeVars.foldl (fun acc a => acc ∪ (σ.applyTy a).symbolicIds) ∅)
  have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
      (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν := by
    apply BC.Ty.substSymbolicIds_congr
    intro s hmem
    exact hη s ((mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
      (Or.inr ⟨a, ha, hmem⟩))
  rw [← instantiate_value_conjugate_wellFormed σ ν η himages v hwv.toL]
  exact (subst_wellFormedV_of_full
    (fun _ h => callee_wellFormed_subst hD hwf.2.1 hlen hσty hwargs h) _
    (hwv.substSymbolicIds η.symm)).substSymbolicIds η

theorem instantiate_lookupVar (Ω : BC.Env) (ν : SymbolicId → SymbolicId)
    (σ : BC.RenSubst) (x : String) :
    (instantiateEnvWithSymbolicIds ν σ Ω).lookupVar x =
      (Ω.lookupVar x).map (instantiateValueWithSymbolicIds ν σ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [instantiateEnvWithSymbolicIds, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [instantiateEnvWithSymbolicIds, BC.Env.lookupVar, hxy]
          · simpa [instantiateEnvWithSymbolicIds, BC.Env.lookupVar, hxy] using ih

theorem return_bottom_lookup_namespace
    {D : BC.DeclCtx} {Ω : Env} {Ω_s : BC.Env}
    {ν₀ ν ρ : SymbolicId → SymbolicId} {σ : BC.RenSubst} {x : String} {τ : BC.Ty}
    (h : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbolicIds ν)
      (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.substSymbolicIds ρ)))
    (hl : Ω_s.lookupVar x = some (.bot τ)) :
    ∃ τ', Ω.toBC.lookupVar x = some (.bot τ') := by
  have hl' : (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.substSymbolicIds ρ)).lookupVar x =
      some (.bot (τ.subst σ)) := by
    rw [instantiate_lookupVar, lookupVar_substSymbolicIds, hl]
    simp only [Option.map_some, BC.Ty.substSymbolicIds, instantiateValueWithSymbolicIds]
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

/-- The bindings of the BC image of a simulated environment with held values are well
    formed. -/
theorem held_namespace_wellFormedV
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env} {held : List Value}
    (hi : Env.SimInvariant D Δ Γ held E) (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (E.toBCWithSymbolicIds ν).bindings, p.2.WellFormedV D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))).toBC_V
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds ν

theorem held_namespace_wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env} {held : List Value}
    (hi : Env.SimInvariant D Δ Γ held E) (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (E.toBCWithSymbolicIds ν).bindings, p.2.WellFormedL D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hwv := hi.core.wellFormedAndLive.bindingsWf
    (b, v) (mem_consAnonList_of_mem (Env.mem_bindings_of_mem_curFrame hm))
  have hv := hwv.toBC
  have hvc : v.toBC.LCv [] :=
    BC.Ty.ClosedIn.toLCv (hwv.weak hi.core.wellFormedAndLive.declsWf).toBC_closed
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds hvc ν

theorem store_held_result_namespace
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {v : Value} {τ τ_dest : BC.Ty} {p : BC.Place}
    {π_dest : BC.Path} {Ω_r' : BC.Env} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [v] Ω) (hheld : Env.HeldPinned Γ [v] Ω)
    (hheld2 : Env.HeldPinned2 Γ [v] Ω)
    (hvars : ∀ b ∈ (Env.consAnonList [v] Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hval : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes)
    (hto : v.toBCWithSymbolicIds ν = τ) (hm : v.toBC.Moveable D Δ.toBC)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut τ_dest π_dest)
    (hdrop : BC.Forgettable D Δ.toBC Γ ∅ false τ_dest)
    (hcompat : BC.Compat D τ τ_dest)
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π_dest τ Ω_r')
    (hup_v : ∀ c ∈ Ω.upConstraints, ∀ β, BC.LftLe Γ (some c.longer) (some β) →
      β ∉ v.toBC.lifetimes) :
    ∃ (old : Value) (π : Path) (Ω_w : Env),
      Place Γ Ω p .mut old π ∧
      Forgettable D Δ (Env.hctx Γ (Env.consAnonList [v] Ω)) ∅ false old ∧
      Compat D v old ∧ EnvWrite Ω π v Ω_w ∧ Ω.VisiblePath π ∧
      Env.SimInvariant D Δ Γ [] (Ω_w.pushAnon old) ∧
      (Ω_w.pushAnon old).toBCWithSymbolicIds ν = Ω_r' ∧
      (Ω_w.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω_w.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ ν = id := funext hρ
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hwτ : τ.WellFormedL D Δ.toBC := by
    rw [← hto]
    exact (held_value_wellFormed hinv (List.mem_singleton_self _)).toBC.substSymbolicIds
      (held_value_closed hinv (List.mem_singleton_self _)).toLCv ν
  have hwdest := envAccess_wellFormedL (held_namespace_wellFormed hinv ν) hacc
  have hnew : τ.substSymbolicIds ρ = v.toBC := by
    rw [← hto, Value.toBCWithSymbolicIds, BC.Ty.substSymbolicIds_comp, hid,
      BC.Ty.substSymbolicIds_id]
  have hacc₀ := hacc.substSymbolicIds ρ
  have hwr₀ := hwr.substSymbolicIds ρ
  simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id] at hacc₀ hwr₀
  rw [hnew] at hwr₀
  have hldest := (envAccess_wellFormed (held_namespace_wellFormedV hinv ν) hacc).1
  have hdrop₀ := hdrop.substSymbolicIds_of_compatRec hD
    (fun hw hl => hw.compat_substSymbolicIds hl ρ) hwdest hldest
  have hlτ : τ.LCv [] := by
    rw [← hto]
    exact BC.Ty.ClosedIn.toLCv
      (BC.Ty.ClosedIn.substSymbolicIds ν (held_value_closed hinv (List.mem_singleton_self _)))
  have hcompat₀ := hcompat.substSymbolicIdsRec hwτ hwdest hlτ hldest.toLCv ρ
  rw [hnew] at hcompat₀
  obtain ⟨old, π, Ω_w, hp, hd, hb, hc, hw, hvis, hi, he, hf, hv⟩ :=
    store_held_result hinv hheld hheld2 hvars hval rfl hm hacc₀ hdrop₀ hcompat₀ hwr₀ hup_v
  have hback := hwr₀.substSymbolicIds ν
  change BC.Env.Write (Ω.toBCWithSymbolicIds ν) π_dest (v.toBCWithSymbolicIds ν)
    ((Ω_r'.substSymbolicIds ρ).substSymbolicIds ν) at hback
  rw [hto] at hback
  have hout := BC.Env.Write.det hback hwr
  refine ⟨old, π, Ω_w, hp, hd, hc, hw, hvis, hi, ?_, hf, hv⟩
  rw [Env.toBCWithSymbolicIds, he, hout]

end BorrowCheck.LLBCA.Call
