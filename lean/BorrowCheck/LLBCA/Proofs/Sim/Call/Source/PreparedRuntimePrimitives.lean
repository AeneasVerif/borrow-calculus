module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementMap
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.BorrowFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenameHiddenFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private freshSymbolic_place_invariant literal_of_mutable_image access_of_namespace
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic
open private envSubtype_substSymbols bindings_toBCWithSymbols_wellFormed
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- The original framed reorganization guarantees, with a selected result map
    retaining the imported and continuation namespace. The LLBCα endpoint `Γ'` has the
    BC view `Γ'_bc` (it may have hidden lifetimes BC does not see). -/
def PreparedReorgFrameResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Γ : LftCtx)
    (Ω : Env) (Γ'_bc : BC.LftCtx) (Ω_r' : BC.Env)
    (ν₀ : SymbolId → SymbolId) (support : Finset SymbolId) : Prop :=
  ∃ (Γ' : LftCtx) (Ω' : Env) (ν' : SymbolId → SymbolId), Γ'.toBC = Γ'_bc ∧
    Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
    Function.Injective ν' ∧ NamespaceAgrees support ν₀ ν' ∧
    Ω'.toBCWithSymbols ν' = Ω_r' ∧
    (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ'.hidden)) ∧
    HFrameTransport Γ.hidden Γ'.hidden Ω.outFrames Ω'.outFrames

theorem runtime_namespace_permutation (E : Env) {ν : SymbolId → SymbolId}
    (hν : Function.Injective ν) (S : Finset SymbolId) :
    ∃ η : Equiv.Perm SymbolId, E.toBCWithSymbols η = E.toBCWithSymbols ν ∧
      NamespaceAgrees S ν η := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (E.symbols ∪ S)
  exact ⟨η, E.toBCWithSymbols_congr_of_symbols
    (fun s hs => hη s (Finset.mem_union_left _ hs)),
    fun s hs => hη s (Finset.mem_union_right _ hs)⟩

theorem PreparedReorgFrameResult.rebase
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γ' : BC.LftCtx}
    {E : Env} {E_r : BC.Env} {ν₀ ν : SymbolId → SymbolId} {S : Finset SymbolId}
    (h : PreparedReorgFrameResult D Δ Γ₀ Γ E Γ' E_r ν S)
    (ha : NamespaceAgrees S ν₀ ν) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γ' E_r ν₀ S := by
  obtain ⟨Γ'', E', ν', hΓ, hr, hi, hn, ha', hb, hv, hf⟩ := h
  exact ⟨Γ'', E', ν', hΓ, hr, hi, hn, fun s hs => (ha' s hs).trans (ha s hs), hb, hv, hf⟩

theorem runtime_fresh_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {S : Finset SymbolId}
    {p : BC.Place} {π : BC.Path} {l : BC.Literal.Ty} {s : SymbolId} {E_r : BC.Env}
    (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (haBC : BC.EnvAccess Γb (E.toBCWithSymbols ν) p .mut (.lit l) π)
    (hfresh : s ∉ (E.toBCWithSymbols ν).symbols)
    (havoid : s ∉ S.image ν)
    (hw : BC.EnvWrite (E.toBCWithSymbols ν) π (.symbolic s l) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γb E_r ν S := by
  subst hΓb
  have ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .mut (.lit l) π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) haBC
  have hVU : E.toBC.symbols ∪ S ⊆ E.symbols ∪ S :=
    Finset.union_subset_union E.toBC_symbols_subset (Finset.Subset.refl _)
  have hs : s ∉ (E.toBC.symbols ∪ S).image ν := by
    rw [Finset.image_union]
    intro hs
    rcases Finset.mem_union.mp hs with hs | hs
    · exact hfresh (by simpa only [Env.symbols_toBCWithSymbols] using hs)
    · exact havoid hs
  obtain ⟨t, ν', ht, hν', he, hfix⟩ := BC.SymbolId.fresh_namespace hν hVU hs
  have hphysical : t ∉ E.symbols := fun hm => ht (Finset.mem_union_left _ hm)
  have hinput : E.toBCWithSymbols ν' = E.toBCWithSymbols ν :=
    E.toBCWithSymbols_congr (fun a ha => hfix a (Finset.mem_union_left _ ha))
  obtain ⟨i, Pi⟩ := π
  have ha₀ := access_of_namespace hν ha
  obtain ⟨v₀, j, Pi_l₀, hp₀, hto₀, hal₀, hu₀, hm₀, hreal₀⟩ :=
    access_toBC_mut_supported (Ω := E) hi.core.wellFormedAndLive hi.closedCycles ha₀
  obtain ⟨v, Q, hp, hto', hng, hu, hm, hreal, halw⟩ := Place.peelGhost hp₀ hu₀ hm₀ hreal₀
  have hto := hto'.trans hto₀
  have hal := halw hal₀
  generalize Pi_l₀ ++ Q = Pi_l at hp hu hm hreal
  have hr : EnvRead E ⟨j, Pi_l⟩ v := by
    cases hp with
    | base hf hl he => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) he rfl
  obtain ⟨tag, lv, rfl, htag, hl⟩ :=
    literal_of_mutable_image (hm.wellFormed hi.core.wellFormedAndLive.bindingsWf hr)
      hal hi.closedCycles (Value.RealizesPath.env_cycle_not_mem hreal hr) hr hng hto
  obtain ⟨E', hwrite, hi'⟩ := freshSymbolic_place_invariant hi hp htag hu hm
    (Value.RealizesPath.env_bot_not_mem hreal hr) hphysical
  have hnew : (Value.lit (some (t, true)) lv).toBCWithSymbols ν' = .symbolic s l := by
    simp only [Value.toBCWithSymbols, Value.toBC, BC.Value.substSymbols, he, hl]
  have hw' : BC.EnvWrite (E.toBCWithSymbols ν') ⟨i, Pi⟩
      ((Value.lit (some (t, true)) lv).toBCWithSymbols ν') E_r := by
    rw [hinput, hnew]; exact hw
  have hv' := write_var_frozen hv hr hwrite
    (empty_payloads_var_frozen (by simp [varPayloads])) (fun _ => trivial)
  have hout := write_outFrames_current
    (mutable_place_current hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp) hwrite
  refine ⟨Γ, E', ν', rfl, .single (.freshSymbolic hphysical hp htag hwrite rfl), hi', hν',
    fun a ha => hfix a (Finset.mem_union_right _ ha),
    envWrite_toBCWithSymbols hν' hp ha₀ hwrite hw' hi.closedCycles hm hu hreal,
    hv', ?_⟩
  rw [hout]
  exact HFrameTransport.refl _ _

theorem runtime_subtype_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {E_r : BC.Env}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hsBC : BC.EnvSubtype D Δ.toBC Γb (E.toBCWithSymbols ν) E_r)
    (hlBC : BC.Env.AllValidLifetimes Γb E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γb E_r ν S := by
  subst hΓb
  have hs : BC.EnvSubtype D Δ.toBC Γ (E.toBCWithSymbols ν) E_r :=
    EnvSubtype.of_toBC hi hlBC hsBC
  have hl : BC.Env.AllValidLifetimes Γ E_r := envAllValidLifetimes_of_toBC hlBC
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hs
  have hD := hi.core.wellFormedAndLive.declsWf
  have hw := bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive η
  have hs₀ := envSubtype_substSymbols η.symm hD hw
    (bindings_toBCWithSymbols_closed hi.core.wellFormedAndLive η) hs
  rw [toBCWithSymbols_perm_pullback] at hs₀
  have hl₀ : BC.Env.AllValidLifetimes Γ (E_r.substSymbols η.symm) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (allValidLifetimes_substSymbols η.symm Γ q.2).mpr (hl q hq)
  obtain ⟨bs, hr, hs', hi', hb⟩ :=
    Env.exists_retargeted_subtype_withCurFrame hi hs₀ hl₀
      (BCEnvHiddenFree.of_toBC (env_allValid_substSymbols η.symm hlBC)) hD
  have hout : (E.withCurFrame bs).outFrames = E.outFrames :=
    congrArg (fun E : Env => Env.mk (E.elems.drop 1)) (Env.afterCurFrame_withCurFrame E bs)
  refine ⟨Γ, E.withCurFrame bs, η, rfl,
    .single (.subtype rfl hs' hi'.core.wellFormedAndLive.allLive), hi', η.injective,
    hagree, (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..),
    envSubtype_preserves_var_frozen hs' hv, ?_⟩
  rw [hout]
  exact HFrameTransport.refl _ _

private theorem runtime_conditional_framed_sat
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {E_r : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolId} {τ τ' : BC.Value}
    (S : Finset SymbolId) (b : Bool)
    (hi : Env.SimInvariant D Δ Γ [] E) (hsat : HiddenSaturated Γ E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hgBC : BC.EnvAccess Γb (E.toBCWithSymbols ν) p .immut (.symbolic s (.val (.bool b))) π)
    (haBC : BC.EnvAccess Γb (E.toBCWithSymbols ν) p' .mut τ π')
    (hc : BC.Compat D τ τ') (hlBC : τ'.AllValidLifetimes Γb)
    (ht : τ'.WellFormed D Δ.toBC)
    (hw : BC.EnvWrite (E.toBCWithSymbols ν) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γb E_r ν S := by
  subst hΓb
  have hg : BC.EnvAccess Γ (E.toBCWithSymbols ν) p .immut (.symbolic s (.val (.bool b))) π :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) hgBC
  have ha : BC.EnvAccess Γ (E.toBCWithSymbols ν) p' .mut τ π' :=
    EnvAccess.of_toBC hi (fun _ hk => by cases hk) haBC
  have hl : τ'.AllValidLifetimes Γ := hlBC.mono (fun _ hα => LftCtx.live_of_toBC_live hα)
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hg ha hw
  have hg₀ := hg.substSymbols η.symm
  have ha₀ := ha.substSymbols η.symm
  have hw₀ := hw.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hg₀ ha₀ hw₀
  simp only [BC.Value.substSymbols] at hg₀
  obtain ⟨vis, transparent, πflag, ρflag, hpflag, hrflag⟩ :=
    access_symbolic_singleton_place hi hsat hg₀
  obtain ⟨i, Pi⟩ := π'
  obtain ⟨v, j, Pi_l, hp, hto, hal, hu, hm, hreal⟩ :=
    access_toBC_mut_supported (Ω := E) hi.core.wellFormedAndLive hi.closedCycles ha₀
  have hr : EnvRead E ⟨j, Pi_l⟩ v := by
    cases hp with
    | base hf hl he => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) he rfl
  have hc₀ : BC.Compat D v.toBC (τ'.substSymbols η.symm) := by
    rw [hto]
    exact hc.substSymbolsRec
      (access_toBCWithSymbols_wellFormed η hi.core.wellFormedAndLive ha) ht.toL
      (BC.Value.ClosedIn.toLCv
        ((BC.Compat.closed_iff hi.core.wellFormedAndLive.declsWf hc).mpr ht.closed))
      (BC.Value.ClosedIn.toLCv ht.closed) η.symm
  have hlBC₀ := (allValidLifetimes_substSymbols η.symm Γ.toBC τ').mpr hlBC
  have hl₀ := (allValidLifetimes_substSymbols η.symm Γ τ').mpr hl
  have ht₀ := ht.substSymbols η.symm
  obtain ⟨E', hwrite⟩ :=
    writeExists_of_place hp (.ifThenElse (η.symm s) b v (τ'.substSymbols η.symm)
      (τ'.substSymbols η.symm))
  have hi' := conditional_write_preserves hi hp hu hm
    (Value.RealizesPath.env_bot_not_mem hreal hr) hrflag hc₀ hlBC₀ ht₀ hwrite
  have hnew : (Value.ifThenElse (η.symm s) b v (τ'.substSymbols η.symm)
      (τ'.substSymbols η.symm)).toBC =
      (if b then BC.Value.ifThenElse s τ τ' else .ifThenElse s τ' τ).substSymbols η.symm := by
    cases b with
    | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.substSymbols, hto]
    | true => simp only [Value.toBC, ↓reduceIte, BC.Value.substSymbols, hto]
  have hb := envWrite_toBC hp ha₀ hwrite hw₀ hnew hi.closedCycles hm hu hreal
  have hv' := write_var_frozen_no_var hv hwrite
    (place_no_var hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp
      (by simp) (fun _ => by simp))
    (read_payloads_var_frozen hv hr (by simp only [varPayloads]))
  have hout := write_outFrames_current
    (mutable_place_current hi.core.wellFormedAndLive.toWellFormed hi.closedCycles hp) hwrite
  refine ⟨Γ, E', η, rfl, ?_, hi', η.injective, hagree,
    (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..), hv', ?_⟩
  · cases b with
    | false => exact .single (.addIfThenElseFalse hpflag rfl hp hc₀ hl₀ ht₀ hwrite rfl)
    | true => exact .single (.addIfThenElseTrue hpflag rfl hp hc₀ hl₀ ht₀ hwrite rfl)
  · rw [hout]
    exact HFrameTransport.refl _ _

theorem runtime_conditional_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {E_r : BC.Env}
    {p p' : BC.Place} {π π' : BC.Path} {s : SymbolId} {τ τ' : BC.Value}
    (S : Finset SymbolId) (b : Bool)
    (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hgBC : BC.EnvAccess Γb (E.toBCWithSymbols ν) p .immut (.symbolic s (.val (.bool b))) π)
    (haBC : BC.EnvAccess Γb (E.toBCWithSymbols ν) p' .mut τ π')
    (hc : BC.Compat D τ τ') (hlBC : τ'.AllValidLifetimes Γb)
    (ht : τ'.WellFormed D Δ.toBC)
    (hw : BC.EnvWrite (E.toBCWithSymbols ν) π'
      (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γb E_r ν S := by
  -- Saturate the hidden constraints first (Reorg-AddHiddenConstraint steps, `toBC(Γ)` and the
  -- environment unchanged): the shared access to the flag needs the saturation.
  obtain ⟨Γs, hrs, hext, htoBCs, his, hsat⟩ := hi.saturate
  obtain ⟨Γ', Ω', ν', hΓ', hr, hrest⟩ :=
    runtime_conditional_framed_sat S b his hsat (htoBCs.trans hΓb) hν
      (payloads_frozen_hidden_mono hext.2.2.1.symm.subset hv) hgBC haBC hc hlBC ht hw
  obtain ⟨hi', hν', ha', hb', hv', hf'⟩ := hrest
  exact ⟨Γ', Ω', ν', hΓ', Reorg.trans hrs hr, hi', hν', ha', hb', hv',
    (HFrameTransport.of_plain (FrameTransport.refl _) hext.2.2.1.symm.subset).trans hf'⟩

theorem runtime_freshLifetime_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {α : Lifetime}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb)
    (hν : Function.Injective ν) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfresh : Γb.fresh α) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E (Γb.addLive α) (E.toBCWithSymbols ν) ν S := by
  subst hΓb
  -- Reorg-RenameHidden first when `α` is hidden or occurs outside the layout annotations
  -- (`freshLifetime_frame_prepare`), then Reorg-FreshLifetime.
  obtain ⟨Γ₁, E₁, hΓ₁, hr₁, hi₁, hE₁, hαh, hfresh₁, hαE, hv₁, hft₁, -, -⟩ :=
    freshLifetime_frame_prepare hi hf hv hfresh ∅
  refine ⟨Γ₁.addLive α, E₁, ν, ?_,
    Reorg.trans hr₁ (.single (.freshLifetime hfresh₁ hαE rfl rfl)), hi₁.addLive hfresh₁ hαE, hν,
    fun _ _ => rfl, hE₁ ν, hv₁,
    hft₁.trans (HFrameTransport.of_plain (FrameTransport.refl _) (fun _ h => h))⟩
  rw [LftCtx.toBC_addLive hαh, hΓ₁]

theorem runtime_addConstraint_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {α β : Lifetime}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hα : BC.LftLive Γb α) (hβ : BC.LftLive Γb β) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E (Γb.addConstraint ⟨α, β⟩) (E.toBCWithSymbols ν) ν S := by
  subst hΓb
  obtain ⟨Γ'', hr, hh, hbc, hi'⟩ := hi.addConstraint_sat hα hβ
  exact ⟨Γ'', E, ν, hbc, hr, hi', hν, fun _ _ => rfl, rfl,
    payloads_frozen_hidden_mono hh.symm.subset hv,
    HFrameTransport.of_plain (FrameTransport.refl _) hh.symm.subset⟩

theorem runtime_equiv_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb Γ'_bc : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hle : Γb.Le Γ'_bc) (hge : Γ'_bc.Le Γb) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E Γ'_bc (E.toBCWithSymbols ν) ν S := by
  subst hΓb
  obtain ⟨Γ', hΓ', hle', hge', hi'⟩ := hi.equiv_of_toBC hle hge
  exact ⟨Γ', E, ν, hΓ', .single (.equiv hle' hge' rfl), hi', hν, fun _ _ => rfl, rfl,
    payloads_frozen_hidden_mono hle'.2.subset hv,
    HFrameTransport.of_plain (FrameTransport.refl _) hle'.2.subset⟩

/-- Renaming a lifetime `η` away when it is hidden, with the payload provenance and the caller
    frames (`freshLifetime_frame_prepare`), keeping the lifetimes of `A` which are not hidden not
    hidden. -/
theorem unhide_frame_prepare {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Γ : LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (η : Lifetime) (A : Finset Lifetime) :
    ∃ Γ₁ Ω₁, Γ₁.toBC = Γ.toBC ∧ Reorg D Δ Γ Ω Γ₁ Ω₁ ∧ Env.SimInvariant D Δ Γ₁ [] Ω₁ ∧
      (∀ ν, Ω₁.toBCWithSymbols ν = Ω.toBCWithSymbols ν) ∧ η ∉ Γ₁.hidden ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ₁.hidden)) ∧
      HFrameTransport Γ.hidden Γ₁.hidden Ω.outFrames Ω₁.outFrames ∧
      Γ₁.frozen = Γ.frozen ∧ (∀ x ∈ A, x ∉ Γ.hidden → x ∉ Γ₁.hidden) := by
  by_cases hη : η ∈ Γ.hidden
  case pos =>
    obtain ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, -, -, h₈, h₉, h₁₀, h₁₁⟩ :=
      freshLifetime_frame_prepare hinv hf hvars (LftCtx.toBC_fresh_of_hidden hη) A
    exact ⟨Γ₁, Ω₁, h₁, h₂, h₃, h₄, h₅, h₈, h₉, h₁₀, h₁₁⟩
  case neg =>
    exact ⟨Γ, Ω, rfl, Reorg.refl, hinv, fun _ => rfl, hη, hvars, HFrameTransport.refl _ _, rfl,
      fun _ _ h => h⟩

theorem runtime_lifetime_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {saved E : Env} {ν : SymbolId → SymbolId} {ρ : Lifetime → Lifetime}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfixed : ∀ α ∈ Γ.frozen, ρ α = α)
    {Hs : Finset Lifetime} (hsaved : HFrameTransport Hs Γ.hidden saved E.outFrames)
    (hretained : saved.substLifetimes ρ = saved)
    (hρ : Function.Injective ρ ∨ ∃ α β, ρ α = β ∧ BC.LftEq Γb (some α) (some β) ∧
      α ∉ Γb.frozen ∧ ∀ α' ≠ α, ρ α' = α') :
    PreparedReorgFrameResult D Δ Γ₀ Γ E (Γb.substLifetimes ρ)
      ((E.toBCWithSymbols ν).substLifetimes ρ) ν S := by
  subst hΓb
  rcases hρ with hinj | ⟨α, β, hmap, heq, hfrozen, hfix⟩
  case inl =>
    -- Reorg-SubstLifetimes, as in `reorganization_step_sim`: the hidden lifetimes are renamed
    -- with the others (`LftCtx.substInj`).
    have hsub := LftCtx.isSubst_substInj ρ hinj Γ
    refine ⟨Γ.substInj ρ hinj, E.substLifetimes ρ, ν, LftCtx.toBC_substInj ρ hinj Γ,
      Reorg.single (DirectReorg.substLifetimes hinj hfixed hsub rfl),
      Env.SimInvariant.substLifetimes ρ hinj (LftSubstCompat.of_injective hinj) hfixed hsub hi,
      hν, fun _ _ => rfl, ?_, ?_, rename_caller_hframeTransport hi hfixed hsaved hretained⟩
    · unfold Env.toBCWithSymbols
      rw [Env.toBC_substLifetimes, env_symbols_lifetimes_commute]
    · exact rename_env_var_frozen_hidden (fun α hα => hfixed α (hf hα))
        (fun α hα => Finset.mem_image_of_mem ρ hα) hv
  case inr =>
    -- Reorg-CollapseLifetimes, as in `collapse_sim`: the hidden ones among `α` and `β` are
    -- renamed away first (Reorg-RenameHidden), then neither is hidden.
    obtain ⟨Γ₁, E₁, hΓ₁, hr₁, hi₁, hE₁, hα₁, hv₁, hft₁, hF₁, -⟩ :=
      unhide_frame_prepare hi hf hv α ∅
    obtain ⟨Γ₂, E₂, hΓ₂, hr₂, hi₂, hE₂, hβ₂, hv₂, hft₂, hF₂, hα₂⟩ :=
      unhide_frame_prepare hi₁ (hF₁ ▸ hf) hv₁ β {α}
    have hα₂' : α ∉ Γ₂.hidden := hα₂ α (Finset.mem_singleton_self α) hα₁
    have hctx : Γ₂.toBC = Γ.toBC := hΓ₂.trans hΓ₁
    have hF : Γ₂.frozen = Γ.frozen := hF₂.trans hF₁
    rw [← hctx] at heq hfrozen
    obtain ⟨Γ', hΓ', hH', hF', hr, hi'⟩ :=
      collapse_sim_visible hi₂ hα₂' hβ₂ hmap heq hfrozen hfix
    have hfixed₂ : ∀ x ∈ Γ₂.frozen, ρ x = x := fun x hx => hfixed x (hF ▸ hx)
    have hH : ∀ x ∈ Γ₂.hidden, ρ x = x := fun x hx => hfix x (fun he => hα₂' (he ▸ hx))
    have himage : Γ₂.hidden.image ρ = Γ'.hidden := by
      rw [hH']
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [hH y hy]
        exact hy
      · intro hx
        exact Finset.mem_image.mpr ⟨x, hx, hH x hx⟩
    have hframes := rename_caller_hframeTransport hi₂ hfixed₂
      (hsaved.trans (hft₁.trans hft₂)) hretained
    rw [himage] at hframes
    refine ⟨Γ', E₂.substLifetimes ρ, ν, by rw [hΓ', hctx], Reorg.trans hr₁ (Reorg.trans hr₂ hr),
      hi', hν, fun _ _ => rfl, ?_, ?_, (hft₁.trans hft₂).trans hframes⟩
    · rw [Env.toBCWithSymbols_substLifetimes, hE₂, hE₁]
    · exact rename_env_var_frozen_hidden (fun x hx => hfixed₂ x (hF ▸ hf hx))
        (fun x hx => himage ▸ Finset.mem_image_of_mem ρ hx) hv₂

theorem runtime_end_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Γb : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {E_r : BC.Env} {Alpha : Finset Lifetime}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hΓb : Γ.toBC = Γb) (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hg : BC.EndableLifetimeCtx Γb Alpha)
    (hl : BC.Endable D Δ.toBC (Γb.killSet Alpha) (E.toBCWithSymbols ν))
    (he : BC.Env.EndLifetimes D (Γb.killSet Alpha) (E.toBCWithSymbols ν) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Γ E (Γb.endLifetimes Alpha) E_r ν S := by
  subst hΓb
  -- Ended in `Γ` with `Alpha ∖ Γ.hidden`, as in `reorganization_step_sim`.
  have hhid : (Alpha \ Γ.hidden) ∩ Γ.hidden = ∅ := Finset.sdiff_inter_self _ _
  have hkill : (Γ.killSet (Alpha \ Γ.hidden)).toBC = Γ.toBC.endLifetimes Alpha :=
    LftCtx.toBC_killSet_sdiff_hidden Γ Alpha
  have hg' : BC.EndableLifetimeCtx Γ (Alpha \ Γ.hidden) := by
    rintro ⟨α, hf, hd⟩
    refine hg ⟨α, hf, ?_⟩
    rw [← LftCtx.toBC_killSet_sdiff_hidden]
    cases hd with
    | mem hn => exact .mem (fun hl => hn (Finset.mem_sdiff.mp hl).1)
  have hl' : BC.Endable D Δ.toBC (Γ.killSet (Alpha \ Γ.hidden)) (E.toBCWithSymbols ν) := by
    -- TODO(exadt-w3): `Endable` transported from `toBC(Γ).killSet Alpha` to the BC view of
    -- `Γ.killSet (Alpha ∖ Γ.hidden)`, as in `reorganization_step_sim`.
    sorry
  have he' : BC.Env.EndLifetimes D (Γ.killSet (Alpha \ Γ.hidden)) (E.toBCWithSymbols ν) E_r := by
    -- TODO(exadt-w3): `Env.EndLifetimes` transported as `hl'`.
    sorry
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hl' he'
  have hD := hi.core.wellFormedAndLive.declsWf
  have hw := bindings_toBCWithSymbols_wellFormed hi.core.wellFormedAndLive η
  have hl₀ := hl'.substSymbolsRec hD hw
    (bindings_toBCWithSymbols_closed hi.core.wellFormedAndLive η) η.symm
  have he₀ := he'.substSymbols η.symm
  rw [toBCWithSymbols_perm_pullback] at hl₀ he₀
  obtain ⟨Γ', E', hext, hr, hi', hb, hv', hframe⟩ :=
    reorganization_endLifetimes_frameTransport hf hi hg' hhid hl₀ he₀ hv
  have hhid' : Γ.hidden ⊆ Γ'.hidden := by
    rw [hext.2.2.1]
    exact LftCtx.hidden_subset_killSet hhid
  exact ⟨Γ', E', η, hext.toBC_eq.trans hkill, hr, hi', η.injective, hagree,
    (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..),
    payloads_frozen_hidden_mono hhid' hv',
    HFrameTransport.of_plain hframe hhid'⟩

end BorrowCheck.LLBCA.Call
