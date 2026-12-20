module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedRuntimePrimitives
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FreshCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassGuardCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterUnexposedCollapse
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryN258
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262Subst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeKit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeFold315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFold311
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryFresh342
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SynFold372
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming


@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA.Call

open private bindings_toBCWithSymbolicIds_wellFormed bindings_toBCWithSymbolicIds_closed
  bindings_toBC_wellFormed bindings_toBC_closed bindings_toBC_allValid
  bcEnvRead_validLifetimes bcEnvWrite_validLifetimes_new
  bcEnvSubtype_forward env_lifetimes_avoid_diff_of_valid env_validLifetimes_of_withSymbols
  env_validLifetimes_substLifetimes bcEnv_endLifetimes_refl_of_valid
  noOutliveFrozen_of_unconstrained leExcept_killOpt bcFold_leExcept
  conservativeExt_extendConstraints_bc_live lftCtx_substLifetimes_eq_self
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- A real reorganization keeping `Γ_bc` and `Γ_rt.frozen`, transporting the caller frames
    and carries, can precede a prepared framed reorganization. -/
private theorem PreparedReorgFrameResult.prefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt Γ_rt₂ Γ'_bc : BC.LftCtx}
    {Φ : Nat → Finset Lifetime} {E E₂ : Env} {E_r : BC.Env}
    {ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (hr : Reorg D Δ Γ_rt E Γ_rt₂ E₂)
    (hfrz : Γ_rt₂.frozen = Γ_rt.frozen)
    (hfep : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ_bc Γ_rt₂)
    (hf : FrameTransportOn Γ_rt.frozen E.outFrames E₂.outFrames)
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
      Env.KillCarry D Δ L Φ Γ_rt E Γ_rt₂ E₂)
    (hX : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E₂)
    (hN : Env.NCarryR_m262B D Γ_rt.frozen E E₂)
    (hR : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt E Γ_rt₂ E₂)
    (hSy : Env.SynCarry_m372B Γ_rt.frozen E E₂)
    (h : PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt₂ E₂ Γ'_bc E_r ν S) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc E_r ν S := by
  obtain ⟨Γ'_rt, E', ν', hr', hi, hcons', hfrz', hfep', hiso', hval', hn, ha, hb, hv, hf', hk',
    hN', hR', hSy'⟩ := h
  rw [hfrz] at hf' hk' hN' hR' hSy'
  refine ⟨Γ'_rt, E', ν', hr.trans hr', hi, hcons', hfrz'.trans hfrz,
    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep hfep' subset_rfl (by rw [hfrz]),
    hiso', hval', hn, ha, hb, hv, hf.trans hf', fun L hL hΦ hP3 => ?_,
    hN.trans hN', hR.trans_m342 hN hR', hSy.trans hSy'⟩
  obtain ⟨hk₂, hP3'⟩ := hk' L hL hΦ (hX L hL hP3)
  exact ⟨(hk L hL).trans hk₂, hP3'⟩

/-- `FrameTransportOn` preserves the `toBC.lifetimes` of every outer named binding. -/
theorem outer_validBC_of_frameTransportOn {F : Finset Lifetime} {A B : Env} {Γ_bc : BC.LftCtx}
    (hft : FrameTransportOn F A B)
    (hA : ∀ x v, (BC.Binder.named x, v) ∈ A.bindings → ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) :
    ∀ x v, (BC.Binder.named x, v) ∈ B.bindings → ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
  obtain ⟨ρ, -, hb⟩ := hft.bindings
  intro x v hmem a ha
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hb
  have hrel := hget i (hlen ▸ hi) hi
  simp only [List.get_eq_getElem] at hrel
  obtain ⟨hbeq, hnamed⟩ := hrel
  rw [heq] at hbeq hnamed
  simp only at hbeq hnamed
  have hmemA : (BC.Binder.named x, (A.bindings[i]'(hlen ▸ hi)).2) ∈ A.bindings := by
    rw [← hbeq]
    exact List.getElem_mem (hlen ▸ hi)
  have hsk := (hnamed (by rw [hbeq]; simp)).1.skel
  rw [BC.Ty.lifetimes_eq_of_skel hsk] at ha
  exact hA x _ hmemA a ha

/-- Combining current-frame `BC.Env.ValidLifetimes` with outer-frame BC validity gives BC
    validity of `v.toBC.lifetimes` for every named binding of `Ω`. -/
theorem named_validBC_of_outer {Γ_bc : BC.LftCtx} {Ω : Env}
    (hcur : BC.Env.ValidLifetimes Γ_bc Ω.toBC)
    (hout : ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live) :
    ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
  intro x v hm a ha
  rw [Env.bindings_eq_curFrame_append, List.mem_append] at hm
  rcases hm with h1 | h2
  · exact BC.Ty.allValidLifetimes_iff_lifetimes.mp
      (hcur x v.toBC (List.mem_filterMap.mpr ⟨(.named x, v), h1, rfl⟩)) a ha
  · exact hout x v (by rwa [Env.outFrames_bindings]) a ha

/-- **The tracking pull-back of a collapse** (round m55A): an outer named borrow whose image under
    the collapse `σ` (moving `α` only) is tracked was tracked; when its initial lifetime or view is
    `α` itself there is no such exposed borrow (round m244B: the stored conjunct `outer_unexposed`,
    `Env.MembersUnexposed_m210C.collapseRow_m238I`, with the rule's `α ∉ Ω.hidden`; before, the row
    `Env.P3DTransportOpen.p3CollapseTracked_m55A`).
    The premise `hσ` of `Env.TrackedUncrossableX.substLifetimes_m23`. -/
private theorem collapse_tracked_m55A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Ω : Env} {σ : Lifetime → Lifetime} {α : Lifetime}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hnot : α ∉ Γ.frozen) (hnh : α ∉ Ω.hidden)
    (hfix : ∀ a ≠ α, σ a = a) :
    ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α' : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) → root.ExposedMB D π.projs →
      ((σ α₀ ∈ L k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α'.map σ = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α' = some a ∧ a ∈ L k ∧ a ∉ Φ k := by
  intro k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr hx htr
  by_cases hα : α₀ = α ∨ α' = some α
  · have hM : Env.MembersUnexposed_m210C D Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerUnexposed
    have hval : Env.AllValidLifetimes Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.allLive
    exact (hM.collapseRow_m238I hval hnot hnh ho hb hr hx hα).elim
  · obtain ⟨h₀, h₁⟩ := not_or.mp hα
    rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
    · rw [hfix α₀ h₀] at hl hn
      exact .inl ⟨hl, hn⟩
    · cases α' with
      | none => simp at ha
      | some b =>
          simp only [Option.map_some, Option.some.injEq] at ha
          subst ha
          have hb' : b ≠ α := fun he => h₁ (by rw [he])
          rw [hfix b hb'] at hl hn
          exact .inr ⟨b, rfl, hl, hn⟩

private theorem map_source_relation {σ : BC.Subst} {P : BC.Ty → Prop}
    {R R' : (String × BC.Ty) → (String × BC.Ty) → Prop}
    (hmap : ∀ p q, R p q → P p.2 →
      R' (p.1, p.2.subst σ) (q.1, q.2.subst σ))
    {xs ys : List (String × BC.Ty)} (h : List.Forall₂ R xs ys)
    (ha : ∀ p ∈ xs, P p.2) :
    List.Forall₂ R' (xs.map (fun p => (p.1, p.2.subst σ)))
      (ys.map (fun p => (p.1, p.2.subst σ))) := by
  induction h with
  | nil => exact .nil
  | @cons p q xs ys hp ht ih =>
      exact .cons (hmap p q hp (ha p (List.mem_cons_self ..)))
        (ih (fun r hr => ha r (List.mem_cons_of_mem _ hr)))

def runtimeSourceValue (η θ : SymbolicId → SymbolicId) (σ : BC.Subst) (τ : BC.Ty) :
    BC.Ty := ((τ.substSymbolicIds θ).subst σ).substSymbolicIds η

def runtimeSourceEnv (η θ : SymbolicId → SymbolicId) (σ : BC.Subst) (Ω : BC.Env) :
    BC.Env := (substEnv σ (Ω.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_access
    {Γ Ξ : BC.LftCtx} {σ : BC.RenSubst} {Ω : BC.Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Ty} {π : BC.Path}
    (η θ : SymbolicId → SymbolicId)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
    (ha : BC.Env.PlaceProj Ξ Ω p k τ π) :
    BC.Env.PlaceProj (liftContext Γ Ξ σ.applyLft) (runtimeSourceEnv η θ σ Ω)
      p (substCapa σ k) (runtimeSourceValue η θ σ τ) π := by
  exact (envAccess_subst_lift hm (ha.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_write
    {σ : BC.Subst} {Ω Ω' : BC.Env} {τ : BC.Ty} {π : BC.Path}
    (η θ : SymbolicId → SymbolicId) (hw : BC.Env.Write Ω π τ Ω') :
    BC.Env.Write (runtimeSourceEnv η θ σ Ω) π (runtimeSourceValue η θ σ τ)
      (runtimeSourceEnv η θ σ Ω') :=
  (envWrite_subst (σ := σ) (hw.substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_wellFormed
    {D : BC.DeclCtx} {Δ Δ_s : BC.TyVarCtx} {σ : BC.Subst}
    (η θ : SymbolicId → SymbolicId)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D Δ_s → (τ.subst σ).WellFormed D Δ)
    {Ω : BC.Env} (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s) :
    ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
  exact (subst_wellFormedV_of_full hσ _ ((hw s hs).substSymbolicIds θ)).substSymbolicIds η

theorem runtimeSource_lifetimes (η θ : SymbolicId → SymbolicId)
    {σ : BC.RenSubst} {ρ ρ' : Lifetime → Lifetime} (Ω : BC.Env)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a) :
    (runtimeSourceEnv η θ σ Ω).substLifetimes ρ' =
      runtimeSourceEnv η θ σ (Ω.substLifetimes ρ) := by
  unfold runtimeSourceEnv
  rw [← env_substSymbolicIds_substLifetimes,
    substEnv_substLifetimes_comm hc ht, env_substSymbolicIds_substLifetimes]

theorem runtimeSource_lifetime_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_rt Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {σ : BC.RenSubst} {E : Env} {Ω : BC.Env} {ν : SymbolicId → SymbolicId}
    (η θ : SymbolicId → SymbolicId) (S : Finset SymbolicId)
    {ρ ρ' : Lifetime → Lifetime}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ.toBC)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hcaller : ∀ α ∈ Γ_bc.live, ρ' α = α)
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hsim : Env.SimInvariant D Δ (Γ_rt.substLifetimes ρ') [] (E.substLifetimes ρ'))
    (hcons' : BC.LftCtx.ConservativeExt (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
      (Γ_rt.substLifetimes ρ'))
    (hfep : BC.LftCtx.FrozenElimPreserved (liftContext Γ_bc Ξ σ.applyLft) Γ_rt
      (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft) (Γ_rt.substLifetimes ρ'))
    (hiso' : Env.UpIsolated (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
      (Γ_rt.substLifetimes ρ') (E.substLifetimes ρ'))
    (hvalid' : BC.Env.ValidLifetimes (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ'))
    (hfixed : ∀ α ∈ Γ_rt.frozen, ρ' α = α)
    (hρH : ∀ a ∈ E.hidden, ρ' a ∉ Γ_rt.frozen)
    (hrt : DirectReorg D Δ Γ_rt E (Γ_rt.substLifetimes ρ') (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
      ((liftContext Γ_bc Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ'))
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen)
        → Env.KillCarry D Δ L Φ Γ_rt E (Γ_rt.substLifetimes ρ') (E.substLifetimes ρ'))
    (hP3 : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ (E.substLifetimes ρ'))
    (hN : Env.NCarryR_m262B D Γ_rt.frozen E (E.substLifetimes ρ'))
    (hR : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt E (Γ_rt.substLifetimes ρ') (E.substLifetimes ρ'))
    (hSy : Env.SynCarry_m372B Γ_rt.frozen E (E.substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
        (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hc hcaller
  have hfr := runtime_lifetime_framed S hi hν hf hv hsim hcons' hfep hiso' hvalid'
    hfixed hρH hrt hk hP3 hN hR hSy
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctx] at hbc
  exact ⟨_, .single hbc, hrel, hfr⟩

/-- The bindings of the BC image of a simulated environment are well formed. -/
theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
    (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (E.toBCWithSymbolicIds ν).bindings, p.2.WellFormedV D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC_V
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbolicIds ν

/-- **Reorg-Unfold on the image of a simulated environment, with the caller-frame transport.**
    A structure without existential lifetimes is unfolded by a BC subtyping step
    (`runtime_subtype_framed`); otherwise the step is a reveal (`reveal_sim_framed`, which
    transports the caller frames and carries the obligations below them), followed by
    Reorg-Subtype to BC's field types, as in `reorganization_step_sim`. -/
theorem runtime_unfold_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {p : BC.Place} {π : BC.Path} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {T_d : BC.TypeDecl} {γs : List Lifetime}
    (S : Finset SymbolicId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hacc : BC.Env.PlaceProj Γ_bc (E.toBCWithSymbolicIds ν) p .mut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hfresh : BC.Fresh (T_d.ctorExists 0).length γs Γ_bc.lifetimes)
    (hγ_nfrz : ∀ γ ∈ γs, γ ∉ Γ_rt.frozen)
    (hwrite : BC.Env.Write (E.toBCWithSymbolicIds ν) π
      (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E (Γ_bc.extend γs []) E_r ν S := by
  have hcons0 : Env.consAnonList [] E = E := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ_rt E := hcons0 ▸ hi.core.wellFormedAndLive
  by_cases hex : T_d.ctorExists 0 = []
  · have hγ : γs = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hfresh.1, hex, List.length_nil])
    subst hγ
    rw [BC.LftCtx.extend_nil_nil]
    obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
    rw [← hinput] at hacc hwrite hvalid_bc
    have hacc_rt : BC.Env.PlaceProj Γ_rt (E.toBCWithSymbolicIds η) p .mut
        (.adt T (αs.map BC.LftVar.ofOpt) τs) π :=
      (hcons.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
        (fun _ hc => by cases hc)).1
    have hwfa := access_toBCWithSymbolicIds_wellFormed η hw hacc_rt
    simp only [BC.Ty.WellFormedL] at hwfa
    obtain ⟨⟨T_d', hT', hlenα, hlenτw⟩, -⟩ := hwfa
    obtain rfl := hT.unique hT'
    have hva := BC.Ty.ValidLifetimes_adt.mp
      (bcEnvRead_validLifetimes (envAccess_read hacc) hvalid_bc)
    have hnew : (BC.Ty.cons T 0 τs
        (T_d.fieldTypesExists 0 αs τs (([] : List BC.Lifetime).map some))).ValidLifetimes Γ_bc :=
      BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypesExists_allLive
          (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))) hva.2 0
          (by simp) hυ
    exact (runtime_subtype_framed S hi η.injective hcons hiso hvalid_bc hv
      (bcEnvSubtype_of_access_write hacc hwrite
        (bcUnfold_nil_subtype hT hone hex (by simpa using hlenα.symm) hlenτw.symm))
      (bcEnvWrite_allValid hwrite hvalid_bc hnew)).rebase hagree
  -- First move any eliminated/hidden lifetimes colliding with `γs` to fresh names
  have hγ_X : ∀ g ∈ γs.toFinset, g ∉ Γ_bc.live ∧ g ∉ Γ_rt.frozen := fun g hg => by
    refine ⟨fun hl => ?_, hγ_nfrz g (List.mem_toFinset.mp hg)⟩
    have hm' : g ∈ γs.toFinset ∩ Γ_bc.lifetimes :=
      Finset.mem_inter.mpr ⟨hg, BC.LftCtx.live_sub_lifetimes Γ_bc g hl⟩
    rw [hfresh.2.2] at hm'
    exact Finset.notMem_empty g hm'
  obtain ⟨Γ_rt₁, E₁, hr_ren, hi₁, hbc₁, hcons₁, hfrz₁, hfep₁, hiso₁, hv₁, hft₁, hγ_nL, -,
      hk_ren, hX_ren, hN_ren, hR_ren, hSy_ren⟩ :=
    reorganization_renameElimAway_framed γs.toFinset hγ_X hcons hiso
      (env_validLifetimes_of_withSymbols hvalid_bc) hi hv hf₀
  have hν₁ : E₁.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hbc₁]
  refine PreparedReorgFrameResult.prefix hr_ren hfrz₁ hfep₁ hft₁
    (fun L hL => hk_ren L Φ hL) (fun L hL => hX_ren L Φ hL) hN_ren hR_ren hSy_ren ?_
  rw [← hν₁] at hacc hwrite hvalid_bc
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E₁ hν S
  rw [← hinput] at hacc hwrite hvalid_bc
  obtain ⟨i_r, Pi⟩ := π
  have hacc_rt : BC.Env.PlaceProj Γ_rt₁ (E₁.toBCWithSymbolicIds η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩ :=
    (hcons₁.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  obtain ⟨i_l, c, θ₀, υs, ηs, φ, hc, hpl, hm, hu, hbot, hnd, hlenη⟩ :=
    unfold_transfer η hi₁ hacc_rt hT
  obtain rfl : c = 0 := by omega
  have hfresh_rt : BC.Fresh (T_d.ctorExists 0).length γs Γ_rt₁.lifetimes :=
    ⟨hfresh.1, hfresh.2.1, Finset.eq_empty_of_forall_notMem fun x hx =>
      hγ_nL x (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2⟩
  obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, -, hpl₀, -, -, hw₁, hinv_u, hsub_u, hall_u, hvars, hframes,
    hk₁, hX₁, hNR₁, hRR₁, hSy₁, ⟨ρ, hinjρ, hρΓ, hup₀_n, hhid₀_n, hanc₀_n⟩⟩ :=
    reveal_sim_framed (Φ := Φ) hD hi₁ hiso₁.hid_shortcut hacc_rt hT hc hpl hm hu hbot hnd
      (hlenη ▸ hfresh_rt) hwrite
  have hγΓ_rt : ∀ γ ∈ γs, γ ∉ Γ_rt₁.lifetimes := fun γ hγ =>
    hγ_nL γ (List.mem_toFinset.mpr hγ)
  have hγ_live_rt : ∀ γ ∈ γs, γ ∉ Γ_rt₁.live := fun γ hγ hl =>
    hγΓ_rt γ hγ (BC.LftCtx.live_sub_lifetimes Γ_rt₁ γ hl)
  have hun := unfold_step (Δ := Δ) hpl₀ hT hone hfresh.2.1 hγΓ_rt hw₁
  let U := Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  let Γ_u := extendUp Γ_rt₁ γs U
  let Ω_u := Ω₁.withUp (Ω₀.upConstraints \ U)
  have hΓ_bc_ρ : Γ_bc.substLifetimes ρ = Γ_bc :=
    lftCtx_substLifetimes_eq_self ρ fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes Γ_rt₁ a
        (hcons₁.live_sub ((BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha)))
  have hΓ_rt₁_ρ : Γ_rt₁.substLifetimes ρ = Γ_rt₁ :=
    lftCtx_substLifetimes_eq_self ρ hρΓ
  have hiso₀ : Env.UpIsolated Γ_bc Γ_rt₁ Ω₀ := by
    have h := hiso₁.substLifetimes_inj hinjρ
    rw [hΓ_bc_ρ, hΓ_rt₁_ρ] at h
    exact h.of_anchors_hidden hup₀_n hhid₀_n hanc₀_n
  have hU_sh : ∀ c ∈ U, c.shorter ∈ γs := fun c hc =>
    List.mem_toFinset.mp (Finset.mem_filter.mp hc).2
  have hU_lg : ∀ c ∈ U, c.longer ∈ Γ_rt₁.live ∧
      ∀ y ∈ Γ_bc.live, ¬ BC.LftLe Γ_rt₁ (some c.longer) (some y) := fun c hc =>
    ⟨hiso₀.target_live c (Finset.mem_filter.mp hc).1,
     hiso₀.target_isolated c (Finset.mem_filter.mp hc).1⟩
  have hext := hcons₁.extend_up hγ_live_rt hU_sh hU_lg
  have hcons_u : BC.LftCtx.ConservativeExt (Γ_bc.extend γs []) Γ_u := hext.2.2.1
  have hfrz_u : Γ_u.frozen = Γ_rt₁.frozen := hext.2.1
  have hfep_u : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₁ (Γ_bc.extend γs []) Γ_u :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_extend_up hγ_live_rt hU_sh hU_lg
  have hhr₀ := place_envRead hpl₀
  have hh_sub : ∀ x ∈ Ω₁.hidden, x ∈ Ω₀.hidden := fun x hx => by
    have hp := hw₁.hidden_perm hhr₀
    have hmem : x ∈ Ω₁.hidden ++ (Value.adt T 0 false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀).hidden :=
      List.mem_append_left _ hx
    rw [hp.mem_iff, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact h1
    · exact hhr₀.hidden_subset x (by
        simp only [Value.hidden] at h2 ⊢
        exact List.mem_append_right _ h2)
  have hγ_nh : ∀ γ ∈ γs, γ ∉ Ω₁.hidden := fun γ hγ hmem => by
    have hlive_u : γ ∈ Γ_u.live := by
      change γ ∈ (Γ_rt₁.extend γs _).live
      rw [hext.1]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ)
    have hhw_u : Env.HiddenWf Γ_u Ω_u := by
      simpa only [Env.consAnonList_nil] using hinv_u.hiddenWf
    exact hhw_u.not_live γ hmem hlive_u
  have ha_sub : ∀ q ∈ Ω₁.anchors, q ∈ Ω₀.anchors := fun q hq =>
    (hw₁.anchors_mem_iff hhr₀ (by simp [Value.anchorList, Value.folds, foldAnchors]) q).mp hq
  have hiso_u : Env.UpIsolated (Γ_bc.extend γs []) Γ_u Ω_u :=
    hiso₀.unfold hcons₁ hγ_live_rt hh_sub hγ_nh ha_sub
  have hall_bc : BC.Env.ValidLifetimes (Γ_bc.extend γs []) E_r := by
    have hΓγ : ∀ a, BC.LftLive Γ_bc a → BC.LftLive (Γ_bc.extend γs []) a :=
      fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
    have hroot : BC.Env.ValidLifetimes (Γ_bc.extend γs []) (E₁.toBCWithSymbolicIds η) :=
      fun x τ hq => BC.Ty.ValidLifetimes.monoLive hΓγ (hvalid_bc x τ hq)
    have hva := BC.Ty.ValidLifetimes_adt.mp
      (bcEnvRead_validLifetimes (envAccess_read hacc) hvalid_bc)
    have hnew : (BC.Ty.cons T 0 τs
        (T_d.fieldTypesExists 0 αs τs (γs.map some))).ValidLifetimes (Γ_bc.extend γs []) :=
      BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypesExists_allLive
          (fun α hα => by
            have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
            cases α with
            | none => exact Or.inl rfl
            | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
          (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) 0
          (fun γ hγ => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
            exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
    exact bcEnvWrite_allValid hwrite hroot hnew
  have hΓ₀l : ∀ a ∈ Γ₀.frozen, a ∈ Γ_rt₁.lifetimes := fun a ha =>
    BC.LftCtx.live_sub_lifetimes Γ_rt₁ a (Γ_rt₁.frozenLive (hfrz₁.symm ▸ hf₀ ha))
  obtain ⟨Γ'_rt, E', ν', hr', hi', hcons', hfrz', hfep', hiso', hval', hn', ha', hb', hv', hf',
      hk', hN', hR', hSy'⟩ :=
    runtime_subtype_framed_rt S hinv_u η.injective hcons_u hiso_u (hvars Γ₀ hΓ₀l hv₁) hsub_u hall_bc
  rw [hfrz_u] at hf' hk' hN' hR' hSy'
  have hdiff_sub : Γ_rt₁.frozen \ Γ_bc.live ⊆ Γ_u.frozen \ (Γ_bc.extend γs []).live := by
    intro a ha
    obtain ⟨haf, hanl⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨hfrz_u.symm ▸ haf, fun hm => ?_⟩
    rcases (BC.LftCtx.extend_nil_live Γ_bc γs a).mp hm with h1 | h2
    · exact hanl h1
    · exact hγ_nfrz a h2 (hfrz₁ ▸ haf)
  refine ⟨Γ'_rt, E', ν', (hr₀.tail hun).trans hr', hi', hcons', hfrz'.trans hfrz_u,
    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep_u hfep'
      (by rw [BC.LftCtx.extend_nil_frozen]) hdiff_sub,
    hiso', hval', hn', fun s hs => (ha' s hs).trans (hagree s hs),
    hb', hv', hframes.trans hf', fun L hL hΦ hP3 => ?_, hNR₁.trans hN',
    hRR₁.trans_m342 hNR₁ hR', hSy₁.trans hSy'⟩
  obtain ⟨hk₂, hP3'⟩ := hk' L hL hΦ (hX₁ L Φ hL hP3)
  exact ⟨(hk₁ L hL hP3).trans hk₂, hP3'⟩

/-- **Reorg-Fold along a layout equivalence** (design v17.8 R8.3, through
    `BC.Fold.layoutEquivalent`): a Reorg-Fold step of `Ω` is taken from any `Ω_a`
    layout-equivalent to `Ω`, to an environment layout-equivalent to the step's result. -/
theorem directReorg_fold_layoutEquivalent {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' Ω_a : BC.Env} {γs : List Lifetime} (hD : D.WellFormed)
    (hb : BC.Env.LayoutEquivalent D Ω_a Ω)
    (hwa : ∀ q ∈ Ω_a.bindings, q.2.WellFormedV D Δ) (hw : ∀ q ∈ Ω.bindings, q.2.WellFormedV D Δ)
    (h : BCFoldStep D Δ Γ Ω γs Γ' Ω') :
    ∃ Ω_a', BCFoldStep D Δ Γ Ω_a γs Γ' Ω_a' ∧ BC.Env.LayoutEquivalent D Ω_a' Ω' := by
  obtain ⟨p, π, τ, τ', hacc, hfold, hlive, hfr, hcons, hend, hwrite, hΓ, hvalid⟩ := h
  obtain ⟨υ, hacc', hle⟩ := hb.access hacc
  have hwυ := envAccess_wellFormed hwa hacc'
  have hwτ := envAccess_wellFormed hw hacc
  have hF := BC.Fold.layoutEquivalent hD hfold hle hwυ hwτ
  obtain ⟨Ω_a', hwrite', hle'⟩ := hb.write (.refl rfl) hwrite
  exact ⟨Ω_a', ⟨_, _, _, _, hacc', hF, hlive, hfr, hcons,
    fun hne => hb.symm.endable hD hw hwa (hend hne), hwrite', hΓ,
    hle'.allValidLifetimes hvalid⟩, hle'⟩

/-- **P3-X across one move of the fold pass** (round m144A, port of `Env.FoldPassMove.tuX_m142D`,
    `Tests/M142DAScratch.lean`), for every family `(L, Φ)`: each move re-uses a transport proved
    for the End exit (`Call/Frame/ExitP3X.lean`): `cur` by `of_outFrames_eq`, PIN by
    `envWrite_leaf_m23`, WRAP by `envWrite_bot_m23`, NORM by `mbNone_m34w4`, DEAD-RIGHT-F by
    `leafWrite_m34w4`, the activated WRAP (round m152A) by the End exit's own
    `Env.ExitWrapStep.tuX`, the retyped zero-crossing WRAP (round m175A, `wrapRt`) by
    `envWrite_bot_m23` as WRAP, the outer RAISE (round m180B, `raise`) by its certificate
    (`Env.RaiseStepOuter_m174C.tuX`, clause 4 and, round m250A, the move's family-relative
    clause 5 `Env.RaiseNoNewCrossX_m250A` at the family, no row), the activated W-DR (round m185B,
    `actWrapDR`) by the End exit's own `Env.ExitWrapDRStep.tuX`, the tested leaf WRAP (round m195B,
    `wrapLeaf`) by `envWrite_bot_m23` as WRAP. (It depended on the row
    `Env.P3DTransportOpen.writeHolder` through `Value.BelowBotD.write_res_tuD`, as
    `Env.ExitWrapStep.tuX` did; that row was deleted in round m292A, the former row `anchorHolder`
    in round m178A.) -/
theorem _root_.BorrowCheck.LLBCA.Env.FoldPassMove.tuX_m144A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.FoldPassMove D Δ Γ₀ Ω Ω')
    (L Φ : Nat → Finset Lifetime) (hP3 : Env.TrackedUncrossableX D L Φ Ω) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  cases h with
  | cur hout => exact hP3.of_outFrames_eq hout
  | pin _ hw _ =>
      exact hP3.envWrite_leaf_m23 hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  | wrap hw _ =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
        hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)
  | norm hn _ =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
        f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hn
      obtain ⟨hr, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
      exact hP3.mbNone_m34w4 hget hr hw
  | deadRight hd _ =>
      obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
        β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hd
      obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
      exact hP3.leafWrite_m34w4 hget hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
        (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
        (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  | actWrap hA => exact Env.ExitWrapStep.tuX (.inl hA) L Φ hP3
  | wrapRt hw =>
      obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -, hget,
        -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, -, -, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)
  | raise hr => exact hr.tuX L Φ hP3
  | actWrapDR hA _ => exact Env.ExitWrapDRStep.tuX (.inl hA) L Φ hP3
  | wrapLeaf hw =>
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -, hrK,
        hwK, -, hrc, hwP, -, rfl⟩ := hw
      obtain ⟨-, hw⟩ := Call.Env.fieldWrite_full hk hrK hwK hrc hwP
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      exact hP3.envWrite_bot_m23 (π := ⟨i, _⟩) (.base hl hw rfl)

/-- **P3-X across the states the fold pass reaches** (round m144A, port of
    `Env.FoldPassReach.tuX_m142D`): obligation (b) `hXp` of `Call.runtime_fold_framed`, for every
    family. -/
theorem _root_.BorrowCheck.LLBCA.Env.FoldPassReach.tuX_m144A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {E Ω₁ : Env}
    (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁) (L Φ : Nat → Finset Lifetime)
    (hP3 : Env.TrackedUncrossableX D L Φ E) : Env.TrackedUncrossableX D L Φ Ω₁ := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih => exact hs.2.tuX_m144A L Φ ih

/-- **The anchor carry across the states the fold pass reaches** (round m167B, m161I's plan E3;
    twin of `Env.FoldPassReach.tuX_m144A`, beside the crossing record `Env.FoldPassCrossOn`, which does not
    owe it: m161I's F3): each move rewrites one outer root in a write class — `cur` keeps the
    outer frames, PIN is a pinned borrow over a borrow (`pin_m160A`), WRAP / NORM at depth and
    DEAD-RIGHT-F rewrite a folded value in its fields (the fold class), the activated WRAP writes
    a `⊥(some n)` leaf below the activated node (the leaf class); round m175A: the retyped
    zero-crossing WRAP (`wrapRt`) is in the fold class; round m180B: so is the outer RAISE
    (`raise`, a header rewrite inside a folded value's field); round m185B: the activated W-DR
    (`actWrapDR`) writes a dead-borrow leaf below the activated node (the leaf class,
    `Value.AnchStep_m155I.deadWrap_m166A`); round m195B: the tested leaf WRAP (`wrapLeaf`) is in
    the fold class. -/
theorem _root_.BorrowCheck.LLBCA.Env.FoldPassReach.anchCarry_m167B {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {E Ω₁ : Env}
    (h : Env.FoldPassReach D Δ Γ₀ A E Ω₁) (L : Nat → Finset Lifetime) :
    Env.AnchCarryP_m155I L E Ω₁ := by
  induction h with
  | refl => exact Env.AnchCarryP_m155I.refl L _
  | @tail Ω Ω' _ hs ih =>
      obtain ⟨⟨-, -, -, -, -, ha, -⟩, hm⟩ := hs
      have ha' : ∀ q ∈ Ω.anchors, q ∈ Ω'.anchors := fun q hq => (ha q).mpr hq
      refine ih.trans ?_
      cases hm with
      | cur hout => exact Env.AnchCarryP_m155I.of_outFrames_eq hout ha'
      | pin hr hw _ =>
          exact Env.AnchCarryP_m155I.of_envWrite_m167B hr hw (fun _ root out _ hrd hwr =>
            Value.AnchRootStep_m167B.of_write hrd hwr
              (Write.toBC_lifetimes_mono hwr hrd (by simp [Value.toBC]))
              (by simp [Value.initLfts]) fun G _ h => h.pin_m160A hrd hwr) ha'
      | wrap hw _ =>
          obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget,
            -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hw
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'
      | norm hn _ =>
          obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
            f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hn
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'
      | deadRight hd _ =>
          obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p,
            w, β, τ'_p, τ'_c, hget, -, hrK, hwK, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hd
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'
      | actWrap hA =>
          obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -,
            hrc, hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
          obtain ⟨hrn, hwr, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
          have hto : out.toBC = root.toBC :=
            Write.toBC_through_deep hwr hrK (Value.actStored_contentContainer hs c').1
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by simp [Value.initLfts])
              (Value.AnchStep_m155I.leaf_m158I hrn hwr
                (fun e => by
                  cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
                (fun _ _ _ _ _ _ he => by cases he) (fun _ _ => trivial))) ha'
      | wrapRt hw =>
          obtain ⟨i, W, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', -,
            hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hw
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'
      | raise hr =>
          obtain ⟨⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
            τs₁, τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -,
            -, rfl⟩, -⟩ := hr
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'
      | actWrapDR hA _ =>
          obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -, hrc,
            hdw, hwP, -, -, -, -, -, -, -, rfl⟩ := hA
          obtain ⟨hrn, hwr, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
          have hto : out.toBC = root.toBC :=
            Write.toBC_through_deep hwr hrK (Value.actStored_contentContainer hs c').1
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.of_write hrn hwr (by rw [hto])
              (by
                rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
                · simp [Value.initLfts]
                · simp [Value.initLfts])
              (Value.AnchStep_m155I.deadWrap_m166A hrn hwr hdw)) ha'
      | wrapLeaf hw =>
          obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, W, c, τ_b, f', hget, -,
            hrK, hwK, -, -, -, -, rfl⟩ := hw
          exact Env.AnchCarryP_m155I.of_update_m167B (by simp [Env.lookup, hget])
            (fun _ => Value.AnchRootStep_m167B.fold hrK hwK) ha'

/-- **The fold's pin pass, with the caller-frame transport**: policy P's pins
    (`fold_hide_pinsA`) and the rest of the pass (`fold_pass_aux`), as in
    `reorganization_fold_hide_sim`, also keep the variable payloads and transport the caller
    frames (`Call.Env.FoldPassFramed`, threaded through the steps), and carry their
    obligations: the pins of the current frame keep the outer frames,
    Reorg-PinDeadMutableBorrow carries by `Call.Env.KillCarry.pin`, the pass's own outer ⊥-wraps
    and NORM steps under the relativised crossing hypothesis `hX : Env.FoldPassCrossOn …`
    (`Env.FoldPassCarryOn`, at ONE family `(L, Φ)` under P3-X at the start, round m144A; design
    v17.8 R8.5, G-17), the frozen hidden
    lifetimes from the frame transport and the anchor pairs of the whole pass (round 27). (The
    P3D conjunct of rounds 19/35 is deleted, round m144A: nothing read it.)

    Note: the premise `hX` is supplied at the single caller (`runtime_fold_framed`) by
    `Env.FoldPassCrossOpen.of_guards` and `Env.FoldPassReach.tuX_m144A` (round m188B; open and
    UNKNOWN until then). Its unrelativised predecessor `Env.FoldPassCross` was
    FALSE-as-stated (`reports/bc3-w1-r15.md`, crate A). -/
theorem fold_hide_pass_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : SymbolicId → SymbolicId} {γs : List Lifetime} (p : BC.Place)
    (hinjective : Function.Injective σ) (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hupγ : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hend : BC.Env.Endable D Δ.toBC Γ (Ω.toBCWithSymbolicIds σ))
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hX : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L Φ Ω →
      Env.FoldPassCrossOn D Δ (hideBase Γ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) L Φ
        (Env.FoldPassReach D Δ (hideBase Γ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) Ω))
    {π : BC.Path} {τ' : BC.Ty} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    (hacc : ∃ τ, BC.Env.PlaceProj Γ Ω.toBC p .mut τ π) :
    ∃ Ω₁, Reorg D Δ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ ∧
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Ω₁.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω₁.anchors ↔ q ∈ Ω.anchors) ∧
      Ω₁.upConstraints = Ω.upConstraints ∧
      Env.DeadVisiblePinnedP (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) Ω₁ ∧
      Ω₁.FoldPassDone (fun a => (a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a) ∧
          ¬ Ω₁.ProtAfterHide Γ γs a)
        (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) ∧
      (∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ.frozen Ω.outFrames Ω₁.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
        Env.TrackedUncrossableX D L Φ Ω →
        Env.KillCarry D Δ L Φ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁) ∧
      (∀ L Φ' : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Env.TrackedUncrossableX D L Φ' Ω → Env.TrackedUncrossableX D L Φ' Ω₁) ∧
      (∀ L Φ' : Nat → Finset Lifetime,
        Env.TrackedUnexposed D L Φ' Ω → Env.TrackedUnexposed D L Φ' Ω₁) ∧
      (∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁) ∧
      Env.SynStep_m372B Ω Ω₁ := by
  let A : Lifetime → Prop := fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
    (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a
  obtain ⟨Ω₀, hr₀, hinv₀, hto₀, hpA₀, hhid₀, hanc₀, hfr₀, hout₀⟩ :=
    fold_hide_pinsA hinjective hh hinv hend A
  have hacc₀ : ∃ τ, BC.Env.PlaceProj Γ Ω₀.toBC p .mut τ π := hto₀ ▸ hacc
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hendΩ : BC.Env.Endable D Δ.toBC Γ Ω.toBC := Env.endable_toBC_of_withSymbols hinjective
    hwf.declsWf (fun q hq => ((hwf.bindingsWf q hq).weak hwf.declsWf).toBCWF) hend
  have hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω₀.hidden := by
    rintro a (hγ | ⟨γ, -, hc⟩)
    · exact .inl hγ
    · rw [hhid₀]
      cases hc with
      | single h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
      | tail _ h => exact .inr (Env.mem_hidden_of_mem_anchors h.1)
  have hupγ₀ : ∀ c ∈ Ω₀.upConstraints, c.longer ∉ γs := fun c hc =>
    hupγ c (hfr₀.upConstraints_eq ▸ hc)
  have hU_vis₀ : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω₀.bindings → β ∉ v.toBC.lifetimes := by
    intro c hc β hle x v hm
    rw [Env.bindings_eq_curFrame_append, List.mem_append] at hm
    rcases hm with hcur | hout
    · have hmBC : (x, v.toBC) ∈ Ω.toBC.bindings := by
        rw [← hto₀]
        exact List.mem_filterMap.mpr ⟨(.named x, v), hcur, rfl⟩
      obtain ⟨⟨b, w⟩, hcurΩ, heq⟩ := List.mem_filterMap.mp hmBC
      cases b with
      | anon => simp at heq
      | named y =>
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, hwv⟩ := heq
          rw [← hwv]
          exact hU_vis c hc β hle y w (Env.mem_bindings_of_mem_curFrame hcurΩ)
    · have hm_out : (BC.Binder.named x, v) ∈ Ω.outFrames.bindings := by
        rw [← hout₀]; rwa [Env.outFrames_bindings]
      exact hU_vis c hc β hle x v (by
        rw [Env.bindings_eq_curFrame_append]
        exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings]))
  obtain ⟨Ω₁, ⟨hr₁, hinv₁, hto₁, hpA, hhid₁, hanc₁, hfr₁, hk₁, hR₁, -⟩, hdone⟩ :=
    fold_pass_aux hh A p _ _ Ω₀ rfl rfl hinv₀ hupγ₀ hU_vis₀ (hto₀ ▸ hendΩ) hpA₀ hAh
      (by simp only [hhid₀, hanc₀]; exact fun _ ha => ha) (hval.of_toBC_eq hto₀)
      hacc₀
  have hfr := hfr₀.trans hfr₁
  have hreach : Env.FoldPassReach D Δ (hideBase Γ γs) A Ω Ω₀ :=
    .single_move ⟨hr₀, hinv₀, hto₀, hpA₀, hhid₀, hanc₀, hfr₀⟩ (.cur hout₀)
  have hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L Φ Ω →
      Env.KillCarry D Δ L Φ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ := fun L hL hΦ hP3 => by
    have hL' : ∀ k, L k ⊆ (hideBase Γ γs).frozen := fun k => hh.base_frozen ▸ hL k
    exact (((Env.FoldPassCarry.of_outFrames_eq hout₀ hhid₀ hanc₀ hfr₀.upConstraints_eq).toX (Φ := Φ) hL').trans
      (hk₁ Ω L Φ hL' hP3 hreach (hX L hL hΦ hP3))).killCarry
      (Env.FrzCarry.of_frameTransport hfr.2.1 fun q hq => (hanc₁ q).mpr ((hanc₀ q).mpr hq))
      ((Env.AnchCarryP_m155I.of_outFrames_eq hout₀ fun q hq => (hanc₀ q).mpr hq).trans
        (hR₁.anchCarry_m167B L))
  exact ⟨Ω₁, hr₀.trans hr₁, hinv₁, hto₁.trans hto₀, hhid₁.trans hhid₀,
    fun q => (hanc₁ q).trans (hanc₀ q), hfr.upConstraints_eq, hpA, hdone, hfr.1 Γ₀ hv,
    hfr.2.1.toOn _, hk,
    fun L Φ' _ h => Env.FoldPassReach.tuX_m144A (hreach.trans hR₁) L Φ' h,
    fun L Φ' h => Env.FoldPassReach.tuN_m258B (hreach.trans hR₁) L Φ' h,
    fun L => Env.FoldPassReach.rCarryF_m311 hinv (hreach.trans hR₁) L,
    Env.FoldPassReach.synStep_m372B (hreach.trans hR₁)⟩

/-- **The prefix of `Env.FoldPassOwnStep` is unconstrained** (round 15, `reports/bc3-w1-r15.md`):
    taking `P = []`, any rewrite of an outer named binding that contains, anywhere, a mutable borrow
    with `α₀ ∈ A` is an own step of the pass. So the restriction of `Env.FoldPassCrossOn` (as of
    the former `Env.FoldPassCross`) to own steps only asks for one such borrow in the rewritten
    binding. Prepared, unused: the witness of the round-15 refutation, kept for the record. -/
theorem Env.FoldPassOwnStep.of_binding_rfc {A : Lifetime → Prop} {Ω Ω' : Env} {i : Nat}
    {x : String} {root out : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {R : PathElems}
    (hi : Ω.curFrame.bindings.length ≤ i) (hA : A α₀) (hb : Ω.bindings[i]? = some (.named x, root))
    (hr : Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hΩ' : Ω' = Ω.update i out) :
    Env.FoldPassOwnStep A Ω Ω' :=
  ⟨i, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, [], R, out, out, hi, hA, hb, hr, .base rfl rfl, hΩ'⟩

/-- Framed pre-fold collapse loop: collapse every eliminated lifetime `e ∈ Γ_rt.live \ Γ_bc.live`
    equivalent (`BC.LftEq`) to some `g ∈ H` onto `g`, keeping `Γ_bc`, `Ω.toBC`, `ConservativeExt`,
    `Γ_rt.frozen`, `FrozenElimPreserved`, `UpIsolated`, and all caller-frame transports and carries. -/
private theorem preFold_collapse_elim_loop_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc : BC.LftCtx} {Φ : Nat → Finset Lifetime} {H : Finset Lifetime}
    (hH_live : H ⊆ Γ_bc.live) (hH_frz : H ∩ Γ_bc.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ_bc.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hD : D.WellFormed) :
    ∀ (k : Nat) (Γ_rt : BC.LftCtx) (Ω : Env),
      (Γ_rt.live \ Γ_bc.live).card = k →
      Env.SimInvariant D Δ Γ_rt [] Ω →
      BC.LftCtx.ConservativeExt Γ_bc Γ_rt →
      Env.UpIsolated Γ_bc Γ_rt Ω →
      BC.Env.ValidLifetimes Γ_bc Ω.toBC →
      (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
      Γ₀.frozen ⊆ Γ_rt.frozen →
      ∃ Γ'_rt Ω',
        Reorg D Δ Γ_rt Ω Γ'_rt Ω' ∧
        Env.SimInvariant D Δ Γ'_rt [] Ω' ∧
        Ω'.toBC = Ω.toBC ∧
        BC.LftCtx.ConservativeExt Γ_bc Γ'_rt ∧
        Γ'_rt.frozen = Γ_rt.frozen ∧
        BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ_bc Γ'_rt ∧
        Env.UpIsolated Γ_bc Γ'_rt Ω' ∧
        (∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
        FrameTransportOn Γ_rt.frozen Ω.outFrames Ω'.outFrames ∧
        (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
          Env.KillCarry D Δ L Φ Γ_rt Ω Γ'_rt Ω') ∧
        (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
          Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
        Env.NCarryR_m262B D Γ_rt.frozen Ω Ω' ∧
        Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω Γ'_rt Ω' ∧
        Env.SynCarry_m372B Γ_rt.frozen Ω Ω' ∧
        (∀ e ∈ Γ'_rt.live \ Γ_bc.live, ∀ g ∈ H,
          BC.LftLe Γ'_rt (some e) (some g) → ¬ BC.LftLe Γ'_rt (some g) (some e)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro Γ_rt Ω hk hinv hcons hiso hvalid_bc hvars hf₀
  classical
  by_cases hex : ∃ e ∈ Γ_rt.live \ Γ_bc.live, ∃ g ∈ H, BC.LftEq Γ_rt (some e) (some g)
  · obtain ⟨e, he, g, hg, heq⟩ := hex
    have he_nbc : e ∉ Γ_bc.live := (Finset.mem_sdiff.mp he).2
    have hg_bc : g ∈ Γ_bc.live := hH_live hg
    have he_nfrz : e ∉ Γ_rt.frozen := fun hf => by
      obtain ⟨δ, hδ, hδg⟩ := hcons.frozen_below e hf g hg_bc heq.1
      have hno := noOutliveFrozen_of_unconstrained hH_frz hH_unconstr δ hδ
      exact (Finset.mem_filter.mp hno).2 ⟨g, hg, hδg⟩
    have he_ne_g : e ≠ g := fun h' => he_nbc (h' ▸ hg_bc)
    let τ : Lifetime → Lifetime := fun x => if x = e then g else x
    have hτe : τ e = g := by simp [τ]
    have hτfix : ∀ x ≠ e, τ x = x := fun x hx => by simp [τ, hx]
    have hτfrz : ∀ x ∈ Γ_rt.frozen, τ x = x := fun x hx => hτfix x fun h' => he_nfrz (h' ▸ hx)
    obtain ⟨Ω₁, hr₁, hinv₁, hbc₁, hv₁, hft₁, hX₁, hk₁, hP3₁, hN₁, hR₁, hSy₁, hiso₁_fn⟩ :=
      reorganization_renameHiddenAway_framed {e, g} hinv hvars hf₀
    have hiso₁ : Env.UpIsolated Γ_bc Γ_rt Ω₁ :=
      hiso₁_fn Γ_bc (fun a ha => BC.LftCtx.live_sub_lifetimes Γ_rt a
        (hcons.live_sub ((BC.LftCtx.mem_lifetimes_iff_live Γ_bc).mp ha))) hiso
    have heH : e ∉ Ω₁.hidden := hX₁ e (by simp)
    have hgH : g ∉ Ω₁.hidden := hX₁ g (by simp)
    let Γ_rt₂ := Γ_rt.substLifetimes τ
    let Ω₂ := Ω₁.substLifetimes τ
    have hr₂ : DirectReorg D Δ Γ_rt Ω₁ Γ_rt₂ Ω₂ :=
      DirectReorg.collapseLifetimes hτe heq he_nfrz hτfix heH hgH rfl rfl
    have hH := collapse_fixesHidden (Ω := Ω₁) hτe hτfix heH hgH
    have hinv₂ : Env.SimInvariant D Δ Γ_rt₂ [] Ω₂ :=
      hinv₁.substLifetimes_of_collapse τ hτe heq hτfix hτfrz heH hgH Env.exposedSubstBack_m258B
        (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I τ (.of_collapse hτe heq hτfix) hinv₁
          fun η hη y he' => hH.2 η hη y (he'.trans (hH.1 η hη)))
        (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I τ (.of_collapse hτe heq hτfix) hinv₁
          fun η hη y he' => hH.2 η hη y (he'.trans (hH.1 η hη)))
        (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A τ (.of_collapse hτe heq hτfix) hinv₁)
        (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B τ (.of_collapse hτe heq hτfix) hinv₁)
    have hcons₂ : BC.LftCtx.ConservativeExt Γ_bc Γ_rt₂ :=
      hcons.collapse_elim_left he hg_bc heq he_nfrz hτe hτfix
    have hfrz₂ : Γ_rt₂.frozen = Γ_rt.frozen := by
      change Γ_rt.frozen.image τ = Γ_rt.frozen
      rw [Finset.image_congr (fun a ha => hτfrz a ha), Finset.image_id']
    have hfep₂ : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt Γ_bc Γ_rt₂ :=
      BC.LftCtx.ConservativeExt.frozenElimPreserved_collapse_elim_left heq he_nfrz hτe hτfix
    have hiso₂ : Env.UpIsolated Γ_bc Γ_rt₂ Ω₂ :=
      hiso₁.collapse_elim_left hg_bc heq hτe hτfix heH hgH
    have hv₂ : ∀ b ∈ Ω₂.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
      rename_env_var_frozen (fun a ha => hτfrz a (hf₀ ha)) hv₁
    have hft₂ : FrameTransportOn Γ_rt.frozen Ω₁.outFrames Ω₂.outFrames :=
      rename_outFrames_frameTransportOn hinv₁ hτfrz
        (hinv₁.hidden_image_not_frozen_of_collapse hτfix heH)
    have hk₂ : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
        Env.KillCarry D Δ L Φ Γ_rt Ω₁ Γ_rt₂ Ω₂ := fun _ hL =>
      Env.KillCarry.collapse hτe heq he_nfrz hτfix heH hgH hinv₁ hL
    have hP3₂ : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt.frozen) →
        Env.TrackedUnexposed D L Φ Ω₁ → Env.TrackedUnexposed D L Φ Ω₂ := fun _ _ hp =>
      hp.substLifetimes_m262B τ (collapse_tracked_m55A hinv₁ he_nfrz heH hτfix)
    have hN₂ : Env.NCarryR_m262B D Γ_rt.frozen Ω₁ Ω₂ :=
      Env.NCarryR_m262B.substLifetimes_moveMembers_m262B subset_rfl
        (by simpa only [Env.consAnonList_nil] using hinv₁.outerUnexposed)
        (by simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf)
        (fun y hy => hτfix y fun h' => heH (h' ▸ hy)) hτfrz
        (fun a hne hlive => by
          have ha' : a = e := Classical.byContradiction fun h => hne (hτfix a h)
          subst ha'
          rw [hτe] at hlive
          exact ⟨BC.LftLe.live heq.2 hlive, he_nfrz, heH⟩)
        (fun a hne => by
          have ha' : a = e := Classical.byContradiction fun h => hne (hτfix a h)
          subst ha'
          rw [hτe]
          exact hgH)
    have hR₂ : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω₁ Γ_rt₂ Ω₂ := fun L hL =>
      (Env.RCarryF_m297A.collapse_m297A hτe heq he_nfrz hτfix heH hgH hinv₁ hL).toR
    have hSy₂ : Env.SynCarry_m372B Γ_rt.frozen Ω₁ Ω₂ :=
      Env.SynCarry_m372B.substLifetimes_m372B τ hτfrz
    -- Restore `Ω.toBC` via Reorg-Subtype on the current frame
    have hcons0 : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    have hw₁ : Env.WellFormedAndLive D Δ Γ_rt Ω₁ := hcons0 ▸ hinv₁.core.wellFormedAndLive
    have hsub₂ : BC.Env.Subtype D Δ.toBC Γ_rt₂ Ω₂.toBC Ω.toBC := by
      rw [← hbc₁, Env.toBC_substLifetimes, BC.Env.Subtype.iff_forall₂]
      unfold BC.Env.substLifetimes
      refine List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
      have hwf := bindings_toBC_wellFormed hw₁ p hp
      have hcl := bindings_toBC_closed hw₁ p hp
      have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map τ) rfl p.2 hwf hcl
        (fun x hx => by
          have hx_bc : x ∈ Γ_bc.live :=
            BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 (hbc₁ ▸ hp)) x hx
          simp [hτfix x (fun h' => he_nbc (h' ▸ hx_bc))])
      rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
      exact (hle.subtypeRecCS hD .regular Δ.toBC Γ_rt₂ ∅ hcl
        (BC.Ty.ClosedIn.substLifetimes τ _ hcl) hwf
        (BC.Ty.WellFormedL.substLifetimes τ hwf)).2
    obtain ⟨out, hret, hs₃, hinv₃, hbc₃⟩ :=
      Env.exists_retargeted_subtype_withCurFrame hinv₂ hsub₂
        (hcons₂.validLifetimes_env hvalid_bc) hD (hiso₂.hup_r' hvalid_bc)
    let Ω₃ := Ω₂.withCurFrame out
    have hhw₂ : Env.HiddenWf Γ_rt₂ Ω₂ := by simpa [Env.consAnonList] using hinv₂.hiddenWf
    have hsubH₃ := (hret.hiddenWf_selfref hhw₂).1
    have hout₃ : Ω₃.outFrames = Ω₂.outFrames :=
      congrArg (fun E : Env => Env.mk (E.elems.drop 1) ∅)
        (Env.afterCurFrame_withCurFrame Ω₂ out)
    have hup_ret₃ : ∀ c ∈ Ω₂.upConstraints, c.shorter ∈ Ω₂.hidden → c.longer ∈ Γ_rt₂.live →
        c.longer ∉ Ω₂.hidden →
        BC.LftLe (Env.hctx Γ_rt₂.thaw Ω₃) (some c.shorter) (some c.longer) := by
      have hup₃ : Env.UpWf Γ_rt₂ Ω₃ := by simpa only [Env.consAnonList_nil] using hinv₃.upWf
      intro c hc _ hcl hcnh
      exact Env.lftLe_hctx_of_mem_up hc (List.mem_toFinset.mp (hup₃.1 c hc).1) hcl
        (fun hm => hcnh (hsubH₃ _ hm))
    have hr₃ : Reorg D Δ Γ_rt₂ Ω₂ Γ_rt₂ Ω₃ :=
      .single (.subtype rfl hs₃ hinv₃.core.wellFormedAndLive.allLive
        (Env.VariantsValid.of_hidden hinv₃.core.wellFormedAndLive.allLive hinv₃.hiddenWf.2.2.1))
    have hiso₃ : Env.UpIsolated Γ_bc Γ_rt₂ Ω₃ := hiso₂.envSubtype hs₃
    have hv₃ := envSubtype_preserves_var_frozen hs₃ hv₂
    have hlive₂ : Γ_rt₂.live = Γ_rt.live.erase e := by
      ext x
      simp only [Γ_rt₂, BC.LftCtx.substLifetimes, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hye : y = e
        · subst hye; rw [hτe]; exact ⟨Ne.symm he_ne_g, hcons.live_sub hg_bc⟩
        · rw [hτfix y hye]; exact ⟨hye, hy⟩
      · rintro ⟨hxe, hx⟩
        exact ⟨x, hx, hτfix x hxe⟩
    have hdiff₂ : Γ_rt₂.live \ Γ_bc.live = (Γ_rt.live \ Γ_bc.live).erase e := by
      rw [hlive₂]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      tauto
    have hlt : (Γ_rt₂.live \ Γ_bc.live).card < k := by
      rw [hdiff₂, ← hk]
      exact Finset.card_erase_lt_of_mem he
    obtain ⟨Γ'_rt, Ω', hr', hinv', hbc', hcons', hfrz', hfep', hiso', hv', hft', hk', hP3',
        hN', hR', hSy', hnoeq⟩ :=
      ih _ hlt Γ_rt₂ Ω₃ rfl hinv₃ hcons₂ hiso₃ (hbc₃ ▸ hvalid_bc) hv₃ (hfrz₂.symm ▸ hf₀)
    rw [hfrz₂] at hft' hk' hP3' hN' hR' hSy'
    have hNstep : Env.NCarryR_m262B D Γ_rt.frozen Ω Ω₃ :=
      (hN₁.trans hN₂).trans (Env.NCarryR_m262B.of_anchorsEq_m262B
        (fun _ _ h => h.of_outFrames_eq hout₃) (fun p => by rw [RetargetedBindings.anchors_eq hret]))
    have hR₃ : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt₂ Ω₂ Γ_rt₂ Ω₃ :=
      .ofF_m342 fun _ => Env.RCarryF_m297A.of_outFrames hout₃
        (fun q hq => by rwa [RetargetedBindings.anchors_eq hret] at hq) hsubH₃
        (Env.hctx_le_of_anchors hsubH₃ (fun q hq => by rwa [RetargetedBindings.anchors_eq hret])
          hup_ret₃)
    have hRstep : Env.RCarryB_m342 D Δ Γ_rt.frozen Γ_rt Ω Γ_rt₂ Ω₃ :=
      (hR₁.trans_m342 hN₁ hR₂).trans_m342 (hN₁.trans hN₂) hR₃
    have hSystep : Env.SynCarry_m372B Γ_rt.frozen Ω Ω₃ :=
      (hSy₁.trans hSy₂).trans (Env.SynCarry_m372B.of_outFramesAnc_m372B hout₃ fun q hq => by
        rwa [RetargetedBindings.anchors_eq hret])
    refine ⟨Γ'_rt, Ω', (hr₁.tail hr₂).trans (hr₃.trans hr'), hinv', hbc'.trans hbc₃,
      hcons', hfrz'.trans hfrz₂,
      BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep₂ hfep' subset_rfl (by rw [hfrz₂]),
      hiso', hv', (hft₁.trans (by rw [← hout₃] at hft₂; exact hft₂)).trans hft',
      fun L hL => (((hk₁ L Φ hL).trans (hk₂ L hL)).trans
        (Env.KillCarry.of_outFrames_eq hout₃ hsubH₃
          (fun q hq => by rwa [RetargetedBindings.anchors_eq hret]) hup_ret₃)).trans (hk' L hL),
      fun L hL hp => hP3' L hL ((hP3₂ L hL (hP3₁ L Φ hL hp)).of_outFrames_eq hout₃),
      hNstep.trans hN', hRstep.trans_m342 hNstep hR', hSystep.trans hSy', hnoeq⟩
  · push Not at hex
    exact ⟨Γ_rt, Ω, .refl, hinv, rfl, hcons, rfl,
      BC.LftCtx.ConservativeExt.frozenElimPreserved_refl Γ_bc Γ_rt, hiso, hvars, .refl _,
      fun _ _ => .refl _ _, fun _ _ hp => hp, Env.NCarryR_m262B.refl _ _,
      Env.RCarryB_m342.refl _ _, Env.SynCarry_m372B.refl _ _,
      fun e he g hg heg hge => hex e he g hg ⟨heg, hge⟩⟩

/-- **Reorg-Fold hiding `γ⃗ ≠ []` on the image of a simulated environment, decoupled into
    `(Γ_bc, Γ_rt)`, with the caller-frame transport**: collapse eliminated lifetimes equivalent to
    `γ⃗`, kill predecessors `P(γ⃗)` on `Γ_rt`, Reorg-Equiv to `hideBase(Γ_rt₂, γ⃗)`, the framed pin
    pass (`fold_hide_pass_framed`), and Reorg-Fold (`reorganization_fold_hide_sim_of_pass`). -/
theorem runtime_fold_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ'_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {γs : List Lifetime}
    (S : Finset SymbolicId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hf₀ : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hne : γs ≠ []) (hstep : BCFoldStep D Δ.toBC Γ_bc (E.toBCWithSymbolicIds ν) γs Γ'_bc E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc E_r ν S := by
  obtain ⟨p, π, τ, τ', hacc, hfold, hlive, hfrzH, hH_unconstr, hend, hwrite, hΓ, hvalid⟩ := hstep
  subst hΓ
  -- Step 1: collapse eliminated lifetimes equal to any `g ∈ γs`
  obtain ⟨Γ_rt₁, Ω₁, hr_c, hinv₁, hbc₁, hcons₁, hfrz₁, hfep₁, hiso₁, hv₁, hft₁, hk_c, hP3_c,
      hN_c, hR_c, hSy_c, hno_eq⟩ :=
    preFold_collapse_elim_loop_framed hlive hfrzH hH_unconstr hD _ Γ_rt E rfl hi hcons hiso
      (env_validLifetimes_of_withSymbols hvalid_bc) hv hf₀
  refine PreparedReorgFrameResult.prefix hr_c hfrz₁ hfep₁ hft₁ hk_c hP3_c hN_c hR_c hSy_c ?_
  have houter₁ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₁.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
    outer_validBC_of_frameTransportOn hft₁ houter
  have hν₁ : Ω₁.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hbc₁]
  have hvalid_bc₁ : BC.Env.ValidLifetimes Γ_bc (Ω₁.toBCWithSymbolicIds ν) := hν₁.symm ▸ hvalid_bc
  -- Step 2: kill `P(γs.toFinset)` on `Γ_rt₁`
  let P := (Γ_rt₁.live \ Γ_bc.live).filter
    (fun e => ∃ g ∈ γs.toFinset, BC.LftLe Γ_rt₁ (some e) (some g))
  obtain ⟨hno_P, hcons₂, hnoIn_γ, hU_iso, -⟩ :=
    hcons₁.preFold_kill hlive hfrzH hH_unconstr hno_eq
  let Γ_rt₂ := Γ_rt₁.kill P
  have hfrz₂ : Γ_rt₂.frozen = Γ_rt₁.frozen := hno_P.killSet_frozen
  have hfep₂ : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₁ Γ_bc Γ_rt₂ :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
  have hiso₂_pre : Env.UpIsolated Γ_bc Γ_rt₂ Ω₁ :=
    hiso₁.preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
  have hw₁ : Env.WellFormedAndLive D Δ Γ_rt₁ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.core.wellFormedAndLive
  have hall_P_ν : BC.Env.Endable D Δ.toBC Γ_rt₂ (Ω₁.toBCWithSymbolicIds ν) :=
    hcons₂.endable_env_forward hD
      (fun q hq =>
        ⟨bindings_toBCWithSymbolicIds_wellFormed hw₁ ν q hq,
         bindings_toBCWithSymbolicIds_closed hw₁ ν q hq⟩)
      (hν₁.symm ▸ hend hne) (env_lifetimes_avoid_diff_of_valid hvalid_bc₁)
  have hall_P : BC.Env.Endable D Δ.toBC Γ_rt₂ Ω₁.toBC :=
    Env.endable_toBC_of_withSymbols hν hD
      (fun q hq => ((hw₁.bindingsWf q hq).weak hD).toBCWF) hall_P_ν
  have hend_P : BC.Env.EndLifetimes D Γ_rt₂ Ω₁.toBC Ω₁.toBC :=
    bcEnv_endLifetimes_refl_of_valid hD
      (fun q hq => BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨bindings_toBC_closed hw₁ q hq, bindings_toBC_wellFormed hw₁ q hq⟩)
      (hcons₂.validLifetimes_env (env_validLifetimes_of_withSymbols hvalid_bc₁))
  obtain ⟨Ω₂, hr_p, hinv₂, hbc₂, hv₂, hft₂, hk_p, hN_p, hH_p, hRG_p, hSy_p, hup₂, hanc₂⟩ :=
    reorganization_endLifetimes_frameTransport (hfrz₁.symm ▸ hf₀) hinv₁ hno_P
      hiso₂_pre.hup_live hall_P hend_P hv₁
  change Reorg D Δ Γ_rt₁ Ω₁ Γ_rt₂ Ω₂ at hr_p
  change Env.SimInvariant D Δ Γ_rt₂ [] Ω₂ at hinv₂
  have hR_p : Env.RCarryB_m342 D Δ Γ_rt₁.frozen Γ_rt₁ Ω₁ Γ_rt₂ Ω₂ := fun L hL =>
    (hRG_p L hL).toR_m342 hinv₂ hH_p fun a ha =>
      Γ_rt₂.frozenLive (by rw [hfrz₂]; exact hL ha)
  have houter₂ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₂.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
    outer_validBC_of_frameTransportOn (hft₂.toOn Γ_rt₁.frozen) houter₁
  have hiso₂ : Env.UpIsolated Γ_bc Γ_rt₂ Ω₂ :=
    hiso₂_pre.of_anchors_hidden hup₂ (fun _ h => (hH_p _).mp h) hanc₂
  have hν₂ : Ω₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hbc₂, hbc₁]
  have hvalid_bc₂ : BC.Env.ValidLifetimes Γ_bc (Ω₂.toBCWithSymbolicIds ν) := hν₂.symm ▸ hvalid_bc
  -- Step 3: framed fold pass + Reorg-Fold at `(Γ_bc, Γ_rt₂, Ω₂)`
  have hfrz_γ_rt₂ : γs.toFinset ∩ Γ_rt₂.frozen = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨hgγ, hgf⟩ := Finset.mem_inter.mp hg
    have hgbc : g ∈ Γ_bc.frozen := by
      rw [hcons₂.frozen_eq]; exact Finset.mem_inter.mpr ⟨hgf, hlive hgγ⟩
    exact Finset.notMem_empty g (hfrzH ▸ Finset.mem_inter.mpr ⟨hgγ, hgbc⟩)
  have hh : HideCtx Γ_rt₂ γs := ⟨hlive.trans hcons₂.live_sub, hfrz_γ_rt₂, hnoIn_γ⟩
  have hinvB := hinv₂.equiv hh.le_base hh.base_le
  have hacc₂ : BC.Env.PlaceProj Γ_rt₂ (Ω₂.toBCWithSymbolicIds ν) p .mut τ π := by
    rw [hν₂]
    exact (hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  have hw₂ : Env.WellFormedAndLive D Δ Γ_rt₂ Ω₂ := by
    simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
  obtain ⟨η₂, hη₂⟩ := exists_namespace_permutation hν Ω₂.symbolicIds
  have hη₂_eq : Ω₂.toBCWithSymbolicIds η₂ = Ω₂.toBCWithSymbolicIds ν :=
    Ω₂.toBCWithSymbolicIds_congr_of_symbolicIds hη₂
  have hτ_wf : τ.WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨access_toBCWithSymbolicIds_closed η₂ hw₂ (hη₂_eq.symm ▸ hacc₂),
       access_toBCWithSymbolicIds_wellFormed η₂ hw₂ (hη₂_eq.symm ▸ hacc₂)⟩
  have hτ'_comp := fold_compat hD hfold hτ_wf.toL hτ_wf.closed
  have hτ'_wf : τ'.WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨(BC.Compat.closed_iff hD hτ'_comp).mpr hτ_wf.closed,
       (BC.Compat.wellFormedL_iff hD hτ'_comp).mpr hτ_wf.toL⟩
  have hτ_val : ∀ z ∈ Γ_rt₂.live \ Γ_bc.live, z ∉ τ.lifetimes := fun z hz hm =>
    env_lifetimes_avoid_diff_of_valid hvalid_bc z hz
      ((hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
        (fun _ hc => by cases hc)).2 hm)
  have hτ'_val : ∀ z ∈ Γ_rt₂.live \ Γ_bc.live, z ∉ τ'.lifetimes := by
    intro z hz hm
    have hτ'_in : τ'.ValidLifetimes (Γ_bc.kill γs.toFinset) :=
      bcEnvWrite_validLifetimes_new hwrite hvalid
    exact (Finset.mem_sdiff.mp hz).2
      ((Finset.mem_filter.mp (BC.Ty.allValidLifetimes_iff_lifetimes.mp hτ'_in z hm)).1)
  have hfold₂ : BC.Fold D Δ.toBC Γ_rt₂ γs τ τ' :=
    bcFold_leExcept hD hcons₂.leExcept (fun _ hz => (Finset.mem_sdiff.mp hz).2)
      hfold hτ_wf hτ'_wf hτ_val hτ'_val
      (fun z hz hγm => (Finset.mem_sdiff.mp hz).2 (hlive (List.mem_toFinset.mpr hγm)))
  have hend₂ : BC.Env.Endable D Δ.toBC Γ_rt₂ (Ω₂.toBCWithSymbolicIds ν) := by
    rw [hν₂, ← hν₁]; exact hall_P_ν
  have hwrite₂ : BC.Env.Write (Ω₂.toBCWithSymbolicIds ν) π τ' E_r := hν₂.symm ▸ hwrite
  have hno_γ : BC.NoOutliveFrozen Γ_bc γs.toFinset :=
    noOutliveFrozen_of_unconstrained hfrzH hH_unconstr
  have hγ_filt : γs.toFinset.filter (· ∈ Γ_bc.live) = γs.toFinset :=
    Finset.filter_true_of_mem fun x hx => hlive hx
  have hcons_k : BC.LftCtx.ConservativeExt (Γ_bc.kill γs.toFinset) (Γ_rt₂.kill γs.toFinset) := by
    have hk := hcons₂.kill hno_γ
    rwa [hγ_filt] at hk
  have hfep_k : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₂ (Γ_bc.kill γs.toFinset)
      (Γ_rt₂.kill γs.toFinset) := by
    have hk := BC.LftCtx.ConservativeExt.frozenElimPreserved_kill hcons₂ hno_γ
    rwa [hγ_filt] at hk
  have hU_vis₂ : ∀ c ∈ HideCtx.upOut Γ_rt₂ γs, ∀ β,
      BC.LftLe (hideBase Γ_rt₂ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω₂.bindings → β ∉ v.toBC.lifetimes := by
    intro c hc β hle x v hm hβ
    obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hc
    have hβ_bc : β ∈ Γ_bc.live :=
      named_validBC_of_outer (env_validLifetimes_of_withSymbols hvalid_bc₂) houter₂ x v hm β hβ
    exact (hU_iso c hcm hcs hne).2 β hβ_bc (hh.base_le.2.2 c.longer β hle)
  have hup_r'₂ : ∀ c ∈ Ω₂.upConstraints ∪ HideCtx.upOut Γ_rt₂ γs, ∀ β,
      BC.LftLe (Γ_rt₂.kill γs.toFinset) (some c.longer) (some β) →
      ∀ x τ₀, (x, τ₀) ∈ E_r.bindings → β ∉ τ₀.lifetimes := by
    intro c hc β hle x τ₀ hm hβ
    have hβ_bc : β ∈ Γ_bc.live :=
      (Finset.mem_filter.mp (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid x τ₀ hm) β hβ)).1
    rcases Finset.mem_union.mp hc with hΩ | hU
    · have hcl : c.longer ∈ (Γ_rt₂.kill γs.toFinset).live :=
        hh.mem_kill_live.mpr ⟨hiso₂.target_live c hΩ,
          fun hγm => hiso₂.target_isolated c hΩ c.longer (hlive (List.mem_toFinset.mpr hγm)) .refl⟩
      exact hiso₂.target_isolated c hΩ β hβ_bc (BC.LftLe.killSet_live_inv hle hcl)
    · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
      have hcl : c.longer ∈ (Γ_rt₂.kill γs.toFinset).live := (hh.upOut_valid c hU).2
      exact (hU_iso c hcm hcs hne).2 β hβ_bc (BC.LftLe.killSet_live_inv hle hcl)
  have hX : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt₂.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L Φ Ω₂ →
      Env.FoldPassCrossOn D Δ (hideBase Γ_rt₂ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ Ω₂.anchors ∧ (x ∈ Ω₂.hidden ∨ x ∈ γs)) γ a) L Φ
        (Env.FoldPassReach D Δ (hideBase Γ_rt₂ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ Ω₂.anchors ∧ (x ∈ Ω₂.hidden ∨ x ∈ γs)) γ a) Ω₂) :=
    fun L _ _ hP3 =>
      { toFoldPassCrossOpen := Env.FoldPassCrossOpen.of_guards L Φ _
        tuX := fun _ hR' => Env.FoldPassReach.tuX_m144A hR' L Φ hP3 }
  have hacc' : ∃ τ, BC.Env.PlaceProj Γ_rt₂ Ω₂.toBC p .mut τ π := by
    refine ⟨τ.substSymbolicIds (Function.invFun ν), ?_⟩
    have h := hacc₂.substSymbolicIds (Function.invFun ν)
    rwa [Env.toBCWithSymbolicIds_comp, (Function.leftInverse_invFun hν).comp_eq_id,
      Env.toBCWithSymbolicIds_id] at h
  obtain ⟨Ω₃, hr_fp, hinv₃, hto₃, hhid₃, hanc₃, hup₃_eq, hpA, hdone, hv₃, hft₃, hk₃, -, hNΩ₃,
      hRΩ₃, hSΩ₃⟩ :=
    fold_hide_pass_framed p hν hh hinvB (fun c hc hm => hiso₂.hupγ hlive c hc (List.mem_toFinset.mpr hm))
      hU_vis₂ hend₂ hv₂ hX ⟨E_r, hwrite₂, hcons_k.validLifetimes_env hvalid⟩ hacc'
  have houter₃ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₃.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
    outer_validBC_of_frameTransportOn hft₃ houter₂
  have hU_vis₃ : ∀ c ∈ HideCtx.upOut Γ_rt₂ γs, ∀ β,
      BC.LftLe (hideBase Γ_rt₂ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω₃.bindings → β ∉ v.toBC.lifetimes := by
    intro c hc β hle x v hm hβ
    obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hc
    have hβ_bc : β ∈ Γ_bc.live :=
      named_validBC_of_outer (hto₃.symm ▸ env_validLifetimes_of_withSymbols hvalid_bc₂) houter₃
        x v hm β hβ
    exact (hU_iso c hcm hcs hne).2 β hβ_bc (hh.base_le.2.2 c.longer β hle)
  obtain ⟨Ω_w, σ', π_l, T, n, τs, τs', αs', υs, hr_f, hinv_f, hσ', hagree, hres, hpl, hw_f⟩ :=
    reorganization_fold_hide_sim_of_pass S hν hh hacc₂ hfold₂ hend₂ hwrite₂
      (hcons_k.validLifetimes_env hvalid) hinv₃ hto₃ hhid₃ hanc₃ hpA hdone
      (hup₃_eq.symm ▸ hiso₂.hupγ hlive) hU_vis₃ (hup₃_eq.symm ▸ hup_r'₂)
  let Ω' := Ω_w.withUp (Ω₃.upConstraints ∪ HideCtx.upOut Γ_rt₂ γs)
  have hcons₃ : Env.consAnonList [] Ω₃ = Ω₃ := by simp [Env.consAnonList]
  have hwf₃ : Env.WellFormedAndLive D Δ (hideBase Γ_rt₂ γs) Ω₃ :=
    hcons₃ ▸ hinv₃.core.wellFormedAndLive
  have hcc₃ : Ω₃.ClosedCycles := hcons₃ ▸ hinv₃.closedCycles
  have hvf₃ : Env.VarPayloadsFrozen (hideBase Γ_rt₂ γs) Ω₃ := hcons₃ ▸ hinv₃.varFrozen
  have hrπ := place_envRead hpl
  have hout_w := write_outFrames_current (mutable_place_current hwf₃.toWellFormed hcc₃ hpl) hw_f
  have hout : Ω'.outFrames = Ω₃.outFrames := hout_w
  have hnovar := place_no_var hwf₃.toWellFormed hvf₃ hcc₃ hpl (by simp) (by simp)
  have hv' : ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
    change ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀
    exact write_var_frozen_no_var hv₃ hw_f hnovar
      (read_payloads_var_frozen hv₃ hrπ (by simp [varPayloads]))
  have hanc' := hw_f.anchors_iff_of_anchorList hrπ
    (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hread_new : EnvRead Ω_w π_l (.adt T n false
      (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) := by
    cases hw_f with
    | base hl hw hΩ => subst hΩ; exact .base (Env.lookup_update_self hl) hw.readback
  have hhid_w : ∀ x, x ∈ Ω_w.hidden ↔ x ∈ Ω₃.hidden ∨ x ∈ γs := fun x => by
    constructor
    · intro hx
      rcases EnvWrite.hidden_mem hw_f x hx with hx | hx
      · exact .inl hx
      · simp only [Value.hidden, List.mem_append] at hx
        rcases hx with hx | hx
        · exact .inr hx
        · exact .inl (hrπ.hidden_subset x (by simp [Value.hidden, hx]))
    · rintro (hx | hx)
      · have hp := hw_f.hidden_perm hrπ
        have hm' : x ∈ Ω₃.hidden ++ (Value.adt T n false
            (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false).hidden :=
          List.mem_append_left _ hx
        rw [← hp.mem_iff, List.mem_append] at hm'
        rcases hm' with h1 | h2
        · exact h1
        · exact hread_new.hidden_subset x (by simp [Value.hidden] at h2 ⊢; exact .inr h2)
      · exact hread_new.hidden_subset x (by simp [Value.hidden, hx])
  have hle : BC.Ctx.Le (Env.hctx (hideBase Γ_rt₂ γs).thaw Ω₃)
      (Env.hctx (Γ_rt₂.kill γs.toFinset).thaw Ω') := by
    have hhw₃ : Env.HiddenWf (hideBase Γ_rt₂ γs) Ω₃ := by
      simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
    refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hl => hx ?_⟩
    · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, hsh⟩ | ⟨hcu, hsh, hlg, hnh⟩
      · obtain ⟨hcΓ, hlg_nγ⟩ := hh.mem_base_constraints.mp hc
        by_cases hcs : c.shorter ∈ γs
        · have hcU : c ∈ HideCtx.upOut Γ_rt₂ γs :=
            Finset.mem_filter.mpr ⟨hcΓ, List.mem_toFinset.mpr hcs, fun he => hlg_nγ (he ▸ hcs)⟩
          have hcl_k : c.longer ∈ (Γ_rt₂.kill γs.toFinset).live :=
            hh.mem_kill_live.mpr ⟨(Γ_rt₂.liveValid c hcΓ).2, hlg_nγ⟩
          exact Env.lftLe_hctx_of_mem_up (Finset.mem_union_right _ hcU)
            ((hhid_w c.shorter).mpr (.inr hcs)) hcl_k (fun hm => by
              rcases (hhid_w c.longer).mp hm with h1 | h2
              · exact hhw₃.not_live c.longer h1 (hh.base_live.mpr (Γ_rt₂.liveValid c hcΓ).2)
              · exact hlg_nγ h2)
        · exact .assum (Env.mem_hctx_constraints.mpr (.inl
            (hh.mem_kill_constraints.mpr ⟨hcΓ, hcs, hlg_nγ⟩)))
      · refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨(hanc' _).mpr hp, ?_⟩)))
        rcases hsh with h1 | h2
        · by_cases hγ : c.shorter ∈ γs
          · exact .inr ((hhid_w c.shorter).mpr (.inr hγ))
          · exact .inl (hh.mem_kill_live.mpr ⟨hh.base_live.mp h1, hγ⟩)
        · exact .inr ((hhid_w c.shorter).mpr (.inl h2))
      · have hcl_k : c.longer ∈ (Γ_rt₂.kill γs.toFinset).live :=
          hh.mem_kill_live.mpr ⟨hh.base_live.mp hlg, fun hγm =>
            hiso₂.hupγ hlive c (hup₃_eq ▸ hcu) (List.mem_toFinset.mpr hγm)⟩
        exact Env.lftLe_hctx_of_mem_up (Finset.mem_union_left _ hcu)
          ((hhid_w c.shorter).mpr (.inl hsh)) hcl_k (fun hm => by
            rcases (hhid_w c.longer).mp hm with h1 | h2
            · exact hnh h1
            · exact hiso₂.hupγ hlive c (hup₃_eq ▸ hcu) (List.mem_toFinset.mpr h2))
    · rcases (Env.hctx_live_mem_iff _ _ x).mp hl with hl | hh'
      · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inl (hh.base_live.mpr (hh.mem_kill_live.mp hl).1))
      · rcases (hhid_w x).mp hh' with h3 | hγ
        · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inr h3)
        · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inl (hh.base_live.mpr
            (hh.live (List.mem_toFinset.mpr hγ))))
  have hX₂ : ∀ x ∈ Ω₂.hidden, x ∉ (hideBase Γ_rt₂ γs).live := by
    simpa only [Env.consAnonList_nil] using hinvB.hiddenWf.not_live
  have heq : DirectReorg D Δ Γ_rt₂ Ω₂ (hideBase Γ_rt₂ γs) Ω₂ := .equiv hh.le_base hh.base_le rfl
  have hnl₂ : ∀ x ∈ Ω₂.hidden, x ∉ Γ_rt₂.live := by
    simpa only [Env.consAnonList_nil] using hinv₂.hiddenWf.not_live
  have hle₂ : BC.Ctx.Le (Env.hctx Γ_rt₂.thaw Ω₂) (Env.hctx (hideBase Γ_rt₂ γs).thaw Ω₂) :=
    Env.hctx_le_mono (BC.Ctx.Le.thaw (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le)) hnl₂ hX₂
      (fun _ _ hl => hh.base_live.mpr hl)
  have hnl₃ : ∀ x ∈ Ω₃.hidden, x ∉ (hideBase Γ_rt₂ γs).live := by
    simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf.not_live
  have hR_step : ∀ L : Finset Lifetime,
      Env.RCarryF_m297A D Δ L Γ_rt₂ Ω₂ (Γ_rt₂.kill γs.toFinset) Ω' :=
    fun L => ((Env.RCarryF_m297A.of_outFrames rfl (fun _ h => h) (fun _ h => h) hle₂).trans
      (hRΩ₃ L)).trans
      (Env.RCarryF_m297A.of_hide_m297A hinv₃ hout (G := γs.toFinset)
        (fun x hx => hh.base_live.mpr (hh.live hx))
        (fun z hz hf => by
          rw [hh.base_frozen] at hf
          have hm : z ∈ γs.toFinset ∩ Γ_rt₂.frozen := Finset.mem_inter.mpr ⟨hz, hf⟩
          rw [hh.notFrozen] at hm
          exact Finset.notMem_empty z hm)
        (fun z hz hzh => hnl₃ z hzh (hh.base_live.mpr (hh.live hz)))
        (fun q hq => .inl ((hanc' q).mp hq)) hle)
  have hiso_f : Env.UpIsolated (Γ_bc.kill γs.toFinset) (Γ_rt₂.kill γs.toFinset) Ω' := by
    have hup₂_wf : Env.UpWf Γ_rt₂ Ω₂ := by simpa only [Env.consAnonList_nil] using hinv₂.upWf
    have hhw₂ : Env.HiddenWf Γ_rt₂ Ω₂ := by simpa only [Env.consAnonList_nil] using hinv₂.hiddenWf
    have h := hiso₂.fold hcons₂ hup₂_wf hhw₂.not_live hlive hnoIn_γ
      (fun c hc hcs hne => (hU_iso c hc hcs hne).2)
      (fun x => by rw [hhid_w, hhid₃])
      (fun q hq => (hanc₃ q).mp ((hanc' q).mp hq))
    exact h.of_anchors_hidden (by simp only [Ω', hup₃_eq]; rfl) (fun _ hx => hx) (fun _ hp => hp)
  have hk_step : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt₂.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUnexposed D L Φ Ω₂ →
      Env.KillCarry D Δ L Φ Γ_rt₂ Ω₂ (Γ_rt₂.kill γs.toFinset) Ω' ∧
        Env.TrackedUnexposed D L Φ Ω' := fun L hL hΦ hP3 => by
    refine ⟨((Env.KillCarry.of_lftCtxLe hinv₂ hh.le_base hX₂).trans (hk₃ L hL hΦ hP3.toX)).trans
      (Env.KillCarry.of_outFrames_ctx hout hle (fun q hq => (hanc' q).mpr hq)
        fun π ℓ α₀ τ_p_0 τ_p w hd hr hex hh' hn => ?_),
      (hNΩ₃ L Φ hP3).of_outFrames_eq hout⟩
    have hnf : α₀ ∉ (hideBase Γ_rt₂ γs).frozen := fun hf => by
      rw [hh.base_frozen, ← hh.kill_frozen] at hf
      exact hinv_f.hiddenWf.not_live α₀ (by simpa only [Env.consAnonList_nil] using hh')
        ((Γ_rt₂.kill γs.toFinset).frozenLive hf)
    have h := hinv₃.fksDead_of (held := []) (by simpa only [Env.consAnonList_nil] using hr)
      (.inr ⟨by simpa only [Env.consAnonList_nil] using Env.outsideCurFrame_of_depth hd,
        fun hm => (Finset.mem_union.mp hm).elim hnf fun hm' =>
          hn (by simpa only [Env.consAnonList_nil, List.mem_toFinset] using hm')⟩)
      (by simpa only [Env.consAnonList_nil] using hex) (Nat.zero_le _)
    simp only [Env.consAnonList_nil] at h
    exact HasType.mono (Env.hctx_le_thaw _ _) h
  have hN_step : Env.NCarryR_m262B D Γ_rt₂.frozen Ω₂ Ω' :=
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun L Φ' h => (hNΩ₃ L Φ' h).of_outFrames_eq hout)
      (fun p => (hanc' p).trans (hanc₃ p))
  have hSy_step : Env.SynCarry_m372B Γ_rt₂.frozen Ω₂ Ω' :=
    (hSΩ₃.trans (Env.SynStep_m372B.of_outFramesAnc_m372B hout fun q hq => (hanc' q).mpr hq)).toCarry _
  have hft_step : FrameTransportOn Γ_rt₂.frozen Ω₂.outFrames Ω'.outFrames := by
    rw [hout]; exact hft₃
  rw [hfrz₂] at hft_step hk_step hN_step hSy_step
  refine ⟨Γ_rt₂.kill γs.toFinset, Ω', σ',
    hr_p.trans (Reorg.head heq (hr_fp.trans hr_f)),
    hinv_f, hcons_k, hh.kill_frozen.trans hfrz₂,
    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep₂ hfep_k subset_rfl (by rw [hfrz₂]),
    hiso_f, hvalid, hσ', hagree, hres, hv',
    (hft₂.toOn Γ_rt₁.frozen).trans hft_step,
    fun L hL hΦ hP3 => ?_,
    hN_p.trans hN_step,
    hR_p.trans_m342 hN_p (.ofF_m342 hR_step),
    hSy_p.trans hSy_step⟩
  obtain ⟨hk_p', hP3_p'⟩ := hk_p L hL hΦ hP3
  obtain ⟨hk_s', hP3_s'⟩ := hk_step L hL hΦ hP3_p'
  exact ⟨hk_p'.trans hk_s', hP3_s'⟩

/-- **Reorg-Forget-MutableBorrow hiding `H ≠ ∅` on the image of a simulated environment,
    decoupled into `(Γ_bc, Γ_rt)`, with the caller-frame transport**: collapse eliminated
    lifetimes equivalent to `H`, kill predecessors `P(H)` on `Γ_rt`, sanitize BC's fold steps,
    policy P's pins (`fold_hide_pinsA`), LLBCα Reorg-Forget-MutableBorrow
    (`reorganization_forget_hide_core_write`) into `Γ_f := (Γ_rt₂.kill H).extendConstraints C_f`,
    and Reorg-Subtype to BC's result (`runtime_subtype_framed_pullback`). -/
theorem runtime_forget_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ'_bc Γ_rt : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {H : Finset Lifetime}
    (S : Finset SymbolicId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hν : Function.Injective ν)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_rt)
    (hiso : Env.UpIsolated Γ_bc Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hf₀ : Γ₀.frozen ⊆ Γ_rt.frozen)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hHe : H ≠ ∅) (hstep : BCForgetStep D Δ.toBC Γ_bc (E.toBCWithSymbolicIds ν) H Γ'_bc E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ_bc Γ_rt E Γ'_bc E_r ν S := by
  obtain @⟨p, π_r, β, τ_p, τ_c, n, Pis, γss, τs, υs, υs', hacc, hlenPi, hlenγ, hlenτ, hlenυ,
    hlenυ', h0, hH, hsteps, hnd, hlive, hfrzH, hβ, hH_unconstr, -, hend, hkill, hforg, hwrite, hΓ,
    hvalid⟩ := hstep
  subst hH hΓ
  let Hset := γss.flatten.toFinset
  -- Step 1: collapse eliminated lifetimes equal to any `g ∈ Hset`
  obtain ⟨Γ_rt₁, Ω₁, hr_c, hinv₁, hbc₁, hcons₁, hfrz₁, hfep₁, hiso₁, hv₁, hft₁, hk_c, hP3_c,
      hN_c, hR_c, hSy_c, hno_eq⟩ :=
    preFold_collapse_elim_loop_framed hlive hfrzH hH_unconstr hD _ Γ_rt E rfl hi hcons hiso
      (env_validLifetimes_of_withSymbols hvalid_bc) hv hf₀
  refine PreparedReorgFrameResult.prefix hr_c hfrz₁ hfep₁ hft₁ hk_c hP3_c hN_c hR_c hSy_c ?_
  have houter₁ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₁.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
    outer_validBC_of_frameTransportOn hft₁ houter
  have hν₁ : Ω₁.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hbc₁]
  have hvalid_bc₁ : BC.Env.ValidLifetimes Γ_bc (Ω₁.toBCWithSymbolicIds ν) := hν₁.symm ▸ hvalid_bc
  -- Step 2: kill `P(Hset)` on `Γ_rt₁`
  let P := (Γ_rt₁.live \ Γ_bc.live).filter
    (fun e => ∃ g ∈ Hset, BC.LftLe Γ_rt₁ (some e) (some g))
  obtain ⟨hno_P, hcons₂, hnoIn_H, hU_iso, -⟩ :=
    hcons₁.preFold_kill hlive hfrzH hH_unconstr hno_eq
  let Γ_rt₂ := Γ_rt₁.kill P
  have hfrz₂ : Γ_rt₂.frozen = Γ_rt₁.frozen := hno_P.killSet_frozen
  have hfep₂ : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₁ Γ_bc Γ_rt₂ :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
  have hiso₂_pre : Env.UpIsolated Γ_bc Γ_rt₂ Ω₁ :=
    hiso₁.preFold_kill hcons₁ hlive hfrzH hH_unconstr hno_eq
  have hw₁ : Env.WellFormedAndLive D Δ Γ_rt₁ Ω₁ := by
    simpa [Env.consAnonList] using hinv₁.core.wellFormedAndLive
  have hall_P_ν : BC.Env.Endable D Δ.toBC Γ_rt₂ (Ω₁.toBCWithSymbolicIds ν) :=
    hcons₂.endable_env_forward hD
      (fun q hq =>
        ⟨bindings_toBCWithSymbolicIds_wellFormed hw₁ ν q hq,
         bindings_toBCWithSymbolicIds_closed hw₁ ν q hq⟩)
      (hν₁.symm ▸ hend hHe) (env_lifetimes_avoid_diff_of_valid hvalid_bc₁)
  have hall_P : BC.Env.Endable D Δ.toBC Γ_rt₂ Ω₁.toBC :=
    Env.endable_toBC_of_withSymbols hν hD
      (fun q hq => ((hw₁.bindingsWf q hq).weak hD).toBCWF) hall_P_ν
  have hend_P : BC.Env.EndLifetimes D Γ_rt₂ Ω₁.toBC Ω₁.toBC :=
    bcEnv_endLifetimes_refl_of_valid hD
      (fun q hq => BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨bindings_toBC_closed hw₁ q hq, bindings_toBC_wellFormed hw₁ q hq⟩)
      (hcons₂.validLifetimes_env (env_validLifetimes_of_withSymbols hvalid_bc₁))
  obtain ⟨Ω₂, hr_p, hinv₂, hbc₂, hv₂, hft₂, hk_p, hN_p, hH_p, hRG_p, hSy_p, hup₂, hanc₂⟩ :=
    reorganization_endLifetimes_frameTransport (hfrz₁.symm ▸ hf₀) hinv₁ hno_P
      hiso₂_pre.hup_live hall_P hend_P hv₁
  change Reorg D Δ Γ_rt₁ Ω₁ Γ_rt₂ Ω₂ at hr_p
  change Env.SimInvariant D Δ Γ_rt₂ [] Ω₂ at hinv₂
  have hR_p : Env.RCarryB_m342 D Δ Γ_rt₁.frozen Γ_rt₁ Ω₁ Γ_rt₂ Ω₂ := fun L hL =>
    (hRG_p L hL).toR_m342 hinv₂ hH_p fun a ha =>
      Γ_rt₂.frozenLive (by rw [hfrz₂]; exact hL ha)
  have houter₂ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₂.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live :=
    outer_validBC_of_frameTransportOn (hft₂.toOn Γ_rt₁.frozen) houter₁
  have hiso₂ : Env.UpIsolated Γ_bc Γ_rt₂ Ω₂ :=
    hiso₂_pre.of_anchors_hidden hup₂ (fun _ h => (hH_p _).mp h) hanc₂
  have hν₂ : Ω₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hbc₂, hbc₁]
  have hvalid_bc₂ : BC.Env.ValidLifetimes Γ_bc (Ω₂.toBCWithSymbolicIds ν) := hν₂.symm ▸ hvalid_bc
  -- Step 3: sanitize BC's fold steps at `Γ_bc` and forward to `Γ_rt₂`
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation Ω₂ hν S
  have hη_eq : Ω₂.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν := hinput.trans hν₂
  have hw₂ : Env.WellFormedAndLive D Δ Γ_rt₂ Ω₂ := by
    simpa [Env.consAnonList] using hinv₂.core.wellFormedAndLive
  have hacc_rt₂ : BC.Env.PlaceProj Γ_rt₂ (Ω₂.toBCWithSymbolicIds η) p .mut
      (.mutBorrow (some β) τ_p τ_c) π_r := by
    rw [hη_eq]
    exact (hcons₂.placeProj_env_forward hacc (env_lifetimes_avoid_diff_of_valid hvalid_bc)
      (fun _ hc => by cases hc)).1
  have hwa : (BC.Ty.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
    ⟨access_toBCWithSymbolicIds_closed η hw₂ hacc_rt₂,
     access_toBCWithSymbolicIds_wellFormed η hw₂ hacc_rt₂⟩
  obtain ⟨-, hwp, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
  have hvmb_bc := BC.Ty.ValidLifetimes_mutBorrow.mp
    (bcEnvRead_validLifetimes (envAccess_read hacc) hvalid_bc)
  have hβ_bc : β ∈ Γ_bc.live := BC.LftValid_some.mp (BC.LftValidV_ofOpt.mp hvmb_bc.1)
  have hvp_bc : τ_p.ValidLifetimes Γ_bc := hvmb_bc.2.1
  have hvc_bc : τ_c.ValidLifetimes Γ_bc := hvmb_bc.2.2
  have hdead_bc : ∀ a, BC.LftDead Γ_bc a → BC.LftDead (Γ_bc.killOpt (some β)) a :=
    fun a ha => ha.kill_mono (some β)
  obtain ⟨hW, hυC, hsteps_bc⟩ := forget_steps_endDead (Γ := Γ_bc) hD hdead_bc hlenPi hlenγ
    hlenτ hlenυ hlenυ' hsteps (by rw [h0]; exact hwc)
  have hlenτ' : (τs.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n + 1 := by simp [hlenτ]
  have hlenυ₁ : (υs.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n := by simp [hlenυ]
  have hlenυ₂ : (υs'.map (BC.Ty.endDeadLifetimes Γ_bc)).length = n := by simp [hlenυ']
  have h0' : (τs.map (BC.Ty.endDeadLifetimes Γ_bc))[0]'(by omega) = τ_c := by
    simp only [List.getElem_map, h0]
    exact endDead_self_of_valid hvc_bc
  have hfolds_rt₂ : ∀ k (hk : k < (υs'.map (BC.Ty.endDeadLifetimes Γ_bc)).length),
      (υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k].ValidLifetimes Γ_rt₂ := fun k hk => by
    simp only [List.getElem_map]
    exact hcons₂.validLifetimes_ty (BC.Ty.allValid_endDeadLifetimes (hυC k (by omega)) Γ_bc)
  obtain ⟨hle_k, hZ_nbc⟩ := leExcept_killOpt hcons₂ β
  have hZ_nk : ∀ z ∈ (Γ_rt₂.killOpt (some β)).live \ (Γ_bc.killOpt (some β)).live,
      z ∉ (Γ_bc.killOpt (some β)).live := fun z hz => (Finset.mem_sdiff.mp hz).2
  have hsteps_rt₂ : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega))
        Pis[k] ∧
      BC.Ty.Read ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega)) Pis[k]
        ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega)) ∧
      BC.Fold D Δ.toBC (Γ_rt₂.killOpt (some β)) γss[k]
        ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega))
        ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega)) ∧
      BC.Ty.Write ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenτ]; omega)) Pis[k]
        ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega))
        ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[k + 1]'(by simp [hlenτ]; omega)) := by
    intro k hk
    obtain ⟨hfp, hrd, hfld, hwr⟩ := hsteps_bc k hk
    have hτk_wf : (τs[k]'(by omega)).WellFormedV D Δ.toBC := hW k (by omega)
    have hυk_wf : (υs[k]'(by omega)).WellFormedV D Δ.toBC :=
      read_wellFormed (hsteps k hk).2.1 hτk_wf
    have hυk'_cl : (υs'[k]'(by omega)).Closed := hυC k hk
    have hυk_ed_wf : ((υs.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ]; omega)).WellFormed
        D Δ.toBC := by
      simp only [List.getElem_map]
      have hle_ed := (BC.SubtypeM.endDeadLifetimes (D := D) (Δ := Δ.toBC) (Γ := Γ_bc)
        (Ξ := Γ_bc) (fun _ h => h) (υs[k]'(by omega)) hυk_wf.1 hυk_wf.2 ∅ .regular).2
      have hcl' := (hle_ed.closed_iff hD).mpr hυk_wf.1
      exact BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨hcl', (hle_ed.wellFormedL_iff hD hcl').mpr hυk_wf.2⟩
    have hυk'_ed_wf : ((υs'.map (BC.Ty.endDeadLifetimes Γ_bc))[k]'(by simp [hlenυ']; omega)).WellFormed
        D Δ.toBC := by
      have hcomp := fold_compat hD hfld hυk_ed_wf.toL hυk_ed_wf.closed
      exact BC.Ty.WellFormed.iff_closed_L.mpr
        ⟨(BC.Compat.closed_iff hD hcomp).mpr hυk_ed_wf.closed,
         (BC.Compat.wellFormedL_iff hD hcomp).mpr hυk_ed_wf.toL⟩
    have hγk_bc : ∀ g ∈ γss[k], g ∈ Γ_bc.live := fun g hg =>
      hlive (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨γss[k], List.getElem_mem _, hg⟩))
    refine ⟨hfp, hrd, bcFold_leExcept hD hle_k hZ_nk hfld hυk_ed_wf hυk'_ed_wf
      (fun z hz hm => by
        simp only [List.getElem_map] at hm
        exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
          (BC.Ty.allValid_endDeadLifetimes hυk_wf.1 Γ_bc) z hm))
      (fun z hz hm => by
        simp only [List.getElem_map] at hm
        exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
          (BC.Ty.allValid_endDeadLifetimes hυk'_cl Γ_bc) z hm))
      (fun z hz hgm => hZ_nbc z hz (hγk_bc z hgm)), hwr⟩
  have hkill_bc : BC.Subtype D Δ.toBC (Γ_bc.killOpt (some β)) ∅
      ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)) τ_p := by
    simp only [List.getElem_map]
    have hn_wf := hW n (by omega)
    exact .trans (BC.SubtypeM.endDeadLifetimes hdead_bc _ hn_wf.1 hn_wf.2 ∅ .regular).2 hkill
  have hτn_ed_wf : ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)).WellFormed D Δ.toBC := by
    simp only [List.getElem_map]
    have hn_wf := hW n (by omega)
    have hle_ed := (BC.SubtypeM.endDeadLifetimes (D := D) (Δ := Δ.toBC) (Γ := Γ_bc)
      (Ξ := Γ_bc) (fun _ h => h) (τs[n]'(by omega)) hn_wf.1 hn_wf.2 ∅ .regular).2
    have hcl' := (hle_ed.closed_iff hD).mpr hn_wf.1
    exact BC.Ty.WellFormed.iff_closed_L.mpr
      ⟨hcl', (hle_ed.wellFormedL_iff hD hcl').mpr hn_wf.2⟩
  have hkill_rt₂ : BC.Subtype D Δ.toBC (Γ_rt₂.killOpt (some β)) ∅
      ((τs.map (BC.Ty.endDeadLifetimes Γ_bc))[n]'(by omega)) τ_p :=
    BC.subtype_leExcept_lifetimes hD hτn_ed_wf.toL hτn_ed_wf.closed hwp.2 hwp.1 hkill_bc
      hle_k hZ_nk
      (fun z hz hm => by
        simp only [List.getElem_map] at hm
        exact hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp
          (BC.Ty.allValid_endDeadLifetimes (hW n (by omega)).1 Γ_bc) z hm))
      (fun z hz hm => hZ_nbc z hz (BC.Ty.allValidLifetimes_iff_lifetimes.mp hvp_bc z hm))
      (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
  let C_β := Hset.image fun γ => (⟨β, γ⟩ : BC.LftConstraint)
  have hC_β_bc : ∀ c ∈ C_β, c.shorter ∈ Γ_bc.live ∧ c.longer ∈ Γ_bc.live := fun c hc => by
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨hβ_bc, hlive hγ⟩
  have hC_β_rt₂ : ∀ c ∈ C_β, c.shorter ∈ Γ_rt₂.live ∧ c.longer ∈ Γ_rt₂.live := fun c hc =>
    ⟨hcons₂.live_sub (hC_β_bc c hc).1, hcons₂.live_sub (hC_β_bc c hc).2⟩
  have hcons_Cβ := conservativeExt_extendConstraints_bc_live hcons₂ hC_β_bc
  have hforg_rt₂ : BC.Forgettable D Δ.toBC (Γ_rt₂.extendConstraints C_β) ∅ true τ_c :=
    hcons_Cβ.forgettable_forward hD hwc.2 hwc.1 hforg
      (fun z hz hm => by
        rw [BC.LftCtx.extendConstraints_live hC_β_rt₂,
          BC.LftCtx.extendConstraints_live hC_β_bc] at hz
        exact (Finset.mem_sdiff.mp hz).2
          (BC.Ty.allValidLifetimes_iff_lifetimes.mp hvc_bc z hm))
      (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
  -- Step 4: Policy P's pins (`fold_hide_pinsA`), then `reorganization_forget_hide_core_write`,
  -- then `runtime_subtype_framed_pullback`
  have hfrz_H_rt₂ : Hset ∩ Γ_rt₂.frozen = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨hgH, hgf⟩ := Finset.mem_inter.mp hg
    have hgbc : g ∈ Γ_bc.frozen := by
      rw [hcons₂.frozen_eq]; exact Finset.mem_inter.mpr ⟨hgf, hlive hgH⟩
    exact Finset.notMem_empty g (hfrzH ▸ Finset.mem_inter.mpr ⟨hgH, hgbc⟩)
  have hh : HideCtx Γ_rt₂ γss.flatten := ⟨hlive.trans hcons₂.live_sub, hfrz_H_rt₂, hnoIn_H⟩
  have hinvB := hinv₂.equiv hh.le_base hh.base_le
  have hend_rt₂ : BC.Env.Endable D Δ.toBC Γ_rt₂ (Ω₂.toBCWithSymbolicIds η) := by
    rw [hη_eq, ← hν₁]; exact hall_P_ν
  obtain ⟨Ω₃, hr_pins, hinv₃, hto₃, hpA₃, hhid₃, hanc₃, hfr₃, hout₃⟩ :=
    fold_hide_pinsA η.injective hh hinvB hend_rt₂ (· ∈ γss.flatten)
  have hdvp₃ : Env.DeadVisiblePinned γss.flatten Ω₃ := fun π ℓ α₀ τ_p_0 τ_p v_c h₁ h₂ h₃ =>
    hpA₃ π ℓ α₀ τ_p_0 τ_p v_c h₁ h₂ h₃
  have hη₃ : Ω₃.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν := by
    simp only [Env.toBCWithSymbolicIds, hto₃]; exact hη_eq
  have hiso₃_base : Env.UpIsolated Γ_bc Γ_rt₂ Ω₃ :=
    hiso₂.of_anchors_hidden hfr₃.upConstraints_eq (fun _ h => hhid₃ ▸ h)
      (fun _ h => (hanc₃ _).mp h)
  have houter₃ : ∀ x v, (BC.Binder.named x, v) ∈ Ω₃.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
    rw [hout₃]; exact houter₂
  have hU_vis₃ : ∀ c ∈ HideCtx.upOut Γ_rt₂ γss.flatten, ∀ α,
      BC.LftLe (hideBase Γ_rt₂ γss.flatten) (some c.longer) (some α) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω₃.bindings → α ∉ v.toBC.lifetimes := by
    intro c hc α hle x v hm hα
    obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hc
    have hα_bc : α ∈ Γ_bc.live :=
      named_validBC_of_outer (hto₃.symm ▸ env_validLifetimes_of_withSymbols hvalid_bc₂) houter₃
        x v hm α hα
    exact (hU_iso c hcm hcs hne).2 α hα_bc (hh.base_le.2.2 c.longer α hle)
  have hno_H : BC.NoOutliveFrozen Γ_bc Hset :=
    noOutliveFrozen_of_unconstrained hfrzH hH_unconstr
  have hH_filt : Hset.filter (· ∈ Γ_bc.live) = Hset :=
    Finset.filter_true_of_mem fun x hx => hlive hx
  have hcons_k : BC.LftCtx.ConservativeExt (Γ_bc.kill Hset) (Γ_rt₂.kill Hset) := by
    have hk := hcons₂.kill hno_H
    rwa [hH_filt] at hk
  have hfep_k : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₂ (Γ_bc.kill Hset) (Γ_rt₂.kill Hset) := by
    have hk := BC.LftCtx.ConservativeExt.frozenElimPreserved_kill hcons₂ hno_H
    rwa [hH_filt] at hk
  obtain ⟨Ω_f, hr_f, hinv_f, hsub_f, ⟨-, -, -, -, -, -, -, hvf_f⟩, hout_f, hanc_f, hhid_f,
      hsubA_f, hup_f⟩ :=
    reorganization_forget_hide_core_write η hh hinv₃ hdvp₃ (by rw [hη₃]; exact hη_eq ▸ hacc_rt₂)
      hlenPi hlenγ hlenτ' hlenυ₁ hlenυ₂ h0' hsteps_rt₂ hfolds_rt₂ hnd hβ hkill_rt₂ hforg_rt₂
      (hη₃.symm ▸ hwrite) (hcons_k.validLifetimes_env hvalid)
      (hiso₃_base.hupγ hlive) hU_vis₃
  let U := HideCtx.upOut Γ_rt₂ γss.flatten
  let C_f := U.image fun c => (⟨β, c.longer⟩ : BC.LftConstraint)
  let Γ_f := (Γ_rt₂.kill Hset).extendConstraints C_f
  have hCf_live : ∀ c ∈ C_f, c.shorter ∈ (Γ_rt₂.kill Hset).live ∧
      c.longer ∈ (Γ_rt₂.kill Hset).live := by
    intro c hc
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨hh.mem_kill_live.mpr ⟨hcons₂.live_sub hβ_bc, fun hm => hβ (List.mem_toFinset.mpr hm)⟩,
      (hh.upOut_valid d hdU).2⟩
  have hCf_iso : ∀ c ∈ C_f, ∀ y ∈ (Γ_bc.kill Hset).live,
      ¬ BC.LftLe (Γ_rt₂.kill Hset) (some c.longer) (some y) := by
    intro c hc y hy hle
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hdU
    exact (hU_iso d hcm hcs hne).2 y (Finset.mem_filter.mp hy).1
      (BC.LftLe.killSet_live_inv hle (hh.upOut_valid d hdU).2)
  have hext_f := hcons_k.extendConstraints_isolated hCf_live hCf_iso
  have hcons_f : BC.LftCtx.ConservativeExt (Γ_bc.kill Hset) Γ_f := hext_f.2.2.1
  have hfrz_f : Γ_f.frozen = Γ_rt₂.frozen := hext_f.2.1.trans hh.kill_frozen
  have hfep_ext : BC.LftCtx.FrozenElimPreserved (Γ_bc.kill Hset) (Γ_rt₂.kill Hset)
      (Γ_bc.kill Hset) Γ_f :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_extendConstraints_isolated hCf_live hCf_iso
  have hdiff_k : Γ_rt₂.frozen \ Γ_bc.live ⊆ (Γ_rt₂.kill Hset).frozen \ (Γ_bc.kill Hset).live := by
    intro a ha
    obtain ⟨haf, hanl⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨hh.kill_frozen.symm ▸ haf, fun hm => hanl (Finset.mem_filter.mp hm).1⟩
  have hfep_f : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₂ (Γ_bc.kill Hset) Γ_f :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep_k hfep_ext
      (by rw [hno_H.killSet_frozen]) hdiff_k
  have hiso_f : Env.UpIsolated (Γ_bc.kill Hset) Γ_f Ω_f := by
    have hup₃_base : Env.UpWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
      simpa only [Env.consAnonList_nil] using hinv₃.upWf
    have hup₃ : Env.UpWf Γ_rt₂ Ω₃ := hup₃_base.of_equiv hh.base_le hh.le_base
    have hhw₃ : Env.HiddenWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
      simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
    have hX₃ : ∀ x ∈ Ω₃.hidden, x ∉ Γ_rt₂.live := fun x hx hl =>
      hhw₃.not_live x hx (hh.base_live.mpr hl)
    have h := hiso₃_base.forgetMutBorrow hcons₂ hup₃ hX₃ hlive hfrzH hH_unconstr
      (hcons₂.live_sub hβ_bc) hβ hnoIn_H (fun c hc hcs hne => (hU_iso c hc hcs hne).2)
      (fun x => by rw [hhid_f]; simp [List.mem_toFinset])
      (fun q hq => (hsubA_f q hq).imp_right fun ⟨h1, h2⟩ => ⟨h1, List.mem_toFinset.mpr h2⟩)
    exact h.of_anchors_hidden hup_f (fun _ hx => hx) (fun _ hp => hp)
  have hall_sub_bc : BC.Env.ValidLifetimes (Γ_bc.kill Hset) (E_r.substSymbolicIds η.symm) := by
    intro x τ hq
    obtain ⟨q', hq', hqe⟩ := List.mem_map.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm _ q'.2).mpr (hvalid q'.1 q'.2 hq')
  have hv₃ : ∀ b ∈ Ω₃.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    hfr₃.1 Γ₀ hv₂
  have hv_f : ∀ b ∈ Ω_f.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    hvf_f Γ₀ hv₃
  obtain ⟨Γ_sub, Ω_sub, ν_sub, hr_sub, hinv_sub, hcons_sub, hfrz_sub, hfep_sub, hiso_sub,
      hval_sub, hν_sub, hagree_sub, hres_sub, hv_sub, hft_sub, hk_sub, hN_sub, hR_sub, hSy_sub⟩ :=
    runtime_subtype_framed_pullback (Γ₀ := Γ₀) S η hagree hinv_f hcons_f hiso_f hv_f hsub_f
      hall_sub_bc
  rw [hfrz_f] at hft_sub hk_sub hN_sub hR_sub hSy_sub
  have hup_p3 : ∀ c ∈ Ω₂.upConstraints, c.shorter ∈ Ω₂.hidden → c.longer ∈ (hideBase Γ_rt₂ γss.flatten).live →
      c.longer ∉ Ω₂.hidden →
      BC.LftLe (Env.hctx (hideBase Γ_rt₂ γss.flatten).thaw Ω₃) (some c.shorter) (some c.longer) := by
    have hup₃_wf : Env.UpWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
      simpa only [Env.consAnonList_nil] using hinv₃.upWf
    intro c hc _ hcl hcnh
    exact Env.lftLe_hctx_of_mem_up (hfr₃.upConstraints_eq.symm ▸ hc)
      (List.mem_toFinset.mp (hup₃_wf.1 c (hfr₃.upConstraints_eq.symm ▸ hc)).1) hcl
      (fun hm => hcnh (hhid₃ ▸ hm))
  have hNR₂ : Env.NCarryR_m262B D Γ_rt₂.frozen Ω₂ Ω_f := by
    have hfzB : Γ_rt₂.frozen ⊆ (hideBase Γ_rt₂ γss.flatten).frozen := by rw [hh.base_frozen]
    refine (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout₃) hanc₃).trans
      (Env.NCarryR_m262B.of_step_m262B (G := Hset) hfzB
        (by simpa only [Env.consAnonList_nil] using hinv₃.outerUnexposed)
        (by simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf)
        (fun _ _ h => h.of_outFrames_eq hout_f)
        (fun q hq => (hsubA_f q hq).imp_right fun ⟨_, h2⟩ => List.mem_toFinset.mpr h2) fun γ hγ => ?_)
    have hγ' := List.mem_toFinset.mp hγ
    have hl : γ ∈ (hideBase Γ_rt₂ γss.flatten).live := hh.base_live.mpr (hh.live hγ)
    refine ⟨hl, fun hf => ?_, fun hhd => ?_⟩
    · rw [hh.base_frozen] at hf
      exact Finset.notMem_empty γ (hh.notFrozen ▸ Finset.mem_inter.mpr ⟨hγ, hf⟩)
    · have hhw₃ : Env.HiddenWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
        simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
      exact hhw₃.not_live γ hhd hl
  have hle_f : BC.Ctx.Le (Env.hctx (hideBase Γ_rt₂ γss.flatten).thaw Ω₃) (Env.hctx Γ_f.thaw Ω_f) := by
    have hhw₃ : Env.HiddenWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
      simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
    have hle_kill : BC.Ctx.Le (Env.hctx (hideBase Γ_rt₂ γss.flatten).thaw Ω₃)
        (Env.hctx (Γ_rt₂.kill Hset).thaw Ω_f) := by
      refine ⟨fun c hc => ?_, fun x hx => .dead rfl fun hl => hx ?_⟩
      · rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hp, hsh⟩ | ⟨hcu, hsh, hlg, hnh⟩
        · obtain ⟨hcΓ, hlg_nγ⟩ := hh.mem_base_constraints.mp hc
          by_cases hcs : c.shorter ∈ γss.flatten
          · have hcU : c ∈ HideCtx.upOut Γ_rt₂ γss.flatten :=
              Finset.mem_filter.mpr ⟨hcΓ, List.mem_toFinset.mpr hcs, fun he => hlg_nγ (he ▸ hcs)⟩
            have hcl_k : c.longer ∈ (Γ_rt₂.kill Hset).live :=
              hh.mem_kill_live.mpr ⟨(Γ_rt₂.liveValid c hcΓ).2, hlg_nγ⟩
            exact Env.lftLe_hctx_of_mem_up (hup_f.symm ▸ Finset.mem_union_right _ hcU)
              ((hhid_f c.shorter).mpr (.inr hcs)) hcl_k (fun hm => by
                rcases (hhid_f c.longer).mp hm with h1 | h2
                · exact hhw₃.not_live c.longer h1 (hh.base_live.mpr (Γ_rt₂.liveValid c hcΓ).2)
                · exact hlg_nγ h2)
          · exact .assum (Env.mem_hctx_constraints.mpr (.inl
              (hh.mem_kill_constraints.mpr ⟨hcΓ, hcs, hlg_nγ⟩)))
        · refine .assum (Env.mem_hctx_constraints.mpr (.inr (.inl ⟨hanc_f _ hp, ?_⟩)))
          rcases hsh with h1 | h2
          · by_cases hγ : c.shorter ∈ γss.flatten
            · exact .inr ((hhid_f c.shorter).mpr (.inr hγ))
            · exact .inl (hh.mem_kill_live.mpr ⟨hh.base_live.mp h1, hγ⟩)
          · exact .inr ((hhid_f c.shorter).mpr (.inl h2))
        · have hcl_k : c.longer ∈ (Γ_rt₂.kill Hset).live :=
            hh.mem_kill_live.mpr ⟨hh.base_live.mp hlg, fun hγm =>
              hiso₃_base.hupγ hlive c hcu (List.mem_toFinset.mpr hγm)⟩
          exact Env.lftLe_hctx_of_mem_up (hup_f.symm ▸ Finset.mem_union_left _ hcu)
            ((hhid_f c.shorter).mpr (.inl hsh)) hcl_k (fun hm => by
              rcases (hhid_f c.longer).mp hm with h1 | h2
              · exact hnh h1
              · exact hiso₃_base.hupγ hlive c hcu (List.mem_toFinset.mpr h2))
      · rcases (Env.hctx_live_mem_iff _ _ x).mp hl with hl | hh'
        · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inl (hh.base_live.mpr (hh.mem_kill_live.mp hl).1))
        · rcases (hhid_f x).mp hh' with h3 | hγ
          · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inr h3)
          · exact (Env.hctx_live_mem_iff _ _ x).mpr (.inl (hh.base_live.mpr
              (hh.live (List.mem_toFinset.mpr hγ))))
    have hsubC_f : (Γ_rt₂.kill Hset).constraints ⊆ Γ_f.constraints := fun c hc =>
      (BC.LftCtx.mem_extendConstraints hCf_live).mpr (.inl hc)
    have hnl_f : ∀ x ∈ Ω_f.hidden, x ∉ (Γ_rt₂.kill Hset).live := by
      intro x hx hl
      exact (show Env.HiddenWf Γ_f Ω_f by simpa only [Env.consAnonList_nil] using hinv_f.hiddenWf).not_live
        x hx (hext_f.1.symm ▸ hl)
    have hle_ext : BC.Ctx.Le (Γ_rt₂.kill Hset).thaw Γ_f.thaw :=
      ⟨fun c hc => .assum (hsubC_f hc), fun x hx => .dead rfl (hext_f.1.symm ▸ hx)⟩
    exact hle_kill.trans (Env.hctx_le_mono hle_ext hnl_f
      (fun x hx hl => hnl_f x hx (hext_f.1 ▸ hl)) (fun _ _ hl => hext_f.1.symm ▸ hl))
  have hX₂ : ∀ x ∈ Ω₂.hidden, x ∉ (hideBase Γ_rt₂ γss.flatten).live := by
    simpa only [Env.consAnonList_nil] using hinvB.hiddenWf.not_live
  have heq : DirectReorg D Δ Γ_rt₂ Ω₂ (hideBase Γ_rt₂ γss.flatten) Ω₂ :=
    .equiv hh.le_base hh.base_le rfl
  have hnl₂ : ∀ x ∈ Ω₂.hidden, x ∉ Γ_rt₂.live := by
    simpa only [Env.consAnonList_nil] using hinv₂.hiddenWf.not_live
  have hle₂ : BC.Ctx.Le (Env.hctx Γ_rt₂.thaw Ω₂) (Env.hctx (hideBase Γ_rt₂ γss.flatten).thaw Ω₂) :=
    Env.hctx_le_mono (BC.Ctx.Le.thaw (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le)) hnl₂ hX₂
      (fun _ _ hl => hh.base_live.mpr hl)
  have hhw₃ : Env.HiddenWf (hideBase Γ_rt₂ γss.flatten) Ω₃ := by
    simpa only [Env.consAnonList_nil] using hinv₃.hiddenWf
  have hRF : ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ_rt₂ Ω₂ Γ_f Ω_f := fun L =>
    ((Env.RCarryF_m297A.of_outFrames rfl (fun _ h => h) (fun _ h => h) hle₂).trans
      (Env.RCarryF_m297A.of_outFrames hout₃ (fun q hq => (hanc₃ q).mp hq)
        (fun a ha => by rwa [hhid₃] at ha)
        (Env.hctx_le_of_anchors (fun a ha => by rwa [hhid₃] at ha)
          (fun q hq => (hanc₃ q).mpr hq) hup_p3))).trans
      (Env.RCarryF_m297A.of_hide_m297A hinv₃ hout_f (G := Hset)
        (fun γ hγ => hh.base_live.mpr (hh.live hγ))
        (fun γ hγ hf => by
          rw [hh.base_frozen] at hf
          exact Finset.notMem_empty γ (hh.notFrozen ▸ Finset.mem_inter.mpr ⟨hγ, hf⟩))
        (fun γ hγ hhd => hhw₃.not_live γ hhd (hh.base_live.mpr (hh.live hγ)))
        (fun q hq => (hsubA_f q hq).imp_right fun ⟨_, h2⟩ => List.mem_toFinset.mpr h2) hle_f)
  have hk_step : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ_rt₂.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUnexposed D L Φ Ω₂ →
      Env.KillCarry D Δ L Φ Γ_rt₂ Ω₂ Γ_sub Ω_sub ∧ Env.TrackedUnexposed D L Φ Ω_sub :=
    fun L hL hΦ hP3 => by
      obtain ⟨hk_sub', hP3'⟩ := hk_sub L hL hΦ ((hP3.of_outFrames_eq hout₃).of_outFrames_eq hout_f)
      refine ⟨(((Env.KillCarry.of_lftCtxLe hinv₂ hh.le_base hX₂).trans
        (Env.KillCarry.of_outFrames_eq hout₃ (fun a ha => by rwa [hhid₃] at ha)
          (fun q hq => (hanc₃ q).mpr hq) hup_p3)).trans
        (Env.KillCarry.of_outFrames_ctx hout_f hle_f hanc_f
          fun π ℓ α₀ τ_p_0 τ_p w hd hr hex hh' hn => ?_)).trans hk_sub', hP3'⟩
      have hnf : α₀ ∉ (hideBase Γ_rt₂ γss.flatten).frozen := fun hf => by
        rw [hh.base_frozen, ← hfrz_f] at hf
        exact hinv_f.hiddenWf.not_live α₀ (by simpa only [Env.consAnonList_nil] using hh')
          (Γ_f.frozenLive hf)
      have h := hinv₃.fksDead_of (held := []) (by simpa only [Env.consAnonList_nil] using hr)
        (.inr ⟨by simpa only [Env.consAnonList_nil] using Env.outsideCurFrame_of_depth hd,
          fun hm => (Finset.mem_union.mp hm).elim hnf fun hm' =>
            hn (by simpa only [Env.consAnonList_nil, List.mem_toFinset] using hm')⟩)
        (by simpa only [Env.consAnonList_nil] using hex) (Nat.zero_le _)
      simp only [Env.consAnonList_nil] at h
      exact HasType.mono (Env.hctx_le_thaw _ _) h
  have hN_step : Env.NCarryR_m262B D Γ_rt₂.frozen Ω₂ Ω_sub := hNR₂.trans hN_sub
  have hR_step : Env.RCarryB_m342 D Δ Γ_rt₂.frozen Γ_rt₂ Ω₂ Γ_sub Ω_sub := fun L hL =>
    ((hRF L).toR).trans (hNR₂.mono hL) (hR_sub L hL)
  have hSy_step : Env.SynCarry_m372B Γ_rt₂.frozen Ω₂ Ω_sub :=
    (((Env.SynStep_m372B.of_outFramesAnc_m372B hout₃ fun q hq => (hanc₃ q).mpr hq).trans
      (Env.SynStep_m372B.of_outFramesAnc_m372B hout_f hanc_f)).toCarry _).trans hSy_sub
  have hft_step : FrameTransportOn Γ_rt₂.frozen Ω₂.outFrames Ω_sub.outFrames := by
    rw [← hout₃, ← hout_f]; exact hft_sub
  rw [hfrz₂] at hft_step hk_step hN_step hR_step hSy_step
  have hfep_all : BC.LftCtx.FrozenElimPreserved Γ_bc Γ_rt₁ (Γ_bc.kill Hset) Γ_sub :=
    BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep₂
      (BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep_f hfep_sub
        (by rw [hno_H.killSet_frozen]) (by
          rw [hfrz_f]
          exact Finset.sdiff_subset_sdiff subset_rfl
            (fun x hx => (Finset.mem_filter.mp hx).1)))
      subset_rfl (by rw [hfrz₂])
  refine ⟨Γ_sub, Ω_sub, ν_sub,
    hr_p.trans (Reorg.head heq (hr_pins.trans (hr_f.trans hr_sub))),
    hinv_sub, hcons_sub, (hfrz_sub.trans hfrz_f).trans hfrz₂, hfep_all, hiso_sub, hval_sub,
    hν_sub, hagree_sub, hres_sub, hv_sub,
    (hft₂.toOn Γ_rt₁.frozen).trans hft_step,
    fun L hL hΦ hP3 => ?_,
    hN_p.trans hN_step,
    hR_p.trans_m342 hN_p hR_step,
    hSy_p.trans hSy_step⟩
  obtain ⟨hk_p', hP3_p'⟩ := hk_p L hL hΦ hP3
  obtain ⟨hk_s', hP3_s'⟩ := hk_step L hL hΦ hP3_p'
  exact ⟨hk_p'.trans hk_s', hP3_s'⟩

/-- Across any callee transition `Ξ ↦ Ξ'`, caller-eliminated frozen lifetimes of `Γ_rt`
    (`Γ_rt.frozen \ (liftContext Γ_bc Ξ σ.applyLft).live`) stay absent from
    `(liftContext Γ_bc Ξ' σ.applyLft).live`, because `SubstFresh` maps off-signature lifetimes
    away from `Γ_l.live`. -/
theorem frozen_sdiff_liftContext_subset {Γ_bc Γ_l Γ_rt Γ'_rt Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty} {saved : Env}
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hfrz : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hfrz_sub : Γ_rt.frozen ⊆ Γ'_rt.frozen) :
    Γ_rt.frozen \ (liftContext Γ_bc Ξ σ.applyLft).live ⊆
      Γ'_rt.frozen \ (liftContext Γ_bc Ξ' σ.applyLft).live := by
  intro x hx
  obtain ⟨hxf, hxnl⟩ := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨hfrz_sub hxf, fun hm => ?_⟩
  have hx_l : x ∈ Γ_l.live := by
    rw [hfrz] at hxf
    rcases Finset.mem_union.mp hxf with h1 | h2
    · exact h1
    · exact absurd ((liftContext Γ_bc Ξ σ.applyLft).frozenLive h2) hxnl
  rcases (liftContext_live Γ_bc Ξ' σ.applyLft x).mp hm with hbc | ⟨β, -, rfl⟩
  · exact hxnl ((liftContext_live Γ_bc Ξ σ.applyLft x).mpr (.inl hbc))
  · by_cases hβ : β ∈ f_d.lifetimes
    · exact hxnl ((liftContext_live Γ_bc Ξ σ.applyLft (σ.applyLft β)).mpr
        (.inr ⟨β, Ξ.frozenLive (hsig β hβ), rfl⟩))
    · exact (hfresh.2 β hβ).1 hx_l

theorem callee_runtime_direct
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ_bc Γ_l Γ_rt Ξ Ξ' : BC.LftCtx}
    {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
    (hcons_caller : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ_l αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ_bc)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ_bc)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ_bc ∅ false τ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ_l.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hcons : BC.LftCtx.ConservativeExt (liftContext Γ_bc Ξ σ.applyLft) Γ_rt)
    (hfrz_rt : Γ_rt.frozen = Γ_l.live ∪ (liftContext Γ_bc Ξ σ.applyLft).frozen)
    (hiso : Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E)
    (hvalid_bc : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν))
    (houter : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live)
    (hi : Env.SimInvariant D Δ Γ_rt [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
        (liftContext Γ_bc Ξ' σ.applyLft) Ω_a' ν₀ S := by
  have hfresh_bc : SubstFresh σ.applyLft f_d Γ_bc αs τs saved :=
    ⟨hfresh.1, fun α hα => ⟨fun hm => (hfresh.2 α hα).1 (hcons_caller.live_sub hm),
      (hfresh.2 α hα).2⟩⟩
  have hm := liftContext_source_morphism hσlft hfresh_bc
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hX : ∀ x ∈ E.hidden, x ∉ Γ_rt.live := by
    simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live
  have hws := runtimeSource_wellFormed (↑η) θ hσ hwΩ
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ BC.Tys.fullLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Ty.fullLifetimes] at hx
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ.toBC := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hwa := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν
  have hf₀ : Γ₀.frozen ⊆ Γ_rt.frozen := fun α ha => by
    rw [hfrz_rt]; exact Finset.mem_union_left _ (hΓ₀ ha)
  have houter_cur : ∀ x v, (BC.Binder.named x, v) ∈ E.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ (liftContext Γ_bc Ξ σ.applyLft).live := fun x v hm a ha =>
    (liftContext_live Γ_bc Ξ σ.applyLft a).mpr (.inl (houter x v hm a ha))
  have hθavoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds := by
    intro s a hs
    have hm := himages a hs
    exact havoid s (Finset.mem_image.mpr ⟨θ s, hm, (hη _ hm).symm⟩)
  have hνavoid : ∀ s, η (θ s) ∉ S.image ν := by
    intro s hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
    exact havoid s (Finset.mem_image.mpr ⟨t, ht, (hagree t ht).symm.trans he⟩)
  have hcondition {s : SymbolicId} {p p' : BC.Place} {π π' : BC.Path}
      {τ τ' : BC.Ty} {Ω' : BC.Env} (b : Bool)
      (hg : BC.Env.PlaceProj Ξ Ω p .immut (.symbolic s (.val (.bool b))) π)
      (ha : BC.Env.PlaceProj Ξ Ω p' .mut τ π')
      (hc : BC.Compat D τ τ') (hl' : τ'.ValidLifetimes Ξ)
      (hw' : τ'.WellFormed D f_d.tyVarCtx)
      (hwrite : BC.Env.Write Ω π'
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ_bc Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
          (liftContext Γ_bc Ξ σ.applyLft) Ω_a' ν₀ S := by
    have hτw := envAccess_wellFormed hwΩ ha
    have hraw := (compat_subst_of_closed (σ := σ) hD hcl (hw'.substSymbolicIds θ).arityOk
      (hc.substSymbolicIdsRec hτw.toL hw'.toL hτw.1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed)
        θ).symm).symm
    have htw := subst_wellFormedV_of_full hσ _ (hτw.substSymbolicIds θ)
    have htw' := hσ _ (hw'.substSymbolicIds θ)
    have hc' := hraw.substSymbolicIdsRec htw.toL htw'.toL htw.1.toLCv
      (BC.Ty.ClosedIn.toLCv htw'.closed) (↑η)
    have hl'θ := (allValidLifetimes_substSymbolicIds θ Ξ τ').mpr hl'
    have hlift := callee_allValid_subst hσty hfallback hcl hl hl'θ
    have hl'' := (allValidLifetimes_substSymbolicIds η _ _).mpr hlift
    have hg' := runtimeSource_access (↑η) θ hm hg
    have ha' := runtimeSource_access (↑η) θ hm ha
    simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] at hg'
    simp only [substCapa] at ha'
    obtain ⟨guard, hga, hguard⟩ := hb.access hg'
    obtain rfl := hguard.eq_of_symbolic_right
    obtain ⟨v, haa, hτ⟩ := hb.access ha'
    have hcv := (hτ.compatV hD (envAccess_wellFormedL hwa haa)
      (htw.substSymbolicIds (↑η))).trans hc'
    have hwB := runtimeSource_write (σ := σ) (↑η) θ hwrite
    have hvalue : runtimeSourceValue η θ σ
        (if b then .ifThenElse s τ τ' else .ifThenElse s τ' τ) =
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false | true => simp [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst]
    rw [hvalue] at hwB
    have hrel : BC.Ty.LayoutEquivalent D
        (if b then .ifThenElse (η (θ s)) v (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') v)
        (if b then .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ)
          (runtimeSourceValue η θ σ τ') else
          .ifThenElse (η (θ s)) (runtimeSourceValue η θ σ τ') (runtimeSourceValue η θ σ τ)) := by
      cases b with
      | false => exact .ifThenElse rfl rfl (.refl rfl) hτ
      | true => exact .ifThenElse rfl rfl hτ (.refl rfl)
    obtain ⟨E_a, hwrite', hb'⟩ := hb.write hrel hwB
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hcons hiso hvalid_bc hv
      hga haa hcv hl'' (htw'.substSymbolicIds (↑η)) hwrite').rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
  have hsubtype {Ω' : BC.Env} (hs : BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω')
      (hvalid : BC.Env.ValidLifetimes Ξ Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ_bc Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E
          (liftContext Γ_bc Ξ σ.applyLft) Ω_a' ν₀ S := by
    have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
    have hsθ := envSubtype_renameSymbolicIds θ hD hwΩ hs
    have hsraw := envSubtype_subst hD f_d.typeVars.toFinset hm
      (type_variable_forget_support f_d) (type_variable_names_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) htypes
      (fun p hp => (hwθ p hp).toWF) hsθ
    have hsB := envSubtype_renameSymbolicIds (↑η) hD (env_wellFormed_subst hσ hwθ) hsraw
    have hvalidB : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft)
        (runtimeSourceEnv η θ σ Ω') := by
      intro x τ hp
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
      exact (allValidLifetimes_substSymbolicIds η _ _).mpr
        (callee_allValid_subst hσty hfallback hcl hl
          ((allValidLifetimes_substSymbolicIds θ _ _).mpr (hvalid t.1 t.2 ht)))
    have hsactual := hb.subtype_leftV hD (actual_source_wellFormed hi ν) hws hsB
    exact ⟨runtimeSourceEnv η θ σ Ω', .single (.subtype rfl hsactual hvalidB), .refl _,
      (runtime_subtype_framed S hi hν hcons hiso hvalid_bc hv hsactual hvalidB).rebase hagree⟩
  cases he with
  | @fold p π τ τ' γs hacc hfold hlive hfr hcon hend' hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        exact hsubtype (bcEnvSubtype_of_access_write hacc hwrite
          (bcFold_nil_subtype hfold (envAccess_wellFormed hwΩ hacc).arityOk)) hvalid
      · subst Ξ'
        have hwsub : ∀ q ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
            q.2.WellFormedV D Δ.toBC := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          exact subst_wellFormedV_of_full hσ _ ((hwΩ t ht).substSymbolicIds θ)
        have hstep := (callee_foldStep hD hσlft hσty hfallback hfresh_bc hsig hw hl heargs hf hwΩ
          hacc hfold hlive hfr hcon hend' hwrite hvalid).renameSymbols (↑η) hD hwsub
        obtain ⟨E_r, hstep', hlayE⟩ := directReorg_fold_layoutEquivalent hD hb
          (actual_source_wellFormed hi ν) hws hstep
        have hne : γs.map σ.lft ≠ [] := fun he => hγ (List.map_eq_nil_iff.mp he)
        exact ⟨E_r, .single hstep'.toDirectReorg, hlayE,
          (runtime_fold_framed S hD hi hν hcons hiso hvalid_bc houter_cur hf₀ hv hne hstep').rebase
            hagree⟩
  | @unfold p π T αs τs T_d γs ha hd hone hfreshγ hΓ hwrite =>
      subst Ξ'
      have hn : 0 < T_d.constructors.length := by omega
      have hwa := envAccess_wellFormed hwΩ ha
      have hwaθ := hwa.substSymbolicIds θ
      simp only [BC.Ty.substSymbolicIds] at hwaθ
      have hLθ := unfold_cons_rename_layout (γs := γs.map some) θ hD hd hn hwa.toL hwa.closed
      have hwL := unfold_wellFormed (γs := γs.map some) hD hd hn hwaθ
      have hwR := (unfold_wellFormed (γs := γs.map some) hD hd hn hwa).substSymbolicIds θ
      have hLσ := hLθ.subst hD σ (fun x _ => hcl x) hwL hwR
      have hlenTV : T_d.typeVars.length ≤ (τs.map (BC.Ty.substSymbolicIds θ)).length := by
        obtain ⟨⟨T_d', hd', -, hlenTV⟩, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hwaθ
        obtain rfl := hd.unique hd'
        exact le_of_eq hlenTV
      have heq : (BC.Ty.cons T 0 (τs.map (BC.Ty.substSymbolicIds θ))
            (T_d.fieldTypesExists 0 αs (τs.map (BC.Ty.substSymbolicIds θ)) (γs.map some))).subst σ =
          .cons T 0 ((τs.map (BC.Ty.substSymbolicIds θ)).map (BC.Ty.subst σ))
            (T_d.fieldTypesExists 0 (αs.map (Option.map σ.lft))
              ((τs.map (BC.Ty.substSymbolicIds θ)).map (BC.Ty.subst σ))
              ((γs.map σ.applyLft).map some)) := by
        simp only [BC.Ty.subst]
        rw [fieldTypes_subst_exists hD hd hlenTV, List.map_map, List.map_map, List.map_map]
        simp only [Function.comp_def, Option.map_some, BC.RenSubst.applyLft]
      rw [heq] at hLσ
      have ha' := envAccess_subst_lift hm (ha.substSymbolicIds θ)
      simp only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa, map_ofOpt_subst] at ha'
      have hwsub : ∀ q ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings, q.2.WellFormedV D Δ.toBC := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
        exact subst_wellFormedV_of_full hσ _ ((hwΩ t ht).substSymbolicIds θ)
      have hwpre := envAccess_wellFormed hwsub ha'
      have ha_rt : BC.Env.PlaceProj (liftContext Γ_bc Ξ σ.applyLft) (runtimeSourceEnv η θ σ Ω) p .mut
          _ π := ha'.substSymbolicIds η
      simp only [BC.Ty.substSymbolicIds] at ha_rt
      have hwrt := envAccess_wellFormed hws ha_rt
      obtain ⟨v, haa, hrel⟩ := hb.access ha_rt
      obtain ⟨us, hlen, rfl, hargs⟩ := hrel.adt_right
      have hwE := envAccess_wellFormed (actual_source_wellFormed hi ν) haa
      have hL := (unfold_cons_layout (n := 0) (γs := (γs.map σ.applyLft).map some) hD hd hwE
        hwrt.toL hlen hargs).trans
        ((unfold_cons_rename_layout (γs := (γs.map σ.applyLft).map some) (↑η) hD hd hn
          hwpre.toL hwpre.closed).trans (hLσ.substSymbolicIds ↑η))
      obtain ⟨E_r, hwE', hlayE⟩ := hb.write hL (runtimeSource_write (σ := σ) (↑η) θ hwrite)
      have hsigLive : ∀ α ∈ f_d.lifetimes, BC.LftLive Ξ α := fun α ha => Ξ.frozenLive (hsig α ha)
      have hnotsig : ∀ γ ∈ γs, γ ∉ f_d.lifetimes := by
        intro γ hγ hs
        have hm' : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr (hsigLive γ hs)⟩
        rw [hfreshγ.2.2] at hm'
        exact Finset.notMem_empty γ hm'
      have hfresh' : BC.Fresh (T_d.ctorExists 0).length (γs.map σ.applyLft)
          (liftContext Γ_bc Ξ σ.applyLft).lifetimes := by
        refine ⟨by rw [List.length_map, hfreshγ.1], ?_, ?_⟩
        · exact hfreshγ.2.1.map_on
            (fun x hx y hy he => hfresh_bc.1 x y (hnotsig x hx) (hnotsig y hy) he)
        · apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
          have hl' := (liftContext_source_live_iff hσlft hfresh_bc hsigLive γ).mp
            ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx₂)
          have hm' : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
            ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr hl'⟩
          rw [hfreshγ.2.2] at hm'
          exact Finset.notMem_empty γ hm'
      have hγ_nfrz : ∀ g ∈ γs.map σ.applyLft, g ∉ Γ_rt.frozen := by
        intro g hg hgf
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hg
        rw [hfrz_rt] at hgf
        rcases Finset.mem_union.mp hgf with h1 | h2
        · exact (hfresh.2 γ (hnotsig γ hγ)).1 h1
        · have hm' : σ.applyLft γ ∈ (γs.map σ.applyLft).toFinset ∩
              (liftContext Γ_bc Ξ σ.applyLft).lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem hγ),
              BC.LftCtx.live_sub_lifetimes _ _ ((liftContext Γ_bc Ξ σ.applyLft).frozenLive h2)⟩
          rw [hfresh'.2.2] at hm'
          exact Finset.notMem_empty _ hm'
      rw [liftContext_extend_nil]
      exact ⟨E_r, .single (.unfold haa hd hone hfresh' rfl hwE'), hlayE,
        (runtime_unfold_framed S hD hi hν hcons hiso hvalid_bc hv hf₀ haa hd hone hfresh'
          hγ_nfrz hwE').rebase hagree⟩
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss κs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps hnd hHlive hHfr hβ hH_unconstr hHlif hend' hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        have hτc : τ_c.ArityOk D := by
          have h := (envAccess_wellFormed hwΩ hacc).arityOk
          simp only [BC.Ty.ArityOk] at h
          exact h.2
        exact hsubtype (bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps
          hkill hforg hwrite hD hτc) hvalid
      · subst Ξ'
        have hwsub : ∀ q ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
            q.2.WellFormedV D Δ.toBC := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          exact subst_wellFormedV_of_full hσ _ ((hwΩ t ht).substSymbolicIds θ)
        obtain ⟨Ω_s, hstep, hlayS⟩ := callee_forgetStep hD hσlft hσty hfallback hfresh_bc hsig hw hl
          heargs hf hwΩ hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps hnd hHlive hHfr hβ
          hH_unconstr hHlif hend' hkill hforg hwrite hvalid (θ := θ)
        obtain ⟨Ω_η, hstep', hlayη⟩ := hstep.renameSymbols (↑η) hD hwsub
        obtain ⟨E_r, hstepE, hlayE⟩ := hstep'.layoutEquivalent hD hb
          (actual_source_wellFormed hi ν) hws
        have hHe' : (γss.map (List.map σ.lft)).flatten.toFinset ≠ ∅ := by
          intro he
          apply hHe
          rw [hH]
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hx' : σ.lft x ∈ (γss.map (List.map σ.lft)).flatten.toFinset := by
            rw [List.mem_toFinset, ← List.map_flatten]
            exact List.mem_map_of_mem (List.mem_toFinset.mp hx)
          rw [he] at hx'
          exact Finset.notMem_empty _ hx'
        exact ⟨E_r, .single hstepE.toDirectReorg,
          hlayE.trans (hlayη.trans (hlayS.substSymbols ↑η)),
          (runtime_forget_framed S hD hi hν hcons hiso hvalid_bc houter_cur hf₀ hv hHe'
            hstepE).rebase hagree⟩
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      have hnewθ : θ s ∉ (Ω.substSymbolicIds θ).symbolicIds := by
        rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      have hnewraw := env_subst_avoids (hθavoid s) hnewθ
      have hnew' : η (θ s) ∉ (runtimeSourceEnv η θ σ Ω).symbolicIds := by
        rw [runtimeSourceEnv, BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnewraw (η.injective he ▸ ht)
      have ha' := runtimeSource_access (↑η) θ hm ha
      simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] at ha'
      obtain ⟨v, haa, hrel⟩ := hb.access ha'
      obtain rfl := hrel.eq_of_lit_right
      have hw' := runtimeSource_write (σ := σ) (↑η) θ hwrite
      simp only [runtimeSourceValue, BC.Ty.substSymbolicIds, BC.Ty.subst] at hw'
      obtain ⟨E_a, hwrite', hb'⟩ := hb.write (.refl rfl) hw'
      have hfresh' := hb.symbolicIds ▸ hnew'
      exact ⟨E_a, .single (.freshSymbolic hfresh' haa hwrite' rfl), hb',
        (runtime_fresh_framed hi hν hcons hiso hvalid_bc hv haa hfresh' (hνavoid s) hwrite').rebase
          hagree⟩
  | addIfThenElseTrue hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      exact hcondition true hg ha hc hl' hw' hwrite
  | addIfThenElseFalse hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      exact hcondition false hg ha hc hl' hw' hwrite
  | subtype hΓ hs hvalid =>
      subst Ξ'
      exact hsubtype hs hvalid
  | equiv hle hge hΩ =>
      subst Ω'
      have hle' := liftContext_le hσlft hfresh_bc
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh_bc
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      have hrt_refl : Γ_rt.Le Γ_rt := ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩
      have hvalid' : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ' σ.applyLft)
          (E.toBCWithSymbolicIds ν) := fun x τ hm =>
        BC.Ty.ValidLifetimes.monoLive (fun a ha => hle'.1 a ha) (hvalid_bc x τ hm)
      exact ⟨_, .single (.equiv hle' hge' rfl), hb,
        Γ_rt, E, ν, .refl, hi, hcons.equiv hle' hge', rfl,
        BC.LftCtx.ConservativeExt.frozenElimPreserved_equiv hle' hge' hrt_refl,
        hiso.equiv hge' hrt_refl hrt_refl, hvalid',
        hν, hagree, rfl, hv, .refl _, fun _ _ _ hP3 => ⟨.refl _ _, hP3⟩,
        Env.NCarryR_m262B.refl _ _, Env.RCarryB_m342.refl _ _, Env.SynCarry_m372B.refl _ _⟩
  | @eliminateLifetime α hfr hα hΓ hcons_rem hΩ =>
      subst Ξ' Ω'
      have ha : α ∉ f_d.lifetimes := fun hm => hfr (hsig α hm)
      have hnot_frz : σ.applyLft α ∉ (liftContext Γ_bc Ξ σ.applyLft).frozen := by
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (hfresh_bc.2 α ha).1 h1
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h2
          exact hfr ((off_signature_subst_unique hσlft hfresh_bc ha he) ▸ hγ)
      have hnot_src : σ.applyLft α ∉ (runtimeSourceEnv η θ σ Ω).lifetimes := by
        intro hm
        rw [runtimeSourceEnv, BC.Env.lifetimes_substSymbolicIds] at hm
        obtain ⟨⟨x, τ⟩, hmem, hατ⟩ := BC.Env.mem_lifetimes_iff.mp hm
        obtain ⟨⟨x₀, τ₀⟩, hmem₀, heq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hσty_av : ∀ a, σ.applyLft α ∉ (σ.applyTy a).lifetimes := by
          intro a hmem_a
          have hmem_full : σ.applyLft α ∈ (σ.applyTy a).fullLifetimes :=
            BC.Ty.lifetimes_subset_fullLifetimes _ hmem_a
          obtain ⟨τ', hτ', hmem'⟩ := ((mem_foldl_union _ _ _ _).mp (hZ a hmem_full)).resolve_left
            (Finset.notMem_empty _)
          exact (hfull α ha).1 τ' hτ' hmem'
        refine not_mem_subst_lifetimes hσty_av (fun β hβ he => ?_) hατ
        have hβα : β = α := off_signature_subst_unique hσlft hfresh_bc ha he
        subst hβα
        have hmem_θ : β ∈ (Ω.substSymbolicIds θ).lifetimes :=
          BC.Env.mem_lifetimes_iff.mpr ⟨(x₀, τ₀), hmem₀, hβ⟩
        rw [BC.Env.lifetimes_substSymbolicIds] at hmem_θ
        exact hα hmem_θ
      have hnot_env : σ.applyLft α ∉ (E.toBCWithSymbolicIds ν).lifetimes := by
        intro hm
        obtain ⟨p, hp, hαp⟩ := BC.Env.mem_lifetimes_iff.mp hm
        obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hp
        obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hb
        have hrel := (hget i hi' (hlen ▸ hi')).2
        simp only [List.get_eq_getElem] at hrel
        rw [BC.Ty.LayoutEquivalent.lifetimes_eq hrel] at hαp
        exact hnot_src (BC.Env.mem_lifetimes_iff.mpr
          ⟨(runtimeSourceEnv η θ σ Ω).bindings[i]'(hlen ▸ hi'), List.getElem_mem _, hαp⟩)
      have hctx_eq := liftContext_remove hσlft hfresh_bc hsig hfr
      have hcons' := liftContext_remove_hcons hσlft hfresh_bc hsig hfr hcons_rem
      exact ⟨E.toBCWithSymbolicIds ν,
        .single (.eliminateLifetime hnot_frz hnot_env hctx_eq
          (fun β γ hβ hγ hle => hctx_eq ▸ hcons' β γ hβ hγ hle) rfl), hb,
        Γ_rt, E, ν, .refl, hi, hctx_eq ▸ hcons.remove hnot_frz hcons', rfl,
        hctx_eq ▸ BC.LftCtx.ConservativeExt.frozenElimPreserved_remove hnot_frz hcons',
        hctx_eq ▸ hiso.remove (σ.applyLft α),
        hctx_eq ▸ BC.Env.ValidLifetimes.remove_of_not_mem hvalid_bc hnot_env,
        hν, hagree, rfl, hv, .refl _, fun _ _ _ hP3 => ⟨.refl _ _, hP3⟩,
        Env.NCarryR_m262B.refl _ _, Env.RCarryB_m342.refl _ _, Env.SynCarry_m372B.refl _ _⟩
  | freshLifetime hnew hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α
      have ha : α ∉ f_d.lifetimes := fun h => hnew.2.1 (hsig α h)
      have hn : ¬ BC.LftLive (liftContext Γ_bc Ξ σ.applyLft) (σ.applyLft α) :=
        fun h => hnew.1 ((liftContext_source_live_iff hσlft hfresh_bc
          (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp h)
      have hnew' : (liftContext Γ_bc Ξ σ.applyLft).fresh (σ.applyLft α) :=
        BC.LftCtx.fresh_iff.mpr hn
      have hα_nfrz : σ.applyLft α ∉ Γ_rt.frozen := by
        rw [hfrz_rt]
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (hfresh.2 α ha).1 h1
        · exact hn ((liftContext Γ_bc Ξ σ.applyLft).frozenLive h2)
      obtain ⟨Γ_rt₁, E₂, hr_ren, hi₂, hto₂, hcons₁, hfrz₁, hfep₁, hiso₁, hv₂, hfr₂, hα_nL, hα_nH,
          hk_ren, hX_ren, hN_ren, hR_ren, hSy_ren⟩ :=
        reorganization_renameElimAway_framed {σ.applyLft α}
          (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact ⟨hn, hα_nfrz⟩)
          hcons hiso (env_validLifetimes_of_withSymbols hvalid_bc) hi hv hf₀
      have hα_nlive_rt : σ.applyLft α ∉ Γ_rt₁.live := fun hl =>
        hα_nL (σ.applyLft α) (Finset.mem_singleton_self _) (BC.LftCtx.live_sub_lifetimes _ _ hl)
      have hfresh_rt : Γ_rt₁.fresh (σ.applyLft α) := BC.LftCtx.fresh_iff.mpr hα_nlive_rt
      have hαX : σ.applyLft α ∉ E₂.hidden := hα_nH (σ.applyLft α) (Finset.mem_singleton_self _)
      have hup₁ : ∀ c ∈ E₂.upConstraints, c.longer ≠ σ.applyLft α := fun c hc he =>
        hα_nlive_rt (he ▸ hiso₁.target_live c hc)
      have hE : E₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto₂]
      have hvalid' : BC.Env.ValidLifetimes ((liftContext Γ_bc Ξ σ.applyLft).addLive (σ.applyLft α))
          (E.toBCWithSymbolicIds ν) := fun x τ hm =>
        BC.Ty.ValidLifetimes.monoLive (fun a ha => Finset.mem_insert_of_mem ha) (hvalid_bc x τ hm)
      rw [liftContext_addLive]
      exact ⟨_, .single (.freshLifetime hnew' rfl rfl), hb,
        Γ_rt₁.addLive (σ.applyLft α), E₂, ν,
        hr_ren.trans (.single (.freshLifetime hfresh_rt rfl rfl)),
        hi₂.addLive hfresh_rt hαX hup₁, hcons₁.addLive hα_nlive_rt, hfrz₁,
        BC.LftCtx.ConservativeExt.frozenElimPreserved_trans hfep₁
          (BC.LftCtx.ConservativeExt.frozenElimPreserved_addLive hα_nlive_rt)
          subset_rfl (by rw [hfrz₁]),
        hiso₁.addLive hα_nlive_rt, hvalid',
        hν, hagree, hE, hv₂, hfr₂,
        fun L hL _ hP3 => ⟨(hk_ren L Φ hL).trans
          (Env.KillCarry.addLive hi₂ hfresh_rt hαX), hX_ren L Φ hL hP3⟩,
        hN_ren,
        fun L hL => (hR_ren L hL).trans (hN_ren.mono hL)
          (Env.RCarryF_m297A.addLive_m342 hi₂ hfresh_rt hαX).toR,
        hSy_ren⟩
  | addConstraint ha hb' hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α β
      have ha' : BC.LftLive (liftContext Γ_bc Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
      have hb'' : BC.LftLive (liftContext Γ_bc Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb', rfl⟩)
      have ha_rt : BC.LftLive Γ_rt (σ.applyLft α) := hcons.live_sub ha'
      have hb_rt : BC.LftLive Γ_rt (σ.applyLft β) := hcons.live_sub hb''
      have hcontext : liftContext Γ_bc (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ_bc Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ ha' hb'' := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      have hi_same := hi.addConstraint ha_rt hb_rt (.inl (hiso.hup_add ha'))
      rw [hcontext]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        Γ_rt.addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ ha_rt hb_rt, E, ν,
        .single (.addConstraint ha_rt hb_rt rfl rfl), hi_same,
        hcons.addConstraint ha' hb'', rfl,
        BC.LftCtx.ConservativeExt.frozenElimPreserved_addConstraint hcons ha' hb'',
        hiso.addConstraint hcons ha' hb'', hvalid_bc,
        hν, hagree, rfl, hv, .refl _,
        fun _ _ _ hP3 => ⟨Env.KillCarry.of_ctxLe
          (BC.Ctx.Le.addConstraint ⟨_, _⟩) hX hX (fun _ _ hl => hl), hP3⟩,
        Env.NCarryR_m262B.refl _ _,
        .ofF_m342 fun _ => Env.RCarryF_m297A.of_ctxLe_m342
          (BC.Ctx.Le.addConstraint ⟨_, _⟩) hX hX (fun _ _ hl => hl),
        Env.SynCarry_m372B.refl _ _⟩
  | @collapseLifetimes ρ α β hmap heq hnot hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      have ha : α ∉ f_d.lifetimes := fun h => hnot (hsig α h)
      let ρ' : Lifetime → Lifetime := fun γ =>
        if γ = σ.applyLft α then σ.applyLft β else γ
      have hcomm : ∀ γ, ρ' (σ.applyLft γ) = σ.applyLft (ρ γ) := by
        intro γ
        by_cases he : γ = α
        · subst γ
          simp only [ρ', if_pos rfl, hmap]
        · have hn : σ.applyLft γ ≠ σ.applyLft α :=
            fun h => he (off_signature_subst_unique hσlft hfresh_bc ha h)
          simp only [ρ', if_neg hn, hfixed γ he]
      have hcaller_l : ∀ γ ∈ Γ_l.live, ρ' γ = γ := by
        intro γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfresh.2 α ha).1 (h ▸ hγ)
        exact if_neg hn
      have hcaller : ∀ γ ∈ Γ_bc.live, ρ' γ = γ := fun γ hγ => hcaller_l γ (hcons_caller.live_sub hγ)
      have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.fullLifetimes, ρ' γ = γ := by
        intro τ hτ γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfull α ha).1 τ hτ (h ▸ hγ)
        exact if_neg hn
      have hnot_bc : σ.applyLft α ∉ (liftContext Γ_bc Ξ σ.applyLft).frozen := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (hfresh_bc.2 α ha).1 h
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
          exact hnot ((off_signature_subst_unique hσlft hfresh_bc ha he) ▸ hγ)
      have hnot_rt : σ.applyLft α ∉ Γ_rt.frozen := by
        rw [hfrz_rt]
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · exact (hfresh.2 α ha).1 h1
        · exact hnot_bc h2
      have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
      have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ := fun γ hn => if_neg hn
      have hfixFrozen : ∀ γ ∈ Γ_rt.frozen, ρ' γ = γ :=
        fun γ hγ => hfix' γ (fun he => hnot_rt (he ▸ hγ))
      have heq_bc : BC.LftEq (liftContext Γ_bc Ξ σ.applyLft)
          (some (σ.applyLft α)) (some (σ.applyLft β)) :=
        ⟨hm.le heq.1, hm.le heq.2⟩
      by_cases hα_live : α ∈ Ξ.live
      · have hα_bc : σ.applyLft α ∈ (liftContext Γ_bc Ξ σ.applyLft).live :=
          (liftContext_live Γ_bc Ξ σ.applyLft _).mpr (.inr ⟨α, hα_live, rfl⟩)
        have hβ_bc : σ.applyLft β ∈ (liftContext Γ_bc Ξ σ.applyLft).live := heq_bc.1.live hα_bc
        have heq_rt : BC.LftEq Γ_rt (some (σ.applyLft α)) (some (σ.applyLft β)) :=
          ⟨hcons.lftLe_of_live hα_bc heq_bc.1, hcons.lftLe_of_live hβ_bc heq_bc.2⟩
        obtain ⟨E₂, hr₂, hi₂, hto₂, hv₂, hfr₂, hX₂, hk₂, hP3₂, hN₂, hR₂, hSy₂, hiso₂_fn⟩ :=
          reorganization_renameHiddenAway_framed {σ.applyLft α, σ.applyLft β} hi hv hf₀
        have hiso₂ : Env.UpIsolated (liftContext Γ_bc Ξ σ.applyLft) Γ_rt E₂ :=
          hiso₂_fn (liftContext Γ_bc Ξ σ.applyLft)
            (fun a ha' => BC.LftCtx.live_sub_lifetimes Γ_rt a
              (hcons.live_sub ((BC.LftCtx.mem_lifetimes_iff_live _).mp ha'))) hiso
        have hαH : σ.applyLft α ∉ E₂.hidden := hX₂ _ (by simp)
        have hβH : σ.applyLft β ∉ E₂.hidden := hX₂ _ (by simp)
        have hH := collapse_fixesHidden (Ω := E₂) hmap' hfix' hαH hβH
        have hE : E₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
          simp only [Env.toBCWithSymbolicIds, hto₂]
        have hctx := liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hcomm hcaller
        have hcons' : BC.LftCtx.ConservativeExt (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
            (Γ_rt.substLifetimes ρ') :=
          hctx ▸ hcons.collapseLifetimes hα_bc hβ_bc heq_bc hnot_bc hmap' hfix'
        have hfep' : BC.LftCtx.FrozenElimPreserved (liftContext Γ_bc Ξ σ.applyLft) Γ_rt
            (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft) (Γ_rt.substLifetimes ρ') :=
          hctx ▸ BC.LftCtx.ConservativeExt.frozenElimPreserved_collapseLifetimes hcons hα_bc hβ_bc
            heq_bc hnot_bc hmap' hfix'
        have hiso' : Env.UpIsolated (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
            (Γ_rt.substLifetimes ρ') (E₂.substLifetimes ρ') :=
          hctx ▸ hiso₂.collapseLifetimes hcons hα_bc hβ_bc heq_bc hmap' hfix' hαH hβH
        have hvalid' : BC.Env.ValidLifetimes (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
            ((E₂.toBCWithSymbolicIds ν).substLifetimes ρ') :=
          hctx ▸ env_validLifetimes_substLifetimes ρ' (hE.symm ▸ hvalid_bc)
        obtain ⟨E_a, hbc, hrel, hrt⟩ :=
          runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
            (typeVariables_rename_fixed hσty hfallback hargs) hi₂ hν hf₀ hv₂ (hE ▸ hb)
            (hi₂.substLifetimes_of_collapse ρ' hmap' heq_rt hfix' hfixFrozen hαH hβH
              Env.exposedSubstBack_m258B
              (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ'
                (.of_collapse hmap' heq_rt hfix') hi₂
                fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
              (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ'
                (.of_collapse hmap' heq_rt hfix') hi₂
                fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
              (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ'
                (.of_collapse hmap' heq_rt hfix') hi₂)
              (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ'
                (.of_collapse hmap' heq_rt hfix') hi₂))
            hcons' hfep' hiso' hvalid' hfixFrozen
            (hi₂.hidden_image_not_frozen_of_collapse hfix' hαH)
            (.collapseLifetimes hmap' heq_rt hnot_rt hfix' hαH hβH rfl rfl)
            (.collapseLifetimes hmap' heq_bc hnot_bc hfix' rfl rfl)
            (fun _ hL => Env.KillCarry.collapse hmap' heq_rt hnot_rt hfix' hαH hβH hi₂ hL)
            (fun _ _ hp => hp.substLifetimes_m262B ρ' (collapse_tracked_m55A hi₂ hnot_rt hαH hfix'))
            (Env.NCarryR_m262B.substLifetimes_moveMembers_m262B subset_rfl
              (by simpa only [Env.consAnonList_nil] using hi₂.outerUnexposed)
              (by simpa only [Env.consAnonList_nil] using hi₂.hiddenWf)
              (fun y hy => hfix' y fun he => hαH (he ▸ hy)) hfixFrozen
              (fun a hne hlive => by
                have ha' : a = σ.applyLft α := Classical.byContradiction fun h => hne (hfix' a h)
                subst ha'
                rw [hmap'] at hlive
                exact ⟨BC.LftLe.live heq_rt.2 hlive, hnot_rt, hαH⟩)
              fun a hne => by
                have ha' : a = σ.applyLft α := Classical.byContradiction fun h => hne (hfix' a h)
                subst ha'
                rw [hmap']
                exact hβH)
            (fun L hL => (Env.RCarryF_m297A.collapse_m297A hmap' heq_rt hnot_rt hfix' hαH hβH hi₂
              hL).toR)
            (Env.SynCarry_m372B.substLifetimes_m372B ρ' hfixFrozen)
        rw [hE] at hbc
        exact ⟨E_a, hbc, hrel,
          (hrt.prefix hr₂ rfl (BC.LftCtx.ConservativeExt.frozenElimPreserved_refl _ _)
            hfr₂ (fun L hL => hk₂ L Φ hL) (fun L hL => hP3₂ L Φ hL) hN₂ hR₂ hSy₂).rebase hagree⟩
      · -- `α` is dead in `Ξ`: `liftContext Γ_bc Ξ σ.applyLft` is unchanged, `E.toBC` only changes
        -- in layout annotations → keep `Γ_rt` via `runtime_subtype_framed_rt`
        have hα_nbc : σ.applyLft α ∉ (liftContext Γ_bc Ξ σ.applyLft).live := fun hl =>
          hα_live ((liftContext_source_live_iff hσlft hfresh_bc
            (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp hl)
        have hctx_eq : liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft =
            liftContext Γ_bc Ξ σ.applyLft := by
          rw [← liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hcomm hcaller]
          exact lftCtx_substLifetimes_eq_self ρ' fun a ha' =>
            hfix' a fun h' => hα_nbc (h' ▸ (BC.LftCtx.mem_lifetimes_iff_live _).mp ha')
        have hvalid' : BC.Env.ValidLifetimes (liftContext Γ_bc Ξ σ.applyLft)
            ((E.toBCWithSymbolicIds ν).substLifetimes ρ') := by
          have h := env_validLifetimes_substLifetimes ρ' hvalid_bc
          rwa [liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hcomm hcaller, hctx_eq] at h
        have hsub_rt : BC.Env.Subtype D Δ.toBC Γ_rt (E.toBCWithSymbolicIds ν)
            ((E.toBCWithSymbolicIds ν).substLifetimes ρ') := by
          rw [BC.Env.Subtype.iff_forall₂]
          unfold BC.Env.substLifetimes
          refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun p hp => ⟨rfl, ?_⟩)
          have hwf := bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν p hp
          have hcl := bindings_toBCWithSymbolicIds_closed hi.core.wellFormedAndLive ν p hp
          have hle := BC.Ty.layoutEquivalent_mapOptLifetimes hD (k := Option.map ρ') rfl p.2 hwf hcl
            (fun x hx => by
              have hx_bc : x ∈ (liftContext Γ_bc Ξ σ.applyLft).live :=
                BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid_bc p.1 p.2 hp) x hx
              simp [hfix' x (fun h' => hα_nbc (h' ▸ hx_bc))])
          rw [← BC.Ty.substLifetimes_eq_mapOpt] at hle
          exact (hle.subtypeRecCS hD .regular Δ.toBC Γ_rt ∅ hcl
            (BC.Ty.ClosedIn.substLifetimes ρ' _ hcl) hwf
            (BC.Ty.WellFormedL.substLifetimes ρ' hwf)).1
        have hrel := hb.substLifetimes hD ρ'
          (bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν)
          (fun p hp => (hws p hp).toL)
        rw [runtimeSource_lifetimes (↑η) θ Ω hcomm
          (typeVariables_rename_fixed hσty hfallback hargs)] at hrel
        have hbc_step : BC.DirectReorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft)
            (E.toBCWithSymbolicIds ν) (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
            ((E.toBCWithSymbolicIds ν).substLifetimes ρ') := by
          rw [← liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hcomm hcaller]
          exact .collapseLifetimes hmap' heq_bc hnot_bc hfix' rfl rfl
        have hrt := (runtime_subtype_framed_rt (Φ := Φ) S hi hν hcons hiso hv hsub_rt hvalid').rebase
          hagree
        exact ⟨_, .single hbc_step, hrel, by rw [hctx_eq]; exact hrt⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller_l, hargs, -⟩ :=
        exists_renaming_lift_framed hσlft hfresh hfull hinj
          (fun α ha => hfixed α (hsig α ha))
      have hcaller : ∀ α ∈ Γ_bc.live, ρ' α = α := fun α ha => hcaller_l α (hcons_caller.live_sub ha)
      have hfix_bc : ∀ α ∈ (liftContext Γ_bc Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α ha
        · obtain ⟨β, hb', rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb']
      have hfix_rt : ∀ α ∈ Γ_rt.frozen, ρ' α = α := by
        intro α ha
        rw [hfrz_rt] at ha
        rcases Finset.mem_union.mp ha with h1 | h2
        · exact hcaller_l α h1
        · exact hfix_bc α h2
      have hctx := liftContext_substLifetimes Γ_bc Ξ σ.applyLft ρ ρ' hcomm hcaller
      have hcons' : BC.LftCtx.ConservativeExt (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
          (Γ_rt.substLifetimes ρ') := hctx ▸ hcons.substLifetimes_inj hinj'
      have hfep' : BC.LftCtx.FrozenElimPreserved (liftContext Γ_bc Ξ σ.applyLft) Γ_rt
          (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft) (Γ_rt.substLifetimes ρ') :=
        hctx ▸ BC.LftCtx.ConservativeExt.frozenElimPreserved_substLifetimes_inj hinj' hfix_bc hfix_rt
      have hiso' : Env.UpIsolated (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
          (Γ_rt.substLifetimes ρ') (E.substLifetimes ρ') :=
        hctx ▸ hiso.substLifetimes_inj hinj'
      have hvalid' : BC.Env.ValidLifetimes (liftContext Γ_bc (Ξ.substLifetimes ρ) σ.applyLft)
          ((E.toBCWithSymbolicIds ν).substLifetimes ρ') :=
        hctx ▸ env_validLifetimes_substLifetimes ρ' hvalid_bc
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi hν hf₀ hv hb
          (hi.substLifetimes_of_injective ρ' hinj' hfix_rt Env.exposedSubstBack_m258B
            (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ' (.of_injective hinj') hi
              (.of_injective hinj' _))
            (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ' (.of_injective hinj') hi
              (.of_injective hinj' _))
            (hnff := fun _ => Env.SimInvariant.outerNFSynSubst_m354A ρ' (.of_injective hinj') hi)
            (hmbf := fun _ => Env.SimInvariant.outerMbSynSubst_m367B ρ' (.of_injective hinj') hi))
          hcons' hfep' hiso' hvalid' hfix_rt
          (hi.hidden_image_not_frozen_of_injective hinj' hfix_rt)
          (.substLifetimes hinj' hfix_rt rfl rfl) (.substLifetimes hinj' hfix_bc rfl rfl)
          (fun _ hL => Env.KillCarry.substLifetimes ρ' hinj' fun k a ha => hfix_rt a (hL k ha))
          (fun _ hL hp => hp.substLifetimes_fix_m262B hinj' fun k a ha => hfix_rt a (hL k ha))
          (Env.NCarryR_m262B.substLifetimes_fix_m262B hinj' hfix_rt)
          (Env.RCarryB_m342.substInj_m342 ρ' hinj' hfix_rt)
          (Env.SynCarry_m372B.substLifetimes_m372B ρ' hfix_rt)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | endLifetimes hg hend hfinish hΓ =>
      subst Ξ'
      rename_i Alpha
      have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
      have hgroup := liftContext_noOutliveFrozen hσlft hfresh_bc hsig hg
      have hendθ := hend.substSymbolicIdsRec hD (fun p hp => (hwΩ p hp).toL)
        (fun p hp => (hwΩ p hp).1) θ
      have hendraw : BC.Env.Endable D Δ.toBC
          ((liftContext Γ_bc Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) := by
        intro x τ hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
        exact callee_endable_subst hD hσlft hσty hfallback hfresh_bc hsig hg
          hw hl heargs hf (hwθ q hq).toLayout (hendθ q.1 q.2 hq)
      have hfinishθ := hfinish.substSymbolicIds θ
      have hfinishraw : BC.Env.EndLifetimes D
          ((liftContext Γ_bc Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) (substEnv σ (Ω'.substSymbolicIds θ)) := by
        exact map_source_relation
          (P := fun v => v.ArityOk D ∧ v.WellFormedLayout D f_d.tyVarCtx)
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh_bc hsig hg hw hl hcl _ hZ
              ha.1 ha.2 hs.2⟩)
          hfinishθ (fun p hp => ⟨(hwθ p hp).arityOk, (hwθ p hp).toLayout⟩)
      have hendB := hendraw.substSymbolicIdsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hfinishB := hfinishraw.substSymbolicIds (↑η)
      have hendactual := hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hfinishactual := hb.endLifetimes_left hfinishB
      have hrt := runtime_end_framed (Φ := Φ) S hi hν hcons hiso hvalid_bc hf₀ hv hgroup
        hendactual hfinishactual
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ_bc Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          ((liftContext Γ_bc Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroup hendactual hfinishactual rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      rw [← liftContext_killSet hσlft hfresh_bc hsig hg]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
