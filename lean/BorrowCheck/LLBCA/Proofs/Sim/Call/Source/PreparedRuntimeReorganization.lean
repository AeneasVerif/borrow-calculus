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
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceRenaming


@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBCWithSymbolicIds_wellFormed bindings_toBC_allValid
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

/-- A real reorganization in the same context, transporting the caller frames and P3-X (`hX`,
    round m55A: supplied by the producer instead of the former row `p3ReorgRun`), can precede a
    prepared framed reorganization. -/
private theorem PreparedReorgFrameResult.prefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {E E₂ : Env} {E_r : BC.Env} {ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (hr : Reorg D Δ Γ E Γ E₂) (hf : FrameTransportOn Γ.frozen E.outFrames E₂.outFrames)
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ E Γ E₂)
    (hX : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E₂)
    (hT : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
      Env.TrackedFree_m312A D L Φ E → Env.TrackedFree_m312A D L Φ E₂)
    (hN : Env.NCarryR_m262B D Γ.frozen E E₂) (hR : Env.RCarryB_m342 D Δ Γ.frozen Γ E Γ E₂)
    (h : PreparedReorgFrameResult D Δ Γ₀ Φ Γ E₂ Γ' E_r ν S) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ' E_r ν S := by
  obtain ⟨E', ν', hr', hi, hn, ha, hb, hv, hf', hk', hN', hR'⟩ := h
  refine ⟨E', ν', hr.trans hr', hi, hn, ha, hb, hv, hf.trans hf', fun L hL hΦ hP3 hTF => ?_,
    hN.trans hN', hR.trans_m342 hN hR'⟩
  obtain ⟨hk₂, hP3', hTF'⟩ := hk' L hL hΦ (hX L hL hP3) (hT L hL hTF)
  exact ⟨(hk L hL).trans hk₂, hP3', hTF'⟩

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {σ : BC.RenSubst} {E : Env} {Ω : BC.Env} {ν : SymbolicId → SymbolicId}
    (η θ : SymbolicId → SymbolicId) (S : Finset SymbolicId)
    {ρ ρ' : Lifetime → Lifetime}
    (hD : D.WellFormed)
    (hw : ∀ p ∈ (runtimeSourceEnv η θ σ Ω).bindings, p.2.WellFormedV D Δ.toBC)
    (hc : ∀ α, ρ' (σ.applyLft α) = σ.applyLft (ρ α))
    (hcaller : ∀ α ∈ Γ.live, ρ' α = α)
    (ht : ∀ a, (σ.applyTy a).substLifetimes ρ' = σ.applyTy a)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hν : Function.Injective ν)
    (hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen)
    (hv : ∀ q ∈ E.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hsim : Env.SimInvariant D Δ ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') []
      (E.substLifetimes ρ'))
    (hfixed : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α)
    (hρH : ∀ a ∈ E.hidden, ρ' a ∉ (liftContext Γ Ξ σ.applyLft).frozen)
    (hrt : DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) E
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') (E.substLifetimes ρ'))
    (hbc : BC.DirectReorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      ((E.toBCWithSymbolicIds ν).substLifetimes ρ'))
    (hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ (liftContext Γ Ξ σ.applyLft).frozen)
        → Env.KillCarry D Δ L Φ
      (liftContext Γ Ξ σ.applyLft) E ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ')
      (E.substLifetimes ρ'))
    (hP3 : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ (liftContext Γ Ξ σ.applyLft).frozen) →
      Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ (E.substLifetimes ρ'))
    (hTF : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ (liftContext Γ Ξ σ.applyLft).frozen) →
      Env.TrackedFree_m312A D L Φ E → Env.TrackedFree_m312A D L Φ (E.substLifetimes ρ'))
    (hN : Env.NCarryR_m262B D (liftContext Γ Ξ σ.applyLft).frozen E (E.substLifetimes ρ'))
    (hR : Env.RCarryB_m342 D Δ (liftContext Γ Ξ σ.applyLft).frozen (liftContext Γ Ξ σ.applyLft) E
      ((liftContext Γ Ξ σ.applyLft).substLifetimes ρ') (E.substLifetimes ρ')) :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ (Ω.substLifetimes ρ)) ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ (Ξ.substLifetimes ρ) σ.applyLft) Ω_a' ν S := by
  have hctx := liftContext_substLifetimes Γ Ξ σ.applyLft ρ ρ' hc hcaller
  have hfr := runtime_lifetime_framed S hi hν hf hv hsim hfixed hρH hrt hk hP3 hTF hN hR
  have hrel := hb.substLifetimes hD ρ'
    (bindings_toBCWithSymbolicIds_wellFormed hi.core.wellFormedAndLive ν) (fun p hp => (hw p hp).toL)
  rw [runtimeSource_lifetimes η θ Ω hc ht] at hrel
  rw [hctx] at hfr hbc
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
theorem runtime_unfold_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {p : BC.Place} {π : BC.Path} {T : String}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {T_d : BC.TypeDecl} {γs : List Lifetime}
    (S : Finset SymbolicId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hΓ₀ : ∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes)
    (hacc : BC.Env.PlaceProj Γ (E.toBCWithSymbolicIds ν) p .mut (.adt T (αs.map BC.LftVar.ofOpt) τs) π)
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hfresh : BC.Fresh (T_d.ctorExists 0).length γs Γ.lifetimes)
    (hwrite : BC.Env.Write (E.toBCWithSymbolicIds ν) π
      (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (γs.map some))) E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E (Γ.extend γs []) E_r ν S := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hacc hwrite
  have hcons : Env.consAnonList [] E = E := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ E := hcons ▸ hi.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ E := hcons ▸ hi.hiddenWf
  by_cases hex : T_d.ctorExists 0 = []
  · have hγ : γs = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hfresh.1, hex, List.length_nil])
    subst hγ
    rw [BC.LftCtx.extend_nil_nil]
    have hwfa := access_toBCWithSymbolicIds_wellFormed η hw hacc
    simp only [BC.Ty.WellFormedL] at hwfa
    obtain ⟨⟨T_d', hT', hlenα, hlenτw⟩, -⟩ := hwfa
    obtain rfl := hT.unique hT'
    have hva := BC.Ty.ValidLifetimes_adt.mp (access_toBCWithSymbolicIds_valid η hw hhw hacc)
    have hroot : BC.Env.ValidLifetimes Γ (E.toBCWithSymbolicIds η) := by
      intro x τ hq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (allValidLifetimes_substSymbolicIds η Γ r.2).mpr (bindings_toBC_allValid hw hhw r.1 r.2 hr)
    have hnew : (BC.Ty.cons T 0 τs
        (T_d.fieldTypesExists 0 αs τs (([] : List BC.Lifetime).map some))).ValidLifetimes Γ :=
      BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypesExists_allLive
          (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))) hva.2 0
          (by simp) hυ
    exact (runtime_subtype_framed S hi η.injective hv
      (bcEnvSubtype_of_access_write hacc hwrite
        (bcUnfold_nil_subtype hT hone hex (by simpa using hlenα.symm) hlenτw.symm))
      (bcEnvWrite_allValid hwrite hroot hnew)).rebase hagree
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨i_l, c, θ₀, υs, ηs, φ, hc, hpl, hm, hu, hbot, hnd, hlenη⟩ :=
    unfold_transfer η hi hacc hT
  obtain rfl : c = 0 := by omega
  obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, -, hpl₀, -, -, hw₁, hinv₁, hsub, hall, hvars, hframes,
    hk₁, hX₁, hT₁, hNR₁, hRR₁⟩ := reveal_sim_framed (Φ := Φ) hD hi hacc hT hc hpl hm hu hbot hnd
      (hlenη ▸ hfresh) hwrite
  have hγΓ : ∀ γ ∈ γs, γ ∉ Γ.lifetimes := by
    intro γ hγ hΓm
    have hm' : γ ∈ γs.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩
    rw [hfresh.2.2] at hm'
    exact Finset.notMem_empty γ hm'
  have hun := unfold_step (Δ := Δ) hpl₀ hT hone hfresh.2.1 hγΓ hw₁
  obtain ⟨E', ν', hr', hi', hn', ha', hb', hv', hf', hk', hN', hR'⟩ :=
    runtime_subtype_framed S hinv₁ η.injective (hvars Γ₀ hΓ₀ hv) hsub hall
  rw [BC.LftCtx.extend_nil_frozen] at hf' hk' hN' hR'
  refine ⟨E', ν', (hr₀.tail hun).trans hr', hi', hn', fun s hs => (ha' s hs).trans (hagree s hs),
    hb', hv', hframes.trans hf', fun L hL hΦ hP3 hTF => ?_, hNR₁.trans hN',
    /- round m342B: the reach-tracked carry of the reveal, then of the Reorg-Subtype -/
    hRR₁.trans_m342 hNR₁ hR'⟩
  /- Round m55A: P3-X across the reveal and the unfold write is `reveal_sim_framed`'s own
     transport (its run ends at `Ω₁`); the former row `p3ReorgRun` is not needed here. Round
     m315B: the tracked-free fact likewise (`hT₁`). -/
  obtain ⟨hk₂, hP3', hTF'⟩ := hk' L hL hΦ (hX₁ L Φ hL hP3) (hT₁ L Φ hL hTF)
  exact ⟨(hk₁ L hL hP3).trans hk₂, hP3', hTF'⟩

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
      (∀ L Φ' : Nat → Finset Lifetime,
        Env.TrackedFree_m312A D L Φ' Ω → Env.TrackedFree_m312A D L Φ' Ω₁) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ := by
  let A : Lifetime → Prop := fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
    (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a
  obtain ⟨Ω₀, hr₀, hinv₀, hto₀, hpA₀, hhid₀, hanc₀, hfr₀, hout₀⟩ :=
    fold_hide_pinsA hinjective hh hinv hend A
  /- W-ACC (design v17 R27.32 §2.1): the BC access of the folded place at the pass's start `Ω₀`
     (the pins keep `toBC`), passed to `fold_pass_aux`. -/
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
  obtain ⟨Ω₁, ⟨hr₁, hinv₁, hto₁, hpA, hhid₁, hanc₁, hfr₁, hk₁, hR₁⟩, hdone⟩ :=
    fold_pass_aux hh A p _ _ Ω₀ rfl rfl hinv₀ (hto₀ ▸ hendΩ) hpA₀ hAh
      (by simp only [hhid₀, hanc₀]; exact fun _ ha => ha) (hval.of_toBC_eq hto₀)
      hacc₀
  have hfr := hfr₀.trans hfr₁
  have hreach : Env.FoldPassReach D Δ (hideBase Γ γs) A Ω Ω₀ :=
    .single_move ⟨hr₀, hinv₀, hto₀, hpA₀, hhid₀, hanc₀, hfr₀⟩ (.cur hout₀)
  /- the frozen hidden lifetimes, which `hX` does not owe, from the frame transport and the
     anchor pairs of the whole pass -/
  have hk : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L Φ Ω →
      Env.KillCarry D Δ L Φ (hideBase Γ γs) Ω (hideBase Γ γs) Ω₁ := fun L hL hΦ hP3 => by
    have hL' : ∀ k, L k ⊆ (hideBase Γ γs).frozen := fun k => hh.base_frozen ▸ hL k
    exact (((Env.FoldPassCarry.of_outFrames_eq hout₀ hhid₀ hanc₀).toX (Φ := Φ) hL').trans
      (hk₁ Ω L Φ hL' hP3 hreach (hX L hL hΦ hP3))).killCarry
      (Env.FrzCarry.of_frameTransport hfr.2 fun q hq => (hanc₁ q).mpr ((hanc₀ q).mpr hq))
      ((Env.AnchCarryP_m155I.of_outFrames_eq hout₀ fun q hq => (hanc₀ q).mpr hq).trans
        (hR₁.anchCarry_m167B L))
  exact ⟨Ω₁, hr₀.trans hr₁, hinv₁, hto₁.trans hto₀, hhid₁.trans hhid₀,
    fun q => (hanc₁ q).trans (hanc₀ q), hpA, hdone, hfr.1 Γ₀ hv, hfr.2.toOn _, hk,
    fun L Φ' _ h => Env.FoldPassReach.tuX_m144A (hreach.trans hR₁) L Φ' h,
    fun L Φ' h => Env.FoldPassReach.tuN_m258B (hreach.trans hR₁) L Φ' h,
    /- round m315B: the tracked-free fact along the pass; its outer RAISE steps from the row
       `Env.WalkOpen.walkCarry_m139A` (T3 (iii), `Env.RaiseStepOuter_m174C.tfRow_m315B`) -/
    fun L Φ' h => Env.FoldPassReach.tf_m315B (hreach.trans hR₁) L Φ'
      (fun _ _ _ hr hP => hr.tfRow_m315B hP) h,
    /- round m314A (R4 of `reports/bc3-wI-m311.md`; merged into this theorem in round m320B):
       the premise-free reach-tracked carry along the pass (the pins' prefix is the `cur` move
       already in `hreach`) -/
    fun L => Env.FoldPassReach.rCarryF_m311 hinv (hreach.trans hR₁) L⟩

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

/- Round m342B: the twin `PreparedReorgFrameResultR_m314` (round m314A, restated m320B) and its
   `.toPrepared` are deleted: `Call.PreparedReorgFrameResult` itself carries the reach-tracked
   carry (`Env.RCarryB_m342`), which every producer now supplies. -/

/-- **Reorg-Fold hiding `γ⃗ ≠ []` on the image of a simulated environment, with the
    caller-frame transport**: Reorg-Equiv to `hideBase(Γ, γ⃗)`, the framed pin pass
    (`fold_hide_pass_framed`), and Reorg-Fold (`reorganization_fold_hide_sim_of_pass`), whose
    write is at a place of the current frame. Round m314A (merged here in round m320B): also the
    reach-tracked carry (round m342B: `PreparedReorgFrameResult`'s own last conjunct) — the
    Reorg-Equiv to `hideBase Γ γs`
    (`Env.RCarryF_m297A.of_outFrames`, the context weakened), the pass (`fold_hide_pass_framed`'s
    last conclusion) and the fold's own write (`Env.RCarryF_m297A.of_hide_m297A` at `G = γ⃗`:
    current frame, no new anchor pair, new hidden lifetimes in `γ⃗`, the context change `hle`). -/
theorem runtime_fold_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {γs : List Lifetime}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E) (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hne : γs ≠ []) (hstep : BCFoldStep D Δ.toBC Γ (E.toBCWithSymbolicIds ν) γs Γ' E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ' E_r ν S := by
  obtain ⟨p, π, τ, τ', hacc, hfold, hlive, hfrz, hcons, hend, hwrite, hΓ, hvalid⟩ := hstep
  subst hΓ
  have hh : HideCtx Γ γs := ⟨hlive, hfrz, hcons⟩
  have hinvB := hi.equiv hh.le_base hh.base_le
  /- the crossing record of the pass's own outer-frame steps (`Env.FoldPassCrossOn` over
     `Env.FoldPassReach` from `E`, at the consumer's family): its `norm` / `deadRight` fields are a
     theorem (`Env.FoldPassCrossOpen.of_guards`, round m188B: a guarded outer NORM / DEAD-RIGHT-F
     carries from its guard alone, m184I), its `tuX` field is P3-X transported along the pass
     (`Env.FoldPassReach.tuX_m144A`). Formerly the open `hR` (UNKNOWN, rounds 16 – m184). -/
  have hX : ∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
      Env.TrackedUncrossableX D L Φ E →
      Env.FoldPassCrossOn D Δ (hideBase Γ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
        (fun x y => (x, y) ∈ E.anchors ∧ (x ∈ E.hidden ∨ x ∈ γs)) γ a) L Φ
        (Env.FoldPassReach D Δ (hideBase Γ γs) (fun a => a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
          (fun x y => (x, y) ∈ E.anchors ∧ (x ∈ E.hidden ∨ x ∈ γs)) γ a) E) :=
    fun L _ _ hP3 =>
      { toFoldPassCrossOpen := Env.FoldPassCrossOpen.of_guards L Φ _
        /- round m182B: P3-X at every reached state, read by the gated crossing WRAP -/
        tuX := fun _ hR' => Env.FoldPassReach.tuX_m144A hR' L Φ hP3 }
  have hacc' : ∃ τ, BC.Env.PlaceProj Γ E.toBC p .mut τ π := by
    refine ⟨τ.substSymbolicIds (Function.invFun ν), ?_⟩
    have h := hacc.substSymbolicIds (Function.invFun ν)
    rwa [Env.toBCWithSymbolicIds_comp, (Function.leftInverse_invFun hν).comp_eq_id,
      Env.toBCWithSymbolicIds_id] at h
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hhid₁, hanc₁, hpA, hdone, hv₁, hft₁, hk₁, -, hNΩ₁, hTΩ₁, hRΩ₁⟩ :=
    fold_hide_pass_framed p hν hh hinvB (hend hne) hv hX ⟨E_r, hwrite, hvalid⟩ hacc'
  obtain ⟨Ω', σ', π_l, T, n, τs, τs', αs', υs, hr₂, hinv₂, hσ', hagree, hres, hpl, hw⟩ :=
    reorganization_fold_hide_sim_of_pass S hν hh hacc hfold (hend hne) hwrite hvalid hinv₁ hto₁
      hhid₁ hanc₁ hpA hdone
  have hcons₁ : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω₁ :=
    hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hcc₁ : Ω₁.ClosedCycles := hcons₁ ▸ hinv₁.closedCycles
  have hvf₁ : Env.VarPayloadsFrozen (hideBase Γ γs) Ω₁ := hcons₁ ▸ hinv₁.varFrozen
  have hrπ := place_envRead hpl
  have hout := write_outFrames_current (mutable_place_current hwf₁.toWellFormed hcc₁ hpl) hw
  have hnovar := place_no_var hwf₁.toWellFormed hvf₁ hcc₁ hpl (by simp) (by simp)
  have hv' := write_var_frozen_no_var hv₁ hw hnovar
    (read_payloads_var_frozen hv₁ hrπ (by simp [varPayloads]))
  have hanc' := hw.anchors_iff_of_anchorList hrπ
    (by simp [Value.anchorList, Value.folds, foldAnchors])
  have hle : BC.Ctx.Le (Env.hctx (hideBase Γ γs).thaw Ω₁)
      (Env.hctx (Γ.kill γs.toFinset).thaw Ω') := by
    refine Env.hctx_le (BC.Ctx.Le.thaw_extend_of_live (fun c hc => ?_) fun x hx => ?_)
      fun _ _ h _ => .inl ((hanc' _).mpr h)
    · exact BC.LftCtx.mem_extend_nil_constraints.mp hc
    · rcases hx with hx | hx
      · exact .inl ((BC.LftCtx.extend_nil_live _ _ x).mpr (.inl hx))
      · rcases EnvWrite.hidden_mem hw x hx with hx | hx
        · exact .inr hx
        · simp only [Value.hidden, List.mem_append] at hx
          rcases hx with hx | hx
          · exact .inl ((BC.LftCtx.extend_nil_live _ _ x).mpr (.inr hx))
          · exact .inr (hrπ.hidden_subset x (by simp [Value.hidden, hx]))
  have hX : ∀ x ∈ E.hidden, x ∉ (hideBase Γ γs).live := by
    simpa only [Env.consAnonList_nil] using hinvB.hiddenWf.not_live
  have heq : DirectReorg D Δ Γ E (hideBase Γ γs) E := .equiv hh.le_base hh.base_le rfl
  /- round m314A: the new hidden lifetimes of the fold's write are `γ⃗` -/
  have hhidW : ∀ x ∈ Ω'.hidden, x ∈ Ω₁.hidden ∨ x ∈ γs.toFinset := by
    intro x hx
    rcases EnvWrite.hidden_mem hw x hx with hx | hx
    · exact .inl hx
    · simp only [Value.hidden, List.mem_append] at hx
      rcases hx with hx | hx
      · exact .inr (List.mem_toFinset.mpr hx)
      · exact .inl (hrπ.hidden_subset x (by simp [Value.hidden, hx]))
  /- round m314A: the reach-tracked carry — Reorg-Equiv, the pass, the fold's own write -/
  have hnlE : ∀ x ∈ E.hidden, x ∉ Γ.live := by
    simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live
  have hleE : BC.Ctx.Le (Env.hctx Γ.thaw E) (Env.hctx (hideBase Γ γs).thaw E) :=
    Env.hctx_le_mono (BC.Ctx.Le.thaw (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le)) hnlE hX
  have hnl₁ : ∀ x ∈ Ω₁.hidden, x ∉ (hideBase Γ γs).live := by
    simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf.not_live
  have hR : ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E (Γ.kill γs.toFinset) Ω' :=
    fun L => ((Env.RCarryF_m297A.of_outFrames rfl (fun _ h => h) (fun _ h => h) hleE).trans
      (hRΩ₁ L)).trans
      (Env.RCarryF_m297A.of_hide_m297A hinv₁ hout (G := γs.toFinset)
        (fun x hx => (BC.LftCtx.extend_nil_live _ _ x).mpr (.inr (List.mem_toFinset.mp hx)))
        (fun z hz hf => by
          rw [hh.base_frozen] at hf
          have hm : z ∈ γs.toFinset ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hz, hf⟩
          rw [hh.notFrozen] at hm
          exact Finset.notMem_empty z hm)
        (fun z hz hzh => hnl₁ z hzh
          ((BC.LftCtx.extend_nil_live _ _ z).mpr (.inr (List.mem_toFinset.mp hz))))
        (fun q hq => .inl ((hanc' q).mp hq)) hhidW hle)
  refine ⟨Ω', σ', Reorg.head heq (hr₁.trans hr₂),
    hinv₂, hσ', hagree, hres, hv', ?_, fun L hL hΦ hP3 hTF => ⟨?_,
      /- round m262B: the carried fact is P3-N — the pass keeps it (`Env.FoldPassReach.tuN_m258B`),
         the fold's write keeps the frames below (`hout`) -/
      (hNΩ₁ L Φ hP3).of_outFrames_eq hout,
      /- round m315B: the tracked-free fact likewise (`Env.FoldPassReach.tf_m315B`) -/
      (hTΩ₁ L Φ hTF).of_outFrames_eq hout⟩,
    /- round m262B: the N half — the pass keeps P3-N (`Env.FoldPassReach.tuN_m258B`) and the
       anchor pairs, the fold's write keeps the frames below and the anchor pairs (the new fold
       has no anchor) -/
    Env.NCarryR_m262B.of_anchorsEq_m262B (fun L Φ' h => (hNΩ₁ L Φ' h).of_outFrames_eq hout)
      (fun p => (hanc' p).trans (hanc₁ p)), .ofF_m342 hR⟩
  · rw [hout]
    exact hft₁
  · /- a caller subject whose initial lifetime the fold hides was an FKS v1 outer subject at the
       source (its initial lifetime is not frozen: it is hidden, hence dead, at the target, where
       the frozen lifetimes are those of `Γ`, live) -/
    refine ((Env.KillCarry.of_lftCtxLe hi hh.le_base hX).trans (hk₁ L hL hΦ hP3.toX)).trans
      (Env.KillCarry.of_outFrames_ctx hout hle (fun q hq => (hanc' q).mpr hq)
        fun π ℓ α₀ τ_p_0 τ_p w hd hr hex hh' hn => ?_)
    have hnf : α₀ ∉ (hideBase Γ γs).frozen := fun hf => by
      rw [hh.base_frozen, ← hh.kill_frozen] at hf
      exact hinv₂.hiddenWf.not_live α₀ (by simpa only [Env.consAnonList_nil] using hh')
        ((Γ.kill γs.toFinset).frozenLive hf)
    have h := hinv₁.fksDead_of (held := []) (by simpa only [Env.consAnonList_nil] using hr)
      (.inr ⟨by simpa only [Env.consAnonList_nil] using Env.outsideCurFrame_of_depth hd,
        fun hm => (Finset.mem_union.mp hm).elim hnf fun hm' =>
          hn (by simpa only [Env.consAnonList_nil, List.mem_toFinset] using hm')⟩)
      (by simpa only [Env.consAnonList_nil] using hex) (Nat.zero_le _)
    simp only [Env.consAnonList_nil] at h
    exact HasType.mono (Env.hctx_le_thaw _ _) h

/-- **Reorg-Forget-MutableBorrow hiding `H ≠ ∅` on the image of a simulated environment, with
    the caller-frame transport**, as in `reorganization_step_sim`: the kill-step chain with the
    dead lifetimes ended (`forget_steps_endDead`), Reorg-Equiv to `hideBase(Γ, H)`, policy P's
    pins (`fold_hide_pinsA`, current frame), LLBCα Reorg-Forget-MutableBorrow
    (`reorganization_forget_hide_core_write`, a write of the current frame) and Reorg-Subtype to
    BC's result (`runtime_subtype_framed_pullback`). Every step keeps the outer frames. -/
theorem runtime_forget_framed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γ' : BC.LftCtx} {Φ : Nat → Finset Lifetime} {E : Env}
    {ν : SymbolicId → SymbolicId} {E_r : BC.Env} {H : Finset Lifetime}
    (S : Finset SymbolicId) (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hHe : H ≠ ∅) (hstep : BCForgetStep D Δ.toBC Γ (E.toBCWithSymbolicIds ν) H Γ' E_r) :
    PreparedReorgFrameResult D Δ Γ₀ Φ Γ E Γ' E_r ν S := by
  obtain @⟨p, π_r, β, τ_p, τ_c, n, Pis, γss, τs, υs, υs', hacc, hlenPi, hlenγ, hlenτ, hlenυ,
    hlenυ', h0, hH, hsteps, hnd, hlive, hfrz, hβ, hcons, -, hend, hkill, hforg, hwrite, hΓ,
    hvalid⟩ := hstep
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hacc hwrite hend
  have hwf₀ : Env.WellFormedAndLive D Δ Γ E := by
    simpa [Env.consAnonList] using hi.core.wellFormedAndLive
  have hhw₀ : Env.HiddenWf Γ E := by
    simpa [Env.consAnonList] using hi.hiddenWf
  have hwa : (BC.Ty.mutBorrow (some β) τ_p τ_c).WellFormedV D Δ.toBC :=
    ⟨access_toBCWithSymbolicIds_closed η hwf₀ hacc, access_toBCWithSymbolicIds_wellFormed η hwf₀ hacc⟩
  obtain ⟨-, -, hwc, -⟩ := BC.Ty.WellFormedV.mutBorrow_iff.mp hwa
  have hvc := (BC.Ty.ValidLifetimes_mutBorrow.mp
    (access_toBCWithSymbolicIds_valid η hwf₀ hhw₀ hacc)).2.2
  have hdead : ∀ a, BC.LftDead Γ a → BC.LftDead (Γ.killOpt (some β)) a :=
    fun a ha => ha.kill_mono (some β)
  obtain ⟨hW, hυC, hsteps'⟩ := forget_steps_endDead (Γ := Γ) hD hdead hlenPi hlenγ
    hlenτ hlenυ hlenυ' hsteps (by rw [h0]; exact hwc)
  have hlenτ' : (τs.map (BC.Ty.endDeadLifetimes Γ)).length = n + 1 := by simp [hlenτ]
  have hlenυ₁ : (υs.map (BC.Ty.endDeadLifetimes Γ)).length = n := by simp [hlenυ]
  have hlenυ₂ : (υs'.map (BC.Ty.endDeadLifetimes Γ)).length = n := by simp [hlenυ']
  have h0' : (τs.map (BC.Ty.endDeadLifetimes Γ))[0]'(by omega) = τ_c := by
    simp only [List.getElem_map, h0]
    exact endDead_self_of_valid hvc
  have hfolds : ∀ k (hk : k < (υs'.map (BC.Ty.endDeadLifetimes Γ)).length),
      (υs'.map (BC.Ty.endDeadLifetimes Γ))[k].ValidLifetimes Γ := by
    intro k hk
    simp only [List.getElem_map]
    exact BC.Ty.allValid_endDeadLifetimes (hυC k (by omega)) Γ
  have hkill' : BC.Subtype D Δ.toBC (Γ.killOpt (some β)) ∅
      ((τs.map (BC.Ty.endDeadLifetimes Γ))[n]'(by omega)) τ_p := by
    simp only [List.getElem_map]
    have hn := hW n (by omega)
    exact .trans (BC.SubtypeM.endDeadLifetimes hdead _ hn.1 hn.2 ∅ .regular).2 hkill
  have hh : HideCtx Γ γss.flatten :=
    ⟨by rw [← hH]; exact hlive, by rw [← hH]; exact hfrz, by rw [← hH]; exact hcons⟩
  have hinvB := hi.equiv hh.le_base hh.base_le
  obtain ⟨Ω₁, hr₁, hinv₁, hto₁, hpA₁, hhid₁, hanc₁, hfr₁, hout₁⟩ :=
    fold_hide_pinsA η.injective hh hinvB (hend hHe) (· ∈ γss.flatten)
  have hdvp₁ : Env.DeadVisiblePinned γss.flatten Ω₁ := fun π ℓ α₀ τ_p_0 τ_p v_c h₁ h₂ h₃ =>
    hpA₁ π ℓ α₀ τ_p_0 τ_p v_c h₁ h₂ h₃
  have hη₁ : Ω₁.toBCWithSymbolicIds η = E.toBCWithSymbolicIds η := by
    simp only [Env.toBCWithSymbolicIds, hto₁]
  rw [← hη₁] at hacc hwrite
  subst hH hΓ
  obtain ⟨Ω₂, hr₂, hinv₂, hsub₂, ⟨-, -, -, -, -, hvf₂⟩, hout₂, hanc₂, hhid₂, hsubA₂⟩ :=
    reorganization_forget_hide_core_write η hh hinv₁ hdvp₁ hacc hlenPi hlenγ hlenτ' hlenυ₁ hlenυ₂
      h0' hsteps' hfolds hnd hβ hkill' hforg hwrite hvalid
  have hall₂ : BC.Env.ValidLifetimes (Γ.kill γss.flatten.toFinset)
      (E_r.substSymbolicIds η.symm) := by
    intro x τ hq
    obtain ⟨q', hq', hqe⟩ := List.mem_map.mp hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
    exact (allValidLifetimes_substSymbolicIds η.symm _ q'.2).mpr (hvalid q'.1 q'.2 hq')
  have hv₁ : ∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    hfr₁.1 Γ₀ hv
  have hv₂ : ∀ b ∈ Ω₂.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ :=
    hvf₂ Γ₀ hv₁
  obtain ⟨Ω₃, ν₃, hr₃, hinv₃, hν₃, hagree₃, hres₃, hv₃, hft₃, hk₃, hN₃, hR₃⟩ :=
    runtime_subtype_framed_pullback (Γ₀ := Γ₀) S η hagree hinv₂ hv₂ hsub₂ hall₂
  /- round m262B: the N half — the pins keep the frames below and the anchor pairs; the forget's
     core write adds the pairs `(β, γ)` onto the newly hidden lifetimes `γ` (live, not frozen, not
     hidden before: member lifetimes, `Env.NCarryR_m262B.of_step_m262B`); then the retargeting -/
  rw [hh.kill_frozen] at hN₃ hR₃
  have hNR₂ : Env.NCarryR_m262B D Γ.frozen E Ω₂ := by
    have hfzB : Γ.frozen ⊆ (hideBase Γ γss.flatten).frozen := by rw [hh.base_frozen]
    refine (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout₁) hanc₁).trans
      (Env.NCarryR_m262B.of_step_m262B (G := γss.flatten.toFinset) hfzB
        (by simpa only [Env.consAnonList_nil] using hinv₁.outerUnexposed)
        (by simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf)
        (fun _ _ h => h.of_outFrames_eq hout₂)
        (fun q hq => (hsubA₂ q hq).imp_right List.mem_toFinset.mpr) fun γ hγ => ?_)
    have hγ' := List.mem_toFinset.mp hγ
    have hl : γ ∈ (hideBase Γ γss.flatten).live :=
      hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ'))
    refine ⟨hl, fun hf => ?_, fun hhd => ?_⟩
    · rw [hh.base_frozen] at hf
      have hm : γ ∈ γss.flatten.toFinset ∩ Γ.frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ', hf⟩
      rw [hh.notFrozen] at hm
      exact Finset.notMem_empty γ hm
    · have hhw₁ : Env.HiddenWf (hideBase Γ γss.flatten) Ω₁ := by
        simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf
      exact hhw₁.not_live γ hhd hl
  have hle : BC.Ctx.Le (Env.hctx (hideBase Γ γss.flatten).thaw Ω₁)
      (Env.hctx (Γ.kill γss.flatten.toFinset).thaw Ω₂) := by
    refine Env.hctx_le (BC.Ctx.Le.thaw_extend_of_live (fun c hc => ?_) fun x hx => ?_)
      fun _ _ h _ => .inl (hanc₂ _ h)
    · exact BC.LftCtx.mem_extend_nil_constraints.mp hc
    · rcases hx with hx | hx
      · exact .inl ((BC.LftCtx.extend_nil_live _ _ x).mpr (.inl hx))
      · rcases (hhid₂ x).mp hx with hx | hx
        · exact .inr hx
        · exact .inl ((BC.LftCtx.extend_nil_live _ _ x).mpr (.inr hx))
  have hX : ∀ x ∈ E.hidden, x ∉ (hideBase Γ γss.flatten).live := by
    simpa only [Env.consAnonList_nil] using hinvB.hiddenWf.not_live
  have heq : DirectReorg D Δ Γ E (hideBase Γ γss.flatten) E := .equiv hh.le_base hh.base_le rfl
  /- round m342B: the reach-tracked carry — Reorg-Equiv (context weakened), the pins (frames below
     kept), the forget's core write (`Env.RCarryF_m297A.of_hide_m297A` at `G = γ⃗`: new anchor
     pairs onto and new hidden lifetimes in `γ⃗`), then the Reorg-Subtype -/
  have hnlE : ∀ x ∈ E.hidden, x ∉ Γ.live := by
    simpa only [Env.consAnonList_nil] using hi.hiddenWf.not_live
  have hleE : BC.Ctx.Le (Env.hctx Γ.thaw E) (Env.hctx (hideBase Γ γss.flatten).thaw E) :=
    Env.hctx_le_mono (BC.Ctx.Le.thaw (BC.Ctx.Le.of_lftCtxLe hh.le_base hh.base_le)) hnlE hX
  have hhw₁ : Env.HiddenWf (hideBase Γ γss.flatten) Ω₁ := by
    simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf
  have hRF : ∀ L : Finset Lifetime,
      Env.RCarryF_m297A D Δ L Γ E (Γ.kill γss.flatten.toFinset) Ω₂ := fun L =>
    ((Env.RCarryF_m297A.of_outFrames rfl (fun _ h => h) (fun _ h => h) hleE).trans
      (Env.RCarryF_m297A.of_outFrames hout₁ (fun q hq => (hanc₁ q).mp hq)
        (fun a ha => by rwa [hhid₁] at ha)
        (Env.hctx_le_of_anchors (fun a ha => by rwa [hhid₁] at ha)
          fun q hq => (hanc₁ q).mpr hq))).trans
      (Env.RCarryF_m297A.of_hide_m297A hinv₁ hout₂ (G := γss.flatten.toFinset)
        (fun γ hγ => hh.base_live.mpr (hh.live hγ))
        (fun γ hγ hf => by
          rw [hh.base_frozen] at hf
          have hm : γ ∈ γss.flatten.toFinset ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hγ, hf⟩
          rw [hh.notFrozen] at hm
          exact Finset.notMem_empty γ hm)
        (fun γ hγ hhd => hhw₁.not_live γ hhd (hh.base_live.mpr (hh.live hγ)))
        (fun q hq => (hsubA₂ q hq).imp_right List.mem_toFinset.mpr)
        (fun a ha => ((hhid₂ a).mp ha).imp_right List.mem_toFinset.mpr) hle)
  refine ⟨Ω₃, ν₃, Reorg.head heq
    (hr₁.trans (hr₂.trans hr₃)), hinv₃, hν₃, hagree₃, hres₃, hv₃, ?_, fun L hL hΦ hP3 hTF => ?_,
    hNR₂.trans hN₃, fun L hL => ((hRF L).toR).trans (hNR₂.mono hL) (hR₃ L hL)⟩
  · rw [hh.kill_frozen] at hft₃
    rw [← hout₁, ← hout₂]
    exact hft₃
  · have hL' : ∀ k, L k ⊆ (Γ.kill γss.flatten.toFinset).frozen := by
      rw [hh.kill_frozen]
      exact hL
    /- Round m55A: the pins and the forget's core write keep the frames below the current one
       (`hout₁`, `hout₂`), so P3-X is kept; the former row `p3ReorgRun` is not needed here. -/
    obtain ⟨hk₃', hP3', hTF'⟩ := hk₃ L hL' hΦ ((hP3.of_outFrames_eq hout₁).of_outFrames_eq hout₂)
      ((hTF.of_outFrames_eq hout₁).of_outFrames_eq hout₂)
    refine ⟨(((Env.KillCarry.of_lftCtxLe hi hh.le_base hX).trans
      (Env.KillCarry.of_outFrames_eq hout₁ (fun a ha => by rwa [hhid₁] at ha)
        fun q hq => (hanc₁ q).mpr hq)).trans
      (Env.KillCarry.of_outFrames_ctx hout₂ hle hanc₂
        fun π ℓ α₀ τ_p_0 τ_p w hd hr hex hh' hn => ?_)).trans hk₃', hP3', hTF'⟩
    /- a caller subject whose initial lifetime the forget hides: as in `runtime_fold_framed` -/
    have hnf : α₀ ∉ (hideBase Γ γss.flatten).frozen := fun hf => by
      rw [hh.base_frozen, ← hh.kill_frozen] at hf
      exact hinv₂.hiddenWf.not_live α₀ (by simpa only [Env.consAnonList_nil] using hh')
        ((Γ.kill γss.flatten.toFinset).frozenLive hf)
    have h := hinv₁.fksDead_of (held := []) (by simpa only [Env.consAnonList_nil] using hr)
      (.inr ⟨by simpa only [Env.consAnonList_nil] using Env.outsideCurFrame_of_depth hd,
        fun hm => (Finset.mem_union.mp hm).elim hnf fun hm' =>
          hn (by simpa only [Env.consAnonList_nil, List.mem_toFinset] using hm')⟩)
      (by simpa only [Env.consAnonList_nil] using hex) (Nat.zero_le _)
    simp only [Env.consAnonList_nil] at h
    exact HasType.mono (Env.hctx_le_thaw _ _) h

theorem callee_runtime_direct
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Ξ Ξ' : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved E : Env} {Ω Ω' : BC.Env}
    {ν₀ ν : SymbolicId → SymbolicId} {S : Finset SymbolicId}
    (η : Equiv.Perm SymbolicId) (θ : SymbolicId → SymbolicId)
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D f_d.tyVarCtx → (τ.subst σ).WellFormed D Δ.toBC)
    (hΓ₀ : Γ₀.frozen ⊆ Γ.live)
    (hθ : Function.Injective θ)
    (himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ S)
    (hη : NamespaceAgrees S ν₀ η)
    (havoid : ∀ s, η (θ s) ∉ S.image ν₀)
    (hν : Function.Injective ν) (hagree : NamespaceAgrees S ν₀ ν)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (hi : Env.SimInvariant D Δ (liftContext Γ Ξ σ.applyLft) [] E)
    (hb : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) (runtimeSourceEnv η θ σ Ω))
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (he : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ Ω_a',
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ∧
      BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
      PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
        (liftContext Γ Ξ' σ.applyLft) Ω_a' ν₀ S := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hX : ∀ x ∈ E.hidden, x ∉ (liftContext Γ Ξ σ.applyLft).live := by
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
  have hf₀ : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
    fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hΓ₀ ha)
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
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ σ.applyLft) Ω_a' ν₀ S := by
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
    refine ⟨E_a, ?_, hb', (runtime_conditional_framed S b hi hν hv
      hga haa hcv hl'' (htw'.substSymbolicIds (↑η)) hwrite').rebase hagree⟩
    cases b with
    | false => exact .single (.addIfThenElseFalse hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
    | true => exact .single (.addIfThenElseTrue hga haa hcv hl''
        (htw'.substSymbolicIds (↑η)) hwrite' rfl)
  have hsubtype {Ω' : BC.Env} (hs : BC.Env.Subtype D f_d.tyVarCtx Ξ Ω Ω')
      (hvalid : BC.Env.ValidLifetimes Ξ Ω') :
      ∃ Ω_a',
        BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          (liftContext Γ Ξ σ.applyLft) Ω_a' ∧
        BC.Env.LayoutEquivalent D Ω_a' (runtimeSourceEnv η θ σ Ω') ∧
        PreparedReorgFrameResult D Δ Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
          (liftContext Γ Ξ σ.applyLft) Ω_a' ν₀ S := by
    have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
    have hsθ := envSubtype_renameSymbolicIds θ hD hwΩ hs
    have hsraw := envSubtype_subst hD f_d.typeVars.toFinset hm
      (type_variable_forget_support f_d) (type_variable_names_support f_d)
      (callee_type_variable_forgettable hD hσty hw hl hf
        (fun _ hc => liftContext_caller_constraint hc))
      (callee_type_variable_wellFormed hσty hw) htypes
      (fun p hp => (hwθ p hp).toWF) hsθ
    have hsB := envSubtype_renameSymbolicIds (↑η) hD (env_wellFormed_subst hσ hwθ) hsraw
    have hvalidB : BC.Env.ValidLifetimes (liftContext Γ Ξ σ.applyLft)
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
      (runtime_subtype_framed S hi hν hv hsactual hvalidB).rebase hagree⟩
  cases he with
  | @fold p π τ τ' γs hacc hfold hlive hfr hcon hend' hwrite hΓ hvalid =>
      by_cases hγ : γs = []
      · subst hγ
        rw [hΓ, List.toFinset_nil, killSet_emptyset_eq] at hvalid ⊢
        exact hsubtype (bcEnvSubtype_of_access_write hacc hwrite
          (bcFold_nil_subtype hfold (envAccess_wellFormed hwΩ hacc).arityOk)) hvalid
      · /- The source step instantiated (`callee_foldStep`), renamed by `η`, taken along `hb`
           (`directReorg_fold_layoutEquivalent`), and simulated (`runtime_fold_framed`). -/
        subst Ξ'
        have hwsub : ∀ q ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
            q.2.WellFormedV D Δ.toBC := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          exact subst_wellFormedV_of_full hσ _ ((hwΩ t ht).substSymbolicIds θ)
        have hstep := (callee_foldStep hD hσlft hσty hfallback hfresh hsig hw hl heargs hf hwΩ
          hacc hfold hlive hfr hcon hend' hwrite hvalid).renameSymbols (↑η) hD hwsub
        obtain ⟨E_r, hstep', hlayE⟩ := directReorg_fold_layoutEquivalent hD hb
          (actual_source_wellFormed hi ν) hws hstep
        have hne : γs.map σ.lft ≠ [] := fun he => hγ (List.map_eq_nil_iff.mp he)
        exact ⟨E_r, .single hstep'.toDirectReorg, hlayE,
          (runtime_fold_framed S hi hν hv hne hstep').rebase hagree⟩
  | @unfold p π T αs τs T_d γs ha hd hone hfreshγ hΓ hwrite =>
      /- The source step instantiated (as in `callee_directReorg`), renamed by `η`, and taken
         up to layout equivalence along `hb`. -/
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
      have ha_rt : BC.Env.PlaceProj (liftContext Γ Ξ σ.applyLft) (runtimeSourceEnv η θ σ Ω) p .mut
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
          (liftContext Γ Ξ σ.applyLft).lifetimes := by
        refine ⟨by rw [List.length_map, hfreshγ.1], ?_, ?_⟩
        · exact hfreshγ.2.1.map_on
            (fun x hx y hy he => hfresh.1 x y (hnotsig x hx) (hnotsig y hy) he)
        · apply Finset.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
          have hl' := (liftContext_source_live_iff hσlft hfresh hsigLive γ).mp
            ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx₂)
          have hm' : γ ∈ γs.toFinset ∩ Ξ.lifetimes := Finset.mem_inter.mpr
            ⟨List.mem_toFinset.mpr hγ, (BC.LftCtx.mem_lifetimes_iff_live Ξ).mpr hl'⟩
          rw [hfreshγ.2.2] at hm'
          exact Finset.notMem_empty γ hm'
      have hΓ₀l : ∀ a ∈ Γ₀.frozen, a ∈ (liftContext Γ Ξ σ.applyLft).lifetimes :=
        fun a ha => BC.LftCtx.live_sub_lifetimes _ a ((liftContext_live _ _ _ _).mpr (.inl (hΓ₀ ha)))
      rw [liftContext_extend_nil]
      exact ⟨E_r, .single (.unfold haa hd hone hfresh' rfl hwE'), hlayE,
        (runtime_unfold_framed S hD hi hν hv hΓ₀l haa hd hone hfresh' hwE').rebase hagree⟩
  | @forgetMutBorrow p π β τ_p τ_c n Pis γss κs υs υs' H hacc hlenPi hlenγ hlenτ hlenυ hlenυ'
      h0 hH hsteps hnd hHlive hHfr hβ hcons hHlif hend' hkill hforg hwrite hΓ hvalid =>
      by_cases hHe : H = ∅
      · subst hHe
        rw [hΓ, killSet_emptyset_eq] at hvalid ⊢
        have hτc : τ_c.ArityOk D := by
          have h := (envAccess_wellFormed hwΩ hacc).arityOk
          simp only [BC.Ty.ArityOk] at h
          exact h.2
        exact hsubtype (bcForget_nil_envSubtype hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps
          hkill hforg hwrite hD hτc) hvalid
      · /- The source step instantiated (`callee_forgetStep`), renamed by `η`, taken along `hb`
           (`BCForgetStep.layoutEquivalent`), and simulated (`runtime_forget_framed`). -/
        subst Ξ'
        have hwsub : ∀ q ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
            q.2.WellFormedV D Δ.toBC := by
          intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
          exact subst_wellFormedV_of_full hσ _ ((hwΩ t ht).substSymbolicIds θ)
        obtain ⟨Ω_s, hstep, hlayS⟩ := callee_forgetStep hD hσlft hσty hfallback hfresh hsig hw hl
          heargs hf hwΩ hacc hlenPi hlenγ hlenτ hlenυ hlenυ' h0 hH hsteps hnd hHlive hHfr hβ hcons
          hHlif hend' hkill hforg hwrite hvalid (θ := θ)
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
          (runtime_forget_framed S hD hi hν hv hHe' hstepE).rebase hagree⟩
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
        (runtime_fresh_framed hi hν hv haa hfresh' (hνavoid s) hwrite').rebase hagree⟩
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
      have hle' := liftContext_le hσlft hfresh
        (fun α ha => hle.1 α (Ξ.frozenLive (hsig α ha))) hle
      have hge' := liftContext_le hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hge
      exact ⟨_, .single (.equiv hle' hge' rfl), hb,
        E, ν, .single (.equiv hle' hge' rfl), hi.equiv hle' hge',
        hν, hagree, rfl, hv, .refl _, fun _ _ _ hP3 hTF => ⟨Env.KillCarry.of_ctxLe
          (BC.Ctx.Le.of_lftCtxLe hle' hge') hX fun x hx hl => hX x hx (hge'.1 x hl), hP3, hTF⟩,
        Env.NCarryR_m262B.refl _ _,
        .ofF_m342 fun _ => Env.RCarryF_m297A.of_ctxLe_m342 (BC.Ctx.Le.of_lftCtxLe hle' hge') hX
          fun x hx hl => hX x hx (hge'.1 x hl)⟩
  | freshLifetime hnew hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α
      have hn : ¬ BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        fun h => hnew.1 ((liftContext_source_live_iff hσlft hfresh
          (fun β hb => Ξ.frozenLive (hsig β hb)) α).mp h)
      have hnew' : (liftContext Γ Ξ σ.applyLft).fresh (σ.applyLft α) := by
        refine ⟨hn, fun hf => hn ((liftContext Γ Ξ σ.applyLft).frozenLive hf), ?_⟩
        intro c hc
        have hc' := (liftContext Γ Ξ σ.applyLft).liveValid c hc
        exact ⟨fun he => hn (he ▸ hc'.1), fun he => hn (he ▸ hc'.2)⟩
      rw [liftContext_addLive]
      obtain ⟨E₂, hr₂, hi₂, hto₂, hv₂, hfr₂, hαX, -, hk₂, hX₂, hT₂, hN₂, hR₂⟩ :=
        callee_hiddenAway (β := α) hfull hsig hi hv hf₀
          (fun h => hnew.2.1 (hsig α h))
      have hE : E₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto₂]
      exact ⟨_, .single (.freshLifetime hnew' rfl rfl), hb,
        E₂, ν, hr₂.trans (.single (.freshLifetime hnew' rfl rfl)), hi₂.addLive hnew' hαX,
        hν, hagree, hE, hv₂, hfr₂,
        fun _ hL _ hP3 hTF => ⟨(hk₂ _ _ hL).trans (Env.KillCarry.addLive hi₂ hnew' hαX),
          /- round m55A: `callee_hiddenAway`'s own P3-X transport; Reorg-FreshLifetime keeps the
             environment -/
          hX₂ _ _ hL hP3, hT₂ _ _ hL hTF⟩, hN₂,
        /- round m342B: the renaming of hidden lifetimes away, then the fresh lifetime
           (`Env.RCarryF_m297A.addLive_m342`) -/
        fun L hL => (hR₂ L hL).trans (hN₂.mono hL)
          (Env.RCarryF_m297A.addLive_m342 hi₂ hnew' hαX).toR⟩
  | addConstraint ha hb' hΓ hΩ =>
      subst Ξ'; subst Ω'
      rename_i α β
      have ha' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft α) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨α, ha, rfl⟩)
      have hb'' : BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft β) :=
        (liftContext_live _ _ _ _).mpr (Or.inr ⟨β, hb', rfl⟩)
      have hcontext : liftContext Γ (Ξ.addConstraint ⟨α, β⟩) σ.applyLft =
          (liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩ := by
        apply BC.LftCtx.ext
        · rfl
        · rfl
        · simp [liftContext, BC.LftCtx.substLifetimes, BC.LftCtx.addConstraint,
            BC.LftConstraint.substLifetimes]
      have hi_same : Env.SimInvariant D Δ
          ((liftContext Γ Ξ σ.applyLft).addConstraint ⟨σ.applyLft α, σ.applyLft β⟩)
          [] E := by
        let Γ_l := liftContext Γ Ξ σ.applyLft
        let Γ' := Γ_l.addConstraint ⟨σ.applyLft α, σ.applyLft β⟩
        have hctx : BC.Ctx.Le Γ_l Γ' := BC.Ctx.Le.addConstraint ⟨_, _⟩
        have hfctx : BC.Ctx.Le Γ_l.frozenOnly Γ'.frozenOnly := by
          constructor
          · intro c hc
            obtain ⟨hs, hl, ho⟩ := BC.LftCtx.mem_constraints_frozenOnly.mp hc
            exact .assum (BC.LftCtx.mem_constraints_frozenOnly.mpr ⟨hs, hl, hctx.lftLe ho⟩)
          · intro γ hn
            exact .dead rfl hn
        have hdead : ∀ γ, BC.LftDead Γ' γ → BC.LftDead Γ_l γ := by
          intro γ hd
          cases hd with
          | emptyDead h => exact .emptyDead h
          | dead h hn => exact .dead h hn
        exact hi.mono hctx (fun _ h => h) (fun _ hd => hdead _ hd) (fun _ h => h)
          (fun ht => BC.Ty.AllFrozen.mono (Γ := Γ_l) (fun _ h => h)
            (hi.core.wellFormedAndLive.tyVarsWf.frozen ht))
          (fun hc => by
            obtain ⟨τ, ht, hf⟩ := hi.core.wellFormedAndLive.tyVarsWf.forget hc
            exact ⟨τ, ht, hf.mono hfctx⟩)
          (hi.hiddenWf.of_live (fun _ h => h))
      rw [hcontext]
      exact ⟨_, .single (.addConstraint ha' hb'' rfl rfl), hb,
        E, ν, .single (.addConstraint ha' hb'' rfl rfl), hi_same,
        hν, hagree, rfl, hv, .refl _, fun _ _ _ hP3 hTF => ⟨Env.KillCarry.of_ctxLe
          (BC.Ctx.Le.addConstraint ⟨_, _⟩) hX hX, hP3, hTF⟩, Env.NCarryR_m262B.refl _ _,
        .ofF_m342 fun _ => Env.RCarryF_m297A.of_ctxLe_m342 (BC.Ctx.Le.addConstraint ⟨_, _⟩) hX hX⟩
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
            fun h => he (off_signature_subst_unique hσlft hfresh ha h)
          simp only [ρ', if_neg hn, hfixed γ he]
      have hcaller : ∀ γ ∈ Γ.live, ρ' γ = γ := by
        intro γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfresh.2 α ha).1 (h ▸ hγ)
        exact if_neg hn
      have hargs : ∀ τ ∈ τs, ∀ γ ∈ τ.fullLifetimes, ρ' γ = γ := by
        intro τ hτ γ hγ
        have hn : γ ≠ σ.applyLft α := fun h => (hfull α ha).1 τ hτ (h ▸ hγ)
        exact if_neg hn
      have hnot' : σ.applyLft α ∉ (liftContext Γ Ξ σ.applyLft).frozen := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (hfresh.2 α ha).1 h
        · obtain ⟨γ, hγ, he⟩ := Finset.mem_image.mp h
          exact hnot ((off_signature_subst_unique hσlft hfresh ha he) ▸ hγ)
      have hmap' : ρ' (σ.applyLft α) = σ.applyLft β := by simp only [ρ', if_pos rfl]
      have hfix' : ∀ γ ≠ σ.applyLft α, ρ' γ = γ := fun γ hn => if_neg hn
      have hfixFrozen : ∀ γ ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' γ = γ :=
        fun γ hγ => hfix' γ (fun he => hnot' (he ▸ hγ))
      have heq' : BC.LftEq (liftContext Γ Ξ σ.applyLft)
          (some (σ.applyLft α)) (some (σ.applyLft β)) :=
        ⟨hm.le heq.1, hm.le heq.2⟩
      obtain ⟨E₂, hr₂, hi₂, hto₂, hv₂, hfr₂, hαH, hβH, hk₂, hX₂, hT₂, hN₂, hR₂⟩ :=
        callee_hiddenAway (β := β) hfull hsig hi hv hf₀ ha
      have hH := collapse_fixesHidden (Ω := E₂) hmap' hfix' hαH hβH
      have hE : E₂.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto₂]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi₂ hν hf₀ hv₂ (hE ▸ hb)
          (hi₂.substLifetimes_of_collapse ρ' hmap' heq' hfix' hfixFrozen hαH hβH Env.exposedSubstBack_m258B
            (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ' (.of_collapse hmap' heq' hfix') hi₂
              fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))
            (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ' (.of_collapse hmap' heq' hfix') hi₂
              fun η hη y he => hH.2 η hη y (he.trans (hH.1 η hη)))) hfixFrozen
          (hi₂.hidden_image_not_frozen_of_collapse hfix' hαH)
          (.collapseLifetimes hmap' heq' hnot' hfix' hαH hβH rfl rfl)
          (.collapseLifetimes hmap' heq' hnot' hfix' rfl rfl)
          (fun _ hL => Env.KillCarry.collapse hmap' heq' hnot' hfix' hαH hβH hi₂ hL)
          (fun _ _ hp => hp.substLifetimes_m262B ρ' (collapse_tracked_m55A hi₂ hnot' hαH hfix'))
          /- round m315B: the tracked-free fact across the collapse (`collapse_m315B`); its
             named hypothesis — member freedom of the collapsed `σ α` when its image `σ β` is
             tracked (then frozen, hence live, so `σ α` is live: a member lifetime) — is owed by
             the row `Env.WalkOpen.walkCarry_m139A` (T3 (i), shape (a) of `Env.TFOpenAt_m315B`) -/
          (fun L hL ht => ht.collapse_m315B hfix' (fun hex => by
            obtain ⟨k, hk, -⟩ := hex
            rw [hmap'] at hk
            have hlive : σ.applyLft α ∈ (liftContext Γ Ξ σ.applyLft).live :=
              BC.LftLe.live heq'.2 ((liftContext Γ Ξ σ.applyLft).frozenLive (hL k hk))
            exact Env.WalkOpen.residue_TODO (.walkCarry_m139A (.inl ⟨liftContext Γ Ξ σ.applyLft,
              hi₂, fun _ a ha => by
                rw [Finset.mem_singleton] at ha
                subst ha
                exact Finset.mem_sdiff.mpr ⟨hlive, hnot'⟩, fun _ => rfl, rfl⟩))))
          /- round m262B: the collapse moves `σ α` only, which is not frozen, not hidden, and
             live when its image is (`BC.LftLe.live`): a member lifetime -/
          (Env.NCarryR_m262B.substLifetimes_moveMembers_m262B subset_rfl
            (by simpa only [Env.consAnonList_nil] using hi₂.outerUnexposed)
            (by simpa only [Env.consAnonList_nil] using hi₂.hiddenWf)
            (fun y hy => hfix' y fun he => hαH (he ▸ hy)) hfixFrozen
            (fun a hne hlive => by
              have ha' : a = σ.applyLft α := Classical.byContradiction fun h => hne (hfix' a h)
              subst ha'
              rw [hmap'] at hlive
              exact ⟨BC.LftLe.live heq'.2 hlive, hnot', hαH⟩)
            fun a hne => by
              have ha' : a = σ.applyLft α := Classical.byContradiction fun h => hne (hfix' a h)
              subst ha'
              rw [hmap']
              exact hβH)
          /- round m342B: the reach-tracked carry across the collapse (`collapse_m297A`) -/
          (fun L hL => (Env.RCarryF_m297A.collapse_m297A hmap' heq' hnot' hfix' hαH hβH hi₂
            hL).toR)
      rw [hE] at hbc
      exact ⟨E_a, hbc, hrel,
        (hrt.prefix hr₂ hfr₂ (fun L hL => hk₂ L _ hL) (fun L hL => hX₂ L _ hL)
          (fun L hL => hT₂ L _ hL) hN₂ hR₂).rebase hagree⟩
  | @substLifetimes ρ hinj hfixed hΓ hΩ =>
      subst Ξ'; subst Ω'
      obtain ⟨ρ', hinj', hcomm, hcaller, hargs, -⟩ :=
        exists_renaming_lift_framed hσlft hfresh hfull hinj
          (fun α ha => hfixed α (hsig α ha))
      have hfixLift : ∀ α ∈ (liftContext Γ Ξ σ.applyLft).frozen, ρ' α = α := by
        intro α ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact hcaller α ha
        · obtain ⟨β, hb, rfl⟩ := Finset.mem_image.mp ha
          rw [hcomm β, hfixed β hb]
      obtain ⟨E_a, hbc, hrel, hrt⟩ :=
        runtimeSource_lifetime_step (↑η) θ S hD hws hcomm hcaller
          (typeVariables_rename_fixed hσty hfallback hargs) hi hν hf₀ hv hb
          (hi.substLifetimes_of_injective ρ' hinj' hfixLift Env.exposedSubstBack_m258B
            (hp3f := fun _ => Env.SimInvariant.outerSubstLoans_m98I ρ' (.of_injective hinj') hi
              (.of_injective hinj' _))
            (hplf := fun _ => Env.SimInvariant.outerSubstPromise_m98I ρ' (.of_injective hinj') hi
              (.of_injective hinj' _))) hfixLift
          (hi.hidden_image_not_frozen_of_injective hinj' hfixLift)
          (.substLifetimes hinj' hfixLift rfl rfl) (.substLifetimes hinj' hfixLift rfl rfl)
          (fun _ hL => Env.KillCarry.substLifetimes ρ' hinj' fun k a ha => hfixLift a (hL k ha))
          (fun _ hL hp => hp.substLifetimes_fix_m262B hinj' fun k a ha => hfixLift a (hL k ha))
          (fun _ hL ht => ht.substLifetimes_fix_m315B hinj' fun k a ha => hfixLift a (hL k ha))
          (Env.NCarryR_m262B.substLifetimes_fix_m262B hinj' hfixLift)
          (Env.RCarryB_m342.substInj_m342 ρ' hinj' hfixLift)
      exact ⟨E_a, hbc, hrel, hrt.rebase hagree⟩
  | endLifetimes hg hend hfinish hΓ =>
      subst Ξ'
      rename_i Alpha
      have hwθ := env_wellFormed_substSymbolicIds θ hwΩ
      have hgroup := liftContext_noOutliveFrozen hσlft hfresh hsig hg
      have hendθ := hend.substSymbolicIdsRec hD (fun p hp => (hwΩ p hp).toL)
        (fun p hp => (hwΩ p hp).1) θ
      have hendraw : BC.Env.Endable D Δ.toBC
          ((liftContext Γ Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) := by
        intro x τ hp
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
        exact callee_endable_subst hD hσlft hσty hfallback hfresh hsig hg
          hw hl heargs hf (hwθ q hq).toLayout (hendθ q.1 q.2 hq)
      have hfinishθ := hfinish.substSymbolicIds θ
      have hfinishraw : BC.Env.EndLifetimes D
          ((liftContext Γ Ξ σ.applyLft).kill (Alpha.image σ.applyLft))
          (substEnv σ (Ω.substSymbolicIds θ)) (substEnv σ (Ω'.substSymbolicIds θ)) := by
        exact map_source_relation
          (P := fun v => v.ArityOk D ∧ v.WellFormedLayout D f_d.tyVarCtx)
          (fun _ _ hs ha => ⟨hs.1,
            callee_endLifetimes_subst hD hσlft hσty hfallback hfresh hsig hg hw hl hcl _ hZ
              ha.1 ha.2 hs.2⟩)
          hfinishθ (fun p hp => ⟨(hwθ p hp).arityOk, (hwθ p hp).toLayout⟩)
      have hendB := hendraw.substSymbolicIdsRec hD
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).toL)
        (fun p hp => (env_wellFormed_subst hσ hwθ p hp).1) (↑η)
      have hfinishB := hfinishraw.substSymbolicIds (↑η)
      have hendactual := hb.symm.endable hD hws (actual_source_wellFormed hi ν) hendB
      have hfinishactual := hb.endLifetimes_left hfinishB
      have hrt := runtime_end_framed (Φ := Φ) S hi hν hf₀ hv hgroup hendactual hfinishactual
      have hbc : BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft) (E.toBCWithSymbolicIds ν)
          ((liftContext Γ Ξ σ.applyLft).endLifetimes (Alpha.image σ.applyLft))
          (runtimeSourceEnv η θ σ Ω') :=
        .single (.endLifetimes hgroup hendactual hfinishactual rfl)
      have hresult := And.intro hbc (And.intro (BC.Env.LayoutEquivalent.refl (D := D)
        (runtimeSourceEnv η θ σ Ω')) (hrt.rebase hagree))
      rw [← liftContext_killSet hσlft hfresh hsig hg]
      exact ⟨_, hresult⟩

end BorrowCheck.LLBCA.Call
