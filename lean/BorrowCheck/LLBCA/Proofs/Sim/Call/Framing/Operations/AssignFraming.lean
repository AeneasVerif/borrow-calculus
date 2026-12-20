module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.RvalueFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Assign.Assign
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Keep the actual destination value anonymously and install the held result.
Locality is checked in the full held environment, not the potentially
ill-linked base environment obtained by dropping the selected result. -/
theorem assign_write_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v old : Value} {π : Path}
    (hinv : Env.SimInvariant D Δ Γ [v] Ω)
    (hvars : ∀ b ∈ (Env.consAnon v Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hp : Place Γ Ω p .mut old π) (hwrite : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).outFrames = Ω.outFrames ∧
      (∀ b ∈ (Ω'.pushAnon old).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨i, Q⟩ := π
  have hpHeld := place_mut_lift (held := [v]) hp
  have hwHeld := hwrite.consAnonList (held := [v])
  have hw := hinv.core.wellFormedAndLive.toWellFormed
  have hc : (Env.consAnonList [v] Ω).ClosedCycles := hinv.closedCycles
  have hpath : PathElem.var ∉ Q := place_no_var hw
      hinv.varFrozen hc hpHeld (by simp) (by simp)
  have hout := write_outFrames_current (mutable_place_current hw hc hpHeld) hwHeld
  have hbase := tail_var_frozen hvars
  have hvalue : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ₀ := by
    intro P name w hr
    exact hvars (.anon, v) (by simp [Env.consAnon]) hr
  exact ⟨hout, consAnon_var_frozen
    (read_payloads_var_frozen hbase (place_envRead hp) rfl)
    (write_var_frozen_no_var hbase hwrite hpath hvalue)⟩

/-- Namespaced assignment retains the chosen rvalue's actual caller frames.
The rvalue chooser must itself execute the original runtime and preserve ν. -/
theorem assign_sim_framed_of_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν)
    (hchooseRv : ∀ {τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω →
      (∀ b ∈ Ω.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        FrameTransport Ω.outFrames Ω'.outFrames ∧
        (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω →
          Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUnexposed D L Φ Ω →
          Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
        (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
          Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω')) ∧
        Env.SynStep_m372B Ω (Env.consAnon v Ω') ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
          Env.HeldPinned2 Γ [v] Ω') ∨
        EvalRvAbort D Δ Γ Ω rv)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.assign p rv)) Out)
    (hup_out : ∀ r Γ' Ω_r', BC.Outcome.state r Γ' Ω_r' ∈ Out →
      ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds ν) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      Env.SynStep_m372B Ω Ω' ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  let P := fun E : Env => FrameTransport Ω.outFrames E.outFrames ∧
    (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ E) ∧
    (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ E) ∧
    (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ E) ∧
    (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ E) ∧
    Env.SynStep_m372B Ω E ∧
    (∀ p ∈ E.anchors, p ∈ Ω.anchors) ∧
    ∀ b ∈ E.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
  have hchoose : ∀ {τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω → P Ω →
      (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω rv := by
    intro τ Ω_r' hbc hsymrv hi hP
    rcases hchooseRv hbc hsymrv hi hP.2.2.2.2.2.2.2 with
      ⟨Ω', v, he, hi', hb, ht, hout, hk, hX, hN, hR, hSy, hv, hp, hp2⟩ | habort
    · have hA : ∀ q ∈ (Env.consAnon v Ω').anchors, q ∈ Ω.anchors :=
        Env.anchors_sub_of_folds_m262B (by simpa only [Env.consAnonList] using hi'.hiddenWf.1)
          (EvalRv.folds_mem hi.core.wellFormedAndLive.toWellFormed hi.closedCycles he)
          (EvalRv.hidden_mem hi.core.wellFormedAndLive.toWellFormed hi.closedCycles he)
      exact Or.inl ⟨Ω', v, he, hi', hp, hp2, hb, ht, hP.1.trans hout,
        fun L Φ Ξ => (hP.2.1 L Φ Ξ).trans (hk L Φ Ξ), fun L Φ h => hX L Φ (hP.2.2.1 L Φ h),
        fun L Φ h => hN L Φ (hP.2.2.2.1 L Φ h),
        fun L Ξ => (hP.2.2.2.2.1 L Ξ).trans (hR L Ξ), hP.2.2.2.2.2.1.trans hSy,
        fun q hq => hP.2.2.2.2.2.2.1 q (hA q hq), hv⟩
    · exact Or.inr habort
  have hfinish : ∀ {Ω_i Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω_i → P (Env.consAnon v Ω_i) →
      Place Γ Ω_i p .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
    intro Ω_i Ω' p v old π hi hP hp hw
    obtain ⟨hout, hv⟩ := assign_write_framed hi hP.2.2.2.2.2.2.2 hp hw
    have hup_eq : (Ω'.pushAnon old).upConstraints = (Env.consAnon v Ω_i).upConstraints := by
      cases hw with | base _ _ hΩ' => subst hΩ'; simp [Env.pushAnon, Env.consAnon]
    exact ⟨hP.1.trans (.of_outFrames_eq hout), fun L Φ Ξ => (hP.2.1 L Φ Ξ).trans
      (Env.KillCarry.of_outFrames_folds hout (fun f =>
        (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff) (by rw [hup_eq])),
      fun L Φ h => (hP.2.2.1 L Φ h).of_outFrames_eq hout,
      fun L Φ h => (hP.2.2.2.1 L Φ h).of_outFrames_eq hout,
      fun L Ξ => (hP.2.2.2.2.1 L Ξ).trans (EvalRv.rCarryF_folds_m342 (Ω := Env.consAnon v Ω_i) hout
        (fun f => (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff) L Ξ hup_eq),
      hP.2.2.2.2.2.1.trans (Env.SynStep_m372B.of_outFramesAnc_m372B hout
        (Env.anchors_mem_of_folds fun f hf =>
          (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff.mpr hf)),
      fun q hq => hP.2.2.2.2.2.2.1 q (Env.anchors_mem_of_folds (fun f hf =>
        (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff.mp hf) q hq), hv⟩
  rcases assign_sim_realization2_of_namespace hinj hchoose hfinish rfl hsym
      hinv.core.wellFormedAndLive.declsWf
      hinv Out hbc hup_out ⟨FrameTransport.refl _, fun _ _ _ => Env.KillCarry.refl _ _, fun _ _ h => h,
        fun _ _ h => h, fun _ _ => Env.RCarryF_m297A.refl _ _, Env.SynStep_m372B.refl _,
        fun _ h => h,
        hvars⟩ with
    ⟨Ω', he, hi, hup', hhid', -, hm, hout, hk, hX, hN, hR, hSy, hA, hv⟩ | habort
  · exact Or.inl ⟨Ω', he, hi, hup', hhid', hm, hout, hk, hX, hN, hR, hSy, hA, hv⟩
  · exact Or.inr habort

/-- Extend the input namespace only on finite required support, then realize
all rvalue metadata using a permutation. The runtime remains unchanged. -/
theorem assign_sim_framed_extending_namespace {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν) (S : Finset SymbolicId)
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.assign p rv)) Out)
    (hup_rv : ∀ (η : Equiv.Perm SymbolicId) τ Ω_r',
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) rv τ Ω_r' →
      ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes)
    (hup_out : ∀ r Γ' Ω_r', BC.Outcome.state r Γ' Ω_r' ∈ Out →
      ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ (η : Equiv.Perm SymbolicId) (Ω' : Env),
      (∀ s ∈ S, η s = ν s) ∧
      EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds η) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      Env.SynStep_m372B Ω Ω' ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj (Ω.symbolicIds ∪ S)
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
  have hbcη : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds η)
      (statementWithSymbolicIds η (.assign p rv)) Out := by
    simpa only [hinput, statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self] using hbc
  have hchoose : ∀ {τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω.toBCWithSymbolicIds η) (rvalueWithSymbolicIds η rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω →
      (∀ b ∈ Ω.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω' v, EvalRv D Δ Γ Ω rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ ∧
        FrameTransport Ω.outFrames Ω'.outFrames ∧
        (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω →
          Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUnexposed D L Φ Ω →
          Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
        (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
          Env.RCarryF_m297A D Δ L Ξ Ω Ξ (Env.consAnon v Ω')) ∧
        Env.SynStep_m372B Ω (Env.consAnon v Ω') ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
          Env.HeldPinned2 Γ [v] Ω') ∨
        EvalRvAbort D Δ Γ Ω rv := by
    intro τ Ω_r' hbc hsymrv hi hv
    rw [rvalueWithSymbolicIds_eq_self] at hbc
    exact rvalue_sim_framed_of_permutation η hf hcs hty hbc hsymrv hi hv (hup_rv η τ Ω_r' hbc)
  rcases assign_sim_framed_of_namespace η.injective hchoose hsym hinv hvars hbcη hup_out with
    ⟨Ω', he, hi, hup', hhid', hm, hout, hk, hX, hN, hR, hSy, hA, hv⟩ | habort
  · exact Or.inl
      ⟨η, Ω', fun s hs => hη s (Finset.mem_union_right _ hs), he, hi, hup', hhid', hm, hout,
        hk, hX, hN, hR, hSy, hA, hv⟩
  · exact Or.inr habort

theorem assign_sim_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC (.assign p rv) Out)
    (hup_rv : ∀ τ Ω_r',
      BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r' →
      ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes)
    (hup_out : ∀ r Γ' Ω_r', BC.Outcome.state r Γ' Ω_r' ∈ Out →
      ∀ c ∈ Ω.upConstraints, ∀ γ, BC.LftLe Γ (some c.longer) (some γ) →
      ∀ x τ', (x, τ') ∈ Ω_r'.bindings → γ ∉ τ'.lifetimes) :
    (∃ Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) ∧
      BC.Outcome.state .unit Γ Ω'.toBC ∈ Out ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      Env.SynStep_m372B Ω Ω' ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  have hbc₀ : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds id)
      (statementWithSymbolicIds id (.assign p rv)) Out := by
    simpa only [Env.toBCWithSymbolicIds_id, statementWithSymbolicIds,
      rvalueWithSymbolicIds_eq_self] using hbc
  rcases assign_sim_framed_of_namespace Function.injective_id
      (fun {τ Ω_r'} hrv hsymrv hi hv => by
        rw [rvalueWithSymbolicIds_eq_self, Env.toBCWithSymbolicIds_id] at hrv
        simpa only [Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
          rvalue_sim_framed hf hcs hty hrv hsymrv hi hv (hup_rv τ Ω_r' hrv))
      hsym hinv hvars hbc₀ hup_out
    with ⟨Ω', he, hi, hup', hhid', hm, hout, hk, hX, hN, hR, hSy, hA, hv⟩ | habort
  · exact Or.inl ⟨Ω', he, hi, hup', hhid',
      by simpa only [Env.toBCWithSymbolicIds_id] using hm, hout, hk, hX, hN, hR, hSy, hA, hv⟩
  · exact Or.inr habort

/-- Single-step framed assignment simulation under decoupled `(Γ_bc, Γ_l)`, given both the
    BC rvalue step in `Γ_bc` and its forward transfer in `Γ_l`. -/
theorem assign_sim_framed_step_decoupled {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ_l : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {τ_rv : BC.Ty} {Ω_r₁ : BC.Env} {τ_dest : BC.Ty} {π_dest : BC.Path} {Ω_r₂ : BC.Env}
    (η : Equiv.Perm SymbolicId)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalidη : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds η))
    (hf : Γ₀.frozen ⊆ Γ_l.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hrv_bc : BC.EvalRv D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds η) rv τ_rv Ω_r₁)
    (hrv_l : BC.EvalRv D Δ.toBC Γ_l (Ω.toBCWithSymbolicIds η) rv τ_rv Ω_r₁)
    (hacc_bc : BC.Env.PlaceProj Γ_bc Ω_r₁ p .mut τ_dest π_dest)
    (hdrop_bc : BC.Forgettable D Δ.toBC Γ_bc ∅ false τ_dest)
    (hcompat_bc : BC.Compat D τ_rv τ_dest)
    (hwr_bc : BC.Env.Write Ω_r₁ π_dest τ_rv Ω_r₂) :
    (∃ Ω' : Env,
      EvalStmt D Δ Γ_l Ω n (.assign p rv) (.state .unit Γ_l Ω') ∧
      Env.SimInvariant D Δ Γ_l [] Ω' ∧
      Env.UpIsolated Γ_bc Γ_l Ω' ∧
      BC.Env.ValidLifetimes Γ_bc (Ω'.toBCWithSymbolicIds η) ∧
      Ω'.toBCWithSymbolicIds η = Ω_r₂ ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      Env.SynStep_m372B Ω Ω' ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ_l Ω n (.assign p rv) .abort := by
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hvalid₁ : BC.Env.ValidLifetimes Γ_bc Ω_r₁ := BC.EvalRv.validLifetimes hrv_bc hvalidη
  have hτ_rv_valid : τ_rv.ValidLifetimes Γ_bc := Call.evalRv_value_allValid hD hrv_bc hvalidη
  have hvalid₂ : BC.Env.ValidLifetimes Γ_bc Ω_r₂ := hwr_bc.allValid hvalid₁ hτ_rv_valid
  have hΩ₁_av : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω_r₁.lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    exact (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid₁ x τ hmem) z hzτ)
  obtain ⟨hacc_l, hdest_sub⟩ := hcons.placeProj_env_forward hacc_bc hΩ₁_av (fun _ hc => by cases hc)
  rcases rvalue_sim_framed_of_permutation η hf hcs hty hrv_l hsym hinv hvars (hiso.hup_r' hvalid₁) with
    ⟨Ω₁, v_rv, hrv_ev, hinv₁, hΩ₁_eq, hto_rv, hout₁, hk₁, hX₁, hN₁, hR₁, hSy₁, hv₁, hheld₁, hheld2₁⟩ | habort
  · have hdest_wf : τ_dest.WellFormedL D Δ.toBC :=
      assign_target_wellFormed_of_namespace hinv₁ (hΩ₁_eq.symm ▸ hacc_l)
    have hdest_cl : τ_dest.Closed := by
      have hvalue := hinv₁.core.wellFormedAndLive.bindingsWf (.anon, v_rv)
        (by simp [Env.consAnonList, Env.consAnon])
      have hrv_cl : τ_rv.Closed := by
        rw [← hto_rv]
        exact BC.Ty.ClosedIn.substSymbolicIds η (hvalue.weak hD).toBC_closed
      exact (hcompat_bc.closed_iff hD).mp hrv_cl
    have hdrop_l : BC.Forgettable D Δ.toBC Γ_l ∅ false τ_dest :=
      hcons.forgettable_forward hD hdest_wf hdest_cl hdrop_bc
        (fun z hz hm => hΩ₁_av z hz (hdest_sub hm))
        (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
    let P := fun E : Env => FrameTransport Ω.outFrames E.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ E) ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ E) ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ E) ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ E) ∧
      Env.SynStep_m372B Ω E ∧
      (∀ p ∈ E.anchors, p ∈ Ω.anchors) ∧
      ∀ b ∈ E.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
    have hA₁ : ∀ q ∈ (Env.consAnon v_rv Ω₁).anchors, q ∈ Ω.anchors :=
      Env.anchors_sub_of_folds_m262B (by simpa only [Env.consAnonList] using hinv₁.hiddenWf.1)
        (EvalRv.folds_mem hinv.core.wellFormedAndLive.toWellFormed hinv.closedCycles hrv_ev)
        (EvalRv.hidden_mem hinv.core.wellFormedAndLive.toWellFormed hinv.closedCycles hrv_ev)
    have hP₁ : P (Env.consAnon v_rv Ω₁) :=
      ⟨hout₁, hk₁, hX₁, hN₁, hR₁, hSy₁, hA₁, hv₁⟩
    have hfinish : ∀ {Ω_i Ω' p' v old π},
        Env.SimInvariant D Δ Γ_l [v] Ω_i → P (Env.consAnon v Ω_i) →
        Place Γ_l Ω_i p' .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
      intro Ω_i Ω' p' v old π hi hP hp hw
      obtain ⟨hout, hv⟩ := assign_write_framed hi hP.2.2.2.2.2.2.2 hp hw
      have hup_eq : (Ω'.pushAnon old).upConstraints = (Env.consAnon v Ω_i).upConstraints := by
        cases hw with | base _ _ hΩ' => subst hΩ'; simp [Env.pushAnon, Env.consAnon]
      exact ⟨hP.1.trans (.of_outFrames_eq hout), fun L Φ Ξ => (hP.2.1 L Φ Ξ).trans
        (Env.KillCarry.of_outFrames_folds hout (fun f =>
          (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff) (by rw [hup_eq])),
        fun L Φ h => (hP.2.2.1 L Φ h).of_outFrames_eq hout,
        fun L Φ h => (hP.2.2.2.1 L Φ h).of_outFrames_eq hout,
        fun L Ξ => (hP.2.2.2.2.1 L Ξ).trans (EvalRv.rCarryF_folds_m342 (Ω := Env.consAnon v Ω_i) hout
          (fun f => (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff) L Ξ hup_eq),
        hP.2.2.2.2.2.1.trans (Env.SynStep_m372B.of_outFramesAnc_m372B hout
          (Env.anchors_mem_of_folds fun f hf =>
            (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff.mpr hf)),
        fun q hq => hP.2.2.2.2.2.2.1 q (Env.anchors_mem_of_folds (fun f hf =>
          (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff.mp hf) q hq), hv⟩
    rcases assign_sim_realization_step_of_namespace (Q := fun v Ω' => Env.HeldPinned2 Γ_l [v] Ω')
        (P := P) η.injective
        (Or.inl ⟨Ω₁, v_rv, hrv_ev, hinv₁, hheld₁, hheld2₁, hΩ₁_eq, hto_rv, hP₁⟩)
        (fun hinv₁ hQ hl hr hw => Env.HiddenPinned2W.ofReal
          (Env.HiddenPinned2.assign hinv₁.hiddenPinned2.real hQ hl hr hw))
        hfinish rfl hD hinv
        (by rwa [rvalueWithSymbolicIds_eq_self]) hacc_l hdrop_l hcompat_bc hwr_bc
        (hiso.hup_r' hvalid₂) with
      ⟨Ω', he', hi', hup', hhid', hanc', hbc_eq, hout, hk, hX, hN, hR, hSy, hA, hv⟩ | habort
    · exact Or.inl ⟨Ω', he', hi', hiso.of_anchors_hidden hup' hhid' hanc',
        hbc_eq.symm ▸ hvalid₂, hbc_eq, hout, hk, hX, hN, hR, hSy, hA, hv⟩
    · exact Or.inr habort
  · exact Or.inr (.assignAbort rfl habort rfl)

/-- Framed assignment simulation under decoupled `(Γ_bc, Γ_l)`, extending the namespace on
    finite support `S`, given a BC rvalue transfer `hfwd`. -/
theorem assign_sim_framed_decoupled_of_evalRv_forward {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ_bc Γ_l : BC.LftCtx} {Ω : Env} {n : Nat} {p : BC.Place} {rv : BC.Rvalue}
    {Out : Set BC.Outcome} {ν : SymbolicId → SymbolicId}
    (hinj : Function.Injective ν) (S : Finset SymbolicId)
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hiso : Env.UpIsolated Γ_bc Γ_l Ω)
    (hvalid_bc : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν))
    (hf : Γ₀.frozen ⊆ Γ_l.frozen)
    (hcs : ∀ c ∈ Γ₀.constraints, BC.LftLe Γ_l (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ_l [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.assign p rv)) Out)
    (hfwd : ∀ {Ω_bc τ Ω_bc'},
      BC.EvalRv D Δ.toBC Γ_bc Ω_bc rv τ Ω_bc' →
      (∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ Ω_bc.lifetimes) →
      BC.EvalRv D Δ.toBC Γ_l Ω_bc rv τ Ω_bc') :
    (∃ (η : Equiv.Perm SymbolicId) (Ω' : Env),
      (∀ s ∈ S, η s = ν s) ∧
      EvalStmt D Δ Γ_l Ω n (.assign p rv) (.state .unit Γ_l Ω') ∧
      Env.SimInvariant D Δ Γ_l [] Ω' ∧
      Env.UpIsolated Γ_bc Γ_l Ω' ∧
      BC.Env.ValidLifetimes Γ_bc (Ω'.toBCWithSymbolicIds η) ∧
      BC.Outcome.state .unit Γ_bc (Ω'.toBCWithSymbolicIds η) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      Env.SynStep_m372B Ω Ω' ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ_l Ω n (.assign p rv) .abort := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj (Ω.symbolicIds ∪ S)
  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
    Ω.toBCWithSymbolicIds_congr_of_symbolicIds (fun s hs => hη s (Finset.mem_union_left _ hs))
  have hvalidη : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds η) := hinput.symm ▸ hvalid_bc
  have hΩ_av : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ (Ω.toBCWithSymbolicIds η).lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    exact (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalidη x τ hmem) z hzτ)
  have hs_bc : statementWithSymbolicIds ν (.assign p rv) =
      .assign p (rvalueWithSymbolicIds ν rv) := rfl
  cases hbc with
  | assign hseq hrv_bc hacc_bc hdrop_bc hcompat_bc hwr_bc hOut =>
      have hpr := hs_bc.symm.trans hseq
      injection hpr with hp0 hrv0
      subst hp0
      rw [rvalueWithSymbolicIds_eq_self] at hrv0
      subst hrv0 hOut
      rw [← hinput] at hrv_bc
      rcases assign_sim_framed_step_decoupled η hcons hiso hvalidη hf hcs hty hsym hinv hvars
          hrv_bc (hfwd hrv_bc hΩ_av) hacc_bc hdrop_bc hcompat_bc hwr_bc with
        ⟨Ω', he', hi', hiso', hval', hbc_eq, hout, hk, hX, hN, hR, hSy, hA, hv⟩ | habort
      · exact Or.inl ⟨η, Ω', fun s hs => hη s (Finset.mem_union_right _ hs),
          he', hi', hiso', hval', by rw [hbc_eq]; exact Set.mem_singleton _,
          hout, hk, hX, hN, hR, hSy, hA, hv⟩
      · exact Or.inr habort
  | abort hs' | nop hs' | «return» hs' | «break» hs' | «continue» hs' | free hs'
  | switch hs' | switchSymbolic hs' | matchCons hs' | matchAdt hs' | matchVariants hs'
  | loop hs' | call hs' | callPtr hs' => exact absurd (hs_bc.symm.trans hs') (by simp)

end BorrowCheck.LLBCA.Call
