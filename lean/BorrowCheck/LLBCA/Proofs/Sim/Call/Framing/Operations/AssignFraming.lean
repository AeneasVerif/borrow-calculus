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
    (hchooseRv : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω_i.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω' v, EvalRv D Δ Γ Ω_i rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω_i →
          Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUnexposed D L Φ Ω_i →
          Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω_i →
          Env.TrackedFree_m312A D L Φ (Env.consAnon v Ω')) ∧
        (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
          Env.RCarryF_m297A D Δ L Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
          Env.HeldPinned2 Γ [v] Ω') ∨
        EvalRvAbort D Δ Γ Ω_i rv)
    (hsym : RvalueFnArgsSymbolFree rv)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν)
      (statementWithSymbolicIds ν (.assign p rv)) Out) :
    (∃ Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Outcome.Sim D Δ Out (.state .unit Γ Ω') ∧
      BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds ν) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  let P := fun E : Env => FrameTransport Ω.outFrames E.outFrames ∧
    (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ E) ∧
    (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ E) ∧
    (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ E) ∧
    (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ E) ∧
    (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ E) ∧
    (∀ p ∈ E.anchors, p ∈ Ω.anchors) ∧
    ∀ b ∈ E.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω_i.toBCWithSymbolicIds ν) (rvalueWithSymbolicIds ν rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i → P Ω_i →
      (∃ Ω' v, EvalRv D Δ Γ Ω_i rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Env.HeldPinned Γ [v] Ω' ∧ Env.HeldPinned2 Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds ν = Ω_r' ∧ v.toBCWithSymbolicIds ν = τ ∧
        P (Env.consAnon v Ω')) ∨ EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' hbc hsymrv hi hP
    rcases hchooseRv hbc hsymrv hi hP.2.2.2.2.2.2.2 with
      ⟨Ω', v, he, hi', hb, ht, hout, hk, hX, hN, hT, hR, hv, hp, hp2⟩ | habort
    · /- round m262B: the anchor pairs of the result are among those of the source (the
         rvalue keeps the folds and drops no hidden lifetime it does not own) -/
      have hA : ∀ q ∈ (Env.consAnon v Ω').anchors, q ∈ Ω_i.anchors :=
        Env.anchors_sub_of_folds_m262B (by simpa only [Env.consAnonList] using hi'.hiddenWf.1)
          (EvalRv.folds_mem hi.core.wellFormedAndLive.toWellFormed hi.closedCycles he)
          (EvalRv.hidden_mem hi.core.wellFormedAndLive.toWellFormed hi.closedCycles he)
      exact Or.inl ⟨Ω', v, he, hi', hp, hp2, hb, ht, hP.1.trans hout,
        fun L Φ Ξ => (hP.2.1 L Φ Ξ).trans (hk L Φ Ξ), fun L Φ h => hX L Φ (hP.2.2.1 L Φ h),
        fun L Φ h => hN L Φ (hP.2.2.2.1 L Φ h), fun L Φ h => hT L Φ (hP.2.2.2.2.1 L Φ h),
        fun L Ξ => (hP.2.2.2.2.2.1 L Ξ).trans (hR L Ξ),
        fun q hq => hP.2.2.2.2.2.2.1 q (hA q hq), hv⟩
    · exact Or.inr habort
  have hfinish : ∀ {Ω_i Ω' p v old π},
      Env.SimInvariant D Δ Γ [v] Ω_i → P (Env.consAnon v Ω_i) →
      Place Γ Ω_i p .mut old π → EnvWrite Ω_i π v Ω' → P (Ω'.pushAnon old) := by
    intro Ω_i Ω' p v old π hi hP hp hw
    obtain ⟨hout, hv⟩ := assign_write_framed hi hP.2.2.2.2.2.2.2 hp hw
    exact ⟨hP.1.trans (.of_outFrames_eq hout), fun L Φ Ξ => (hP.2.1 L Φ Ξ).trans
      (Env.KillCarry.of_outFrames_folds hout fun f =>
        (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff),
      fun L Φ h => (hP.2.2.1 L Φ h).of_outFrames_eq hout,
      fun L Φ h => (hP.2.2.2.1 L Φ h).of_outFrames_eq hout,
      fun L Φ h => (hP.2.2.2.2.1 L Φ h).of_outFrames_eq hout,
      fun L Ξ => (hP.2.2.2.2.2.1 L Ξ).trans (EvalRv.rCarryF_folds_m342 (Ω := Env.consAnon v Ω_i) hout (fun f =>
        (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff) L Ξ),
      fun q hq => hP.2.2.2.2.2.2.1 q (Env.anchors_mem_of_folds (fun f hf =>
        (EnvWrite.store_folds_perm (place_envRead hp) hw).mem_iff.mp hf) q hq), hv⟩
  rcases assign_sim_realization2_of_namespace hinj hchoose hfinish rfl hsym
      hinv.core.wellFormedAndLive.declsWf
      hinv Out hbc ⟨FrameTransport.refl _, fun _ _ _ => Env.KillCarry.refl _ _, fun _ _ h => h,
        fun _ _ h => h, fun _ _ h => h, fun _ _ => Env.RCarryF_m297A.refl _ _, fun _ h => h,
        hvars⟩ with
    ⟨Ω', he, hi, hm, hout, hk, hX, hN, hT, hR, hA, hv⟩ | habort
  · exact Or.inl ⟨Ω', he, hi, hm, hout, hk, hX, hN, hT, hR, hA, hv⟩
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
      (statementWithSymbolicIds ν (.assign p rv)) Out) :
    (∃ (η : Equiv.Perm SymbolicId) (Ω' : Env),
      (∀ s ∈ S, η s = ν s) ∧
      EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Outcome.Sim D Δ Out (.state .unit Γ Ω') ∧
      BC.Outcome.state .unit Γ (Ω'.toBCWithSymbolicIds η) ∈ Out ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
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
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω_i.toBCWithSymbolicIds η) (rvalueWithSymbolicIds η rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω' v, EvalRv D Δ Γ Ω_i rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds η = Ω_r' ∧ v.toBCWithSymbolicIds η = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω_i →
          Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUnexposed D L Φ Ω_i →
          Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω_i →
          Env.TrackedFree_m312A D L Φ (Env.consAnon v Ω')) ∧
        (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
          Env.RCarryF_m297A D Δ L Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
          Env.HeldPinned2 Γ [v] Ω') ∨
        EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' hbc hsymrv hi hv
    rw [rvalueWithSymbolicIds_eq_self] at hbc
    exact rvalue_sim_framed_of_permutation η hf hcs hty hbc hsymrv hi hv
  rcases assign_sim_framed_of_namespace η.injective hchoose hsym hinv hvars hbcη with
    ⟨Ω', he, hi, hm, hout, hk, hX, hN, hT, hR, hA, hv⟩ | habort
  · exact Or.inl
      ⟨η, Ω', fun s hs => hη s (Finset.mem_union_right _ hs), he, hi, hm, hout, hk, hX, hN, hT, hR,
        hA, hv⟩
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
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC (.assign p rv) Out) :
    (∃ Ω', EvalStmt D Δ Γ Ω n (.assign p rv) (.state .unit Γ Ω') ∧
      Outcome.Sim D Δ Out (.state .unit Γ Ω') ∧ FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω') ∧
      (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω') ∧
      (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx), Env.RCarryF_m297A D Δ L Ξ Ω Ξ Ω') ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀)) ∨
      EvalStmt D Δ Γ Ω n (.assign p rv) .abort := by
  have hchoose : ∀ {Ω_i rv τ Ω_r'},
      BC.EvalRv D Δ.toBC Γ (Ω_i.toBCWithSymbolicIds id) (rvalueWithSymbolicIds id rv) τ Ω_r' →
      RvalueFnArgsSymbolFree rv →
      Env.SimInvariant D Δ Γ [] Ω_i →
      (∀ b ∈ Ω_i.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) →
      (∃ Ω' v, EvalRv D Δ Γ Ω_i rv v Ω' ∧ Env.SimInvariant D Δ Γ [v] Ω' ∧
        Ω'.toBCWithSymbolicIds id = Ω_r' ∧ v.toBCWithSymbolicIds id = τ ∧
        FrameTransport Ω_i.outFrames Ω'.outFrames ∧
        (∀ L Φ Ξ, Env.KillCarry D Δ L Φ Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUncrossableX D L Φ Ω_i →
          Env.TrackedUncrossableX D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedUnexposed D L Φ Ω_i →
          Env.TrackedUnexposed D L Φ (Env.consAnon v Ω')) ∧
        (∀ L Φ, Env.TrackedFree_m312A D L Φ Ω_i →
          Env.TrackedFree_m312A D L Φ (Env.consAnon v Ω')) ∧
        (∀ (L : Finset Lifetime) (Ξ : BC.LftCtx),
          Env.RCarryF_m297A D Δ L Ξ Ω_i Ξ (Env.consAnon v Ω')) ∧
        (∀ b ∈ (Env.consAnon v Ω').bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) ∧ Env.HeldPinned Γ [v] Ω' ∧
          Env.HeldPinned2 Γ [v] Ω') ∨
        EvalRvAbort D Δ Γ Ω_i rv := by
    intro Ω_i rv τ Ω_r' he hsymrv hi hv
    simp only [Env.toBCWithSymbolicIds_id, rvalueWithSymbolicIds_eq_self] at he
    simpa only [Env.toBCWithSymbolicIds_id, Value.toBCWithSymbolicIds_id] using
      rvalue_sim_framed hf hcs hty he hsymrv hi hv
  have hbc₀ : BC.EvalStmt D Δ.toBC Γ (Ω.toBCWithSymbolicIds id)
      (statementWithSymbolicIds id (.assign p rv)) Out := by
    simpa only [Env.toBCWithSymbolicIds_id, statementWithSymbolicIds,
      rvalueWithSymbolicIds_eq_self] using hbc
  rcases assign_sim_framed_of_namespace Function.injective_id hchoose hsym hinv hvars hbc₀
    with ⟨Ω', he, hi, hm, hout, hk, hX, hN, hT, hR, hA, hv⟩ | habort
  · exact Or.inl ⟨Ω', he, hi, hout, hk, hX, hN, hT, hR, hA, hv⟩
  · exact Or.inr habort

end BorrowCheck.LLBCA.Call
