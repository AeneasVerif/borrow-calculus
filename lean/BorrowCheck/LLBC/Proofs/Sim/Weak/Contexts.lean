module

public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.KillLifetimes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrozenKeeps

@[expose] public section

namespace BorrowCheck.LLBCA

theorem TyVarCtx.WellFormed.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} (hD : D.WellFormed) (hle : Γ.Le Γ')
    (h : TyVarCtx.WellFormed D Δ Γ) : TyVarCtx.WellFormed D Δ Γ' := by
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Ty.AllFrozen.mono hle.2.1 (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, FrozenForget.forget_frozenOnly_mono hD hle
      (h.typesWf ht) (h.frozen ht) hf⟩

theorem Env.WeakWellFormed.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω : Env} (hle : Γ.Le Γ')
    (h : Ω.WeakWellFormed D Δ Γ) : Ω.WeakWellFormed D Δ Γ' := by
  refine {
    declsWf := h.declsWf
    tyVarsWf := h.tyVarsWf.mono h.declsWf hle
    bindingsWf := h.bindingsWf
    loanUnique := h.loanUnique
    borrowUnique := h.borrowUnique
    mlToMb := h.mlToMb
    mbToMl := h.mbToMl
    cmlToCmb := h.cmlToCmb
    cmbToCml := h.cmbToCml
    rlRbCompat := h.rlRbCompat
    crlCrbCompat := h.crlCrbCompat }

theorem EnvRead.same_lookups {Ω Ω' : Env} (he : ∀ i, Ω.lookup i = Ω'.lookup i)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) : EnvRead Ω' π v := by
  cases hr with
  | base hl hr => exact .base ((he π.pos).symm.trans hl) hr

theorem Env.WeakWellFormed.same_lookups {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Ω.WeakWellFormed D Δ Γ)
    (he : ∀ i, Ω.lookup i = Ω'.lookup i) : Ω'.WeakWellFormed D Δ Γ := by
  have hback := fun i => (he i).symm
  refine ⟨h.declsWf, h.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp
    have hl : Ω'.lookup i = some p.2 := by
      simp only [Env.lookup, List.getElem?_eq_getElem hi, hget, Option.map_some]
    exact h.read (EnvRead.base (π := ⟨i, []⟩) ((he i).trans hl) (.base rfl rfl))
  · intro π π' ℓ v v' hr hr' hid hid'
    exact h.loanUnique (hr.same_lookups hback) (hr'.same_lookups hback) hid hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    exact h.borrowUnique (hr.same_lookups hback) (hr'.same_lookups hback) hid hid'
  · intro π vis ℓ α₀ α τ ts hr
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := h.mlToMb (hr.same_lookups hback)
    exact ⟨π_b, β₀, β, tp₀, tp, vc,
      hb.imp (fun h => h.same_lookups he) (fun ⟨τ_c, h⟩ => ⟨τ_c, h.same_lookups he⟩), hc⟩
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := h.mbToMl (hr.same_lookups hback)
    exact ⟨π_l, vis, α₀, α, tf, ts, hl.same_lookups he, hc⟩
  · intro π vis ℓ A α τ ts hr
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := h.cmlToCmb (hr.same_lookups hback)
    exact ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb.same_lookups he, hc⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := h.cmbToCml (hr.same_lookups hback)
    exact ⟨π_l, vis, α, tf, ts, hl.same_lookups he, hc⟩

  · intros; rename_i hl hb
    exact h.rlRbCompat (hl.same_lookups hback) (hb.same_lookups hback)
  · intros; rename_i hl hb
    exact h.crlCrbCompat (hl.same_lookups hback) (hb.same_lookups hback)

theorem Env.ClosedCycles.same_lookups {Ω Ω' : Env} (h : Ω.ClosedCycles)
    (he : ∀ i, Ω.lookup i = Ω'.lookup i) : Ω'.ClosedCycles := by
  apply Env.ClosedCycles.of_roots
  intro i v hl
  exact h.root ((he i).trans hl)

theorem Env.lookup_popFrame (Ω : Env) (i : Nat) : Ω.popFrame.lookup i = Ω.lookup i := by
  have he := congrArg (fun vs : List Value => vs[i]?) (Call.popFrame_values Ω)
  simpa only [List.getElem?_map, Env.lookup] using he

theorem Env.WeakWellFormed.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Ω.WeakWellFormed D Δ Γ) :
    Ω.popFrame.WeakWellFormed D Δ Γ :=
  h.same_lookups (fun i => (Ω.lookup_popFrame i).symm)

theorem Env.ClosedCycles.popFrame {Ω : Env} (h : Ω.ClosedCycles) :
    Ω.popFrame.ClosedCycles :=
  h.same_lookups (fun i => (Ω.lookup_popFrame i).symm)

theorem TyVarCtx.WellFormed.killSet {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} (h : TyVarCtx.WellFormed D Δ Γ)
    (hg : BC.NoOutliveFrozen Γ Alpha) :
    TyVarCtx.WellFormed D Δ (Γ.kill Alpha) := by
  have hctx : BC.Ctx.Le Γ.frozenOnly (Γ.kill Alpha).frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, he⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      apply BC.LftLe.assum
      apply BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
      exact ⟨by simpa only [hg.killSet_frozen] using hs,
        by simpa only [hg.killSet_frozen] using hl, he.killSet_mono Alpha⟩
    · intro α hn
      exact BC.LftDead.dead rfl
        (by simpa only [BC.LftLive, BC.LftCtx.frozenOnly, hg.killSet_frozen] using hn)
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Ty.AllFrozen.mono (by rw [hg.killSet_frozen]) (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono hctx⟩

theorem Env.WeakWellFormed.killSet {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (h : Ω.WeakWellFormed D Δ Γ) (hg : BC.NoOutliveFrozen Γ Alpha) :
    Ω.WeakWellFormed D Δ (Γ.kill Alpha) :=
  ⟨h.declsWf, h.tyVarsWf.killSet hg, h.bindingsWf, h.loanUnique, h.borrowUnique,
    h.mlToMb, h.mbToMl, h.cmlToCmb, h.cmbToCml, h.rlRbCompat, h.crlCrbCompat⟩

theorem TyVarCtx.WellFormed.of_keepsFrozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} (hk : Call.KeepsFrozen Γ Γ') (hfr : Γ'.frozen = Γ.frozen)
    (h : TyVarCtx.WellFormed D Δ Γ) : TyVarCtx.WellFormed D Δ Γ' := by
  have hctx : BC.Ctx.Le Γ.frozenOnly Γ'.frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, he⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      exact BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨hk.1 _ hs, hk.1 _ hl, hk.2 _ _ hs hl he⟩)
    · intro α hn
      exact BC.LftDead.dead rfl
        (by simpa only [BC.LftLive, BC.LftCtx.frozenOnly, hfr] using hn)
  apply h.withLifetimes
  · intro name τ ht
    exact BC.Ty.AllFrozen.mono (by rw [hfr]) (h.frozen ht)
  · intro name hc
    obtain ⟨τ, ht, hf⟩ := h.forget hc
    exact ⟨τ, ht, hf.mono hctx⟩

theorem extendUp_frozen_subset (Γ : BC.LftCtx) (γs : List Lifetime)
    (U : Finset BC.LftConstraint) : (extendUp Γ γs U).frozen ⊆ Γ.frozen := by
  classical
  unfold extendUp
  rw [BC.LftCtx.extend_eq_killSet]
  intro x hx
  exact (Finset.mem_filter.mp hx).1

theorem extendConstraints_frozen_subset (Γ : BC.LftCtx) (C : Finset BC.LftConstraint) :
    (Γ.extendConstraints C).frozen ⊆ Γ.frozen := by
  classical
  unfold BC.LftCtx.extendConstraints
  rw [BC.LftCtx.extend_eq_killSet]
  intro x hx
  exact (Finset.mem_filter.mp hx).1

theorem kill_frozen_subset (Γ : BC.LftCtx) (A : Finset Lifetime) :
    (Γ.kill A).frozen ⊆ Γ.frozen := by
  classical
  intro x hx
  exact (Finset.mem_filter.mp hx).1

theorem Env.WeakWellFormed.withUp {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : Ω.WeakWellFormed D Δ Γ) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).WeakWellFormed D Δ Γ :=
  h.same_lookups (fun _ => rfl)

theorem Env.ClosedCycles.withUp {Ω : Env} (h : Ω.ClosedCycles) (U : Finset BC.LftConstraint) :
    (Ω.withUp U).ClosedCycles :=
  h.same_lookups (fun _ => rfl)

end BorrowCheck.LLBCA

end
