module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ClosedPayloads
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Lift through a real simple-cleanup trace, deriving each intermediate WF
from the preserved ReorgInvariant rather than assuming a typed trace. The trace decides
deadness in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`, whose hidden lifetimes it keeps. -/
theorem simpleReorgEnd_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnoShr : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : SimpleReorgEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  induction h with
  | refl => exact ⟨hinv, hnoShr, hvars⟩
  | tail hprefix hlast ih =>
      obtain ⟨hi, hn, hv⟩ := ih
      simp only [← ReorgEnd.hctx_eq
        (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) hprefix)] at hlast
      have hwfΞ := hi.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
        (TyVarCtx.WellFormed.hctx_of_declsWf hi.wellFormed.declsWf (Env.HiddenWfEnd.not_live_killSet hi.hiddenWf Alpha)
          hi.wellFormed.tyVarsWf)
      have hv' := binding_var_frozen_iff.mpr
        (hlast.var_payload_property hwfΞ hi.varFrozen_hctx Value.Frozen.hiddenShrLoanEnd
          (binding_var_frozen_iff.mp hv))
      obtain ⟨hi', hn'⟩ := hi.preserve_simple hn hlast
      exact ⟨hi', hn', hv'⟩

/-- The actual pending-count scheduler returns a cleanup witness with full
original opaque provenance, target invariants and no remaining dead anchors, deciding deadness
in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}`. -/
theorem simpleEndRun_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hnoShr : Ω.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω))
    (hnoHard : Ω.AllNoHard (Env.hctx (Γ.kill Alpha) Ω))
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', SimpleReorgEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.AllNoHard (Env.hctx (Γ.kill Alpha) Ω') ∧
      Ω'.pendingCount (Env.hctx (Γ.kill Alpha) Ω') = 0 ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hX := Env.HiddenWfEnd.not_live_killSet hinv.hiddenWf Alpha
  have hliveΞ : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx (Γ.kill Alpha) Ω).live :=
    fun x hx => (Env.hctx_live_mem_iff _ _ x).2 (Or.inr hx)
  have hwfΞ : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω true :=
    hinv.wellFormed.congr_hctx (Env.hctx_idem _ _).symm
      (TyVarCtx.WellFormed.hctx_of_declsWf hinv.wellFormed.declsWf hX hinv.wellFormed.tyVarsWf)
  have hfuture : Ω.PendingFuturesValid (Env.hctx (Γ.kill Alpha) Ω) := by
    have h : Ω.PendingFuturesValid (Env.hctx (Env.hctx (Γ.kill Alpha) Ω) Ω) :=
      Env.AllNoHard.pendingFuturesValid hnoHard hwfΞ
    rwa [Env.hctx_idem] at h
  obtain ⟨Ω', hsteps, hal, hh, hn⟩ := Env.simpleEndRun hinv.allValid hnoHard hfuture
  obtain ⟨hi, hs, hv⟩ := simpleReorgEnd_var_frozen hinv hnoShr hvars hsteps
  have hhid : Env.hctx (Γ.kill Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq
    (SimpleReorgEnd.toReorgEnd (D := D) (Δ := Δ) hsteps))
  refine ⟨Ω', hsteps, hi, hs, ?_, ?_, hv⟩
  · rw [hhid]
    exact hh
  · rw [hhid]
    exact hn

private theorem batch_var_inv {Γ : BC.LftCtx} {v w : Value} {name : String}
    (he : Value.var name w = v.endHardShrBorrows Γ) :
    ∃ inner, v = .var name inner ∧ w = inner.endHardShrBorrows Γ := by
  cases v with
  | ifThenElse => simp [Value.endHardShrBorrows] at he
  | lit l => simp [Value.endHardShrBorrows] at he
  | var x v =>
      simp only [Value.endHardShrBorrows, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨v, rfl, rfl⟩
  | tuple vs => simp [Value.endHardShrBorrows] at he
  | mutLoan vis ℓ α₀ α τf τs => simp [Value.endHardShrBorrows] at he
  | mutBorrow ℓ α₀ α τp₀ τp vc => simp [Value.endHardShrBorrows] at he
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp [Value.endHardShrBorrows] at he
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τp τ_c_0 τc vc => simp [Value.endHardShrBorrows] at he
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τp τc vc => simp [Value.endHardShrBorrows] at he
  | virtualMutLoan α₀ α v τf τs => simp [Value.endHardShrBorrows] at he
  | fakeMutLoan α v => simp [Value.endHardShrBorrows] at he
  | shrLoan vis ℓ α v => simp [Value.endHardShrBorrows] at he
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.endHardShrBorrows] at he
      split at he
      case isTrue h => cases he
      case isFalse h => cases he
  | deadShrBorrow α τ₀ τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | box v => simp [Value.endHardShrBorrows] at he
  | adt T n cons αs τs vs => simp [Value.endHardShrBorrows] at he
  | variants T n τs vs V => simp [Value.endHardShrBorrows] at he
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoan | activatedResBorrow | fnPtr => simp [Value.endHardShrBorrows] at he

theorem endHardShrBorrows_payload_property
    {Γ : BC.LftCtx} {Ω : Env} {P : Value → Prop}
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload) :
    ∀ {π name payload}, EnvRead (Ω.endHardShrBorrows Γ) π (.var name payload) → P payload := by
  intro π name payload hr
  obtain ⟨v, hv, he⟩ := hr.endHardShrBorrows_inv
  obtain ⟨inner, rfl, hw⟩ := batch_var_inv he
  have hf := hvf.envRead hv
  have he := hf.endHardShrBorrows_eq (fun _ hn => BC.LftDead.dead rfl hn)
  rw [hw, he]
  exact hp hv

theorem endHardShrBorrows_var_frozen {Γ₀ Γ : BC.LftCtx} {Ω : Env}
    (hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive Γ a)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Ω.endHardShrBorrows Γ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  apply binding_var_frozen_iff.mpr
  intro π name w hr
  obtain ⟨v, hv, he⟩ := hr.endHardShrBorrows_inv
  obtain ⟨inner, rfl, hw⟩ := batch_var_inv he
  have hinner : inner.Frozen Γ₀ := binding_var_frozen_iff.mp hvars hv
  have hdead : ∀ a, ¬ BC.LftLive Γ a → BC.LftDead Γ₀.frozenOnly (some a) :=
    fun a hn => .dead rfl (fun hf => hn (hkeep a hf))
  have hf : inner.Frozen Γ₀.frozenOnly :=
    Value.Frozen.mono (Γ := Γ₀) (fun _ h => h) hinner
  have he := Value.Frozen.endHardShrBorrows_eq hdead hf
  rw [hw, he]
  exact hinner

/-- The real shared-ending batch, with its actual endpoint invariant and
absence of hard shared borrows, also retains original opaque payloads. The batch decides
deadness in `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}` (Q5). -/
theorem endHardShrBorrows_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r
        (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) ∧
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)).NoHardShrBorrow
        (Env.hctx (Γ.kill Alpha) Ω) ∧
      (∀ b ∈ (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)).bindings,
        ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hdead : ∀ a, ¬ BC.LftLive (Γ.kill Alpha) a →
      BC.LftDead (Γ.kill Alpha) (some a) := fun _ hn => .dead rfl hn
  have hdeadΞ : ∀ a, ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) := fun _ hn => .dead rfl hn
  obtain ⟨Ω₀, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hend' := BC.Env.EndLifetimes.endHardShrBorrows_left
    hdead hinv.allValid hinv.wellFormed hend
  exact ⟨Env.endHardShrBorrows_reorg hdeadΞ Ω, hinv.endHardShrTarget hend',
    Env.endHardShrBorrows_noHardShr,
    endHardShrBorrows_var_frozen
      (fun a ha => (Env.hctx_live_mem_iff _ _ a).2
        (Or.inl (hinv.group.frozen_live (hf ha)))) hvars⟩

end BorrowCheck.LLBCA.Call

end
