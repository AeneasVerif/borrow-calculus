module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ClosedPayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Lift through a real simple-cleanup trace, deriving each intermediate WF
from the preserved ReorgInvariant rather than assuming a typed trace. -/
theorem simpleReorgEnd_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnoShr : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : SimpleReorgEnd (Γ.killSet Alpha) Ω Ω') :
    Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  induction h with
  | refl => exact ⟨hinv, hnoShr, hvars⟩
  | tail hprefix hlast ih =>
      obtain ⟨hi, hn, hv⟩ := ih
      have hv' := binding_var_frozen_iff.mpr
        (hlast.var_payload_property hi.wellFormed Value.Frozen.hiddenShrLoanEnd
          (binding_var_frozen_iff.mp hv))
      obtain ⟨hi', hn'⟩ := hi.preserve_simple hhid hn hlast
      exact ⟨hi', hn', hv'⟩

/-- The actual pending-count scheduler returns a cleanup witness with full
original opaque provenance, target invariants and no remaining dead anchors. -/
theorem simpleEndRun_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hnoShr : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hnoHard : Ω.AllNoHard (Γ.killSet Alpha))
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', SimpleReorgEnd (Γ.killSet Alpha) Ω Ω' ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω' ∧
      Ω'.NoHardShrBorrow (Γ.killSet Alpha) ∧ Ω'.AllNoHard (Γ.killSet Alpha) ∧
      Ω'.noLifetimeFor (Γ.killSet Alpha) ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  obtain ⟨Ω', hsteps, hal, hh, hn⟩ := Env.simpleEndRun hinv.allValid hnoHard
    (hnoHard.pendingFuturesValid hinv.wellFormed)
  obtain ⟨hi, hs, hv⟩ := simpleReorgEnd_var_frozen hinv hhid hnoShr hvars hsteps
  exact ⟨Ω', hsteps, hi, hs, hh, hn, hv⟩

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
  | deadMutBorrow α τ_p_0 τp τ_c_0 τc => simp [Value.endHardShrBorrows] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp [Value.endHardShrBorrows] at he
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τp τ_c_0 τc vc => simp [Value.endHardShrBorrows] at he
  | virtualMutLoan α₀ α v τf τs => simp [Value.endHardShrBorrows] at he
  | fakeMutLoan α v => simp [Value.endHardShrBorrows] at he
  | shrLoan vis ℓ α v => simp [Value.endHardShrBorrows] at he
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.endHardShrBorrows] at he
      split at he
      case isTrue h => cases he
      case isFalse h => cases he
  | deadShrBorrow α τ₀ τ => simp [Value.endHardShrBorrows] at he
  | box v => simp [Value.endHardShrBorrows] at he
  | adt T n cons αs τs vs => simp [Value.endHardShrBorrows] at he
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoan | activatedResBorrow | fnPtr | ghost => simp [Value.endHardShrBorrows] at he

theorem endHardShrBorrows_payload_property {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload) :
    ∀ {π name payload}, EnvRead (Ω.endHardShrBorrows Γ) π (.var name payload) → P payload := by
  intro π name payload hr
  obtain ⟨v, hv, he⟩ := hr.endHardShrBorrows_inv
  obtain ⟨inner, rfl, hw⟩ := batch_var_inv he
  have hf := hwf.var_payload_frozen hv
  have he := Value.Frozen.endHardShrBorrows_eq (Γ := Γ.hiddenAsFrozen) (Ξ := Γ)
    (fun _ hn => BC.LftDead.mem hn) hf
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
    fun a hn => .mem (fun hf => hn (hkeep a hf))
  have hf : inner.Frozen Γ₀.frozenOnly :=
    Value.Frozen.mono (Γ := Γ₀) (fun _ h => h) hinner
  have he := Value.Frozen.endHardShrBorrows_eq hdead hf
  rw [hw, he]
  exact hinner

/-- The real shared-ending batch, with its actual endpoint invariant and
absence of hard shared borrows, also retains original opaque payloads. -/
theorem endHardShrBorrows_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen) (hhid : Alpha ∩ Γ.hidden = ∅)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) :
    ReorgEnd D Δ (Γ.killSet Alpha) Ω (Ω.endHardShrBorrows (Γ.killSet Alpha)) ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r (Ω.endHardShrBorrows (Γ.killSet Alpha)) ∧
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).NoHardShrBorrow (Γ.killSet Alpha) ∧
      (∀ b ∈ (Ω.endHardShrBorrows (Γ.killSet Alpha)).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ.hidden)) := by
  have hdead : ∀ a, ¬ BC.LftLive (Γ.killSet Alpha) a →
      BC.LftDead (Γ.killSet Alpha) (some a) := fun _ hn => .mem hn
  obtain ⟨Ω₀, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hend' := BC.Env.EndLifetimes.endHardShrBorrows_left
    hdead hinv.allValid hinv.wellFormed hend
  exact ⟨Env.endHardShrBorrows_reorg hdead Ω, hinv.endHardShrTarget hend',
    Env.endHardShrBorrows_noHardShr,
    endHardShrBorrows_var_frozen (fun a ha => by
      rcases Finset.mem_union.mp ha with ha | ha
      · exact hinv.group.frozen_live (hf ha)
      · exact (Γ.killSet Alpha).hiddenLive (LftCtx.hidden_subset_killSet hhid ha)) hvars⟩

end BorrowCheck.LLBCA.Call

end
