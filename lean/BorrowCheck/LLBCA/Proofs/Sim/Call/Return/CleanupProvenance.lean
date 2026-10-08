module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ClosedPayloads

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem cyclicResBorrow_write_var_frozen {Γ₀ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Value} {τ_s : List BC.Value} {current : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τ_s))
    (hw : EnvWrite Ω π (.mutBorrow ℓ β₀ β τ_f_0 τ_f current) Ω')
    (hpayloads : ∀ {P name payload}, Read current P (.var name payload) → payload.Frozen Γ₀)
    (hcurrent : PathElem.var ∈ π.projs → current.Frozen Γ₀) :
    ∀ b ∈ Ω'.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀ := by
  apply write_var_frozen_at hvars hr hw
  · intro P name payload hi
    cases hi with
    | ifThenElse hv => cases hv
    | base hp hv => cases hv
    | derefMutBorrow hv hp hi => cases hv; exact hpayloads hi
    | var hv | derefBox hv | deadMutBorrow hv | deadShrBorrow hv
    | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
    | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
    | bot hv | fieldTuple hv | fieldAdt hv => cases hv
  · intro hvar hf
    exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hcurrent hvar⟩

theorem resolve_reserved_var_frozen_of_current {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current out : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hparity : Ω.CyclicResPairsUnderVar)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hd : π_l.Disjoint π_b)
    (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b out) Ω₂)
    (hs : subtypedValSequence D Δ Γ ∅ Ω.loanSet current (p :: ts_b) out)
    (hreturn : current.Frozen Γ₀ → out.Frozen Γ₀) :
    ∀ b ∈ Ω₂.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀ := by
  have hvars₁ := write_var_frozen hvars hl hwl
    (fun hr => by cases hr with
      | ifThenElse hv => cases hv
      | base hp hv => cases hv
      | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | resLoan hv
      | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | bot hv
      | fieldTuple hv | fieldAdt hv => cases hv)
    (fun hf => ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩)
  apply cyclicResBorrow_write_var_frozen hvars₁ ((hwl.read_disjoint hd).mpr hb) hwb
  · intro P name payload hr
    have hm := read_var_mem_payloads hr
    rw [sequence_varPayloads hs] at hm
    obtain ⟨name', Q, hi⟩ := mem_payloads_read current hm
    have hroot := hl.append (.cyclicResLoan rfl rfl hi)
    exact binding_var_frozen_iff.mp hvars hroot
  · intro hvar
    exact hreturn (Env.CyclicResPairsUnderVar.current_frozen_of_borrow_underVar
      hparity hvars hl hb hvar)

theorem subtypedValSequence.frozen_identity {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₀ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId}
    {current : Value} {p : BC.Value} {ts : List BC.Value}
    (hto : current.toBC = p) (hviews : ∀ τ ∈ ts, τ = p) :
    subtypedValSequence D Δ Γ Α Λ current (p :: ts) current ∧
      (current.Frozen Γ₀ → current.Frozen Γ₀) := by
  refine ⟨?_, fun hf => hf⟩
  have go : ∀ (views : List BC.Value) (Λ : Finset LoanId), (∀ τ ∈ views, current.toBC = τ) →
      subtypedValSequence D Δ Γ Α Λ current views current := by
    intro views
    induction views with
    | nil => intro Λ hv; rfl
    | cons τ views ih =>
        intro Λ hv
        exact ⟨current, .refl rfl, hv τ (List.mem_cons_self ..),
          ih _ (fun σ hσ => hv σ (List.mem_cons_of_mem _ hσ))⟩
  apply go
  intro τ hτ
  rcases List.mem_cons.mp hτ with rfl | hτ
  · exact hto
  · exact hto.trans (hviews τ hτ).symm

theorem resolve_reserved_var_frozen_identity {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hparity : Ω.CyclicResPairsUnderVar)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hd : π_l.Disjoint π_b)
    (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b current) Ω₂)
    (hto : current.toBC = p) (hviews : ∀ τ ∈ ts_b, τ = p) :
    DirectReorgEnd D Δ Γ Ω Ω₂ ∧
      (∀ b ∈ Ω₂.bindings, ∀ {P name payload},
        Read b.2 P (.var name payload) → payload.Frozen Γ₀) := by
  obtain ⟨hseq, hpres⟩ := subtypedValSequence.frozen_identity
    (Γ := Γ) (Γ₀ := Γ₀) (Λ := Ω.loanSet) hto hviews
  exact ⟨.cyclicResBorrow hl hb hd hb (.base rfl)
      (hseq.mono_alpha (Finset.empty_subset _)) hwl hwb,
    resolve_reserved_var_frozen_of_current hvars hparity hl hb hd hwl hwb hseq hpres⟩

theorem resolve_reserved_var_frozen_identity_exists {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hparity : Ω.CyclicResPairsUnderVar)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hd : π_l.Disjoint π_b)
    (hto : current.toBC = p) (hviews : ∀ τ ∈ ts_b, τ = p) :
    ∃ Ω', DirectReorgEnd D Δ Γ Ω Ω' ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name payload},
        Read b.2 P (.var name payload) → payload.Frozen Γ₀) := by
  obtain ⟨Ω₁, hwl⟩ := hl.write_exists (new := .mutLoan vis ℓ β₀ β_l f_l ts_l)
  have hb₁ := (hwl.read_disjoint hd).mpr hb
  obtain ⟨Ω₂, hwb⟩ := hb₁.write_exists (new := .mutBorrow ℓ β₀ β_b f_b_0 f_b current)
  exact ⟨Ω₂, resolve_reserved_var_frozen_identity hvars hparity hl hb hd hwl hwb hto hviews⟩

theorem envRead_payload_frozen {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ)
    (hr : EnvRead Ω π v) :
    ∀ w ∈ varPayloads v, w.Frozen Γ := by
  intro w hw
  obtain ⟨name, P, hread⟩ := mem_payloads_read v hw
  exact binding_var_frozen_iff.mp hvars (hr.append hread)

/-- Lift through a real simple-cleanup trace, deriving each intermediate WF
from the preserved ReorgInvariant rather than assuming a typed trace. -/
theorem simpleReorgEnd_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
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
      obtain ⟨hi', hn'⟩ := hi.preserve_simple hn hlast
      exact ⟨hi', hn', hv'⟩

/-- The actual pending-count scheduler returns a cleanup witness with full
original opaque provenance, target invariants and no remaining dead anchors. -/
theorem simpleEndRun_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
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
  obtain ⟨hi, hs, hv⟩ := simpleReorgEnd_var_frozen hinv hnoShr hvars hsteps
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
  | deadMutBorrow α τp τc inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | cyclicMutLoan vis ℓ Α_c α τf τs => simp [Value.endHardShrBorrows] at he
  | cyclicMutBorrow ℓ Α_c α τp τc vc => simp [Value.endHardShrBorrows] at he
  | virtualMutLoan α₀ α v τf τs => simp [Value.endHardShrBorrows] at he
  | fakeMutLoan α v => simp [Value.endHardShrBorrows] at he
  | shrLoan vis ℓ α v => simp [Value.endHardShrBorrows] at he
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.endHardShrBorrows] at he
      split at he
      case isTrue h => cases he
      case isFalse h => cases he
  | deadShrBorrow α τ inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | box v => simp [Value.endHardShrBorrows] at he
  | adt T n cons αs τs vs => simp [Value.endHardShrBorrows] at he
  | bot inner τ =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | resLoan | resBorrow | cyclicResLoan | cyclicResBorrow
  | activatedResLoan | activatedResBorrow => simp [Value.endHardShrBorrows] at he

theorem endHardShrBorrows_payload_property {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload) :
    ∀ {π name payload}, EnvRead (Ω.endHardShrBorrows Γ) π (.var name payload) → P payload := by
  intro π name payload hr
  obtain ⟨v, hv, he⟩ := hr.endHardShrBorrows_inv
  obtain ⟨inner, rfl, hw⟩ := batch_var_inv he
  have hf := hwf.var_payload_frozen hv
  have he := hf.endHardShrBorrows_eq (fun _ hn => BC.LftDead.mem hn)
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
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ReorgEnd D Δ (Γ.killSet Alpha) Ω (Ω.endHardShrBorrows (Γ.killSet Alpha)) ∧
      Env.ReorgInvariant D Δ Γ Alpha Ω_r (Ω.endHardShrBorrows (Γ.killSet Alpha)) ∧
      (Ω.endHardShrBorrows (Γ.killSet Alpha)).NoHardShrBorrow (Γ.killSet Alpha) ∧
      (∀ b ∈ (Ω.endHardShrBorrows (Γ.killSet Alpha)).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) := by
  have hdead : ∀ a, ¬ BC.LftLive (Γ.killSet Alpha) a →
      BC.LftDead (Γ.killSet Alpha) (some a) := fun _ hn => .mem hn
  obtain ⟨Ω₀, hto, hend⟩ := hinv.bcEnd
  rw [← hto] at hend
  have hend' := BC.Env.EndLifetimes.endHardShrBorrows_left
    hdead hinv.allValid hinv.wellFormed hend
  exact ⟨Env.endHardShrBorrows_reorg hdead Ω, hinv.endHardShrTarget hend',
    Env.endHardShrBorrows_noHardShr,
    endHardShrBorrows_var_frozen (fun _ ha => hinv.group.frozen_live (hf ha)) hvars⟩

end BorrowCheck.LLBCA.Call

end
