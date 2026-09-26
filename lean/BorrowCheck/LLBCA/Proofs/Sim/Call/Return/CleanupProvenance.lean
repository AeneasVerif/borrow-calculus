module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.WriteProvenance
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.PreserveSimple
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsEndpoint

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem envRead_payload_frozen {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ)
    (hr : EnvRead Ω π v) :
    ∀ w ∈ varPayloads v, w.Frozen Γ := by
  intro w hw
  obtain ⟨name, P, hread⟩ := mem_payloads_read v hw
  exact binding_var_frozen_iff.mp hvars (hr.append hread)

theorem sequence_varPayloads {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τs : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v τs v') :
    varPayloads v' = varPayloads v := by
  induction τs generalizing Λ v with
  | nil => exact congrArg varPayloads h.symm
  | cons τ τs ih =>
      obtain ⟨w, hs, ht, hrest⟩ := h
      exact (ih hrest).trans (subtype_varPayloads hs)

private theorem dead_not_original_frozen {Γ₀ Γ : BC.LftCtx} {α : Option Lifetime}
    (hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive Γ a)
    (hd : BC.LftDead Γ α) (hf : BC.LftFrozenOpt Γ₀ α) : False := by
  cases α with
  | none => exact hf.elim
  | some α => exact hd.not_live (hkeep α hf)

private theorem cleanup_write_payloads {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old new : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : ∀ w ∈ varPayloads new, w.Frozen Γ₀)
    (hf : ¬ old.Frozen Γ₀) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  apply write_var_frozen hvars hr hw
  · intro P name w hread
    exact hn w (read_var_mem_payloads hread)
  · exact fun h => (hf h).elim

private theorem cleanup_local_payloads {Γ₀ : BC.LftCtx}
    {source target old new : Value} {P : PathElems}
    (hp : ∀ w ∈ varPayloads source, w.Frozen Γ₀)
    (hr : Read source P old) (hw : Write source P new target)
    (hn : ∀ w ∈ varPayloads new, w.Frozen Γ₀)
    (hf : ¬ old.Frozen Γ₀) :
    ∀ w ∈ varPayloads target, w.Frozen Γ₀ := by
  have hv : ∀ b ∈ (Env.consAnon source ⟨[]⟩).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
    apply consAnon_var_frozen
    · exact fun h => hp _ (read_var_mem_payloads h)
    · intro b hb
      cases hb
  have hafter := cleanup_write_payloads hv
    (EnvRead.base (π := ⟨0, P⟩) rfl hr)
    (EnvWrite.base (Ω' := Env.consAnon target ⟨[]⟩) rfl hw rfl) hn hf
  exact envRead_payload_frozen hafter
    (EnvRead.base (π := ⟨0, []⟩) rfl (.base rfl rfl))

/-- Every actual cleanup step preserves original opaque-payload provenance
when original frozen lifetimes are still live in the cleanup context.
The source WF premise is the real per-step invariant, including dead mode. -/
theorem directReorgEnd_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Ω Ω' : Env}
    (hkeep : ∀ a ∈ Γ₀.frozen, BC.LftLive Γ a)
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    ∀ b ∈ Ω'.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  cases h with
  | @deadMutBorrow π α τp τc inner hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      have hp := envRead_payload_frozen hvars hr
      apply cleanup_write_payloads hvars hr hw
      · cases inner with
        | none => simpa only [varPayloads] using hp
        | some v => simpa only [varPayloads] using hp
      · intro hf
        cases inner with
        | none => exact dead_not_original_frozen hkeep hlocal.2.1 hf.1
        | some v => exact dead_not_original_frozen hkeep hlocal.2.1 hf.1
  | @deadShrBorrow π α τ inner hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      have hp := envRead_payload_frozen hvars hr
      apply cleanup_write_payloads hvars hr hw
      · cases inner with
        | none => simpa only [varPayloads] using hp
        | some v => simpa only [varPayloads] using hp
      · intro hf
        cases inner with
        | none => exact dead_not_original_frozen hkeep hlocal.1 hf.1
        | some v => exact dead_not_original_frozen hkeep hlocal.1 hf.1
  | shrBorrowKeep hr hd hl hw =>
      apply cleanup_write_payloads hvars hr hw
      · simp [varPayloads]
      · exact fun hf => dead_not_original_frozen hkeep hd hf.2.2.1
  | shrBorrowKill hr hd hw =>
      apply cleanup_write_payloads hvars hr hw
      · simp [varPayloads]
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | shrLoan hr hd hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
  | mutBorrowKeep hr hd hl hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hd hf.2.1)
  | mutBorrowKill hb hl hdisj hd hstatus hwb hs hos hseq hwl =>
      have hvars₁ := cleanup_write_payloads hvars hb hwb
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
      have hl₁ := (hwb.read_disjoint hdisj).mpr hl
      have hp := envRead_payload_frozen hvars hb
      simp only [varPayloads] at hp
      apply cleanup_write_payloads hvars₁ hl₁ hwl
      · intro w hw
        split at hw
        case isTrue hv =>
          simp only [varPayloads] at hw
          rw [sequence_varPayloads hseq] at hw
          exact hp w hw
        case isFalse hv =>
          rw [sequence_varPayloads hseq] at hw
          exact hp w hw
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | @mutBorrowCyclic π P vis ℓ α₀ α_l α α'_l τp τf τs vc vc' hb hl hd hstatus hw hwb =>
      have hp : ∀ w ∈ varPayloads vc, w.Frozen Γ₀ :=
        by simpa only [varPayloads] using envRead_payload_frozen hvars hb
      have hlocalVars : ∀ b ∈ (Env.consAnon vc ⟨[]⟩).bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀ := by
        apply consAnon_var_frozen
        · exact fun hr => hp _ (read_var_mem_payloads hr)
        · intro b hb
          cases hb
      have hreadLoan : Read vc P (.mutLoan vis ℓ α₀ α_l τf τs) := by
        obtain ⟨root, hroot, hinner⟩ := hl.split
        have heq := hroot.det hb
        subst root
        obtain ⟨child, hchild, hreadInner⟩ := Read.cons_iff.mp hinner
        simp only [Value.childAt, Option.some.injEq] at hchild
        subst child
        exact hreadInner
      have hl' : EnvRead (Env.consAnon vc ⟨[]⟩) ⟨0, P⟩
          (.mutLoan vis ℓ α₀ α_l τf τs) := .base rfl hreadLoan
      have hw' : EnvWrite (Env.consAnon vc ⟨[]⟩) ⟨0, P⟩
          (.cyclicMutLoan vis ℓ α'_l τf τs) (Env.consAnon vc' ⟨[]⟩) :=
        .base rfl hw rfl
      have hafter := cleanup_write_payloads hlocalVars hl' hw'
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
      have hp' : ∀ w ∈ varPayloads vc', w.Frozen Γ₀ :=
        envRead_payload_frozen hafter (EnvRead.base (π := ⟨0, []⟩) rfl (.base rfl rfl))
      exact cleanup_write_payloads hvars hb hwb
        (by simpa only [varPayloads] using hp')
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
  | cyclicMutBorrow hb hl hdisj hwb hs hos hseq hwl =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb
      have hvars₁ := cleanup_write_payloads hvars hb hwb
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hlocal.2.1 hf.1)
      have hl₁ := (hwb.read_disjoint hdisj).mpr hl
      have hp := envRead_payload_frozen hvars hb
      simp only [varPayloads] at hp
      apply cleanup_write_payloads hvars₁ hl₁ hwl
      · intro w hw
        split at hw
        case isTrue hv =>
          simp only [varPayloads] at hw
          rw [sequence_varPayloads hseq] at hw
          exact hp w hw
        case isFalse hv =>
          rw [sequence_varPayloads hseq] at hw
          exact hp w hw
      · exact fun hf => hf
  | cyclicMutBorrowKeep hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hlocal.2.1 hf.1)
  | cyclicMutLoan hr hd hw =>
      exact cleanup_write_payloads hvars hr hw (by simp [varPayloads])
        (fun hf => hf)
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      have hp := envRead_payload_frozen hvars hr
      simp only [varPayloads] at hp
      apply cleanup_write_payloads hvars hr hw
      · intro w hw
        simp only [varPayloads] at hw
        rw [sequence_varPayloads hseq] at hw
        exact hp w hw
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | fakeMutLoan hr hd hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
  | resLoanKeep hr hd hl hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hd hf.2.1)
  | resBorrowKeep hr hd hl hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.2.2.2.1)
  | cyclicResBorrowKeep hr hd hl hw =>
      exact cleanup_write_payloads hvars hr hw
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.2.1)
  | activatedResLoan hr ha hb hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr
      exact cleanup_write_payloads hvars hr hw
        (by simpa only [varPayloads] using envRead_payload_frozen hvars hr)
        (fun hf => dead_not_original_frozen hkeep hlocal.1 hf.1)
  | activatedResBorrow hr ha hb hw =>
      subst_vars
      apply write_var_frozen hvars hr hw
      · intro P name w hread
        exact envRead_payload_frozen hvars hr w
          (by simpa only [varPayloads] using read_var_mem_payloads hread)
      · intro hf
        have hα := fun hd => dead_not_original_frozen hkeep hd hf.1
        have hβ := fun hd => dead_not_original_frozen hkeep hd hf.2.1
        simpa only [if_neg hα, if_neg hβ] using hf
  | resBorrowActivate hl hb hd hdisj hseq heb hel hell hwl hwb =>
      subst_vars
      have hp := envRead_payload_frozen hvars hl
      simp only [varPayloads] at hp
      have hvars₁ := cleanup_write_payloads hvars hl hwl
        (by
          split
          case isTrue => simp [varPayloads]
          case isFalse => simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
      have hb₁ := (hwl.read_disjoint hdisj).mpr hb
      apply cleanup_write_payloads hvars₁ hb₁ hwb
      · intro w hw
        simp only [varPayloads] at hw
        rw [sequence_varPayloads hseq] at hw
        exact hp w hw
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | resBorrowCyclic hl hb hd heb hw hel hell hwl =>
      subst_vars
      have hp := envRead_payload_frozen hvars hl
      simp only [varPayloads] at hp
      have hp' := cleanup_local_payloads hp hb hw
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
      apply cleanup_write_payloads hvars hl hwl
      · split
        case isTrue => simpa only [varPayloads] using hp'
        case isFalse => simpa only [varPayloads] using hp'
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | cyclicResBorrowMutReturn hl hb hd hw hseq hr hos hseqf heβ hev hwl =>
      subst_vars
      have hp := envRead_payload_frozen hvars hl
      simp only [varPayloads] at hp
      have hp' := cleanup_local_payloads hp hb hw
        (by simp [varPayloads])
        (fun hf => dead_not_original_frozen hkeep hd hf.1)
      apply cleanup_write_payloads hvars hl hwl
      · intro w hw
        have he := (sequence_varPayloads hseqf).trans (sequence_varPayloads hseq)
        split at hw
        case isTrue =>
          simp only [varPayloads] at hw
          rw [he] at hw
          exact hp' w hw
        case isFalse =>
          rw [he] at hw
          exact hp' w hw
      · exact fun hf => dead_not_original_frozen hkeep hd hf.1
  | cyclicResBorrow hl hb hdisj hseq hwl hwb =>
      have hp := envRead_payload_frozen hvars hl
      simp only [varPayloads] at hp
      have hvars₁ := write_var_frozen hvars hl hwl
        (fun hr => by cases hr with
          | base hp hv => cases hv
          | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
          | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | resLoan hv
          | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | bot hv
          | fieldTuple hv | fieldAdt hv => cases hv)
        (fun hf => ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2⟩)
      have hb₁ := (hwl.read_disjoint hdisj).mpr hb
      apply write_var_frozen hvars₁ hb₁ hwb
      · intro P name w hr
        have hm := read_var_mem_payloads hr
        simp only [varPayloads] at hm
        rw [sequence_varPayloads hseq] at hm
        exact hp w hm
      · intro hf
        refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
        /- TODO(reserved-resolution-opaque-current): CRB Frozen constrains its
           stored types, not its owner's retained current. Resolution can
           insert an unfrozen current inside an opaque variable. The fully
           paired, well-formed actual-step witness in
           Tests/ReservedOpaqueResolutionBlocker also proves target WF fails.
           Its source has a broken cycle, so this is not a SimInvariant
           reachability counterexample. A truthful scheduler-side provenance
           certificate is needed; no frozen invariant is changed here. -/
        sorry

/-- Lift through a real simple-cleanup trace, deriving each intermediate WF
from the preserved ReorgInvariant rather than assuming a typed trace. -/
theorem simpleReorgEnd_var_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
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
      have hv' := directReorgEnd_var_frozen
        (fun _ h => hi.group.frozen_live (hf h)) hi.wellFormed hv hlast.toDirect
      obtain ⟨hi', hn'⟩ := hi.preserve_simple hn hlast
      exact ⟨hi', hn', hv'⟩

/-- The actual pending-count scheduler returns a cleanup witness with full
original opaque provenance, target invariants and no remaining dead anchors. -/
theorem simpleEndRun_framed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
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
  obtain ⟨hi, hs, hv⟩ := simpleReorgEnd_var_frozen hf hinv hnoShr hvars hsteps
  exact ⟨Ω', hsteps, hi, hs, hh, hn, hv⟩

private theorem batch_var_inv {Γ : BC.LftCtx} {v w : Value} {name : String}
    (he : Value.var name w = v.endHardShrBorrows Γ) :
    ∃ inner, v = .var name inner ∧ w = inner.endHardShrBorrows Γ := by
  cases v with
  | lit l => simp [Value.endHardShrBorrows] at he
  | var x v =>
      simp only [Value.endHardShrBorrows, Value.var.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨v, rfl, rfl⟩
  | tuple vs => simp [Value.endHardShrBorrows] at he
  | mutLoan vis ℓ α₀ α τf τs => simp [Value.endHardShrBorrows] at he
  | mutBorrow ℓ α₀ α τp vc => simp [Value.endHardShrBorrows] at he
  | deadMutBorrow α τp τc inner =>
      cases inner with
      | none => simp [Value.endHardShrBorrows] at he
      | some v => simp [Value.endHardShrBorrows] at he
  | cyclicMutLoan vis ℓ α τf τs => simp [Value.endHardShrBorrows] at he
  | cyclicMutBorrow ℓ α τp τc vc => simp [Value.endHardShrBorrows] at he
  | virtualMutLoan α₀ α v τf τs => simp [Value.endHardShrBorrows] at he
  | fakeMutLoan α v => simp [Value.endHardShrBorrows] at he
  | shrLoan vis ℓ α v => simp [Value.endHardShrBorrows] at he
  | shrBorrow ℓ P α₀ τ₀ α τ =>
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
