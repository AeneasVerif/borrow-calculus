module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.ForgetRouteM21
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.ForgetRouteM40
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OrcLoanForgettable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksMoving
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealM18
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldEndableM29
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldSealLoanM30
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FoldArgLoanM30
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.VisibleInitM17
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TCur
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.PinsPendingHctx
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.Evidence
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.LiveView
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SourceAt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TckScoped371
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Cover380
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.R3Forall2
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Wire
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterRevealedSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.K4Landed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre
import all BorrowCheck.LLBCA.Proofs.ProtWP2


/-!
# `frozen_kill_steps` at the exit of Reorg-EndLifetimes

Route B of `reports/bc3-assess-fks-phase.md` (§3.3): `frozen_kill_steps` is not carried by
`Env.ReorgInvariant`; it is re-established once, at the exit of the phase, from its value at the
entry and the trace of `ReorgEnd` steps, as `outer_frozen` is
(`Env.OuterFramesFrozen.reorgEnd_exit`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {H : Lifetime → Prop}

/-- The batch of hard shared borrows is a run of `ReorgEnd` steps. -/
private theorem ShrEnvEnd.toReorgEnd' {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : ShrEnvEnd Γ Ω Ω') : ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih =>
      cases hlast with
      | kill hr hd hw => exact .tail ih (.shrBorrowKill hr hd hw)

/-- **Kill monotonicity along `current ≤ initial`** (G-frame, `reports/bc3-gframe.md` §1.3 step 4):
    a kill-step at the current lifetime `ρ` of a borrow is one at its initial lifetime. -/
theorem HasType.kill_le {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Α : BC.LftSet} {w : Value}
    {τ : BC.Ty} {ρ : Option Lifetime} {α₀ : Lifetime}
    (h : HasType D Δ (Ξ.killOpt ρ) Α w τ) (hle : BC.LftLe Ξ ρ (some α₀)) :
    HasType D Δ (Ξ.killOpt (some α₀)) Α w τ := by
  unfold HasType at h ⊢
  exact h.mono (BC.Ctx.Le.kill_le hle)

/-- **Kill-steps from forgettability** (the `forgettable` kind of `HidingEvidence`, G-frame,
    `reports/bc3-gframe.md` §1.3): a mutable borrow reached along forgettability steps from a
    forgettable well-formed content satisfies both forms of `frozen_kill_steps` that its current
    lifetime calls for: the killed form, and the live form when it is dead. -/
theorem Forgettable.killSteps {Δ : TyVarCtx} {Ξ : BC.LftCtx} (hD : D.WellFormed)
    {Α Α' : BC.LftSet} {inside a : Bool} {c w : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hf : Forgettable D Δ Ξ Α inside c) (hwf : c.WellFormed D Δ Ξ Α' a)
    (hlive : ∀ η ∈ c.hidden, η ∈ Ξ.live) (hP : c.ForgetAlong P)
    (hr : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p ∧ (α = none → HasType D Δ Ξ ∅ w τ_p) := by
  have hk : HasType D Δ (Ξ.killOpt α) ∅ w τ_p :=
    Forgettable.forgetAlong_mutBorrow hD hf hwf hlive hP hr
  obtain ⟨Α'', hw⟩ := hwf.read hr hD
  refine ⟨HasType.kill_le hk hw.1, fun hα => ?_⟩
  subst hα
  exact hk

/-- **Kill-step of a forgettable reserved borrow view** (`reports/bc3-assess-res-fks.md` §2.2 (a)):
    the BC view `mutb(β^?, τ_f, latest)` that LLBCα forgettability records for a reserved
    borrow gives its kill-step at any `β₀` above `β^?`, and the forgettability of `latest`. -/
theorem BC.Forgettable.resKillStep {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {β : Option Lifetime} {β₀ : Lifetime} {τ_f τ_l : BC.Ty}
    (hD : D.WellFormed) (hw : (BC.Ty.mutBorrow β τ_f τ_l).WellFormed D Δ)
    (hf : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_f τ_l))
    (hle : BC.LftLe Γ β (some β₀)) :
    BC.Subtype D Δ (Γ.killOpt (some β₀)) ∅ τ_l τ_f ∧
      BC.Forgettable D Δ Γ (BC.LftSet.filterLe Γ β Α) true τ_l := by
  obtain ⟨hsub, hfl⟩ := BC.Forgettable.mutBorrow_inv hD hw hf
  exact ⟨hsub.mono (BC.Ctx.Le.kill_le hle), hfl⟩

/-- The BC view of a reserved borrow's forgettability is well formed. -/
theorem resBorrowView_wellFormed {Δ : BC.TyVarCtx} {β : Option Lifetime}
    {τ_f τ_p : BC.Ty} {τs : List BC.Ty}
    (hc : BC.Compat D (latestFuture τ_p τs) τ_f) (hf : τ_f.WellFormed D Δ)
    (hp : τ_p.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (BC.Ty.mutBorrow β τ_f (latestFuture τ_p τs)).WellFormed D Δ := by
  refine BC.Ty.WellFormed.mutBorrow_iff.mpr
    ⟨BC.Compat.symm hc, hf, latestFuture_bcWellFormed hp hs, ?_⟩
  cases β with
  | none => simp [BC.LftVar.ClosedIn]
  | some b => simp [BC.LftVar.ClosedIn]

/-- **Reserved kill-steps from forgettability** (`reports/bc3-assess-res-fks.md` §2.2 (a)): a
    reserved borrow reached along forgettability steps from a forgettable well-formed content has
    its kill-step at its initial future lifetime, `kill(Ξ, β₀) ⊢ latest(τ_p, τ_s) ≤ τ_f`, and its
    latest promise forgettable (the `endable_source` its initial lifetime calls for). -/
theorem Forgettable.forgetAlong_resBorrow {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {τ_p τ_f_0 τ_f : BC.Ty} {τs : List BC.Ty} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlong P →
    Read v P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    BC.Subtype D Δ.toBC (Γ.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
      ∃ Α'', BC.Forgettable D Δ.toBC Γ Α'' true (latestFuture τ_p τs)
  | [], v, Α, Α', inside, a, hf, hwf, _, _, hr => by
      have hv := Read.det hr (.base rfl rfl)
      subst hv
      cases hf with
      | resBorrow hv hbc =>
          cases hv
          obtain ⟨-, hβ, -, -, -, hc, -, hp, hfw, hs⟩ := hwf
          obtain ⟨hk, hfl⟩ := BC.Forgettable.resKillStep hD
            (resBorrowView_wellFormed hc hfw hp hs) hbc hβ
          exact ⟨hk, _, hfl⟩
      | _ => simp_all
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨c, hc, hcP⟩ := hP
      have hch := Value.childAt_of_forgetChildAt hc
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfc⟩ := hf.forgetChild hc hwf hlive
      exact Forgettable.forgetAlong_resBorrow hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hcP hrd

/-- **Cyclic reserved kill-steps from forgettability** (`reports/bc3-assess-res-fks.md` §2.4):
    as `Forgettable.forgetAlong_resBorrow`, for a cyclic reserved borrow. -/
theorem Forgettable.forgetAlong_cyclicResBorrow {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlong P →
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
    BC.Subtype D Δ.toBC (Γ.killOpt (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
      ∃ Α'', BC.Forgettable D Δ.toBC Γ Α'' true (latestFuture τ_p τs)
  | [], v, Α, Α', inside, a, hf, hwf, _, _, hr => by
      have hv := Read.det hr (.base rfl rfl)
      subst hv
      cases hf with
      | cyclicResBorrow hv hbc =>
          cases hv
          obtain ⟨hβ, -, hc, -, -, hfw, hp, hs⟩ := hwf
          obtain ⟨hk, hfl⟩ := BC.Forgettable.resKillStep hD
            (resBorrowView_wellFormed (BC.Compat.symm hc) hfw hp hs) hbc hβ
          exact ⟨hk, _, hfl⟩
      | _ => simp_all
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨c, hc, hcP⟩ := hP
      have hch := Value.childAt_of_forgetChildAt hc
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfc⟩ := hf.forgetChild hc hwf hlive
      exact Forgettable.forgetAlong_cyclicResBorrow hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hcP hrd

/-! ### Entry: the killed-context form -/

/-- The outer part of `frozen_kill_steps`: the clauses of the borrows outside the current frame
    whose initial lifetime is neither frozen nor hidden. It is what the phase reads of
    `frozen_kill_steps` at its entry (`Env.PhaseOuterFacts`); it involves no protected lifetime
    and no anchor chain. -/
def Env.OuterKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset →
    (¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)

theorem Env.FrozenKillStepsV1.outer {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω) : Env.OuterKillSteps D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hn hf =>
    (h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨ho, hn⟩, hf⟩).imp (fun h₁ ha => h₁ (.inl ha)) id

theorem Env.FrozenKillStepsPreWrap.outer {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsPreWrap D Δ Γ Ω) : Env.OuterKillSteps D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hn hf =>
    h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨ho, hn⟩, hf⟩

/-- **Entry of the phase** (`reports/bc3-assess-fks-phase.md` §1.1): the outer part of
    `frozen_kill_steps(Γ)` gives that of `frozen_kill_steps(kill(Γ, Α))`, by kill monotonicity;
    the frozen lifetimes survive the kill (`no_outlive_frozen`). -/
theorem Env.OuterKillSteps.killSet {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hgroup : BC.NoOutliveFrozen Γ Alpha) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : Env.OuterKillSteps D Δ Γ Ω) : Env.OuterKillSteps D Δ (Γ.kill Alpha) Ω := by
  classical
  have hle := Env.hctx_le_mono (Ω := Ω) (BC.Ctx.Le.killSet_self Γ Alpha) hX
    (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hn hf
  rw [hgroup.killSet_frozen] at hn
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hn hf
  exact ⟨fun ha => (h₁ ha).mono hle, fun ha => (h₂ ha).mono (hle.kill _)⟩

/-- **Entry of the phase with the MB-Keep clause** (`reports/bc3-assess-fks-phase.md` §1.2;
    `reports/bc3-assess-tcur.md` §3.3, option (a2)). The mid-phase relation is read with the
    protection and the hidden chains of the phase start, in the context of the phase. A tracked
    borrow with a hidden initial lifetime is unprotected, so its current lifetime is `∅`, `α₀` or
    a lifetime of its chain (weak T-cur, `Env.mutBorrow_current_weak`); a chain lifetime is hidden,
    hence live in the phase context, so the MB-Keep clause holds vacuously. For a tracked borrow
    outside the current frame the clause is the premise `houter`. -/
theorem Env.FrozenKillStepsKeep.of_entry {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (houter : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p) :
    Env.FrozenKillStepsKeep D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      (Env.prot Γ Ω) (fun α₀ => insert α₀ (Env.chain Ω α₀)) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.frozenKillSteps.1
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  rw [hgroup.killSet_frozen] at hcond
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  have hkeep : BC.LftDead Ξ α → BC.LftLive Ξ α₀ → α ≠ none → HasType D Δ Ξ ∅ w τ_p := by
    intro hd hl hne
    obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hne
    rcases hcond with h | ⟨hout, hfr⟩
    · obtain ⟨hα₀, hP⟩ := Finset.mem_sdiff.mp h
      rcases Env.mutBorrow_current_weak hwf hhw hr (List.mem_toFinset.mp hα₀) with
        h | h | ⟨x, h, hx⟩ | h
      · cases h
      · cases h
        exact absurd hl (BC.LftDead.not_live hd)
      · cases h
        cases hd with
        | dead hdeq hn => cases hdeq; exact (hn ((Env.hctx_live_mem_iff _ _ _).2
            (.inr (List.mem_toFinset.mp (Env.chain_subset_hidden Ω α₀ hx))))).elim
        | emptyDead hdeq => cases hdeq
      · exact absurd h hP
    · exact houter π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout
        (fun h => hfr (Finset.mem_union_left _ h))
        (fun h => hfr (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) hd hl
  by_cases hk : α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀
  · have hlive := hkeep hk.2.1 hk.2.2 hk.1
    refine ⟨fun _ => hlive, fun _ => ?_⟩
    unfold HasType at hlive ⊢
    exact hlive.mono (BC.Ctx.Le.kill_self _ _)
  · have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
      rcases hfold with h | h
      · refine fun hi => h ?_
        obtain ⟨η, hη, hi'⟩ := hi.exists_hiding
        exact ⟨η, Finset.mem_insert.mpr hη, hi'⟩
      · exact absurd h hk
    obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold₀⟩
    refine ⟨fun ha => ?_, fun ha => (h₂ ha).mono (hle.kill _)⟩
    rcases ha with ha | ha
    · exact (h₁ (.inl ha)).mono hle
    · by_cases hα : α = none
      · exact (h₁ (.inl hα)).mono hle
      · exact absurd ⟨hα, ha⟩ hk

/-- The clauses of the borrows that **leave** the protected set during the phase
    (`α₀ ∈ prot(Γ, Ω) \ prot(kill(Γ, Α), Ω)`), at the phase entry `Ω`, in `Ξ = kill(Γ, Α)^Ω`:
    the entry premise of the V9 route (`reports/bc3-assess-v9.md` §3, Step B). -/
def Env.LeaveEntry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    α₀ ∈ Env.prot Γ Ω → α₀ ∉ Env.prot (Γ.kill Alpha) Ω →
    (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω.InsideFoldedHiding π η) ∨
      (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
        BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)) →
    (α = none ∨
        (BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
          BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀) →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) ∅ w τ_p)

/-- **The run certificate started at the exit protection** (V9 route, Step B): the side relation
    `Env.FrozenKillStepsKeep` with the protected set `prot(kill(Γ, Α), Ω)`, which the run keeps
    (the anchor pairs are constant), from the entry clauses of the borrows that leave protection
    (`Env.LeaveEntry`) and those of `Env.FrozenKillStepsKeep.of_entry`. -/
theorem ReorgEnd.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') : Ω'.upConstraints = Ω.upConstraints := by
  induction hstep with
  | refl => rfl
  | tail _ hlast ih =>
      exact (DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hlast).upEq.trans ih

theorem Env.FrozenKillStepsKeep.of_entry_exitProt {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (houter : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hleave : Env.LeaveEntry D Δ Γ Alpha Ω) :
    Env.FrozenKillStepsKeep D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      (Env.prot (Γ.kill Alpha) Ω) (fun α₀ => insert α₀ (Env.chain Ω α₀)) Ω := by
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  by_cases hP : α₀ ∈ Env.prot Γ Ω
  · rcases hcond with h | ⟨-, hnf⟩
    · exact hleave π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hP (Finset.mem_sdiff.mp h).2 hfold
    · exact absurd (Finset.mem_union_right _ (Env.prot_subset_hidden Γ Ω hP)) hnf
  · refine Env.FrozenKillStepsKeep.of_entry hinv hgroup hup_live houter π_b ℓ α₀ α τ_p_0 τ_p w
      ⟨hr, hnv, ?_, hfold⟩
    rcases hcond with h | h
    · exact .inl (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1, hP⟩)
    · exact .inr h

/-- A root of the phase entry whose endable evidence exists: an anonymous binding, or a named
    binding of the current frame endable in the phase context. -/
def Env.EvidenceRoot (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (pos : Nat) : Prop :=
  ∃ b root, Ω.bindings[pos]? = some (b, root) ∧
    (b = .anon ∨ (pos < Ω.curFrame.bindings.length ∧
      root.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)))

/-- **`Env.LeaveEntry` from the entry evidence** (V9 route, Step B): a leaving borrow with a
    dead view below an evidence root is re-typed by `Env.ReorgInvariant.deadView_hasType`; the
    rest (live views; roots without evidence: `HardCovered` / `NoHard` named roots at the CallPtr
    entry, outer frames) is the residual `hres`. -/
theorem Env.ReorgInvariant.leaveEntry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env} (hri : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hres : ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
      α₀ ∈ Env.prot Γ Ω → α₀ ∉ Env.prot (Γ.kill Alpha) Ω →
      (¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∨ ¬ Env.EvidenceRoot D Δ Γ Alpha Ω π.pos) →
      (α = none ∨
          (BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀) →
        HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) ∅ w τ_p)) :
    Env.LeaveEntry D Δ Γ Alpha Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hP hnP _
  by_cases hgood : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
      Env.EvidenceRoot D Δ Γ Alpha Ω π.pos
  · obtain ⟨hd, b, root, hget, hroot⟩ := hgood
    have hrd : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      cases hr with
      | base hl hrd =>
          have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
          obtain rfl := Option.some.inj (hl.symm.trans hl')
          exact hrd
    have ht := hri.deadView_hasType hget hroot hrd hd
    have hD := hri.wellFormed.declsWf
    obtain hv := Env.wellFormed_read_at hri.wellFormed.bindingsWf hr hD
    refine ⟨fun _ => ht, fun _ => HasType.kill_le ?_ hv.1⟩
    rwa [BC.LftCtx.kill_eq_of_dead hd]
  · refine hres π ℓ α₀ α τ_p_0 τ_p w hr hnv hP hnP ?_
    by_cases hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α
    · exact .inr fun hg => hgood ⟨hd, hg⟩
    · exact .inl hd

/-! ### T-cur outside the current frame (`reports/bc3-r15w1-fksexit.md` Milestone 4) -/

/-- Killing a lifetime dead in a weaker context stays below it. -/
theorem BC.Ctx.Le.kill_of_dead {Γ₀ Ξ : BC.LftCtx} (h : BC.Ctx.Le Γ₀ Ξ) {a : Option Lifetime}
    (hd : BC.LftDead Ξ a) : BC.Ctx.Le (Γ₀.killOpt a) Ξ :=
  (h.kill a).trans (BC.Ctx.Le.kill_dead hd)

/-- **O1 at the phase entry** (FKS v2, R2): the outer-view conjunct of v2 at the entry, lifted
    into the phase context `Ξ = kill(Γ, Α)^Ω` (frozen lifetimes are those of `Γ`). -/
theorem Env.FrozenKillStepsV2.outerViewEntry {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (h : Env.FrozenKillStepsV2 D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.OuterViewKillStepsAt D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden Ω := by
  classical
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hα₀ ha haf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  rw [hgroup.killSet_frozen] at haf
  have hk := h.2 π_b ℓ α₀ a τ_p_0 τ_p w
    ⟨hr, hnv, hout, fun hm => hα₀ (List.mem_toFinset.mp hm),
      fun hm => ha (List.mem_toFinset.mp hm), haf⟩
  unfold HasType at hk ⊢
  exact hk.mono (hle.kill (some a))

/-- **T-cur outside the current frame from FKS v2** (`reports/bc3-spec-fks-v2.md`, R1): the
    premise `houter` of `Env.FrozenKillStepsKeep.of_entry`, from the outer-view conjunct of v2 at
    the phase entry. The current lifetime `a`, dead in the phase context, is not frozen (frozen
    lifetimes stay live through `kill(Γ, Α)`), and its kill-step lifts into the phase context. -/
theorem Env.FrozenKillStepsV2.houter {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (h : Env.FrozenKillStepsV2 D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p := by
  classical
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout _ hα₀ hd _
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have haf : a ∉ Γ.frozen := by
    intro hf
    have hK : a ∈ (Γ.kill Alpha).frozen := by rw [hgroup.killSet_frozen]; exact hf
    cases hd with
    | dead hdeq hn => cases hdeq; exact hn ((Env.hctx_live_mem_iff _ _ _).2
        (.inl ((Γ.kill Alpha).frozenLive hK)))
    | emptyDead hdeq => cases hdeq
  have hk := h.2 π_b ℓ α₀ a τ_p_0 τ_p w
    ⟨hr, hnv, hout, fun hm => hα₀ (List.mem_toFinset.mp hm),
      fun hm => Env.hctx_not_dead_of_hidden (List.mem_toFinset.mp hm) hd, .inl haf⟩
  unfold HasType at hk ⊢
  exact hk.mono (BC.Ctx.Le.kill_of_dead hle hd)

/-- **The kill-step of a tracked borrow at its current lifetime, from the state**
    (`reports/bc3-gframe.md` §1.3): a mutable borrow at a position BC does not see lies in a
    forgettable context — an anonymous binding (`Env.AnonDroppable`), or the content of a `⊥`, of
    a reserved loan that is not reserved, of a cyclic reserved loan or of a virtual loan (local
    WF) — which gives its kill-step at its current lifetime (`Forgettable.forgetAlong_mutBorrow`),
    or below a typed container; a var payload is frozen. -/
theorem Env.killStep_or_typedContainer {Δ : TyVarCtx} {K : BC.LftCtx} {E : Env} {ad : Bool}
    (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ E.VisiblePath π)
    (hfr : α₀ ∉ K.frozen ∨ ∃ a, α = some a ∧ a ∉ K.frozen) :
    HasType D Δ (K.killOpt α) ∅ w τ_p ∨
      ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
        EnvRead E π_y y ∧ y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y) ∧
        y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = π.pos ∧
        π.projs = π_y.projs ++ e :: R := by
  obtain ⟨p, P⟩ := π
  obtain ⟨root, hl', hrr⟩ : ∃ root, E.lookup p = some root ∧
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl'
  change root' = root at hroot
  subst hroot
  have hmem : (b, root') ∈ E.bindings := List.mem_of_getElem? hget
  have hwfr : root'.WellFormed D Δ K ∅ ad := hwfb _ hmem
  have hlv : ∀ {Q : PathElems} {c : Value}, Read root' Q c → ∀ η ∈ c.hidden, η ∈ K.live :=
    fun hQ η hη => hlive η (List.mem_flatMap.mpr ⟨(b, root'), hmem, hQ.hidden_subset η hη⟩)
  have hforget : ∀ {Q R : PathElems} {c : Value} {Α : BC.LftSet} {inside : Bool},
      Read root' Q c → Forgettable D Δ K Α inside c →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ (K.killOpt α) ∅ w τ_p ∨
        ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
          EnvRead E π_y y ∧ y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y) ∧
          y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = p ∧
          P = π_y.projs ++ e :: R := by
    intro Q R c Α inside hQ hf hR hP
    obtain ⟨Α', hwfc⟩ := hwfr.read hQ hD
    rcases Forgettable.killStep_or_blocked hD (.inl ⟨_, _, hf⟩) hwfc (hlv hQ) hR with
      hk | ⟨Q', e, R', y, d, rfl, hy, hyd, hdR, ⟨name, rfl⟩ |
        ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩⟩
    · exact .inl hk
    · obtain ⟨Α'', hwfy⟩ := hwfr.read (hQ.append hy) hD
      obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
      have hfz' := Value.Frozen.read hfz hdR
      rcases hfr with h | ⟨a, rfl, ha⟩
      · exact absurd hfz'.1 h
      · exact absurd hfz'.2.1 ha
    · exact .inr ⟨⟨p, Q ++ Q'⟩, _, e, d, R', .base hl' (hQ.append hy), .inr rfl,
        .inl rfl, hyd, hdR, rfl, by simp [hP]⟩
  cases b with
  | anon => exact hforget (Q := []) (.base rfl rfl) (hanon hmem rfl) hrr rfl
  | named x =>
      rcases hrr.visibleAlong_cover' with hvis | ⟨Q, e, R, y, c, rfl, hQv, hy, hyc, hyv, hcR⟩
      · exact absurd ⟨x, root', hget, hvis⟩ hnv
      have hQc : Read root' (Q ++ [e]) c := hy.append (Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩)
      have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
      obtain ⟨Α'', hwfy⟩ := hwfr.read hy hD
      rcases Value.visibleBlocked_cases hyc hyv with
        ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
          ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
          ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
        have hfz' := Value.Frozen.read hfz hcR
        rcases hfr with h | ⟨a, rfl, ha⟩
        · exact absurd hfz'.1 h
        · exact absurd hfz'.2.1 ha
      · exact .inr ⟨⟨p, Q⟩, y, e, c, R, .base hl' hy, htc,
          .inr ⟨x, root', hget, hQv.upToFolded⟩, hyc, hcR, rfl, rfl⟩
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc (hwfy.2.2.2.2.2.2.2.1 rfl).2.2 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP

/-- The borrows of `Ω` below a path `π_w` that lie below an anchored ADT value, or below a typed
    container at a position visible up to folded values: the open part of the re-typing of the
    content a `ReorgEnd` step moves (CE-A1 for an anchored value; G-R2 for a folded field; a
    PMB/CMB/ARL/ARB content BC sees). PMB/CMB contents inside a forgettable context are re-typed
    (`Forgettable.killStep_or_blocked`). The clauses are those of the Keep relation: the live
    form at a dead (or `∅`) view and the killed form, i.e. consequences of TC-K
    (`reports/bc3-assess-typedcontainer.md` §1.1), for a non-exempt borrow (the exemption premise
    of `Env.FrozenKillStepsKeep`); no live form inside a folded value (TC-L is false before the
    post-phase wrap). -/
def Env.TypedContainerBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (P : Finset Lifetime) (C : Lifetime → Finset Lifetime) (X : List Lifetime) (Ω : Env)
    (π_w : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
    EnvRead Ω (π_w ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π_w ++ S) →
    (α₀ ∈ X.toFinset \ P ∨ (Ω.OutsideCurFrame (π_w ++ S) ∧ α₀ ∉ Γ.frozen ∪ X.toFinset)) →
    (¬ (∃ η ∈ C α₀, Ω.InsideFoldedHiding (π_w ++ S) η) ∨
      (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)) →
    EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
    y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π_y.pos = (π_w ++ S).pos →
    (π_w ++ S).projs = π_y.projs ++ e :: R →
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- The clauses of `frozen_kill_steps` before the wrap at a borrow `MB(ℓ, α₀, α, τ_p_0, τ_p, w)`
    at a path of a state (the live form at a dead view, the killed form). -/
def Env.EstClauses (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (_Ω : Env) (_π : Path)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
    HasType D Δ Ξ ∅ w τ_p) ∧
  (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- **The clauses of TC-K with the view form at a hidden initial lifetime** (round m309A, END-FVH-T
    of `reports/bc3-wI-m303.md`; m303I's design, adopted by the attack `reports/bc3-wC-m305.md`):
    `Env.EstClauses`, and, when `α₀` is hidden at the phase start `Ω₀`, the kill-step at the view.
    The conclusion of `ReorgEnd.TckResidual` and of the residue `ReorgEnd.tckResidual_open_TODO`;
    its second conjunct gives F‴ₕ at the end of the checked End run
    (`ReorgEnd.fksVH_runExit_m303I`, `Call/Frame/EndFvh303.lean`). The old readers take `.1`. -/
def Env.EstClausesV_m303I (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω₀ u : Env) (π : Path)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  Env.EstClauses D Δ Ξ u π α₀ α τ_p w ∧ (α₀ ∈ Ω₀.hidden → HasType D Δ (Ξ.killOpt α) ∅ w τ_p)

/-- A borrow at `π` lies below the content of a typed container that is anchored or at a position
    visible up to folded values (the containers of `Env.TypedContainerBelow`). -/
def Env.BelowTypedContainer (Ω : Env) (π : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
    EnvRead Ω π_y y ∧ y.IsTypedContainer ∧ (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) ∧
    y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = π.pos ∧
    π.projs = π_y.projs ++ e :: R

/-- **EST at the exit, reduced, at one leaving borrow** (stage 8, S8c;
    `reports/bc3-assess-typedcontainer.md` §1.1): from TC-K (`hK`) of a non-exempt leaving borrow
    below a typed container, the live form at a dead (or `∅`) view and the killed form. Round
    m107B: TC-K is stated as these clauses (`Env.EstClauses`); the step from the kill-step at the
    current lifetime (kill monotonicity along `α ≤ α₀`) is `Env.estPair_of_killStep_m107B`. -/
theorem Env.TypedContainerBelow.of_leaving_at {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {P₀ : Finset Lifetime} {Ω : Env}
    (hK : ∀ π ℓ α₀ α τ_p_0 τ_p w, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Ω.VisiblePath π → Ω.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w →
      α₀ ∈ Ω.hidden.toFinset \ (Ω.hidden.toFinset \ (P₀ \ Env.prot K Ω)) →
      (¬ Ω.InsideFoldedHidingChain π α₀) →
      Env.EstClauses D Δ Ξ Ω π α₀ α τ_p w)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hleave : α₀ ∈ Ω.hidden.toFinset \ (Ω.hidden.toFinset \ (P₀ \ Env.prot K Ω)))
    (hx : ¬ Ω.InsideFoldedHidingChain π α₀) :
    ∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
      EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π_y.pos = π.pos →
      π.projs = π_y.projs ++ e :: R → Env.EstClauses D Δ Ξ Ω π α₀ α τ_p w := by
  intro π_y y e c R hy hty hvis hc hR hpos hproj
  exact hK _ _ _ _ _ _ _ hr hnv ⟨π_y, y, e, c, R, hy, hty, hvis, hc, hR, hpos, hproj⟩ hleave hx

/-- **The clauses below a written path, from the state** (G-frame, `reports/bc3-gframe.md` §1.3):
    from the kill-step at the current lifetime (`Env.killStep_or_typedContainer`), the killed
    form by kill monotonicity along `α ≤ α₀`, the live form when the current lifetime is `∅` or
    dead; a borrow inside a folded value not hiding its initial lifetime, and any borrow below a
    typed container, are `Env.TypedContainerBelow`. -/
theorem Env.FrozenKillStepsKeepBelow.of_state_at {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {P : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} {π_w : Path} {ad : Bool} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ ad)
    (hlive : ∀ η ∈ Ω.hidden, η ∈ Ξ.live)
    (hanon : Env.AnonDroppable D Δ Ξ Ω)
    (hXfr : ∀ a ∈ X, a ∉ Γ.frozen) (hPX : ∀ a ∈ P, a ∈ X)
    (hfrΞ : ∀ a ∈ Ξ.frozen, a ∈ Γ.frozen ∨ a ∈ P)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω (π_w ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ Ω.VisiblePath (π_w ++ S))
    (hcond : α₀ ∈ X.toFinset \ P ∨ (Ω.OutsideCurFrame (π_w ++ S) ∧ α₀ ∉ Γ.frozen ∪ X.toFinset))
    (hres' : ∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
      EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      π_y.pos = (π_w ++ S).pos → (π_w ++ S).projs = π_y.projs ++ e :: R →
      (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) → HasType D Δ Ξ ∅ w τ_p) ∧
        (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)) :
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p) := by
  set K := Ξ
  have hfr : α₀ ∉ K.frozen := by
    intro hK
    rcases hcond with h | ⟨-, h⟩
    · obtain ⟨hx, hP⟩ := Finset.mem_sdiff.mp h
      rcases hfrΞ α₀ hK with h' | h'
      · exact hXfr α₀ (List.mem_toFinset.mp hx) h'
      · exact hP h'
    · rcases hfrΞ α₀ hK with h' | h'
      · exact h (Finset.mem_union_left _ h')
      · exact h (Finset.mem_union_right _ (List.mem_toFinset.mpr (hPX α₀ h')))
  rcases Env.killStep_or_typedContainer hD hwfb hlive hanon hr hnv (.inl hfr) with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩
  · obtain ⟨Α, hv⟩ : ∃ Α, (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ K Α true := by
      cases hr with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          exact (hwfb _ (List.mem_of_getElem? hget)).read hrd hD
    refine ⟨fun ha => ?_, fun _ => HasType.kill_le hk hv.1⟩
    rcases ha with rfl | ⟨hd, -⟩
    · exact hk
    · unfold HasType at hk ⊢
      exact hk.mono (BC.Ctx.Le.kill_dead hd)
  · exact hres' π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆


/-- `Env.FrozenKillStepsKeepBelow.of_state_at` at every borrow below `π_w`. -/
theorem Env.FrozenKillStepsKeepBelow.of_state {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {P : Finset Lifetime} {C : Lifetime → Finset Lifetime}
    {X : List Lifetime} {Ω : Env} {π_w : Path} {ad : Bool} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ ad)
    (hlive : ∀ η ∈ Ω.hidden, η ∈ Ξ.live)
    (hanon : Env.AnonDroppable D Δ Ξ Ω)
    (hXfr : ∀ a ∈ X, a ∉ Γ.frozen) (hPX : ∀ a ∈ P, a ∈ X)
    (hfrΞ : ∀ a ∈ Ξ.frozen, a ∈ Γ.frozen ∨ a ∈ P)
    (hres : Env.TypedContainerBelow D Δ Γ Ξ P C X Ω π_w) :
    Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C X Ω π_w := by
  rintro S ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  exact Env.FrozenKillStepsKeepBelow.of_state_at hD hwfb hlive hanon hXfr hPX hfrΞ
    hr hnv hcond (fun π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆ =>
      hres S ℓ α₀ α τ_p_0 τ_p w π_y y e c R hr hnv hcond hfold h₁ h₂ h₀ h₃ h₄ h₅ h₆)
/-- **T-cur outside the current frame, up to typed containers** (`reports/bc3-r15w1-fksexit.md`
    Milestone 4): a tracked mutable borrow whose current lifetime `a` is dead in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}` lies in a forgettable context (an anonymous binding, or
    the content of a `⊥`, of a reserved loan that is not reserved, of a cyclic reserved loan or of
    a virtual loan), which gives its kill-step at `a` (`Forgettable.forgetAlong_mutBorrow`), hence
    its live form in `Ξ`; a var payload is frozen. What remains is the borrows below a typed
    container (`hres`). -/
theorem Env.SimInvariant.houter {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hres : ∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Ω.OutsideCurFrame π_y → α₀ ∉ Γ.frozen →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω) ∅ w τ_p := by
  classical
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hfr hnh hd hl
  have hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := hinv.core.anonDroppable
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  set K := Env.hctx Γ Ω
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  have hle : BC.Ctx.Le K Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hkill : BC.Ctx.Le (K.killOpt (some a)) Ξ := BC.Ctx.Le.kill_of_dead hle hd
  have hlive : ∀ η ∈ Ω.hidden, η ∈ K.live :=
    fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr hη)
  have hfrK : α₀ ∉ K.frozen := fun h => hfr ((Env.mem_hctx_frozen_of_not_hidden hnh).mp h)
  rcases Env.killStep_or_typedContainer hD hwf.bindingsWf hlive hanon hr hnv
      (.inl hfrK) with
    hk | ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, -⟩
  · unfold HasType at hk ⊢
    exact hk.mono hkill
  · refine hres π_y y e c R ℓ α₀ a τ_p_0 τ_p w h₁ h₂ h₀ h₃ h₄ ?_ hfr hd hl
    unfold Env.OutsideCurFrame at hout ⊢
    rw [h₅]
    exact hout

/-! ### The closing End -/

private theorem getElem?_rel_of_pointwise {α β : Type} {R : α → β → Prop} {xs : List α}
    {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] (ys[i]'(hlen ▸ hi))) (i : Nat) :
    Option.Rel R xs[i]? ys[i]? := by
  by_cases hi : i < xs.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi)]
    exact .some (h i hi)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact .none

/-- A closing End relates the children that `toBC` converts. -/
theorem Value.EndLifetimes.visibleChildAt {Ξ : BC.LftCtx} {v w : Value}
    (h : Value.EndLifetimes D Ξ v w) (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Ξ) (v.visibleChildAt e) (w.visibleChildAt e) := by
  cases h with
  | @resLoan v w c c' res =>
      subst_vars
      cases res with
      | false =>
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt]
          exact .none
      | true =>
        cases e with
        | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt]
          exact .none
        | loan =>
          simp only [Value.visibleChildAt]
          exact .some ‹_›
  | @tuple v w vs ws hv hw hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | @variants v w T n τs ρs vs ws V V' hv hw hlen hes hty =>
      subst_vars
      obtain ⟨τs', V'', he, -, -, hVl, -⟩ := BC.Ty.EndLifetimes.variants_inv hty
      cases he
      cases e with
      | field i =>
          simp only [Value.visibleChildAt]
          rw [← hVl]
          by_cases hn : n < V.length
          · rw [if_pos hn, if_pos hn]
            exact getElem?_rel_of_pointwise hlen hes i
          · rw [if_neg hn, if_neg hn]
            exact .none
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | lit | var | mutLoan | cyclicMutLoan | shrBorrow | deadShrBorrowNone | deadShrBorrowSome | resBorrow
    | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | botNone | botSome
    | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | adt | fnPtr =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp only [Value.visibleChildAt]
        exact .none
  | fakeMutLoan | shrLoan =>
      subst_vars
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
        simp only [Value.visibleChildAt]
        exact .none
      | loan =>
        simp only [Value.visibleChildAt]
        exact .some ‹_›
  | box | mutBorrow =>
      subst_vars
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
        simp only [Value.visibleChildAt]
        exact .none
      | deref =>
        simp only [Value.visibleChildAt]
        exact .some ‹_›
  | ifThenElse =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field =>
        simp only [Value.visibleChildAt]
        exact .none
      | ifThenElse =>
        simp only [Value.visibleChildAt]
        exact .some ‹_›

/-- A closing End relates the children entered by paths visible up to folded values. -/
theorem Value.EndLifetimes.upToFoldedChildAt {Ξ : BC.LftCtx} {v w : Value}
    (h : Value.EndLifetimes D Ξ v w) (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Ξ) (v.upToFoldedChildAt e) (w.upToFoldedChildAt e) := by
  cases h with
  | @resLoan v w c c' res =>
      subst_vars
      cases res with
      | false =>
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.upToFoldedChildAt]
          exact .none
      | true =>
        cases e with
        | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.upToFoldedChildAt]
          exact .none
        | loan =>
          simp only [Value.upToFoldedChildAt]
          exact .some ‹_›
  | @tuple v w vs ws hv hw hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | @adt v w T n αs αs' θ₀ θ'₀ ts ts' vs ws ηs ζ ζ' φ hv hw hlenα hα hlenτ het hθ hlen hes hζ =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | @variants v w T n τs ρs vs ws V V' hv hw hlen hes hty =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | deref | loan | bot | var | cycle | ifThenElse => exact .none
  | lit | var | mutLoan | cyclicMutLoan | shrBorrow | deadShrBorrowNone | deadShrBorrowSome | resBorrow
    | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | botNone | botSome
    | deadMutBorrowNone | deadMutBorrowSome | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fnPtr =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp only [Value.upToFoldedChildAt]
        exact .none
  | fakeMutLoan | shrLoan =>
      subst_vars
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
        simp only [Value.upToFoldedChildAt]
        exact .none
      | loan =>
        simp only [Value.upToFoldedChildAt]
        exact .some ‹_›
  | box | mutBorrow =>
      subst_vars
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
        simp only [Value.upToFoldedChildAt]
        exact .none
      | deref =>
        simp only [Value.upToFoldedChildAt]
        exact .some ‹_›
  | ifThenElse =>
      subst_vars
      cases e with
      | deref | loan | bot | var | cycle | field =>
        simp only [Value.upToFoldedChildAt]
        exact .none
      | ifThenElse =>
        simp only [Value.upToFoldedChildAt]
        exact .some ‹_›

/-- A closing End keeps the visible paths of a value. -/
theorem Value.EndLifetimes.visibleAlong_iff {Ξ : BC.LftCtx} :
    ∀ {P : PathElems} {v w : Value}, Value.EndLifetimes D Ξ v w →
      (v.VisibleAlong P ↔ w.VisibleAlong P)
  | [], _, _, _ => by simp [Value.visibleAlong_nil]
  | e :: P, v, w, h => by
      rw [Value.visibleAlong_cons, Value.visibleAlong_cons]
      have hr := h.visibleChildAt e
      revert hr
      generalize v.visibleChildAt e = a
      generalize w.visibleChildAt e = b
      intro hr
      cases hr with
      | none => simp
      | some hab => simpa using Value.EndLifetimes.visibleAlong_iff hab

/-- A closing End keeps the paths of a value visible up to folded values. -/
theorem Value.EndLifetimes.visibleAlongUpToFolded_iff {Ξ : BC.LftCtx} :
    ∀ {P : PathElems} {v w : Value}, Value.EndLifetimes D Ξ v w →
      (v.VisibleAlongUpToFolded P ↔ w.VisibleAlongUpToFolded P)
  | [], _, _, _ => by simp [Value.visibleAlongUpToFolded_nil]
  | e :: P, v, w, h => by
      rw [Value.visibleAlongUpToFolded_cons, Value.visibleAlongUpToFolded_cons]
      have hr := h.upToFoldedChildAt e
      revert hr
      generalize v.upToFoldedChildAt e = a
      generalize w.upToFoldedChildAt e = b
      intro hr
      cases hr with
      | none => simp
      | some hab => simpa using Value.EndLifetimes.visibleAlongUpToFolded_iff hab

/-- Two environments of the same frame shape have current frames of the same length. -/
theorem Env.curFrame_bindings_length_of_frames {Ω Ω' : Env} (h : Ω.frames = Ω'.frames) :
    Ω.curFrame.bindings.length = Ω'.curFrame.bindings.length := by
  obtain ⟨es⟩ := Ω
  obtain ⟨es'⟩ := Ω'
  induction es generalizing es' with
  | nil =>
      cases es' with
      | nil => rfl
      | cons e rest =>
          cases e with | binding | frame => simp [Env.frames] at h
  | cons e rest ih =>
      cases es' with
      | nil =>
          cases e with | binding | frame => simp [Env.frames] at h
      | cons e' rest' =>
          cases e with
          | binding =>
            cases e' with
            | binding =>
              simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at h
              simp only [Env.curFrame_cons_binding, Env.bindings_cons_binding, List.length_cons]
              exact congrArg (· + 1) (ih rest' h)
            | frame => simp [Env.frames] at h
          | frame =>
            cases e' with
            | binding => simp [Env.frames] at h
            | frame => rfl

theorem Env.EndLifetimes.outsideCurFrame_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (π : Path) :
    Ω'.OutsideCurFrame π ↔ Ω.OutsideCurFrame π := by
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_of_frames hend.1]

theorem Env.EndLifetimes.visiblePath_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (π : Path) :
    Ω'.VisiblePath π ↔ Ω.VisiblePath π := by
  have hr := List.Forall₂.getElem?_rel hend.2.1 π.pos
  unfold Env.VisiblePath
  revert hr
  generalize Ω.bindings[π.pos]? = a
  generalize Ω'.bindings[π.pos]? = b
  intro hr
  cases hr with
  | none => simp
  | @some p p' hp =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := p'
      obtain ⟨hb, hv⟩ := hp
      simp only at hb hv
      subst hb
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v, ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlong_iff).mpr hvis⟩,
        fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v', ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlong_iff).mp hvis⟩⟩

theorem Env.EndLifetimes.visiblePathUpToFolded_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (π : Path) :
    Ω'.VisiblePathUpToFolded π ↔ Ω.VisiblePathUpToFolded π := by
  have hr := List.Forall₂.getElem?_rel hend.2.1 π.pos
  unfold Env.VisiblePathUpToFolded
  revert hr
  generalize Ω.bindings[π.pos]? = a
  generalize Ω'.bindings[π.pos]? = b
  intro hr
  cases hr with
  | none => simp
  | @some p p' hp =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := p'
      obtain ⟨hb, hv⟩ := hp
      simp only at hb hv
      subst hb
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v, ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlongUpToFolded_iff).mpr hvis⟩,
        fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v', ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlongUpToFolded_iff).mp hvis⟩⟩

/-- The source of a folded value through End is the same folded value header. -/
theorem Value.EndLifetimes.foldedAdt_left_inv {Ξ : BC.LftCtx} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {w : Value}
    (h : Value.EndLifetimes D Ξ (.adt T n false αs τs υs ηs ζ φ) w) :
    ∃ αs' τs' υs' ζ', w = .adt T n false αs' τs' υs' ηs ζ' φ := by
  cases h with
  | adt hv hw =>
      cases hv
      subst hw
      exact ⟨_, _, _, _, rfl⟩
  | _ => simp_all

/-- The target of a folded value through End has the same header, and related fields. -/
theorem Value.EndLifetimes.foldedAdt_right_inv {Ξ : BC.LftCtx} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {v : Value}
    (h : Value.EndLifetimes D Ξ v (.adt T n false αs τs υs ηs ζ φ)) :
    ∃ αs' τs' υs' ζ', v = .adt T n false αs' τs' υs' ηs ζ' φ ∧
      ∀ k : Nat, Option.Rel (Value.EndLifetimes D Ξ) υs'[k]? υs[k]? := by
  cases h with
  | adt hv hw hlenα hα hlenτ het hθ hlen hes =>
      cases hw
      subst hv
      exact ⟨_, _, _, _, rfl, getElem?_rel_of_pointwise hlen hes⟩
  | _ => simp_all

theorem Env.EndLifetimes.insideFoldedHiding {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π α₀ := by
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hmem⟩ := h
  obtain ⟨w, hr', hw⟩ := hend.read_left hr
  obtain ⟨αs', τs', υs', ζ', rfl⟩ := hw.foldedAdt_left_inv
  exact ⟨π_f, e, S, T, n, αs', τs', υs', ηs, ζ', φ, hpos, hprojs, hr', hmem⟩

theorem Env.EndLifetimes.insideFoldedNotHiding {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {π : Path} {α₀ : Lifetime}
    (h : Ω'.InsideFoldedNotHiding π α₀) : Ω.InsideFoldedNotHiding π α₀ := by
  obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hmem, hk, hυ⟩ := h
  obtain ⟨v, hr', hv⟩ := hend.read_right hr
  obtain ⟨αs', τs', υs', ζ', rfl, hfields⟩ := hv.foldedAdt_right_inv
  have hrel := hfields k
  rw [hk] at hrel
  obtain ⟨u, hu', hu⟩ : ∃ u, υs'[k]? = some u ∧ Value.EndLifetimes D _ u υ := by
    cases h' : υs'[k]? with
    | none => rw [h'] at hrel; cases hrel
    | some u =>
        rw [h'] at hrel
        cases hrel with
        | some hu => exact ⟨u, rfl, hu⟩
  exact ⟨π_f, k, S, T, n, αs', τs', υs', ηs, ζ', φ, u, hpos, hprojs,
    (hend.visiblePathUpToFolded_iff π_f).mp hvis, hr', hmem, hu',
    (hu.visibleAlong_iff).mpr hυ⟩

/-- An anchor step from a lifetime of `Γ^Ω` survives the closing End (`Env.EndLifetimes.mem_anchors`). -/
theorem Env.EndLifetimes.anchorStep {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {a b : Lifetime} (hab : Env.AnchorStep Ω a b)
    (ha : a ∈ (Env.hctx Ξ Ω).live) : Env.AnchorStep Ω' a b :=
  ⟨hend.mem_anchors.mpr ⟨hab.1, ha⟩, (hend.mem_hidden b).mpr hab.2⟩

/-- A reach path from a lifetime of `Γ^Ω` survives the closing End: its later sources are hidden. -/
theorem Env.EndLifetimes.transGen {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') {a b : Lifetime}
    (h : Relation.TransGen (Env.AnchorStep Ω) a b) :
    a ∈ (Env.hctx Ξ Ω).live → Relation.TransGen (Env.AnchorStep Ω') a b := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab => exact fun ha => .single (hend.anchorStep hab ha)
  | head hac _ ih =>
      exact fun ha => .head (hend.anchorStep hac ha)
        (ih (Finset.mem_union_right _ (List.mem_toFinset.mpr hac.2)))

/-- The closing End keeps the protected lifetimes of its context (real body). -/
theorem Env.EndLifetimes.prot_subset {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') : Env.prot Ξ Ω ⊆ Env.prot Ξ Ω' := by
  intro y hy
  obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy
  exact Env.mem_reach.mpr ⟨ζ, hζ, hend.transGen ht (Finset.mem_union_left _ hζ)⟩

/-- The closing End keeps the hidden anchor chains (real body): their sources are hidden. -/
private theorem Env.EndLifetimes.chain_subset {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (α₀ : Lifetime) : ∀ y ∈ Env.chain Ω α₀,
      y ∈ Env.chain Ω' α₀ := by
  intro y hy
  have step : ∀ {a b}, Env.ChainStep Ω a b → Env.ChainStep Ω' a b := fun hab =>
    ⟨hend.mem_anchors.mpr ⟨hab.1, Finset.mem_union_right _ (List.mem_toFinset.mpr hab.2)⟩,
      (hend.mem_hidden _).mpr hab.2⟩
  have ht := Env.mem_chain.mp hy
  refine Env.mem_chain.mpr ?_
  clear hy
  induction ht with
  | single h => exact .single (step h)
  | tail _ h ih => exact ih.tail (step h)

/-- **`frozen_kill_steps` through the closing End** (`reports/bc3-assess-fks-phase.md` §2.2, 1):
    End is structural (same paths, constructors, hidden lists and visibility), keeps the initial
    and current lifetimes of every mutable borrow, and transports the typings of the contents
    (`Value.EndLifetimes.toBCSubtype`, `BC.Subtype.endLifetimesCtx`), in `Ξ` and in
    `kill(Ξ, α₀)`. -/
theorem Env.ReorgInvariant.frozenKillSteps_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfks : Env.FrozenKillStepsV1 D Δ (Γ.kill Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.FrozenKillStepsV1 D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hPsub : Env.prot (Γ.kill Alpha) Ω ⊆ Env.prot (Γ.endLifetimes Alpha) Ω' :=
    Env.prot_subset_of_prot hend.prot_subset
  have hCsub : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω' α₀ := fun α₀ =>
    Env.chain_map_of_chain (σ := id) (hend.chain_subset α₀)
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  intro π_b ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hnv, hcond, hfold⟩
  simp only [hK]
  rw [hhid] at hcond
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.kill Alpha) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp (fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
        fun h' => (Finset.mem_sdiff.mp h).2 (hPsub h')⟩)
      fun h => ⟨(hend.outsideCurFrame_iff π_b).mp h.1, h.2⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hend.visiblePath_iff π_b).mpr h)
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
    refine fun hc => hfold ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hCsub α₀ η))
  obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α σ_p_0 σ_p w ⟨hsrc, hnv₀, hcond₀, hfold₀⟩
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hty := h₁ (ha.imp_right hend.insideFoldedNotHiding)
    exact BC.Subtype.trans hsubw
      (BC.Subtype.endLifetimesCtx hD (BC.EndCtx.refl _) hty hcbw hendw hendp hpw.closed)
  · have hty := h₂ ha
    have hctx := (BC.EndCtx.refl Ξ).kill (some α₀)
    have hk : BC.Ctx.Le (Ξ.killOpt (Ξ.endLft (some α₀))) (Ξ.killOpt (some α₀)) := by
      by_cases hd : BC.LftDead Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = none from if_pos hd]
        exact BC.Ctx.Le.kill_self Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = some α₀ from if_neg hd]
        exact BC.Ctx.Le.refl _
    exact BC.Subtype.trans (hsubw.mono (BC.Ctx.Le.kill_self Ξ (some α₀)))
      ((BC.Subtype.endLifetimesCtx hD hctx hty hcbw hendw hendp hpw.closed).mono hk)


/-- `Env.ReorgInvariant.frozenKillSteps_endLifetimes` for the pre-wrap part. -/
theorem Env.ReorgInvariant.frozenKillStepsPreWrap_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.kill Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hPsub : Env.prot (Γ.kill Alpha) Ω ⊆ Env.prot (Γ.endLifetimes Alpha) Ω' :=
    Env.prot_subset_of_prot hend.prot_subset
  have hCsub : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω' α₀ := fun α₀ =>
    Env.chain_map_of_chain (σ := id) (hend.chain_subset α₀)
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  intro π_b ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hnv, hcond, hfold⟩
  simp only [hK]
  rw [hhid] at hcond
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.kill Alpha) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp (fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
        fun h' => (Finset.mem_sdiff.mp h).2 (hPsub h')⟩)
      fun h => ⟨(hend.outsideCurFrame_iff π_b).mp h.1, h.2⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hend.visiblePath_iff π_b).mpr h)
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
    refine fun hc => hfold ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hCsub α₀ η))
  obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α σ_p_0 σ_p w ⟨hsrc, hnv₀, hcond₀, hfold₀⟩
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hty := h₁ ha
    exact BC.Subtype.trans hsubw
      (BC.Subtype.endLifetimesCtx hD (BC.EndCtx.refl _) hty hcbw hendw hendp hpw.closed)
  · have hty := h₂ ha
    have hctx := (BC.EndCtx.refl Ξ).kill (some α₀)
    have hk : BC.Ctx.Le (Ξ.killOpt (Ξ.endLft (some α₀))) (Ξ.killOpt (some α₀)) := by
      by_cases hd : BC.LftDead Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = none from if_pos hd]
        exact BC.Ctx.Le.kill_self Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = some α₀ from if_neg hd]
        exact BC.Ctx.Le.refl _
    exact BC.Subtype.trans (hsubw.mono (BC.Ctx.Le.kill_self Ξ (some α₀)))
      ((BC.Subtype.endLifetimesCtx hD hctx hty hcbw hendw hendp hpw.closed).mono hk)

/-! ### Kill-steps outside the current frame, for a fixed reference context

The callee's End of `Reorg-EndLifetimes` keeps the kill-steps that a caller's
`frozen_kill_steps` gives to the borrows below it (`Call.Env.CallerKillSteps`,
`reports/bc3-r15w2-restore.md` Checkpoint 3): they are typed in the caller's context
`Γ ∪ {X, ∅}`, their initial lifetime ranges over a set `F` that the callee does not end, and
every lifetime the callee ends is dead in the caller's context. -/

/-- The clause of `frozen_kill_steps` for the borrows outside the current frame, invisible, with
    initial lifetime in `F` and not frozen in `Γ`, typed in `Γ ∪ {X, ∅}` (the body of
    `Call.Env.CallerKillSteps`). -/
def Env.KillStepsOutside (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (F : Finset Lifetime) (X : List Lifetime) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).killOpt (some α₀)) ∅ w τ_p)

/-- A pointwise End of the bindings in a fixed context `Ξ`, frames kept (`Env.EndLifetimes` is
    the instance `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`). -/
def Env.EndRel (D : BC.DeclCtx) (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧
  List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω'.bindings

theorem Env.EndLifetimes.endRel {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Env.EndRel D (Γ.extend Ω.hidden []) Ω Ω' :=
  ⟨(Env.EndLifetimes.iff_extend.mp h).1, (Env.EndLifetimes.iff_extend.mp h).2.1⟩

/-- The outer frames of an End are related by it. -/
theorem Env.EndRel.outFrames {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Env.EndRel D Ξ Ω Ω') :
    Env.EndRel D Ξ Ω.outFrames Ω'.outFrames := by
  refine ⟨?_, Env.forall₂_outFrames_bindings Ω.elems Ω'.elems h.1 h.2⟩
  obtain ⟨hfr, -⟩ := h
  obtain ⟨es⟩ := Ω
  obtain ⟨es'⟩ := Ω'
  induction es generalizing es' with
  | nil =>
      cases es' with
      | nil => rfl
      | cons e rest =>
          cases e with | binding | frame => simp [Env.frames] at hfr
  | cons e rest ih =>
      cases es' with
      | nil =>
          cases e with | binding | frame => simp [Env.frames] at hfr
      | cons e' rest' =>
          cases e with
          | binding =>
            cases e' with
            | binding =>
              simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at hfr
              exact ih rest' hfr
            | frame => simp [Env.frames] at hfr
          | frame =>
            cases e' with
            | binding => simp [Env.frames] at hfr
            | frame => simpa [Env.frames, Env.outFrames] using hfr

private theorem optionRel_some_right {α β : Type} {R : α → β → Prop} {a : Option α} {b : β}
    (h : Option.Rel R a (some b)) : ∃ x, a = some x ∧ R x b := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

private theorem optionRel_some_left {α β : Type} {R : α → β → Prop} {a : α} {b : Option β}
    (h : Option.Rel R (some a) b) : ∃ y, b = some y ∧ R a y := by
  cases h with
  | some hr => exact ⟨_, rfl, hr⟩

private theorem Env.EndRel.read_right {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Env.EndRel D Ξ Ω Ω')
    {π : Path} {v' : Value} (hr : EnvRead Ω' π v') :
    ∃ v, EnvRead Ω π v ∧ Value.EndLifetimes D Ξ v v' := by
  cases hr with
  | base hl hrd =>
      obtain ⟨⟨b', root'⟩, hget', hroot⟩ := Option.map_eq_some_iff.mp hl
      change root' = _ at hroot
      subst hroot
      have hrel := List.Forall₂.getElem?_rel h.2 π.pos
      rw [hget'] at hrel
      obtain ⟨⟨b, root⟩, hget, -, hv⟩ := optionRel_some_right hrel
      obtain ⟨r, hr, he⟩ := hv.read_right hrd
      exact ⟨r, .base (by simp [Env.lookup, hget]) hr, he⟩

private theorem Env.EndRel.read_left {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : Env.EndRel D Ξ Ω Ω')
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ v', EnvRead Ω' π v' ∧ Value.EndLifetimes D Ξ v v' := by
  cases hr with
  | base hl hrd =>
      obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root = _ at hroot
      subst hroot
      have hrel := List.Forall₂.getElem?_rel h.2 π.pos
      rw [hget] at hrel
      obtain ⟨⟨b', root'⟩, hget', -, hv⟩ := optionRel_some_left hrel
      obtain ⟨r, hr, he⟩ := hv.read_left hrd
      exact ⟨r, .base (by simp [Env.lookup, hget']) hr, he⟩

private theorem Env.EndRel.visiblePath_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndRel D Ξ Ω Ω') (π : Path) : Ω'.VisiblePath π ↔ Ω.VisiblePath π := by
  have hr := List.Forall₂.getElem?_rel hend.2 π.pos
  unfold Env.VisiblePath
  revert hr
  generalize Ω.bindings[π.pos]? = a
  generalize Ω'.bindings[π.pos]? = b
  intro hr
  cases hr with
  | none => simp
  | @some p p' hp =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := p'
      obtain ⟨hb, hv⟩ := hp
      simp only at hb hv
      subst hb
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v, ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlong_iff).mpr hvis⟩,
        fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v', ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlong_iff).mp hvis⟩⟩

private theorem Env.EndRel.visiblePathUpToFolded_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndRel D Ξ Ω Ω') (π : Path) :
    Ω'.VisiblePathUpToFolded π ↔ Ω.VisiblePathUpToFolded π := by
  have hr := List.Forall₂.getElem?_rel hend.2 π.pos
  unfold Env.VisiblePathUpToFolded
  revert hr
  generalize Ω.bindings[π.pos]? = a
  generalize Ω'.bindings[π.pos]? = b
  intro hr
  cases hr with
  | none => simp
  | @some p p' hp =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', v'⟩ := p'
      obtain ⟨hb, hv⟩ := hp
      simp only at hb hv
      subst hb
      simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v, ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlongUpToFolded_iff).mpr hvis⟩,
        fun ⟨x, u, ⟨hx, hu⟩, hvis⟩ => ⟨x, v', ⟨hx, rfl⟩, by
          subst hu; exact (hv.visibleAlongUpToFolded_iff).mp hvis⟩⟩

private theorem Env.EndRel.insideFoldedHiding {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndRel D Ξ Ω Ω') {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π α₀ := by
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hmem⟩ := h
  obtain ⟨w, hr', hw⟩ := hend.read_left hr
  obtain ⟨αs', τs', υs', ζ', rfl⟩ := hw.foldedAdt_left_inv
  exact ⟨π_f, e, S, T, n, αs', τs', υs', ηs, ζ', φ, hpos, hprojs, hr', hmem⟩

private theorem Env.EndRel.insideFoldedNotHiding {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndRel D Ξ Ω Ω') {π : Path} {α₀ : Lifetime}
    (h : Ω'.InsideFoldedNotHiding π α₀) : Ω.InsideFoldedNotHiding π α₀ := by
  obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hmem, hk, hυ⟩ := h
  obtain ⟨v, hr', hv⟩ := hend.read_right hr
  obtain ⟨αs', τs', υs', ζ', rfl, hfields⟩ := hv.foldedAdt_right_inv
  have hrel := hfields k
  rw [hk] at hrel
  obtain ⟨u, hu', hu⟩ : ∃ u, υs'[k]? = some u ∧ Value.EndLifetimes D _ u υ := by
    cases h' : υs'[k]? with
    | none => rw [h'] at hrel; cases hrel
    | some u =>
        rw [h'] at hrel
        cases hrel with
        | some hu => exact ⟨u, rfl, hu⟩
  exact ⟨π_f, k, S, T, n, αs', τs', υs', ηs, ζ', φ, u, hpos, hprojs,
    (hend.visiblePathUpToFolded_iff π_f).mp hvis, hr', hmem, hu',
    (hu.visibleAlong_iff).mpr hυ⟩

/-- An End deciding deadness in `Ξ` transports the subtypings of a context `K` in which every
    lifetime dead in `Ξ` is dead. -/
theorem BC.EndCtx.of_dead {K Ξ : BC.LftCtx}
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead K (some a)) : BC.EndCtx K K Ξ := by
  have hd : ∀ {α : Option Lifetime}, BC.LftDead Ξ α → BC.LftDead K α := by
    intro α h
    cases α with
    | none => exact .emptyDead rfl
    | some a => exact hdead a h
  have hend : ∀ α : Option Lifetime, Ξ.endLft α = none ∧ BC.LftDead K α ∨ Ξ.endLft α = α := by
    intro α
    by_cases h : BC.LftDead Ξ α
    · exact .inl ⟨if_pos h, hd h⟩
    · exact .inr (if_neg h)
  refine ⟨fun {α β} hle => ?_, fun {α} hdK => ?_⟩
  · rcases hend α with ⟨hα, -⟩ | hα
    · rw [hα]
      exact .deadLe (.emptyDead rfl)
    · rcases hend β with ⟨hβ, hdβ⟩ | hβ
      · rw [hα, hβ]
        exact .deadLe (hdβ.leDead hle)
      · rw [hα, hβ]
        exact hle
  · rcases hend α with ⟨hα, -⟩ | hα
    · rw [hα]
      exact .emptyDead rfl
    · rw [hα]
      exact hdK

/-- **The kill-steps outside the current frame through an End, for a fixed reference context**
    (for `Call.Env.CallerKillSteps` across the callee's `Reorg-EndLifetimes`,
    `reports/bc3-r15w2-restore.md` Checkpoint 3): End is structural and keeps the initial and
    current lifetimes; the contents and promises are transported by `BC.Subtype.endLifetimesCtx`
    in the reference context `Γ ∪ {X, ∅}`, in which every lifetime the End ends is dead
    (`hdead`). The source contents store no dead lifetime and are well formed (`hsrc`). -/
theorem Env.KillStepsOutside.endRel {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.KillStepsOutside D Δ Γ F X Ω) (hend : Env.EndRel D Ξ Ω Ω')
    (hdead : ∀ a, BC.LftDead Ξ (some a) → BC.LftDead (Γ.extend X []) (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor Ξ ∧ w.toBC.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC) :
    Env.KillStepsOutside D Δ Γ F X Ω' := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w' hr hnv hout hF hfr hfold
  obtain ⟨src, hsrc', hendv⟩ := hend.read_right hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hout₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_of_frames hend.1]
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
    (fun hv => hnv ((hend.visiblePath_iff π_b).mpr hv)) hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hend.insideFoldedHiding hi))
  obtain ⟨hnone, hwc, hwp⟩ := hsrc π_b ℓ α₀ α σ_p_0 σ_p w hsrc'
  set K := Γ.extend X []
  have hctx := BC.EndCtx.of_dead (K := K) hdead
  have hendw := hendc.toBC_of_noLifetimeFor hnone
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · unfold HasType
    exact BC.Subtype.endLifetimesCtx hD hctx (h₁ (ha.imp_right hend.insideFoldedNotHiding)) hwc
      hendw hendp hwp.closed
  · have hk : BC.Ctx.Le (K.killOpt (Ξ.endLft (some α₀))) (K.killOpt (some α₀)) := by
      by_cases hd : BC.LftDead Ξ (some α₀)
      · rw [show Ξ.endLft (some α₀) = none from if_pos hd]
        exact BC.Ctx.Le.kill_self K (some α₀)
      · rw [show Ξ.endLft (some α₀) = some α₀ from if_neg hd]
        exact BC.Ctx.Le.refl _
    unfold HasType
    exact (BC.Subtype.endLifetimesCtx hD (hctx.kill (some α₀)) (h₂ ha) hwc hendw hendp
      hwp.closed).mono hk

/-! ### The closing drop of the hidden shared loans at `∅` -/

/-- `DropCorr v t Q' Q`: the path `Q'` of `v` and the path `Q` of `t` reach corresponding nodes
    of `Value.dropDeadHidden`: `t` is `v.dropDeadHidden`, or `v` itself inside a value the drop
    does not enter; the erased hidden shared loans at `∅` are steps of `Q'` only. -/
inductive DropCorr : Value → Value → PathElems → PathElems → Prop
  | nil {v : Value} : DropCorr v v.dropDeadHidden [] []
  | same {v : Value} {Q : PathElems} : DropCorr v v Q Q
  | erase {ℓ : LoanId} {w : Value} {Q' Q : PathElems} :
      DropCorr w w.dropDeadHidden Q' Q →
      DropCorr (.shrLoan false ℓ none w) w.dropDeadHidden (.loan :: Q') Q
  | step {v c d : Value} {e : PathElem} {Q' Q : PathElems} :
      (∀ ℓ w, v ≠ .shrLoan false ℓ none w) → v.childAt e = some c →
      v.dropDeadHidden.childAt e = some d → DropCorr c d Q' Q →
      DropCorr v v.dropDeadHidden (e :: Q') (e :: Q)

theorem Value.dropDeadHidden_visibleChildAt_isSome {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) (e : PathElem) :
    (v.dropDeadHidden.visibleChildAt e).isSome = (v.visibleChildAt e).isSome := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false | true =>
        cases α with
        | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.visibleChildAt]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.visibleChildAt]
  | adt T n cons =>
      cases cons with
      | false | true =>
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp [Value.dropDeadHidden, Value.visibleChildAt, Values.dropDeadHidden_eq_map]
  | bot v =>
      cases v with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.visibleChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr
    | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.dropDeadHidden, Value.visibleChildAt, Values.dropDeadHidden_eq_map]
  | variants T n τs vs V =>
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
        simp [Value.dropDeadHidden, Value.visibleChildAt]
      | field i =>
        by_cases hn : n < V.length
        · simp [Value.dropDeadHidden, Value.visibleChildAt, Values.dropDeadHidden_eq_map, hn]
        · simp [Value.dropDeadHidden, Value.visibleChildAt, hn]

theorem Value.dropDeadHidden_upToFoldedChildAt_isSome {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) (e : PathElem) :
    (v.dropDeadHidden.upToFoldedChildAt e).isSome = (v.upToFoldedChildAt e).isSome := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false | true =>
        cases α with
        | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | bot v =>
      cases v with
      | none | some =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
    | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
    | variants | fnPtr | ifThenElse =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp [Value.dropDeadHidden, Value.upToFoldedChildAt, Values.dropDeadHidden_eq_map]

/-- Outside the erased loans, the drop either leaves a value alone or drops its children. -/
theorem Value.dropDeadHidden_childAt_cases {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) :
    v.dropDeadHidden = v ∨ ∀ e d, v.dropDeadHidden.childAt e = some d →
      ∃ c, v.childAt e = some c ∧ d = c.dropDeadHidden := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false =>
        cases α with
        | none => exact absurd rfl (hv ℓ w)
        | some =>
          right
          intro e d h
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.childAt]
      | true =>
        cases α with
        | none | some =>
          right
          intro e d h
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp_all [Value.dropDeadHidden, Value.childAt]
  | bot v =>
      cases v
      · left; rfl
      · right
        intro e d h
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse =>
          simp_all [Value.dropDeadHidden, Value.childAt]
  | tuple vs | adt _ _ _ _ _ vs | variants _ _ _ vs =>
      right
      intro e d h
      cases e with
      | deref | loan | bot | var | cycle | ifThenElse =>
          simp only [Value.dropDeadHidden, Value.childAt, reduceCtorEq] at h
      | field => ?_
      simp only [Value.dropDeadHidden, Value.childAt] at h
      rw [Values.dropDeadHidden_eq_map, List.getElem?_map] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨c, by simpa [Value.childAt] using hc, rfl⟩
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => left; rfl
      | some _ =>
          right
          intro e d h
          cases e with | _ => simp_all [Value.dropDeadHidden, Value.childAt]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => left; rfl
      | some _ =>
          right
          intro e d h
          cases e with | _ => simp_all [Value.dropDeadHidden, Value.childAt]
  | lit | fnPtr | resBorrow | cyclicResLoan | cyclicResBorrow | var | mutLoan
  | pinnedMutBorrow | cyclicMutLoan | cyclicMutBorrow | shrBorrow => left; rfl
  | mutBorrow | virtualMutLoan | fakeMutLoan | activatedResBorrow | resLoan | activatedResLoan
    | box | ifThenElse =>
      right
      intro e d h
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse =>
        simp_all [Value.dropDeadHidden, Value.childAt]

theorem DropCorr.visibleAlong_iff {v t : Value} {Q' Q : PathElems} (h : DropCorr v t Q' Q) :
    v.VisibleAlong Q' ↔ t.VisibleAlong Q := by
  induction h with
  | nil => simp [Value.visibleAlong_nil]
  | same => rfl
  | erase _ ih => simpa [Value.VisibleAlong] using ih
  | @step v c d e Q' Q hv hc hd _ ih =>
      have hs := Value.dropDeadHidden_visibleChildAt_isSome hv e
      rw [Value.visibleAlong_cons, Value.visibleAlong_cons]
      constructor
      · rintro ⟨c', hc', hv'⟩
        obtain rfl : c' = c := Option.some.inj
          ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (hs.trans (by simp [hc']))
        obtain rfl : d' = d := Option.some.inj
          ((Value.childAt_of_visibleChildAt hd').symm.trans hd)
        exact ⟨d', hd', ih.mp hv'⟩
      · rintro ⟨d', hd', hv'⟩
        obtain rfl : d' = d := Option.some.inj
          ((Value.childAt_of_visibleChildAt hd').symm.trans hd)
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hs.symm.trans (by simp [hd']))
        obtain rfl : c' = c := Option.some.inj
          ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
        exact ⟨c', hc', ih.mpr hv'⟩

theorem DropCorr.visibleAlongUpToFolded_iff {v t : Value} {Q' Q : PathElems}
    (h : DropCorr v t Q' Q) : v.VisibleAlongUpToFolded Q' ↔ t.VisibleAlongUpToFolded Q := by
  induction h with
  | nil => simp [Value.visibleAlongUpToFolded_nil]
  | same => rfl
  | erase _ ih => simpa [Value.VisibleAlongUpToFolded] using ih
  | @step v c d e Q' Q hv hc hd _ ih =>
      have hs := Value.dropDeadHidden_upToFoldedChildAt_isSome hv e
      rw [Value.visibleAlongUpToFolded_cons, Value.visibleAlongUpToFolded_cons]
      constructor
      · rintro ⟨c', hc', hv'⟩
        obtain rfl : c' = c := Option.some.inj
          ((Value.childAt_of_upToFoldedChildAt hc').symm.trans hc)
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (hs.trans (by simp [hc']))
        obtain rfl : d' = d := Option.some.inj
          ((Value.childAt_of_upToFoldedChildAt hd').symm.trans hd)
        exact ⟨d', hd', ih.mp hv'⟩
      · rintro ⟨d', hd', hv'⟩
        obtain rfl : d' = d := Option.some.inj
          ((Value.childAt_of_upToFoldedChildAt hd').symm.trans hd)
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hs.symm.trans (by simp [hd']))
        obtain rfl : c' = c := Option.some.inj
          ((Value.childAt_of_upToFoldedChildAt hc').symm.trans hc)
        exact ⟨c', hc', ih.mpr hv'⟩

theorem Env.insideFoldedHiding_iff_along_lookup {Ω : Env} {π : Path} {α₀ : Lifetime} :
    Ω.InsideFoldedHiding π α₀ ↔
      ∃ v, Ω.lookup π.pos = some v ∧ v.InsideFoldedHidingAlong π.projs α₀ := by
  obtain ⟨p, P⟩ := π
  constructor
  · rintro ⟨⟨q, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hP, hr, hη⟩
    change q = p at hpos
    subst hpos
    cases hr with
    | base hl hrd => exact ⟨_, hl, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrd, hη⟩
  · rintro ⟨v, hl, Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
    exact ⟨⟨p, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hP, .base hl hr, hη⟩

theorem DropCorr.insideFoldedHidingAlong {v t : Value} {Q' Q : PathElems} {α₀ : Lifetime}
    (h : DropCorr v t Q' Q) (hi : v.InsideFoldedHidingAlong Q' α₀) :
    t.InsideFoldedHidingAlong Q α₀ := by
  induction h with
  | nil =>
      obtain ⟨Q, e, S, -, -, -, -, -, -, -, -, hP, -⟩ := hi
      simp at hP
  | same => exact hi
  | erase _ ih =>
      obtain ⟨R, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := hi
      cases R with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons q R =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih ⟨R, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrc, hη⟩
  | @step v c d e Q' Q hv hc hd _ ih =>
      obtain ⟨R, e', S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := hi
      cases R with
      | nil =>
          have hvv := Read.det hr (.base rfl rfl)
          subst hvv
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ⟨[], _, _, T, n, αs, τs, Values.dropDeadHidden υs, ηs, ζ, φ, rfl,
            by simpa [Value.dropDeadHidden] using (Read.base rfl rfl : Read _ [] _), hη⟩
      | cons q R =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
          rw [hc] at hc'
          cases hc'
          obtain ⟨R', e'', S', T', n', αs', τs', υs', ηs', ζ', φ', hQ, hr', hη'⟩ :=
            ih ⟨R, e', S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrc, hη⟩
          exact ⟨_ :: R', e'', S', T', n', αs', τs', υs', ηs', ζ', φ', by simp [hQ],
            Read.cons_iff.mpr ⟨d, hd, hr'⟩, hη'⟩

/-- The source of a folded value through the drop is a folded value with the same header. -/
theorem Value.eq_adt_of_dropDeadHidden {v : Value} (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w)
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : v.dropDeadHidden = .adt T n false αs τs υs ηs ζ φ) :
    ∃ υs', v = .adt T n false αs τs υs' ηs ζ φ := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis with
      | false =>
        cases α with
        | none => exact absurd rfl (hv ℓ w)
        | some => simp [Value.dropDeadHidden] at h
      | true => cases α with | none | some => simp [Value.dropDeadHidden] at h
  | bot v =>
      cases v with | none | some => simp [Value.dropDeadHidden] at h
  | adt T' n' cons αs' τs' υs' ηs' ζ' φ' =>
      simp only [Value.dropDeadHidden, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := h
      exact ⟨υs', rfl⟩
  | _ => simp [Value.dropDeadHidden] at h

theorem DropCorr.insideFoldedNotHidingAlong {v t : Value} {Q' Q : PathElems} {α₀ : Lifetime}
    (h : DropCorr v t Q' Q) (hi : t.InsideFoldedNotHidingAlong Q α₀) :
    v.InsideFoldedNotHidingAlong Q' α₀ := by
  induction h with
  | nil =>
      obtain ⟨R, k, S, -, -, -, -, -, -, -, -, -, hP, -⟩ := hi
      simp at hP
  | same => exact hi
  | @erase ℓ w Q' Q _ ih =>
      exact Value.InsideFoldedNotHidingAlong.prepend (R := [.loan])
        (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
        (by simp [Value.VisibleAlongUpToFolded]) (ih hi)
  | @step v c d e Q' Q hv hc hd hcorr ih =>
      obtain ⟨R, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvR, hr, hη, hυ, hvυ⟩ := hi
      cases R with
      | nil =>
          have hvv := Read.det hr (.base rfl rfl)
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨υs', rfl⟩ := Value.eq_adt_of_dropDeadHidden hv hvv.symm
          simp only [Value.dropDeadHidden, Value.adt.injEq, true_and] at hvv
          obtain ⟨rfl, -⟩ := hvv
          simp only [Value.dropDeadHidden, Value.childAt] at hc hd
          rw [Values.dropDeadHidden_eq_map, List.getElem?_map, hc] at hd hυ
          simp only [Option.map_some, Option.some.injEq] at hd hυ
          subst hd
          subst hυ
          exact ⟨[], k, Q', T, n, αs, τs, υs', ηs, ζ, φ, c, rfl,
            Value.visibleAlongUpToFolded_nil _, .base rfl rfl, hη, hc,
            hcorr.visibleAlong_iff.mpr hvυ⟩
      | cons q R =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          obtain ⟨d', hd', hvd⟩ := Value.visibleAlongUpToFolded_cons.mp hvR
          obtain rfl : d' = d := Option.some.inj
            ((Value.childAt_of_upToFoldedChildAt hd').symm.trans hd)
          obtain ⟨d'', hd'', hrd⟩ := Read.cons_iff.mp hr
          rw [hd] at hd''
          cases hd''
          have hic := ih ⟨R, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hvd, hrd, hη, hυ, hvυ⟩
          have hs := Value.dropDeadHidden_upToFoldedChildAt_isSome hv e
          obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp (hs.symm.trans (by simp [hd']))
          obtain rfl : c' = c := Option.some.inj
            ((Value.childAt_of_upToFoldedChildAt hc').symm.trans hc)
          exact Value.InsideFoldedNotHidingAlong.prepend (R := [e])
            (Read.cons_iff.mpr ⟨c', hc, .base rfl rfl⟩)
            (Value.visibleAlongUpToFolded_cons.mpr ⟨c', hc', Value.visibleAlongUpToFolded_nil _⟩)
            hic

private theorem peel_stop {v : Value} (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) :
    ∃ (P : PathElems) (x : Value),
      Read v P x ∧ (∀ ℓ w, x ≠ .shrLoan false ℓ none w) ∧
        x.dropDeadHidden = v.dropDeadHidden ∧
        ∀ Q' Q, DropCorr x x.dropDeadHidden Q' Q → DropCorr v v.dropDeadHidden (P ++ Q') Q :=
  ⟨[], v, .base rfl rfl, hv, rfl, fun _ _ h => by simpa using h⟩

/-- Peel the erased loans off the top of a value. -/
theorem Value.dropDeadHidden_peel : ∀ v : Value, ∃ (P : PathElems) (x : Value),
    Read v P x ∧ (∀ ℓ w, x ≠ .shrLoan false ℓ none w) ∧
      x.dropDeadHidden = v.dropDeadHidden ∧
      ∀ Q' Q, DropCorr x x.dropDeadHidden Q' Q → DropCorr v v.dropDeadHidden (P ++ Q') Q
  | .shrLoan false ℓ none w => by
      obtain ⟨P, x, hr, hx, hd, hc⟩ := Value.dropDeadHidden_peel w
      exact ⟨.loan :: P, x, .shrLoan rfl rfl hr, hx, by simpa [Value.dropDeadHidden] using hd,
        fun Q' Q h => by simpa [Value.dropDeadHidden] using DropCorr.erase (ℓ := ℓ) (hc Q' Q h)⟩
  | .shrLoan false ℓ (some a) w => peel_stop (by simp)
  | .shrLoan true ℓ α w => peel_stop (by simp)
  | .lit .. | .fnPtr .. | .resLoan .. | .resBorrow .. | .activatedResLoan ..
  | .activatedResBorrow .. | .cyclicResLoan .. | .cyclicResBorrow .. | .var ..
  | .tuple .. | .mutLoan .. | .mutBorrow .. | .pinnedMutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .virtualMutLoan .. | .fakeMutLoan ..
  | .shrBorrow .. | .deadShrBorrow .. | .box .. | .adt .. | .variants .. | .bot ..
  | .ifThenElse .. =>
      peel_stop (by simp)

/-- **Every read of the dropped value is a read of the source along a corresponding path**,
    ending outside an erased loan. -/
theorem Read.dropDeadHidden_corr : ∀ (Q : PathElems) {v u : Value},
    Read v.dropDeadHidden Q u →
    ∃ Q' u', Read v Q' u' ∧ DropCorr v v.dropDeadHidden Q' Q ∧
      (u = u' ∨ (u = u'.dropDeadHidden ∧ ∀ ℓ w, u' ≠ .shrLoan false ℓ none w))
  | [], v, u, h => by
      have hu := Read.det h (.base rfl rfl)
      subst hu
      obtain ⟨P, x, hr, hx, hd, hc⟩ := Value.dropDeadHidden_peel v
      exact ⟨P, x, hr, by simpa using hc [] [] .nil, .inr ⟨hd.symm, hx⟩⟩
  | e :: Q, v, u, h => by
      obtain ⟨P, x, hr, hx, hd, hc⟩ := Value.dropDeadHidden_peel v
      rw [← hd] at h
      rcases Value.dropDeadHidden_childAt_cases hx with hxd | hch
      · rw [hxd] at h
        refine ⟨P ++ e :: Q, u, hr.append h, hc _ _ ?_, .inl rfl⟩
        rw [hxd]
        exact .same
      · obtain ⟨d, hd', hrd⟩ := Read.cons_iff.mp h
        obtain ⟨c, hcx, rfl⟩ := hch e d hd'
        obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
        exact ⟨P ++ e :: Q', u', hr.append (Read.cons_iff.mpr ⟨c, hcx, hr'⟩),
          hc _ _ (.step hx hcx hd' hcorr), hu⟩

/-- **`frozen_kill_steps` through the closing drop** (`reports/bc3-assess-fks-phase.md` §2.2, 2):
    the drop erases hidden shared loans at `∅`, which `toBC` erases too, and keeps visibility,
    the folded values and the hidden lists. -/
theorem Env.FrozenKillStepsV1.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsV1 D Δ Γ Ω) : Env.FrozenKillStepsV1 D Δ Γ Ω.dropDeadHidden := by
  have hanc : ∀ q, q ∈ Ω.dropDeadHidden.anchors ↔ q ∈ Ω.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hhid : ∀ a, a ∈ Ω.dropDeadHidden.hidden ↔ a ∈ Ω.hidden := by
    intro a
    rw [Env.hidden_dropDeadHidden]
  have hP : Env.prot Γ Ω.dropDeadHidden = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hC : ∀ α₀, Env.chain Ω.dropDeadHidden α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc
  intro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c ⟨hr, hnv, hcond, hfold⟩
  simp only [Env.hidden_dropDeadHidden, hP] at hcond
  simp only [Env.hctx_dropDeadHidden]
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame ⟨p, Q'⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
    refine hcond.imp_right fun h => ⟨?_, h.2⟩
    have h₁ := h.1
    unfold Env.OutsideCurFrame at h₁ ⊢
    simpa using h₁
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain ⟨p, Q'⟩ α₀ := by
    refine fun hc => hfold ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.InsideFoldedHiding.toChain (Env.insideFoldedHiding_iff_along_lookup.mpr
      ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩) (by rw [hC]; exact hη)
  obtain ⟨h₁, h₂⟩ := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' ⟨.base hlr hr', hnv₀, hcond₀, hfold₀⟩
  have hty : ∀ {K : BC.LftCtx}, HasType D Δ K ∅ c' τ_p → HasType D Δ K ∅ c τ_p := by
    intro K hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨fun ha => hty (h₁ (ha.imp_right fun hi => ?_)), fun ha => hty (h₂ ha)⟩
  obtain ⟨x, v, hv, hiv⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
  rw [hgetD] at hv
  cases hv
  exact Env.insideFoldedNotHiding_iff_along.mpr ⟨x, r, hbr, hcorr.insideFoldedNotHidingAlong hiv⟩


/-- `Env.FrozenKillStepsV1.dropDeadHidden` for the pre-wrap part. -/
theorem Env.FrozenKillStepsPreWrap.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillStepsPreWrap D Δ Γ Ω) :
    Env.FrozenKillStepsPreWrap D Δ Γ Ω.dropDeadHidden := by
  have hanc : ∀ q, q ∈ Ω.dropDeadHidden.anchors ↔ q ∈ Ω.anchors := by
    intro q
    simp only [Env.anchors, Env.folds_dropDeadHidden]
  have hhid : ∀ a, a ∈ Ω.dropDeadHidden.hidden ↔ a ∈ Ω.hidden := by
    intro a
    rw [Env.hidden_dropDeadHidden]
  have hP : Env.prot Γ Ω.dropDeadHidden = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hC : ∀ α₀, Env.chain Ω.dropDeadHidden α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc
  intro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c ⟨hr, hnv, hcond, hfold⟩
  simp only [Env.hidden_dropDeadHidden, hP] at hcond
  simp only [Env.hctx_dropDeadHidden]
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame ⟨p, Q'⟩ ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) := by
    refine hcond.imp_right fun h => ⟨?_, h.2⟩
    have h₁ := h.1
    unfold Env.OutsideCurFrame at h₁ ⊢
    simpa using h₁
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain ⟨p, Q'⟩ α₀ := by
    refine fun hc => hfold ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.InsideFoldedHiding.toChain (Env.insideFoldedHiding_iff_along_lookup.mpr
      ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩) (by rw [hC]; exact hη)
  obtain ⟨h₁, h₂⟩ := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' ⟨.base hlr hr', hnv₀, hcond₀, hfold₀⟩
  have hty : ∀ {K : BC.LftCtx}, HasType D Δ K ∅ c' τ_p → HasType D Δ K ∅ c τ_p := by
    intro K hk
    unfold HasType at hk ⊢
    rwa [hcc]
  exact ⟨fun ha => hty (h₁ ha), fun ha => hty (h₂ ha)⟩

/-- **The kill-steps outside the current frame through the closing drop**, for a fixed reference
    context (as `Env.FrozenKillStepsV1.dropDeadHidden`). -/
theorem Env.KillStepsOutside.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Ω : Env} (h : Env.KillStepsOutside D Δ Γ F X Ω) :
    Env.KillStepsOutside D Δ Γ F X Ω.dropDeadHidden := by
  intro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c hr hnv hout hF hfr hfold
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHiding ⟨p, Q'⟩ α₀ := by
    refine hfold.imp_right fun hn hi => hn ?_
    obtain ⟨v, hv, hiv⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hi
    rw [hlr] at hv
    cases hv
    exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl, hcorr.insideFoldedHidingAlong hiv⟩
  obtain ⟨h₁, h₂⟩ := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' (.base hlr hr') hnv₀ hout₀ hF hfr hfold₀
  have hty : ∀ {K : BC.LftCtx}, HasType D Δ K ∅ c' τ_p → HasType D Δ K ∅ c τ_p := by
    intro K hk
    unfold HasType at hk ⊢
    rwa [hcc]
  refine ⟨fun ha => hty (h₁ (ha.imp_right fun hi => ?_)), fun ha => hty (h₂ ha)⟩
  obtain ⟨x, v, hv, hiv⟩ := Env.insideFoldedNotHiding_iff_along.mp hi
  rw [hgetD] at hv
  cases hv
  exact Env.insideFoldedNotHiding_iff_along.mpr ⟨x, r, hbr, hcorr.insideFoldedNotHidingAlong hiv⟩

/-- **FKS v2's second conjunct** (`Env.FrozenKillStepsV2`, (O)): the kill-step at the current
    lifetime of an invisible borrow outside the current frame whose initial lifetime is not
    hidden and whose current lifetime is not frozen. -/
def Env.OuterCurKillSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
    Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
    (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p

/-- (O) through the closing End (as `Env.ReorgInvariant.frozenKillSteps_endLifetimes`). -/
theorem Env.ReorgInvariant.outerCurKillSteps_endLifetimes {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (h : Env.OuterCurKillSteps D Δ (Γ.kill Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω Ω') :
    Env.OuterCurKillSteps D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.kill Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  rintro π_b ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hnv, hout, hα₀, hαh, hαf⟩
  simp only [hK]
  rw [hhid] at hα₀ hαh
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hend.visiblePath_iff π_b).mpr h)
  have hty := h π_b ℓ α₀ α σ_p_0 σ_p w
    ⟨hsrc, hnv₀, (hend.outsideCurFrame_iff π_b).mp hout, hα₀, hαh, hαf⟩
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Ty.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  have hctx := (BC.EndCtx.refl Ξ).kill (some α)
  have hk : BC.Ctx.Le (Ξ.killOpt (Ξ.endLft (some α))) (Ξ.killOpt (some α)) := by
    by_cases hd : BC.LftDead Ξ (some α)
    · rw [show Ξ.endLft (some α) = none from if_pos hd]
      exact BC.Ctx.Le.kill_self Ξ (some α)
    · rw [show Ξ.endLft (some α) = some α from if_neg hd]
      exact BC.Ctx.Le.refl _
  exact BC.Subtype.trans (hsubw.mono (BC.Ctx.Le.kill_self Ξ (some α)))
    ((BC.Subtype.endLifetimesCtx hD hctx hty hcbw hendw hendp hpw.closed).mono hk)

/-- (O) through the closing drop of the hidden shared loans at `∅` (as
    `Env.FrozenKillStepsV1.dropDeadHidden`). -/
theorem Env.OuterCurKillSteps.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.OuterCurKillSteps D Δ Γ Ω) : Env.OuterCurKillSteps D Δ Γ Ω.dropDeadHidden := by
  rintro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p c ⟨hr, hnv, hout, hα₀, hαh, hαf⟩
  simp only [Env.hidden_dropDeadHidden] at hα₀ hαh
  simp only [Env.hctx_dropDeadHidden]
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hgetD : Ω.dropDeadHidden.bindings[p]? = some (b, r.dropDeadHidden) := by
    simp [Env.bindings_dropDeadHidden, hbr]
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p c' ∧
      c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a w =>
          cases vis with
          | false =>
            cases a with
            | none => exact absurd rfl (hx ℓ' w)
            | some => simp [Value.dropDeadHidden] at hu
          | true => cases a with | none | some => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with | none | some => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hout₀ : Ω.OutsideCurFrame ⟨p, Q'⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    simpa using hout
  have hnv₀ : ¬ Ω.VisiblePath ⟨p, Q'⟩ := by
    rintro ⟨x, v, hv, hvis⟩
    rw [hbr] at hv
    cases hv
    exact hnv ⟨x, r.dropDeadHidden, hgetD, hcorr.visibleAlong_iff.mp hvis⟩
  have hk := h ⟨p, Q'⟩ ℓ α₀ α τ_p_0 τ_p c' ⟨.base hlr hr', hnv₀, hout₀, hα₀, hαh, hαf⟩
  unfold HasType at hk ⊢
  rwa [hcc]

/-- The kill-steps of the frames below the current one through the closing End of
    `Reorg-EndLifetimes` (`Env.KillStepsOutside.endRel` on the outer frames). -/
theorem Env.KillStepsOutside.endLifetimes_outFrames {Δ : TyVarCtx} {Γ Γ_k : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.KillStepsOutside D Δ Γ F X Ω.outFrames) (hend : Env.EndLifetimes D Γ_k Ω Ω')
    (hdead : ∀ a, BC.LftDead (Γ_k.extend Ω.hidden []) (some a) →
      BC.LftDead (Γ.extend X []) (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω.outFrames π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      w.noLifetimeFor (Γ_k.extend Ω.hidden []) ∧ w.toBC.WellFormed D Δ.toBC ∧
        τ_p.WellFormed D Δ.toBC) :
    Env.KillStepsOutside D Δ Γ F X Ω'.outFrames :=
  h.endRel hD hend.endRel.outFrames hdead hsrc

/-- `ReorgEnd` keeps the anchor pairs, as a set. -/
theorem ReorgEnd.anchors_iff {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  induction hstep with
  | refl => exact fun _ => Iff.rfl
  | tail _ hlast ih =>
      exact fun p => ((DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl)
        hlast).anchorsPerm.mem_iff).trans (ih p)

/-- `ReorgEnd` keeps the hidden lifetimes, as a set. -/
theorem ReorgEnd.hidden_iff {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hstep : ReorgEnd D Δ Ξ Ω Ω') : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := by
  induction hstep with
  | refl => exact fun _ => Iff.rfl
  | tail _ hlast ih => exact fun a => (hlast.hidden_perm.mem_iff).trans (ih a)

/-- The lifetimes of `kill(Γ, Α)` are lifetimes of `Γ`. -/
theorem killSet_lifetimes_subset (Γ : BC.LftCtx) (Alpha : Finset Lifetime) :
    (Γ.kill Alpha).lifetimes ⊆ Γ.lifetimes := by
  intro x hx
  simp only [BC.LftCtx.lifetimes, BC.LftCtx.kill, Finset.mem_union, Finset.mem_filter] at hx ⊢
  rcases hx with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **The typed-container fact for O1, (TC-K) only** (`reports/bc3-assess-typedcontainer.md`
    §1.1, §4: "O1 moving families := TC-K (outer)"): a `ReorgEnd` step of the phase keeps the
    outer-view kill-steps at the *current* lifetime, `kill(Ξ, a) ⊢ toBC(w) ≤ τ_p`. No live form
    (TC-L, false: TC1/TC3) is asserted. For the 16 lowering constructors this is proved (the O1
    twins of `Core/FksLower.lean`, used by `Env.OuterViewKillStepsAt.trace`), so the content is
    the 10 moving constructors: TC-K of the outer class from ORC's forgettable ancestor (E3,
    `of_write_core`'s `hk`) for the give-backs and RB-Activate, and transfer for the cyclic
    conversions. (A constructor-restricted form is not expressible as a predicate on the
    `Prop`-valued step.) TRUE per the assessment §2.1. -/
def Env.OuterViewMovingKept (D : BC.DeclCtx) (Δ : TyVarCtx) (K Ξ : BC.LftCtx)
    (X : List Lifetime) : Prop :=
  ∀ (s t : Env), DirectReorgEnd D Δ Ξ s t →
    Env.WellFormed D Δ Ξ s true →
    (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Ξ = Env.hctx (Γ₀.kill A₀) s ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) →
    (∀ a, a ∈ s.hidden ↔ a ∈ X) → Env.OuterRevealedCovered D Δ K s ∧ Env.hctx K s = Ξ →
    Env.OuterViewKillStepsAt D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X t

/-- Proof-only: the context of a moving step from `s` (`Env.OuterViewMovingKept`'s premises);
    round 51: with `outer_revealed_covered` at `s` in `K` (the covers of the give-backs' loans,
    `Env.giveBack_landedKillForm`), carried along the phase by
    `ReorgEnd.Checked.outerRevealedCoveredAt` (`Env.OuterViewKillStepsAt.checked`). -/
def Env.MovingCtx (D : BC.DeclCtx) (Δ : TyVarCtx) (K Ξ : BC.LftCtx) (X : List Lifetime)
    (s : Env) : Prop :=
  Env.WellFormed D Δ Ξ s true ∧
    (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Ξ = Env.hctx (Γ₀.kill A₀) s ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) ∧
    (∀ a, a ∈ s.hidden ↔ a ∈ X) ∧ Env.OuterRevealedCovered D Δ K s ∧ Env.hctx K s = Ξ

/-- Proof-only: **the landed forms of the moving steps** (round 32; the part of `hmove`,
    `Env.OuterViewMovingKept`, left after the twins of `Core/FksMoving.lean`): at each of the ten
    moving constructors of `ReorgEnd`, the outer non-visible subjects of the written value(s) — the
    borrows landed by a give-back (K4), and the borrows moved below a new cyclic or activated node
    (K4e) — have their outer-view kill-steps (`Env.LandedForms`). Everything else of `hmove` (K1–K3)
    is proved (`Env.OuterViewMovingKept.of_movingLanded`). -/
structure Env.MovingLanded (D : BC.DeclCtx) (Δ : TyVarCtx) (K Ξ : BC.LftCtx) (X : List Lifetime) :
    Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    Env.LandedForms D Δ K Ξ X s t π_l (.fakeMutLoan α' v_f)
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    Env.LandedForms D Δ K Ξ X s t π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c)
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c v'_c : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    Env.LandedForms D Δ K Ξ X s t π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c)
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀)) →
    EnvWrite s π_l nv t → Env.LandedForms D Δ K Ξ X s t π_l nv
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X s t π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f)

/-- Proof-only (m7): **the shape of ReservedBorrow-Cyclic's written value** `nv`: it reads the
    rewritten content `v'_c` at a prefix `Q` (the cyclic reserved loan, possibly under a fake mutable
    loan and an activated reserved loan), every mutable borrow of `nv` lies below `Q`, and `v'_c` is
    `v_c` with one node `old` replaced by a node `nb` holding no mutable borrow, of the same BC
    image. -/
def Value.ResCyclicShapeM7 (v_c nv : Value) : Prop :=
  ∃ (Q Pi_b : PathElems) (old nb v'_c : Value), Read v_c Pi_b old ∧ Write v_c Pi_b nb v'_c ∧
    nb.NoMB ∧ nb.toBC = old.toBC ∧ Read nv Q v'_c ∧
    ∀ (S_t : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read nv S_t (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- A mutable borrow read in a node whose only child is behind `.loan` (and which is no mutable
    borrow) is read in that child. -/
theorem Value.read_mb_loanChild_m7 {u c : Value} (hc : u.childAt .loan = some c)
    (hn : ∀ e, e ≠ .loan → u.childAt e = none)
    (hnm : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {S_t : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (h : Read u S_t (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ S, S_t = .loan :: S ∧ Read c S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  cases S_t with
  | nil => exact absurd (Read.det h (.base rfl rfl)).symm (hnm ℓ α₀ α τ_p_0 τ_p w)
  | cons e S =>
      obtain ⟨c', hc', hr⟩ := Read.cons_iff.mp h
      by_cases he : e = .loan
      · subst he
        rw [hc, Option.some.injEq] at hc'
        subst hc'
        exact ⟨S, rfl, hr⟩
      · rw [hn e he] at hc'
        cases hc'

theorem Value.NoMB.cyclicResBorrow_m7 {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p : BC.Ty} {τs : List BC.Ty} :
    (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).NoMB := by
  intro S ℓ' β₀' β' σ_0 σ w hr
  cases S with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

theorem Value.NoMB.activatedResBorrow_m7 {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (h : c.NoMB) : (Value.activatedResBorrow α τ_p β τ_f c).NoMB := by
  intro S ℓ' β₀' β' σ_0 σ w hr
  obtain ⟨S', -, hr'⟩ := Value.read_mb_loanChild_m7 (u := .activatedResBorrow α τ_p β τ_f c)
    rfl (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ h => Value.noConfusion h) hr
  exact h S' _ _ _ _ _ _ hr'

/-- Proof-only (m229B): **`Value.ResCyclicShapeM7` with the rewritten node a leaf that is no
    folded value** (the reserved borrow of ReservedBorrow-Cyclic): the in-place move of KS-a's
    members (`Env.KillFormsAtH_m226B.write_move_m229B`) carries the folds of `v_c` to `v'_c`. -/
def Value.ResCyclicShapeLeaf_m229B (v_c nv : Value) : Prop :=
  ∃ (Q Pi_b : PathElems) (old nb v'_c : Value), Read v_c Pi_b old ∧
    (∀ e, old.childAt e = none) ∧
    (∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ) ∧
    Write v_c Pi_b nb v'_c ∧ nb.NoMB ∧ nb.toBC = old.toBC ∧ Read nv Q v'_c ∧
    ∀ (S_t : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read nv S_t (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- ReservedBorrow-Cyclic's written value has `Value.ResCyclicShapeLeaf_m229B`. -/
theorem Value.resCyclicShapeLeaf_m229B {Pi_b : PathElems}
    {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime}
    {α_l β_b β_l : Option Lifetime} {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hrc : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hwc : Write v_c Pi_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    {nv : Value}
    (hnv : nv = (if res_l then
      Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c))) :
    Value.ResCyclicShapeLeaf_m229B v_c nv := by
  /- the proof of `Value.resCyclicShape_m7`, keeping the written-over reserved borrow -/
  have hnb : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).NoMB := by
    cases res_b with
    | true => exact Value.NoMB.activatedResBorrow_m7 Value.NoMB.cyclicResBorrow_m7
    | false => exact Value.NoMB.cyclicResBorrow_m7
  have hto : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
    cases res_b with
    | true => simp [Value.toBC]
    | false => simp [Value.toBC]
  -- the cyclic reserved loan and its wrappers
  have hcl : ∀ (vis' : Bool) (β' : Lifetime),
      (∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = [PathElem.loan] ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w)) := by
    intro vis' β' S_t ℓ' a₀ a τ_p_0 τ_p w h
    obtain ⟨S, rfl, hr⟩ := Value.read_mb_loanChild_m7 rfl
      (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => Value.noConfusion h) h
    exact ⟨S, rfl, hr⟩
  have hwrap : ∀ (u : Value) (Q : PathElems), Read u Q v'_c →
      (∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read u S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w)) →
      ∀ (u' : Value), u'.childAt .loan = some u → (∀ e, e ≠ .loan → u'.childAt e = none) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read u' (.loan :: Q) v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read u' S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = (.loan :: Q) ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    intro u Q hQ hf u' hc hn hnm
    refine ⟨Read.cons_iff.mpr ⟨u, hc, hQ⟩, fun S_t ℓ' a₀ a τ_p_0 τ_p w h => ?_⟩
    obtain ⟨S₁, rfl, hr₁⟩ := Value.read_mb_loanChild_m7 hc hn hnm h
    obtain ⟨S, rfl, hr⟩ := hf S₁ ℓ' a₀ a τ_p_0 τ_p w hr₁
    exact ⟨S, rfl, hr⟩
  have hbase := hwrap v'_c [] (.base rfl rfl)
    (fun S_t ℓ' a₀ a τ_p_0 τ_p w h => ⟨S_t, rfl, h⟩)
  have hv' : ∀ (vis' : Bool) (β' : Lifetime),
      Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) [PathElem.loan] v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = [PathElem.loan] ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) :=
    fun vis' β' => ⟨Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩, hcl vis' β'⟩
  -- the cyclic loan, then the fake mutable loan, then the activated reserved loan
  have hmid : ∃ Q, Read (if vis && β_l.isNone then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) Q v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (if vis && β_l.isNone then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    obtain ⟨h₁, h₂⟩ := hv' (vis && β_l.isSome) (β_l.getD β₀)
    by_cases hc : (vis && β_l.isNone) = true
    · rw [if_pos hc]
      exact ⟨_, hwrap _ _ h₁ h₂ _ rfl
        (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => Value.noConfusion h)⟩
    · rw [if_neg hc]
      exact ⟨_, h₁, h₂⟩
  obtain ⟨Q₁, hQ₁, hf₁⟩ := hmid
  have hfin : ∃ Q, Read nv Q v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read nv S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    subst hnv
    cases res_l with
    | true =>
        exact ⟨_, hwrap _ _ hQ₁ hf₁ _ rfl
          (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => Value.noConfusion h)⟩
    | false => exact ⟨Q₁, hQ₁, hf₁⟩
  obtain ⟨Q, hQ, hf⟩ := hfin
  exact ⟨Q, Pi_b, _, _, v'_c, hrc, (fun e => by cases e with | _ => rfl),
    (fun _ _ _ _ _ _ _ _ h => by cases h), hwc, hnb, hto, hQ, hf⟩

/-- **ReservedBorrow-Cyclic's written value has `Value.ResCyclicShapeM7`.** -/
theorem Value.resCyclicShape_m7 {Pi_b : PathElems}
    {res_l res_b vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_b β₀ : Lifetime}
    {α_l β_b β_l : Option Lifetime} {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_l τ_s_b : List BC.Ty} {v_c v'_c : Value}
    (hrc : Read v_c Pi_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hwc : Write v_c Pi_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) v'_c)
    {nv : Value}
    (hnv : nv = (if res_l then
      Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
        (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
          .fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c))) :
    Value.ResCyclicShapeM7 v_c nv := by
  have hnb : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).NoMB := by
    cases res_b with
    | true => exact Value.NoMB.activatedResBorrow_m7 Value.NoMB.cyclicResBorrow_m7
    | false => exact Value.NoMB.cyclicResBorrow_m7
  have hto : (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
        else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
    cases res_b with
    | true => simp [Value.toBC]
    | false => simp [Value.toBC]
  -- the cyclic reserved loan and its wrappers
  have hcl : ∀ (vis' : Bool) (β' : Lifetime),
      (∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = [PathElem.loan] ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w)) := by
    intro vis' β' S_t ℓ' a₀ a τ_p_0 τ_p w h
    obtain ⟨S, rfl, hr⟩ := Value.read_mb_loanChild_m7 rfl
      (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => Value.noConfusion h) h
    exact ⟨S, rfl, hr⟩
  have hwrap : ∀ (u : Value) (Q : PathElems), Read u Q v'_c →
      (∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read u S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w)) →
      ∀ (u' : Value), u'.childAt .loan = some u → (∀ e, e ≠ .loan → u'.childAt e = none) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Read u' (.loan :: Q) v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read u' S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = (.loan :: Q) ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    intro u Q hQ hf u' hc hn hnm
    refine ⟨Read.cons_iff.mpr ⟨u, hc, hQ⟩, fun S_t ℓ' a₀ a τ_p_0 τ_p w h => ?_⟩
    obtain ⟨S₁, rfl, hr₁⟩ := Value.read_mb_loanChild_m7 hc hn hnm h
    obtain ⟨S, rfl, hr⟩ := hf S₁ ℓ' a₀ a τ_p_0 τ_p w hr₁
    exact ⟨S, rfl, hr⟩
  have hbase := hwrap v'_c [] (.base rfl rfl)
    (fun S_t ℓ' a₀ a τ_p_0 τ_p w h => ⟨S_t, rfl, h⟩)
  have hv' : ∀ (vis' : Bool) (β' : Lifetime),
      Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) [PathElem.loan] v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (Value.cyclicResLoan vis' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = [PathElem.loan] ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) :=
    fun vis' β' => ⟨Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩, hcl vis' β'⟩
  -- the cyclic loan, then the fake mutable loan, then the activated reserved loan
  have hmid : ∃ Q, Read (if vis && β_l.isNone then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) Q v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w,
        Read (if vis && β_l.isNone then
          Value.fakeMutLoan none
            (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
        else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c) S_t
          (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    obtain ⟨h₁, h₂⟩ := hv' (vis && β_l.isSome) (β_l.getD β₀)
    by_cases hc : (vis && β_l.isNone) = true
    · rw [if_pos hc]
      exact ⟨_, hwrap _ _ h₁ h₂ _ rfl
        (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => Value.noConfusion h)⟩
    · rw [if_neg hc]
      exact ⟨_, h₁, h₂⟩
  obtain ⟨Q₁, hQ₁, hf₁⟩ := hmid
  have hfin : ∃ Q, Read nv Q v'_c ∧
      ∀ (S_t : PathElems) ℓ' a₀ a τ_p_0 τ_p w, Read nv S_t (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) →
        ∃ S, S_t = Q ++ S ∧ Read v'_c S (.mutBorrow ℓ' a₀ a τ_p_0 τ_p w) := by
    subst hnv
    cases res_l with
    | true =>
        exact ⟨_, hwrap _ _ hQ₁ hf₁ _ rfl
          (fun e he => by
      cases e with
      | loan => exact absurd rfl he
      | var | deref | cycle | bot | field | ifThenElse => rfl)
          (fun _ _ _ _ _ _ h => Value.noConfusion h)⟩
    | false => exact ⟨Q₁, hQ₁, hf₁⟩
  obtain ⟨Q, hQ, hf⟩ := hfin
  exact ⟨Q, Pi_b, _, _, v'_c, hrc, hwc, hnb, hto, hQ, hf⟩

/-- **The loan-side value of ReorgEnd-ReservedBorrow-Activate** (m218I, ported m223A): it brings no
    hard initial lifetime outside the reserved loan's when the loan is not reserved, and it has no
    hidden lifetime — the two premises of the field `resBorrowActivate` of
    `Env.ClassKillFormsMoving` / `Env.ClassKillFormsMovingRest` beyond its BC view. -/
theorem Value.resActivate_loan_extra_m218I {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value}
    {nl : Value}
    (hnl : nl = (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l))) :
    (res_l = true ∨ nl.HardWithin
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts) ∧
    nl.hidden = [] := by
  subst hnl
  constructor
  · cases res_l with
    | true => exact .inl rfl
    | false =>
        refine .inr ?_
        cases vis with
        | false =>
            cases β_l with
            | none | some =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                Option.isNone_none, Option.isSome_none, Option.isNone_some,
                Option.isSome_some, Option.getD_none, Option.getD_some]
              exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                cases e with
                | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.childAt] at hc
        | true =>
            cases β_l with
            | none =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                Option.isNone_none, Option.isSome_none, Option.getD_none]
              exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                cases e with
                | loan =>
                    simp only [Value.childAt, Option.some.injEq] at hc
                    subst hc
                    exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                      cases e with
                      | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                          simp [Value.childAt] at hc
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
            | some =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.and_false,
                Option.isNone_some, Option.isSome_some, Option.getD_some]
              exact .of_children (by simp [Value.hardInitLfts]) rfl fun e c hc _ => by
                cases e with
                | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.childAt] at hc
  · cases res_l with
    | false | true =>
      cases vis with
      | false | true =>
        cases β_l with
        | none | some => simp [Value.hidden]

/-- The hidden half of `Value.resActivate_loan_extra_m218I` (no reserved loan's `α₀` to infer). -/
theorem Value.resActivate_loan_hidden_m223A {res_l vis : Bool} {ℓ : LoanId} {β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value}
    {nl : Value}
    (hnl : nl = (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l))) :
    nl.hidden = [] :=
  (Value.resActivate_loan_extra_m218I (α₀ := β₀) hnl).2

/-- Proof-only (round 53, Route K): **the moving steps keep the kill-forms of the class `C`**
    (`Env.MovingLanded` for a class: at each of the ten moving constructors, from the kill-forms
    at the source to those at the target; for O1's class, `Env.OuterViewKillStepsAt`'s moving
    twins with the landed forms). m223A: the field `resBorrowActivate` takes the two premises of
    `Value.resActivate_loan_extra_m218I` on the loan-side value. -/
structure Env.ClassKillFormsMoving (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (R : Env → Prop) : Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.ClassKillFormsH D Δ Ξ H C t
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.ClassKillFormsH D Δ Ξ H C t
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    Env.ClassKillFormsH D Δ Ξ H C t
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.ClassKillFormsH D Δ Ξ H C t
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {β α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    Env.ClassKillFormsH D Δ Ξ H C t
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.ClassKillFormsH D Δ Ξ H C t
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    nl.NoMB → nl.VariantsWf D Δ.toBC → nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC →
    (res_l = true ∨
      nl.HardWithin (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts) →
    nl.hidden = [] →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.ClassKillFormsH D Δ Ξ H C t
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀) ∧
      nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
      Value.ResCyclicShapeLeaf_m229B v_c nv) →
    EnvWrite s π_l nv t → Env.ClassKillFormsH D Δ Ξ H C t
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.ClassKillFormsH D Δ Ξ H C t
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.ClassKillFormsH D Δ Ξ H C t

/-- **Kill-forms across one lowering step of the phase** (round 53, Route K): the sixteen
    lowering constructors as `Env.OuterViewKillStepsAt`'s twins, for any class stable backwards
    along the step (`hC`) and closed under MutableBorrow-Keep (`hkeep`); a moving step is given
    (`hmove`, the landed forms). -/
theorem Env.ClassKillFormsH.step {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.ClassKillFormsH D Δ Ξ H C Ω) (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    (hst : DirectReorgEnd D Δ Ξ Ω Ω') (hC : Env.ClassBackM231 C Ω Ω')
    (hkeep : ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      (∀ η, Ω.InsideFoldedHiding ρ η → Ω'.InsideFoldedHiding ρ η) →
      C Ω' ρ α₀ none → C Ω ρ α₀ α)
    {R : Env → Prop} (hRs : R Ω) (hmove : Env.ClassKillFormsMoving D Δ Ξ H C R) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  have hhid : ∀ a, a ∈ Ω.hidden → a ∈ Ω'.hidden :=
    fun _ ha => (DirectReorgEnd.hidden_perm hst).mem_iff.mpr ha
  cases hst with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | @shrLoan ρ vis ℓ α v hr _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | mutBorrowKeep hr hd _ hw =>
      exact hO.mutBorrowKeep hwf.variantsWf hr hd hw hC (hkeep _ _ _ _ _ _ _ hr hd)
  | fakeMutLoan hr _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | @cyclicMutLoan ρ vis ℓ Αc α τf τs hr _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | @resBorrowKeep ρ res ℓ α₀ α β₀ β τp τf0 τf τs hr hd _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd)
            (.reflOld rfl) (.reflOld rfl)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ _).2 (BC.LftEq.endLifetime _ _).1
        (.reflOld rfl) (.reflOld rfl)
  | @resLoanKeep ρ res vis ℓ α₀ β₀ α β τp τf τs vc hr hd _ hw =>
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      cases res with
      | false =>
          cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      refine hO.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf hC
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ _).1 (BC.LftEq.endLifetime _ _).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact hO.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he) hC
  | mutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.mutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
  | virtualMutLoan hr hα₀ hα' _ _ hseq hw =>
      exact hmove.virtualMutLoan hwf hΞ hRs hO hr hα₀ hα' hseq hw hhid
  | mutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.mutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw
  | pinnedMutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.pinnedMutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
  | pinnedMutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.pinnedMutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw
  | cyclicMutBorrow hrb hrl hdisj hw₁ _ _ hseq hw₂ =>
      exact hmove.cyclicMutBorrow hwf hΞ hRs hO hrb hrl hdisj hw₁ hseq hw₂
  | resBorrowActivate hrl hrb hα₀ hdisj _ _ hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      refine hmove.resBorrowActivate hwf hΞ hRs hO hrl hrb hα₀ hdisj hseq ?_
        Value.resBorrowActivate_loan_variantsWf ?_
        (Value.resActivate_loan_extra_m218I rfl).1 (Value.resActivate_loan_hidden_m223A rfl)
        hw₁ hw₂
      · exact Value.resBorrowActivate_loan_noMB
      · exact Value.resBorrowActivate_loan_toBC
  | resBorrowCyclic hrl hrc hα₀ hvb hvb' hwc hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl'
      exact hmove.resBorrowCyclic hwf hΞ hRs hO ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, hα₀,
        Value.resBorrowCyclic_loan_toBC hrc hwc hvl'',
        Value.resCyclicShapeLeaf_m229B hrc hwc hvl''⟩ hw
  | cyclicResBorrow hrl hrb hdisj _ _ hseq hw₁ hw₂ =>
      exact hmove.cyclicResBorrow hwf hΞ hRs hO hrl hrb hdisj hseq hw₁ hw₂
  | cyclicResBorrowMutReturn hrl _ hβ₀ _ _ _ _ hseq hβ' hv' hw =>
      subst hβ' hv'
      exact hmove.cyclicResBorrowMutReturn hwf hΞ hRs hO hrl hβ₀ hseq hw hhid

/-- **Kill-forms of a class along a checked run** (round 53, Route K; O1's
    `Env.OuterViewKillStepsAt.trace` for any class): the lowering steps by
    `Env.ClassKillForms.step`, the moving steps by `hmove` (the landed forms of the class). -/
theorem Env.ClassKillFormsH.trace {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hC : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → Env.ClassBackM231 C s t)
    (hkeep : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      (∀ η, s.InsideFoldedHiding ρ η → t.InsideFoldedHiding ρ η) →
      C t ρ α₀ none → C s ρ α₀ α)
    {R : Env → Prop} (hmove : Env.ClassKillFormsMoving D Δ Ξ H C R) :
    ∀ {s u : Env}, ReorgEnd.Checked D Δ Ξ s u →
      (∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ s s' → R s') →
      Env.ClassKillFormsH D Δ Ξ H C s → Env.ClassKillFormsH D Δ Ξ H C u := by
  intro s u hs hR
  induction hs with
  | refl => exact id
  | @tail b c hpre hlast ih =>
      intro h0
      obtain ⟨hwfs, -, hst, hri⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
        rw [heq]
        exact Env.hctx_idem _ _
      have hb := ih h0
      exact hb.step hwfs hΞs hst (hC hst) (hkeep hst) (hR hpre) hmove

/-- Proof-only (round 52): `Env.LandedForms` off the subject positions selected by `P`. -/
def Env.LandedFormsOff (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx) (X : List Lifetime)
    (Ω Ω' : Env) (π : Path) (nv : Value) (P : PathElems → Prop) : Prop :=
  ∀ (S : PathElems) ℓ α₀ a τ_p_0 τ_p w, ¬ P S → Read nv S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ¬ Ω'.VisiblePath (π ++ S) → Ω.OutsideCurFrame π → α₀ ∉ X → a ∉ X →
    (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- Proof-only (round 52): **the K4 slice of a give-back into a mutable loan at `π_l`**: the loan
    is a non-visible loan of a named outer binding on a source-free path, the step's source has a
    phase witness with frozen variable payloads and closed cycles, the loan's initial lifetime is
    not frozen there, and the subject lies at a structural path `RE` of the given-back value
    (below the fake loan when the loan is visible). Here E1 applies
    (`Env.k4Slice_killForm`). -/
def Env.K4Slice (D : BC.DeclCtx) (Δ : TyVarCtx) (s : Env) (π_l : Path) (vis_l : Bool)
    (α₀ : Lifetime) (v_f : Value) (S : PathElems) : Prop :=
  ∃ (x : String) (root : Value) (RE : PathElems) (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime)
    (Ω_r : BC.Env),
    s.bindings[π_l.pos]? = some (.named x, root) ∧ s.OutsideCurFrame π_l ∧
    root.ForgetFreeAlong π_l.projs ∧ ¬ root.VisibleAlong π_l.projs ∧
    Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s ∧ Env.VarPayloadsFrozen Γ₀ s ∧ s.ClosedCycles ∧
    α₀ ∉ Γ₀.frozen ∧ S = (if vis_l then [PathElem.loan] else []) ++ RE ∧ v_f.StructAlong RE

/-- **K4 on its slice** (round 52): `Env.k4_landedKillForm` with the context of the moving step
    (`Env.MovingCtx`: `outer_revealed_covered` and the phase context at the source). -/
theorem Env.k4Slice_killForm {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {X : List Lifetime} {s : Env}
    (hE1 : Env.OuterNonFrozenLoanUnderCover D Δ) (hc : Env.MovingCtx D Δ K Ξ X s)
    {π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdead : BC.LftDead Ξ (some α₀))
    {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value}
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f) {S : PathElems}
    (hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S) {ℓ' : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hwfs, -, -, horc, hW⟩ := hc
  obtain ⟨x, root, RE, Γ₀, A₀, Ω_r, hb, hout, hff, hnv, hri, hvf, hC, hα₀f, rfl, hRE⟩ := hP
  have hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w) := by
    cases vis_l with
    | true =>
        simp only [↓reduceIte, List.singleton_append] at hrS
        obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hrS
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        exact hrc
    | false => simpa using hrS
  exact Env.k4_landedKillForm hE1 hwfs.declsWf horc hW hwfs hri hvf hC hb hout hff hnv hrl hα₀f
    hdead hseq hRE hrE

/-- Proof-only (round 52): **`Env.MovingLanded` minus the K4 slice**: the same landed forms, except
    that at the give-backs into a mutable loan (`mutBorrowKill`, `pinnedMutBorrowKill`) the subjects
    of the K4 slice (`Env.K4Slice`) are not asked; with E1 they are proved
    (`Env.MovingLanded.of_rest`). -/
structure Env.MovingLandedRest (D : BC.DeclCtx) (Δ : TyVarCtx) (K Ξ : BC.LftCtx)
    (X : List Lifetime) : Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.LandedFormsOff D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (Env.K4Slice D Δ s π_l vis_l α₀ v_f)
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    Env.LandedForms D Δ K Ξ X s t π_l (.fakeMutLoan α' v_f)
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    Env.LandedForms D Δ K Ξ X s t π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c)
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.LandedFormsOff D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (Env.K4Slice D Δ s π_l vis_l α₀ v_f)
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ : Lifetime} {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c v'_c : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    Env.LandedForms D Δ K Ξ X s t π_b
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c)
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀)) →
    EnvWrite s π_l nv t → Env.LandedForms D Δ K Ξ X s t π_l nv
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.LandedForms D Δ K Ξ X Ω₁ t π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.MovingCtx D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    Env.LandedForms D Δ K Ξ X s t π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f)


/-- **`Env.MovingLanded` from its rest and E1** (round 52): at the two give-backs into a mutable
    loan, a subject of the K4 slice has its kill-form by `Env.k4Slice_killForm`, any other by the
    rest. -/
theorem Env.MovingLanded.of_rest {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {X : List Lifetime}
    (hE1 : Env.OuterNonFrozenLoanUnderCover D Δ) (hR : Env.MovingLandedRest D Δ K Ξ X) :
    Env.MovingLanded D Δ K Ξ X where
  mutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hc hf hrb hrl hdisj
      hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hrS hvis hout hX ha hfz
    by_cases hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S
    · exact Env.k4Slice_killForm hE1 hc hrl hα₀ hseq hP hrS
    · exact hR.mutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hP hrS
        hvis hout hX ha hfz
  virtualMutLoan := hR.virtualMutLoan
  mutBorrowCyclic := hR.mutBorrowCyclic
  pinnedMutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hc hf hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hrS hvis hout hX ha hfz
    by_cases hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S
    · exact Env.k4Slice_killForm hE1 hc hrl hα₀ hseq hP hrS
    · exact hR.pinnedMutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S ℓ' β₀ a σ_0 σ w hP
        hrS hvis hout hX ha hfz
  pinnedMutBorrowCyclic := hR.pinnedMutBorrowCyclic
  cyclicMutBorrow := hR.cyclicMutBorrow
  resBorrowActivate := hR.resBorrowActivate
  resBorrowCyclic := hR.resBorrowCyclic
  cyclicResBorrow := hR.cyclicResBorrow
  cyclicResBorrowMutReturn := hR.cyclicResBorrowMutReturn

/-- Proof-only (round 55): the members of a written value of a class, off the positions selected by
    `P`, have their kill-forms at their views. -/
def Env.ClassLandedOff (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (Ω' : Env) (π : Path) (nv : Value)
    (P : PathElems → Prop) : Prop :=
  ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, ¬ P S → Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (¬ Ω'.VisiblePath (π ++ S) ∨ H α₀) → C Ω' (π ++ S) α₀ α → HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- `Env.k4Slice_killForm` from the reachable-state facts directly (`outer_revealed_covered` and
    the phase context at the step's source). -/
theorem Env.k4Slice_killForm_of {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {s : Env}
    (hE1 : Env.OuterNonFrozenLoanUnderCover D Δ) (hwfs : Env.WellFormed D Δ Ξ s true)
    (horc : Env.OuterRevealedCovered D Δ K s) (hW : Env.hctx K s = Ξ)
    {π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdead : BC.LftDead Ξ (some α₀))
    {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value}
    (hseq : subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f) {S : PathElems}
    (hP : Env.K4Slice D Δ s π_l vis_l α₀ v_f S) {ℓ' : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨x, root, RE, Γ₀, A₀, Ω_r, hb, hout, hff, hnv, hri, hvf, hC, hα₀f, rfl, hRE⟩ := hP
  have hrE : Read v_f RE (.mutBorrow ℓ' β₀ β σ_0 σ w) := by
    cases vis_l with
    | true =>
        simp only [↓reduceIte, List.singleton_append] at hrS
        obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hrS
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        exact hrc
    | false => simpa using hrS
  exact Env.k4_landedKillForm hE1 hwfs.declsWf horc hW hwfs hri hvf hC hb hout hff hnv hrl hα₀f
    hdead hseq hRE hrE

/-- **K-A, ReservedBorrow-Cyclic: the kept subjects** (m7): every mutable borrow of the written
    value lies in `v'_c` below the wrappers' prefix (`Value.ResCyclicShapeM7`), at a path `S` where
    `v_c` read a mutable borrow with the same header: off the replaced reserved borrow with the
    same content, or above it with a content of the same BC image (`Write.toBC_congr`). Its form is
    the source's when the source member at `π_l ++ loan :: S` was a non-visible member of the
    class; otherwise it is a new subject, owed by `hnew` with its source content. -/
theorem Env.ClassLandedOff.wrapped_m7 {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {s t : Env} (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hO : Env.ClassKillFormsH D Δ Ξ H C s) {π_l : Path} {oldL v_c nv : Value}
    (hrl : EnvRead s π_l oldL) (hch : oldL.childAt .loan = some v_c)
    (hsh : Value.ResCyclicShapeLeaf_m229B v_c nv)
    (hnew : ∀ (S_t S : PathElems) ℓ' β₀ β σ_0 σ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      (∃ (Q Pi_b : PathElems) (old nb v'_c : Value), S_t = Q ++ S ∧ Read v_c Pi_b old ∧
        (∀ e, old.childAt e = none) ∧
        (∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ) ∧
        Write v_c Pi_b nb v'_c ∧ Read nv Q v'_c) →
      C t (π_l ++ S_t) β₀ β →
      ¬ (((¬ s.VisiblePath (π_l ++ (PathElem.loan :: S)) ∨ H β₀) ∧
        C s (π_l ++ (PathElem.loan :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_l ++ (PathElem.loan :: S))) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ) :
    Env.ClassLandedOff D Δ Ξ H C t π_l nv (fun _ => False) := by
  intro S_t ℓ' β₀ β σ_0 σ w' _ hrS _ hc
  obtain ⟨Q, Pi_b, old, nb, v'_c, hro, hleaf, hnf, hwc, hnb, hto, hQ, hfac⟩ := hsh
  obtain ⟨S, rfl, hrc⟩ := hfac S_t ℓ' β₀ β σ_0 σ w' hrS
  have hsrc : ∀ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) → HasType D Δ (Ξ.killOpt β) ∅ w σ := by
    intro w hr
    by_cases hk : ((¬ s.VisiblePath (π_l ++ (PathElem.loan :: S)) ∨ H β₀) ∧
        C s (π_l ++ (PathElem.loan :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_l ++ (PathElem.loan :: S))
    · have hre := EnvRead.append hrl (Read.cons_iff.mpr ⟨v_c, hch, hr⟩)
      rcases hk with hk | hseal
      · exact hO _ ℓ' β₀ β σ_0 σ w hre hk.1 hk.2
      · exact Env.foldSeal_killForm_m18 hwf.declsWf hwf hΞ hseal hre
    · exact hnew (Q ++ S) S ℓ' β₀ β σ_0 σ w hr ⟨Q, Pi_b, old, nb, v'_c, rfl, hro, hleaf, hnf, hwc, hQ⟩
        hc hk
  rcases Write.read_cases hwc hrc with ⟨-, hr⟩ | ⟨R, rfl, hr⟩ | ⟨R, hR, hRne, old', hro', hwo⟩
  · exact hsrc w' hr
  · exact absurd hr (hnb R ℓ' β₀ β σ_0 σ w')
  · cases R with
    | nil => exact absurd rfl hRne
    | cons e' R' =>
        obtain ⟨w, rfl, hww, rfl⟩ := Write.cons_inv_mutBorrow hwo
        have hf := hsrc w hro'
        have hrold : Read w R' old := by
          rw [hR] at hro
          obtain ⟨y, hy, hyr⟩ := Read.split hro
          obtain rfl := Read.det hy hro'
          obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hyr
          simp only [Value.childAt, Option.some.injEq] at hc₂
          subst hc₂
          exact hc₂r
        have heq := Write.toBC_congr hww hrold hto
        unfold HasType at hf ⊢
        rw [heq]
        exact hf

/-- Proof-only (m7): **the new subjects of a moving step's written value** `nv` (at `π_w`): its
    members off `P`, non-visible and in the class at the target, that do **not** keep a source
    member of the moved content `v_c` (read at `π_src` through `e_src`): no member of `v_c` with the
    same signature and a content of the same BC image (`Value.MbKeptAt`'s positional origin,
    `Subtype.mbOrigin`, `subtypedValSequence.mbOrigin_m7`) was a non-visible member of the class at
    the source, nor (m17, gap G2) lies at a fold-sealed position of the source
    (`Env.FoldSealAtM18`). Only these are owed their kill forms (`Env.ClassLandedOff.of_new_m7`). -/
def Env.ClassLandedNewM7 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (s t : Env) (π_src : Path)
    (e_src : PathElem) (v_c : Value) (π_w : Path) (nv : Value) (P : PathElems → Prop) : Prop :=
  ∀ (S_t : PathElems) ℓ α₀ α τ_p_0 τ_p w', ¬ P S_t →
    Read nv S_t (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → (¬ t.VisiblePath (π_w ++ S_t) ∨ H α₀) →
    C t (π_w ++ S_t) α₀ α →
    ¬ (∃ (R : PathElems) (w : Value), Read v_c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        w.toBC = w'.toBC ∧ (((¬ s.VisiblePath (π_src ++ (e_src :: R)) ∨ H α₀) ∧
          C s (π_src ++ (e_src :: R)) α₀ α) ∨ Env.FoldSealAtM18 D s (π_src ++ (e_src :: R)))) →
    HasType D Δ (Ξ.killOpt α) ∅ w' τ_p

/-- **The kept subjects of a moving step** (m7): a member of the written value that keeps a
    source member of the moved content (same signature, content of the same BC image) which was a
    non-visible member of the class at the source has the source's form, one at a fold-sealed
    position of the source the fold seal's (m17–m18, `Env.foldSeal_killForm_m18`); the others are
    `Env.ClassLandedNewM7`. -/
theorem Env.ClassLandedOff.of_new_m7 {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {s t : Env} (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hO : Env.ClassKillFormsH D Δ Ξ H C s) {π_src : Path} {e_src : PathElem}
    {old v_c : Value} (hrs : EnvRead s π_src old) (hch : old.childAt e_src = some v_c)
    {π_w : Path} {nv : Value} {P : PathElems → Prop}
    (h : Env.ClassLandedNewM7 D Δ Ξ H C s t π_src e_src v_c π_w nv P) :
    Env.ClassLandedOff D Δ Ξ H C t π_w nv P := by
  intro S_t ℓ α₀ α τ_p_0 τ_p w' hP hr hvis hc
  by_cases hk : ∃ (R : PathElems) (w : Value), Read v_c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      w.toBC = w'.toBC ∧ (((¬ s.VisiblePath (π_src ++ (e_src :: R)) ∨ H α₀) ∧
        C s (π_src ++ (e_src :: R)) α₀ α) ∨ Env.FoldSealAtM18 D s (π_src ++ (e_src :: R)))
  · obtain ⟨R, w, hrR, heq, hkept⟩ := hk
    have hrw : EnvRead s (π_src ++ (e_src :: R)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
      EnvRead.append hrs (Read.cons_iff.mpr ⟨v_c, hch, hrR⟩)
    have hf : HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
      rcases hkept with ⟨hnv, hcs⟩ | hseal
      · exact hO _ ℓ α₀ α τ_p_0 τ_p w hrw hnv hcs
      · exact Env.foldSeal_killForm_m18 hwf.declsWf hwf hΞ hseal hrw
    unfold HasType at hf ⊢
    rw [← heq]
    exact hf
  · exact h S_t ℓ α₀ α τ_p_0 τ_p w' hP hr hvis hc hk

/-- The loan read below a borrow's content, as a read in the content. -/
theorem EnvRead.loan_in_content_m6 {s : Env} {π_b : Path} {old v_c : Value} {π_l : PathElems}
    {n : Value} (hrb : EnvRead s π_b old) (hch : old.childAt .deref = some v_c)
    (hrl : EnvRead s (π_b ++ (PathElem.deref :: π_l)) n) : Read v_c π_l n := by
  obtain ⟨m, hm, hmr⟩ := EnvRead.split (π₀ := π_b.projs) (pos := π_b.pos) hrl
  obtain rfl := EnvRead.det hm hrb
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
  rw [hch, Option.some.injEq] at hc
  subst hc
  exact hcr

/-- **K-A, the cyclic conversions: the kept subjects** (m6; MutableBorrow-Cyclic,
    PinnedMutableBorrow-Cyclic): the old borrow `old` at `π_b` (its content `v_c` behind `deref`)
    becomes a cyclic borrow whose content `v'_c` is `v_c` with the loan at `π_l` made cyclic. A
    member of `v'_c` was a member of `v_c` at the same relative path (an ancestor of the loan with
    the loan's view lowered, `Write.subtype_back_le`). When it was a non-visible member of the class
    at the source, its form is the source's (`hO`); otherwise it is a new subject, owed by `hnew`
    with its source content. -/
theorem Env.ClassLandedOff.cyclic_m6 {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {s t : Env} (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hO : Env.ClassKillFormsH D Δ Ξ H C s) {π_b : Path} {old : Value}
    (hrb : EnvRead s π_b old) {π_l : PathElems} {vis_l : Bool} {ℓ ℓ_l : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {β_n α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value}
    (hch : old.childAt .deref = some v_c)
    (hrl : Read v_c π_l (.mutLoan vis_l ℓ_l α₀ α_l τ_f τs))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hwc : Write v_c π_l (.cyclicMutLoan vis_l ℓ_l Α_c α'_l τ_f τs) v'_c)
    (hnew : ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      C t (π_b ++ (PathElem.cycle :: S)) β₀ β →
      ¬ (((¬ s.VisiblePath (π_b ++ (PathElem.deref :: S)) ∨ H β₀) ∧
        C s (π_b ++ (PathElem.deref :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_b ++ (PathElem.deref :: S))) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ) :
    Env.ClassLandedOff D Δ Ξ H C t π_b
      (.cyclicMutBorrow ℓ Α_c β_n τ_p_0 τ_p τ_c_0 τ_c v'_c) (fun _ => False) := by
  intro S ℓ' β₀ β σ_0 σ w' _ hrS _ hc
  -- the source form of a member of `v_c` at `S'`
  have hsrc : ∀ (S' : PathElems) (w : Value), Read v_c S' (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      C t (π_b ++ (PathElem.cycle :: S')) β₀ β → HasType D Δ (Ξ.killOpt β) ∅ w σ := by
    intro S' w hr hct
    by_cases hk : ((¬ s.VisiblePath (π_b ++ (PathElem.deref :: S')) ∨ H β₀) ∧
        C s (π_b ++ (PathElem.deref :: S')) β₀ β) ∨
        Env.FoldSealAtM18 D s (π_b ++ (PathElem.deref :: S'))
    · have hre : EnvRead s (π_b ++ (PathElem.deref :: S')) (.mutBorrow ℓ' β₀ β σ_0 σ w) :=
        EnvRead.append hrb (Read.cons_iff.mpr ⟨v_c, hch, hr⟩)
      rcases hk with hk | hseal
      · exact hO _ ℓ' β₀ β σ_0 σ w hre hk.1 hk.2
      · exact Env.foldSeal_killForm_m18 hwf.declsWf hwf hΞ hseal hre
    · exact hnew S' ℓ' β₀ β σ_0 σ w hr hct hk
  cases S with
  | nil =>
      have h := Read.det hrS (.base rfl rfl)
      cases h
  | cons e S' =>
      obtain ⟨c, hce, hrc⟩ := Read.cons_iff.mp hrS
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          rcases Write.read_cases hwc hrc with ⟨-, hr⟩ | ⟨R, rfl, hr⟩ | ⟨R, hR, hRne, old', hro, hwo⟩
          · exact hsrc S' w' hr hc
          · cases R with
            | nil =>
                have h := Read.det hr (.base rfl rfl)
                cases h
            | cons e' R' =>
                obtain ⟨c', hce', -⟩ := Read.cons_iff.mp hr
                cases e' with
                | var | deref | loan | cycle | bot | field | ifThenElse =>
                    simp [Value.childAt] at hce'
          · cases R with
            | nil => exact absurd rfl hRne
            | cons e' R' =>
                obtain ⟨w, rfl, hww, rfl⟩ := Write.cons_inv_mutBorrow hwo
                have hf := hsrc S' w hro hc
                have hrl' : Read w R' (.mutLoan vis_l ℓ_l α₀ α_l τ_f τs) := by
                  rw [hR] at hrl
                  obtain ⟨y, hy, hyr⟩ := Read.split hrl
                  obtain rfl := Read.det hy hro
                  obtain ⟨c₂, hc₂, hc₂r⟩ := Read.cons_iff.mp hyr
                  simp only [Value.childAt, Option.some.injEq] at hc₂
                  subst hc₂
                  exact hc₂r
                have hleaf : ∀ Α, BC.Subtype D Δ.toBC (Ξ.killOpt β) Α
                    (Value.cyclicMutLoan vis_l ℓ_l Α_c α'_l τ_f τs).toBC
                    (Value.mutLoan vis_l ℓ_l α₀ α_l τ_f τs).toBC := by
                  intro Α
                  cases vis_l with
                  | true =>
                      simp only [Value.toBC]
                      rcases hα' with ⟨-, rfl⟩ | ⟨-, rfl⟩
                      · exact .reflOld rfl
                      · exact .mutLoan (α := none) (β := some α_l) rfl rfl
                          (.deadLe (.emptyDead rfl)) (.reflOld rfl)
                  | false =>
                      simp only [Value.toBC]
                      exact .reflOld rfl
                have hle := Write.subtype_back_le hww hrl' hleaf
                  ((((hwf.variantsWf _ _ hrb).child hch).read hro).child (e := .deref) rfl)
                unfold HasType at hf ⊢
                exact (hle ∅).trans hf
      | var | deref | loan | bot | field | ifThenElse =>
          simp [Value.childAt] at hce

/-- Proof-only (m9): **an ORC slot**, the slice shared by K4 and K-C
    (`reports/bc3-inv-deadclause-m8.md` §3): `π` lies in a named binding of an outer frame, at a
    non-visible position reached along a forget-free path; the variable payloads are frozen in a
    context `Γ₀` where `a` is not frozen, so no payload lies on the path; and `a` is neither frozen
    in `Ξ` nor hidden at `s`. A non-MB node there with hard initial lifetime `a` is covered by
    `outer_revealed_covered`, so its BC view is forgettable (`Env.orcSlot_forgettable_m9`); in
    particular its types satisfy their dead clauses. -/
def Env.OrcSlotM9 (Ξ : BC.LftCtx) (s : Env) (π : Path) (a : Lifetime) : Prop :=
  ∃ (x : String) (root : Value) (Γ₀ : BC.LftCtx),
    s.bindings[π.pos]? = some (.named x, root) ∧ s.OutsideCurFrame π ∧
    root.ForgetFreeAlong π.projs ∧ ¬ root.VisibleAlong π.projs ∧
    Env.VarPayloadsFrozen Γ₀ s ∧ a ∉ Γ₀.frozen ∧ a ∉ Ξ.frozen ∧ a ∉ s.hidden

/-- Proof-only (m9): **the labelled complement of an ORC slot** (the shared residue of K4 and
    K-C, `Env.OrcSlotM9.off_m9`): (L1) the current frame; (L2) no named binding at the position;
    (L3) a forgettability source on the path; (L4) a visible position; (L5) `a` frozen in every
    context freezing the variable payloads (a payload may lie on the path); (L6) `a` frozen in `Ξ`
    or hidden at `s`. -/
def Env.OffOrcSlotM9 (Ξ : BC.LftCtx) (s : Env) (π : Path) (a : Lifetime) : Prop :=
  ¬ s.OutsideCurFrame π ∨
    (∀ (x : String) (root : Value), s.bindings[π.pos]? ≠ some (.named x, root)) ∨
    (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
      ¬ root.ForgetFreeAlong π.projs) ∨
    (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
      root.VisibleAlong π.projs) ∨
    (∀ Γ₀ : BC.LftCtx, Env.VarPayloadsFrozen Γ₀ s → a ∈ Γ₀.frozen) ∨
    a ∈ Ξ.frozen ∨ a ∈ s.hidden

/-- **Off an ORC slot, one of the labelled reasons holds** (m9). -/
theorem Env.OrcSlotM9.off_m9 {Ξ : BC.LftCtx} {s : Env} {π : Path} {a : Lifetime}
    (h : ¬ Env.OrcSlotM9 Ξ s π a) : Env.OffOrcSlotM9 Ξ s π a := by
  by_contra hn
  simp only [Env.OffOrcSlotM9, not_or, not_not, not_forall, not_exists, not_and] at hn
  obtain ⟨hout, ⟨x, root, hb⟩, hff, hvis, ⟨Γ₀, hvf, ha₀⟩, haΞ, hah⟩ := hn
  exact h ⟨x, root, Γ₀, hb, hout, hff x root hb, hvis x root hb, hvf, ha₀, haΞ, hah⟩

/-- Proof-only (m10): **a source slot**: the node at `π` is reached by forgettability steps
    (`Value.ForgetAlong`) from a forgettable value of the local invariants, which then forgets it
    (`Env.sourceSlot_forgettable_m10`). Either (label L2 made a slice) the binding at `π` is
    anonymous, so its value is droppable (`anon_droppable`), and the path takes only forgettability
    steps; or (label L3 made a slice) the path crosses a forgettability source `y`
    (`Value.forgetSourceAt`: the content of a `⊥`, of a dead borrow, of a cyclic reserved loan, of a
    virtual mutable loan, of a no-longer-reserved loan), whose content `c` local well-formedness
    declares forgettable, and from `c` on the path takes only forgettability steps. In any frame. -/
def Env.SourceSlotM10 (s : Env) (π : Path) : Prop :=
  ∃ (b : BC.Binder) (root : Value), s.bindings[π.pos]? = some (b, root) ∧
    ((b = .anon ∧ root.ForgetAlong π.projs) ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y c : Value),
        π.projs = Q ++ e :: R ∧ Read root Q y ∧ y.forgetSourceAt e = some c ∧ c.ForgetAlong R)

/-- Proof-only (m10): **a covered slot**: an ORC slot (`Env.OrcSlotM9`) or a source slot
    (`Env.SourceSlotM10`). The slices of K4 and K-C. -/
def Env.SlotM10 (Ξ : BC.LftCtx) (s : Env) (π : Path) (a : Lifetime) : Prop :=
  Env.OrcSlotM9 Ξ s π a ∨ Env.SourceSlotM10 s π

/-- Proof-only (m10): **off the covered slots**: off the ORC slot (labels L1–L6 of
    `Env.OffOrcSlotM9`) and not a source slot. The labelled residue shared by K4 and K-C. -/
def Env.OffSlotM10 (Ξ : BC.LftCtx) (s : Env) (π : Path) (a : Lifetime) : Prop :=
  Env.OffOrcSlotM9 Ξ s π a ∧ ¬ Env.SourceSlotM10 s π

/-- **Off a covered slot, the labelled residue** (m10). -/
theorem Env.SlotM10.off_m10 {Ξ : BC.LftCtx} {s : Env} {π : Path} {a : Lifetime}
    (h : ¬ Env.SlotM10 Ξ s π a) : Env.OffSlotM10 Ξ s π a :=
  ⟨Env.OrcSlotM9.off_m9 fun ho => h (.inl ho), fun hs => h (.inr hs)⟩

/-- Proof-only (m9, m10): **the K4 slice on a covered slot**: the loan's position is a covered slot
    (`Env.SlotM10`) for its initial lifetime and the subject lies at a structural path `RE` of the given-back value (below
    the fake loan when the loan is visible). Unlike `Env.K4Slice`, no phase witness or closed
    cycles are asked (`Env.k4_landedKillForm_read` does not use them). -/
def Env.K4SliceM9 (Ξ : BC.LftCtx) (s : Env) (π_l : Path) (vis_l : Bool) (α₀ : Lifetime)
    (v_f : Value) (S : PathElems) : Prop :=
  Env.SlotM10 Ξ s π_l α₀ ∧ ∃ RE : PathElems,
    S = (if vis_l then [PathElem.loan] else []) ++ RE ∧ v_f.StructAlong RE

/-- Proof-only (m9): **a reserved kill view**: `u` is a reserved borrow with reservation `a`, or a
    cyclic reserved borrow with initial future lifetime `a`, of current future lifetime `β`, future
    `τ_f` and latest promise `τ_l`. Its kill-step `kill(Ξ, β) ⊢ τ_l ≤ τ_f` is the dead clause K-C
    asks (`reports/bc3-inv-deadclause-m8.md` §3.1). -/
def Value.ResKillViewM9 (u : Value) (a : Lifetime) (β : Option Lifetime) (τ_f τ_l : BC.Ty) :
    Prop :=
  (∃ (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
      (τ_f_0 : BC.Ty), u = .resBorrow res ℓ a α τ_p τs β₀ β τ_f_0 τ_f ∧
      τ_l = latestFuture τ_p τs) ∨
  (∃ (ℓ : LoanId) (Α_c : BC.LftSet) (τ_f_0 τ_p : BC.Ty) (τs : List BC.Ty),
      u = .cyclicResBorrow ℓ Α_c a β τ_f_0 τ_f τ_p τs ∧ τ_l = latestFuture τ_p τs)

/-- Proof-only (m6): **a source state of a checked phase step in the context `Ξ`**: a phase
    witness at `s` (`Env.ReorgInvariant`) whose phase context is `Ξ` (`ReorgEnd.Checked`'s step
    premise). It gives `hidden_wf_end`'s dead fold anchors in `Ξ`. -/
def Env.PhaseSrcM6 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s : Env) : Prop :=
  ∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
    Ξ = Env.hctx (Γ₀.kill A₀) s ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s

/-- Proof-only (m9): **the forms on the ORC slots** (`reports/bc3-inv-deadclause-m8.md` §3):
    (K4) a borrow landed at a structural path of a give-back into a loan on an ORC slot has its
    kill-form; (K-C) a reserved or cyclic reserved borrow on an ORC slot has its kill-step
    `kill(Ξ, β) ⊢ τ_l ≤ τ_f`. Both come from `outer_revealed_covered`'s forgettable cover. Proved
    downstream (`Env.orcSlotForms_m9`, `Reorg/EndLifetimes/Core/MovingKitM9.lean`); it replaces m6's
    `Env.K4SliceFormsM6` (a smaller K4 slice). -/
def Env.OrcSlotFormsM9 (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  (∀ {K Ξ : BC.LftCtx} {s : Env}, Env.WellFormed D Δ Ξ s true →
    Env.OuterRevealedCovered D Δ K s → Env.hctx K s = Ξ → Env.PhaseSrcM6 D Δ Ξ s →
    ∀ {π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → BC.LftDead Ξ (some α₀) →
    ∀ {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value},
    subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f →
    Env.OrcSlotM9 Ξ s π_l α₀ → ∀ {RE : PathElems}, v_f.StructAlong RE →
    ∀ {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
    Read (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      ((if vis_l then [PathElem.loan] else []) ++ RE) (.mutBorrow ℓ' β₀ β σ_0 σ w) →
    HasType D Δ (Ξ.killOpt β) ∅ w σ) ∧
  (∀ {K Ξ : BC.LftCtx} {s : Env}, Env.WellFormed D Δ Ξ s true →
    Env.OuterRevealedCovered D Δ K s → Env.hctx K s = Ξ → Env.PhaseSrcM6 D Δ Ξ s →
    ∀ {π_b : Path} {u : Value} {a : Lifetime} {β : Option Lifetime} {τ_f τ_l : BC.Ty},
    EnvRead s π_b u → Env.OrcSlotM9 Ξ s π_b a → Value.ResKillViewM9 u a β τ_f τ_l →
    BC.Subtype D Δ.toBC (Ξ.killOpt β) ∅ τ_l τ_f)

/-- Proof-only (m10): **the forms on the source slots** (label L3): as `Env.OrcSlotFormsM9`, on a
    source slot (`Env.SourceSlotM10`), from the forgettable content of the source above. No outer
    frame, no `outer_revealed_covered` needed (the phase source gives `anon_droppable`). Proved downstream
    (`Env.sourceSlotForms_m10`, `Reorg/EndLifetimes/Core/MovingKitM9.lean`). -/
def Env.SourceSlotFormsM10 (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  (∀ {Ξ : BC.LftCtx} {s : Env}, Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ →
    Env.PhaseSrcM6 D Δ Ξ s → ∀ {π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty},
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Env.SourceSlotM10 s π_l →
    ∀ {Α_l : BC.LftSet} {Λ : Finset LoanId} {v_c v_f : Value},
    subtypedValSequence D Δ Ξ Α_l Λ v_c (τ_f :: τs) v_f →
    ∀ {RE : PathElems}, v_f.StructAlong RE →
    ∀ {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
    Read (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      ((if vis_l then [PathElem.loan] else []) ++ RE) (.mutBorrow ℓ' β₀ β σ_0 σ w) →
    HasType D Δ (Ξ.killOpt β) ∅ w σ) ∧
  (∀ {Ξ : BC.LftCtx} {s : Env}, Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ →
    Env.PhaseSrcM6 D Δ Ξ s →
    ∀ {π_b : Path} {u : Value} {a : Lifetime} {β : Option Lifetime} {τ_f τ_l : BC.Ty},
    EnvRead s π_b u → Env.SourceSlotM10 s π_b → Value.ResKillViewM9 u a β τ_f τ_l →
    BC.Subtype D Δ.toBC (Ξ.killOpt β) ∅ τ_l τ_f)

/-- Proof-only (m44): **the run-carried facts of a state of the phase's run**: the run's
    `outer_revealed_covered` in its fixed-exemption form in `Ξ` (`ReorgEnd.Checked.outerRevealedCoveredAt`,
    exemption set the state's hidden lifetimes, frozen set inside `Ξ`'s), the outer frames frozen in a
    context whose frozen lifetimes are live in `Ξ`, and no visible outer cycle entry. -/
def Env.RunFactsM44 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (x : Env) : Prop :=
  ∃ (Γk Γf : BC.LftCtx) (X : List Lifetime),
    Env.OuterRevealedCoveredAt D Δ Γk X Ξ x ∧ (∀ a, a ∈ x.hidden ↔ a ∈ X) ∧
    Γk.frozen ⊆ Ξ.frozen ∧ Env.OuterFramesFrozen Γf x ∧ x.OuterCycleFree ∧ Γf.frozen ⊆ Ξ.live

/-- Proof-only (m21): **the facts of a state of a checked run ending in the reorganization
    invariant** (`ReorgEnd.Checked.stateFacts`); m44: with the state's phase witness
    (`Env.PhaseSrcM6`) and the run-carried facts (`Env.RunFactsM44`,
    `ReorgEnd.Checked.stateFactsM44`). -/
def Env.StateFactsM21 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (x : Env) : Prop :=
  Env.WellFormed D Δ Ξ x true ∧ Env.AnonDroppable D Δ Ξ x ∧ Env.hctx Ξ x = Ξ ∧
    Env.PhaseSrcM6 D Δ Ξ x ∧ Env.RunFactsM44 D Δ Ξ x

/-- Proof-only (m44): **the give-back forms** (G1 of the shared moving rest,
    `reports/bc3-w2-m42.md` §2): at a write of `new` over a loan `v_w` at an outer position `π_w`
    of `Ω₁`, below the landed BC view (`hsub`), into a state `t` of the run (`Env.StateFactsM21`),
    when the run's `outer_revealed_covered` (fixed-exemption form, in `Ξ`) holds at `Ω₁` and the
    loan is covered by it (invisible at every outer named binding reading it, with a hard initial
    lifetime neither frozen nor hidden, or escaped), a landed mutable borrow whose initial lifetime
    is not frozen, or whose view is a lifetime that is not frozen, has its kill-form at its view
    (m231B: N-form of m221I — the dead-viewed members included, with the live form at the view
    `∅`). Proved
    downstream by `Env.killAtView_of_write` (`Env.giveBackForms_m44`, `Call/Frame/ContainerCover.lean`). -/
def Env.GiveBackFormsM44 (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {Ξ : BC.LftCtx} {Ω₁ t : Env} {π_w : Path} {v_w new : Value},
    Env.StateFactsM21 D Δ Ξ t → EnvRead Ω₁ π_w v_w → EnvWrite Ω₁ π_w new t →
    Env.VariantsWf D Δ Ω₁ →
    (∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC v_w.toBC) →
    (∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Env.OuterRevealedCoveredAt D Δ Ξ t.hidden Ξ Ω₁ →
    (∀ x root, (BC.Binder.named x, root) ∈ Ω₁.outFrames.bindings → Read root π_w.projs v_w →
      ¬ root.VisibleAlong π_w.projs ∧
        ((∃ a ∈ v_w.hardInitLfts, a ∉ Ξ.frozen ∧ a ∉ t.hidden) ∨ v_w.EscapedAt root π_w.projs)) →
    t.OutsideCurFrame π_w →
    ∀ {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value},
      Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) →
      HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- Proof-only (m10): **the forms on the covered slots**: `Env.OrcSlotFormsM9` and
    `Env.SourceSlotFormsM10` (proved: `Env.slotForms_m10`); m44: and the give-back forms
    `Env.GiveBackFormsM44` (proved: `Env.slotForms_m44`). -/
def Env.SlotFormsM10 (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  Env.OrcSlotFormsM9 D Δ ∧ Env.SourceSlotFormsM10 D Δ ∧ Env.GiveBackFormsM44 D Δ

/-- A give-back into a mutable loan lands below the loan's BC view (m44; as `Value.giveBack_mutLoan_le`,
    available upstream of `Call/Frame`). -/
theorem Value.giveBackLe_mutLoan_m44 {Δ : TyVarCtx} {K : BC.LftCtx} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α'_l = some α_l ∨ α'_l = none)
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- A give-back into a virtual mutable loan lands below the loan's BC view (m44). -/
theorem Value.giveBackLe_virtualMutLoan_m44 {Δ : TyVarCtx} {K : BC.LftCtx} {α₀ α : Lifetime}
    {α' : Option Lifetime} {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α' = some α ∨ α' = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (Value.fakeMutLoan α' v_f).toBC
      (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
  simp only [Value.toBC, hto]
  rcases hsplit with rfl | rfl
  · exact .mutLoan (α := some α) (β := some α) rfl rfl (.reflOld rfl) (.reflOld rfl)
  · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- The returned content of CyclicReservedBorrow-MutReturn lands below the cyclic loan's BC view
    (m44). -/
theorem Value.giveBackLe_mutReturn_m44 {Δ : TyVarCtx} {K : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β' : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} (hto : v_f.toBC = latestFuture τ_f τs) (hβ : BC.LftLe K β' (some β_l))
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis then Value.fakeMutLoan β' v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC := by
  cases vis with
  | false => exact .reflOld (by simp [Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      exact .mutLoan rfl rfl hβ (.reflOld rfl)

/-- `outer_revealed_covered` (fixed exemption set) for a larger frozen set and exemption set (m44):
    fewer nodes ask a cover. -/
theorem Env.OuterRevealedCoveredAt.mono_m44 {Δ : TyVarCtx} {Γ Γ' Θ : BC.LftCtx}
    {X X' : List Lifetime} {Ω : Env} (h : Env.OuterRevealedCoveredAt D Δ Γ X Θ Ω)
    (hΓ : Γ.frozen ⊆ Γ'.frozen) (hX : ∀ a, a ∈ X → a ∈ X') :
    Env.OuterRevealedCoveredAt D Δ Γ' X' Θ Ω := by
  intro x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb hob
  exact h x root Q₀ e R y c u hmem hvis hy hct hyc hu hfree hmb
    (hob.imp_left fun ⟨a, ha, hfz, hh⟩ => ⟨a, ha, fun h' => hfz (hΓ h'), fun h' => hh (hX a h')⟩)

/-- Proof-only (m44): **the give-back slice** of a give-back writing `new` at `π_w` from `s` to `t`
    (MB-Kill, PMB-Kill, VML, CRB-MutReturn): both states have the run's facts
    (`Env.StateFactsM21`), the step keeps the hidden lifetimes of `s`, the loan lies outside the
    current frame of `t`, and the subject at `S` is a mutable borrow with a view, tracked against
    `Ξ`'s frozen set. Its members have their kill-forms by `Env.GiveBackFormsM44`
    (`Env.GBSliceM44.mutBorrowKill_m44` and siblings), so the rest is asked off it. -/
def Env.GBSliceM44 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s t : Env) (π_w : Path)
    (new : Value) (S : PathElems) : Prop :=
  Env.StateFactsM21 D Δ Ξ s ∧ Env.StateFactsM21 D Δ Ξ t ∧ t.OutsideCurFrame π_w ∧
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        (α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen)

/-- **`Env.GiveBackFormsM44` at a dying loan** (m44): the run's `outer_revealed_covered` at the
    pre-write state, in any frozen set inside `Ξ`'s and exemption set inside the target's hidden
    lifetimes, and outer frames frozen in a context live in `Ξ`, cover a loan of a dead initial
    lifetime: at an outer named binding it is invisible (`outer_frozen`), and its lifetime is
    neither frozen nor hidden. -/
theorem Env.GiveBackFormsM44.apply_m44 {Δ : TyVarCtx} (hG : Env.GiveBackFormsM44 D Δ)
    {Ξ Γk Γf : BC.LftCtx} {X : List Lifetime} {Ω₁ t : Env} {π_w : Path} {v_w new : Value}
    (ht : Env.StateFactsM21 D Δ Ξ t)
    (horc : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁) (hΓk : Γk.frozen ⊆ Ξ.frozen)
    (hX : ∀ a, a ∈ X → a ∈ t.hidden)
    (hF : Env.OuterFramesFrozen Γf Ω₁) (hΓf : Γf.frozen ⊆ Ξ.live)
    (hr : EnvRead Ω₁ π_w v_w) (hw : EnvWrite Ω₁ π_w new t) (hvw₁ : Env.VariantsWf D Δ Ω₁)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC v_w.toBC)
    (hn : ∀ ℓ α₀ α τ_p_0 τ_p w, v_w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    {a₀ : Lifetime} (hai : a₀ ∈ v_w.initLfts) (hah : a₀ ∈ v_w.hardInitLfts)
    (hd : BC.LftDead Ξ (some a₀)) (hout : t.OutsideCurFrame π_w)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hS : Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (htr : α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hnl : a₀ ∉ Ξ.live := by
    cases hd with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  have hid : Env.hctx Ξ t = Ξ := ht.2.2.1
  refine hG ht hr hw hvw₁ hsub hn (horc.mono_m44 hΓk hX) ?_ hout hS htr
  intro x root hm hrd
  refine ⟨fun hvis => hnl (hΓf ((Finset.union_subset_union (hrd.toBC_lifetimes_subset hvis)
      (hrd.initLfts_subset hvis)).trans (hF x root hm) (Finset.mem_union_right _ hai))),
    .inl ⟨a₀, hah, fun h => hnl (Ξ.frozenLive h), fun h => hnl ?_⟩⟩
  have hl := (Env.hctx_live_mem_iff Ξ t a₀).mpr (.inr h)
  rwa [hid] at hl

/-- A dead mutable borrow without content has no child. -/
theorem Value.childAt_deadMutBorrow_m44 {τ_p_0 τ_p τ_c_0 : BC.Ty} {τ_c : BC.Ty} (e : PathElem) :
    (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).childAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- The run-carried facts of a state with its facts (`Env.RunFactsM44`), in the form the give-back
    slice uses. -/
theorem Env.GBSliceM44.facts_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    (hs : Env.StateFactsM21 D Δ Ξ s) :
    ∃ (Γk Γf : BC.LftCtx) (X : List Lifetime), Env.OuterRevealedCoveredAt D Δ Γk X Ξ s ∧
      (∀ a, a ∈ X → a ∈ s.hidden) ∧ Γk.frozen ⊆ Ξ.frozen ∧ Env.OuterFramesFrozen Γf s ∧
      s.OuterCycleFree ∧ Γf.frozen ⊆ Ξ.live := by
  obtain ⟨-, -, -, -, Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := hs
  exact ⟨Γk, Γf, X, horc, fun a ha => (hXs a).mpr ha, hΓk, hF, hC, hΓf⟩

/-- **MB-Kill on the give-back slice** (m44): the run's `outer_revealed_covered` crosses the first
    write (the killed borrow becomes a leaf; at a visible path its dying `α₀` would be frozen), then
    `Env.GiveBackFormsM44.apply_m44` at the intermediate state. -/
theorem Env.GBSliceM44.mutBorrowKill_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have hnl : α₀ ∉ Ξ.live := by
    cases hα₀ with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ hvisF =>
      horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk)
        (fun hvis => hnl (hΓf ((hvisF hvis).1 (Finset.mem_union_right _ (by simp [Value.initLfts])))))
        (fun Α => by
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl))
        (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
          Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    (hnl (hΓf (hold (by simp [Value.initLfts])))).elim
  exact hG.apply_m44 ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (hw₁.variantsWf hwf.variantsWf
      (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **PMB-Kill on the give-back slice** (m44): as `Env.GBSliceM44.mutBorrowKill_m44`. -/
theorem Env.GBSliceM44.pinnedMutBorrowKill_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c))
    (hrl : EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none))
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α'_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], Value.childAt_deadMutBorrow_m44⟩
      · exact horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  exact hG.apply_m44 ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (hw₁.variantsWf hwf.variantsWf
      (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **VML on the give-back slice** (m44): `Env.GiveBackFormsM44.apply_m44` at the step source. -/
theorem Env.GBSliceM44.virtualMutLoan_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet}
    (hr : EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs)) (hα₀ : BC.LftDead Ξ (some α₀))
    (hα' : (BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none))
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f)
    (hw : EnvWrite s π_l (.fakeMutLoan α' v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_l (.fakeMutLoan α' v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (.fakeMutLoan α' v_f) S (.mutBorrow ℓ' β₀ β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, -, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  exact hG.apply_m44 ht horc hΓk (fun a ha => hhid a (hXs a ha)) hF hΓf hr hw hs.1.variantsWf
    (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2)))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- **CRB-MutReturn on the give-back slice** (m44): `Env.GiveBackFormsM44.apply_m44` at the step
    source. -/
theorem Env.GBSliceM44.cyclicResBorrowMutReturn_m44 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet}
    (hrl : EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hβ₀ : BC.LftDead Ξ (some β₀))
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f)
    (hw : EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t)
    {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S
      (.mutBorrow ℓ' β₀' β σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β) ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, -, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  exact hG.apply_m44 ht horc hΓk (fun a ha => hhid a (hXs a ha)) hF hΓf hrl hw hs.1.variantsWf
    (Value.giveBackLe_mutReturn_m44 hseq.toBC_latest (BC.LftLe.endLft_left _))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hβ₀
    hout hS₁ htr

/-- Proof-only (rounds 55–56): **`Env.ClassKillFormsMoving` reduced to the landed members**: at
    each moving step only the members of the written value (`Env.ClassLandedOff`), off the K4
    slice at the two give-backs into a mutable loan and off K-C's slice at the two activations (m9;
    both slices are ORC slots, `Env.OrcSlotM9`); the source's members are kept by the class
    twins (`Env.ClassKillFormsMoving.of_rest_m6`). m44: at the four give-backs (MB-Kill, PMB-Kill,
    VML, CRB-MutReturn) also off the give-back slice `Env.GBSliceM44`, whose members have their
    kill-forms by `Env.GiveBackFormsM44`. m223A (m218I): the field `resBorrowActivate` takes two
    more premises on the loan-side value `nl` (no new hard initial lifetime unless the loan stays
    reserved; no hidden lifetime), true of the rule's value (`Value.resActivate_loan_extra_m218I`). -/
structure Env.ClassKillFormsMovingRest (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (R : Env → Prop) : Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .deref v_c π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (fun S => Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S ∨
        Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v π_l (.fakeMutLoan α' v_f)
      (Env.GBSliceM44 D Δ Ξ s t π_l (.fakeMutLoan α' v_f))
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      C t (π_b ++ (PathElem.cycle :: S)) β₀ β →
      ¬ (((¬ s.VisiblePath (π_b ++ (PathElem.deref :: S)) ∨ H β₀) ∧
        C s (π_b ++ (PathElem.deref :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_b ++ (PathElem.deref :: S))) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .deref v_c π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (fun S => Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S ∨
        Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S)
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {β α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    ∀ (S : PathElems) ℓ' β₀ β σ_0 σ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      C t (π_b ++ (PathElem.cycle :: S)) β₀ β →
      ¬ (((¬ s.VisiblePath (π_b ++ (PathElem.deref :: S)) ∨ H β₀) ∧
        C s (π_b ++ (PathElem.deref :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_b ++ (PathElem.deref :: S))) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .cycle v_c π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)
      (fun _ => False)
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    nl.NoMB → nl.VariantsWf D Δ.toBC → nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC →
    (res_l = true ∨
      nl.HardWithin (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts) →
    nl.hidden = [] →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      (fun S => Env.SlotM10 Ξ s π_b α₀ ∧ S = (if res_b then [PathElem.loan] else []))
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀) ∧
      nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
      Value.ResCyclicShapeLeaf_m229B v_c nv) →
    EnvWrite s π_l nv t →
    ∀ (oldL v_c : Value), EnvRead s π_l oldL → oldL.childAt .loan = some v_c →
    ∀ (S_t S : PathElems) ℓ' β₀ β σ_0 σ w, Read v_c S (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      (∃ (Q Pi_b : PathElems) (old nb v'_c : Value), S_t = Q ++ S ∧ Read v_c Pi_b old ∧
        (∀ e, old.childAt e = none) ∧
        (∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ) ∧
        Write v_c Pi_b nb v'_c ∧ Read nv Q v'_c) →
      C t (π_l ++ S_t) β₀ β →
      ¬ (((¬ s.VisiblePath (π_l ++ (PathElem.loan :: S)) ∨ H β₀) ∧
        C s (π_l ++ (PathElem.loan :: S)) β₀ β) ∨ Env.FoldSealAtM18 D s (π_l ++ (PathElem.loan :: S))) →
      HasType D Δ (Ξ.killOpt β) ∅ w σ
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)
      (fun S => Env.SlotM10 Ξ s π_b β₀ ∧ S = [])
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f)
      (Env.GBSliceM44 D Δ Ξ s t π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f))

/-- Proof-only (m231B): **the give-back fields of `Env.ClassKillFormsMovingRest` off the landed
    positions satisfying `O`** (the seven fields that land a written value, each with its exclusion
    `P` widened to `P S ∨ O (π_w ++ S)`; the three in-place fields are not asked). Route K's rest at
    `ReorgEnd.KSClass` follows from it at `O = Ω₀.OutsideCurFrame` (the members landed at an outer
    position, and the in-place moves, are proved: `Env.ClassKillFormsMovingRest.ks_of_cur_m231B`). -/
structure Env.ClassKillFormsMovingRestOff_m231B (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (H : Lifetime → Prop)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (R : Env → Prop) (O : Path → Prop) :
    Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .deref v_c π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (fun S => (Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S ∨
        Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S) ∨
        O (π_l ++ S))
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v π_l (.fakeMutLoan α' v_f)
      (fun S => Env.GBSliceM44 D Δ Ξ s t π_l (.fakeMutLoan α' v_f) S ∨ O (π_l ++ S))
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .deref v_c π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f)
      (fun S => (Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S ∨
        Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S) ∨
        O (π_l ++ S))
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_b .cycle v_c π_l (if vis_l then .fakeMutLoan α_l v_f else v_f)
      (fun S => O (π_l ++ S))
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    nl.NoMB → nl.VariantsWf D Δ.toBC → nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC →
    (res_l = true ∨
      nl.HardWithin (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts) →
    nl.hidden = [] →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      (fun S => (Env.SlotM10 Ξ s π_b α₀ ∧ S = (if res_b then [PathElem.loan] else [])) ∨
        O (π_b ++ S))
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p)
      (fun S => (Env.SlotM10 Ξ s π_b β₀ ∧ S = []) ∨ O (π_b ++ S))
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s → Env.ClassKillFormsH D Δ Ξ H C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    Env.ClassLandedNewM7 D Δ Ξ H C s t π_l .loan v_c π_l
      (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f)
      (fun S => Env.GBSliceM44 D Δ Ξ s t π_l
        (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S ∨ O (π_l ++ S))



/-- **The residue at a dead slot lifetime** (m10): at a step source (`Env.PhaseSrcM6`), off a
    covered slot whose lifetime `a` is dead in `Ξ` (the give-backs' and the activation's `α₀`),
    labels L5 and L6 are vacuous — a lifetime frozen in the phase's payload context or in `Ξ`, or
    hidden, is live in `Ξ` — and label L2 is an anonymous binding off the forgettability steps. What
    remains: (L1) the current frame; (L2) an anonymous binding whose path leaves the forgettability
    steps; (L3) a named binding whose path crosses a forgettability source, but not along
    forgettability steps from its last one's content; (L4) a visible position. -/
theorem Env.OffSlotM10.dead_m10 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {s : Env}
    {π : Path} {a : Lifetime} {u : Value} (hΞ : Env.hctx Ξ s = Ξ) (hsrc : Env.PhaseSrcM6 D Δ Ξ s)
    (hdead : BC.LftDead Ξ (some a)) (hru : EnvRead s π u) (h : Env.OffSlotM10 Ξ s π a) :
    ¬ s.OutsideCurFrame π ∨
      (∃ root, s.bindings[π.pos]? = some (.anon, root) ∧ ¬ root.ForgetAlong π.projs) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        ¬ root.ForgetFreeAlong π.projs ∧ ¬ Env.SourceSlotM10 s π) ∨
      (∃ (x : String) (root : Value), s.bindings[π.pos]? = some (.named x, root) ∧
        root.VisibleAlong π.projs) := by
  obtain ⟨hoff, hns⟩ := h
  have hnl : a ∉ Ξ.live := by
    cases hdead with
    | emptyDead hα_eq => cases hα_eq
    | dead hα_eq h => cases hα_eq; exact h
  obtain ⟨Γ₁, A₁, Ω₁, heq, hri⟩ := hsrc
  rcases hoff with h1 | h2 | ⟨x, root, hb, hff⟩ | h4 | h5 | h6
  · exact .inl h1
  · obtain ⟨b, root, hb⟩ : ∃ b root, s.bindings[π.pos]? = some (b, root) := by
      cases hru with
      | base hl _ =>
          simp only [Env.lookup] at hl
          cases hget : s.bindings[π.pos]? with
          | none => simp [hget] at hl
          | some p => exact ⟨p.1, p.2, rfl⟩
    cases b with
    | named x => exact absurd hb (h2 x root)
    | anon =>
        refine .inr (.inl ⟨root, hb, fun hfa => hns ⟨.anon, root, hb, .inl ⟨rfl, hfa⟩⟩⟩)
  · exact .inr (.inr (.inl ⟨x, root, hb, hff, hns⟩))
  · exact .inr (.inr (.inr h4))
  · have hfz : a ∈ (Env.hctx (Γ₁.kill A₁) s).frozen := by
      apply Env.frozen_subset_hctx
      rw [BC.NoOutliveFrozen.killSet_frozen hri.group]
      exact h5 Γ₁ hri.varFrozen
    rw [← heq] at hfz
    exact absurd (Ξ.frozenLive hfz) hnl
  · rcases h6 with hfz | hh
    · exact absurd (Ξ.frozenLive hfz) hnl
    · have hl := (Env.hctx_live_mem_iff Ξ s a).mpr (.inr hh)
      rw [hΞ] at hl
      exact absurd hl hnl

/-- **The new borrow of an activation, read at its position** (m9): reading the written value of
    ReservedBorrow-Activate at the position of its new borrow gives that borrow. -/
theorem Value.read_activated_m9 {res_b : Bool} {α_b : Lifetime} {τ_l τ_f_0 τ_f : BC.Ty}
    {β_b : Option Lifetime} {ℓ : LoanId} {β₀ : Lifetime} {v_p : Value} {ℓ' : LoanId}
    {β₀' : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : Read (if res_b then
        Value.activatedResBorrow (some α_b) τ_l β_b τ_f (.mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_0 τ_f v_p) (if res_b then [PathElem.loan] else [])
      (.mutBorrow ℓ' β₀' β σ_0 σ w)) :
    w = v_p ∧ σ = τ_f ∧ β = β_b := by
  cases res_b with
  | true =>
      simp only [↓reduceIte] at hr
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases Read.det hrc (.base rfl rfl)
      exact ⟨rfl, rfl, rfl⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hr
      cases Read.det hr (.base rfl rfl)
      exact ⟨rfl, rfl, rfl⟩

/-- **The class's moving forms from the rest, on the ORC slots** (m6, m9): at the two give-backs
    into a mutable loan a landed member on the K4 slice, and at the two activations the new borrow
    on K-C's slice, have their forms by `Env.OrcSlotFormsM9` (the reachability `R` gives
    `outer_revealed_covered` and a phase source); any other landed member by the rest; the
    source's members by the class twins. -/
theorem Env.ClassKillFormsMoving.of_rest_m6 {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {R : Env → Prop}
    (hSl : Env.SlotFormsM10 D Δ)
    (hR : ∀ s, R s → Env.OuterRevealedCovered D Δ K s ∧ Env.hctx K s = Ξ ∧ Env.PhaseSrcM6 D Δ Ξ s)
    (hCw : ∀ {s t : Env} {π : Path} {nv : Value}, EnvWrite s π nv t →
      Env.ClassBackM231 C s t)
    (hrest : Env.ClassKillFormsMovingRest D Δ Ξ H C R) : Env.ClassKillFormsMoving D Δ Ξ H C R where
  mutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hRs hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    refine hO.mutBorrowKill hwf hΞ hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ (hCw hw₁) (hCw hw₂) ?_
    intro S ℓ' β₀ β σ_0 σ w hrS hvis hc
    by_cases hP : Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S
    · obtain ⟨hslot, RE, rfl, hRE⟩ := hP
      rcases hslot with hslot | hslot
      · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
        exact hSl.1.1 hwf horc hW hsrc hrl hα₀ hseq hslot hRE hrS
      · exact hSl.2.1.1 hwf hΞ (hR s hRs).2.2 hrl hslot hseq hRE hrS
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S
    · exact Env.GBSliceM44.mutBorrowKill_m44 hSl.2.2 hwf hΞ hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
        hG hrS
    exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrb rfl
      (hrest.mutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂) S ℓ' β₀ β σ_0 σ w
      (not_or_intro hP hG) hrS hvis hc
  virtualMutLoan := by
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hRs hO hr hα₀ hα' hseq hw hhid
    refine hO.virtualMutLoan hwf.variantsWf hr hα' hseq hw (hCw hw) fun S a b c d e g hrS hvis hc => ?_
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (.fakeMutLoan α' v_f) S
    · exact Env.GBSliceM44.virtualMutLoan_m44 hSl.2.2 hr hα₀ hα' hseq hw hhid hG hrS
    exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hr rfl
      (hrest.virtualMutLoan hwf hΞ hRs hO hr hα₀ hα' hseq hw) S a b c d e g hG hrS hvis hc
  mutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hwf hΞ hRs hO hrb hrl
      hα₀ hα' hwc hw
    exact hO.mutBorrowCyclic hwf hΞ hrb hrl hα₀ hα' hwc hw (hCw hw) fun S a b c d e g =>
      Env.ClassLandedOff.cyclic_m6 hwf hΞ hO hrb rfl (EnvRead.loan_in_content_m6 hrb rfl hrl) hα' hwc
        (hrest.mutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw) S a b c d e g id
  pinnedMutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hRs hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    refine hO.pinnedMutBorrowKill hwf hΞ hrb hrl hdisj hα' hw₁ hseq hw₂ (hCw hw₁) (hCw hw₂) ?_
    intro S ℓ' β₀ β' σ_0 σ w hrS hvis hc
    by_cases hP : Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S
    · obtain ⟨hslot, RE, rfl, hRE⟩ := hP
      rcases hslot with hslot | hslot
      · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
        exact hSl.1.1 hwf horc hW hsrc hrl hα₀ hseq hslot hRE hrS
      · exact hSl.2.1.1 hwf hΞ (hR s hRs).2.2 hrl hslot hseq hRE hrS
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S
    · exact Env.GBSliceM44.pinnedMutBorrowKill_m44 hSl.2.2 hwf hΞ hrb hrl hdisj hα₀ hα' hw₁ hseq
        hw₂ hhid hG hrS
    exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrb rfl
      (hrest.pinnedMutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂) S ℓ' β₀ β'
      σ_0 σ w (not_or_intro hP hG) hrS hvis hc
  pinnedMutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hwf hΞ hRs hO hrb
      hrl hα₀ hα' hwc hw
    exact hO.pinnedMutBorrowCyclic hwf hΞ hrb hw (hCw hw) fun S a b c d e g =>
      Env.ClassLandedOff.cyclic_m6 hwf hΞ hO hrb rfl (EnvRead.loan_in_content_m6 hrb rfl hrl) hα' hwc
        (hrest.pinnedMutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw) S a b c d e g id
  cyclicMutBorrow := by
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hRs hO
      hrb hrl hdisj hw₁ hseq hw₂
    exact hO.cyclicMutBorrow hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ (hCw hw₁) (hCw hw₂)
      fun S a b c d e g =>
        Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrb rfl
          (hrest.cyclicMutBorrow hwf hΞ hRs hO hrb hrl hdisj hw₁ hseq hw₂) S a b c d e g id
  resBorrowActivate := by
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hRs hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
    refine hO.resBorrowActivate hwf.variantsWf hrl hrb hdisj hseq hno hnlw heq hw₁ hw₂ (hCw hw₁)
      (hCw hw₂) ?_
    intro S ℓ' β₀' β σ_0 σ w hrS hvis hc
    by_cases hP : Env.SlotM10 Ξ s π_b α₀ ∧ S = (if res_b then [PathElem.loan] else [])
    · obtain ⟨hslot, rfl⟩ := hP
      obtain ⟨hwv, hσ, hβ⟩ := Value.read_activated_m9 hrS
      rw [hwv, hσ, hβ]
      have hview : Value.ResKillViewM9
          (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) α₀ β_b τ_f_b
          (latestFuture τ_p_b τ_s_b) :=
        .inl ⟨res_b, ℓ, α_b, τ_p_b, τ_s_b, β₀, τ_f_b_0, rfl, rfl⟩
      have hk : BC.Subtype D Δ.toBC (Ξ.killOpt β_b) ∅ (latestFuture τ_p_b τ_s_b) τ_f_b := by
        rcases hslot with hslot | hslot
        · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
          exact hSl.1.2 hwf horc hW hsrc hrb hslot hview
        · exact hSl.2.1.2 hwf hΞ (hR s hRs).2.2 hrb hslot hview
      unfold HasType
      rw [subtypedValSequence.toBC_latest hseq]
      exact hk
    · exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrl rfl
        (hrest.resBorrowActivate hwf hΞ hRs hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂)
        S ℓ' β₀' β σ_0 σ w hP hrS hvis hc
  resBorrowCyclic := by
    intro s t π_l nv hwf hΞ hRs hO hex hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, -, heq, hsh⟩ := id hex
    exact hO.resBorrowCyclic hwf.variantsWf hrl heq hw (hCw hw) fun S a b c d e g =>
      Env.ClassLandedOff.wrapped_m7 hwf hΞ hO hrl rfl hsh
        (hrest.resBorrowCyclic hwf hΞ hRs hO hex hw _ _ hrl rfl) S a b c d e g id
  cyclicResBorrow := by
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hRs hO
      hrl hrb hdisj hseq hw₁ hw₂
    refine hO.cyclicResBorrow hwf.variantsWf hrl hrb hdisj hseq hw₁ hw₂ (hCw hw₁) (hCw hw₂) ?_
    intro S ℓ' β₀' β' σ_0 σ w hrS hvis hc
    by_cases hP : Env.SlotM10 Ξ s π_b β₀ ∧ S = []
    · obtain ⟨hslot, rfl⟩ := hP
      cases Read.det hrS (.base rfl rfl)
      have hview : Value.ResKillViewM9 (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') β₀ β_b
          τ_b (latestFuture τ_p τs') := .inr ⟨ℓ, Α_c, τ_b_0, τ_p, τs', rfl, rfl⟩
      have hk : BC.Subtype D Δ.toBC (Ξ.killOpt β_b) ∅ (latestFuture τ_p τs') τ_b := by
        rcases hslot with hslot | hslot
        · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
          exact hSl.1.2 hwf horc hW hsrc hrb hslot hview
        · exact hSl.2.1.2 hwf hΞ (hR s hRs).2.2 hrb hslot hview
      unfold HasType
      rw [subtypedValSequence.toBC_latest hseq]
      exact hk
    · exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrl rfl
        (hrest.cyclicResBorrow hwf hΞ hRs hO hrl hrb hdisj hseq hw₁ hw₂) S ℓ' β₀' β' σ_0 σ w hP
        hrS hvis hc
  cyclicResBorrowMutReturn := by
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hRs hO hrl hβ₀ hseq hw hhid
    refine hO.cyclicResBorrowMutReturn hwf.variantsWf hrl hseq hw (hCw hw) fun S a b c d e g hrS hvis hc => ?_
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l
        (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S
    · exact Env.GBSliceM44.cyclicResBorrowMutReturn_m44 hSl.2.2 hrl hβ₀ hseq hw hhid hG
        hrS
    exact Env.ClassLandedOff.of_new_m7 hwf hΞ hO hrl rfl
      (hrest.cyclicResBorrowMutReturn hwf hΞ hRs hO hrl hβ₀ hseq hw) S a b c d e g hG hrS hvis hc

/-- **`Env.ClassKillFormsH.trace` with a phase source** (m6): the moving steps' landed forms are
    asked only at step sources, which carry their phase witness (`ReorgEnd.Checked`), so the
    reachability `R` is completed by `Env.PhaseSrcM6`. -/
theorem Env.ClassKillFormsH.trace_m6 {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hC : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → Env.ClassBackM231 C s t)
    (hkeep : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      (∀ η, s.InsideFoldedHiding ρ η → t.InsideFoldedHiding ρ η) →
      C t ρ α₀ none → C s ρ α₀ α)
    {R : Env → Prop}
    (hmove : Env.ClassKillFormsMoving D Δ Ξ H C (fun s => R s ∧ Env.PhaseSrcM6 D Δ Ξ s)) :
    ∀ {s u : Env}, ReorgEnd.Checked D Δ Ξ s u →
      (∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ s s' → R s') →
      Env.ClassKillFormsH D Δ Ξ H C s → Env.ClassKillFormsH D Δ Ξ H C u := by
  intro s u hs hR
  induction hs with
  | refl => exact id
  | @tail b c hpre hlast ih =>
      intro h0
      obtain ⟨hwfs, -, hst, hri⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
        rw [heq]
        exact Env.hctx_idem _ _
      have hb := ih h0
      exact hb.step hwfs hΞs hst (hC hst) (hkeep hst) ⟨hR hpre, hri⟩ hmove

/-- Proof-only (m21): **the class `C` at the states satisfying `F`** (the trace's run states with
    their facts, `Env.ClassKillFormsH.trace_m21`). -/
abbrev Env.AndStateM21 (C : Env → Path → Lifetime → Option Lifetime → Prop) (F : Env → Prop) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun x ρ a o => C x ρ a o ∧ F x

/-- Proof-only (m21): **the positions whose members have their kill-form from the state's
    facts**: reached by forgettability (`Env.ForgetRouteM21`; m38/m40 `Env.ForgetRouteM40`: also
    through the fields of every fold, its anchor pairs being constraints of `Ξ` or its anchor
    dead; origin (c1), and origin (c2) through
    pinned or cyclic contents) or fold-sealed (origin (c2) inside a fold; m30: through loans,
    `Env.FoldSealAtM30` ⊇ `Env.FoldSealAtM18`), or (m29) at a type-argument node of a fold below a
    root endable in `Ξ` (m30: through loans and without the `Forget` premise,
    `Env.FoldArgRootAtM30` ⊇ `Env.FoldArgRootAtM29`). -/
def Env.FormedAtM21 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (x : Env) (ρ : Path) : Prop :=
  x.ForgetRouteM40 ρ ∨ Env.FoldSealAtM30 D x ρ ∨ Env.FoldArgRootAtM30 D Δ Ξ x ρ

/-- Proof-only (m21): **`Env.AndStateM21` off the positions of `Env.FormedAtM21`**. -/
abbrev Env.AndStateNfrM21 (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (C : Env → Path → Lifetime → Option Lifetime → Prop)
    (F : Env → Prop) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun x ρ a o => C x ρ a o ∧ F x ∧ ¬ Env.FormedAtM21 D Δ Ξ x ρ

/-- Proof-only (m21): the class `C` with the facts `F` of one state `t` asked only at `t` (the
    two-write moving steps' intermediate state need not satisfy `F`). -/
abbrev Env.TagStateM21 (C : Env → Path → Lifetime → Option Lifetime → Prop) (F : Env → Prop)
    (t : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun x ρ a o => C x ρ a o ∧ (x = t → F t)

/-- A member reached by forgettability at a state with its facts has its kill-form
    (`Env.ForgetRouteM21.mutBorrow_kill`). -/
theorem Env.ForgetRouteM21.killForm_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {x : Env}
    (hwf : Env.WellFormed D Δ Ξ x true) (hanon : Env.AnonDroppable D Δ Ξ x)
    (hid : Env.hctx Ξ x = Ξ) {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hfr : x.ForgetRouteM21 ρ)
    (hr : EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ x) x := by
    rw [hid]
    exact hanon
  have hk := Env.ForgetRouteM21.mutBorrow_kill hwf hanon' hfr hr
  rw [hid] at hk
  exact hk

/-- A member reached by forgettability also through anchored folds whose anchor is dead (m38) at
    a state with its facts has its kill-form (`Env.ForgetRouteM38.mutBorrow_kill`). -/
theorem Env.ForgetRouteM38.killForm_m38 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {x : Env}
    (hwf : Env.WellFormed D Δ Ξ x true) (hanon : Env.AnonDroppable D Δ Ξ x)
    (hid : Env.hctx Ξ x = Ξ) {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hfr : x.ForgetRouteM38 Ξ ρ)
    (hr : EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ x) x := by
    rw [hid]
    exact hanon
  have hfr' : x.ForgetRouteM38 (Env.hctx Ξ x) ρ := by
    rw [hid]
    exact hfr
  have hk := Env.ForgetRouteM38.mutBorrow_kill hwf hanon' hfr' hr
  rw [hid] at hk
  exact hk

/-- A member reached by forgettability through every fold (m40) at a state with its facts has its
    kill-form (`Env.ForgetRouteM40.mutBorrow_kill`). -/
theorem Env.ForgetRouteM40.killForm_m40 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {x : Env}
    (hwf : Env.WellFormed D Δ Ξ x true) (hanon : Env.AnonDroppable D Δ Ξ x)
    (hid : Env.hctx Ξ x = Ξ) {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hfr : x.ForgetRouteM40 ρ)
    (hr : EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ x) x := by
    rw [hid]
    exact hanon
  have hk := Env.ForgetRouteM40.mutBorrow_kill hwf hanon' hfr hr
  rw [hid] at hk
  exact hk

/-- A member at a position of `Env.FormedAtM21` of a state with its facts has its kill-form
    (`Env.ForgetRouteM21.mutBorrow_kill`, `Env.foldSealL_killForm_m30`). -/
theorem Env.StateFactsM21.formedKill_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {x : Env}
    (h : Env.StateFactsM21 D Δ Ξ x) {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hfr : Env.FormedAtM21 D Δ Ξ x ρ)
    (hr : EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨hwf, hanon, hid, -⟩ := h
  rcases hfr with hfr | hseal | harg
  · exact Env.ForgetRouteM40.killForm_m40 hwf hanon hid hfr hr
  · exact Env.foldSealL_killForm_m30 hwf.declsWf hwf hid hseal hr
  · exact harg.killForm_m30 hwf hid hr

/-- The class kill-forms are antitone in the class. -/
theorem Env.ClassKillFormsH.mono_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C₁ C₂ : Env → Path → Lifetime → Option Lifetime → Prop} {x : Env}
    (h : Env.ClassKillFormsH D Δ Ξ H C₁ x) (hC : ∀ ρ a o, C₂ x ρ a o → C₁ x ρ a o) :
    Env.ClassKillFormsH D Δ Ξ H C₂ x :=
  fun π ℓ α₀ α τ_p_0 τ_p w hr hnv hc => h π ℓ α₀ α τ_p_0 τ_p w hr hnv (hC π α₀ α hc)

theorem Env.TagStateM21.src {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {F : Env → Prop} {s y t : Env} (hFs : F s) (hC : Env.ClassBackM231 C s y) :
    Env.ClassBackM231 (Env.TagStateM21 C F t) s y :=
  fun ρ a o hg h => ⟨hC ρ a o hg h.1, fun e => e ▸ hFs⟩

theorem Env.TagStateM21.tgt {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {F : Env → Prop} {y t : Env} (hC : Env.ClassBackM231 C y t) :
    Env.ClassBackM231 (Env.TagStateM21 C F t) y t :=
  fun ρ a o hg h => ⟨hC ρ a o hg h.1, fun _ => h.2 rfl⟩

theorem Env.TagStateM21.out {C : Env → Path → Lifetime → Option Lifetime → Prop}
    {F : Env → Prop} {t : Env} {ρ : Path} {a : Lifetime} {o : Option Lifetime}
    (h : Env.TagStateM21 C F t t ρ a o) : Env.AndStateM21 C F t ρ a o :=
  ⟨h.1, h.2 rfl⟩

theorem Env.ClassKillFormsH.tagIn_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {F : Env → Prop} {s : Env} (t : Env)
    (hO : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateM21 C F) s) (hFs : F s) :
    Env.ClassKillFormsH D Δ Ξ H (Env.TagStateM21 C F t) s :=
  hO.mono_m21 fun _ _ _ h => ⟨h.1, hFs⟩

theorem Env.ClassKillFormsH.tagOut_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {F : Env → Prop} {t : Env}
    (h : Env.ClassKillFormsH D Δ Ξ H (Env.TagStateM21 C F t) t) :
    Env.ClassKillFormsH D Δ Ξ H (Env.AndStateM21 C F) t :=
  h.mono_m21 fun _ _ _ h => ⟨h.1, fun _ => h.2⟩

/-- **Origin (c1) of the moving rest** (m21): a landed member reached by forgettability at the
    target (`Env.ForgetRouteM21`: below a forgettability source along forgettability steps and
    pinned or cyclic contents, or in an anonymous binding) has its kill-form from the target's facts, so the rest is asked only off
    those positions (`Env.AndStateNfrM21`). -/
theorem Env.ClassLandedOff.nfr_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {F : Env → Prop} {t : Env} {π : Path}
    {nv : Value} {P : PathElems → Prop} (hrt : EnvRead t π nv)
    (hFk : ∀ {x : Env}, F x → ∀ {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, Env.FormedAtM21 D Δ Ξ x ρ →
      EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → HasType D Δ (Ξ.killOpt α) ∅ w τ_p)
    (h : Env.ClassLandedOff D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) t π nv P) :
    Env.ClassLandedOff D Δ Ξ H (Env.AndStateM21 C F) t π nv P := by
  intro S ℓ α₀ α τ_p_0 τ_p w hP hr hvis hc
  by_cases hfr : Env.FormedAtM21 D Δ Ξ t (π ++ S)
  · exact hFk hc.2 hfr (EnvRead.append hrt hr)
  · exact h S ℓ α₀ α τ_p_0 τ_p w hP hr hvis ⟨hc.1, hc.2, hfr⟩

/-- **The class's moving forms from the rest, with the target's facts** (m21): as
    `Env.ClassKillFormsMoving.of_rest_m6` for the class `C` at the states satisfying `F` (each
    step's source has them by `R`), with the rest asked off the positions reached by forgettability
    at the target (`Env.ClassLandedOff.nfr_m21`, origin (c1)). The twins run on
    `Env.TagStateM21` (the facts asked at the target only). -/
theorem Env.ClassKillFormsMoving.of_rest_m21 {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {F R : Env → Prop}
    (hSl : Env.SlotFormsM10 D Δ)
    (hR : ∀ s, R s → Env.OuterRevealedCovered D Δ K s ∧ Env.hctx K s = Ξ ∧ Env.PhaseSrcM6 D Δ Ξ s)
    (hRF : ∀ s, R s → F s)
    (hFk : ∀ {x : Env}, F x → ∀ {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, Env.FormedAtM21 D Δ Ξ x ρ →
      EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → HasType D Δ (Ξ.killOpt α) ∅ w τ_p)
    (hCw : ∀ {s t : Env} {π : Path} {nv : Value}, EnvWrite s π nv t →
      Env.ClassBackM231 C s t)
    (hrest : Env.ClassKillFormsMovingRest D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) R) :
    Env.ClassKillFormsMoving D Δ Ξ H (Env.AndStateM21 C F) R where
  mutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hRs hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).mutBorrowKill hwf hΞ hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ (Env.TagStateM21.src hFs (hCw hw₁))
      (Env.TagStateM21.tgt (hCw hw₂)) ?_)
    intro S ℓ' β₀ β σ_0 σ w hrS hvis hc
    by_cases hP : Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S
    · obtain ⟨hslot, RE, rfl, hRE⟩ := hP
      rcases hslot with hslot | hslot
      · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
        exact hSl.1.1 hwf horc hW hsrc hrl hα₀ hseq hslot hRE hrS
      · exact hSl.2.1.1 hwf hΞ (hR s hRs).2.2 hrl hslot hseq hRE hrS
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S
    · exact Env.GBSliceM44.mutBorrowKill_m44 hSl.2.2 hwf hΞ hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
        hG hrS
    exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw₂) hFk
      (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrb rfl
        (hrest.mutBorrowKill hwf hΞ hRs hOn hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂)) S ℓ' β₀ β σ_0 σ
      w (not_or_intro hP hG) hrS hvis (Env.TagStateM21.out hc)
  virtualMutLoan := by
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hRs hO hr hα₀ hα' hseq hw hhid
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).virtualMutLoan hwf.variantsWf hr hα' hseq hw
      (Env.TagStateM21.src hFs (hCw hw)) fun S a b c d e g hrS hvis hc => ?_)
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (.fakeMutLoan α' v_f) S
    · exact Env.GBSliceM44.virtualMutLoan_m44 hSl.2.2 hr hα₀ hα' hseq hw hhid hG hrS
    exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw) hFk
      (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hr rfl
        (hrest.virtualMutLoan hwf hΞ hRs hOn hr hα₀ hα' hseq hw)) S a b c d e g hG hrS hvis
      (Env.TagStateM21.out hc)
  mutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hwf hΞ hRs hO hrb hrl
      hα₀ hα' hwc hw
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    exact Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).mutBorrowCyclic hwf hΞ hrb hrl hα₀
      hα' hwc hw (Env.TagStateM21.src hFs (hCw hw)) fun S a b c d e g hrS hvis hc =>
        Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw) hFk
          (Env.ClassLandedOff.cyclic_m6 hwf hΞ hOn hrb rfl
            (EnvRead.loan_in_content_m6 hrb rfl hrl) hα' hwc
            (hrest.mutBorrowCyclic hwf hΞ hRs hOn hrb hrl hα₀ hα' hwc hw)) S a b c d e g id hrS
          hvis (Env.TagStateM21.out hc))
  pinnedMutBorrowKill := by
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hRs hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).pinnedMutBorrowKill hwf hΞ hrb
      hrl hdisj hα' hw₁ hseq hw₂ (Env.TagStateM21.src hFs (hCw hw₁))
      (Env.TagStateM21.tgt (hCw hw₂)) ?_)
    intro S ℓ' β₀ β' σ_0 σ w hrS hvis hc
    by_cases hP : Env.K4SliceM9 Ξ s π_l vis_l α₀ v_f S
    · obtain ⟨hslot, RE, rfl, hRE⟩ := hP
      rcases hslot with hslot | hslot
      · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
        exact hSl.1.1 hwf horc hW hsrc hrl hα₀ hseq hslot hRE hrS
      · exact hSl.2.1.1 hwf hΞ (hR s hRs).2.2 hrl hslot hseq hRE hrS
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) S
    · exact Env.GBSliceM44.pinnedMutBorrowKill_m44 hSl.2.2 hwf hΞ hrb hrl hdisj hα₀ hα' hw₁ hseq
        hw₂ hhid hG hrS
    exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw₂) hFk
      (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrb rfl
        (hrest.pinnedMutBorrowKill hwf hΞ hRs hOn hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂)) S ℓ' β₀
      β' σ_0 σ w (not_or_intro hP hG) hrS hvis (Env.TagStateM21.out hc)
  pinnedMutBorrowCyclic := by
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hwf hΞ hRs hO hrb
      hrl hα₀ hα' hwc hw
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    exact Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).pinnedMutBorrowCyclic hwf hΞ hrb hw
      (Env.TagStateM21.src hFs (hCw hw)) fun S a b c d e g hrS hvis hc =>
        Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw) hFk
          (Env.ClassLandedOff.cyclic_m6 hwf hΞ hOn hrb rfl
            (EnvRead.loan_in_content_m6 hrb rfl hrl) hα' hwc
            (hrest.pinnedMutBorrowCyclic hwf hΞ hRs hOn hrb hrl hα₀ hα' hwc hw)) S a b c d e g id
          hrS hvis (Env.TagStateM21.out hc))
  cyclicMutBorrow := by
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hRs hO
      hrb hrl hdisj hw₁ hseq hw₂
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    exact Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).cyclicMutBorrow hwf hΞ hrb hrl hdisj
      hw₁ hseq hw₂ (Env.TagStateM21.src hFs (hCw hw₁)) (Env.TagStateM21.tgt (hCw hw₂))
      fun S a b c d e g hrS hvis hc =>
        Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw₂) hFk
          (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrb rfl
            (hrest.cyclicMutBorrow hwf hΞ hRs hOn hrb hrl hdisj hw₁ hseq hw₂)) S a b c d e g id hrS
          hvis (Env.TagStateM21.out hc))
  resBorrowActivate := by
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hRs hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).resBorrowActivate hwf.variantsWf hrl
      hrb hdisj hseq hno hnlw heq hw₁ hw₂ (Env.TagStateM21.src hFs (hCw hw₁)) (Env.TagStateM21.tgt (hCw hw₂)) ?_)
    intro S ℓ' β₀' β σ_0 σ w hrS hvis hc
    by_cases hP : Env.SlotM10 Ξ s π_b α₀ ∧ S = (if res_b then [PathElem.loan] else [])
    · obtain ⟨hslot, rfl⟩ := hP
      obtain ⟨hwv, hσ, hβ⟩ := Value.read_activated_m9 hrS
      rw [hwv, hσ, hβ]
      have hview : Value.ResKillViewM9
          (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) α₀ β_b τ_f_b
          (latestFuture τ_p_b τ_s_b) :=
        .inl ⟨res_b, ℓ, α_b, τ_p_b, τ_s_b, β₀, τ_f_b_0, rfl, rfl⟩
      have hk : BC.Subtype D Δ.toBC (Ξ.killOpt β_b) ∅ (latestFuture τ_p_b τ_s_b) τ_f_b := by
        rcases hslot with hslot | hslot
        · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
          exact hSl.1.2 hwf horc hW hsrc hrb hslot hview
        · exact hSl.2.1.2 hwf hΞ (hR s hRs).2.2 hrb hslot hview
      unfold HasType
      rw [subtypedValSequence.toBC_latest hseq]
      exact hk
    · exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw₂) hFk
        (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrl rfl
          (hrest.resBorrowActivate hwf hΞ hRs hOn hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh
            hw₁ hw₂))
        S ℓ' β₀' β σ_0 σ w hP hrS hvis (Env.TagStateM21.out hc)
  resBorrowCyclic := by
    intro s t π_l nv hwf hΞ hRs hO hex hw
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, -, heq, hsh⟩ := id hex
    exact Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).resBorrowCyclic hwf.variantsWf hrl heq hw
      (Env.TagStateM21.src hFs (hCw hw)) fun S a b c d e g hrS hvis hc =>
        Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw) hFk
          (Env.ClassLandedOff.wrapped_m7 hwf hΞ hOn hrl rfl hsh
            (hrest.resBorrowCyclic hwf hΞ hRs hOn hex hw _ _ hrl rfl)) S a b c d e g id hrS hvis
          (Env.TagStateM21.out hc))
  cyclicResBorrow := by
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hRs hO
      hrl hrb hdisj hseq hw₁ hw₂
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).cyclicResBorrow hwf.variantsWf hrl hrb hdisj hseq
      hw₁ hw₂ (Env.TagStateM21.src hFs (hCw hw₁)) (Env.TagStateM21.tgt (hCw hw₂)) ?_)
    intro S ℓ' β₀' β' σ_0 σ w hrS hvis hc
    by_cases hP : Env.SlotM10 Ξ s π_b β₀ ∧ S = []
    · obtain ⟨hslot, rfl⟩ := hP
      cases Read.det hrS (.base rfl rfl)
      have hview : Value.ResKillViewM9 (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') β₀ β_b
          τ_b (latestFuture τ_p τs') := .inr ⟨ℓ, Α_c, τ_b_0, τ_p, τs', rfl, rfl⟩
      have hk : BC.Subtype D Δ.toBC (Ξ.killOpt β_b) ∅ (latestFuture τ_p τs') τ_b := by
        rcases hslot with hslot | hslot
        · obtain ⟨horc, hW, hsrc⟩ := hR s hRs
          exact hSl.1.2 hwf horc hW hsrc hrb hslot hview
        · exact hSl.2.1.2 hwf hΞ (hR s hRs).2.2 hrb hslot hview
      unfold HasType
      rw [subtypedValSequence.toBC_latest hseq]
      exact hk
    · exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw₂) hFk
        (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrl rfl
          (hrest.cyclicResBorrow hwf hΞ hRs hOn hrl hrb hdisj hseq hw₁ hw₂)) S ℓ' β₀' β' σ_0 σ w
        hP hrS hvis (Env.TagStateM21.out hc)
  cyclicResBorrowMutReturn := by
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hRs hO hrl hβ₀ hseq hw hhid
    have hFs := hRF s hRs
    have hOn : Env.ClassKillFormsH D Δ Ξ H (Env.AndStateNfrM21 D Δ Ξ C F) s :=
      hO.mono_m21 fun _ _ _ h => ⟨h.1, h.2.1⟩
    refine Env.ClassKillFormsH.tagOut_m21 ((hO.tagIn_m21 t hFs).cyclicResBorrowMutReturn hwf.variantsWf hrl hseq
      hw (Env.TagStateM21.src hFs (hCw hw)) fun S a b c d e g hrS hvis hc => ?_)
    by_cases hG : Env.GBSliceM44 D Δ Ξ s t π_l
        (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) S
    · exact Env.GBSliceM44.cyclicResBorrowMutReturn_m44 hSl.2.2 hrl hβ₀ hseq hw hhid hG
        hrS
    exact Env.ClassLandedOff.nfr_m21 (EnvWrite.read_written hw) hFk
      (Env.ClassLandedOff.of_new_m7 hwf hΞ hOn hrl rfl
        (hrest.cyclicResBorrowMutReturn hwf hΞ hRs hOn hrl hβ₀ hseq hw)) S a b c d e g hG hrS
      hvis (Env.TagStateM21.out hc)

/-- **`Env.ClassKillFormsH.trace_m6` over the run's states** (m21): the moving steps' forms are
    asked for the class at the states satisfying `F`, every state of the run to `u` satisfying it
    (`hF`, e.g. `ReorgEnd.Checked.stateFacts` for a run ending in the reorganization invariant), and
    the step sources have their facts in `R`. -/
theorem Env.ClassKillFormsH.trace_m21 {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {F : Env → Prop}
    (hC : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → Env.ClassBackM231 C s t)
    (hkeep : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      (∀ η, s.InsideFoldedHiding ρ η → t.InsideFoldedHiding ρ η) →
      C t ρ α₀ none → C s ρ α₀ α)
    {R : Env → Prop}
    (hmove : Env.ClassKillFormsMoving D Δ Ξ H (Env.AndStateM21 C F)
      (fun s => R s ∧ Env.PhaseSrcM6 D Δ Ξ s ∧ F s))
    {s u : Env} (hs : ReorgEnd.Checked D Δ Ξ s u)
    (hR : ∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ s s' → R s')
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ Ξ s x → ReorgEnd.Checked D Δ Ξ x u → F x)
    (h0 : Env.ClassKillFormsH D Δ Ξ H C s) : Env.ClassKillFormsH D Δ Ξ H C u := by
  have key : ∀ {x : Env}, ReorgEnd.Checked D Δ Ξ s x → ReorgEnd.Checked D Δ Ξ x u →
      Env.ClassKillFormsH D Δ Ξ H (Env.AndStateM21 C F) x := by
    intro x hx
    induction hx with
    | refl => exact fun _ => h0.mono_m21 fun _ _ _ h => h.1
    | @tail b c hpre hlast ih =>
        intro hcu
        have hbu : ReorgEnd.Checked D Δ Ξ b u := Relation.ReflTransGen.head hlast hcu
        obtain ⟨hwfs, -, hst, hri⟩ := hlast
        have hΞs : Env.hctx Ξ b = Ξ := by
          obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
          rw [heq]
          exact Env.hctx_idem _ _
        have hFb := hF hpre hbu
        exact (ih hbu).step hwfs hΞs hst (fun ρ a o g h => ⟨hC hst ρ a o g h.1, hFb⟩)
          (fun ρ ℓ α₀ α τ_p_0 τ_p w hr hd g h => ⟨hkeep hst ρ ℓ α₀ α τ_p_0 τ_p w hr hd g h.1, hFb⟩)
          ⟨hR hpre, hri, hFb⟩ hmove
  exact (key hs Relation.ReflTransGen.refl).mono_m21 fun _ _ _ h => ⟨h, hF hs Relation.ReflTransGen.refl⟩

/-- **`hmove` from the landed forms** (round 32): the moving constructors keep O1 by their twins
    (`Core/FksMoving.lean`, `Env.OuterViewKillStepsAt.mutBorrowKill`), given the landed forms
    (`Env.MovingLanded`); the lowering constructors by their twins (`Core/FksLower.lean`). -/
theorem Env.OuterViewMovingKept.of_movingLanded {Δ : TyVarCtx} {K Ξ : BC.LftCtx}
    {X : List Lifetime} (hL : Env.MovingLanded D Δ K Ξ X) :
    Env.OuterViewMovingKept D Δ K Ξ X := by
  intro s t hstep hwfs hri hh horc hf
  have hΞs : Env.hctx Ξ s = Ξ := by
    obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
    rw [heq]
    exact Env.hctx_idem _ _
  have hc : Env.MovingCtx D Δ K Ξ X s := ⟨hwfs, hri, hh, horc.1, horc.2⟩
  cases hstep with
  | deadMutBorrow hr hw => exact hf.deadMutBorrow hwfs hΞs hr hw
  | deadShrBorrow hr hw => exact hf.deadShrBorrow hwfs hΞs hr hw
  | shrBorrowKeep hr hd _ hw => exact hf.shrBorrowKeep hwfs.variantsWf hr hd hw
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwfs.readValue_ext hΞs hr
      exact hf.shrBorrowKill hwfs.variantsWf hr hv.1 hd hw
  | shrLoan hr _ hw => exact hf.shrLoan hwfs.variantsWf hr hw
  | mutBorrowKeep hr hd _ hw => exact hf.mutBorrowKeep hwfs.variantsWf hr hd hw
  | fakeMutLoan hr _ hw => exact hf.fakeMutLoan hwfs.variantsWf hr hw
  | cyclicMutBorrowKeep hr hw => exact hf.cyclicMutBorrowKeep hwfs hΞs hr hw
  | pinnedMutBorrowReset hr _ hw => exact hf.pinnedMutBorrowReset hwfs hΞs hr hw
  | cyclicMutLoan hr _ hw => exact hf.cyclicMutLoan hwfs.variantsWf hr hw
  | resBorrowKeep hr hd _ hw => exact hf.resBorrowKeep hwfs.variantsWf hr hd hw
  | cyclicResBorrowKeep hr hd _ hw => exact hf.cyclicResBorrowKeep hwfs.variantsWf hr hd hw
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      exact hf.activatedResBorrow hwfs.variantsWf hr hw
  | resLoanKeep hr hd _ hw => exact hf.resLoanKeep hwfs.variantsWf hr hd hw
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      exact hf.activatedResLoan hwfs.variantsWf hr hw
  | enlargeCyclicSets he => exact hf.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
  | mutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hf.mutBorrowKill hwfs hΞs hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂
        (hL.mutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂)
  | virtualMutLoan hr hα₀ hα' _ _ hseq hw =>
      exact hf.virtualMutLoan hwfs.variantsWf hr hα' hseq hw (hL.virtualMutLoan hc hf hr hα₀ hα' hseq hw)
  | mutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hf.mutBorrowCyclic hwfs hΞs hrb hrl hα₀ hα' hwc hw
        (hL.mutBorrowCyclic hc hf hrb hrl hα₀ hα' hwc hw)
  | pinnedMutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hf.pinnedMutBorrowKill hwfs hΞs hrb hrl hdisj hα' hw₁ hseq hw₂
        (hL.pinnedMutBorrowKill hc hf hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂)
  | pinnedMutBorrowCyclic hrb _ _ _ _ hw =>
      exact hf.pinnedMutBorrowCyclic hwfs hΞs hrb hw (hL.pinnedMutBorrowCyclic hc hf hrb hw)
  | cyclicMutBorrow hrb hrl hdisj hw₁ _ _ hseq hw₂ =>
      exact hf.cyclicMutBorrow hwfs hΞs hrb hrl hdisj hw₁ hseq hw₂
        (hL.cyclicMutBorrow hc hf hrb hrl hdisj hw₁ hseq hw₂)
  | resBorrowActivate hrl hrb hα₀ hdisj _ _ hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      exact hf.resBorrowActivate hwfs.variantsWf hrl hrb hdisj hseq hw₁ hw₂
        (hL.resBorrowActivate hc hf hrl hrb hα₀ hdisj hseq hw₁ hw₂)
  | resBorrowCyclic hrl hrc hα₀ hvb hvb' hwc hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl'
      exact hf.resBorrowCyclic hwfs.variantsWf hrl hrc hwc hvl'' hw
        (hL.resBorrowCyclic hc hf ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, hα₀⟩ hw)
  | cyclicResBorrow hrl hrb hdisj _ _ hseq hw₁ hw₂ =>
      exact hf.cyclicResBorrow hwfs.variantsWf hrl hrb hdisj hseq hw₁ hw₂
        (hL.cyclicResBorrow hc hf hrl hrb hdisj hseq hw₁ hw₂)
  | cyclicResBorrowMutReturn hrl _ hβ₀ _ _ _ _ hseq hβ' hv' hw =>
      subst hβ' hv'
      exact hf.cyclicResBorrowMutReturn hwfs.variantsWf hrl hseq hw
        (hL.cyclicResBorrowMutReturn hc hf hrl hβ₀ hseq hw)

/-- **O1 along a checked `ReorgEnd` trace**: the lowerings by the O1 twins (`Core/FksLower.lean`),
    the moving steps by the typed-container fact `Env.OuterViewMovingKept`. -/
theorem Env.OuterViewKillStepsAt.trace {Δ : TyVarCtx} {K Ξ : BC.LftCtx} {X : List Lifetime}
    (hmove : Env.OuterViewMovingKept D Δ K Ξ X) :
    ∀ {s u : Env}, ReorgEnd.Checked D Δ Ξ s u → (∀ a, a ∈ s.hidden ↔ a ∈ X) →
      (∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ s s' →
        Env.OuterRevealedCovered D Δ K s' ∧ Env.hctx K s' = Ξ) →
      Env.OuterViewKillStepsAt D Δ K Ξ X s → Env.OuterViewKillStepsAt D Δ K Ξ X u := by
  intro s u hs
  induction hs using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ _ h => h
  | @head s t hlast hrest ih =>
      intro hh horc hf
      have horcT : ∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ t s' →
          Env.OuterRevealedCovered D Δ K s' ∧ Env.hctx K s' = Ξ :=
        fun h => horc (.head hlast h)
      have horcS := horc .refl
      obtain ⟨hwfs, -, hstep, hri⟩ := hlast
      have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
        fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
      refine ih (fun a => (hhs a).trans (hh a)) horcT ?_
      have hΞs : Env.hctx Ξ s = Ξ := by
        obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
        rw [heq]
        exact Env.hctx_idem _ _
      have hm : Env.OuterViewKillStepsAt D Δ K Ξ X t := hmove s t hstep hwfs hri hh horcS hf
      cases hstep with
      | deadMutBorrow hr hw => exact hf.deadMutBorrow hwfs hΞs hr hw
      | deadShrBorrow hr hw => exact hf.deadShrBorrow hwfs hΞs hr hw
      | shrBorrowKeep hr hd _ hw => exact hf.shrBorrowKeep hwfs.variantsWf hr hd hw
      | shrBorrowKill hr hd hw =>
          obtain ⟨Α, hv⟩ := hwfs.readValue_ext hΞs hr
          exact hf.shrBorrowKill hwfs.variantsWf hr hv.1 hd hw
      | shrLoan hr _ hw => exact hf.shrLoan hwfs.variantsWf hr hw
      | mutBorrowKeep hr hd _ hw => exact hf.mutBorrowKeep hwfs.variantsWf hr hd hw
      | fakeMutLoan hr _ hw => exact hf.fakeMutLoan hwfs.variantsWf hr hw
      | cyclicMutBorrowKeep hr hw => exact hf.cyclicMutBorrowKeep hwfs hΞs hr hw
      | pinnedMutBorrowReset hr _ hw => exact hf.pinnedMutBorrowReset hwfs hΞs hr hw
      | cyclicMutLoan hr _ hw => exact hf.cyclicMutLoan hwfs.variantsWf hr hw
      | resBorrowKeep hr hd _ hw => exact hf.resBorrowKeep hwfs.variantsWf hr hd hw
      | cyclicResBorrowKeep hr hd _ hw => exact hf.cyclicResBorrowKeep hwfs.variantsWf hr hd hw
      | activatedResBorrow hr hα hβ hw =>
          subst hα hβ
          exact hf.activatedResBorrow hwfs.variantsWf hr hw
      | resLoanKeep hr hd _ hw => exact hf.resLoanKeep hwfs.variantsWf hr hd hw
      | activatedResLoan hr hα hβ hw =>
          subst hα hβ
          exact hf.activatedResLoan hwfs.variantsWf hr hw
      | enlargeCyclicSets he => exact hf.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
      | mutBorrowKill | virtualMutLoan | mutBorrowCyclic | pinnedMutBorrowKill
        | pinnedMutBorrowCyclic | cyclicMutBorrow | resBorrowActivate | resBorrowCyclic
        | cyclicResBorrow | cyclicResBorrowMutReturn => exact hm

open Classical in
/-- **`outer_revealed_covered` at every state of the phase's run** (round 51; as
    `Env.SimInvariant.outerRevealed_endLifetimes`, for any batch `Ω ⇝ Ω_b`): the entry's covers
    lowered to `kill(Γ, Α)`, the batch `ShrEnvEnd.outerRevealedCoveredAt`, the run
    `ReorgEnd.Checked.outerRevealedCoveredAt`. -/
theorem ReorgEnd.orc_run {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) :
    ∀ {s' : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s' →
      Env.OuterRevealedCovered D Δ (Γ.kill Alpha) s' ∧
        Env.hctx (Γ.kill Alpha) s' = Env.hctx (Γ.kill Alpha) Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
  have hF : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω :=
    (show Env.OuterFrozen Γ Ω by
      simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen).stored
  have hfl : ∀ a ∈ (Env.hctx Γ Ω).frozen, a ∈ Γ.frozen ∨ a ∈ Ω.hidden := fun a ha =>
    (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
      fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have h0K : Env.OuterRevealedCovered D Δ (Γ.kill Alpha) Ω := by
    have heq := Env.hctx_killSet_filter (Ω := Ω) hhw.not_live hgroup hup hup_live
    have hle' : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
      heq ▸ BC.Ctx.Le.killSet_self _ _
    exact h0.of_outFrames (fun p hp => hp) (by rw [hgroup.killSet_frozen])
      (fun a ha => .inl ha) hle'
  obtain ⟨hob, hFb, hCb, hhb⟩ := ShrEnvEnd.outerRevealedCoveredAt hgroup hbatch hF
    hcc.outerCycleFree (fun _ => Iff.rfl) (h0K.at hcc)
    hwf.toWellFormed.variantsWf hsb (hfl := hfl)
  intro s' hs'
  obtain ⟨ho, -, -, hhs⟩ :=
    ReorgEnd.Checked.outerRevealedCoveredAt hgroup hs' hFb hCb hhb hob (hfl := hfl)
  have hW : Env.hctx (Γ.kill Alpha) s' = Env.hctx (Γ.kill Alpha) Ω :=
    id (ReorgEnd.hctx_eq ((ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans
      hs'.toReorgEnd))
  exact ⟨ho.covered hhs (by simp only [hW]; exact BC.Ctx.Le.refl _), hW⟩

open Classical in
/-- **O1 along the runtime phase** (the producer of w1's `hO1`, `KillCarry.reorgEndStep`): from
    FKS v2 at the phase entry, through the batch of hard shared borrows and the checked trace. -/
theorem Env.OuterViewKillStepsAt.checked {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hmove : Env.OuterViewMovingKept D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden) :
    Env.OuterViewKillStepsAt D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden s := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := (hfks2.outerViewEntry hhw hgroup hup_live).shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb
  have hbh : ∀ a, a ∈ Ω_b.hidden ↔ a ∈ Ω.hidden :=
    ReorgEnd.hidden_iff (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch)
  exact Env.OuterViewKillStepsAt.trace hmove hsteps hbh
    (fun h => ReorgEnd.orc_run hinv hgroup hup_live hbatch h) hb

/-- **(O) at the exit of the phase's `ReorgEnd` trace**, from O1 along the trace
    (`Env.OuterViewKillStepsAt.checked`, modulo the typed-container fact). -/
theorem ReorgEnd.outerCurKillSteps {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hmove : Env.OuterViewMovingKept D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden) :
    Env.OuterCurKillSteps D Δ (Γ.kill Alpha) Ω_f := by
  have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd' hbatch).trans hsteps.toReorgEnd
  exact (Env.OuterViewKillStepsAt.checked hinv hgroup hup_live hbatch hsteps hmove).exit
    (id (ReorgEnd.hctx_eq htrace).symm) (ReorgEnd.hidden_iff htrace)

/-- **The TC-K residual of the runtime phase** (proof-only; `reports/bc3-audit-r1.md` §1.4): at a
    state `u` of the trace `Ω_b ⇝ Ω_f` (in the phase context `Ξ = kill(Γ, Α)^Ω`), the clauses
    `Env.EstClauses` (round m107B; formerly the kill-step at the current lifetime, which implies
    them, `Env.estPair_of_killStep_m107B`, and which no consumer reads beyond them) of a
    non-visible, non-exempt mutable borrow below a typed container, when
    the endable evidence of its root does not give it: the root is a named root outside `S`, or of
    an outer frame, or the evidence leaves a live lifetime `b' ≤ α ≤ α₀` of its bound (G-2(a),
    residual R-b′; round 19: the witness `b'` is passed; round m371A: this last premise is no
    longer needed by the producer `ReorgEnd.tckResidual_of_trace`, which closes the roots with
    evidence itself — it is kept for the consumers' interface, `ReorgEnd.tckV_m303I`,
    `ReorgEnd.tcK_hiddenView`, `ReorgEnd.tcK_mbKeepLost_oft`). The exemption premise is
    the one of `ReorgEnd.frozenKillSteps`' TC-K (`X` the hidden lifetimes of the phase start).
    Round m309A (END-FVH-T): the conclusion is `Env.EstClausesV_m303I` (the clauses and, at a
    hidden `α₀`, the kill-step at the view; `ReorgEnd.frozenKillSteps` and the other old readers
    take `.1`). -/
def ReorgEnd.TckResidual (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω Ω_b Ω_f : Env) (S : Set Nat) : Prop :=
  ∀ (u : Env) (X : List Lifetime),
    ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u →
    ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f →
    (∀ a, a ∈ X ↔ a ∈ Ω.hidden) →
    ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ¬ u.VisiblePath π → u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w →
    ((α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) →
    (∀ (b : BC.Binder) (root : Value), u.bindings[π.pos]? = some (b, root) →
      (α ≠ none ∧ ∃ b' : Option Lifetime, ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) b' ∧
          BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) b' (some α₀)) ∨
        ¬ (b = .anon ∨
          ∃ x, b = .named x ∧ π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length)) →
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w

/-! ### The binders and the current frame along the End trace (round 19) -/

/-- `Ω'` keeps the binders of `Ω` (backwards) and the length of its current frame. -/
def Env.ShapeBack (Ω Ω' : Env) : Prop :=
  (∀ (i : Nat) (b : BC.Binder) (r : Value), Ω'.bindings[i]? = some (b, r) →
    ∃ r₀, Ω.bindings[i]? = some (b, r₀)) ∧
  Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length

theorem Env.ShapeBack.refl (Ω : Env) : Env.ShapeBack Ω Ω :=
  ⟨fun _ _ r h => ⟨r, h⟩, rfl⟩

theorem Env.ShapeBack.trans {Ω Ω₁ Ω₂ : Env} (h₁ : Env.ShapeBack Ω Ω₁)
    (h₂ : Env.ShapeBack Ω₁ Ω₂) : Env.ShapeBack Ω Ω₂ := by
  refine ⟨fun i b r h => ?_, h₂.2.trans h₁.2⟩
  obtain ⟨r₁, h'⟩ := h₂.1 i b r h
  exact h₁.1 i b r₁ h'

/-- A write keeps the binders and the current frame's length. -/
theorem Env.ShapeBack.of_envWrite {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') : Env.ShapeBack Ω Ω' := by
  refine ⟨fun i b u h => ?_, hw.curFrame_bindings_length⟩
  by_cases hi : i = π.pos
  · subst hi
    obtain ⟨hl, -, hΩ⟩ := hw
    rename_i root out
    subst hΩ
    obtain ⟨⟨b₀, r⟩, hb₀, hr⟩ := Option.map_eq_some_iff.mp hl
    change r = root at hr
    subst hr
    rw [Env.bindings_update Ω π.pos out hb₀,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb₀).1] at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨_, hb₀⟩
  · exact ⟨u, by rw [← hw.bindings_getElem?_ne hi]; exact h⟩

theorem Env.ShapeBack.of_enlargeCyclicSets {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.ShapeBack Ω Ω' := by
  induction h with
  | refl => exact Env.ShapeBack.refl _
  | tail _ hlast ih =>
      cases hlast with
      | mutable _ _ _ _ hw₀ hw₁ =>
          exact ih.trans ((Env.ShapeBack.of_envWrite hw₀).trans (Env.ShapeBack.of_envWrite hw₁))
      | reserved _ _ _ _ hw₀ hw₁ =>
          exact ih.trans ((Env.ShapeBack.of_envWrite hw₀).trans (Env.ShapeBack.of_envWrite hw₁))

/-- A runtime step of `Reorg-EndLifetimes` keeps the binders and the current frame's length. -/
theorem Env.ShapeBack.of_directReorgEnd {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') : Env.ShapeBack Ω Ω' := by
  cases hs with
  | deadMutBorrow _ hw => exact .of_envWrite hw
  | pinnedMutBorrowReset _ _ hw => exact .of_envWrite hw
  | deadShrBorrow _ hw => exact .of_envWrite hw
  | shrBorrowKeep _ _ _ hw => exact .of_envWrite hw
  | shrBorrowKill _ _ hw => exact .of_envWrite hw
  | shrLoan _ _ hw => exact .of_envWrite hw
  | mutBorrowKeep _ _ _ hw => exact .of_envWrite hw
  | mutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      exact (Env.ShapeBack.of_envWrite hw₀).trans (.of_envWrite hw₁)
  | virtualMutLoan _ _ _ _ _ _ hw => exact .of_envWrite hw
  | fakeMutLoan _ _ hw => exact .of_envWrite hw
  | cyclicMutBorrowKeep _ hw => exact .of_envWrite hw
  | cyclicMutLoan _ _ hw => exact .of_envWrite hw
  | mutBorrowCyclic _ _ _ _ _ hw => exact .of_envWrite hw
  | pinnedMutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      exact (Env.ShapeBack.of_envWrite hw₀).trans (.of_envWrite hw₁)
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact .of_envWrite hw
  | cyclicMutBorrow _ _ _ hw₀ _ _ _ hw₁ =>
      exact (Env.ShapeBack.of_envWrite hw₀).trans (.of_envWrite hw₁)
  | resBorrowKeep _ _ _ hw => exact .of_envWrite hw
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      exact (Env.ShapeBack.of_envWrite hw₀).trans (.of_envWrite hw₁)
  | resBorrowCyclic _ _ _ _ _ _ _ _ _ _ _ hw => exact .of_envWrite hw
  | cyclicResBorrow _ _ _ _ _ _ hw₀ hw₁ =>
      exact (Env.ShapeBack.of_envWrite hw₀).trans (.of_envWrite hw₁)
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact .of_envWrite hw
  | cyclicResBorrowKeep _ _ _ hw => exact .of_envWrite hw
  | activatedResBorrow _ _ _ hw => exact .of_envWrite hw
  | resLoanKeep _ _ _ hw => exact .of_envWrite hw
  | activatedResLoan _ _ _ hw => exact .of_envWrite hw
  | enlargeCyclicSets h => exact .of_enlargeCyclicSets h

/-- `Reorg-EndLifetimes` keeps the binders and the current frame's length. -/
theorem Env.ShapeBack.of_reorgEnd {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd D Δ Ξ Ω Ω') : Env.ShapeBack Ω Ω' := by
  induction h with
  | refl => exact Env.ShapeBack.refl _
  | tail _ hlast ih => exact ih.trans (.of_directReorgEnd hlast)

/-- Every named root of the current frame of `Ω` is endable in the phase context (BC's premise of
    a lifetime-ending phase; it fails only at the relaxed `End {γ}` of Eval-CallPtr-Body-Return,
    whose hard-covered roots need not be endable). -/
def Env.NamedRootsEndable (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
    v.Endable D Δ Ξ

/-- The facts of a state of a checked trace ending in the reorganization invariant, in the phase
    context `Ξ`: well-formed in `Ξ`, its anonymous bindings droppable in `Ξ`, and `Ξ` its own
    hidden extension. -/
theorem ReorgEnd.Checked.stateFacts {Δ : TyVarCtx} {Ξ : BC.LftCtx} {u Ω_f : Env}
    (hu : ReorgEnd.Checked D Δ Ξ u Ω_f) {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω'_r : BC.Env} (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hΞf : Ξ = Env.hctx (Γ.kill Alpha) Ω_f) :
    Env.WellFormed D Δ Ξ u true ∧ Env.AnonDroppable D Δ Ξ u ∧ Env.hctx Ξ u = Ξ := by
  have hof : ∀ {t : Env} {Γ₀ : BC.LftCtx} {A₀ : Finset Lifetime} {Ω_r : BC.Env},
      Ξ = Env.hctx (Γ₀.kill A₀) t → Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r t →
      Env.WellFormed D Δ Ξ t true ∧ Env.AnonDroppable D Δ Ξ t ∧ Env.hctx Ξ t = Ξ := by
    intro t Γ₀ A₀ Ω_r heq hri
    refine ⟨?_, heq ▸ hri.anonDroppable, by rw [heq]; exact Env.hctx_idem _ _⟩
    rw [heq]
    exact hri.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hri.hiddenWf A₀)
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨c, ⟨-, -, -, Γ₀, A₀, Ω_r, heq, hri⟩, -⟩
  · exact hof hΞf hinvf
  · exact hof heq hri

/-- **The facts of a state of the phase's run** (m44): `ReorgEnd.Checked.stateFacts` at a state
    of the run, its phase witness, and the run-carried facts (the run's `outer_revealed_covered`
    in its fixed-exemption form, `outer_frozen`, no visible outer cycle entry), from the simulation
    invariant at the phase start through the batch and the checked trace (as `ReorgEnd.orc_run`). -/
theorem ReorgEnd.Checked.stateFactsM44 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b x Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans (hpre.trans hpost).toReorgEnd
  have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
    (ReorgEnd.hctx_eq htr).symm
  obtain ⟨hwf, hanon, hid⟩ := hpost.stateFacts hinvf hΞf
  refine ⟨hwf, hanon, hid, ?_, ?_⟩
  · rcases Relation.ReflTransGen.cases_head hpost with rfl |
      ⟨c, ⟨-, -, -, Γ₀, A₀, Ω_r, heq, hri⟩, -⟩
    · exact ⟨Γ, Alpha, Ω'_r, hΞf, hinvf⟩
    · exact ⟨Γ₀, A₀, Ω_r, heq, hri⟩
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
  have hF : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω :=
    (show Env.OuterFrozen Γ Ω by
      simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen).stored
  have hfl : ∀ a ∈ (Env.hctx Γ Ω).frozen, a ∈ Γ.frozen ∨ a ∈ Ω.hidden := fun a ha =>
    (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
      fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have h0K : Env.OuterRevealedCovered D Δ (Γ.kill Alpha) Ω := by
    have heq := Env.hctx_killSet_filter (Ω := Ω) hhw.not_live hgroup hup hup_live
    have hle' : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
      heq ▸ BC.Ctx.Le.killSet_self _ _
    exact h0.of_outFrames (fun p hp => hp) (by rw [hgroup.killSet_frozen])
      (fun a ha => .inl ha) hle'
  obtain ⟨hob, hFb, hCb, hhb⟩ := ShrEnvEnd.outerRevealedCoveredAt hgroup hbatch hF
    hcc.outerCycleFree (fun _ => Iff.rfl) (h0K.at hcc)
    hwfΩ.toWellFormed.variantsWf hsb (hfl := hfl)
  obtain ⟨ho, hFx, hCx, hhx⟩ :=
    ReorgEnd.Checked.outerRevealedCoveredAt hgroup hpre hFb hCb hhb hob (hfl := hfl)
  refine ⟨Γ.kill Alpha, Env.hctx Γ Ω, Ω.hidden, ho, hhx, Env.frozen_subset_hctx _ _, hFx, hCx,
    fun a ha => ?_⟩
  rcases hfl a ha with h | h
  · exact (Env.hctx_live_mem_iff _ _ a).2 (.inl (hgroup.frozen_live h))
  · exact (Env.hctx_live_mem_iff _ _ a).2 (.inr h)

/-- **`outer_frozen` in the phase start's context at every state of the run** (m212's run fact
    `hOF`, m223A): the step `hF`/`hFx` of `ReorgEnd.Checked.stateFactsM44`, which
    `Env.RunFactsM44` forgets (it keeps only `∃ Γf, … ∧ Γf.frozen ⊆ Ξ.live`). Only the prefix of
    the run is needed. -/
theorem ReorgEnd.Checked.outerFramesFrozen_m223A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b x : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x) :
    Env.OuterFramesFrozen (Env.hctx Γ Ω) x := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have h0 : Env.OuterRevealedCovered D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
  have hF : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω :=
    (show Env.OuterFrozen Γ Ω by
      simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen).stored
  have hfl : ∀ a ∈ (Env.hctx Γ Ω).frozen, a ∈ Γ.frozen ∨ a ∈ Ω.hidden := fun a ha =>
    (Finset.mem_union.mp (show a ∈ Γ.frozen ∪ Env.frz Γ Ω from ha)).imp id
      fun h => List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  have h0K : Env.OuterRevealedCovered D Δ (Γ.kill Alpha) Ω := by
    have heq := Env.hctx_killSet_filter (Ω := Ω) hhw.not_live hgroup hup hup_live
    have hle' : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
      heq ▸ BC.Ctx.Le.killSet_self _ _
    exact h0.of_outFrames (fun p hp => hp) (by rw [hgroup.killSet_frozen])
      (fun a ha => .inl ha) hle'
  obtain ⟨hob, hFb, hCb, hhb⟩ := ShrEnvEnd.outerRevealedCoveredAt hgroup hbatch hF
    hcc.outerCycleFree (fun _ => Iff.rfl) (h0K.at hcc)
    hwfΩ.toWellFormed.variantsWf hsb (hfl := hfl)
  exact (ReorgEnd.Checked.outerRevealedCoveredAt hgroup hpre hFb hCb hhb hob (hfl := hfl)).2.1

/-- **The `⊥`-image case of the TC-K residual** (round 33b, G19-K at the state `u` itself, on every
    slice): a mutable borrow reached by forgettability — from an anonymous binding, or below a
    forgettability source (a bottom, a virtual or cyclic reserved loan, the non-reserved view of a
    reserved loan) along forgettability steps — has its kill-form in the phase context, by the
    source's forgettability (`Env.ForgetRoute.mutBorrow_kill`) at the well-formedness of `u` in `Ξ`. -/
theorem ReorgEnd.Checked.forgetRoute_killForm {Δ : TyVarCtx} {Ξ : BC.LftCtx} {u Ω_f : Env}
    (hu : ReorgEnd.Checked D Δ Ξ u Ω_f) {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω'_r : BC.Env} (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hΞf : Ξ = Env.hctx (Γ.kill Alpha) Ω_f) {π : Path} (hfr : u.ForgetRoute π)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨hwf, hanon, hid⟩ := hu.stateFacts hinvf hΞf
  have hanon' : Env.AnonDroppable D Δ (Env.hctx Ξ u) u := by
    rw [hid]
    exact hanon
  have h := Env.ForgetRoute.mutBorrow_kill hwf hanon' hfr hr
  rw [hid] at h
  exact h

open Classical in
/-- **G19, the dead-view subjects at the entry** (round 33, `reports/bc3-atk-g19.md` §3 (b)): below
    a caller root left non-endable at the relaxed `End {γ}`, a mutable borrow whose LLBCα view is
    dead in `Γ₀^Ω` (`Γ₀ = Γ.freshBelow γ`) has its kill-form in the phase context
    `kill(Γ₀, {γ})^Ω`: G19-D of the provenance (`ReorgEnd.CallPtrProv.hdead`), transported along
    `Γ₀^Ω ≤ kill(Γ₀, {γ})^Ω` (`Env.hctx_le_mono`). -/
theorem ReorgEnd.CallPtrProv.deadView_killForm {Δ : TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {Ω : Env} {π_d : Path} {v_out : Value} {τ'_out : BC.Ty}
    (hp : ReorgEnd.CallPtrProv D Δ Γ γ Ω π_d v_out τ'_out)
    (hX : ∀ x ∈ Ω.hidden, x ∉ (Γ.freshBelow γ).live)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ ((Γ.freshBelow γ).kill {γ}).live)
    {ρ : Path} {x : String} {r₀ : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.curFrame.bindings[ρ.pos]? = some (.named x, r₀))
    (hne : ¬ r₀.Endable D Δ (Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω))
    (hr : EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hd : BC.LftDead (Env.hctx (Γ.freshBelow γ) Ω) α) :
    HasType D Δ ((Env.hctx ((Γ.freshBelow γ).kill {γ}) Ω).killOpt α) ∅ w τ_p :=
  HasType.mono (BC.Ctx.Le.kill (Env.hctx_le_mono (BC.Ctx.Le.killSet_self _ _) hX
    (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)) α)
    (hp.hdead ρ x r₀ ℓ α₀ α τ_p_0 τ_p w hb hne hr hd)

/-- Proof-only: **the G19 wiring of a subject** (round 35b): the phase is the relaxed `End {γ}`
    of Eval-CallPtr-Body-Return (`Γ = Γc.freshBelow γ`, `Alpha = {γ}`) with its CallPtr
    provenance, the written output `v_out` is still at its destination in `u`, and the subject's
    path runs below it. -/
def ReorgEnd.G19Wired (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω u : Env) (π : Path) : Prop :=
  ∃ (Γc : BC.LftCtx) (γ : Lifetime) (π_d : Path) (v_out : Value) (τ'_out : BC.Ty)
    (S : PathElems), Γ = Γc.freshBelow γ ∧ Alpha = {γ} ∧
    ReorgEnd.CallPtrProv D Δ Γc γ Ω π_d v_out τ'_out ∧ EnvRead u π_d v_out ∧
    π.pos = π_d.pos ∧ π.projs = π_d.projs ++ S

/-- Proof-only: **the open G19 shapes** (round 35b): the subject is not wired
    (`ReorgEnd.G19Wired`) with a hidden initial lifetime unprotected in the phase, or it lies, below
    the written output, under a `Value.G19Stop` node of its path (a `var` payload, a cyclic mutable
    borrow, a forgettability source, an existential fold). -/
def ReorgEnd.G19Open (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω u : Env) (π : Path) (α₀ : Lifetime) : Prop :=
  ¬ (ReorgEnd.G19Wired D Δ Γ Alpha Ω u π ∧ α₀ ∈ Ω.hidden ∧
      α₀ ∉ Env.prot (Γ.kill Alpha) Ω) ∨
    ∃ (Γc : BC.LftCtx) (γ : Lifetime) (π_d : Path) (v_out : Value) (τ'_out : BC.Ty)
      (S₁ S₂ : PathElems) (y : Value), Γ = Γc.freshBelow γ ∧ Alpha = {γ} ∧
      ReorgEnd.CallPtrProv D Δ Γc γ Ω π_d v_out τ'_out ∧ EnvRead u π_d v_out ∧
      π.pos = π_d.pos ∧ π.projs = π_d.projs ++ (S₁ ++ S₂) ∧ Read v_out S₁ y ∧ y.G19Stop

/-- **G19 (a) wired into the TC-K residual** (round 35b): a subject of the residual either has its
    kill-form — when it is wired below the written output with a hidden unprotected initial
    lifetime and its path from the output is a `Value.TypedPath`
    (`ReorgEnd.CallPtrProv.read_killForm_or_stop`, the output and the subject well-formed in the
    phase context at `u`, `ReorgEnd.Checked.stateFacts`) — or is in an open G19 shape
    (`ReorgEnd.G19Open`). -/
theorem ReorgEnd.g19Open_or_killForm {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) {u : Env}
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ReorgEnd.G19Open D Δ Γ Alpha Ω u π α₀ ∨
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  by_cases hW : ReorgEnd.G19Wired D Δ Γ Alpha Ω u π ∧ α₀ ∈ Ω.hidden ∧
      α₀ ∉ Env.prot (Γ.kill Alpha) Ω
  · obtain ⟨⟨Γc, γ, π_d, v_out, τ'_out, S, rfl, rfl, hp, hru, hpos, hprojs⟩, hα₀, hprot⟩ := hW
    have htrace : ReorgEnd D Δ (Env.hctx ((Γc.freshBelow γ).kill {γ}) Ω) Ω Ω_f :=
      (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
    obtain ⟨hwfu, -, hid⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
    obtain ⟨Α, hwo⟩ := hwfu.wellFormed_read_hctx hru
    obtain ⟨Αs, hws⟩ := hwfu.wellFormed_read_hctx hr
    rw [hid] at hwo hws
    have hπ : π = ⟨π_d.pos, π_d.projs ++ S⟩ := by
      cases π
      simp only at hpos hprojs
      rw [hpos, hprojs]
    subst hπ
    have hhw : Env.HiddenWf (Γc.freshBelow γ) Ω := by
      simpa [Env.consAnonList] using hinv.hiddenWf
    rcases hp.read_killForm_or_stop hwfu.declsWf hhw.2.1 hwo
        (EnvRead.read_below_g19 hru hr) hα₀ hprot hws.1 with hk | ⟨S₁, S₂, y, hS, hy, hst⟩
    · exact .inr hk
    · exact .inl (.inr ⟨Γc, γ, π_d, v_out, τ'_out, S₁, S₂, y, rfl, rfl, hp, hru, rfl,
        by rw [hS], hy, hst⟩)
  · exact .inl (.inl hW)

/-- **Class kill-forms across the batch of hard shared borrows** (any class stable backwards along a
    write). -/
theorem Env.ClassKillFormsH.shrEnvEnd {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {Ω Ω' : Env}
    (hsteps : ShrEnvEnd Ξ Ω Ω') (hO : Env.ClassKillFormsH D Δ Ξ H C Ω)
    (hvw : Env.VariantsWf D Δ Ω) (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hC : ∀ {s t : Env} {π : Path} {nv : Value}, EnvWrite s π nv t →
      Env.ClassBackM231 C s t) :
    Env.ClassKillFormsH D Δ Ξ H C Ω' := by
  induction hsteps with
  | refl => exact hO
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          refine ih.write_leaf hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
            (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (ShrEnvEnd.variantsWf hprefix hvw) (hC hw)
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (hd.leDead hle)) (.reflOld rfl)

/-! ### Route K for the FKS-subject class of the TC-K residual (round 54) -/

/-- The chain exemption read through the folds hiding each lifetime of the chain (m222I's
    `ksClassS_start_iff`). -/
theorem Env.ifhChain_iff_m231B (Ω : Env) (π : Path) (α₀ : Lifetime) :
    Ω.InsideFoldedHidingChain π α₀ ↔
      ∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω.InsideFoldedHiding π η := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, h1, h2, h3, h4 | ⟨η, h4, hη⟩⟩
    · exact ⟨α₀, Finset.mem_insert_self _ _, π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, h1, h2, h3, h4⟩
    · exact ⟨η, Finset.mem_insert_of_mem hη, π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, h1, h2, h3,
        h4⟩
  · rintro ⟨η, hη, π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, h1, h2, h3, h4⟩
    refine ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, h1, h2, h3, ?_⟩
    rcases Finset.mem_insert.mp hη with rfl | hη
    · exact .inl h4
    · exact .inr ⟨η, h4, hη⟩

/-- Proof-only (round 54, Route K, `reports/bc3-inv-subjcover.md` §2.1): **the FKS-subject class
    of the phase start `Ω₀`**: a borrow whose initial lifetime is hidden and unprotected at `Ω₀`, or
    which lies outside the current frame of `Ω₀` with an initial lifetime neither frozen nor hidden,
    at a position not inside a folded value hiding its chain (FKS v2's first conjunct).
    **m231B (m222I's `KSClassS_m222I`)**: the fold exemption is read on the RUN STATE `u` (the folds of
    `u` hiding `α₀` or a lifetime of its chain at `Ω₀`), no longer on the phase start at a path of the
    run state — a give-back or a cyclic conversion renames a member's path, and the start's reading
    then made a member exempt at its source path a member at its target path (crates S1F, S4 of
    `reports/bc3-wI-m222.md`). At the phase start it is the former class (`ReorgEnd.KSClass.start_iff_m231B`);
    along the run it is closed backwards at every path whose hiding folds are kept
    (`ReorgEnd.KSClass.back_m231B`). -/
def ReorgEnd.KSClass (Γ : BC.LftCtx) (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨
      (Ω₀.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω₀.hidden.toFinset ∧
        ∀ a, α = some a → a ∉ Ω₀.hidden.toFinset)) ∧
    ¬ ∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), u.InsideFoldedHiding π η

/-- The chain exemption at a state from the exemption read through the folds (m231B). -/
theorem Env.not_ifhChain_m231B {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : ¬ ∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω.InsideFoldedHiding π η) :
    ¬ Ω.InsideFoldedHidingChain π α₀ :=
  fun hc => h ((Env.ifhChain_iff_m231B Ω π α₀).mp hc)

/-- At the phase start the restated class reads the chain exemption of the start. -/
theorem ReorgEnd.KSClass.start_iff_m231B (Γ : BC.LftCtx) (Ω₀ : Env) (π : Path) (α₀ : Lifetime)
    (o : Option Lifetime) :
    ReorgEnd.KSClass Γ Ω₀ Ω₀ π α₀ o ↔ (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨
      (Ω₀.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω₀.hidden.toFinset ∧
        ∀ a, o = some a → a ∉ Ω₀.hidden.toFinset)) ∧
    ¬ Ω₀.InsideFoldedHidingChain π α₀ := by
  unfold ReorgEnd.KSClass
  rw [Env.ifhChain_iff_m231B]

/-- The restated class is closed backwards along any pair of states, at every path whose hiding
    folds are kept. -/
theorem ReorgEnd.KSClass.back_m231B (Γ : BC.LftCtx) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.KSClass Γ Ω₀) x y :=
  fun _ _ _ hg h => ⟨h.1, fun ⟨η, hη, hi⟩ => h.2 ⟨η, hη, hg η hi⟩⟩

/-- Proof-only (round m376A, KSClass-FD of `reports/bc3-wI-m369.md` cp. 3): **Route K's class with
    `hcls`'s dead-view override** — `ReorgEnd.KSClass` whose fold exemption (a fold of the run
    state `u` hiding `α₀` or a lifetime of its chain) is lifted at a view that is DEAD in the phase
    context `kill(Γ, Α)^Ω₀` with `α₀` live there (the T-cur clause of `Env.FrozenKillStepsKeep`,
    read by the residue's class `hcls`). It contains `ReorgEnd.KSClass`
    (`ReorgEnd.KSClassFD_m376A.of_ksClass`) and the U-fd subjects of `hcls` (fold-exempt, dead
    view). A separate class (not a new definition of `ReorgEnd.KSClass`) because the override
    reads the dying set `Α`, which `ReorgEnd.KSClass` does not take, and its other readers
    (`ContainerCover`, `ViewFact99/112`, `GvM19`, `SlotClassM11`, `ResProvM13`,
    `VarPayloadClassM42`) keep their class. At the phase start the override is vacuous
    (`Env.mutBorrow_current_weak`: the view of a hidden unprotected borrow is `∅`, `α₀` or a chain
    lifetime, all live; a non-hidden `α₀` is in no fold hiding its chain), along the run it is
    static, and at a landing the dead view is handled by the N-form give-back forms (outer) or
    (N-α) (current frame). -/
def ReorgEnd.KSClassFD_m376A (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => (α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀ ∨
      (Ω₀.OutsideCurFrame π ∧ α₀ ∉ Γ.frozen ∪ Ω₀.hidden.toFinset ∧
        ∀ a, α = some a → a ∉ Ω₀.hidden.toFinset)) ∧
    (¬ (∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), u.InsideFoldedHiding π η) ∨
      (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω₀) α ∧
        BC.LftLive (Env.hctx (Γ.kill Alpha) Ω₀) α₀))

/-- Route K's class is in its dead-view extension (m376A). -/
theorem ReorgEnd.KSClassFD_m376A.of_ksClass {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ u : Env} {π : Path} {α₀ : Lifetime} {α : Option Lifetime}
    (h : ReorgEnd.KSClass Γ Ω₀ u π α₀ α) : ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀ u π α₀ α :=
  ⟨h.1, .inl h.2⟩

/-- A member of the extension off the override is a member of Route K's class (m376A). -/
theorem ReorgEnd.KSClassFD_m376A.ksClass_of_not {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ u : Env} {π : Path} {α₀ : Lifetime} {α : Option Lifetime}
    (h : ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀ u π α₀ α)
    (hn : ¬ (∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), u.InsideFoldedHiding π η)) :
    ReorgEnd.KSClass Γ Ω₀ u π α₀ α :=
  ⟨h.1, hn⟩

/-- The extension is closed backwards at every path whose hiding folds are kept (m376A: the
    override reads neither the state nor the path). -/
theorem ReorgEnd.KSClassFD_m376A.back (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀) x y :=
  fun _ _ _ hg h => ⟨h.1, h.2.imp_left fun hn ⟨η, hη, hi⟩ => hn ⟨η, hη, hg η hi⟩⟩

/-- MutableBorrow-Keep for the extension (m376A): a member at the view `∅` is off the override,
    so a member at any view before the step. -/
theorem ReorgEnd.KSClassFD_m376A.keep (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ x y : Env)
    (ρ : Path) (α₀ : Lifetime) (α : Option Lifetime)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω₀) α)
    (g : ∀ η, x.InsideFoldedHiding ρ η → y.InsideFoldedHiding ρ η)
    (h : ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀ y ρ α₀ none) :
    ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀ x ρ α₀ α := by
  rcases h with ⟨h1, hn | ⟨hne, -⟩⟩
  · refine ⟨h1.imp_right (fun ⟨ho, hnf, _⟩ => ⟨ho, hnf, ?_⟩),
      .inl fun ⟨η, hη, hi⟩ => hn ⟨η, hη, g η hi⟩⟩
    rintro a rfl hm
    exact Env.hctx_not_dead_of_hidden (List.mem_toFinset.mp hm) hd
  · exact absurd rfl hne

/-- Enlarging cyclic sets keeps the length of the current frame (m45). -/
theorem EnlargeCyclicSets.curFrameLen_m45 {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction h with
  | refl => rfl
  | tail _ hlast ih =>
      cases hlast with
      | mutable _ _ _ _ hw₀ hw₁ =>
          rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length, ih]
      | reserved _ _ _ _ hw₀ hw₁ =>
          rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length, ih]

/-- **A runtime step of `Reorg-EndLifetimes` keeps the length of the current frame** (m45). -/
theorem DirectReorgEnd.curFrameLen_m45 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hs : DirectReorgEnd D Δ Ξ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hs with
  | deadMutBorrow _ hw => exact hw.curFrame_bindings_length
  | pinnedMutBorrowReset _ _ hw => exact hw.curFrame_bindings_length
  | deadShrBorrow _ hw => exact hw.curFrame_bindings_length
  | shrBorrowKeep _ _ _ hw => exact hw.curFrame_bindings_length
  | shrBorrowKill _ _ hw => exact hw.curFrame_bindings_length
  | shrLoan _ _ hw => exact hw.curFrame_bindings_length
  | mutBorrowKeep _ _ _ hw => exact hw.curFrame_bindings_length
  | mutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length]
  | virtualMutLoan _ _ _ _ _ _ hw => exact hw.curFrame_bindings_length
  | fakeMutLoan _ _ hw => exact hw.curFrame_bindings_length
  | cyclicMutBorrowKeep _ hw => exact hw.curFrame_bindings_length
  | cyclicMutLoan _ _ hw => exact hw.curFrame_bindings_length
  | mutBorrowCyclic _ _ _ _ _ hw => exact hw.curFrame_bindings_length
  | pinnedMutBorrowKill _ _ _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length]
  | pinnedMutBorrowCyclic _ _ _ _ _ hw => exact hw.curFrame_bindings_length
  | cyclicMutBorrow _ _ _ hw₀ _ _ _ hw₁ =>
      rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length]
  | resBorrowKeep _ _ _ hw => exact hw.curFrame_bindings_length
  | resBorrowActivate _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw₀ hw₁ =>
      rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length]
  | resBorrowCyclic _ _ _ _ _ _ _ _ _ _ _ hw => exact hw.curFrame_bindings_length
  | cyclicResBorrow _ _ _ _ _ _ hw₀ hw₁ =>
      rw [hw₁.curFrame_bindings_length, hw₀.curFrame_bindings_length]
  | cyclicResBorrowMutReturn _ _ _ _ _ _ _ _ _ _ hw => exact hw.curFrame_bindings_length
  | cyclicResBorrowKeep _ _ _ hw => exact hw.curFrame_bindings_length
  | activatedResBorrow _ _ _ hw => exact hw.curFrame_bindings_length
  | resLoanKeep _ _ _ hw => exact hw.curFrame_bindings_length
  | activatedResLoan _ _ _ hw => exact hw.curFrame_bindings_length
  | enlargeCyclicSets h => exact h.curFrameLen_m45

/-- A checked run keeps the length of the current frame (m45). -/
theorem ReorgEnd.Checked.curFrameLen_m45 {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (h : ReorgEnd.Checked D Δ Ξ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction h with
  | refl => rfl
  | tail _ hlast ih => rw [hlast.2.2.1.curFrameLen_m45, ih]

/-- The shared-borrow batch keeps the length of the current frame (m45). -/
theorem ShrEnvEnd.curFrameLen_m45 {Ξ : BC.LftCtx} {Ω Ω' : Env} (h : ShrEnvEnd Ξ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction h with
  | refl => rfl
  | tail _ hlast ih =>
      cases hlast with
      | kill _ _ hw => rw [hw.curFrame_bindings_length, ih]

/-- Proof-only (round 55): **the reachable-state facts of the phase's run used by the class's
    moving steps** (K4's leaf): `outer_revealed_covered` in `kill(Γ, Α)` and the phase context
    (`ReorgEnd.orc_run`); m45: and the length of the phase start's current frame
    (`ReorgEnd.ksReach_run_m45`). -/
def ReorgEnd.KSReach (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω : Env) (s : Env) : Prop :=
  Env.OuterRevealedCovered D Δ (Γ.kill Alpha) s ∧
    Env.hctx (Γ.kill Alpha) s = Env.hctx (Γ.kill Alpha) Ω ∧
    s.curFrame.bindings.length = Ω.curFrame.bindings.length

/-- **Every state of the phase's run is reached** (m45): `ReorgEnd.orc_run` with the length of the
    current frame, kept by the batch and the trace. -/
theorem ReorgEnd.ksReach_run_m45 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {s' : Env}
    (h : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s') :
    ReorgEnd.KSReach D Δ Γ Alpha Ω s' :=
  ⟨(ReorgEnd.orc_run hinv hgroup hup_live hbatch h).1, (ReorgEnd.orc_run hinv hgroup hup_live hbatch h).2,
    h.curFrameLen_m45.trans hbatch.curFrameLen_m45⟩

/-- **A place in the current frame of a step's target is in the phase start's current frame**
    (m45): the run (`ReorgEnd.KSReach`) and the step's writes (`hlen`) keep the current frame's
    length, so every position below such a place is in the current frame of both. -/
theorem ReorgEnd.KSReach.curFrame_m45 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω s t : Env} (hR : ReorgEnd.KSReach D Δ Γ Alpha Ω s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length) {π : Path}
    (hin : ¬ t.OutsideCurFrame π) (S : PathElems) :
    ¬ Ω.OutsideCurFrame (π ++ S) ∧ ¬ t.OutsideCurFrame (π ++ S) := by
  unfold Env.OutsideCurFrame at hin ⊢
  simp only [Path.append_pos]
  refine ⟨?_, hin⟩
  rw [← hR.2.2, ← hlen]
  exact hin

/-- Proof-only (round 54): **G-V, the entry kill-steps at a view other than the initial
    lifetime** (`reports/bc3-inv-subjcover.md` §2.4, inv-walk2 RB-2): FKS v2 gives a member of the
    class its full form (view `∅`) and its kill-step at `α₀`; at a view `a ≠ α₀` the kill-step at
    `a` is this named gap (P2-K covers the protected outer case only). -/
def ReorgEnd.EntryViewForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    ReorgEnd.KSClass Γ Ω Ω π α₀ (some a) → a ≠ α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **The class kill-forms at the phase start** (Route K's entry): FKS v2's first conjunct gives
    the full form at view `∅` and the kill-step at `α₀`, lifted to `kill(Γ, Α)^Ω`; the other views
    are G-V (`hGV`). -/
theorem ReorgEnd.ksClass_entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hGV : ReorgEnd.EntryViewForms D Δ Γ Alpha Ω) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClass Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  have hm := hfks2.1 π ℓ α₀ α τ_p_0 τ_p w
    ⟨hr, hnv.resolve_right id, hc.1.imp_right (fun ⟨ho, hn, _⟩ => ⟨ho, hn⟩),
      ((ReorgEnd.KSClass.start_iff_m231B Γ Ω π α₀ α).mp hc).2⟩
  cases α with
  | none =>
      have h := hm.1 (.inl rfl)
      unfold HasType at h ⊢
      exact h.mono hle
  | some a =>
      by_cases ha : a = α₀
      · subst ha
        have h := hm.2 (Option.some_ne_none _)
        unfold HasType at h ⊢
        exact h.mono (hle.kill (some a))
      · exact hGV π ℓ α₀ a τ_p_0 τ_p w hr (hnv.resolve_right id) hc ha

/-- Proof-only (m17): **the filter of Route K's hidden-unprotected part**: hidden and unprotected
    at the phase start `Ω₀`. With it, Route K's carry follows the members of that part through a
    visible interval (gap G1, `reports/bc3-atk-g1g2-m16.md` §2). -/
def ReorgEnd.KSHidM17 (Γ : BC.LftCtx) (Ω₀ : Env) : Lifetime → Prop :=
  fun a => a ∈ Ω₀.hidden.toFinset \ Env.prot Γ Ω₀

/-- The current-frame positions of the phase start `Ω` whose root is anonymous or in `S` (the
    binders are kept along the run, `Env.ShapeBack`): the landing positions where Route K's rest is
    closed by the state (round m371A). -/
def ReorgEnd.EvRootPos_m371A (Ω : Env) (S : Set Nat) (ρ : Path) : Prop :=
  ρ.pos < Ω.curFrame.bindings.length ∧
    ∀ (b : BC.Binder) (r : Value), Ω.bindings[ρ.pos]? = some (b, r) → b = .anon ∨ ρ.pos ∈ S

/-- Proof-only (round m463B, `reports/bc3-wB-m463.md`, item 3): **the entry cover's node lies at a
    VISIBLE path of the root, below an all-live well-formed type** (at `∅`, in the phase context
    `Ξ`). At the CallPtr `End {γ}` it is the destination: the output written at a visible path,
    below the callee's instantiated output type (`hcovP`). It makes the destination region's cover
    at the walk's start a visible dead-good node (G_vis, `ReorgEnd.destCov_m463B`). -/
def ReorgEnd.EntryVis_m463B (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (pos : Nat)
    (Q : PathElems) (Ω : Env) : Prop :=
  ∃ (r c : Value) (T : BC.Ty), Ω.lookup pos = some r ∧ r.VisibleAlong Q ∧ Read r Q c ∧
    BC.Subtype D Δ.toBC Ξ ∅ c.toBC T ∧ T.LiveLifetimes Ξ ∧ T.WellFormed D Δ.toBC

/-- **An entry cover above `π`** (round m380A): a prefix `Q` of `π.projs` at which the phase start
    `Ω` has a cover (`Env.CoverAt_m380A`) whose source is endable in `Γ^Ω` and valid in `Γ` itself
    (hidden-free), the nodes above it being cover nodes in the phase context. At the CallPtr
    `End {γ}` the destination `π_dest` is one (the written `v_out` below `τ_out`). Round m463B: and
    the cover's path is visible, its node below an all-live WF type (`ReorgEnd.EntryVis_m463B`). -/
def ReorgEnd.EntryCovered_m380A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (π : Path) : Prop :=
  ∃ Q P, π.projs = Q ++ P ∧
    Env.CoverAt_m380A D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden))
      (Env.hctx (Γ.kill Alpha) Ω) π.pos Q Ω ∧
    ReorgEnd.EntryVis_m463B D Δ (Env.hctx (Γ.kill Alpha) Ω) π.pos Q Ω

/-- **The landing positions closed by the state** (round m380A): a position of
    `ReorgEnd.EvRootPos_m371A` (anonymous root or root of `S`), or a current-frame position below an
    entry cover (`ReorgEnd.EntryCovered_m380A`; the cover is carried to the landing state,
    `ReorgEnd.ksCover_form_m380A`). -/
def ReorgEnd.EvCovPos_m380A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (S : Set Nat) (ρ : Path) : Prop :=
  ReorgEnd.EvRootPos_m371A Ω S ρ ∨
    (ρ.pos < Ω.curFrame.bindings.length ∧ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω ρ)

/-- **Route K's entry with the filter** (m17): at the phase start, a member of the FKS-subject
    class that is visible has no hidden unprotected initial lifetime (`hidden_pinned`, through
    `Value.VisibleAlong.initLfts_mb_m17`), so the filtered kill-forms are the non-visible ones
    (`ReorgEnd.ksClass_entry`). -/
theorem ReorgEnd.ksClass_entryH_m17 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hGV : ReorgEnd.EntryViewForms D Δ Γ Alpha Ω) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSHidM17 Γ Ω)
      (ReorgEnd.KSClass Γ Ω) Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  by_cases hv : Ω.VisiblePath π
  · exfalso
    have hH : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := hnv.resolve_left (not_not.mpr hv)
    obtain ⟨x, v, hb, hva⟩ := hv
    obtain ⟨b, v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb'
    cases hb'
    have hpin : Env.HiddenPinned Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenPinned
    have hmem : (BC.Binder.named x, v) ∈ Ω.bindings := List.mem_of_getElem? hb
    exact (Finset.mem_sdiff.mp hH).2 (hpin x v hmem
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hH).1, hva.initLfts_mb_m17 hrv⟩))
  · exact ReorgEnd.ksClass_entry hinv hup_live hGV π ℓ α₀ α τ_p_0 τ_p w hr (.inl hv) hc

/-- **Route K's entry at the dead-view extension** (round m376A): the override is vacuous at the
    phase start — a hidden unprotected `α₀` has its view `∅`, `α₀` or a chain lifetime
    (`Env.mutBorrow_current_weak`), all live in the phase context; a non-hidden `α₀` is in no fold
    hiding its chain — so a member is a member of `ReorgEnd.KSClass` (`ReorgEnd.ksClass_entryH_m17`). -/
theorem ReorgEnd.ksClassFD_entryH_m376A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hGV : ReorgEnd.EntryViewForms D Δ Γ Alpha Ω) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSHidM17 Γ Ω)
      (ReorgEnd.KSClassFD_m376A Γ Alpha Ω) Ω := by
  classical
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  by_cases hex : ∃ η ∈ insert α₀ (Env.chain Ω α₀), Ω.InsideFoldedHiding π η
  · exfalso
    obtain ⟨hcl, hn | ⟨hne, hd, -⟩⟩ := hc
    · exact hn hex
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
    rcases hcl with hh | ⟨-, hn, -⟩
    · obtain ⟨hhid, hnp⟩ := Finset.mem_sdiff.mp hh
      have hα₀ : α₀ ∈ Ω.hidden := List.mem_toFinset.mp hhid
      have hlive : ∀ x, x ∈ Ω.hidden → ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some x) :=
        fun x hx hdx => hdx.not_live ((Env.hctx_live_mem_iff _ _ x).2 (.inr hx))
      rcases Env.mutBorrow_current_weak hwf hhw hr hα₀ with rfl | rfl | ⟨x, rfl, hx⟩ | hp
      · exact hne rfl
      · exact hlive α₀ hα₀ hd
      · exact hlive x (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1) hd
      · exact hnp hp
    · obtain ⟨η, hη, π_f, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hm⟩ := hex
      have hα₀ : α₀ ∉ Ω.hidden := fun h =>
        hn (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
      rw [Env.chain_eq_empty_of_not_hidden hα₀] at hη
      obtain rfl : η = α₀ := by simpa using hη
      exact hα₀ (EnvRead.hidden_subset hrf η (by simp [Value.hidden, hm]))
  · exact ReorgEnd.ksClass_entryH_m17 hinv hup_live hGV π ℓ α₀ α τ_p_0 τ_p w hr hnv
      (hc.ksClass_of_not hex)

/-- **Route K along the phase for a class read at the phase start** (rounds 54–55; the class
    reads neither the state nor the view): the class kill-forms at every state of the checked run,
    from the entry (`hentry`), the batch, the lowering steps (`Env.ClassKillForms.step`) and the
    moving steps' landed forms (`hmove`). -/
theorem ReorgEnd.startClassForms_run {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {C : Path → Lifetime → Prop}
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) Ω)
    (hmove : Env.ClassKillFormsMoving D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (fun _ π α₀ _ => C π α₀) (ReorgEnd.KSReach D Δ Γ Alpha Ω)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ _ _ _ _ h => h
  exact Env.ClassKillFormsH.trace (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ h => h) hmove
    hsteps (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hb

/-- **`ReorgEnd.startClassForms_run` with a phase source** (m6): the moving steps' landed forms
    asked at the run's step sources, with their phase witness (`Env.ClassKillFormsH.trace_m6`). -/
theorem ReorgEnd.startClassForms_run_m6 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {C : Path → Lifetime → Prop}
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) Ω)
    (hmove : Env.ClassKillFormsMoving D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (fun _ π α₀ _ => C π α₀) (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ _ _ _ _ h => h
  exact Env.ClassKillFormsH.trace_m6 (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ h => h) hmove
    hsteps (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hb

/-- Proof-only (round 55, Route K, `reports/bc3-inv-subjcover.md` §1.2 OUT-A): **the outer
    protected class of the phase start `Ω₀`** (F-OUT2's class): a borrow outside the current frame
    of `Ω₀`, whose initial lifetime is hidden and protected at `Ω₀` but neither frozen nor
    frozen-reached, not inside a folded value of `Ω₀` hiding its chain. -/
def ReorgEnd.KSClassA (Γ : BC.LftCtx) (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ _ => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden.toFinset ∧ α₀ ∈ Env.prot Γ Ω₀ ∧
    α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω₀ ∧ ¬ ∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), u.InsideFoldedHiding π η

/-- `ReorgEnd.KSClassA`'s exemption at the phase start (m231B). -/
theorem ReorgEnd.KSClassA.start_m231B {Γ : BC.LftCtx} {Ω₀ : Env} {π : Path} {α₀ : Lifetime}
    {o : Option Lifetime} (h : ReorgEnd.KSClassA Γ Ω₀ Ω₀ π α₀ o) :
    ¬ Ω₀.InsideFoldedHidingChain π α₀ :=
  fun hc => h.2.2.2.2 ((Env.ifhChain_iff_m231B Ω₀ π α₀).mp hc)

/-- `ReorgEnd.KSClassA` is closed backwards at every path whose hiding folds are kept (m231B). -/
theorem ReorgEnd.KSClassA.back_m231B (Γ : BC.LftCtx) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.KSClassA Γ Ω₀) x y :=
  fun _ _ _ hg h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun ⟨η, hη, hi⟩ => h.2.2.2.2 ⟨η, hη, hg η hi⟩⟩

/-- Proof-only (round 55): **G-V for OUT-A**, the entry kill-steps of the outer protected class
    at a view other than the initial lifetime (P2-K covers those `a` with `α₀` protected in
    `Γ.kill {a}`; the others are this named gap). -/
def ReorgEnd.EntryViewFormsA (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    ReorgEnd.KSClassA Γ Ω Ω π α₀ (some a) → a ≠ α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **The outer protected class's kill-forms at the phase start** (OUT-A entry): `outer_prot_forms`
    gives the full form at view `∅`, F-OUT2 (`Env.OuterProtKillForms`) the kill-step at `α₀`, both
    lifted to `kill(Γ, Α)^Ω`; the other views are G-V (`hGV`). -/
theorem ReorgEnd.ksClassA_entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hGV : ReorgEnd.EntryViewFormsA D Δ Γ Alpha Ω) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassA Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  have hex : ¬ Ω.InsideFoldedHidingChain π α₀ := hc.start_m231B
  obtain ⟨hout, hh, hp, hfz, hex'⟩ := hc
  cases α with
  | none =>
      have h := hop π ℓ α₀ τ_p_0 τ_p w hr hex hout (hnv.resolve_right id) hh hp hfz
      unfold HasType at h ⊢
      exact h.mono (hle.kill none)
  | some a =>
      by_cases ha : a = α₀
      · subst ha
        have h := hok π ℓ a a τ_p_0 τ_p w hr hex hout (hnv.resolve_right id) hh hp hfz
        unfold HasType at h ⊢
        exact h.mono (hle.kill (some a))
      · exact hGV π ℓ α₀ a τ_p_0 τ_p w hr (hnv.resolve_right id) ⟨hout, hh, hp, hfz, hex'⟩ ha

/-! ### E3's hybrid trace: covered or kill-formed (round m15) -/


/-- Proof-only (m19): **G-V's open part**, the entry kill-steps at a view `a ≠ α₀` for the
    members of KSClass whose initial lifetime is hidden at the phase start. The outer part
    (`α₀` neither hidden nor frozen, outside the current frame) is FKS v2's second conjunct
    (`ReorgEnd.EntryViewForms.of_hidden_m19`); at a live view of `Γ` it is vacuous
    (`ReorgEnd.EntryViewFormsH_m19.of_nonLive_m19`). -/
def ReorgEnd.EntryViewFormsH_m19 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    ReorgEnd.KSClass Γ Ω Ω π α₀ (some a) → a ≠ α₀ → α₀ ∈ Ω.hidden.toFinset →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **G-V from its hidden part** (m19): the outer part of KSClass has its kill-step at its view
    by FKS v2's second conjunct, lifted to `kill(Γ, Α)^Ω`. -/
theorem ReorgEnd.EntryViewForms.of_hidden_m19 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω) : ReorgEnd.EntryViewForms D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h' := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h'
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha
  by_cases hh : α₀ ∈ Ω.hidden.toFinset
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh
  · rcases hc.1 with hc₁ | ⟨hout, hnf, hah⟩
    · exact absurd (Finset.mem_sdiff.mp hc₁).1 hh
    · have hf := hfks2.2 π ℓ α₀ a τ_p_0 τ_p w
        ⟨hr, hnv, hout, hh, hah a rfl, .inr fun hfr => hnf (Finset.mem_union_left _ hfr)⟩
      unfold HasType at hf ⊢
      exact hf.mono (hle.kill (some a))

/-- Proof-only (m19): **G-V-A's open part**, the entry kill-steps of the outer protected class at
    a view `a ≠ α₀` off P2-K's gate (`a` neither hidden nor frozen — P2-K-W since round m278B, no
    protection component; P2-K, `Env.FksViewKillProt`, gives the others,
    `ReorgEnd.EntryViewFormsA.of_rest_m19`). -/
def ReorgEnd.EntryViewFormsAH_m19 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    ReorgEnd.KSClassA Γ Ω Ω π α₀ (some a) → a ≠ α₀ →
    ¬ (a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **G-V-A from its rest** (m19): on P2-K's gate the kill-step at the view is P2-K's
    (`Env.FksViewKillProt`), lifted to `kill(Γ, Α)^Ω`. -/
theorem ReorgEnd.EntryViewFormsA.of_rest_m19 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : ReorgEnd.EntryViewFormsAH_m19 D Δ Γ Alpha Ω) :
    ReorgEnd.EntryViewFormsA D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hp2 : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha
  by_cases hg : a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen
  · obtain ⟨hout, hh, -, -, -⟩ := hc
    have hf := hp2 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh hg.1 hg.2
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))
  · exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hg

/-- **G-V from `fks_view_hid`** (round m114D; formerly `of_unseen_m107B` from F′, before that
    `of_fksVA_m24`, which read `fks_view_all`): the hidden part of KSClass is exactly the gate of
    `Env.FksViewHidUnprot_m112D` (`α₀` hidden and not protected, off the folds hiding its chain),
    which gives the kill-step at the view `a`, lifted to `kill(Γ, Α)^Ω`. (The twin
    `ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m112D` of `ViewFact112.lean` sits downstream.) -/
theorem ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hU : Env.FksViewHidUnprot_m112D D Δ Γ Ω) :
    ReorgEnd.EntryViewFormsH_m19 D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hc ha hh
  rcases hc.1 with hc₁ | ⟨-, hnf, -⟩
  · have hf := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv ha
      (.inl ⟨hh, (Finset.mem_sdiff.mp hc₁).2,
        ((ReorgEnd.KSClass.start_iff_m231B Γ Ω π α₀ _).mp hc).2⟩)
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))
  · exact absurd (Finset.mem_union_right _ hh) hnf

/-- Proof-only (m15, E3's hybrid entry): **every non-visible member of the class `C` at `s` is
    covered in `Θ` or kill-formed in `Ξ`**. A cover gives the kill-form at any view
    (`Env.SubjectCovered.killForm`), so the class's kill-forms follow
    (`Env.CoverOrKillM15.classKillForms_m15`) and are carried by Route K's trace; the covers need
    no carry of their own. -/
def Env.CoverOrKillM15 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ Ξ : BC.LftCtx)
    (C : Env → Path → Lifetime → Option Lifetime → Prop) (s : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead s π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ s.VisiblePath π → C s π α₀ α →
    Env.SubjectCovered D Δ Θ s π ∨ HasType D Δ (Ξ.killOpt α) ∅ w τ_p

/-- **The hybrid entry gives the class's kill-forms** (m15). -/
theorem Env.CoverOrKillM15.classKillForms_m15 {Δ : TyVarCtx} {Θ Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {s : Env} (hD : D.WellFormed)
    (hle : BC.Ctx.Le Θ Ξ) (h : Env.CoverOrKillM15 D Δ Θ Ξ C s) : Env.ClassKillForms D Δ Ξ C s := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  rcases h π ℓ α₀ α τ_p_0 τ_p w hr (hnv.resolve_right id) hc with hcov | hk
  · exact hcov.killForm hD hr hle
  · exact hk

/-- **E3's hybrid trace along a checked run** (m15): a class stable backwards along the steps and
    closed under MutableBorrow-Keep, covered or kill-formed at a state `s` of the run, is kill-formed
    at every later state `u`, given the moving steps' landed forms at the step sources
    (`Env.ClassKillFormsH.trace_m6`). This replaces the cover carry (`ReorgEnd.Checked.coveredRun`)
    for non-visible subjects: its moving residue is the moving kit's. -/
theorem ReorgEnd.Checked.hybridForms_m15 {Δ : TyVarCtx} {Θ Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} (hD : D.WellFormed)
    (hle : BC.Ctx.Le Θ Ξ)
    (hC : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → Env.ClassBackM231 C s t)
    (hkeep : ∀ {s t : Env}, DirectReorgEnd D Δ Ξ s t → ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      (∀ η, s.InsideFoldedHiding ρ η → t.InsideFoldedHiding ρ η) →
      C t ρ α₀ none → C s ρ α₀ α)
    {R : Env → Prop}
    (hmove : Env.ClassKillFormsMoving D Δ Ξ (fun _ => False) C (fun s => R s ∧ Env.PhaseSrcM6 D Δ Ξ s))
    {s u : Env} (hs : ReorgEnd.Checked D Δ Ξ s u)
    (hR : ∀ {s' : Env}, ReorgEnd.Checked D Δ Ξ s s' → R s')
    (h0 : Env.CoverOrKillM15 D Δ Θ Ξ C s) : Env.ClassKillForms D Δ Ξ C u :=
  Env.ClassKillFormsH.trace_m6 hC hkeep hmove hs hR (h0.classKillForms_m15 hD hle)

/-- **E3's hybrid trace for a class read at the phase start** (m15): Route K's
    `ReorgEnd.startClassForms_run_m6` entered from covers or kill-forms at the phase start, with the
    moving steps' landed forms from the moving kit's rest on the covered slots
    (`Env.ClassKillFormsMoving.of_rest_m6`). -/
theorem ReorgEnd.hybridStartForms_run_m15 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {C : Path → Lifetime → Prop}
    (hentry : Env.CoverOrKillM15 D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω)
      (fun _ π α₀ _ => C π α₀) Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ _ => C π α₀) (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ _ => C π α₀) s :=
  ReorgEnd.startClassForms_run_m6 hinv hgroup hup_live hbatch hsteps
    (hentry.classKillForms_m15 hD (BC.Ctx.Le.refl _))
    (Env.ClassKillFormsMoving.of_rest_m6 (K := Γ.kill Alpha) hSl
      (fun _ h => ⟨h.1.1, h.1.2.1, h.2⟩) (fun _ _ _ _ _ h => h) hrest)

/-- **Route K's class carry from the rest, with the run's state facts** (m21): as
    `ReorgEnd.startClassForms_run_m6` composed with `Env.ClassKillFormsMoving.of_rest_m6`, for a
    run whose states have their facts (`Env.StateFactsM21`, e.g. a run ending in the reorganization
    invariant, `ReorgEnd.Checked.stateFacts`): the rest is asked with the facts at the step source
    and target, and only off the target's positions reached by forgettability (origin (c1),
    `Env.ClassLandedOff.nfr_m21`). -/
theorem ReorgEnd.startClassFormsRest_run_m21 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    {C : Path → Lifetime → Prop}
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ _ => C π α₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ _ => C π α₀) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ _ _ _ _ h => h
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1, h.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun _ _ _ _ _ h => h) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ h => h) hmv
    hsteps (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hF hb

/-- **Route K's class carry for a view-dependent class** (m35): `ReorgEnd.startClassFormsRest_run_m21`
    for a class `C π α₀ α` reading the view, given that membership at the dead view `∅` implies it at
    the borrow's earlier view (`hCn`, MutableBorrow-Keep's backward step; vacuous for a class asking a
    view). -/
theorem ReorgEnd.startClassFormsRest_run_m35 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    {C : Path → Lifetime → Option Lifetime → Prop}
    (hCn : ∀ π α₀ α, C π α₀ none → C π α₀ α)
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ α => C π α₀ α) Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ α => C π α₀ α)
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ α => C π α₀ α) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ _ _ _ _ h => h
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1, h.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun _ _ _ _ _ h => h) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ _ _ _ _ h => h)
    (fun _ ρ _ α₀ α _ _ _ _ _ _ h => hCn ρ α₀ α h) hmv
    hsteps (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hF hb

/-- **Route K's class carry for a class reading the state** (m231B): `ReorgEnd.startClassFormsRest_run_m35`
    for a class `C` that reads the run state, closed backwards at every path whose hiding folds are
    kept (`hCb`; `ReorgEnd.KSClass.back_m231B`) and from the dead view `∅` to the borrow's earlier
    view under the same gate (`hCn`, MutableBorrow-Keep's backward step). -/
theorem ReorgEnd.startClassFormsRestS_run_m231B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hCb : ∀ x y, Env.ClassBackM231 C x y)
    (hCn : ∀ x y ρ α₀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α →
      (∀ η, x.InsideFoldedHiding ρ η → y.InsideFoldedHiding ρ η) → C y ρ α₀ none → C x ρ α₀ α)
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) C
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ => hCb _ _
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1.1, h.1.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun _ => hCb _ _) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ => hCb _ _)
    (fun _ ρ _ α₀ α _ _ _ _ hd g h => hCn _ _ ρ α₀ α hd g h) hmv
    hsteps (fun h => ⟨ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h,
      ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch h⟩) hF hb

/-- Proof-only (m35): **O1's class at a non-frozen view**: an outer-frame borrow of the phase
    start `Ω₀` whose initial lifetime is not hidden there and whose view is a non-frozen lifetime.
    FKS v2's second conjunct gives its kill-step at the view at the start
    (`ReorgEnd.ksClassO1_entry_m35`); unlike `ReorgEnd.KSClass`, `α₀` may be frozen. -/
def ReorgEnd.KSClassO1M35 (Γ : BC.LftCtx) (Ω₀ : Env) : Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∉ Ω₀.hidden ∧ ∃ a, α = some a ∧ a ∉ Ω₀.hidden ∧ a ∉ Γ.frozen

/-- **O1's class at the phase start** (m35): FKS v2's second conjunct, in the phase context. -/
theorem ReorgEnd.ksClassO1_entry_m35 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ α => ReorgEnd.KSClassO1M35 Γ Ω π α₀ α) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hα₀, a, rfl, hah, ha⟩ := hc
  have hk := hfks2.2 π ℓ α₀ a τ_p_0 τ_p w
    ⟨hr, hnv.resolve_right id, hout, fun hm => hα₀ (List.mem_toFinset.mp hm),
      fun hm => hah (List.mem_toFinset.mp hm), .inl ha⟩
  unfold HasType at hk ⊢
  exact hk.mono (hle.kill (some a))

/-- Proof-only (m41): **M5's class** (`reports/bc3-atk-lvf.md` §3): an outer-frame borrow of the
    phase start `Ω₀` whose initial lifetime is hidden there and whose view is a lifetime other than
    `α₀`, inside a fold hiding its chain or not. -/
def ReorgEnd.KSClassM41 (Ω₀ : Env) : Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden ∧ ∃ a, α = some a ∧ a ≠ α₀

/-- Proof-only (m41): **the phase-start entry of M5's class inside the folds hiding the chain**:
    FKS-VA without its `¬ InsideFoldedHidingChain` exemption (FKS-VA⁺, `reports/bc3-atk-lvf.md`
    §1.3), at the phase start, for the outer members with a view other than `α₀` that FKS-VA
    exempts. TRUE-argued (vacuous by VF at a sim state, `reports/bc3-atk-viewfact.md` §5);
    not a conjunct: FKS-VA⁺ is a proposal. -/
def ReorgEnd.EntryIFHCM41 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → a ≠ α₀ → Ω.InsideFoldedHidingChain π α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **A view that is dead in the phase context is not frozen** (`BC.NoOutliveFrozen`: the frozen
    lifetimes stay live in `kill(Γ, Α)`). -/
theorem ReorgEnd.dead_not_frozen_m107B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) {a : Lifetime}
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a)) : a ∉ Γ.frozen := fun hf =>
  hd.not_live ((Env.hctx (Γ.kill Alpha) Ω).frozenLive (Env.frozen_subset_hctx _ Ω
    (by rw [hgroup.killSet_frozen]; exact hf)))

/-- Proof-only (round m107B): **M5's class at a non-frozen view** (`ReorgEnd.KSClassM41` with the
    view not frozen in `Γ`). It contains every member a MutableBorrow-Keep step reads (a view dead
    in the phase context is not frozen, `ReorgEnd.dead_not_frozen_m107B`); at a frozen view of an
    outer frame the kill-step at the view is false at reachable states (crate VF2 inside its
    callee, `reports/bc3-wB-m93.md`), and F′ says nothing there. -/
def ReorgEnd.KSClassM41F_m107B (Γ : BC.LftCtx) (Ω₀ : Env) :
    Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden ∧ ∃ a, α = some a ∧ a ≠ α₀ ∧ a ∉ Γ.frozen

/-- **M5's class at the phase start, from F′'s outer half** (round m107B; replaces
    `ReorgEnd.ksClassM41_entry`, which read `fks_view_all`; round m114D: `hU` is the outer half
    `Env.FksViewOuter_m114D` alone, no longer read off the invariant — a hypothesis of the row
    `mbKeepExempt`, deleted round m278B): off the folds hiding the chain, `hU` (an outer borrow, a view that is not
    frozen), lifted to `kill(Γ, Α)^Ω`; inside them the entry `ReorgEnd.EntryIFHCM41`. -/
theorem ReorgEnd.ksClassM41F_entry_m107B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hIF : ReorgEnd.EntryIFHCM41 D Δ Γ Alpha Ω) (hU : Env.FksViewOuter_m114D D Δ Γ Ω) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ α => ReorgEnd.KSClassM41F_m107B Γ Ω π α₀ α) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hh, a, rfl, ha, hnf⟩ := hc
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  by_cases hex : Ω.InsideFoldedHidingChain π α₀
  · exact hIF π ℓ α₀ a τ_p_0 τ_p w hr hnv' hout hh ha hex
  · have hf := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv' (List.mem_toFinset.mpr hh) ha hex hout hnf
    unfold HasType at hf ⊢
    exact hf.mono (hle.kill (some a))

/-- Proof-only (round m107B): **the outer protected class at a view that is not frozen**
    (`ReorgEnd.KSClassA` at the view `∅`, at `α₀`, or at a view not frozen in `Γ`). It contains
    every member a MutableBorrow-Keep step reads and is closed under it
    (`ReorgEnd.dead_not_frozen_m107B`); the frozen views are left out (F′ says nothing there; the
    kill-step at a frozen view of an outer frame is false at reachable states, crate VF2 inside
    its callee). -/
def ReorgEnd.KSClassAF_m107B (Γ : BC.LftCtx) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun s π α₀ α =>
    Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden.toFinset ∧ α₀ ∈ Env.prot Γ Ω₀ ∧
    ¬ (∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), s.InsideFoldedHiding π η) ∧
    ((α = none ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω₀) ∨
     (α = some α₀ ∧ α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω₀) ∨
     (∃ a, α = some a ∧ a ≠ α₀ ∧ a ∉ Γ.frozen ∧ a ∉ Env.frz Γ Ω₀ ∧
       (a ∈ Ω₀.hidden.toFinset → a ∈ Env.prot Γ Ω₀ ∨
         ¬ ∃ η ∈ insert a (Env.chain Ω₀ a), s.InsideFoldedHiding π η)))

/-- `ReorgEnd.KSClassAF_m107B` is closed backwards at every path whose hiding folds are kept
    (m231B). -/
theorem ReorgEnd.KSClassAF_m107B.back_m231B (Γ : BC.LftCtx) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.KSClassAF_m107B Γ Ω₀) x y :=
  fun _ _ _ hg h => ⟨h.1, h.2.1, h.2.2.1, fun ⟨η, hη, hi⟩ => h.2.2.2.1 ⟨η, hη, hg η hi⟩,
    h.2.2.2.2.imp_right (fun h' => h'.imp_right fun ⟨a, ha, hne, hnf, hnfz, hok⟩ =>
      ⟨a, ha, hne, hnf, hnfz, fun hah => (hok hah).imp_right
        fun hn ⟨η, hη, hi⟩ => hn ⟨η, hη, hg η hi⟩⟩)⟩

/-- `ReorgEnd.KSClassAF_m107B` is closed backwards under MutableBorrow-Keep at a dead view. -/
theorem ReorgEnd.KSClassAF_m107B.keep_m231B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (x y : Env) (ρ : Path) (α₀ : Lifetime)
    (α : Option Lifetime) (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α)
    (hg : ∀ η, x.InsideFoldedHiding ρ η → y.InsideFoldedHiding ρ η)
    (h : ReorgEnd.KSClassAF_m107B Γ Ω y ρ α₀ none) :
    ReorgEnd.KSClassAF_m107B Γ Ω x ρ α₀ α := by
  obtain ⟨hout, hh, hp, hex, hview⟩ := h
  have hα₀nf : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := by
    rcases hview with ⟨-, hnf⟩ | ⟨hc, -⟩ | ⟨_, hc, -⟩
    · exact hnf
    · cases hc
    · cases hc
  refine ⟨hout, hh, hp, fun ⟨η, hη, hi⟩ => hex ⟨η, hη, hg η hi⟩, ?_⟩
  cases α with
  | none => exact .inl ⟨rfl, hα₀nf⟩
  | some a =>
      by_cases ha : a = α₀
      · subst ha; exact .inr (.inl ⟨rfl, hα₀nf⟩)
      · refine .inr (.inr ⟨a, rfl, ha, ReorgEnd.dead_not_frozen_m107B hgroup hd, fun hfr => ?_,
          fun hah => absurd hd (Env.hctx_not_dead_of_hidden (List.mem_toFinset.mp hah))⟩)
        exact Env.hctx_not_dead_of_hidden (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hfr)) hd

/-- **Route K's give-back fields off every position are vacuous** (round m376A): each field of
    `Env.ClassKillFormsMovingRestOff_m231B` asks the landed members off `P S ∨ O (π_w ++ S)`. -/
theorem Env.ClassKillFormsMovingRestOff_m231B.of_all_m376A {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {C : Env → Path → Lifetime → Option Lifetime → Prop} {R : Env → Prop} {O : Path → Prop}
    (hO : ∀ ρ, O ρ) : Env.ClassKillFormsMovingRestOff_m231B D Δ Ξ H C R O := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, pinnedMutBorrowKill := ?_,
           cyclicMutBorrow := ?_, resBorrowActivate := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (hO _) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP
  · intros
    intro S_t _ _ _ _ _ _ hnP
    exact absurd (.inr (hO _)) hnP

/-- Proof-only (round m376A): **the phase start has a named current-frame root that is not
    endable** in the phase context — G19's environment condition (only at the relaxed CallPtr
    `End {γ}`: at a regular End every named root is endable). -/
def ReorgEnd.NonEndableCurRoot_m376A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∃ (pos : Nat) (x : String) (r₀ : Value), Ω.curFrame.bindings[pos]? = some (.named x, r₀) ∧
    ¬ r₀.Endable D Δ Ξ

/-- **Without a non-endable named current-frame root every position is closed by the state**
    (round m376A): each position of the phase start is outer or below an anonymous root or a root
    of `S` (`hS`: the endable roots are in `S`). -/
theorem ReorgEnd.evRootPos_all_m376A {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω : Env} {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ Ξ → pos ∈ S)
    (hno : ¬ ReorgEnd.NonEndableCurRoot_m376A D Δ Ξ Ω) (ρ : Path) :
    Ω.OutsideCurFrame ρ ∨ ReorgEnd.EvRootPos_m371A Ω S ρ := by
  by_cases hout : Ω.OutsideCurFrame ρ
  · exact .inl hout
  · have hlt : ρ.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hout
    refine .inr ⟨hlt, fun b r hb => ?_⟩
    cases b with
    | anon => exact .inl rfl
    | named x =>
        have hc : Ω.curFrame.bindings[ρ.pos]? = some (.named x, r) := by
          rw [Env.curFrame_bindings_getElem? hlt]
          exact hb
        by_cases he : r.Endable D Δ Ξ
        · exact .inr (hS hc he)
        · exact absurd ⟨ρ.pos, x, r, hc, he⟩ hno

/-- Proof-only: **the open slices of the TC-K residual** (round 31, `reports/bc3-w3-r31.md`): the
    case split of `ReorgEnd.tckResidual_core` on the subject's frame, its root and the evidence's
    witness, minus what is mechanized there. With `Ξ = kill(Γ, Α)^Ω`:
    * **G19** — a current-frame subject below a named root that was **not endable at the entry**
      (only at the relaxed CallPtr `End {γ}`), its initial lifetime hidden and unprotected in the
      phase (both classes of `hcls`, round 33);
    * **OUT** — an outer-frame subject whose view is `∅`, or whose initial lifetime is hidden, or
      (round m34) a member of Route K's class (`ReorgEnd.KSClass`: `α₀` neither frozen nor hidden,
      so not inside a fold hiding its chain) for which Route K's moving rest fails — the same
      residue as `hRK` (`Env.ClassKillFormsMovingRest`; `Env.SlotFormsM10` is proved downstream,
      `Env.slotForms_m10`). Until m34 this disjunct was `¬ (E1 ∧ Env.MovingLandedRest)` with E1 as
      stated (`Env.OuterNonFrozenLoanUnderCover`), FALSE (crate NHL2), hence always true.
    Round m371A (T3): OUT's `KSClass` rest is asked with the class's state facts extended by
    "a state of the checked run from `Ω_b`" and off `Ω.OutsideCurFrame ∨ ReorgEnd.EvRootPos_m371A Ω S`
    (the landings below an anonymous root or a root of `S` are closed, `ReorgEnd.ksE_form_m371A`);
    hence the parameters `Ω_b`, `S`. Round m371A: the third slice **RB** (a current-frame subject
    whose endable evidence left a live witness `b' = z ≤ α₀` hidden and unprotected, R-b′) is
    deleted — closed by the scoped witness W (`ReorgEnd.tck_evidenceRoot_m371A`,
    `reports/bc3-wA-m371.md`).
    **Round m376A (KSClass-FD, `reports/bc3-wA-m376.md`)**: OUT's labels "view `∅`" and "`α₀`
    hidden" are deleted — every outer subject of `hcls` is a member of a Route K class at every
    view: of the dead-view extension `ReorgEnd.KSClassFD_m376A` (`α₀` not hidden; or hidden and
    unprotected at the start, fold-exempt with a dead view included: the U-fd subjects), or of the
    outer protected class `ReorgEnd.KSClassAF_m107B` (protection lost in this End). So OUT is now
    (a) a member of the extension whose moving rest fails, at a phase start with a named
    current-frame root that is not endable (`ReorgEnd.NonEndableCurRoot_m376A`; without one the
    rest is vacuous, `ReorgEnd.evRootPos_all_m376A`) or with `¬ Env.SlotFormsM10` — i.e. G19 at a
    landing; (b) a member of `KSClassAF_m107B` with `¬ Env.SlotFormsM10`. `Env.SlotFormsM10` is a
    theorem downstream (`Env.slotForms_m44`), so (b) and the `¬ SlotFormsM10` half of (a) are
    empty. **Round m380A**: OUT's rest is asked off `ReorgEnd.EvCovPos_m380A` (the landings below an
    entry cover are closed too, `ReorgEnd.ksCover_form_m380A`), and the residue's `hnce` removes
    the G19 subjects below an entry cover.
    **Round m384A (`reports/bc3-wA-m384.md`)**: the OUT disjunct is deleted — every outer subject is
    closed by `ReorgEnd.tckOuter_m384A` (Route K at the outer part of its dead-view class,
    `ReorgEnd.KSClassFDO_m384A`, whose rest needs no current-frame landing; the outer protected class
    with its proved rest; `Env.SlotFormsM10` now a premise of the TC-K residual, supplied by its readers
    from `Env.slotForms_m44`). The slice is G19 alone. -/
def ReorgEnd.TckOpenSlice (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω u : Env) (π : Path) (α₀ : Lifetime) :
    Prop :=
  π.pos < u.curFrame.bindings.length ∧ α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω ∧
    ∃ (x : String) (r₀ : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r₀) ∧
      ¬ r₀.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)

/-- A lifetime not hidden at the phase start is in no fold of a run state hiding it or its chain
    (m231B: the chain of a non-hidden lifetime is empty, and the hidden lifetimes are kept along the
    run). -/
theorem ReorgEnd.KSClass.notHidden_ifh_m231B {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω u : Env}
    (htr : ReorgEnd D Δ Ξ Ω u) {π : Path} {α₀ : Lifetime} (hα₀ : α₀ ∉ Ω.hidden)
    (h : ∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) : α₀ ∈ Ω.hidden := by
  obtain ⟨η, hη, π_f, e, S', Tau, n, αs, τs, υs, ηs, ζ, φ, -, -, hrf, hm⟩ := h
  rw [Env.chain_eq_empty_of_not_hidden hα₀] at hη
  obtain rfl : η = α₀ := by simpa using hη
  exact (ReorgEnd.hidden_iff htr η).mp (EnvRead.hidden_subset hrf η (by simp [Value.hidden, hm]))

/-- **The outer protected class's kill-forms at the phase start, at a view that is not frozen,
    from F′'s outer half** (round m107B; replaces `ReorgEnd.EntryViewFormsAH_m19.of_fksVA_m24`,
    which read `fks_view_all`; round m114D: `hU` is `Env.FksViewOuter_m114D`, a hypothesis of the
    row `ReorgEnd.tckResidual_open_TODO`, no longer read off the invariant): `outer_prot_forms` at
    the view `∅`, F-OUT2 at the view `α₀`, `hU` at a view `a ≠ α₀` that is not frozen, all lifted
    to `kill(Γ, Α)^Ω`. -/
theorem ReorgEnd.ksClassAF_entry_m107B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hU : Env.FksViewOuter_m114D D Δ Γ Ω) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hh, hp, hex', hview⟩ := hc
  have hex : ¬ Ω.InsideFoldedHidingChain π α₀ :=
    fun hc' => hex' ((Env.ifhChain_iff_m231B Ω π α₀).mp hc')
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  rcases hview with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨a, rfl, ha, hnf, -⟩
  · have h := hop π ℓ α₀ τ_p_0 τ_p w hr hex hout hnv' hh hp hfz
    unfold HasType at h ⊢
    exact h.mono (hle.kill none)
  · have h := hok π ℓ α₀ α₀ τ_p_0 τ_p w hr hex hout hnv' hh hp hfz
    unfold HasType at h ⊢
    exact h.mono (hle.kill (some α₀))
  · have h := hU π ℓ α₀ a τ_p_0 τ_p w hr hnv' hh ha hex hout hnf
    unfold HasType at h ⊢
    exact h.mono (hle.kill (some a))

/-- **F′'s outer half at the outer protected class** (`α₀` protected, view neither frozen nor
    frozen-reached), from P2-K-W and P2-K-H (round m287A; m281I's kernel-checked
    `Env.fksViewOuter_classA_m281I`): a hidden view by P2-K-H, another by P2-K-W. -/
theorem Env.fksViewOuter_classA_m287A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hW : Env.FksViewKillProt D Δ Γ Ω) (hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω)
    (hU : Env.FksViewHidUnprot_m112D D Δ Γ Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π_b)
    (hh : α₀ ∈ Ω.hidden.toFinset) (hne : a ≠ α₀)
    (hout : Ω.OutsideCurFrame π_b) (hnf : a ∉ Γ.frozen)
    (hfz : a ∉ Env.frz Γ Ω)
    (ha_ok : a ∈ Ω.hidden.toFinset → a ∈ Env.prot Γ Ω ∨ ¬ Ω.InsideFoldedHidingChain π_b a) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p := by
  by_cases ha : a ∈ Ω.hidden.toFinset
  · by_cases hap : a ∈ Env.prot Γ Ω
    · exact hH π_b ℓ α₀ a τ_p_0 τ_p w hr hout hnv ha hap hfz hne
    · exact hU π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hne
        (.inr ⟨ha, hap, (ha_ok ha).resolve_left hap⟩)
  · exact hW π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh ha hnf

/-- **The entry of Route K's run at the outer protected class from `sim_inv` alone** (round m287A;
    m281I's kernel-checked `ReorgEnd.ksClassAF_entry_m281I`, the twin of
    `ReorgEnd.ksClassAF_entry_m107B` with its `hU` — the unsourced F′ outer half — discharged by the
    stored P2-K-W and P2-K-H). -/
theorem ReorgEnd.ksClassAF_entry_m287A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hW : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
  have hU : Env.FksViewHidUnprot_m112D D Δ Γ Ω := hinv.fksViewHidUnprot_nil_m114D
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hh, hp, hex', hview⟩ := hc
  have hex : ¬ Ω.InsideFoldedHidingChain π α₀ :=
    fun hc' => hex' ((Env.ifhChain_iff_m231B Ω π α₀).mp hc')
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  rcases hview with ⟨rfl, hfz⟩ | ⟨rfl, hfz⟩ | ⟨a, rfl, ha, hnf, hnfz, ha_ok⟩
  · have h := hop π ℓ α₀ τ_p_0 τ_p w hr hex hout hnv' hh hp hfz
    unfold HasType at h ⊢
    exact h.mono (hle.kill none)
  · have h := hok π ℓ α₀ α₀ τ_p_0 τ_p w hr hex hout hnv' hh hp hfz
    unfold HasType at h ⊢
    exact h.mono (hle.kill (some α₀))
  · have h := Env.fksViewOuter_classA_m287A hW hH hU hr hnv' hh ha hout hnf hnfz
      (fun hah => (ha_ok hah).imp_right fun hn hc' => hn ((Env.ifhChain_iff_m231B Ω π a).mp hc'))
    unfold HasType at h ⊢
    exact h.mono (hle.kill (some a))

/-- **Route K's class carry for a class closed under MutableBorrow-Keep at a dead view**
    (`ReorgEnd.startClassFormsRest_run_m35` with the premise of the step: the kept borrow's view
    is dead in the phase context). Round m99B (`ViewFact99.lean`); moved here by round m107B for
    `ReorgEnd.KSClassAF_m107B`. -/
theorem ReorgEnd.startClassFormsRestD_run_m99B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    {C : Path → Lifetime → Option Lifetime → Prop}
    (hCn : ∀ π α₀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α → C π α₀ none → C π α₀ α)
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ α => C π α₀ α) Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ α => C π α₀ α)
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H (fun _ π α₀ α => C π α₀ α) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ _ _ _ _ h => h
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1, h.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun _ _ _ _ _ h => h) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ _ _ _ _ h => h)
    (fun _ ρ _ α₀ α _ _ _ _ hd _ h => hCn ρ α₀ α hd h) hmv
    hsteps (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hF hb

/-! ### Route K's moving rest at `hRKA`'s class (round m231B)

The give-back twins of m218I and m229B's fold-forward, moved here (names kept) so that the rest at
`ReorgEnd.KSClassAF_m107B` is a theorem upstream of the TC-K residual
(`Env.ClassKillFormsMovingRest.af_m231B`). -/

section Views231

variable {Δ : TyVarCtx} {K : BC.LftCtx}

theorem Value.giveBack_cyclicMutLoan_le {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis_l then Value.fakeMutLoan α_l v_f else v_f).toBC
      (Value.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true => exact .reflOld (by simp only [↓reduceIte, Value.toBC, hto])

/-- The borrow side of ReorgEnd-ReservedBorrow-Activate: same BC view. -/
theorem Value.resActivate_borrow {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | false => simp [Value.toBC, hto]
  | true => simp [Value.toBC]

theorem Value.cyclicResBorrow_mutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Ty} {τs' : List BC.Ty} {v_p : Value}
    (hto : v_p.toBC = latestFuture τ_p τs') :
    (Value.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p).toBC =
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs').toBC := by
  simp [Value.toBC, hto]

end Views231

namespace Call

variable {Δ : TyVarCtx}

/-- **CMB give-back on the give-back slice** (m218I): the twin of `Env.GBSliceM44.mutBorrowKill_m44`
    for ReorgEnd-CyclicMutableBorrow. The cover of the cyclic loan is the escaped-cycle-entry
    disjunct (as in `Env.KillCarry.reorgEndStep`, case `cyclicMutBorrow`). -/
theorem Env.GBSliceM44.cyclicMutBorrow_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_f : Value} {Α_l : BC.LftSet}
    (hwf : Env.WellFormed D Δ Ξ s true) (hΞ : Env.hctx Ξ s = Ξ)
    (hrb : EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hrl : EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs)) (hdisj : Path.Disjoint π_b π_l)
    (hw₁ : EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hseq : subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) S)
    {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if vis_l then .fakeMutLoan α_l v_f else v_f) S (.mutBorrow ℓ' β₀ β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
  rw [hΞ] at hv
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrb hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_b.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer], Value.childAt_deadMutBorrow_m44⟩
      · exact horc.write_cover hlk hrd hwr (hwf.variantsWf.root hlk) hvis (fun Α => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (And.left (And.right hv))) (.reflOld rfl) (.reflOld rfl))
          (hnew_of_empty (.of_leaf (by simp [Value.hardInitLfts]) rfl
            Value.childAt_deadMutBorrow_m44))
  obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hrb hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes] at hx ⊢
      tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  refine hG ht ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
    (hw₁.variantsWf hs.1.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
    (Value.giveBack_cyclicMutLoan_le hseq.toBC_latest) (fun _ _ _ _ _ _ h => by cases h)
    (h₁.mono_m44 hΓk fun a ha => hhid a (hXs a ha)) ?_ hout hS₁ htr
  intro x root hm hrd
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
  have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
  refine ⟨fun hvis => ?_, .inr (.inr ⟨ℓ, rfl, fun S T y hPS hT hy hid => ?_⟩)⟩
  · have := hC₁.read (π := ⟨j, π_l.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
      (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
    simp [Value.isCycleEntry] at this
  · have hq : EnvRead Ω₁ ⟨j, S⟩ y := .base hlk hy
    rcases EnvWrite.read_cases hw₁ hq with ⟨hd, hq₀⟩ | ⟨S', hqe, hS'⟩ |
        ⟨S', hpe, hS'ne, old, hold, hwo⟩
    · have he := hwf.borrowUnique hrb hq₀ (by simp [Value.mutBorrowId]) hid
      subst he
      exact hd.left ⟨rfl, List.prefix_refl _⟩
    · cases S' with
      | nil =>
          obtain rfl : y = _ := Read.det hS' (.base rfl rfl)
          simp [Value.mutBorrowId] at hid
      | cons e S' =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hS'
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
    · cases S' with
      | nil => exact hS'ne rfl
      | cons e₁ S' =>
          have he := hwf.borrowUnique hrb hold (by simp [Value.mutBorrowId])
            (hwo.mutBorrowId_cons ▸ hid)
          rw [he] at hpe
          have := congrArg (fun p : Path => p.projs.length) hpe
          simp at this

/-- **CRB activation on the give-back slice** (m218I): the twin for ReorgEnd-CyclicReservedBorrow.
    The cyclic reserved borrow written over is an escaped cycle entry unconditionally
    (`Value.escKind = some none`); the new borrow has its BC view
    (`Value.cyclicResBorrow_mutBorrow`). -/
theorem Env.GBSliceM44.cyclicResBorrow_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet}
    (hrl : EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hrb : EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p)
    (hw₁ : EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrl hw₁ fun root root' hlk hrd hwr _ _ => by
      by_cases hvis : root.VisibleAlong π_l.projs
      · exact horc.write_visibleLeaf hlk hrd hwr hvis
          ⟨by simp [Value.IsContentContainer],
            fun e => by cases e with | _ => rfl⟩
      · exact horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hvis
          (fun Α => by
            cases vis with
            | false | true =>
              simp only [Value.toBC]
              exact .reflOld rfl)
          (hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne)
            (.of_leaf (by simp [Value.hardInitLfts]) rfl
              (fun e => by cases e with | _ => rfl)))
  obtain ⟨hF₁, hC₁⟩ := hF.envWrite_cycleFree hC hrl hw₁ fun _ _ hold _ =>
    ⟨fun x hx => hold (by
      cases vis with
      | false => simpa [Value.toBC, Value.initLfts] using hx
      | true =>
          simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes, BC.LftVar.freeLifetimes]
            at hx ⊢
          tauto), .of_leaf rfl fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl⟩
  refine hG ht ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
    (hw₁.variantsWf hs.1.variantsWf Value.VariantsWf.mutLoan)
    (fun _ => .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest))
    (fun _ _ _ _ _ _ h => by cases h)
    (h₁.mono_m44 hΓk fun a ha => hhid a (hXs a ha)) ?_ hout hS₁ htr
  intro x root hm hrd
  obtain ⟨j, hj, hgj⟩ := Env.mem_outFrames_bindings_iff.mp hm
  have hlk : Ω₁.lookup j = some root := by simp [Env.lookup, hgj]
  refine ⟨fun hvis => ?_, .inr (.inl rfl)⟩
  have := hC₁.read (π := ⟨j, π_b.projs⟩) (.base hlk hrd) ⟨x, root, hgj, hvis⟩
    (by unfold Env.OutsideCurFrame; omega) [] _ (.base rfl rfl) (Value.visibleAlong_nil _)
  simp [Value.isCycleEntry] at this

/-- **RB activation on the give-back slice** (m218I): the twin for ReorgEnd-ReservedBorrow-Activate,
    with the loan-side value `nl` abstract as in the field, under its two extra premises. The
    reserved borrow written over has the dying `α₀` as a hard initial lifetime; the new borrow has
    its BC view (`Value.resActivate_borrow`). -/
theorem Env.GBSliceM44.resBorrowActivate_m218I {Ξ : BC.LftCtx}
    (hG : Env.GiveBackFormsM44 D Δ)
    {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value}
    (hΞ : Env.hctx Ξ s = Ξ)
    (hrl : EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hrb : EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hα₀ : BC.LftDead Ξ (some α₀)) (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p)
    (heq : nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC)
    (hnlw : nl.VariantsWf D Δ.toBC)
    (hnlH : res_l = true ∨ nl.HardWithin
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts)
    (hw₁ : EnvWrite s π_l nl Ω₁)
    (hw₂ : EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t) {S : PathElems}
    (hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden)
    (hP : Env.GBSliceM44 D Δ Ξ s t π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) S)
    {ℓ' : LoanId} {β₀' : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hrS : Read (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) S (.mutBorrow ℓ' β₀' β' σ_0 σ w)) :
    HasType D Δ (Ξ.killOpt β') ∅ w σ := by
  obtain ⟨hs, ht, hout, ℓ₁, α₁, a₁, τ₁, τ₂, w₁, hS₁, htr⟩ := hP
  cases Read.det hrS hS₁
  obtain ⟨Γk, Γf, X, horc, hXs, hΓk, hF, hC, hΓf⟩ := Env.GBSliceM44.facts_m44 hs
  have hnl : α₀ ∉ Ξ.live := by
    cases hα₀ with
    | emptyDead h => cases h
    | dead h hn' => cases h; exact hn'
  have hq : α₀ ∉ Γk.frozen ∧ α₀ ∉ X := by
    refine ⟨fun h => hnl (Ξ.frozenLive (hΓk h)), fun h => hnl ?_⟩
    have hl := (Env.hctx_live_mem_iff Ξ s α₀).mpr (.inr (hXs _ h))
    rwa [hΞ] at hl
  have h₁ : Env.OuterRevealedCoveredAt D Δ Γk X Ξ Ω₁ :=
    horc.envWrite hF hC hrl hw₁ fun root root' hlk hrd hwr _ hvisF => by
      have hPv : ¬ root.VisibleAlong π_l.projs := fun hvis => hnl (hΓf
        ((hvisF hvis).left (Finset.mem_union_right _ (by simp [Value.initLfts]))))
      refine horc.write_cover hlk hrd hwr (hs.1.variantsWf.root hlk) hPv (fun Α => .reflOld heq) ?_
      rcases hnlH with hres | hH
      · subst hres
        exact hnew_of_qualified (fun _ _ _ _ _ _ hne => by cases hne)
          (by simp [Value.hardInitLfts]) hq
      · exact hnew_of_hardWithin (fun _ _ _ _ _ _ hne => by cases hne) hH
  obtain ⟨hF₁, -⟩ := hF.envWrite_cycleFree hC hrl hw₁ fun _ _ hold _ =>
    (hnl (hΓf (hold (by simp [Value.initLfts])))).elim
  exact hG.apply_m44 ht h₁ hΓk (fun a ha => hhid a (hXs a ha)) hF₁ hΓf
    ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
    (hw₁.variantsWf hs.1.variantsWf hnlw)
    (fun _ => .reflOld (Value.resActivate_borrow hseq.toBC_latest))
    (fun _ _ _ _ _ _ h => by cases h) (by simp [Value.initLfts]) (by simp [Value.hardInitLfts]) hα₀
    hout hS₁ htr

/-- Two writes whose written values carry, together, the hidden lifetimes of the values written
    over keep the hidden lifetimes (m218I). -/
theorem Env.hidden_two_writes_m218I {Ω Ω₁ Ω₂ : Env} {π₀ π₁ : Path}
    {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hh : (new₀.hidden ++ new₁.hidden).Perm (old₀.hidden ++ old₁.hidden)) :
    ∀ a, a ∈ Ω.hidden → a ∈ Ω₂.hidden := by
  classical
  have e₀ := hw₀.hidden_perm hr₀
  have e₁ := hw₁.hidden_perm hr₁
  rw [List.perm_iff_count] at e₀ e₁ hh
  intro a ha
  have h₀ := e₀ a
  have h₁ := e₁ a
  have h₂ := hh a
  simp only [List.count_append] at h₀ h₁ h₂
  have hc : 0 < List.count a Ω.hidden := List.count_pos_iff.mpr ha
  exact List.count_pos_iff.mp (by omega)

end Call

section RestAF231

variable {Δ : TyVarCtx}

/-- A folded value read in the source of a write at a leaf that is no folded value is read in the
    target with the same metadata (m229B). -/
theorem Write.foldFwd_m229B {c c' lf oll : Value} {P a : PathElems}
    (hrp : Read c P oll) (hwi : Write c P lf c') (hleaf : ∀ e, oll.childAt e = none)
    (hnf : ∀ T n hdr τs vs ηs ζ φ, oll ≠ .adt T n false hdr τs vs ηs ζ φ)
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hra : Read c a (.adt T n false hdr τs vs ηs ζ φ)) :
    ∃ vs', Read c' a (.adt T n false hdr τs vs' ηs ζ φ) := by
  have hS : ∀ U, a ≠ P ++ U := by
    rintro U rfl
    obtain ⟨m, hm, hmU⟩ := Read.split hra
    obtain rfl := Read.det hm hrp
    cases U with
    | nil => exact hnf _ _ _ _ _ _ _ _ (Read.det hmU (.base rfl rfl)).symm
    | cons e U =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hmU
        rw [hleaf e] at hd
        cases hd
  obtain ⟨r', hr', hrel⟩ := hwi.read_fwd_nonext hrp hS hra
  rcases hrel with rfl | ⟨T', hP, hw', -⟩
  · exact ⟨vs, hr'⟩
  · cases T' with
    | nil => exact absurd (by simpa using hP.symm) (hS [])
    | cons e₀ S₀ =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hw' (by simp)
        exact ⟨vs', hr'⟩

/-- A lifetime frozen in the phase context is frozen or frozen-reached at the phase start. -/
theorem _root_.BorrowCheck.LLBCA.Env.phaseFrozen_m221I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env} {x : Lifetime}
    (h : x ∈ (Env.hctx (Γ.kill Alpha) Ω₀).frozen) : x ∈ Γ.frozen ∨ x ∈ Env.frz Γ Ω₀ := by
  classical
  have hsub : (Γ.kill Alpha).frozen ⊆ Γ.frozen := fun y hy => (Finset.mem_filter.mp hy).1
  rw [Env.hctx_frozen] at h
  rcases Finset.mem_union.mp h with h | h
  · exact .inl (hsub h)
  · exact .inr (Env.frz_mono hsub
      (fun η hη => List.mem_toFinset.mp (Env.frz_subset_hidden _ _ hη)) (fun _ _ ha _ => ha) h)

/-- **The folds hiding a lifetime above a member moved in place are kept** (m231B; the fold part
    of `Env.KillFormsAtH_m226B.write_move_m229B`): the node `old` at `π` (no folded value), whose
    child along `e_s` is `c`, is rewritten to `nv`, which shows below `Q` the value `c'` = `c` with
    a leaf `oll` (no folded value) rewritten. A fold hiding `β` above `π ++ e_s :: S` in the
    source is one above `π ++ Q ++ S` in the target. -/
theorem EnvWrite.ifhMove_m231B {s t : Env} {π : Path} {old nv c c' lf oll : Value}
    {e_s : PathElem} {Q P : PathElems}
    (hr : EnvRead s π old) (he : old.childAt e_s = some c)
    (hnf : ∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ)
    (hw : EnvWrite s π nv t) (hQ : Read nv Q c')
    (hrp : Read c P oll) (hwi : Write c P lf c') (hleaf : ∀ e, oll.childAt e = none)
    (hollnf : ∀ T n hdr τs vs ηs ζ φ, oll ≠ .adt T n false hdr τs vs ηs ζ φ) (S : PathElems) :
    ∀ β, s.InsideFoldedHiding (π ++ (e_s :: S)) β → t.InsideFoldedHiding (π ++ (Q ++ S)) β := by
  have hρπ : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S h
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
    simp at h'
  intro β hβ
  rcases hβ.append_cases hr with h | ⟨a', e, S', r, hT, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π hρπ).mpr h).append (Q ++ S)
  · cases a' with
    | nil =>
        obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, -⟩ := hf
        exact absurd (Read.det hra (.base rfl rfl)) (fun h => hnf _ _ _ _ _ _ _ _ h.symm)
    | cons a₀' a'' =>
        simp only [List.cons_append, List.cons.injEq] at hT
        obtain ⟨rfl, rfl⟩ := hT
        obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
        obtain ⟨c₁, hc₁, hra'⟩ := Read.cons_iff.mp hra
        rw [he, Option.some.injEq] at hc₁
        subst hc₁
        obtain ⟨vs', hr'⟩ := Write.foldFwd_m229B hrp hwi hleaf hollnf hra'
        have h := Env.InsideFoldedHiding.of_read (e := e) (S := S') hw.read_written
          (hQ.append hr') ⟨Tau, n, αs, τs, vs', ηs, ζ, φ, rfl, hη⟩
        simpa only [List.append_assoc] using h

section RestAF

variable {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}

/-- **A member of `hRKA`'s class landed by a write at `π_w` is on the give-back slice** (m231B;
    `ReorgEnd.KSClassAF_m107B.gbSlice_m221I` at any view, through the N-form slice): the class is
    outer at the phase start, so the written position is outer at `t` (the run and the writes keep
    the length of the current frame), and its `α₀` is neither frozen nor frozen-reached, hence not
    frozen in the phase context (`Env.phaseFrozen_m221I`). -/
theorem ReorgEnd.KSClassAF_m107B.gbSliceN_m231B {s t : Env} {π_w : Path} {nv : Value}
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value}
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassAF_m107B Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t (π_w ++ S) α₀ α) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hout, -, -, -, hview⟩, ht, -⟩ := hc
  have houtt : t.OutsideCurFrame π_w := by
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Path.append_pos] at hout
    rw [hlen, hR.2.2]
    exact hout
  refine ⟨hs, ht, houtt, ℓ, α₀, α, τ_p_0, τ_p, w, hr, ?_⟩
  rcases hview with ⟨-, hnf⟩ | ⟨-, hnf⟩ | ⟨a, rfl, -, hnf, hnfz, -⟩
  · exact .inl fun hm => hnf (by
      rcases Env.phaseFrozen_m221I hm with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h)
  · exact .inl fun hm => hnf (by
      rcases Env.phaseFrozen_m221I hm with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h)
  · exact .inr ⟨a, rfl, fun hm => by
      rcases Env.phaseFrozen_m221I hm with h | h
      · exact hnf h
      · exact hnfz h⟩

/-- **The in-place transfer for `hRKA`'s class** (m231B; the twin of `Env.G2_transfer_m212I`): a
    member of the class at the target path `ρ_t` whose source `ρ_s` (same root) keeps the folds
    hiding a lifetime (`hfold`) is, at the source, either at a position of `Env.FormedAtM21` (its
    form from the source's facts) or a non-visible member of the class — not visible since its
    initial lifetime is not frozen in the entry context, which `outer_frozen` would make it — so
    the rest's premise `hn` fails. -/
theorem ReorgEnd.KSClassAF_m107B.transfer_m231B {s t : Env} {ρ_s ρ_t : Path}
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassAF_m107B Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassAF_m107B Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hout, hh, hp, hex, hview⟩, -, -⟩ := hC
    have hout₀ : Ω₀.OutsideCurFrame ρ_s := by
      unfold Env.OutsideCurFrame at hout ⊢
      rw [hpos]
      exact hout
    have hcs : ReorgEnd.KSClassAF_m107B Γs Ω₀ s ρ_s β₀ β :=
      ⟨hout₀, hh, hp, fun ⟨η, hη, hi⟩ => hex ⟨η, hη, hfold η hi⟩,
        hview.imp_right fun h' => h'.imp_right fun ⟨a, ha, hne, hnf, hnfz, hok⟩ =>
          ⟨a, ha, hne, hnf, hnfz, fun hah => (hok hah).imp_right
            fun hn ⟨η, hη, hi⟩ => hn ⟨η, hη, hfold η hi⟩⟩⟩
    have hnv : ¬ s.VisiblePath ρ_s := by
      rintro ⟨x, root, hget, hva⟩
      obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
      rw [hget] at hb
      cases hb
      have houts : s.OutsideCurFrame ρ_s := by
        unfold Env.OutsideCurFrame at hout₀ ⊢
        rw [hR.2.2]
        exact hout₀
      have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
        Env.mem_outFrames_bindings_iff.mpr ⟨ρ_s.pos, houts, hget⟩
      rcases hview with ⟨-, hnf⟩ | ⟨-, hnf⟩ | ⟨a, rfl, -, hnf, hnfz, -⟩
      · have ha : β₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
        have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
        rw [Env.hctx_frozen] at hfz
        exact hnf hfz
      · have ha : β₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
        have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
        rw [Env.hctx_frozen] at hfz
        exact hnf hfz
      · have ha : a ∈ root.toBC.lifetimes :=
          Read.toBC_lifetimes_subset hrd hva
            (by simp [Value.toBC, BC.Ty.lifetimes])
        have hfz := hOF x root hmem (Finset.mem_union_left _ ha)
        rw [Env.hctx_frozen] at hfz
        rcases Finset.mem_union.mp hfz with h | h
        · exact hnf h
        · exact hnfz h
    exact hn (.inl ⟨.inl hnv, hcs, hs, hfr⟩)

/-- **Route K's moving rest at `hRKA`'s class** (m231B): the ten fields of
    `Env.ClassKillFormsMovingRest` at the outer protected class at a view that is not frozen
    (`ReorgEnd.KSClassAF_m107B`, exemption read on the state), off the positions of
    `Env.FormedAtM21`, at the run's step sources (reached, outer frames frozen in the entry
    context, with a phase witness and their facts), given the give-back forms. -/
theorem Env.ClassKillFormsMovingRest.af_m231B (hG : Env.GiveBackFormsM44 D Δ) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassAF_m107B Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · -- mutBorrowKill: every member is on the give-back slice
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l _ _ hR _ _ _ _ _ _ hw₁
      _ hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · -- virtualMutLoan
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ hw S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP
  · -- mutBorrowCyclic: the in-place transfer
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClassAF_m107B.transfer_m231B (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · -- pinnedMutBorrowKill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _ _ _
      _ _ hw₁ _ hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc)) hnP
  · -- pinnedMutBorrowCyclic
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClassAF_m107B.transfer_m231B (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · -- cyclicMutBorrow: the give-back twin into an escaped cycle entry
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
      (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · -- resBorrowActivate: the twin, under the field's two premises on `nl`
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH hw₁
      hw₂ hhid (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · -- resBorrowCyclic: the in-place transfer
    intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    refine ReorgEnd.KSClassAF_m107B.transfer_m231B (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B hro hch
      (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
      hleaf hollnf S
  · -- cyclicResBorrow: the give-back twin into an escaped cycle entry
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl hrb
      hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
      (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc) hr
  · -- cyclicResBorrowMutReturn
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ hw S_t ℓ' β₀' β σ_0 σ w'
      hnP hr _ hc _
    exact absurd (ReorgEnd.KSClassAF_m107B.gbSliceN_m231B hR.1.1 hw.curFrame_bindings_length
      hR.2.2 hr hc) hnP

/-- **A member of Route K's class landed at an outer position is on the give-back slice**
    (m231B; `ReorgEnd.KSClass.gbSlice_m221I` at any view, through the N-form slice). -/
theorem ReorgEnd.KSClass.gbSliceN_m231B {s t : Env} {π_w : Path} {nv : Value}
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClass Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t (π_w ++ S) α₀ α)
    (hout : Ω₀.OutsideCurFrame (π_w ++ S)) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hcl, -⟩, ht, -⟩ := hc
  have houtt : t.OutsideCurFrame π_w := by
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Path.append_pos] at hout
    rw [hlen, hR.2.2]
    exact hout
  refine ⟨hs, ht, houtt, ℓ, α₀, α, τ_p_0, τ_p, w, hr, .inl fun hm => ?_⟩
  rcases hcl with hh | ⟨-, hn, -⟩
  · obtain ⟨hhid, hnp⟩ := Finset.mem_sdiff.mp hh
    rcases Env.phaseFrozen_m221I hm with h | h
    · have hx : α₀ ∈ Ω₀.hidden.toFinset ∩ Γs.lifetimes :=
        Finset.mem_inter.mpr ⟨hhid, BC.LftCtx.live_sub_lifetimes _ α₀ (Γs.frozenLive h)⟩
      rw [hhw] at hx
      exact Finset.notMem_empty α₀ hx
    · exact hnp (Env.frz_subset_prot Γs Ω₀ h)
  · rcases Env.phaseFrozen_m221I hm with h | h
    · exact hn (Finset.mem_union_left _ h)
    · exact hn (Finset.mem_union_right _ (Env.frz_subset_hidden Γs Ω₀ h))

/-- **The in-place transfer for Route K's class** (m231B; as `ReorgEnd.KSClassAF_m107B.transfer_m231B`
    with the filter `ReorgEnd.KSHidM17`): a member of the hidden-unprotected part passes the filter,
    a member of the outer part is not visible at the source (`outer_frozen`: its initial lifetime is
    neither frozen nor hidden, so not frozen in the entry context). -/
theorem ReorgEnd.KSClass.transfer_m231B {s t : Env} {ρ_s ρ_t : Path}
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClass Γs Ω₀)
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ ReorgEnd.KSHidM17 Γs Ω₀ β₀) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClass Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hcl, hex⟩, -, -⟩ := hC
    have hcl' : β₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γs Ω₀ ∨
        (Ω₀.OutsideCurFrame ρ_s ∧ β₀ ∉ Γs.frozen ∪ Ω₀.hidden.toFinset ∧
          ∀ a, β = some a → a ∉ Ω₀.hidden.toFinset) := by
      rcases hcl with h | ⟨hout, hn', hah⟩
      · exact .inl h
      · refine .inr ⟨?_, hn', hah⟩
        unfold Env.OutsideCurFrame at hout ⊢
        rw [hpos]
        exact hout
    have hcs : ReorgEnd.KSClass Γs Ω₀ s ρ_s β₀ β :=
      ⟨hcl', fun ⟨η, hη, hi⟩ => hex ⟨η, hη, hfold η hi⟩⟩
    have hvH : ¬ s.VisiblePath ρ_s ∨ ReorgEnd.KSHidM17 Γs Ω₀ β₀ := by
      rcases hcl' with h | ⟨hout₀, hn', -⟩
      · exact .inr h
      · refine .inl ?_
        rintro ⟨x, root, hget, hva⟩
        obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hget] at hb
        cases hb
        have houts : s.OutsideCurFrame ρ_s := by
          unfold Env.OutsideCurFrame at hout₀ ⊢
          rw [hR.2.2]
          exact hout₀
        have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
          Env.mem_outFrames_bindings_iff.mpr ⟨ρ_s.pos, houts, hget⟩
        have ha : β₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
        have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
        rw [Env.hctx_frozen] at hfz
        rcases Finset.mem_union.mp hfz with h | h
        · exact hn' (Finset.mem_union_left _ h)
        · exact hn' (Finset.mem_union_right _ (Env.frz_subset_hidden Γs Ω₀ h))
    exact hn (.inl ⟨hvH, hcs, hs, hfr⟩)

/-- **Route K's moving rest reduced to the current frame** (m231B): the rest at
    `ReorgEnd.KSClass` (filter `ReorgEnd.KSHidM17`) follows from its give-back fields off the
    positions outer at the phase start (`hcur`, `Env.ClassKillFormsMovingRestOff_m231B`), given the
    give-back forms: a member landed at an outer position is on the give-back slice (vacuous for the
    four plain give-backs, m218I's twins for the three others), and the three in-place moves transfer
    the source's form for every member (`ReorgEnd.KSClass.transfer_m231B`). What `hcur` asks is the
    landed members at a current-frame written position (m222I's (S1), TRUE-argued:
    `view_unprot` + `Env.HiddenWf`). -/
theorem Env.ClassKillFormsMovingRest.ks_of_cur_m231B (hG : Env.GiveBackFormsM44 D Δ)
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hcur : Env.ClassKillFormsMovingRestOff_m231B D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
      (ReorgEnd.KSHidM17 Γs Ω₀)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClass Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
      (Env.OutsideCurFrame Ω₀)) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSHidM17 Γs Ω₀)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClass Γs Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (.inr (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc ho)) hnP
    · exact hcur.mutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ
        w' (not_or_intro hnP ho) hr hvis hc hn
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1 hw.curFrame_bindings_length hR.2.2
        hr' hc ho) hnP
    · exact hcur.virtualMutLoan hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
        (not_or_intro hnP ho) hr' hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClass.transfer_m231B (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (.inr (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc ho)) hnP
    · exact hcur.pinnedMutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β'
        σ_0 σ w' (not_or_intro hnP ho) hr hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    refine ReorgEnd.KSClass.transfer_m231B (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
          cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
      exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
        (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc ho) hr
    · exact hcur.cyclicMutBorrow hwf hΞ hR hO hrb hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w'
        ho hr hvis hc hn
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_b ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
          cases res_b with
          | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
      exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH
        hw₁ hw₂ hhid (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc ho) hr
    · exact hcur.resBorrowActivate hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
        S_t ℓ' β₀' β' σ_0 σ w' (not_or_intro hnP ho) hr hvis hc hn
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    refine ReorgEnd.KSClass.transfer_m231B (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) hR.1.1 hR.1.2 hR.2.2 rfl ?_
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
    exact EnvWrite.ifhMove_m231B hro hch
      (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
      hleaf hollnf S
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_b ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
          simp [Value.hidden, hseq.hidden_eq])
      exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
        (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr hc ho) hr
    · exact hcur.cyclicResBorrow hwf hΞ hR hO hrl hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w'
        (not_or_intro hnP ho) hr hvis hc hn
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (ReorgEnd.KSClass.gbSliceN_m231B hhw hR.1.1 hw.curFrame_bindings_length hR.2.2
        hr hc ho) hnP
    · exact hcur.cyclicResBorrowMutReturn hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀' β σ_0 σ w'
        (not_or_intro hnP ho) hr hvis hc hn

/-- **`ReorgEnd.KSClass.gbSliceN_m231B` from the class's start part alone** (round m376A): a
    landed member whose initial lifetime is hidden unprotected, or outer and neither frozen nor
    hidden, at an outer position is on the give-back slice — any class with that start part
    (`ReorgEnd.KSClass`, `ReorgEnd.KSClassFD_m376A`). -/
theorem ReorgEnd.startPart_gbSliceN_m376A {s t : Env} {π_w : Path} {nv : Value}
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcl : α₀ ∈ Ω₀.hidden.toFinset \ Env.prot Γs Ω₀ ∨
      (Ω₀.OutsideCurFrame (π_w ++ S) ∧ α₀ ∉ Γs.frozen ∪ Ω₀.hidden.toFinset ∧
        ∀ a, α = some a → a ∉ Ω₀.hidden.toFinset))
    (ht : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) t)
    (hout : Ω₀.OutsideCurFrame (π_w ++ S)) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  have houtt : t.OutsideCurFrame π_w := by
    unfold Env.OutsideCurFrame at hout ⊢
    simp only [Path.append_pos] at hout
    rw [hlen, hR.2.2]
    exact hout
  refine ⟨hs, ht, houtt, ℓ, α₀, α, τ_p_0, τ_p, w, hr, .inl fun hm => ?_⟩
  rcases hcl with hh | ⟨-, hn, -⟩
  · obtain ⟨hhid, hnp⟩ := Finset.mem_sdiff.mp hh
    rcases Env.phaseFrozen_m221I hm with h | h
    · have hx : α₀ ∈ Ω₀.hidden.toFinset ∩ Γs.lifetimes :=
        Finset.mem_inter.mpr ⟨hhid, BC.LftCtx.live_sub_lifetimes _ α₀ (Γs.frozenLive h)⟩
      rw [hhw] at hx
      exact Finset.notMem_empty α₀ hx
    · exact hnp (Env.frz_subset_prot Γs Ω₀ h)
  · rcases Env.phaseFrozen_m221I hm with h | h
    · exact hn (Finset.mem_union_left _ h)
    · exact hn (Finset.mem_union_right _ (Env.frz_subset_hidden Γs Ω₀ h))

/-- **`ReorgEnd.KSClass.transfer_m231B` for any class with Route K's start part** (round m376A):
    the class `C` gives the start part (`hC1`) and is pulled back along an in-place move that keeps
    the position and the hiding folds (`hCt`). -/
theorem ReorgEnd.classTransfer_m376A {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hC1 : ∀ x ρ a o, C x ρ a o → (a ∈ Ω₀.hidden.toFinset \ Env.prot Γs Ω₀ ∨
      (Ω₀.OutsideCurFrame ρ ∧ a ∉ Γs.frozen ∪ Ω₀.hidden.toFinset ∧
        ∀ b, o = some b → b ∉ Ω₀.hidden.toFinset)))
    {s t : Env} {ρ_s ρ_t : Path}
    (hR : ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s)
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hCt : C t ρ_t β₀ β → C s ρ_s β₀ β)
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) C
      (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ ReorgEnd.KSHidM17 Γs Ω₀ β₀) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) C
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    have hcs : C s ρ_s β₀ β := hCt hC.1
    have hvH : ¬ s.VisiblePath ρ_s ∨ ReorgEnd.KSHidM17 Γs Ω₀ β₀ := by
      rcases hC1 s ρ_s β₀ β hcs with h | ⟨hout₀, hn', -⟩
      · exact .inr h
      · refine .inl ?_
        rintro ⟨x, root, hget, hva⟩
        obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hget] at hb
        cases hb
        have houts : s.OutsideCurFrame ρ_s := by
          unfold Env.OutsideCurFrame at hout₀ ⊢
          rw [hR.2.2]
          exact hout₀
        have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
          Env.mem_outFrames_bindings_iff.mpr ⟨ρ_s.pos, houts, hget⟩
        have ha : β₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
        have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
        rw [Env.hctx_frozen] at hfz
        rcases Finset.mem_union.mp hfz with h | h
        · exact hn' (Finset.mem_union_left _ h)
        · exact hn' (Finset.mem_union_right _ (Env.frz_subset_hidden Γs Ω₀ h))
    exact hn (.inl ⟨hvH, hcs, hs, hfr⟩)

/-- The pull-back of an in-place move for the dead-view extension (round m376A): the start part
    reads only the position, the exemption the hiding folds, the override neither. -/
theorem ReorgEnd.KSClassFD_m376A.move {s t : Env} {ρ_s ρ_t : Path} (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {β₀ : Lifetime} {β : Option Lifetime}
    (h : ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀ t ρ_t β₀ β) :
    ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀ s ρ_s β₀ β := by
  refine ⟨?_, h.2.imp_left fun hn ⟨η, hη, hi⟩ => hn ⟨η, hη, hfold η hi⟩⟩
  rcases h.1 with h' | ⟨hout, hn', hah⟩
  · exact .inl h'
  · refine .inr ⟨?_, hn', hah⟩
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hpos]
    exact hout

end RestAF

end RestAF231

/-! ### Round m371A: the roots with evidence, closed (K1 and W of `reports/bc3-wI-m369.md`)

K1 (ported from m369I's scratch, `reports/bc3-wI-m369.md` cp. 1): a subject below a forgettability
source anywhere on its path, or below an anonymous root (any frame), has its kill-step at its view
from the run state alone. W (`Core/TckScoped371.lean`): below a named current-frame root of `S`, the
hidden-free entry source read down the path leaves no live witness at a subject of the residual's
class. -/

section TckM371A

variable {Δ : TyVarCtx}

/-- Copy of `Value.forgetStepM40_of_childAt_m273A`. -/
theorem Value.forgetStepM40_of_childAt_m369I {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (hv : ¬ ∃ name, v = .var name c)
    (hvl : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) : v.ForgetStepM40 e c := by
  cases v with
  | var name u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact absurd ⟨name, by rw [hc]⟩ hv
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (.inr (.inl ⟨rfl, ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩))
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (.inr (.inr ⟨rfl, ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩))
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases e with
      | field i =>
          cases ζ with
          | none => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
          | some z =>
              exact .inr ⟨T, n, cons, αs, τs, vs, ηs, z, φ, i, rfl, rfl,
                by simpa [Value.childAt] using hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          exact .inl (.inl (by
            simpa [Value.forgetChildAt, Value.childAt, hvl T n τs vs V rfl] using hc))
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | box u | mutBorrow _ _ _ _ _ u =>
      cases e with
      | deref => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan _ _ u _ _ | fakeMutLoan _ u | shrLoan _ _ _ u | resLoan _ _ _ _ _ u _ _ _ _ _
    | activatedResLoan _ _ _ _ _ u | activatedResBorrow _ _ _ _ u
    | cyclicResLoan _ _ _ _ _ _ _ u =>
      cases e with
      | loan => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse _ _ u _ _ =>
      cases e with
      | ifThenElse => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc
  | bot o _ | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- Copy of `Forgettable.forgetAll_mutBorrow_m273A`. -/
theorem Forgettable.forgetAll_mutBorrow_m369I {Γ : BC.LftCtx} (hD : D.WellFormed) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.AnchorsInM40 Γ →
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], _, _, _, _, _, hf, hwf, hlive, _, hr =>
      Forgettable.forgetAlong_mutBorrow (P := []) hD hf hwf hlive trivial hr
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hanc, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      have hlc : ∀ η ∈ c.hidden, η ∈ Γ.live := fun η hη => hlive η (hr1.hidden_subset η hη)
      by_cases hvar : ∃ name, v = .var name c
      · obtain ⟨name, rfl⟩ := hvar
        cases hf with
        | var hv hfv =>
            cases hv
            obtain ⟨τ, -, hwc, -, -, -, hfc, -⟩ := hwf
            exact Forgettable.forgetAll_mutBorrow_m369I hD (hfc hfv) hwc hlc (hanc.read hr1) hrc
        | _ => simp_all
      · obtain ⟨Α'', inside', hfc⟩ :=
          hf.forgetStepM40 (Value.forgetStepM40_of_childAt_m369I hc hvar fun _ _ _ _ _ he => by
            subst he
            obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hwf
            obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV
            omega) hwf hlive hanc
        exact Forgettable.forgetAll_mutBorrow_m369I hD hfc (hwf.read_at hr1) hlc (hanc.read hr1)
          hrc

/-- A forgettability source on the path (m273A's `Value.SourceOnPath_m273A`, restated here). -/
def Value.SourceOnPath_m369I (root : Value) (P : PathElems) : Prop :=
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y c : Value),
    P = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c

/-- Copy of `Env.killForm_belowSource_m273A`, in the path form: any binding, any frame. -/
theorem Env.killForm_sourceOnPath_m369I {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {P : PathElems}
    (hsrc : root.SourceOnPath_m369I P) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  obtain ⟨P₁, e, P₂, y, c, rfl, hy, hc⟩ := hsrc
  have hD := hwf.declsWf
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrc : Read root (P₁ ++ [e]) c :=
    Read.append hy (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hc, .base rfl rfl⟩)
  have hr₂ : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨m, hm, hmr⟩ := Read.split (π₀ := P₁ ++ [e]) (π₁ := P₂) (by simpa using hr)
    obtain rfl := Read.det hm hrc
    exact hmr
  obtain ⟨Α, hwy⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁⟩) (.base hl hy)
  obtain ⟨Α', inside, hfc⟩ := hwy.forgetSource hc
  obtain ⟨Α'', hwc⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc)
  exact Forgettable.forgetAll_mutBorrow_m369I hD hfc hwc
    (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc) η hη)))
    ((Env.anchorsIn_hctx_m40 hmem).read hrc) hr₂

/-- Copy of `Env.AnonOuterKillForm_m270I.of_wf_m273A` WITHOUT its frame premise: every mutable
    borrow below an anonymous binding, in any frame, has its kill-step at its view. -/
theorem Env.killForm_anon_m369I {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    {i : Nat} {root : Value} (hget : Ω.bindings[i]? = some (.anon, root)) {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  have hD := hwf.declsWf
  have hmem : (BC.Binder.anon, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨Α, hwr⟩ := hwf.wellFormed_read_hctx (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
  exact Forgettable.forgetAll_mutBorrow_m369I hD (hanon hmem rfl) hwr
    (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨i, []⟩) (.base hl (.base rfl rfl)) η hη)))
    (Env.anchorsIn_hctx_m40 hmem) hr

/-- **TCK-OPEN, the source-on-path and anonymous slices, at a run state** (m369I): at a state `u`
    of the checked run (`hu₁`, with the reorganization invariant at its end), a subject below a
    forgettability source anywhere on its path, or below an anonymous root (any frame), has the
    conclusion of the residue (`Env.EstClausesV_m303I`) — through the kill-step at its view and
    `Env.estPair_of_killStep_m107B` (the view below `α₀` by `u`'s well-formedness). -/
theorem ReorgEnd.tck_sourceOrAnon_m369I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω u Ω_f : Env} {Ω'_r : BC.Env}
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hΞ : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f)
    {π : Path} {b : BC.Binder} {root : Value} (hb : u.bindings[π.pos]? = some (b, root))
    (hcase : b = .anon ∨ root.SourceOnPath_m369I π.projs)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  obtain ⟨hwfu, hanon, hclu⟩ := hu₁.stateFacts hinvf hΞ
  have hD := hwfu.declsWf
  obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  cases hb'
  have hv : HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
    rcases hcase with rfl | hs
    · have h := Env.killForm_anon_m369I hwfu (by rw [hclu]; exact hanon) hb hrd
      rw [hclu] at h
      exact h
    · have h := Env.killForm_sourceOnPath_m369I hwfu hb hs hrd
      rw [hclu] at h
      exact h
  have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
  rw [hclu] at hwb
  obtain ⟨Α, hvw⟩ := hwb.read hrd hD
  exact ⟨Env.estPair_of_killStep_m107B hvw.1 hv, fun _ => hv⟩

/-! ### The witness lemma W (copied from `M369IWitnessScratch.lean`) -/

/-- **(N-α)**: a witness below a dead view is dead. -/
theorem ReorgEnd.witness_deadView_m369I {Ξ : BC.LftCtx} {α b' : Option Lifetime}
    (hd : BC.LftDead Ξ α) (hge : BC.LftGe Ξ α b') : BC.LftDead Ξ b' :=
  hd.leDead hge

/-- **W, the scoped witness** (statement; the strengthened conclusion of
    `Env.killStep_of_rootEvidence` at a run state `x` for a named root of `S`): the kill-step at
    the view, or a live witness `b' ≤ α` which, when it is a hidden lifetime, is hidden by a fold on
    the subject's path. -/
def ReorgEnd.WitnessScoped_m369I (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (x : Env)
    (π : Path) (α : Option Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  HasType D Δ (Ξ.killOpt α) ∅ w τ_p ∨
    ∃ b' : Option Lifetime, ¬ BC.LftDead Ξ b' ∧ BC.LftGe Ξ α b' ∧
      ∀ z, b' = some z → z ∈ x.hidden → x.InsideFoldedHiding π z

/-- **W closes the witness branch** for a hidden `α₀` (the RB slice and S1's current-frame
    endable case): a hidden witness `z ≤ α ≤ α₀` hidden by a fold on the path puts the subject
    inside a fold hiding a lifetime of `{α₀} ∪ chain_Ω(α₀)`; a non-hidden or protected witness
    makes `α₀` protected (`Env.hctx_lftLe_inv`). -/
theorem ReorgEnd.witness_exempt_m369I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω x : Env}
    (hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅)
    (hhx : ∀ a, a ∈ x.hidden ↔ a ∈ Ω.hidden)
    {π : Path} {α₀ : Lifetime} {α b' : Option Lifetime}
    (hαα₀ : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀))
    (hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) b')
    (hge : BC.LftGe (Env.hctx (Γ.kill Alpha) Ω) α b')
    (hsc : ∀ z, b' = some z → z ∈ x.hidden → x.InsideFoldedHiding π z)
    (hα₀ : α₀ ∈ Ω.hidden) (hunp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω) :
    ∃ η ∈ insert α₀ (Env.chain Ω α₀), x.InsideFoldedHiding π η := by
  have hle : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) b' (some α₀) := BC.LftLe.trans hge hαα₀
  cases b' with
  | none => exact absurd (BC.LftDead.emptyDead rfl) hnd
  | some z =>
      by_cases hz : z ∈ Ω.hidden ∧ z ∉ Env.prot (Γ.kill Alpha) Ω
      · obtain ⟨hzh, -⟩ := hz
        have hi := hsc z rfl ((hhx z).mpr hzh)
        refine ⟨z, ?_, hi⟩
        rcases Env.hctx_lftLe_hidden_chain hhwK hle hzh hα₀ hunp with rfl | hc
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hc
      · exfalso
        have hvb : z ∉ Ω.hidden ∨ z ∈ Env.prot (Γ.kill Alpha) Ω := by
          by_cases h1 : z ∈ Ω.hidden
          · exact .inr (by by_contra h2; exact hz ⟨h1, h2⟩)
          · exact .inl h1
        obtain ⟨-, z', hz', hpr⟩ := Env.hctx_lftLe_inv hhwK hle hnd z rfl hvb
        cases hz'
        rcases hpr with hpr | hpr
        · exact hpr hα₀
        · exact hunp hpr

/-- **The residue's class excludes the exempt witness**: `hcls`'s two disjuncts with a LIVE view
    (the dead-view override is excluded by (N-α)) read "no fold of `u` hiding `{α₀} ∪ chain`";
    the chain of the run state equals the start's (anchors and hidden lifetimes kept). -/
theorem ReorgEnd.hcls_noWitness_m369I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω u : Env} {X : List Lifetime} {π : Path} {α₀ : Lifetime} {α : Option Lifetime}
    (hchain : Env.chain u α₀ = Env.chain Ω α₀)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀))))
    (hlive : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α)
    (hex : ∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) : False := by
  rcases hcls with ⟨-, hnc⟩ | ⟨-, hn | ⟨-, hd, -⟩⟩
  · obtain ⟨η, hη, hi⟩ := hex
    refine hnc (hi.toChain ?_)
    rcases Finset.mem_insert.mp hη with rfl | hc
    · exact .inl rfl
    · exact .inr (hchain ▸ hc)
  · exact hn hex
  · exact hlive hd



/-- **`Env.SourceAt` across the batch of hard shared borrows** (the relation `ShrEnvEnd`): each
    step lowers a shared borrow of the batch's source to a dead one (its current lifetime below its
    dead initial one). -/
theorem Env.SourceAt.shrEnvEnd_m371A {Δ : TyVarCtx} {Γ Γv Ξ : BC.LftCtx}
    {Alpha : Finset Lifetime} {S : Set Nat} {Ω Ω' : Env} (hK : Γ.kill Alpha = Ξ)
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hs : ShrEnvEnd Ξ Ω Ω') (h : Env.SourceAt D Δ Γ Γv Alpha S Ω)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.SourceAt D Δ Γ Γv Alpha S Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          refine ih.write hr hw (ShrEnvEnd.variantsWf hprefix hvw) fun _ => ?_
          subst hK
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl
            (.deadLe (hd.leDead (hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)))) (.reflOld rfl)


/-- AnchorsDead at a state of the checked run (the next step's reorganization invariant, or the
    end's). -/
theorem ReorgEnd.Checked.anchorsDead_m371A {Ξ : BC.LftCtx} {u Ω_f : Env} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env}
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hΞf : Ξ = Env.hctx (Γ.kill Alpha) Ω_f)
    (hu : ReorgEnd.Checked D Δ Ξ u Ω_f) : ∀ p ∈ u.bindings, p.2.AnchorsDead Ξ := by
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨c, ⟨-, -, -, Γ₀, A₀, Ω_r, heq, hri⟩, -⟩
  · exact fun p hp => hΞf ▸ hinvf.hiddenWf.2.2.2.1 p.1 p.2 hp
  · exact fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp

/-- **W's closure at a state of the run** (round m371A): at a state `x` well formed in the phase
    context `Ξ` with its facts and the hidden-free source of the roots of `S`, a mutable borrow
    below a named current-frame root of `S`, with `α₀` hidden and unprotected in `kill(Γ, Α)`, has
    its kill-step at its view, or a live view and a fold of `x` on its path hiding a lifetime of
    `{α₀} ∪ chain(α₀)` (`Env.killStep_of_rootEvidenceScoped_m371A`, N-α,
    `ReorgEnd.witness_exempt_m369I`). -/
theorem ReorgEnd.evidenceRoot_core_m371A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω x : Env}
    {S : Set Nat} (hhw : Env.HiddenWf Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup : Env.UpWf Γ Ω) (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hwfx : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) x true)
    (hclx : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) x = Env.hctx (Γ.kill Alpha) Ω)
    (hAD : ∀ p ∈ x.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω))
    (hsrcx : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S x)
    (hhx : ∀ a, a ∈ x.hidden ↔ a ∈ Ω.hidden)
    {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead x ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα₀ : α₀ ∈ Ω.hidden) (hunp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω)
    {y : String} {root : Value} (hb : x.bindings[ρ.pos]? = some (.named y, root))
    (hS : ρ.pos ∈ S) (hlt : ρ.pos < x.curFrame.bindings.length) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p ∨
      (¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
        ∃ η ∈ insert α₀ (Env.chain Ω α₀), x.InsideFoldedHiding ρ η) := by
  classical
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
      rw [hhw.2.1] at hm
      exact Finset.notMem_empty z hm
  obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  cases hb'
  have hgetC : x.curFrame.bindings[ρ.pos]? = some (.named y, root) := by
    rw [Env.curFrame_bindings_getElem? hlt]
    exact hb
  have hnf : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
    intro hfz
    rcases Env.hctx_frozen_sub_prot hfz with h | h
    · exact hhw.not_live α₀ hα₀ (Finset.filter_subset _ _ ((Γ.kill Alpha).frozenLive h))
    · exact hunp h
  have hwb := hwfx.bindingsWf _ (List.mem_of_getElem? hb)
  rw [hclx] at hwb
  obtain ⟨Α, hvw⟩ := hwb.read hrd hwfx.declsWf
  have hαα₀ : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := hvw.1
  rcases Env.killStep_of_rootEvidenceScoped_m371A hKΞ hwfx hclx hAD hb (hsrcx hS hgetC) hrd (.inl hnf)
    with hk | ⟨b', hnd, hge, hsc⟩
  · exact .inl hk
  · refine .inr ⟨fun hd => hnd (ReorgEnd.witness_deadView_m369I hd hge),
      ReorgEnd.witness_exempt_m369I hhwK hhx hαα₀ hnd hge ?_ hα₀ hunp⟩
    exact fun z hz hzu => (hsc z hz).resolve_left fun hl => hhw.not_live z ((hhx z).mp hzu) hl

/-- **TC-K below a named current-frame root of `S`, closed** (round m371A, W): the hidden-free
    entry source of the root (`Env.SimInvariant.sourceAtScoped_m371A`), carried across the batch
    and the run, read down with the scoped evidence (`Env.killStep_of_rootEvidenceScoped_m371A`),
    gives the kill-step at the view, or a live witness `b' ≤ α` that is hidden by a fold on the
    subject's path: at a dead view impossible (N-α), at a live view it puts the subject inside a
    fold hiding `{α₀} ∪ chain(α₀)` (`ReorgEnd.witness_exempt_m369I`), against the class
    (`ReorgEnd.hcls_noWitness_m369I`). -/
theorem ReorgEnd.tck_evidenceRoot_m371A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) {S : Set Nat}
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    {u : Env} {X : List Lifetime}
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀))))
    {x : String} {root : Value} (hb : u.bindings[π.pos]? = some (.named x, root))
    (hS : π.pos ∈ S) (hlt : π.pos < u.curFrame.bindings.length) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hu₀.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq (htr.trans hu₁.toReorgEnd)).symm ▸ hc)
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
    (ReorgEnd.hctx_eq (htr.trans hu₁.toReorgEnd)).symm
  obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf hΞf
  have hAD := ReorgEnd.Checked.anchorsDead_m371A hinvf hΞf hu₁
  /- the hidden-free source of the root at `u` -/
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hsrcu : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S u :=
    Env.SourceAt.checked hKΞ hu₀
      (Env.SourceAt.shrEnvEnd_m371A hKΞ hsb hbatch (hinv.sourceAtScoped_m371A hgroup hup_live hSE)
        hwfΩ.toWellFormed.variantsWf)
  /- `α₀` is hidden and unprotected in `kill(Γ, Α)` (the outer disjunct is excluded) -/
  have hhx : ∀ a, a ∈ u.hidden ↔ a ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hprotu : Env.prot (Γ.kill Alpha) u = Env.prot (Γ.kill Alpha) Ω :=
    Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)
  have hα₀ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
    rcases hcls with ⟨hc, -⟩ | ⟨hc | ⟨hc, -⟩, -⟩
    · obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hc
      have hpr : α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u := by
        by_contra hpr
        exact hn (Finset.mem_sdiff.mpr ⟨hh, hpr⟩)
      refine ⟨(hhx α₀).mp (List.mem_toFinset.mp hh), fun hp => ?_⟩
      rw [← hprotu] at hp
      exact (Finset.mem_sdiff.mp hpr).2 hp
    · obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hc
      exact ⟨(hX α₀).mp (List.mem_toFinset.mp hx),
        fun hp => hn (Env.prot_mono Ω (Finset.filter_subset _ _) hp)⟩
    · unfold Env.OutsideCurFrame at hc
      exact absurd hlt (by omega)
  rcases ReorgEnd.evidenceRoot_core_m371A hhw hgroup hup hup_live hwfu hclu hAD hsrcu hhx hr hα₀.1 hα₀.2 hb hS
      hlt with hk | ⟨hlive, hex⟩
  · obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hb] at hb'
    cases hb'
    have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
    rw [hclu] at hwb
    obtain ⟨Α, hvw⟩ := hwb.read hrd hwfu.declsWf
    exact ⟨Env.estPair_of_killStep_m107B hvw.1 hk, fun _ => hk⟩
  · exfalso
    have hchain : Env.chain u α₀ = Env.chain Ω α₀ :=
      Env.chain_congr_perm (fun a => hhx a) (ReorgEnd.anchors_iff htr) α₀
    exact ReorgEnd.hcls_noWitness_m369I hchain hcls hlive hex

/-! ### CE: G19 below a carried cover (round m380A, T5a of `reports/bc3-wI-m377.md`)

m377I's scratch (`w4/.../Tests/M377ICoverScratch.lean`) ported: the G19 slice and its L / U split,
W's closure at a cover node and the residue's conclusion below a cover; the cover is an **entry
cover** of the phase start (`ReorgEnd.EntryCovered_m380A`, `Env.CoverAt_m380A`), carried along the
batch and the run (`Env.CoverAt_m380A.shrEnvEnd`, `.checked`, `Core/G19Cover380.lean`). -/

/-- **The G19 slice** (m377I, cp. 1): the first disjunct of `ReorgEnd.TckOpenSlice` together with
    the residue's `hroot` (named root, no source on the path, not a current-frame root of `S`) and
    the hidden unprotected `α₀` of `hcls`. At the CallPtr `End {γ}`, `Γ` is `Γc.freshBelow γ` and
    `Alpha = {γ}`. -/
def ReorgEnd.G19Slice_m377I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω u : Env) (S : Set Nat) (π : Path) (α₀ : Lifetime) : Prop :=
  π.pos < u.curFrame.bindings.length ∧ α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω ∧
    (∃ (x : String) (r₀ : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r₀) ∧
      ¬ r₀.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) ∧
    (∃ (x : String) (root : Value), u.bindings[π.pos]? = some (.named x, root) ∧
      ¬ root.SourceOnPath_m369I π.projs ∧ ¬ (π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length))

/-- G19-L: the protection of `α₀` is lost in this End (its chain reaches only dying lifetimes). -/
def ReorgEnd.G19L_m377I (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω : Env) (α₀ : Lifetime) :
    Prop :=
  α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) Ω

/-- G19-U: `α₀` is unprotected already at the entry (Route K's class `ReorgEnd.KSClass`). -/
def ReorgEnd.G19U_m377I (Γ : BC.LftCtx) (Ω : Env) (α₀ : Lifetime) : Prop :=
  α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω

/-- The slice's `α₀` is L or U. -/
theorem ReorgEnd.G19Slice_m377I.l_or_u {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω u : Env} {S : Set Nat} {π : Path} {α₀ : Lifetime}
    (h : ReorgEnd.G19Slice_m377I D Δ Γ Alpha Ω u S π α₀) :
    ReorgEnd.G19L_m377I Γ Alpha Ω α₀ ∨ ReorgEnd.G19U_m377I Γ Ω α₀ := by
  classical
  by_cases hp : α₀ ∈ Env.prot Γ Ω
  · exact .inl (Finset.mem_sdiff.mpr ⟨hp, h.2.2.1⟩)
  · exact .inr (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h.2.1, hp⟩)

/-- **W's closure at a cover** (m377I, twin of `ReorgEnd.evidenceRoot_core_m371A`): at a state `x`
    of the phase, a mutable borrow below a cover node `⟨pos, Q⟩` whose source is valid in `Γ`
    (hidden-free), with `α₀` hidden and unprotected in `kill(Γ, Α)`, has its kill-step at its
    view, or a live view and a fold of `x` on its path hiding a lifetime of `{α₀} ∪ chain(α₀)`. -/
theorem ReorgEnd.evidenceCover_core_m377I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω x : Env} (hhw : Env.HiddenWf Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup : Env.UpWf Γ Ω) (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hwfx : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) x true)
    (hclx : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) x = Env.hctx (Γ.kill Alpha) Ω)
    (hAD : ∀ p ∈ x.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω))
    (hhx : ∀ a, a ∈ x.hidden ↔ a ∈ Ω.hidden)
    {pos : Nat} {Q P : PathElems} {c : Value} (henv : EnvRead x ⟨pos, Q⟩ c)
    (hsrc : BCValueEndableSource D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) c.toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα₀ : α₀ ∈ Ω.hidden) (hunp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p ∨
      (¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
        ∃ η ∈ insert α₀ (Env.chain Ω α₀), x.InsideFoldedHiding ⟨pos, Q ++ P⟩ η) := by
  classical
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
      rw [hhw.2.1] at hm
      exact Finset.notMem_empty z hm
  have hnf : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
    intro hfz
    rcases Env.hctx_frozen_sub_prot hfz with h | h
    · exact hhw.not_live α₀ hα₀ (Finset.filter_subset _ _ ((Γ.kill Alpha).frozenLive h))
    · exact hunp h
  have henvT : EnvRead x ⟨pos, Q ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := henv.append hr
  obtain ⟨b₀, root, hb, hrd⟩ := EnvRead.iff_bindings.mp henvT
  have hwb := hwfx.bindingsWf _ (List.mem_of_getElem? hb)
  rw [hclx] at hwb
  obtain ⟨Α, hvw⟩ := hwb.read hrd hwfx.declsWf
  have hαα₀ : BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := hvw.1
  rcases Env.killStep_of_coverEvidenceScoped_m377I hKΞ hwfx hclx hAD henv hsrc hr hnf
    with hk | ⟨b', hnd, hge, hsc⟩
  · exact .inl hk
  · refine .inr ⟨fun hd => hnd (ReorgEnd.witness_deadView_m369I hd hge),
      ReorgEnd.witness_exempt_m369I hhwK hhx hαα₀ hnd hge ?_ hα₀ hunp⟩
    exact fun z hz hzu => (hsc z hz).resolve_left fun hl => hhw.not_live z ((hhx z).mp hzu) hl

/-- **G19 below a carried cover, closed** (m377I, twin of `ReorgEnd.tck_evidenceRoot_m371A`, the
    cover at the run state `u` given): a current-frame subject of `hcls` below the cover
    `⟨π.pos, Q⟩` whose source is hidden-free has the residue's conclusion. -/
theorem ReorgEnd.tck_evidenceCover_m377I {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω u : Env} {X : List Lifetime} (hhw : Env.HiddenWf Γ Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup : Env.UpWf Γ Ω) (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hwfu : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) u true)
    (hclu : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) u = Env.hctx (Γ.kill Alpha) Ω)
    (hAD : ∀ p ∈ u.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω))
    (hhx : ∀ a, a ∈ u.hidden ↔ a ∈ Ω.hidden)
    (hprotu : Env.prot (Γ.kill Alpha) u = Env.prot (Γ.kill Alpha) Ω)
    (hchain : ∀ a, Env.chain u a = Env.chain Ω a)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    {π : Path} {Q P : PathElems} (hπ : π.projs = Q ++ P) {c : Value}
    (hcovu : EnvRead u ⟨π.pos, Q⟩ c)
    (hsrc : BCValueEndableSource D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) c.toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hlt : π.pos < u.curFrame.bindings.length)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  have hα₀ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
    rcases hcls with ⟨hc, -⟩ | ⟨hc | ⟨hc, -⟩, -⟩
    · obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hc
      have hpr : α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u := by
        by_contra hpr
        exact hn (Finset.mem_sdiff.mpr ⟨hh, hpr⟩)
      refine ⟨(hhx α₀).mp (List.mem_toFinset.mp hh), fun hp => ?_⟩
      rw [← hprotu] at hp
      exact (Finset.mem_sdiff.mp hpr).2 hp
    · obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hc
      exact ⟨(hX α₀).mp (List.mem_toFinset.mp hx),
        fun hp => hn (Env.prot_mono Ω (Finset.filter_subset _ _) hp)⟩
    · unfold Env.OutsideCurFrame at hc
      exact absurd hlt (by omega)
  obtain ⟨b₀, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
  rw [hclu] at hwb
  obtain ⟨Α, hvw⟩ := hwb.read hrd hwfu.declsWf
  have hrc : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr' : EnvRead u ⟨π.pos, Q ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [← hπ]; exact hr
    obtain ⟨c', hc', hrc'⟩ := EnvRead.split hr'
    obtain rfl := EnvRead.det hc' hcovu
    exact hrc'
  rcases ReorgEnd.evidenceCover_core_m377I hhw hgroup hup hup_live hwfu hclu hAD hhx hcovu hsrc hrc hα₀.1 hα₀.2
      with hk | ⟨hlive, hex⟩
  · exact ⟨Env.estPair_of_killStep_m107B hvw.1 hk, fun _ => hk⟩
  · exfalso
    have hπ' : (⟨π.pos, Q ++ P⟩ : Path) = π := by rw [← hπ]
    rw [hπ'] at hex
    exact ReorgEnd.hcls_noWitness_m369I (hchain α₀) hcls hlive hex

/-- **CE: G19 below an entry cover, closed** (round m380A): the entry cover
    (`ReorgEnd.EntryCovered_m380A`) is carried across the batch (`Env.CoverAt_m380A.shrEnvEnd`) and
    the run to `u` (`Env.CoverAt_m380A.checked`), then `ReorgEnd.tck_evidenceCover_m377I`. -/
theorem ReorgEnd.tck_entryCover_m380A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    {u : Env} {X : List Lifetime}
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hlt : π.pos < u.curFrame.bindings.length)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀))))
    (hce : ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hu₀.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq (htr.trans hu₁.toReorgEnd)).symm ▸ hc)
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
    (ReorgEnd.hctx_eq (htr.trans hu₁.toReorgEnd)).symm
  obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf hΞf
  have hAD := ReorgEnd.Checked.anchorsDead_m371A hinvf hΞf hu₁
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  obtain ⟨Q, P, hπ, hcov, -⟩ := hce
  obtain ⟨-, c, hc, hsrc⟩ :=
    Env.CoverAt_m380A.checked hKΞ hu₀ (Env.CoverAt_m380A.shrEnvEnd hKΞ hsb hbatch hcov
        hwfΩ.toWellFormed.variantsWf)
  exact ReorgEnd.tck_evidenceCover_m377I hhw hgroup hup hup_live hwfu hclu hAD (ReorgEnd.hidden_iff htr)
    (Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr))
    (fun a => Env.chain_congr_perm (fun b => ReorgEnd.hidden_iff htr b) (ReorgEnd.anchors_iff htr) a)
    hX hπ hc hsrc hr hlt hcls

/-- **S1 at a landing below a root with evidence** (round m371A, the state route of
    `reports/bc3-wI-m369.md` cp. 2): at a state `t` of the run (`Env.StateFactsM21`, reached from the
    batch), a member of Route K's class at a current-frame position whose root is anonymous or in
    `S` has its kill-step at its view: K1 (`Env.killForm_anon_m369I`) or W's closure
    (`ReorgEnd.evidenceRoot_core_m371A`, whose fold on the path is excluded by the class).
    Round m376A: stated at the dead-view extension `ReorgEnd.KSClassFD_m376A` (⊇ `KSClass`); a
    member by the override has a dead view, which W's closure excludes with the fold (N-α). -/
theorem ReorgEnd.ksE_form_m371A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {S : Set Nat}
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    {t : Env} (hft : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) t)
    (hct : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b t)
    {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hc : ReorgEnd.KSClassFD_m376A Γ Alpha Ω t ρ α₀ α)
    (hE : ReorgEnd.EvRootPos_m371A Ω S ρ)
    (hr : EnvRead t ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω t :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hct.toReorgEnd
  obtain ⟨hwft, hanont, hclt, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hft
  have hAD : ∀ p ∈ t.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hsh : Env.ShapeBack Ω t := Env.ShapeBack.of_reorgEnd htr
  obtain ⟨r₀, hb₀⟩ := hsh.1 _ b root hb
  have hlt : ρ.pos < t.curFrame.bindings.length := by
    have h2 := hsh.2
    have h1 := hE.1
    omega
  cases b with
  | anon =>
      have h := Env.killForm_anon_m369I hwft (by rw [hclt]; exact hanont) hb hrd
      rw [hclt] at h
      exact h
  | named y =>
      have hS : ρ.pos ∈ S := by
        rcases hE.2 _ r₀ hb₀ with h | h
        · cases h
        · exact h
      have hα₀ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
        rcases hc.1 with h | ⟨hout, -⟩
        · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
          exact ⟨List.mem_toFinset.mp h1,
            fun hp => h2 (Env.prot_mono Ω (Finset.filter_subset _ _) hp)⟩
        · unfold Env.OutsideCurFrame at hout
          exact absurd hE.1 (by omega)
      have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
        simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
      have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
        Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
          (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
      have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
          BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
        intro ρ ℓ α₀ τ₀ α τ hr
        obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
        exact hle.lftLe hv.1
      have hsrct : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S t :=
        Env.SourceAt.checked hKΞ hct
          (Env.SourceAt.shrEnvEnd_m371A hKΞ hsb hbatch (hinv.sourceAtScoped_m371A hgroup hup_live hSE)
        hwfΩ.toWellFormed.variantsWf)
      rcases ReorgEnd.evidenceRoot_core_m371A hhw hgroup hup hup_live hwft hclt hAD hsrct
          (ReorgEnd.hidden_iff htr) hr hα₀.1 hα₀.2 hb hS hlt with hk | ⟨hlive, hex⟩
      · exact hk
      · rcases hc.2 with hn | ⟨-, hd, -⟩
        · exact absurd hex hn
        · exact absurd hd hlive

/-- **S1 at a landing below an entry cover** (round m380A, T5b's G19-U half; twin of
    `ReorgEnd.ksE_form_m371A`): at a state `t` of the run, a member of Route K's class at a
    current-frame position below an entry cover has its kill-step at its view — the cover carried to
    `t` (`Env.CoverAt_m380A.shrEnvEnd`, `.checked`), W's closure at the cover
    (`ReorgEnd.evidenceCover_core_m377I`), whose fold on the path (live view) is excluded by the
    class's exemption and whose dead view by its override. -/
theorem ReorgEnd.ksCover_form_m380A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    {t : Env} (hft : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) t)
    (hct : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b t)
    {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hc : ReorgEnd.KSClassFD_m376A Γ Alpha Ω t ρ α₀ α)
    (hlt₀ : ρ.pos < Ω.curFrame.bindings.length)
    (hce : ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω ρ)
    (hr : EnvRead t ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω t :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hct.toReorgEnd
  obtain ⟨hwft, -, hclt, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hft
  have hAD : ∀ p ∈ t.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp
  have hα₀ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
    rcases hc.1 with h | ⟨hout, -⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
      exact ⟨List.mem_toFinset.mp h1,
        fun hp => h2 (Env.prot_mono Ω (Finset.filter_subset _ _) hp)⟩
    · unfold Env.OutsideCurFrame at hout
      exact absurd hlt₀ (by omega)
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  obtain ⟨Q, P, hπ, hcov, -⟩ := hce
  obtain ⟨-, c, hcr, hsrc⟩ :=
    Env.CoverAt_m380A.checked hKΞ hct (Env.CoverAt_m380A.shrEnvEnd hKΞ hsb hbatch hcov
        hwfΩ.toWellFormed.variantsWf)
  have hrc : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr' : EnvRead t ⟨ρ.pos, Q ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [← hπ]; exact hr
    obtain ⟨c', hc', hrc'⟩ := EnvRead.split hr'
    obtain rfl := EnvRead.det hc' hcr
    exact hrc'
  rcases ReorgEnd.evidenceCover_core_m377I hhw hgroup hup hup_live hwft hclt hAD (ReorgEnd.hidden_iff htr) hcr
      hsrc hrc hα₀.1 hα₀.2 with hk | ⟨hlive, hex⟩
  · exact hk
  · have hρ : (⟨ρ.pos, Q ++ P⟩ : Path) = ρ := by rw [← hπ]
    rw [hρ] at hex
    rcases hc.2 with hn | ⟨-, hd, -⟩
    · exact absurd hex hn
    · exact absurd hd hlive

/-- **`ReorgEnd.startClassFormsRestS_run_m231B` with state facts `F = StateFactsM21 ∧ G`** (round
    m371A): the class and the step sources carry an extra state predicate `G` (here: being a state of
    the checked run), supplied with the facts by `hF`. -/
theorem ReorgEnd.startClassFormsRestSF_run_m371A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {G : Env → Prop}
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧ G x)
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hCb : ∀ x y, Env.ClassBackM231 C x y)
    (hCn : ∀ x y ρ α₀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α →
      (∀ η, x.InsideFoldedHiding ρ η → y.InsideFoldedHiding ρ η) → C y ρ α₀ none → C x ρ α₀ α)
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C Ω)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) C
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧ G x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧ G s))) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb fun _ => hCb _ _
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1.1, h.1.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx.1 hfr hr)
    (fun _ => hCb _ _) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ => hCb _ _)
    (fun _ ρ _ α₀ α _ _ _ _ hd g h => hCn _ _ ρ α₀ α hd g h) hmv
    hsteps (fun h => ⟨ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h,
      ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch h⟩) hF hb


/-- **`Env.ClassKillFormsMovingRest.ks_of_cur_m231B` with state facts `StateFactsM21 ∧ G` and the
    landings at `E` closed** (round m371A): the rest also follows when its give-back fields are asked
    off `Ω₀.OutsideCurFrame ∨ E`, given the forms of the class's members at `E` from the target
    state (`hEform`). Round m376A: stated at the dead-view extension `ReorgEnd.KSClassFD_m376A`
    (the give-back slice reads only the start part, `ReorgEnd.startPart_gbSliceN_m376A`; the
    in-place moves pull the class back, `ReorgEnd.classTransfer_m376A`,
    `ReorgEnd.KSClassFD_m376A.move`). -/
theorem Env.ClassKillFormsMovingRest.ks_of_curE_m371A {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} {G : Env → Prop} {E : Path → Prop} (hG : Env.GiveBackFormsM44 D Δ)
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅)
    (hEform : ∀ {t : Env} {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) t →
      G t → ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀ t ρ α₀ α → E ρ →
      EnvRead t ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt α) ∅ w τ_p)
    (hcur : Env.ClassKillFormsMovingRestOff_m231B D Δ (Env.hctx (Γs.kill Alpha) Ω₀)
      (ReorgEnd.KSHidM17 Γs Ω₀)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x ∧ G x))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧ G s))
      (fun ρ => Ω₀.OutsideCurFrame ρ ∨ E ρ)) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSHidM17 Γs Ω₀)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x ∧ G x))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧ G s)) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (.inr (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2.1 hr
          hc.1.1 hc.2.1.1 ho)) hnP
    by_cases hE : E (π_l ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.mutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ
        w' (not_or_intro hnP (not_or_intro ho hE)) hr hvis hc hn
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1 hw.curFrame_bindings_length hR.2.2.1
        hr' hc.1.1 hc.2.1.1 ho) hnP
    by_cases hE : E (π_l ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw).append hr')
    · exact hcur.virtualMutLoan hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
        (not_or_intro hnP (not_or_intro ho hE)) hr' hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀)
      (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) (fun _ _ _ _ h => h.1) hR.1.1 hR.1.2 hR.2.2.1
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩))
      (ReorgEnd.KSClassFD_m376A.move (by rfl) ?_) ⟨hC.1, hC.2.1.1, hC.2.2⟩
      (fun h => hn (h.imp_left fun ⟨hv, hc', hsf, hnf⟩ => ⟨hv, hc', ⟨hsf, hR.2.2.2⟩, hnf⟩))
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (.inr (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2.1 hr
          hc.1.1 hc.2.1.1 ho)) hnP
    by_cases hE : E (π_l ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.pinnedMutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β'
        σ_0 σ w' (not_or_intro hnP (not_or_intro ho hE)) hr hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀)
      (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) (fun _ _ _ _ h => h.1) hR.1.1 hR.1.2 hR.2.2.1
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩))
      (ReorgEnd.KSClassFD_m376A.move (by rfl) ?_) ⟨hC.1, hC.2.1.1, hC.2.2⟩
      (fun h => hn (h.imp_left fun ⟨hv, hc', hsf, hnf⟩ => ⟨hv, hc', ⟨hsf, hR.2.2.2⟩, hnf⟩))
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
          cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
      exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
        (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2.1 hr
          hc.1.1 hc.2.1.1 ho) hr
    by_cases hE : E (π_l ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicMutBorrow hwf hΞ hR hO hrb hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w'
        (not_or_intro ho hE) hr hvis hc hn
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_b ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
          cases res_b with
          | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
      exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH
        hw₁ hw₂ hhid (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2.1 hr
          hc.1.1 hc.2.1.1 ho) hr
    by_cases hE : E (π_b ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.resBorrowActivate hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
        S_t ℓ' β₀' β' σ_0 σ w' (not_or_intro hnP (not_or_intro ho hE)) hr hvis hc hn
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFD_m376A Γs Alpha Ω₀)
      (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) (fun _ _ _ _ h => h.1) hR.1.1 hR.1.2 hR.2.2.1
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩))
      (ReorgEnd.KSClassFD_m376A.move (by rfl) ?_) ⟨hC.1, hC.2.1.1, hC.2.2⟩
      (fun h => hn (h.imp_left fun ⟨hv, hc', hsf, hnf⟩ => ⟨hv, hc', ⟨hsf, hR.2.2.2⟩, hnf⟩))
    exact EnvWrite.ifhMove_m231B hro hch
      (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
      hleaf hollnf S
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_b ++ S_t)
    · have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
        Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
          simp [Value.hidden, hseq.hidden_eq])
      exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
        (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
          (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2.1 hr
          hc.1.1 hc.2.1.1 ho) hr
    by_cases hE : E (π_b ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicResBorrow hwf hΞ hR hO hrl hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w'
        (not_or_intro hnP (not_or_intro ho hE)) hr hvis hc hn
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr hvis hc hn
    by_cases ho : Ω₀.OutsideCurFrame (π_l ++ S_t)
    · exact absurd (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1 hw.curFrame_bindings_length hR.2.2.1
        hr hc.1.1 hc.2.1.1 ho) hnP
    by_cases hE : E (π_l ++ S_t)
    · exact hEform hc.2.1.1 hc.2.1.2 hc.1 hE ((EnvWrite.read_written hw).append hr)
    · exact hcur.cyclicResBorrowMutReturn hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀' β σ_0 σ w'
        (not_or_intro hnP (not_or_intro ho hE)) hr hvis hc hn

/-! ### Round m384A: Route K at the outer part of its dead-view class

Route K's class `ReorgEnd.KSClassFD_m376A` restricted to the positions that are outer at the phase
start (`ReorgEnd.KSClassFDO_m384A`). Its moving rest needs no current-frame landing: a member landed by
a give-back is at an outer position, where it is on the give-back slice (`Env.GiveBackFormsM44`), and
the in-place moves keep the position. So Route K's run gives the kill-step at the view of every outer
member with no residue (`Env.ClassKillFormsMovingRest.ksO_m384A`), and the outer subjects of the
TC-K residual are closed (`ReorgEnd.tckOuter_m384A`). -/

/-- Proof-only (round m384A): **Route K's dead-view class at the positions outer at the phase start**. -/
def ReorgEnd.KSClassFDO_m384A (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => ReorgEnd.KSClassFD_m376A Γ Alpha Ω₀ u π α₀ α ∧ Ω₀.OutsideCurFrame π

/-- The pull-back of an in-place move for the outer class (round m384A). -/
theorem ReorgEnd.KSClassFDO_m384A.move {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    {s t : Env} {ρ_s ρ_t : Path} (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {β₀ : Lifetime} {β : Option Lifetime}
    (h : ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀ t ρ_t β₀ β) :
    ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀ s ρ_s β₀ β := by
  refine ⟨ReorgEnd.KSClassFD_m376A.move hpos hfold h.1, ?_⟩
  have h2 := h.2
  unfold Env.OutsideCurFrame at h2 ⊢
  rw [hpos]
  exact h2

/-- **Route K's moving rest at the outer class** (round m384A): every landed member is at an outer
    position, hence on the give-back slice; the in-place moves pull the class back. No current-frame
    landing is asked (twin of `Env.ClassKillFormsMovingRest.ks_of_curE_m371A` without `hcur`). -/
theorem Env.ClassKillFormsMovingRest.ksO_m384A {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} (hG : Env.GiveBackFormsM44 D Δ)
    (hhw : Ω₀.hidden.toFinset ∩ Γs.lifetimes = ∅) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSHidM17 Γs Ω₀)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀)
        (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀)))
      (fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧
          Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l _ _ hR _ _ _
      _ _ _ hw₁ _ hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr
        hc.1.1.1 hc.2.1 hc.1.2)) hnP
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' _ hc _
    exact absurd (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1 hw.curFrame_bindings_length hR.2.2
      hr' hc.1.1.1 hc.2.1 hc.1.2) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀)
      (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) (fun _ _ _ _ h => h.1.1) hR.1.1 hR.1.2 hR.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩))
      (ReorgEnd.KSClassFDO_m384A.move (by rfl) ?_) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _
      _ _ _ _ hw₁ _ hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
      (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr
        hc.1.1.1 hc.2.1 hc.1.2)) hnP
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀)
      (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) (fun _ _ _ _ h => h.1.1) hR.1.1 hR.1.2 hR.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩))
      (ReorgEnd.KSClassFDO_m384A.move (by rfl) ?_) hC hn
    exact EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
      (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
      (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc (fun e => by cases e with | _ => rfl)
      (fun _ _ _ _ _ _ _ _ h => by cases h) S
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq hw₂ hhid
      (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr
        hc.1.1.1 hc.2.1 hc.1.2) hr
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Call.Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw hnlH
      hw₁ hw₂ hhid (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr
        hc.1.1.1 hc.2.1 hc.1.2) hr
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    refine ReorgEnd.classTransfer_m376A (C := ReorgEnd.KSClassFDO_m384A Γs Alpha Ω₀)
      (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) (fun _ _ _ _ h => h.1.1) hR.1.1 hR.1.2 hR.2.2
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩))
      (ReorgEnd.KSClassFDO_m384A.move (by rfl) ?_) hC hn
    exact EnvWrite.ifhMove_m231B hro hch
      (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
      hleaf hollnf S
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Call.Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂ hhid
      (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1
        (hw₂.curFrame_bindings_length.trans hw₁.curFrame_bindings_length) hR.2.2 hr
        hc.1.1.1 hc.2.1 hc.1.2) hr
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr _ hc _
    exact absurd (ReorgEnd.startPart_gbSliceN_m376A hhw hR.1.1 hw.curFrame_bindings_length hR.2.2
      hr hc.1.1.1 hc.2.1 hc.1.2) hnP

end TckM371A

private theorem Write.mutBorrow_back_of_noMutBorrow {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {v_c old new v'_c : Value} {Q S : PathElems}
    (hro : Read v_c Q old) (hwi : Write v_c Q new v'_c) (hno : new.NoMutBorrow)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : v_c.VariantsWf D Δ.toBC)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w' : Value}
    (hr : Read v'_c S (.mutBorrow ℓ β₀ β σ_0 σ w')) :
    ∃ w₀, Read v_c S (.mutBorrow ℓ β₀ β σ_0 σ w₀) ∧
      ∀ Α, BC.Subtype D Δ.toBC Ξ Α w'.toBC w₀.toBC := by
  rcases Write.read_cases hwi hr with ⟨-, hr₀⟩ | ⟨R, -, hrn⟩ | ⟨R, hQ, hRne, y, hry, hwy⟩
  · exact ⟨w', hr₀, fun _ => .reflOld rfl⟩
  · exact absurd hrn (hno R _ _ _ _ _ _)
  · cases R with
    | nil => exact absurd rfl hRne
    | cons e R =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        subst hQ
        obtain ⟨m, hm, hmr⟩ := hro.split
        obtain rfl := Read.det hm hry
        obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, Option.some.injEq] at hce
        subst hce
        exact ⟨w₀, hry, hw₀.subtype_back_le hcr hsub ((hvw.read hry).child (e := .deref) rfl)⟩

/-- Outer non-hidden non-frozen `FrozenKillStepsKeep` along a checked End run (without restricting
    the view `α` to be non-hidden): covers `α₀ ∉ Γ.frozen ∪ Ω.hidden` in `ReorgEnd.tckOuter_m384A`
    including when `α = some a` with `a ∈ Ω.hidden`. -/
private theorem ReorgEnd.outerNonHidKeep_run {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f u : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f) :
    Env.FrozenKillStepsKeep D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden.toFinset (fun _ => ∅) u := by
  classical
  set K := Γ.kill Alpha
  set Ξ := Env.hctx K Ω
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have htrace : ReorgEnd D Δ Ξ Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans (hu₀.trans hu₁).toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ K.live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have h0 : Env.FrozenKillStepsKeep D Δ K Ξ Ω.hidden.toFinset (fun _ => ∅) Ω := by
    rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, -⟩
    rcases hcond with hh | ⟨hout, hnf⟩
    · exact absurd (Finset.mem_sdiff.mp hh).1 (Finset.mem_sdiff.mp hh).2
    · have hα₀nf : α₀ ∉ Γ.frozen := fun hf =>
        hnf (Finset.mem_union_left _ (by rw [hgroup.killSet_frozen]; exact hf))
      have hα₀nh : α₀ ∉ Ω.hidden := fun hh =>
        hnf (Finset.mem_union_right _ (List.mem_toFinset.mpr hh))
      have hnoifhc : ¬ Ω.InsideFoldedHidingChain π_b α₀ := fun hc =>
        hα₀nh (ReorgEnd.KSClass.notHidden_ifh_m231B (D := D) (Δ := Δ) (Ξ := Ξ) .refl hα₀nh
          ((Env.ifhChain_iff_m231B Ω π_b α₀).mp hc))
      have h1 := hfks2.1 π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨hout, by
        simp only [Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hα₀nf, hα₀nh⟩⟩, hnoifhc⟩
      refine ⟨fun ha => ?_, fun hne => (h1.2 hne).mono (hle.kill (some α₀))⟩
      rcases ha with rfl | ⟨hd, hl⟩
      · exact (h1.1 (.inl rfl)).mono hle
      · cases α with
        | none => exact (h1.1 (.inl rfl)).mono hle
        | some a =>
            exact hfks2.houter hhw hgroup hup_live π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout
              hα₀nf hα₀nh hd hl
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hfb : Env.FrozenKillStepsKeep D Δ K Ξ Ω.hidden.toFinset (fun _ => ∅) Ω_b :=
    (h0.shrEnvEnd hbatch hwfΩ.toWellFormed.variantsWf hsb).1
  have hnotvis : ∀ {s : Env}, Env.OuterFramesFrozen (Env.hctx Γ Ω) s →
      ∀ {π : Path} {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      EnvRead s π (.mutBorrow ℓ β₀ β σ_0 σ w) → s.OutsideCurFrame π →
      β₀ ∉ K.frozen ∪ s.hidden.toFinset → (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      ¬ s.VisiblePath π := by
    intro s hOF π ℓ β₀ β σ_0 σ w hr hout hnf hh
    rintro ⟨x, root, hget, hva⟩
    obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hget] at hb; cases hb
    have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
      Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, hout, hget⟩
    have ha : β₀ ∈ root.initLfts := Read.initLfts_subset hrd hva (by simp [Value.initLfts])
    have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
    rw [Env.hctx_frozen] at hfz
    rcases Finset.mem_union.mp hfz with h | h
    · exact hnf (Finset.mem_union_left _ (by rw [hgroup.killSet_frozen]; exact h))
    · exact hnf (Finset.mem_union_right _ (List.mem_toFinset.mpr
        ((hh β₀).mpr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)))))
  have hnotfrz : ∀ {s : Env} {β₀ : Lifetime}, (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      β₀ ∉ K.frozen ∪ s.hidden.toFinset → β₀ ∉ Ξ.frozen := by
    intro s β₀ hh hnf hm
    rcases Env.phaseFrozen_m221I hm with h | h
    · exact hnf (Finset.mem_union_left _ (by rw [hgroup.killSet_frozen]; exact h))
    · exact hnf (Finset.mem_union_right _ (List.mem_toFinset.mpr
        ((hh β₀).mpr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)))))
  have hofGB : ∀ {s t : Env} {π_w : Path} {nv : Value},
      Env.StateFactsM21 D Δ Ξ s → Env.StateFactsM21 D Δ Ξ t → EnvWrite s π_w nv t →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      (∀ {S : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
          {w' : Value},
        Env.GBSliceM44 D Δ Ξ s t π_w nv S →
        Read nv S (.mutBorrow ℓ' β₀ β σ_0 σ w') →
        HasType D Δ (Ξ.killOpt β) ∅ w' σ) →
      Env.FrozenKillStepsKeepBelow D Δ K Ξ Ω.hidden.toFinset (fun _ => ∅) s.hidden t π_w := by
    intro s t π_w nv hFs hFt hw hh hgb
    rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
    rcases hcond' with h | ⟨hout', hnf'⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
      exact absurd (List.mem_toFinset.mpr ((hh β₀).mp (List.mem_toFinset.mp h1))) h2
    · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split (pos := π_w.pos) (π₀ := π_w.projs) hr'
      obtain rfl := EnvRead.det hv₁ hw.read_written
      have houtt : t.OutsideCurFrame π_w := by simpa [Env.OutsideCurFrame] using hout'
      have hks := hgb ⟨hFs, hFt, houtt, ℓ', β₀, β, σ_0, σ, w', hrS, .inl (hnotfrz hh hnf')⟩ hrS
      obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr'
      have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hb)
      rw [hFt.2.2.1] at hwb
      obtain ⟨Α, hv⟩ := hwb.read hrd hD
      exact Env.estPair_of_killStep_m107B hv.1 hks
  have hstep_run : ∀ {v : Env}, ReorgEnd.Checked D Δ Ξ Ω_b v → ReorgEnd.Checked D Δ Ξ v Ω_f →
      Env.FrozenKillStepsKeep D Δ K Ξ Ω.hidden.toFinset (fun _ => ∅) v := by
    intro v hv₀
    induction hv₀ with
    | refl => exact fun _ => hfb
    | @tail s t hpre hlast ih =>
        intro hv₁
        have hstep_checked : ReorgEnd.Checked D Δ Ξ s t := Relation.ReflTransGen.single hlast
        have hf := ih (hstep_checked.trans hv₁)
        have hlast_saved := hlast
        obtain ⟨hwfs, -, hstep, hri⟩ := hlast
        have hΞs : Env.hctx Ξ s = Ξ := by
          obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
          rw [heq]; exact Env.hctx_idem _ _
        have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
          fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
        have htrs : ReorgEnd D Δ Ξ Ω s :=
          (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans (ReorgEnd.Checked.toReorgEnd hpre)
        have hhsΩ : ∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden := ReorgEnd.hidden_iff htrs
        have hFs : Env.StateFactsM21 D Δ Ξ s :=
          ReorgEnd.Checked.stateFactsM44 hinv hbatch hpre (hstep_checked.trans hv₁) hinvf
        have hFt : Env.StateFactsM21 D Δ Ξ t :=
          ReorgEnd.Checked.stateFactsM44 hinv hbatch (hpre.tail hlast_saved) hv₁ hinvf
        have hOF : Env.OuterFramesFrozen (Env.hctx Γ Ω) s :=
          ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch hpre
        have hfrom_sub : ∀ {s_env : Env} {ρ_s : Path} {ℓ' : LoanId} {β₀ : Lifetime}
            {β : Option Lifetime} {σ_0 σ : BC.Ty} {w₀ w' : Value},
            Env.FrozenKillStepsKeep D Δ K Ξ Ω.hidden.toFinset (fun _ => ∅) s_env →
            EnvRead s_env ρ_s (.mutBorrow ℓ' β₀ β σ_0 σ w₀) →
            ¬ s_env.VisiblePath ρ_s → s_env.OutsideCurFrame ρ_s →
            β₀ ∉ K.frozen ∪ s_env.hidden.toFinset →
            (∀ Α, BC.Subtype D Δ.toBC Ξ Α w'.toBC w₀.toBC) →
            (β = none ∨ (BC.LftDead Ξ β ∧ BC.LftLive Ξ β₀) → HasType D Δ Ξ ∅ w' σ) ∧
            (β ≠ none → HasType D Δ (Ξ.killOpt (some β₀)) ∅ w' σ) := by
          intro s_env ρ_s ℓ' β₀ β σ_0 σ w₀ w' hfs hr₀ hnv₀ hout₀ hnf₀ hsub
          have hpair := hfs ρ_s ℓ' β₀ β σ_0 σ w₀ ⟨hr₀, hnv₀, .inr ⟨hout₀, hnf₀⟩, .inl (by simp)⟩
          exact ⟨fun ha => (hsub ∅).trans (hpair.1 ha),
            fun hne => ((hsub ∅).mono (BC.Ctx.Le.kill_self Ξ (some β₀))).trans (hpair.2 hne)⟩
        cases hstep with
        | deadMutBorrow hr hw => exact hf.deadMutBorrow hwfs hΞs hr hw
        | deadShrBorrow hr hw => exact hf.deadShrBorrow hwfs hΞs hr hw
        | shrBorrowKeep hr hd _ hw => exact hf.shrBorrowKeep hwfs.variantsWf hr hd hw
        | shrBorrowKill hr hd hw =>
            obtain ⟨Α, hv⟩ := hwfs.readValue_ext hΞs hr
            exact hf.shrBorrowKill hwfs.variantsWf hr hv.1 hd hw
        | shrLoan hr _ hw => exact hf.shrLoan hwfs.variantsWf hr hw
        | mutBorrowKeep hr hd hl hw => exact hf.mutBorrowKeep hwfs.variantsWf hr hd hl hw
        | fakeMutLoan hr _ hw => exact hf.fakeMutLoan hwfs.variantsWf hr hw
        | cyclicMutBorrowKeep hr hw => exact hf.cyclicMutBorrowKeep hwfs hΞs hr hw
        | pinnedMutBorrowReset hr _ hw => exact hf.pinnedMutBorrowReset hwfs hΞs hr hw
        | cyclicMutLoan hr _ hw => exact hf.cyclicMutLoan hwfs.variantsWf hr hw
        | resBorrowKeep hr hd _ hw => exact hf.resBorrowKeep hwfs.variantsWf hr hd hw
        | cyclicResBorrowKeep hr hd _ hw => exact hf.cyclicResBorrowKeep hwfs.variantsWf hr hd hw
        | activatedResBorrow hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResBorrow hwfs.variantsWf hr hw
        | resLoanKeep hr hd _ hw => exact hf.resLoanKeep hwfs.variantsWf hr hd hw
        | activatedResLoan hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResLoan hwfs.variantsWf hr hw
        | enlargeCyclicSets he => exact hf.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
        | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
            refine hf.mutBorrowKill_of_below hwfs hΞs hb hl hdisj hα₀ (hsplit.imp (·.2) (·.2)) hw₀
              hseq hw₁ hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw₁.read_written
              have hks := Env.GBSliceM44.mutBorrowKill_m44 hSl.2.2 hwfs hΞs hb hl hdisj hα₀ hsplit
                hw₀ hseq hw₁ (fun _ h => (hhs _).mpr h)
                ⟨hFs, hFt, by simpa [Env.OutsideCurFrame] using hout', ℓ', β₀, β, σ_0, σ, w', hrS,
                  .inl (hnotfrz hhsΩ hnf')⟩ hrS
              obtain ⟨b, root, hbr, hrd⟩ := EnvRead.iff_bindings.mp hr'
              have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hbr)
              rw [hFt.2.2.1] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hrd hD
              exact Env.estPair_of_killStep_m107B hv.1 hks
        | pinnedMutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
            refine hf.pinnedMutBorrowKill_of_below hwfs hΞs hb hl hdisj (hsplit.imp (·.2) (·.2))
              hw₀ hseq hw₁ hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw₁.read_written
              have hks := Env.GBSliceM44.pinnedMutBorrowKill_m44 hSl.2.2 hwfs hΞs hb hl hdisj hα₀
                hsplit hw₀ hseq hw₁ (fun _ h => (hhs _).mpr h)
                ⟨hFs, hFt, by simpa [Env.OutsideCurFrame] using hout', ℓ', β₀, β, σ_0, σ, w', hrS,
                  .inl (hnotfrz hhsΩ hnf')⟩ hrS
              obtain ⟨b, root, hbr, hrd⟩ := EnvRead.iff_bindings.mp hr'
              have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hbr)
              rw [hFt.2.2.1] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hrd hD
              exact Env.estPair_of_killStep_m107B hv.1 hks
        | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
            refine hf.cyclicMutBorrow_of_below hwfs hΞs hb hl hdisj hw₀ hseq hw₁ hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw₁.read_written
              have hks := Call.Env.GBSliceM44.cyclicMutBorrow_m218I hSl.2.2 hwfs hΞs hb hl hdisj
                hw₀ hseq hw₁ (fun _ h => (hhs _).mpr h)
                ⟨hFs, hFt, by simpa [Env.OutsideCurFrame] using hout', ℓ', β₀, β, σ_0, σ, w', hrS,
                  .inl (hnotfrz hhsΩ hnf')⟩ hrS
              obtain ⟨b, root, hbr, hrd⟩ := EnvRead.iff_bindings.mp hr'
              have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hbr)
              rw [hFt.2.2.1] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hrd hD
              exact Env.estPair_of_killStep_m107B hv.1 hks
        | virtualMutLoan hl hα₀ hsplit _ _ hseq hw =>
            refine hf.virtualMutLoan_of_below hwfs.variantsWf hl (hsplit.imp (·.2) (·.2)) hseq hw
              hhs (hofGB hFs hFt hw hhsΩ fun hgb hrS =>
                Env.GBSliceM44.virtualMutLoan_m44 hSl.2.2 hl hα₀ hsplit hseq hw
                  (fun _ h => (hhs _).mpr h) hgb hrS)
        | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
            refine hf.mutBorrowCyclic_of_below hwfs hΞs hb hl hα₀ (hsplit.imp (·.2) (·.2)) hwi hw
              hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw.read_written
              cases S with
              | nil => cases Read.det hrS (.base rfl rfl)
              | cons e S' =>
                  obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hrS
                  cases e with
                  | deref | loan | bot | var | field _ | ifThenElse => simp [Value.childAt] at hce
                  | cycle =>
                      simp only [Value.childAt, Option.some.injEq] at hce
                      subst hce
                      have hri := hb.child_read rfl hl
                      have hno : ∀ vis ℓ Α α τ τs,
                          Value.NoMutBorrow (.cyclicMutLoan vis ℓ Α α τ τs) :=
                        fun _ _ _ _ _ _ => .of_children (fun _ _ _ _ _ _ => nofun) (fun e' _ h' => by
                          cases e' with | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                            simp [Value.childAt] at h')
                      obtain ⟨w₀, hr₀, hsub⟩ := Write.mutBorrow_back_of_noMutBorrow (Ξ := Ξ)
                        hri hwi (hno _ _ _ _ _ _) (fun _ => by
                          cases ‹Bool› with
                          | false => exact .reflOld (by simp only [Value.toBC])
                          | true =>
                              rcases hsplit.imp (·.2) (·.2) with hα | hα
                              · rw [hα]
                                exact .mutLoan (by simp [Value.toBC, BC.LftVar.ofOpt]; exact ⟨rfl, rfl⟩)
                                  (by simp [Value.toBC, BC.LftVar.ofOpt])
                                  (.reflOld rfl) (.reflOld rfl)
                              · rw [hα]
                                exact .mutLoan (by simp [Value.toBC]; exact rfl)
                                  (by simp [Value.toBC, BC.LftVar.ofOpt]; exact rfl)
                                  (.deadLe (.emptyDead rfl)) (.reflOld rfl))
                        ((hwfs.variantsWf _ _ hb).child (e := .deref) rfl) hcS
                      have hrs := hb.append (Read.cons_iff (e := .deref).mpr ⟨_, rfl, hr₀⟩)
                      exact hfrom_sub hf hrs
                        (hnotvis hOF hrs (by
                          unfold Env.OutsideCurFrame at hout' ⊢
                          simp only [Path.append_pos] at hout' ⊢
                          rwa [← hw.curFrame_bindings_length]) hnf' hhsΩ)
                        (by
                          unfold Env.OutsideCurFrame at hout' ⊢
                          simp only [Path.append_pos] at hout' ⊢
                          rwa [← hw.curFrame_bindings_length])
                        hnf' hsub
        | pinnedMutBorrowCyclic hb hl _ hsplit hwi hw =>
            refine hf.pinnedMutBorrowCyclic_of_below hwfs hΞs hb hw hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw.read_written
              cases S with
              | nil => cases Read.det hrS (.base rfl rfl)
              | cons e S' =>
                  obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hrS
                  cases e with
                  | deref | loan | bot | var | field _ | ifThenElse => simp [Value.childAt] at hce
                  | cycle =>
                      simp only [Value.childAt, Option.some.injEq] at hce
                      subst hce
                      have hri := hb.child_read rfl hl
                      have hno : ∀ vis ℓ Α α τ τs,
                          Value.NoMutBorrow (.cyclicMutLoan vis ℓ Α α τ τs) :=
                        fun _ _ _ _ _ _ => .of_children (fun _ _ _ _ _ _ => nofun) (fun e' _ h' => by
                          cases e' with | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                            simp [Value.childAt] at h')
                      obtain ⟨w₀, hr₀, hsub⟩ := Write.mutBorrow_back_of_noMutBorrow (Ξ := Ξ)
                        hri hwi (hno _ _ _ _ _ _) (fun _ => by
                          cases ‹Bool› with
                          | false => exact .reflOld (by simp only [Value.toBC])
                          | true =>
                              rcases hsplit.imp (·.2) (·.2) with hα | hα
                              · rw [hα]
                                exact .mutLoan (by simp [Value.toBC, BC.LftVar.ofOpt]; exact ⟨rfl, rfl⟩)
                                  (by simp [Value.toBC, BC.LftVar.ofOpt])
                                  (.reflOld rfl) (.reflOld rfl)
                              · rw [hα]
                                exact .mutLoan (by simp [Value.toBC]; exact rfl)
                                  (by simp [Value.toBC, BC.LftVar.ofOpt]; exact rfl)
                                  (.deadLe (.emptyDead rfl)) (.reflOld rfl))
                        ((hwfs.variantsWf _ _ hb).child (e := .deref) rfl) hcS
                      have hrs := hb.append (Read.cons_iff (e := .deref).mpr ⟨_, rfl, hr₀⟩)
                      exact hfrom_sub hf hrs
                        (hnotvis hOF hrs (by
                          unfold Env.OutsideCurFrame at hout' ⊢
                          simp only [Path.append_pos] at hout' ⊢
                          rwa [← hw.curFrame_bindings_length]) hnf' hhsΩ)
                        (by
                          unfold Env.OutsideCurFrame at hout' ⊢
                          simp only [Path.append_pos] at hout' ⊢
                          rwa [← hw.curFrame_bindings_length])
                        hnf' hsub
        | @resBorrowActivate _ _ _ res_l _ vis _ _ _ _ _ _ _ _ β_l
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            hl hb hα₀ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            refine hf.resBorrowActivate_of_below hwfs.variantsWf hl hb hdisj hseq hw₀ hw₁ hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw₁.read_written
              have hks := Call.Env.GBSliceM44.resBorrowActivate_m218I hSl.2.2 hΞs hl hb hα₀ hdisj
                hseq Value.resBorrowActivate_loan_toBC Value.resBorrowActivate_loan_variantsWf
                (Value.resActivate_loan_extra_m218I rfl).1 hw₀ hw₁ (fun _ h => (hhs _).mpr h)
                ⟨hFs, hFt, by simpa [Env.OutsideCurFrame] using hout', ℓ', β₀, β, σ_0, σ, w', hrS,
                  .inl (hnotfrz hhsΩ hnf')⟩ hrS
              obtain ⟨b, root, hbr, hrd⟩ := EnvRead.iff_bindings.mp hr'
              have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hbr)
              rw [hFt.2.2.1] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hrd hD
              exact Env.estPair_of_killStep_m107B hv.1 hks
        | @resBorrowCyclic _ _ res_l res_b vis _ _ _ _ _ _ _ _ _ _
            _ _ _ _ _ _ _ _ v'_c _ _ _ _ _
            hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            refine hf.resBorrowCyclic_of_below hwfs.variantsWf hl hrb hwi hw hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw.read_written
              have hvc : ∃ S', Read v'_c S' (.mutBorrow ℓ' β₀ β σ_0 σ w') := by
                have hcr : ∀ {vis' ℓ'' Α' β₀' β'' τ_f' τ_s'} {R : PathElems},
                    Read (.cyclicResLoan vis' ℓ'' Α' β₀' β'' τ_f' τ_s' v'_c) R
                      (.mutBorrow ℓ' β₀ β σ_0 σ w') →
                    ∃ S', Read v'_c S' (.mutBorrow ℓ' β₀ β σ_0 σ w') := by
                  intro _ _ _ _ _ _ _ R hR
                  cases R with
                  | nil => cases Read.det hR (.base rfl rfl)
                  | cons e R' =>
                      obtain ⟨c, hce, hcR⟩ := Read.cons_iff.mp hR
                      cases e with
                      | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hce
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at hce
                          subst hce; exact ⟨R', hcR⟩
                have hinner : ∀ {b : Bool} {vis' ℓ'' Α' β₀' β'' τ_f' τ_s'} {R : PathElems},
                    Read (if b then
                        Value.fakeMutLoan none (.cyclicResLoan vis' ℓ'' Α' β₀' β'' τ_f' τ_s' v'_c)
                      else .cyclicResLoan vis' ℓ'' Α' β₀' β'' τ_f' τ_s' v'_c) R
                      (.mutBorrow ℓ' β₀ β σ_0 σ w') →
                    ∃ S', Read v'_c S' (.mutBorrow ℓ' β₀ β σ_0 σ w') := by
                  intro b _ _ _ _ _ _ _ R hR
                  split at hR
                  · cases R with
                    | nil => cases Read.det hR (.base rfl rfl)
                    | cons e R' =>
                        obtain ⟨c, hce, hcR⟩ := Read.cons_iff.mp hR
                        cases e with
                        | deref | bot | var | cycle | field _ | ifThenElse =>
                            simp [Value.childAt] at hce
                        | loan =>
                            simp only [Value.childAt, Option.some.injEq] at hce
                            subst hce; exact hcr hcR
                  · exact hcr hR
                cases res_l with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hrS
                    exact hinner hrS
                | true =>
                    simp only [↓reduceIte] at hrS
                    cases S with
                    | nil => cases Read.det hrS (.base rfl rfl)
                    | cons e R' =>
                        obtain ⟨c, hce, hcR⟩ := Read.cons_iff.mp hrS
                        cases e with
                        | deref | bot | var | cycle | field _ | ifThenElse =>
                            simp [Value.childAt] at hce
                        | loan =>
                            simp only [Value.childAt, Option.some.injEq] at hce
                            subst hce; exact hinner hcR
              obtain ⟨S', hcS⟩ := hvc
              have hno_crb : ∀ ℓ Α β₀ β τ0 τ τp τs,
                  Value.NoMutBorrow (.cyclicResBorrow ℓ Α β₀ β τ0 τ τp τs) :=
                fun _ _ _ _ _ _ _ _ => .of_children (fun _ _ _ _ _ _ => nofun) (fun e' _ h' => by
                  cases e' with | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.childAt] at h')
              have hno : ∀ a τp β τf ℓ Α β₀ β' τ0 τ τp' τs, Value.NoMutBorrow (if res_b then
                  .activatedResBorrow a τp β τf (.cyclicResBorrow ℓ Α β₀ β' τ0 τ τp' τs)
                else .cyclicResBorrow ℓ Α β₀ β' τ0 τ τp' τs) := fun _ _ _ _ _ _ _ _ _ _ _ _ => by
                cases res_b with
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hno_crb _ _ _ _ _ _ _ _
                | true =>
                    simp only [↓reduceIte]
                    exact .of_children (fun _ _ _ _ _ _ => nofun) (fun e' c h' => by
                      cases e' with
                      | deref | bot | var | cycle | field _ | ifThenElse =>
                          simp [Value.childAt] at h'
                      | loan =>
                          simp only [Value.childAt, Option.some.injEq] at h'
                          subst h'; exact hno_crb _ _ _ _ _ _ _ _)
              obtain ⟨w₀, hr₀, hsub⟩ := Write.mutBorrow_back_of_noMutBorrow (Ξ := Ξ)
                hrb hwi (hno _ _ _ _ _ _ _ _ _ _ _ _) (fun _ => .reflOld (by cases res_b with | false | true => simp [Value.toBC]))
                ((hwfs.variantsWf _ _ hl).child (e := .loan) rfl) hcS
              have hrs := hl.append (Read.cons_iff (e := .loan).mpr ⟨_, rfl, hr₀⟩)
              exact hfrom_sub hf hrs
                (hnotvis hOF hrs (by
                  unfold Env.OutsideCurFrame at hout' ⊢
                  simp only [Path.append_pos] at hout' ⊢
                  rwa [← hw.curFrame_bindings_length]) hnf' hhsΩ)
                (by
                  unfold Env.OutsideCurFrame at hout' ⊢
                  simp only [Path.append_pos] at hout' ⊢
                  rwa [← hw.curFrame_bindings_length])
                hnf' hsub
        | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
            refine hf.cyclicResBorrow_of_below hwfs.variantsWf hl hb hdisj hseq hw₀ hw₁ hhs ?_
            rintro S ℓ' β₀ β σ_0 σ w' ⟨hr', -, hcond', -⟩
            rcases hcond' with h | ⟨hout', hnf'⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
              exact absurd (List.mem_toFinset.mpr ((hhsΩ β₀).mp (List.mem_toFinset.mp h1))) h2
            · obtain ⟨v₁, hv₁, hrS⟩ := EnvRead.split hr'
              obtain rfl := EnvRead.det hv₁ hw₁.read_written
              have hks := Call.Env.GBSliceM44.cyclicResBorrow_m218I hSl.2.2 hl hb hdisj hseq hw₀
                hw₁ (fun _ h => (hhs _).mpr h)
                ⟨hFs, hFt, by simpa [Env.OutsideCurFrame] using hout', ℓ', β₀, β, σ_0, σ, w', hrS,
                  .inl (hnotfrz hhsΩ hnf')⟩ hrS
              obtain ⟨b, root, hbr, hrd⟩ := EnvRead.iff_bindings.mp hr'
              have hwb := hFt.1.bindingsWf _ (List.mem_of_getElem? hbr)
              rw [hFt.2.2.1] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hrd hD
              exact Env.estPair_of_killStep_m107B hv.1 hks
        | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ hseq hβ hv hw =>
            subst hβ hv
            refine hf.cyclicResBorrowMutReturn_of_below hwfs.variantsWf hl hseq hw hhs
              (hofGB hFs hFt hw hhsΩ fun hgb hrS =>
                Env.GBSliceM44.cyclicResBorrowMutReturn_m44 hSl.2.2 hl hβ₀ hseq hw
                  (fun _ h => (hhs _).mpr h) hgb hrS)
  exact hstep_run hu₀ hu₁

/-- **The TC-K residual at an outer subject** (round m384A): an outer-frame subject of the
    residual's class has the view form `Env.EstClausesV_m303I`, given the slot forms
    (`Env.SlotFormsM10`, a theorem downstream: `Env.slotForms_m44`). Every outer subject is a member of
    the outer protected class at a non-frozen view (`ReorgEnd.KSClassAF_m107B`, protection lost in
    this End; Route K's run with its proved rest `Env.ClassKillFormsMovingRest.af_m231B`) or of the
    outer part of the dead-view class (`ReorgEnd.KSClassFDO_m384A`; Route K's run with its proved rest
    `Env.ClassKillFormsMovingRest.ksO_m384A`). No residue: this is the former OUT slice of
    `ReorgEnd.TckOpenSlice`, closed. -/
theorem ReorgEnd.tckOuter_m384A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (u : Env) (X : List Lifetime)
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ u.VisiblePath π) (hout : u.OutsideCurFrame π)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hu₀.toReorgEnd
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
  have hest : HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p →
      Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
    intro hv₀
    obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
    obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
    rw [hclu] at hwb
    obtain ⟨Α, hv⟩ := hwb.read hrd hD
    exact ⟨Env.estPair_of_killStep_m107B hv.1 hv₀, fun _ => hv₀⟩
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x u →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ (hx.trans hu₁) hinvf
  have hhw₀ : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.2.1
  have houtΩ : Ω.OutsideCurFrame π := by
    have hlen := (Env.ShapeBack.of_reorgEnd htr).2
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  -- the outer part of the dead-view class: Route K's run with its proved rest
  have hFDO : ReorgEnd.KSClassFDO_m384A Γ Alpha Ω u π α₀ α →
      Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := fun hc =>
    hest (ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hu₀ hF
      (C := ReorgEnd.KSClassFDO_m384A Γ Alpha Ω)
      (fun x y ρ a o g h => ⟨ReorgEnd.KSClassFD_m376A.back Γ Alpha Ω x y ρ a o g h.1, h.2⟩)
      (fun x y ρ a α hd g h => ⟨ReorgEnd.KSClassFD_m376A.keep Γ Alpha Ω x y ρ a α hd g h.1, h.2⟩)
      (fun π' ℓ' a' α' σ_0 σ w' hr' hv' hc' =>
        ReorgEnd.ksClassFD_entryH_m376A hinv hup_live (ReorgEnd.EntryViewForms.of_hidden_m19 hinv
          hup_live (ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D hinv hup_live
            hinv.fksViewHidUnprot_nil_m114D))
          π' ℓ' a' α' σ_0 σ w' hr' hv' hc'.1)
      hSl (Env.ClassKillFormsMovingRest.ksO_m384A hSl.2.2 hhw₀)
      π ℓ α₀ α τ_p_0 τ_p w hr (.inl hnv) hc)
  by_cases hα₀ : α₀ ∈ Ω.hidden
  · rcases hcls with ⟨hc, hnc⟩ | ⟨hc | ⟨-, hc⟩, hex⟩
    · -- protection lost in this End: the outer protected class
      have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
      obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hc
      have hpr : α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u := by
        by_contra hpr
        exact hn (Finset.mem_sdiff.mpr ⟨hh, hpr⟩)
      have hprotu : Env.prot (Γ.kill Alpha) u = Env.prot (Γ.kill Alpha) Ω :=
        Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)
      have hnp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω := fun hp =>
        (Finset.mem_sdiff.mp hpr).2 (by rw [hprotu]; exact hp)
      have hfrK : Γ.frozen ⊆ (Γ.kill Alpha).live := by
        rw [← hgroup.killSet_frozen]
        exact (Γ.kill Alpha).frozenLive
      have hnfz : ∀ a, a ∈ Ω.hidden → a ∉ Γ.frozen := fun a ha hf => by
        have hl : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, Finset.mem_union_right _ hf⟩
        rw [hhw₀] at hl
        exact Finset.notMem_empty a hl
      have hchain : Env.chain u α₀ = Env.chain Ω α₀ :=
        Env.chain_congr_perm (fun a => ReorgEnd.hidden_iff htr a) (ReorgEnd.anchors_iff htr) α₀
      have hα₀nf : α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω := by
        intro hm
        rcases Finset.mem_union.mp hm with hf | hf
        · exact hnfz α₀ hα₀ hf
        · exact hnp (Env.reach_mono hfrK hf)
      have hex' : ¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) := by
        rintro ⟨η, hη, hi⟩
        exact hnc ((Env.ifhChain_iff_m231B u π α₀).mpr ⟨η, by rw [hchain]; exact hη, hi⟩)
      have haf : ReorgEnd.KSClassAF_m107B Γ Ω u π α₀ α := by
        refine ⟨houtΩ, List.mem_toFinset.mpr hα₀, (Finset.mem_sdiff.mp hpr).1, hex', ?_⟩
        cases α with
        | none => exact .inl ⟨rfl, hα₀nf⟩
        | some a =>
            by_cases ha : a = α₀
            · subst ha; exact .inr (.inl ⟨rfl, hα₀nf⟩)
            · obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
              have hle := hwfu.viewLe_m107B hr
              rw [hclu] at hle
              refine .inr (.inr ⟨a, rfl, ha, fun hf => ?_, fun hfz => ?_, fun hah => ?_⟩)
              · have hlive : BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a :=
                  (Env.hctx_live_mem_iff _ _ a).2 (.inl (hfrK hf))
                have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) := fun hd =>
                  hd.not_live hlive
                obtain ⟨a', ha', hm, -⟩ :=
                  Env.lftLe_unprot_m99B (hhw.not_live_killSet Alpha) hle rfl hα₀ hnp hnd
                obtain rfl : a = a' := Option.some.inj ha'
                exact hnfz a hm hf
              · have hap : a ∈ Env.prot (Γ.kill Alpha) Ω := Env.reach_mono hfrK hfz
                have hah : a ∈ Ω.hidden := List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hfz)
                have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) :=
                  Env.hctx_not_dead_of_hidden hah
                have hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
                  Finset.eq_empty_of_forall_notMem fun z hz => by
                    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
                    have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
                      Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
                    rw [hhw₀] at hm
                    exact Finset.notMem_empty z hm
                obtain ⟨-, z', hz', hpr'⟩ :=
                  Env.hctx_lftLe_inv hhwK hle hnd a rfl (.inr hap)
                cases hz'
                rcases hpr' with hnh' | hp'
                · exact hnh' hα₀
                · exact hnp hp'
              · refine .inr fun ⟨η, hη, hi⟩ => ?_
                have hah' : a ∈ Ω.hidden := List.mem_toFinset.mp hah
                have hnd : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) :=
                  Env.hctx_not_dead_of_hidden hah'
                obtain ⟨a', ha', -, -, hch⟩ :=
                  Env.lftLe_unprot_chain (hhw.not_live_killSet Alpha) hle rfl hα₀ hnp hnd
                obtain rfl : a = a' := Option.some.inj ha'
                have ha_ch : a ∈ Env.chain Ω α₀ := hch.resolve_left ha
                have hη_ch : η ∈ insert α₀ (Env.chain Ω α₀) := by
                  rcases Finset.mem_insert.mp hη with rfl | hη'
                  · exact Finset.mem_insert_of_mem ha_ch
                  · exact Finset.mem_insert_of_mem
                      (Env.mem_chain.mpr ((Env.mem_chain.mp hη').trans (Env.mem_chain.mp ha_ch)))
                exact hex' ⟨η, hη_ch, hi⟩
      exact hest (ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hu₀ hF
        (ReorgEnd.KSClassAF_m107B.back_m231B Γ Ω)
        (ReorgEnd.KSClassAF_m107B.keep_m231B hgroup)
        (ReorgEnd.ksClassAF_entry_m287A hinv hup_live) hSl
        (Env.ClassKillFormsMovingRest.af_m231B hSl.2.2)
        π ℓ α₀ α τ_p_0 τ_p w hr (.inl hnv) haf)
    · -- hidden and unprotected at the start: the outer part of the dead-view class
      obtain ⟨hx, hnp⟩ := Finset.mem_sdiff.mp hc
      exact hFDO ⟨⟨.inl (Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr ((hX α₀).mp (List.mem_toFinset.mp hx)), hnp⟩), hex⟩, houtΩ⟩
    · exact absurd (Finset.mem_union_right _ (List.mem_toFinset.mpr ((hX α₀).mpr hα₀))) hc
  have hfz : α₀ ∉ (Γ.kill Alpha).frozen := by
    rcases hcls with ⟨hc, -⟩ | ⟨hc | ⟨-, hc⟩, -⟩
    · exact absurd ((ReorgEnd.hidden_iff htr α₀).mp
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1)) hα₀
    · exact absurd ((hX α₀).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hc).1)) hα₀
    · exact fun h => hc (Finset.mem_union_left _ h)
  rw [BC.NoOutliveFrozen.killSet_frozen hgroup] at hfz
  have hkeep := ReorgEnd.outerNonHidKeep_run hinv hbatch hinvf hSl hu₀ hu₁
  refine ⟨hkeep π ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨hout, ?_⟩, .inl (by simp)⟩,
    fun h => absurd h hα₀⟩
  simp only [Finset.mem_union, List.mem_toFinset, not_or]
  exact ⟨by rw [hgroup.killSet_frozen]; exact hfz, fun hm => hα₀ ((ReorgEnd.hidden_iff htr α₀).mp hm)⟩

/-- Proof-only (round m384A, `reports/bc3-wA-m384.md`): **the G19 forms of a lifetime-ending
    phase entered at `Ω`** — the statement of the former residue `ReorgEnd.tckResidual_open_TODO`
    (deleted this round), as a property of the phase start: at every state `u` of every checked
    End run from `Ω`, a subject of the G19 slice (`ReorgEnd.TckOpenSlice`: a current-frame subject
    below a named root that is not endable at the entry, its `α₀` hidden and unprotected in the
    phase) with the residue's negated carries has the view form `Env.EstClausesV_m303I`. The TC-K
    residual reads it only at a phase start with a named current-frame binding that is not endable
    in `kill(Γ, Α)` (`ReorgEnd.G19RunIfHard_m384A`): at a regular End that is vacuous
    (`Endable.g19RunIfHard_m384A`); at the relaxed CallPtr `End {γ}` it is produced at the call
    (`Call.callPtr_g19RunForms_TODO`, the residue's new home). The history of the slice follows
    (the former residue's docstring, unchanged but for its first line).

    Former docstring: residue **TCK-OPEN** (round 31; the open part of the former
    `ReorgEnd.tckResidual_core_TODO`, `reports/bc3-inv-walk2.md` §4–§5, `reports/bc3-atk-walk2.md`
    §1, §3–§6): R1-K of a subject of `ReorgEnd.TckOpenSlice`. Verdict **UNKNOWN as a whole**.

    **Round m380A (`reports/bc3-wA-m380.md`, CE = T5a of `reports/bc3-wI-m377.md`; read this
    first, then the m376A paragraph).** New premise `hnce`: a current-frame subject lies below no
    **entry cover** (`ReorgEnd.EntryCovered_m380A`: a node of the phase start on the subject's path
    with an endable source valid in the hidden-free `Γ`, every node above it a cover node,
    `Env.CoverAt_m380A`); such a subject is closed in `ReorgEnd.tckResidual_core` by the cover
    carried along the batch and the run (`Env.CoverAt_m380A.shrEnvEnd`, `.checked`) and W read
    from it (`ReorgEnd.tck_entryCover_m380A`). And `hRK` / OUT ask Route K's rest off
    `ReorgEnd.EvCovPos_m380A` (also the current-frame landings below an entry cover, closed at the
    landing state, `ReorgEnd.ksCover_form_m380A`). At the CallPtr `End {γ}` the destination
    `π_dest` is an entry cover (argued: `v_out` below the hidden-free `τ_out`, hL1's producer; the
    nodes above it visible with live hard heads, `hvisLive`, cover nodes by
    `Value.coverNode_of_visible_m380A`). So the G19 slice (`ReorgEnd.G19Slice_m377I`, split
    `ReorgEnd.G19Slice_m377I.l_or_u`) is now G19 **outside the covers**: G19-L of crate RH
    (P-call, T6 of m377I; callee-born arrivals R-e) and G19-U at a landing outside `π_dest` —
    which is reachable (m378I's crate LDX: the callee's CollapseLifetimes turns a caller loan of the
    non-endable root into a `γ`-loan; LD is FALSE), open as **LD′**: a landing outside the covers is
    at a loan the callee collapsed onto `γ`, whose forgettability, carried from the collapse to the
    End entry, gives the landed kill-form (`Env.landedKillForm_struct`). Verdict unchanged
    (UNKNOWN as a whole).

    **Round m376A (`reports/bc3-wA-m376.md`, KSClass-FD; the current content — read this
    first, then the m371A paragraph for the rest).** `hRK` is read at the dead-view extension
    `ReorgEnd.KSClassFD_m376A` of Route K's class (`KSClass` plus `hcls`'s override: fold-exempt
    with a view dead in `Ξ` and `α₀` live), whose Route K run is proved
    (`ReorgEnd.ksClassFD_entryH_m376A`: the override is vacuous at the phase start;
    `.back`, `.keep`, `.move`; `Env.ClassKillFormsMovingRest.ks_of_curE_m371A` and
    `ReorgEnd.ksE_form_m371A` restated at the extension: outer landings by the N-form give-back
    slice, current-frame landings below anonymous / `S` roots by K1 / W's closure, whose fold
    alternative has a live view, against the override's dead view). Every outer subject of `hcls`
    is then a member of the extension or of `ReorgEnd.KSClassAF_m107B`, at every view, so
    `TckOpenSlice`'s OUT is: (a) a member of the extension whose rest fails, with
    `¬ Env.SlotFormsM10 ∨ ReorgEnd.NonEndableCurRoot_m376A` (without a non-endable named
    current-frame root the rest is vacuous, `ReorgEnd.evRootPos_all_m376A`); (b) a member of
    `KSClassAF_m107B` with `¬ Env.SlotFormsM10`. The former labels "view `∅`" and "`α₀` hidden"
    and the U-fd members are gone. Slices and verdicts now:
    * **G19** (unchanged) — current frame, named root not endable at the entry; CallPtr
      `End {γ}` only. **UNKNOWN in Lean, TRUE-argued (medium)** (route CE + GA, attacker needed).
    * **OUT (a), G19 at a landing** — a member landed by a give-back at a current-frame position
      below a named root not endable at the entry (`hRK`'s rest off `OutsideCurFrame ∨
      EvRootPos`), at a phase start with such a root: CallPtr `End {γ}` only. Verdict as G19.
    * **OUT (a)/(b) with `¬ Env.SlotFormsM10`** — empty: `Env.SlotFormsM10` is a theorem
      (`Env.slotForms_m44`, `Call/Frame/ContainerCover.lean`, downstream of this file).
    So every non-empty slice of the residue lives at a phase start with a named current-frame root
    that is not endable in `Ξ` (the relaxed CallPtr `End {γ}`).

    **Round m371A (`reports/bc3-wA-m371.md`).** The
    residue asks `Env.EstClausesV_m303I` at a subject of `hcls` (non-visible, below a typed
    container, at a state `u` of the checked End run) whose root is a **named** binding with **no
    forgettability source on the path** and **no endable entry source** (`hroot`: the root is
    named, `¬ root.SourceOnPath_m369I π.projs`, `¬ (π.pos ∈ S ∧ π.pos < |curFrame u|)`), and whose
    negated carries (`hnfr`, `hg19`, `hcov`, `hos`, `hRK`, `hRKA`, `hE3`) hold. Everything else
    is proved in `ReorgEnd.tckResidual_core`: an anonymous root in any frame and a source anywhere
    on the path by the run state (K1, `ReorgEnd.tck_sourceOrAnon_m369I`, port of m369I's scratch);
    a named current-frame root of `S` by **W** (`ReorgEnd.tck_evidenceRoot_m371A`: the hidden-free
    entry source of the root, `Env.SimInvariant.sourceAtScoped_m371A`, carried across the batch
    and the run and read down with the scoped twin of `readOf`, `Value.EvS_m371A.readOf`,
    `Core/TckScoped371.lean`, leaves no live witness: a dead view excludes it, N-α; a live one
    would put the subject inside a fold hiding `{α₀} ∪ chain(α₀)`, `ReorgEnd.witness_exempt_m369I`,
    against `hcls`, `ReorgEnd.hcls_noWitness_m369I`). So the former slice **RB is deleted** from
    `ReorgEnd.TckOpenSlice`, and the hypotheses `hlast`, `hsl`, `hg2` are replaced by `hroot`
    (which implies them: `hsl` by `hS`; `hg2` is a theorem, `Env.hctx_lftLe_inv`). The two slices
    left, with verdicts:
    * **G19** (`TckOpenSlice`'s first disjunct) — a current-frame named root outside `S`, i.e. not
      endable at the entry: only at the relaxed CallPtr `End {γ}` (at a regular End every named
      root is in `S`). **UNKNOWN in Lean, TRUE-argued (medium)**; route `reports/bc3-wI-m369.md`
      cp. 3: CE (cover evidence of `Env.EndableOrNoHard`'s covers, carried as `Env.SourceAt` is,
      read down with this round's W) and GA (the folds anchored at `γ` lie below `v_out`; needs an
      attacker). `ReorgEnd.CallPtrProv` (no producer) is superseded by CE.
    * **OUT** (second disjunct) — an outer-frame subject below a named root (no evidence is read
      for it): its view is `∅`, or `α₀` is hidden at the phase start, or it is a member of Route
      K's class `ReorgEnd.KSClass` whose moving rest fails. Its members are (i) **S1**: `KSClass`
      members, i.e. `hRK`'s rest `Env.ClassKillFormsMovingRestOff_m231B`. Round m371A (T3, the
      state route of m369I cp. 2) narrows that rest: the class and the step sources also carry
      "a state of the checked run" (`ReorgEnd.Checked … Ω_b x`), and the landings at a
      current-frame position whose root is anonymous or in `S` (`ReorgEnd.EvRootPos_m371A`) are
      closed at the landing state (`ReorgEnd.ksE_form_m371A`: K1, or W's closure
      `ReorgEnd.evidenceRoot_core_m371A` whose fold is excluded by the class;
      `Env.ClassKillFormsMovingRest.ks_of_curE_m371A`, `ReorgEnd.startClassFormsRestSF_run_m371A`),
      so `hRK`'s rest is asked off `Ω.OutsideCurFrame ∨ EvRootPos`. What S1 asks now is the landed
      members below a current-frame named root OUTSIDE `S` — none at a regular End (every named
      root is endable, hence in `S`, by `hS`), i.e. **S1 is G19 at the landing** (CallPtr
      `End {γ}` only); verdict as G19;
      (ii) **U-fd**: fold-exempt subjects with a dead view and a live `α₀` (`hcls`'s override),
      outside `KSClass` — closed by round m376A (members of `ReorgEnd.KSClassFD_m376A`, see above);
      (iii) the outer
      `KSClassAF_m107B` members are excluded by `hRKA` (no content left, m369I). The current-frame
      U-fd subjects are closed by this round (anonymous / `S` roots: K1, W with N-α).

    Earlier rounds (history; the per-slice list below predates m371A — its RB bullet is closed):
    * **G19** — **TRUE-argued (medium), UNKNOWN in Lean** (round 33, `reports/bc3-inv-g19.md`
      §R31c, `reports/bc3-atk-g19.md`; `hroots` dropped — vacuous for a hidden-`α₀` mutable borrow,
      `Tests/G19VacuityScratch.lean`). Mechanized: the slice's subject is hidden-class and
      unprotected in the phase (`α₀ ∈ Ω.hidden`, `α₀ ∉ prot(kill(Γ, Α), Ω)`, from `hcls`), so G19
      is non-empty only at the relaxed CallPtr `End {γ}`. There, given the CallPtr provenance
      `ReorgEnd.CallPtrProv` (to be supplied by `Call/**` and threaded through `Run.lean` /
      `tckResidual_of_trace`; G19-A restated as `ζ = none ∨ ζ ∈ Alpha`, G19-D scoped to LLBCα views
      of every non-endable caller root), the split by subject position is:
      (a) below the written output `v_out` (or given back into its loans): vacuous once the subject
      has a covariant view `g ≤ α` of `v_out.toBC` (G19-H `Env.hctx_le_hidden_root`,
      `ReorgEnd.CallPtrProv.covView_not_le_hidden`), in particular when it is reached through
      nodes showing their child covariantly (round 33b, `Value.CovSeeAt.subject_covView`,
      `ReorgEnd.CallPtrProv.covSee_vacuous`: tuples, boxes, borrow currents, constructed ADTs,
      fake and shared loans, reserved views of reserved loans, conditionals); the `⊥`-image case
      (a subject reached by forgettability: bottoms, VML, CRL, non-reserved RL) is closed on every
      slice by `ReorgEnd.Checked.forgetRoute_killForm` (premise `hnfr`). Typed nodes on the way
      (round 34b: folded fields of constructors without existential lifetime, PMB contents, any
      number in a row, `Value.TypedPath`; round 35: ARL contents at the mutable loan of the
      future, ARB contents, `Value.TypedChild.activatedResLoan` / `.activatedResBorrow`): the
      subject's borrow node is tracked through each child's regular typing
      (`BC.Subtype.covNode`, `BC/Proofs/HR/RegularViews.lean`), also through reserved-loan
      futures (round 35, Route F of Q-DR: `BC.Ty.CovNode.resLoanFuture`, so
      ReservedLoan-Dead-Right and -Activate keep a future node); a kept node is vacuous (the
      output may hold a live borrow in a future, crate QDR-F, so the vacuity is
      `ReorgEnd.CallPtrProv.covViewF_not_le_hidden` via `BC.SubtypeM.fnptr_covViewF`,
      `BC/Proofs/HR/FnptrViewsF.lean`) and a node forgotten by a forgettable type (Subtype-Bot,
      RightForget, ReservedLoan-Activate) gives the kill-form
      (`ReorgEnd.CallPtrProv.typedPath_killForm`); a node inside a folded ADT compared by
      Subtype-Adt is carried by variance soundness (round 35b, `BC.Ty.CovNode.substDeclNode`),
      so no escape remains. **Wired in Lean** (round 35b, premise `hg19`,
      `ReorgEnd.g19Open_or_killForm`): a subject wired below the written output
      (`ReorgEnd.G19Wired`: the relaxed `End {γ}` with its provenance, `v_out` still at `π_d` in
      `u`, the subject's path below it) with a hidden unprotected `α₀` has its kill-form unless its
      path from `v_out` passes a `Value.G19Stop` node (`Value.g19Descent`). Open
      (`ReorgEnd.G19Open`): (a-i) the stop nodes — existential-constructor folds, CMB contents
      (typed cross-value), `var` payloads, and forgettability sources not followed by
      forgettability steps (`Env.ForgetRoute` excluded by `hnfr`); (a-ii) unwired subjects:
      the provenance `ReorgEnd.CallPtrProv` to be supplied by `Call/**` (threaded through
      `Run.lean` / `tckResidual_of_trace`), and the arrivals from `Ω` to `u` (the output moved or
      rewritten, the subject arrived from elsewhere);
      (b) other caller memory: a dead LLBCα view at the entry has its kill-form
      (`ReorgEnd.CallPtrProv.deadView_killForm`); open: (i) protection lost in the phase — route B
      re-anchoring, `⊥`-forgettability with a renaming morphism (`SubtypeM.collapse`); (ii) class H —
      the entry invariant's stored form (L7.2) transported by `Ctx.Le`; and the trace transport
      from `Ω` to `u`.
    * **OUT** — (round m34: (i) below is replaced — the outer subjects with a view and a non-hidden
      `α₀` are Route K's class, `ReorgEnd.KSClass`, and the slice asks only that Route K's moving
      rest fails, the residue of `hRK`; TRUE-argued with it, no separate verdict; history:)
      the outer-class subjects with a view are mechanized (`ReorgEnd.tckResidual_core`,
      O1 along the trace) given the landed forms `Env.MovingLanded` (round 32: K1–K3 of all ten
      moving constructors proved, `Core/FksMoving.lean`, `Env.OuterViewMovingKept.of_movingLanded`);
      so the slice is (i) `¬ Env.MovingLanded`: the subjects of the written values — K4, the
      landed borrows of the give-backs, TRUE-argued and mechanized for a structural landing whose
      loan is reached from its innermost visible container through BC-transparent nodes
      (`Env.giveBack_landedKillForm`, from `outer_revealed_covered`,
      `Env.OuterRevealedCovered.loanForgettable_bc`, no new conjunct); open: a loan below a `var` or
      a reserved loan from its innermost container or below no visible container (coverage, to be
      proved on `Environment/**`, `Env.outerNonFrozenLoan_underCover`), landings at non-structural
      paths, and the providing of `MovingCtx`'s ORC at the step states; K4e, borrows moved below a
      new cyclic or activated node (MB-Cyclic, PMB-Cyclic, RB-Cyclic, RB-Activate's new borrow,
      CRB's new borrow): TRUE-argued modulo arrivals (`reports/bc3-inv-walk2.md` §4.3), not
      mechanized; (ii) a view `∅` (the outer live form) or a hidden `α₀` (FKS main / R-b′ below):
      TRUE-argued from FKS v2 `houter` at the entry, carried as (i).
    * **RB** (R-b′, G-2(a) hidden `b'`; **closed in round m371A** by W, see above) — the former
      argument ("`b'` in the chain of `α₀`, excluded
      by the exemption premise") is **wrong for arrivals** (crate CB, `reports/bc3-inv-walk2.md`
      §5.2: `α₀`'s hider is not above `M`); RB-1 as stated is FALSE (route (d), a caller-hidden
      lifetime revealed in the callee, `reports/bc3-atk-walk2.md` §4 crate OU). New route,
      TRUE-argued (medium): such a subject's content was typed under the hide-time cover, whose
      forgettability gives the kill-form at its view (`reports/bc3-atk-walk2.md` §3, §6 "R-b′ new
      route"); afterwards it changes only by give-backs into its loans (same cover) and lowerings.
      The cover's forgettability is `Env.OuterRevealedCovered.loanForgettable_bc` composed with
      `Env.landedKillForm_of_forgettable` (round 32); open: the subject's provenance along the
      run (that its content is still a `ForgetAt` image of a forgettable loan type at `u`) and the
      BC-transparency of its loan's path; RB-2 (a T3-shaped subject lowered while hidden) not
      attacked.
    **Round 51 (E3, proof-only route, `Core/SubjectCover.lean`)**: a subject covered in the phase
    context (`Env.SubjectCovered`: a node at a prefix of its path with a forgettable BC view showing
    it) has its kill-form at any view (`Env.SubjectCovered.killForm`), so every slice is narrowed
    by `hcov`; in particular a subject shown by a revealed node of `outer_revealed_covered`
    (`Env.OrcShowsSubject`; ORC now available at every state of the run, `ReorgEnd.orc_run`, and
    in `Env.MovingCtx`) is excluded (`hos`). For OUT (ii) and RB the remaining obligation is the
    cover itself: E3's trace lemma `ReorgEnd.Checked.coveredKillForm` gives it from the covers of
    the subject class at the run's start and their per-step carry (`hstep`); both are open
    (TRUE-argued: the hide-time cover, `reports/bc3-atk-walk2.md` §3, §6).
    **Round 52 (K4)**: the OUT slice's landed forms are narrowed to `Env.MovingLandedRest` — a
    borrow landed at a structural path by a give-back into a non-visible mutable loan of a named
    outer binding (`Env.K4Slice`) has its kill-form from E1 (`Env.k4Slice_killForm`) — and E1,
    w2's coverage lemma, is the other conjunct (`Env.OuterNonFrozenLoanUnderCover`).
    **Round 54 (Route K, `hRK`)**: a subject of the FKS-subject class of the phase start
    (`ReorgEnd.KSClass`: hidden-unprotected or outer non-frozen non-hidden `α₀`, not inside a fold
    of `Ω` hiding its chain) has its kill-form at its view by the class carry
    (`ReorgEnd.startClassFormsRestS_run_m231B` since m231B), given G-V (`ReorgEnd.EntryViewForms`, views `a ≠ α₀`) and the moving
    steps' landed forms for the class (`Env.ClassKillFormsMoving`); left here are the subjects
    outside the class (G-A: protected at the start, RB-A; inside a fold hiding the chain at the
    start) and the two named gaps.
    **Round 55 (class K4)**: the class's moving forms are narrowed to
    `Env.ClassKillFormsMovingRest` — at the two give-backs into a mutable loan the source's members
    keep their forms by the class twins (`Env.ClassKillForms.mutBorrowKill`, `.pinnedMutBorrowKill`)
    and a landed member in the K4 slice has its form from E1 (`Env.k4Slice_killForm_of`), so the
    rest asks only for landed members off the K4 slice (K4e) and the other eight moving steps.
    **Round 56**: the other eight moving steps are reduced the same way (class twins in
    `Core/FksMoving.lean`), so `Env.ClassKillFormsMovingRest` asks only for the landed members of
    each step's written value (`Env.ClassLandedOff`).
    **Round 55 (OUT-A, `hRKA`)**: the outer protected class of the phase start
    (`ReorgEnd.KSClassA`, F-OUT2's class) is carried the same way
    (`ReorgEnd.startClassForms_run`), entered from `outer_prot_forms` (view `∅`) and F-OUT2 (view
    `α₀`) by `ReorgEnd.ksClassA_entry`, its other views a named gap (`ReorgEnd.EntryViewFormsA`).
    **Round m6**: `hRK`/`hRKA` asked E1 as stated (`Env.OuterNonFrozenLoanUnderCover`), which is
    FALSE (`reports/bc3-inv-blocker.md` §5, crate NHL2), so both exclusions were vacuous. They now
    ask K4 from the `Read` form of E1 (proved), and the moving steps' rest only at the run's step
    sources (`Env.PhaseSrcM6`, `Env.ClassKillFormsMoving.of_rest_m6`,
    `ReorgEnd.startClassForms_run_m6`).
    **Round m9**: the K4 slice and K-C's slice (the new borrow of ReservedBorrow-Activate and of
    CyclicReservedBorrow-BreakCycle) are both ORC slots (`Env.OrcSlotM9`), with their forms from
    `outer_revealed_covered` (`Env.OrcSlotFormsM9`, proved: `Env.orcSlotForms_m9`;
    `reports/bc3-inv-deadclause-m8.md`). What Route K leaves is `Env.ClassKillFormsMovingRest` for
    the class — the landed members off the ORC slots, labelled by `Env.OffOrcSlotM9` — shared with
    P2-K's G₂ (`ReorgEnd.tcK_mbKeepProt_oft`), and G-V.
    **Round m10**: the slots also include the source slots (`Env.SourceSlotM10`: below a
    forgettability source or in an anonymous binding, along forgettability steps;
    `Env.SourceSlotFormsM10`, proved: `Env.sourceSlotForms_m10`); the residue is labelled by
    `Env.OffSlotM10`, with L5/L6 vacuous at a dead slot lifetime (`Env.OffSlotM10.dead_m10`).
    **Round m15 (E3's hybrid trace, `hE3`)**: a subject of any class read at the phase start whose
    non-visible members there are covered or kill-formed (`Env.CoverOrKillM15`) has its kill-form
    by Route K's trace (`ReorgEnd.hybridStartForms_run_m15`), with the moving kit's rest for that
    class; the covers need no carry of their own (`hRK`, `hRKA` are kill-formed instances). For
    OUT (ii) and RB the remaining obligation is a class carrying the hide-time cover at the phase
    start.
    **Round m17 (gaps G1/G2, `reports/bc3-atk-g1g2-m16.md`)**: Route K's carry for KSClass is
    filtered by `ReorgEnd.KSHidM17` (`Env.ClassKillFormsH`): it also follows the members of the
    hidden-unprotected part through a visible interval (entry `ReorgEnd.ksClass_entryH_m17`), and
    the rest's kept members include those at a fold-sealed position (`Env.foldSeal_killForm_m17`).
    **Round m21**: the rest of `hRK`, `hRKA`, `hE3` is asked for the class at the run's states
    with their facts (`Env.StateFactsM21`: well-formed, anonymous bindings droppable, at the step
    source and target; `Env.ClassKillFormsH.trace_m21` over the states of the run to `u`) and off
    the target positions of `Env.FormedAtM21` (reached by forgettability — origin (c1), and
    origin (c2) through pinned or cyclic contents, `Env.ForgetRouteM21` — or fold-sealed —
    origin (c2) inside a fold), whose members have their kill-form from the target's
    facts (`Env.ClassKillFormsMoving.of_rest_m21`, `ReorgEnd.startClassFormsRest_run_m21`).
    **Round m24 (FKS-VA, `Env.FksViewAll`, a `sim_inv` conjunct)**: G-V is closed
    (then `of_fksVA_m24`; round m107B `of_unseen_m107B`, from F′; since round m114D
    `ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D`, from `fks_view_hid`), so `hRK` no
    longer asks it; G-V-A is closed off the frozen views; m25, FKS-VA without its frozen gate:
    G-V-A is closed too, so `hRKA` asks no G-V-A (since round m107B: `hRKA`'s class is
    `ReorgEnd.KSClassAF_m107B`, entered from F′ at the non-frozen views; since round m114D that
    entry is a named conjunct of `hRKA`).
    **Round m27**: `hnfr` excludes every subject at a position of `Env.FormedAtM21` at `u` —
    reached by forgettability also through pinned and cyclic contents (`Env.ForgetRouteM21`), or
    fold-sealed at `u` (`Env.FoldSealAtM18`) — whose kill-form follows from `u`'s own facts
    (`Env.StateFactsM21.formedKill_m21`); this covers every slice, in particular G19 (b)'s subjects
    under `⊥`/PMB/CMB/VML (`reports/bc3-atk-g19.md` §3) and OUT (ii)/RB subjects still fold-sealed
    at `u`, with no carry.
    **Round m29**: `hSE` (the endable roots are exactly `S`); `Env.FormedAtM21` (so `hnfr`, and
    every moving rest asked off it) also excludes a subject at a type-argument node of a fold
    (declared promise ≠ current, m18 §1.2) whose dead clause the endability of a named root above
    it gives (`Env.FoldArgRootAtM29`,
    `Env.FoldArgRootAtM29.killForm_m29`: Endable-Adt on a `Forget`-selected argument, then
    Endable-MutableBorrow). Left of m18 §1.2: roots not endable at `u` (the relaxed disjuncts of the
    phase witness's `endable`), folds not reached structurally from the root, non-`Forget`
    arguments, pending ADT lifetimes, and a live node lifetime.
    **Round m30**: the fold seal in `Env.FormedAtM21` runs through loans (`Env.FoldSealAtM30`:
    fake mutable and shared loans of the value, declared loans of the field, matched up to loan
    steps by `BC.SubtypeTF.structPathL_inv`), so it also excludes the members landed into a fold's
    loans and the new borrow of CyclicReservedBorrow inside a fold, when the declared node is
    `&β mut(X | X)`; and its type-argument seal (`Env.FoldArgRootAtM30` ⊇ m29's) runs through
    loans without the `Forget` premise (WfForgettable forces it,
    `BC.Ty.Endable.adt_fieldHeader_np`), so m29's "non-`Forget` arguments" is closed.
    **Round m34**: OUT's non-hidden-`α₀` slice is no longer `¬ (E1 ∧ Env.MovingLandedRest)` (always
    true, E1 as stated being FALSE) but Route K's class with its moving rest failing
    (`ReorgEnd.TckOpenSlice`): O1's shared `Env.MovingLanded` is not asked here any more.
    **Round m107B (alternative F′, `reports/bc3-wB-m107.md`)**: `fks_view_all` is no longer read.
    `hRK`'s entry G-V comes from F′'s hidden half (then `of_unseen_m107B`; since m114D
    `ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D`,
    class unchanged); `hRKA`'s class is the outer protected class at a view that is not frozen
    (`ReorgEnd.KSClassAF_m107B`, entered from F′'s outer half, `ReorgEnd.ksClassAF_entry_m107B`).
    The conclusion was set to `Env.EstClauses` (what `Env.TypedContainerBelow.of_leaving_at` and
    `ReorgEnd.frozenKillSteps` read), not the kill-step at the view: at a surviving view
    `a ≠ α₀` that is the kill-step at `α₀` only. Verdict unchanged (UNKNOWN as a whole).
    (Correction, round m309A, from `reports/bc3-wI-m303.md` cp. 4 and `reports/bc3-wC-m305.md`
    point 2: this paragraph used to say that "the residue gains the members of `ReorgEnd.KSClassA`
    at a frozen view `a ≠ α₀` (where the kill-step at `a` is false at reachable states, crate VF2
    inside its callee)". That overstated the residue: VF2's false view form is at a frozen view of
    a hidden `α₀` that stays PROTECTED in `kill(Γ, Α)`, and such a subject is not in `hcls` — every
    hidden subject of `hcls` is unprotected in `kill(Γ, Α)` (`ReorgEnd.tckCls_hidden_unprot_m303I`)
    and has no frozen live view (`ReorgEnd.tckView_shape_m305C`, kernel-checked).)
    **Round m114D (conjunct swap to F‴ₕ, `reports/bc3-wD-m114.md`)**: the invariant's view
    clause is `fks_view_hid` (`Env.FksViewHidUnprot_m112D`, hidden unprotected `α₀` only). `hRK`'s
    entry G-V comes from it unchanged (`ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D`). `hRKA`'s
    entry at a view `a ≠ α₀` (F′'s outer half, `Env.FksViewOuter_m114D`) is no longer read off the
    invariant: it is a named conjunct of `hRKA`'s negated carry, so the row now also covers the
    members of `ReorgEnd.KSClassAF_m107B` at a phase start where that outer half fails. Verdict:
    **UNKNOWN as a whole; that slice TRUE-argued, no known member** (consumer OC1 has no witness:
    its only construction is rejected by `TypeDecl.WfExists`, crate HVPD of
    `reports/bc3-wD-m112.md` cp. 4).
    **Round m231B (`reports/bc3-wB-m231.md`)**: (1) Route K's classes `ReorgEnd.KSClass` and
    `ReorgEnd.KSClassA` (hence `ReorgEnd.KSClassAF_m107B`) read their fold exemption on the run state
    (m222I: read on the phase start at a path of the run state, the planned rest at `KSClass` was
    FALSE, crate S1F); `hRK`, the OUT disjunct of `ReorgEnd.TckOpenSlice` and the class of `hRKA` are
    read at the restated classes, and the rests' state predicate also carries `outer_frozen` in the
    entry context (`ReorgEnd.Checked.outerFramesFrozen_m223A`). (2) Route K's moving rest at
    `hRKA`'s class is PROVED (`Env.ClassKillFormsMovingRest.af_m231B`, from the give-back forms of
    `Env.SlotFormsM10`), so `hRKA` reads `¬ (F′'s outer half ∧ Env.SlotFormsM10 ∧ member)`; with
    `Env.slotForms_m44` (proved downstream) it excludes every member of `KSClassAF_m107B` at `u`
    at a phase start where F′'s outer half holds.
    **Round m287A (P2-K-H stored, `reports/bc3-wI-m281.md` cp. 4)**: the entry of Route K's run at
    `KSClassAF_m107B` comes from the stored P2-K-W and P2-K-H (`ReorgEnd.ksClassAF_entry_m287A`),
    so `hRKA` reads `¬ (Env.SlotFormsM10 ∧ member)`: F′'s outer half (`Env.FksViewOuter_m114D`) is
    no longer a conjunct, and this row no longer covers the members of `KSClassAF_m107B` at a phase
    start where that outer half fails (the statement is narrowed). Verdict unchanged otherwise.
    **Round m309A (END-FVH-T, `reports/bc3-wI-m303.md` cp. 4, attacked in
    `reports/bc3-wC-m305.md`, verdict ADOPT): the conclusion is `Env.EstClausesV_m303I`** —
    `Env.EstClauses` and, when `α₀` is hidden at the phase start, the kill-step at the VIEW
    (`HasType (Ξ.killOpt α) w τ_p`). The hypotheses are unchanged (every negated carry is still
    derived from `¬ conclusion` in `ReorgEnd.tckResidual_core`, whose proved branches all build the
    view form). Its second conjunct gives F‴ₕ at the end of the checked End run
    (`ReorgEnd.fksVH_runExit_m303I`, `Call/Frame/EndFvh303.lean`), so the row
    `Env.SimKitOpen.fksVA` is deleted. **What the added conjunct asks beyond `Env.EstClauses`**
    (m305C point 1; `ReorgEnd.tckView_shape_m305C`, `Env.EstClauses.view_trivial_m305C`, both
    kernel-checked, `Call/Frame/EndFvh303.lean`): at a dead view, the view `∅` or the view `α₀`
    it is a clause of `Env.EstClauses`; so it asks exactly the kill-step at a view `a` that is a
    STRICT anchor-chain lifetime of `α₀` (`a ∈ chain_Ω(α₀) \ {α₀}`), live, hidden, unprotected in
    `kill(Γ, Α)` and not frozen (in `Ξ` nor in `Γ`), of a subject lying outside every fold that
    hides `α₀` or a lifetime of `chain_Ω(α₀)`. A subject whose chain has no hidden anchor adds
    nothing. Verdict of the added conjunct: **TRUE-argued** (m305C cp. 3: no falsifier at any door —
    VF2 moved to a hidden view, a type-argument fold or a Forget-MB anchor hiding the view, G19 at
    the CallPtr `End {γ}` (medium, as that slice), RB / L-cur incl. crate MP, OUT, activated
    content; at the hide of the view BC's `Endable` and the hiding barrier give the live form,
    `BC.lftLe_hideBarrier_m305C`, `BC.endable_mutBorrow_dead_m305C` [K in m305C's scratch]). The
    residue's verdict stays **UNKNOWN as a whole**. -/
def ReorgEnd.G19RunForms_m384A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {Ω_b Ω_f : Env} {Ω'_r : BC.Env},
    (Env.SimInvariant D Δ Γ [] Ω) →
    (ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) →
    (ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f) →
    (Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) →
    (Env.SlotFormsM10 D Δ) →
    ∀ (S : Set Nat),
    (∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
        v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S) →
    (S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) →
    ∀ (u : Env),
    ∀ (X : List Lifetime),
    (ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u) →
    (ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f) →
    (∀ a, a ∈ X ↔ a ∈ Ω.hidden) →
    ∀ (π : Path),
    ∀ (ℓ : LoanId),
    ∀ (α₀ : Lifetime),
    ∀ (α : Option Lifetime),
    ∀ (τ_p_0 τ_p : BC.Ty),
    ∀ (w : Value),
    (EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) →
    (¬ u.VisiblePath π) →
    (u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ u.hidden.toFinset \
            (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
          (¬ u.InsideFoldedHidingChain π α₀)) ∨
        ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
            (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
          (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
            (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
              BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) →
    (∃ (x : String) (root : Value), u.bindings[π.pos]? = some (.named x, root) ∧
        ¬ root.SourceOnPath_m369I π.projs ∧
        ¬ (π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length)) →
    (π.pos < u.curFrame.bindings.length → ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π) →
    (BC.NoOutliveFrozen Γ Alpha) →
    (Env.ShapeBack u Ω_f) →
    (¬ Env.FormedAtM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) u π) →
    (ReorgEnd.G19Open D Δ Γ Alpha Ω u π α₀) →
    (¬ Env.SubjectCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) u π) →
    (¬ Env.OrcShowsSubject (Γ.kill Alpha) u π) →
    (¬ (Env.SlotFormsM10 D Δ ∧
        Env.ClassKillFormsMovingRestOff_m231B D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (ReorgEnd.KSHidM17 Γ Ω)
          (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)
            (ReorgEnd.KSClassFD_m376A Γ Alpha Ω)
            (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
              ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x))
        (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
            Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
          Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
            ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s))
        (fun ρ => Ω.OutsideCurFrame ρ ∨ ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ) ∧
        ReorgEnd.KSClassFD_m376A Γ Alpha Ω u π α₀ α)) →
    (¬ (Env.SlotFormsM10 D Δ ∧ ReorgEnd.KSClassAF_m107B Γ Ω u π α₀ α)) →
    (¬ ∃ C : Path → Lifetime → Prop,
        Env.CoverOrKillM15 D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω)
          (fun _ π α₀ _ => C π α₀) Ω ∧ Env.SlotFormsM10 D Δ ∧
        Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
          (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ _ => C π α₀)
            (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
          (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
            Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
            Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s) ∧
        C π α₀) →
    (ReorgEnd.TckOpenSlice D Δ Γ Alpha Ω u π α₀) →
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w

/-- Proof-only: the view-disjunct G19 forms (`a ∈ Ω.hidden \ Env.prot (Γ.kill Alpha) Ω`, `a ≠ α₀`,
    `¬ Ω_f.InsideFoldedHidingChain π a`) at a non-endable current-frame root (vacuous at a regular
    End; proved at CallPtr `End {γ}` via `RFormsS_m297A` at `F = {γ}, x = none` + `G19Land_m388A`). -/
def ReorgEnd.G19ViewRunForms (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {Ω_b Ω_f : Env} {Ω'_r : BC.Env},
    Env.SimInvariant D Δ Γ [] Ω →
    ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b →
    ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f →
    Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f →
    ∀ {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω_f π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω_f.VisiblePath π →
      π.pos < Ω_f.curFrame.bindings.length →
      a ∈ Ω.hidden → a ∉ Env.prot (Γ.kill Alpha) Ω → a ≠ α₀ →
      ¬ Ω_f.InsideFoldedHidingChain π a →
      (∃ (x : String) (r₀ : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r₀) ∧
        ¬ r₀.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) →
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- Proof-only (round m384A): **the G19 forms when a named current-frame root is not endable** in
    the phase context (`ReorgEnd.NonEndableCurRoot_m376A`, the trigger of the G19 slice). At a
    regular End it is vacuous (`Endable.g19RunIfHard_m384A`, `Reorg/EndLifetimes/G19Entry384.lean`);
    at the relaxed CallPtr `End {γ}` it is produced at the call (`Call.callPtr_g19RunForms_TODO`). -/
def ReorgEnd.G19RunIfHard_m384A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ReorgEnd.NonEndableCurRoot_m376A D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω →
  ReorgEnd.G19RunForms_m384A D Δ Γ Alpha Ω ∧ ReorgEnd.G19ViewRunForms D Δ Γ Alpha Ω

/-- **The TC-K residual, split** (round 31; formerly `ReorgEnd.tckResidual_core_TODO`;
    `reports/bc3-atk-walk.md` §6 S1–S2: `hgroup` from `hinvf.group`,
    `hshape` by `Env.ShapeBack.of_reorgEnd`): R1-K of `ReorgEnd.TckResidual` without its round-19
    slice. The subject's root is the binding at `π.pos`:
    * an **outer-frame** subject with a view `some a` and `α₀` not hidden is in Route K's class
      (`ReorgEnd.KSClass`; round m34, replacing O1 along the trace given `Env.MovingLanded`), so its
      form waits only on Route K's moving rest (`hRK`); round m376A: every outer subject, at every
      view, is in the dead-view extension `ReorgEnd.KSClassFD_m376A` (`hRK`, run at the
      extension) or, when its protection is lost in this End, in `ReorgEnd.KSClassAF_m107B`
      (`hRKA`), and `hRK`'s rest is vacuous without a non-endable named current-frame root;
    * (round m371A) a subject below an **anonymous** root or below a forgettability **source on
      its path** has its kill-step at its view from the run state (K1,
      `ReorgEnd.tck_sourceOrAnon_m369I`), and one below a **named current-frame root of `S`** from
      the scoped witness of its entry source (W, `ReorgEnd.tck_evidenceRoot_m371A`): the residue's
      premise `hroot`;
    * a **current-frame** subject left is below a named root at a position outside `S` — its entry
      value is not endable (`hS`, the binders kept along the trace, `Env.ShapeBack.of_reorgEnd`) —
      and `hcls` makes `α₀` hidden and unprotected in the phase (round 33): G19.
    (Until round m371A the residual's last premise and round 19's Lemma P (`hg2`) left the slice
    RB of a hidden unprotected witness `b' = z`; it is closed by W.)
    The rest was the residue `ReorgEnd.tckResidual_open_TODO` (`ReorgEnd.TckOpenSlice`). Round
    m384A: an outer subject is closed by `ReorgEnd.tckOuter_m384A` (premise `hSl`), so the slice is
    G19 alone; it is read off the phase start's G19 forms (premise `hG19`,
    `ReorgEnd.G19RunIfHard_m384A`: vacuous at a regular End, `Endable.g19RunIfHard_m384A`; produced
    at the call for the CallPtr `End {γ}`, `Call.callPtr_g19RunForms_TODO`). No residue here. -/
theorem ReorgEnd.tckResidual_core {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) (S : Set Nat)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (u : Env) (X : List Lifetime)
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ u.VisiblePath π) (htc : u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀))))
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hshape : Env.ShapeBack u Ω_f) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hu₀.toReorgEnd
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  /- round m107B: the clauses from the kill-step at the view (`α ≤ α₀` from `u`'s
     well-formedness); round m309A: and the view form itself (`Env.EstClausesV_m303I`) -/
  have hest : HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p →
      Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
    intro hv₀
    have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
      (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
    obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
    obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
    rw [hclu] at hwb
    obtain ⟨Α, hv⟩ := hwb.read hrd hD
    exact ⟨Env.estPair_of_killStep_m107B hv.1 hv₀, fun _ => hv₀⟩
  /- round m384A: an outer subject is closed by Route K at the outer part of its class
     (`ReorgEnd.tckOuter_m384A`), with no residue -/
  by_cases hout : u.OutsideCurFrame π
  · exact ReorgEnd.tckOuter_m384A hinv hbatch hsteps hinvf hSl u X hu₀ hu₁ hX π ℓ α₀ α τ_p_0 τ_p w
      hr hnv hout hcls
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) u π
  · -- the `⊥`-image case (forgettability, also through pinned and cyclic contents) and the
    -- fold-sealed case, from the facts of `u` (m27)
    exact hest (Env.StateFactsM21.formedKill_m21
      (ReorgEnd.Checked.stateFactsM44 hinv hbatch hu₀ hu₁ hinvf) hfr hr)
  by_cases hk : Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w
  · exact hk
  -- E3 (round 51): a covered subject has its kill-form; a revealed node's cover is one
  have hcov : ¬ Env.SubjectCovered D Δ (Env.hctx (Γ.kill Alpha) Ω) u π := fun hc =>
    hk (hest (hc.killForm hD hr (BC.Ctx.Le.refl _)))
  have hos : ¬ Env.OrcShowsSubject (Γ.kill Alpha) u π := by
    intro hs
    have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
      (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
    have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
      hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
    obtain ⟨hwfu, -, -⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
    have hW : Env.hctx (Γ.kill Alpha) u = Env.hctx (Γ.kill Alpha) Ω :=
      id (ReorgEnd.hctx_eq htr)
    have h := (ReorgEnd.orc_run hinv hgroup hup_live hbatch hu₀).1.subjectCovered hwfu hs
    rw [hW] at h
    exact hcov h
  -- the facts of the run's states up to `u` (m21)
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x u →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ (hx.trans hu₁) hinvf
  -- Route K (round 54): an FKS-subject of the phase start has its kill-form at its view
  -- (m231B: Route K's rest reduced to its current-frame part, `ks_of_cur_m231B`)
  have hhw₀ : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅ := by
    have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
    exact hhw.2.1
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq ((ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans
      hsteps.toReorgEnd)).symm ▸ hc)
  have hRK : ¬ (Env.SlotFormsM10 D Δ ∧
      Env.ClassKillFormsMovingRestOff_m231B D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (ReorgEnd.KSHidM17 Γ Ω)
        (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)
          (ReorgEnd.KSClassFD_m376A Γ Alpha Ω)
          (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
            ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s))
      (fun ρ => Ω.OutsideCurFrame ρ ∨ ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ) ∧
      ReorgEnd.KSClassFD_m376A Γ Alpha Ω u π α₀ α) := fun ⟨hSl, hrest, hc⟩ =>
    hk (hest (ReorgEnd.startClassFormsRestSF_run_m371A hinv hgroup hup_live hbatch hu₀
      (G := ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b) (fun h₀ hx => ⟨hF h₀ hx, h₀⟩)
      (ReorgEnd.KSClassFD_m376A.back Γ Alpha Ω)
      (fun x y ρ a α hd g h => ReorgEnd.KSClassFD_m376A.keep Γ Alpha Ω x y ρ a α hd g h)
      (ReorgEnd.ksClassFD_entryH_m376A hinv hup_live (ReorgEnd.EntryViewForms.of_hidden_m19 hinv
        hup_live (ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D hinv hup_live
          hinv.fksViewHidUnprot_nil_m114D)))
      hSl (Env.ClassKillFormsMovingRest.ks_of_curE_m371A hSl.2.2 hhw₀
        (fun hft hct hc' hE hr' => hE.elim
          (fun h => ReorgEnd.ksE_form_m371A hinv hgroup hup_live hbatch hSE hft hct hc' h hr')
          (fun h => ReorgEnd.ksCover_form_m380A hinv hgroup hup_live hbatch hft hct hc' h.1 h.2 hr'))
        hrest)
      π ℓ α₀ α τ_p_0 τ_p w hr (.inl hnv) hc))
  /- round m107B: the outer protected class at a view that is not frozen
     (`ReorgEnd.KSClassAF_m107B`), entered from F′ and closed under MutableBorrow-Keep (a dead
     view is not frozen); round m287A: entered from the stored P2-K-W and P2-K-H
     (`ReorgEnd.ksClassAF_entry_m287A`), so `hRKA` no longer carries F′'s outer half -/
  have hRKA : ¬ (Env.SlotFormsM10 D Δ ∧ ReorgEnd.KSClassAF_m107B Γ Ω u π α₀ α) :=
    fun ⟨hSl, hc⟩ =>
    hk (hest (ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hup_live hbatch hu₀ hF
      (ReorgEnd.KSClassAF_m107B.back_m231B Γ Ω)
      (ReorgEnd.KSClassAF_m107B.keep_m231B hgroup)
      (ReorgEnd.ksClassAF_entry_m287A hinv hup_live) hSl
      (Env.ClassKillFormsMovingRest.af_m231B hSl.2.2)
      π ℓ α₀ α τ_p_0 τ_p w hr (.inl hnv) hc))
  -- E3's hybrid trace (m15): a start class covered or kill-formed at the phase start
  have hE3 : ¬ ∃ C : Path → Lifetime → Prop,
      Env.CoverOrKillM15 D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.hctx (Γ.kill Alpha) Ω)
        (fun _ π α₀ _ => C π α₀) Ω ∧ Env.SlotFormsM10 D Δ ∧
      Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
        (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ π α₀ _ => C π α₀)
          (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
        (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s) ∧
      C π α₀ := fun ⟨_, hent, hSl, hrest, hc⟩ =>
    hk (hest (ReorgEnd.startClassFormsRest_run_m21 hinv hgroup hup_live hbatch hu₀ hF
      (hent.classKillForms_m15 hD (BC.Ctx.Le.refl _)) hSl hrest π ℓ α₀ α τ_p_0 τ_p w hr
      (.inl hnv) hc))
  have hg19 := (ReorgEnd.g19Open_or_killForm hinv hbatch hsteps hinvf hu₁ hr).resolve_right
    fun h => hk (hest h)
  /- round m371A: the roots with evidence are closed — an anonymous root or a source on the path
     by the run state (K1, `ReorgEnd.tck_sourceOrAnon_m369I`), a named current-frame root of `S`
     by the scoped witness of its entry source (W, `ReorgEnd.tck_evidenceRoot_m371A`) -/
  have hroot : ∃ (x : String) (root : Value), u.bindings[π.pos]? = some (.named x, root) ∧
      ¬ root.SourceOnPath_m369I π.projs ∧
      ¬ (π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length) := by
    have hΞf : Env.hctx (Γ.kill Alpha) Ω = Env.hctx (Γ.kill Alpha) Ω_f :=
      (ReorgEnd.hctx_eq (htr.trans hu₁.toReorgEnd)).symm
    obtain ⟨b, root, hb, -⟩ := EnvRead.iff_bindings.mp hr
    cases b with
    | anon => exact absurd (ReorgEnd.tck_sourceOrAnon_m369I hu₁ hinvf hΞf hb (.inl rfl) hr) hk
    | named x =>
        exact ⟨x, root, hb,
          fun hs => hk (ReorgEnd.tck_sourceOrAnon_m369I hu₁ hinvf hΞf hb (.inr hs) hr),
          fun ⟨hS', hlt⟩ => hk (ReorgEnd.tck_evidenceRoot_m371A hinv hgroup hbatch hinvf hSE hu₀ hu₁
            hX hr hcls hb hS' hlt)⟩
  /- round m380A (CE): a current-frame subject below an entry cover is closed by the cover carried
     to `u` (`ReorgEnd.tck_entryCover_m380A`) -/
  have hnce : π.pos < u.curFrame.bindings.length →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π := fun hlt hce =>
    hk (ReorgEnd.tck_entryCover_m380A hinv hgroup hbatch hinvf hu₀ hu₁ hX hr hlt hcls hce)
  have hlt : π.pos < u.curFrame.bindings.length := Nat.lt_of_not_le hout
  /- round m384A: the G19 slice is read off the phase start's G19 forms (`hG19`; the former
     residue `ReorgEnd.tckResidual_open_TODO`), triggered by its non-endable named root -/
  suffices hslice : ReorgEnd.TckOpenSlice D Δ Γ Alpha Ω u π α₀ by
    obtain ⟨-, -, -, x₀, r₀, hcur₀, hne⟩ := id hslice
    exact (hG19 ⟨π.pos, x₀, r₀, hcur₀, hne⟩).1
      hinv hbatch hsteps hinvf hSl S hS hSE u X hu₀ hu₁ hX π ℓ α₀ α τ_p_0 τ_p w hr hnv htc hcls
      hroot hnce hgroup hshape hfr hg19 hcov hos hRK hRKA hE3 hslice
  -- a named current-frame root outside `S` (round m371A: the only current-frame case left, `hroot`):
  -- not endable at the entry
  obtain ⟨x, root, hb, -, hno⟩ := hroot
  have hsh : Env.ShapeBack Ω u := Env.ShapeBack.of_reorgEnd htr
  obtain ⟨r₀, hb₀⟩ := hsh.1 _ _ root hb
  have hlt₀ : π.pos < Ω.curFrame.bindings.length := hsh.2 ▸ hlt
  have hcur₀ : Ω.curFrame.bindings[π.pos]? = some (.named x, r₀) := by
    rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt₀] at hb₀
    exact hb₀
  have hcl : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω := by
    rcases hcls with ⟨hc, -⟩ | ⟨hc | ⟨hc, -⟩, -⟩
    · obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hc
      have hpr : α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u := by
        by_contra hpr
        exact hn (Finset.mem_sdiff.mpr ⟨hh, hpr⟩)
      refine ⟨(ReorgEnd.hidden_iff htr α₀).mp (List.mem_toFinset.mp hh), fun hp => ?_⟩
      rw [← Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)] at hp
      exact (Finset.mem_sdiff.mp hpr).2 hp
    · obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hc
      exact ⟨(hX α₀).mp (List.mem_toFinset.mp hx),
        fun hp => hn (Env.prot_mono Ω (Finset.filter_subset _ _) hp)⟩
    · exact absurd hc hout
  exact ⟨hlt, hcl.1, hcl.2, x, r₀, hcur₀, fun he => hno ⟨hS hcur₀ he, hlt⟩⟩

/-- `ReorgEnd.tckResidual_core` with its derived premises: the frozen group (`hinvf.group`) and
    the binders kept back along the trace (`Env.ShapeBack.of_reorgEnd`). Round m371A: no
    evidence premise (`hlast`, `hsl`, `hg2` dropped; the core closes the roots with evidence). -/
theorem ReorgEnd.tckResidual_rest {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) (S : Set Nat)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (u : Env) (X : List Lifetime)
    (hu₀ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hu₁ : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ u.VisiblePath π) (htc : u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w)
    (hcls : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w :=
  ReorgEnd.tckResidual_core hinv hbatch hsteps hinvf hSl hG19 S hS hSE u X hu₀ hu₁ hX π ℓ α₀ α τ_p_0 τ_p w hr
    hnv htc hcls hinvf.group (Env.ShapeBack.of_reorgEnd hu₁.toReorgEnd)

/-- **The TC-K residual on the real trace of the phase** (`reports/bc3-audit-r1.md` §1.4):
    `ReorgEnd.tckResidual_rest`. Round m371A: the residual's last premise (the root has no
    evidence, or its evidence left a witness) is not read any more — the roots with evidence are
    closed in `ReorgEnd.tckResidual_core` from the trace's own evidence (K1 and W), so this proves
    `ReorgEnd.TckResidual` for every subject of its class (the round-19 slice, `α = ∅` in the
    current frame at a regular End, formerly closed here through that premise, is one of them). -/
theorem ReorgEnd.tckResidual_of_trace {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω) (S : Set Nat)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    ReorgEnd.TckResidual D Δ Γ Alpha Ω Ω_b Ω_f S := by
  /- round m371A: the residual's last premise (the root has no evidence, or the evidence left a
     witness) is not read: the roots with evidence are closed in `ReorgEnd.tckResidual_core`
     from the trace's own evidence (K1, W) -/
  rintro u X hu₀ hu₁ hX π ℓ α₀ α τ_p_0 τ_p w hr hnv htc hcls -
  exact ReorgEnd.tckResidual_rest hinv hbatch hsteps hinvf hSl hG19 S hS hSE u X hu₀ hu₁ hX π ℓ α₀ α
    τ_p_0 τ_p w hr hnv htc hcls

/-- **TC-K at a state of the checked End run, with the view form at a hidden `α₀`** (round m309A,
    END-FVH-T of `reports/bc3-wI-m303.md`; the former local `tck` of `ReorgEnd.frozenKillSteps`,
    extracted, which reads its `.1`): at a state `u` of the run `Ω_b ⇝ Ω_f` (with its facts), a
    non-visible mutable borrow below a typed container, of TC-K's class, has the clauses
    `Env.EstClauses` and, when `α₀` is hidden at the phase start, its kill-step at the view
    (`Env.EstClausesV_m303I`). Proved from the endable evidence of the root
    (`Env.killStep_of_rootEvidence`, which concludes at the view); the other cases are the
    residual `hres` (`ReorgEnd.TckResidual`, conclusion `Env.EstClausesV_m303I` since round m309A).
    Read at `u = Ω_f` for F‴ₕ at the end of the run (`ReorgEnd.tckView_exit_m309A`). -/
theorem ReorgEnd.tckV_m303I {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) {S : Set Nat}
    (hres : ReorgEnd.TckResidual D Δ Γ Alpha Ω Ω_b Ω_f S)
    (u : Env) (X : List Lifetime) (Γvu : BC.LftCtx)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hsuf : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hwfu : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) u true)
    (hcl : Env.hctx (Env.hctx (Γ.kill Alpha) Ω) u = Env.hctx (Γ.kill Alpha) Ω)
    (hhu : ∀ a, a ∈ u.hidden ↔ a ∈ Ω.hidden) (hX : ∀ a, a ∈ X ↔ a ∈ Ω.hidden)
    (hanon : Env.AnonDroppable D Δ (Env.hctx (Γ.kill Alpha) Ω) u)
    (hval : ∀ p ∈ u.bindings, p.2.AllValidLifetimes Γvu)
    (hadu : ∀ p ∈ u.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω))
    (hsrcu : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S u)
    (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ¬ u.VisiblePath π) (hbelow : u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w)
    (hcase : (α₀ ∈ u.hidden.toFinset \
          (u.hidden.toFinset \ (Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u)) ∧
        (¬ u.InsideFoldedHidingChain π α₀)) ∨
      ((α₀ ∈ X.toFinset \ Env.prot Γ Ω ∨
          (u.OutsideCurFrame π ∧ α₀ ∉ (Γ.kill Alpha).frozen ∪ X.toFinset)) ∧
        (¬ (∃ η ∈ insert α₀ (Env.chain Ω α₀), u.InsideFoldedHiding π η) ∨
          (α ≠ none ∧ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α ∧
            BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α₀)))) :
    Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
  classical
  set Ξ := Env.hctx (Γ.kill Alpha) Ω
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Ξ :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hgroupH : BC.NoOutliveFrozen (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
    intro α hα
    rw [hKΞ]
    rcases Env.mem_hctx_frozen hα with h | h
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup α h))
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)
  have hres' := hres u X hpre hsuf hX π ℓ α₀ α τ_p_0 τ_p w hr hnv hbelow hcase
  cases hr with
  | @base root hlook hread =>
      obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hlook
      change root' = root at hroot
      subst root'
      have hmem : (b, root) ∈ u.bindings := List.mem_of_getElem? hget
      /- round m107B: TC-K is stated as `Env.EstClauses`; from the kill-step at the view by
         `α ≤ α₀` (`u`'s well-formedness) -/
      have hαα₀' : BC.LftLe Ξ α (some α₀) := by
        have hwb := hwfu.bindingsWf _ hmem
        rw [hcl] at hwb
        obtain ⟨Α, hv⟩ := hwb.read hread hD
        exact hv.1
      have hks : HasType D Δ (Ξ.killOpt α) ∅ w τ_p ∨ ((α ≠ none ∧ ∃ b' : Option Lifetime,
          ¬ BC.LftDead Ξ b' ∧ BC.LftLe Ξ b' (some α₀)) ∨ ¬ (b = .anon ∨
          ∃ x, b = .named x ∧ π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length)) := by
        by_cases hgood : b = .anon ∨
            ∃ x, b = .named x ∧ π.pos ∈ S ∧ π.pos < u.curFrame.bindings.length
        · have hev : root.EndableEvidence D Δ (Env.hctx Γ Ω)
              (BC.LftCtx.liveUnion (Env.hctx Γ Ω) Γvu) (Alpha.filter (· ∉ Ω.hidden)) := by
            rcases hgood with rfl | ⟨x, rfl, hS, hlt⟩
            · exact .forgettable rfl (by rw [hKΞ]; exact BorrowCheck.BC.Ctx.Le.refl _)
                (hanon (b := .anon) (v := root) hmem rfl)
            · have hgetC : u.curFrame.bindings[π.pos]? = some (.named x, root) := by
                rw [Env.curFrame_bindings_getElem? hlt]
                exact hget
              exact .source rfl ((hsrcu hS hgetC).mono_valid BC.LftCtx.liveUnion_left)
          rcases Env.killStep_of_rootEvidence hKΞ hwfu hgroupH hcl
              (fun p hp => (hval p hp).monoLive BC.LftCtx.liveUnion_right) hadu
              (fun η hη => BC.LftCtx.liveUnion_left _
                ((Env.hctx_live_mem_iff _ _ _).2 (.inr ((hhu η).1 hη)))) hget hev hread with
            hk | ⟨b', hnd, hge⟩
          · exact .inl hk
          · have hαα₀ : BC.LftLe Ξ α (some α₀) := by
              have hwb := hwfu.bindingsWf _ hmem
              rw [hcl] at hwb
              obtain ⟨Α, hv⟩ := hwb.read hread hD
              exact hv.1
            cases α with
            | none => exact absurd ((BC.LftDead.emptyDead rfl).leDead hge) hnd
            | some a => exact .inr (.inl ⟨nofun, b', hnd, .trans hge hαα₀⟩)
        · exact .inr (.inr hgood)
      rcases hks with hk | hks
      · exact ⟨Env.estPair_of_killStep_m107B hαα₀' hk, fun _ => hk⟩
      · refine hres' fun b' root' hget' => ?_
        rw [hget] at hget'
        cases hget'
        exact hks

/-- **`frozen_kill_steps` along the runtime phase** (route B of `reports/bc3-assess-fks-phase.md`
    §3.3): the side relation `Env.FrozenKillStepsKeep` at the entry (`of_entry`), in the phase
    context `Ξ = Env.hctx (kill(Γ, Α)) Ω` with the protection and the chains of the phase start,
    kept by the batch of hard shared borrows (`shrEnvEnd`) and by each checked step: the lowering
    families by `Core/FksLower.lean`; the give-backs and the cyclic conversions are the open part
    below. -/
theorem ReorgEnd.frozenKillSteps {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω_b)
    (hres : ReorgEnd.TckResidual D Δ Γ Alpha Ω Ω_b Ω_f S) :
    Env.FrozenKillStepsPreWrap D Δ (Γ.kill Alpha) Ω_f := by
  classical
  set K := Γ.kill Alpha
  set Ξ := Env.hctx K Ω
  set P := Env.prot Γ Ω
  set C : Lifetime → Finset Lifetime := fun α₀ => insert α₀ (Env.chain Ω α₀)
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hbatchR : ReorgEnd D Δ Ξ Ω Ω_b := ShrEnvEnd.toReorgEnd' hbatch
  have htrace : ReorgEnd D Δ Ξ Ω Ω_f := hbatchR.trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hentry := Env.FrozenKillStepsKeep.of_entry hinv hgroup hup_live (hfks2.houter
    (by simpa [Env.consAnonList] using hinv.hiddenWf) hgroup hup_live)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  obtain ⟨hfb, hhb⟩ := hentry.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb
  have hΞf : Ξ = Env.hctx K Ω_f := id (ReorgEnd.hctx_eq htrace).symm
  /- The frozen lifetimes of the phase context, and the protected set of the phase start. -/
  have hKlive : K.live ⊆ Γ.live := Finset.filter_subset _ _
  have hfrΞ : ∀ a ∈ Ξ.frozen, a ∈ K.frozen ∨ a ∈ P := fun a ha =>
    (Env.hctx_frozen_sub_prot ha).imp_right fun h => Env.prot_mono Ω hKlive h
  have hPX : ∀ {t : Env}, (∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden) → ∀ a ∈ P, a ∈ t.hidden :=
    fun hh a ha => (hh a).mpr (List.mem_toFinset.mp (Env.prot_subset_hidden Γ Ω ha))
  have hXfr : ∀ {t : Env}, (∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden) → ∀ a ∈ t.hidden, a ∉ K.frozen :=
    fun hh a ha hfr => hhw.not_live a ((hh a).mp ha) (hKlive (K.frozenLive hfr))
  have hliveΞ : ∀ {t : Env}, (∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden) → ∀ η ∈ t.hidden, η ∈ Ξ.live :=
    fun hh η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr ((hh η).mp hη))
  /- The facts of the state the trace reaches next: the source of the next step, or its end. -/
  have tfacts : ∀ t, ReorgEnd.Checked D Δ Ξ t Ω_f →
      (∀ p ∈ t.bindings, p.2.WellFormed D Δ Ξ ∅ true) ∧ Env.AnonDroppable D Δ Ξ t ∧
        (∃ Γv, ∀ p ∈ t.bindings, p.2.AllValidLifetimes Γv) ∧
        Env.WellFormed D Δ Ξ t true ∧ Env.hctx Ξ t = Ξ ∧
        (∀ p ∈ t.bindings, p.2.AnchorsDead Ξ) := by
    intro t ht
    have hof : ∀ {Γ₀ : BC.LftCtx} {A₀ : Finset Lifetime} {Ω_r : BC.Env},
        Ξ = Env.hctx (Γ₀.kill A₀) t → Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r t →
        (∀ p ∈ t.bindings, p.2.WellFormed D Δ Ξ ∅ true) ∧ Env.AnonDroppable D Δ Ξ t ∧
          (∃ Γv, ∀ p ∈ t.bindings, p.2.AllValidLifetimes Γv) ∧
          Env.WellFormed D Δ Ξ t true ∧ Env.hctx Ξ t = Ξ ∧
          (∀ p ∈ t.bindings, p.2.AnchorsDead Ξ) := by
      intro Γ₀ A₀ Ω_r heq hri
      refine ⟨fun p hp => heq ▸ hri.wellFormed.bindingsWf p hp, heq ▸ hri.anonDroppable,
        ⟨_, hri.allValid⟩, ?_, by rw [heq]; exact Env.hctx_idem _ _,
        fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp⟩
      rw [heq]
      exact hri.wellFormed.hctx_self' (Env.HiddenWfEnd.not_live_killSet hri.hiddenWf A₀)
    rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨c, ⟨-, -, -, Γ₀, A₀, Ω_r, heq, hri⟩, -⟩
    · exact hof hΞf hinvf
    · exact hof heq hri
  /- The context in which the evidence of the named roots is stated, and its kill. -/
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Ξ :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hgroupH : BC.NoOutliveFrozen (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) := by
    intro α hα
    rw [hKΞ]
    rcases Env.mem_hctx_frozen hα with h | h
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inl (hgroup α h))
    · exact (Env.hctx_live_mem_iff _ _ _).2 (.inr h)
  /- (TC-K, `reports/bc3-assess-typedcontainer.md` §1.1, §2.1) the kill-step at
     the current lifetime of the non-exempt tracked borrows below a typed container (anchored, or
     at a position visible up to folded values): `hopen2` below the written path of a moving step
     (give-backs MB/PMB/CMB/VML, MB/PMB/RB-Cyclic, RB-Activate, CRB return and mut-return), in
     the Keep-clause form (no live form inside a folded value: TC-L is false before the
     post-phase wrap, TC1/TC3, so the Keep relation and this lemma's conclusion,
     `Env.FrozenKillStepsPreWrap`, omit it), and `hKf` at the leaving borrows at the exit.
     TRUE (argued, §2.1): evidence E1 (BC `endable(kill(Γ, Α), Ω)`), E2 (`endable_dying`'s
     `endable_source(latest)` for given-back contents), E3 (enclosing `⊥`/forgettable holders),
     the (KS)-relative walk (`Env.estBelow`), Lemma P and the chain lemma (§2.3). Residuals: CE-A1
     (anchored, owner) and R-b′ (a foreign hidden name in a nested folded header, P9/Q5). Every
     other moved borrow is re-typed from the forgettability of its context
     (`Env.FrozenKillStepsKeepBelow.of_state`); T-cur outside the current frame at the entry
     comes from FKS v2 (`Env.FrozenKillStepsV2.houter`).
     Proved from the endable evidence of the root (`Env.killStep_of_rootEvidence`): an anonymous
     root's forgettability, a named root's carried endable source (`Env.SourceAt`); the other
     cases are the residual `hres`, at the states of the trace. -/
  have tck : ∀ (u : Env) (X : List Lifetime) (Γvu : BC.LftCtx), ReorgEnd.Checked D Δ Ξ Ω_b u →
      ReorgEnd.Checked D Δ Ξ u Ω_f → Env.WellFormed D Δ Ξ u true →
      Env.hctx Ξ u = Ξ → (∀ a, a ∈ u.hidden ↔ a ∈ Ω.hidden) → (∀ a, a ∈ X ↔ a ∈ Ω.hidden) →
      Env.AnonDroppable D Δ Ξ u → (∀ p ∈ u.bindings, p.2.AllValidLifetimes Γvu) →
      (∀ p ∈ u.bindings, p.2.AnchorsDead Ξ) →
      Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S u →
      ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
        (w : Value), EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ u.VisiblePath π → u.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w →
      ((α₀ ∈ u.hidden.toFinset \ (u.hidden.toFinset \ (P \ Env.prot K u)) ∧
          (¬ u.InsideFoldedHidingChain π α₀)) ∨
        ((α₀ ∈ X.toFinset \ P ∨ (u.OutsideCurFrame π ∧ α₀ ∉ K.frozen ∪ X.toFinset)) ∧
          (¬ (∃ η ∈ C α₀, u.InsideFoldedHiding π η) ∨
            (α ≠ none ∧ BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀)))) →
      Env.EstClauses D Δ Ξ u π α₀ α τ_p w := by
    intro u X Γvu hpre hsuf hwfu hcl hhu hX hanon hval hadu hsrcu π ℓ α₀ α τ_p_0 τ_p w hr hnv
      hbelow hcase
    /- round m309A: the extracted `ReorgEnd.tckV_m303I` (at the view too), its clauses -/
    exact (ReorgEnd.tckV_m303I hinv hgroup hup_live hinvf hres u X Γvu hpre hsuf hwfu hcl hhu hX hanon
      hval hadu hsrcu π ℓ α₀ α τ_p_0 τ_p w hr hnv hbelow hcase).1
  /- **TC-K below the written path of a moving step** (`hopen2`), from `tck` at the target. -/
  have hopen2 :
      ∀ (s t : Env) (π_l : Path), ReorgEnd.Checked D Δ Ξ Ω_b t → ReorgEnd.Checked D Δ Ξ t Ω_f →
        (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) → (∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden) →
        Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S t →
        Env.TypedContainerBelow D Δ K Ξ P C s.hidden t π_l := by
    intro s t π_l hpre hrest hh hh' hsrct
    obtain ⟨-, hanont, ⟨Γvt, hvalt⟩, hwfE, hclt, hadt⟩ := tfacts t hrest
    intro S' ℓ α₀ α τ_p_0 τ_p w π_y y e c R hr hnv hcond hfold hy hty hvis hc hR hpos hproj
    exact tck t s.hidden Γvt hpre hrest hwfE hclt hh' hh hanont hvalt hadt hsrct _ ℓ α₀ α τ_p_0
      τ_p w hr hnv ⟨π_y, y, e, c, R, hy, hty, hvis, hc, hR, hpos, hproj⟩ (.inr ⟨hcond, hfold⟩)
  have key : ∀ s, ReorgEnd.Checked D Δ Ξ Ω_b s → ReorgEnd.Checked D Δ Ξ s Ω_f →
      (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S s →
      Env.FrozenKillStepsKeep D Δ K Ξ P C s →
      Env.FrozenKillStepsKeep D Δ K Ξ P C Ω_f := by
    intro s hpre hs
    revert hpre
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ _ h => h
    | @head s t hlast hrest ih =>
        intro hpre hh hsrcs hf
        have hpret : ReorgEnd.Checked D Δ Ξ Ω_b t := hpre.tail hlast
        obtain ⟨hwfs, -, hstep, hri⟩ := hlast
        have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
          fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
        have hh' : ∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden := fun a => (hhs a).trans (hh a)
        have hΞs : Env.hctx Ξ s = Ξ := by
          obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
          rw [heq]
          exact Env.hctx_idem _ _
        have hsrct : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden))
            S t := by
          intro pos x v hS hm
          exact Env.SourceAt.step hKΞ hwfs hΞs hsrcs hstep hS hm
        refine ih hpret hh' hsrct ?_
        obtain ⟨hwft, hanont, -, -⟩ := tfacts t hrest
        have hgive : ∀ π_l v_l, EnvRead s π_l v_l → v_l.IsMovingSite →
            Env.FrozenKillStepsKeepBelow D Δ K Ξ P C s.hidden t π_l :=
          fun π_l _ _ _ => Env.FrozenKillStepsKeepBelow.of_state hD hwft
            (hliveΞ hh') hanont (hXfr hh) (hPX hh) hfrΞ
            (hopen2 s t π_l hpret hrest hh hh' hsrct)
        cases hstep with
        | deadMutBorrow hr hw => exact hf.deadMutBorrow hwfs hΞs hr hw
        | deadShrBorrow hr hw => exact hf.deadShrBorrow hwfs hΞs hr hw
        | shrBorrowKeep hr hd _ hw => exact hf.shrBorrowKeep hwfs.variantsWf hr hd hw
        | shrBorrowKill hr hd hw =>
            obtain ⟨Α, hv⟩ := hwfs.readValue_ext hΞs hr
            exact hf.shrBorrowKill hwfs.variantsWf hr hv.1 hd hw
        | shrLoan hr _ hw => exact hf.shrLoan hwfs.variantsWf hr hw
        | mutBorrowKeep hr hd hl hw => exact hf.mutBorrowKeep hwfs.variantsWf hr hd hl hw
        | fakeMutLoan hr _ hw => exact hf.fakeMutLoan hwfs.variantsWf hr hw
        | cyclicMutBorrowKeep hr hw => exact hf.cyclicMutBorrowKeep hwfs hΞs hr hw
        | pinnedMutBorrowReset hr _ hw => exact hf.pinnedMutBorrowReset hwfs hΞs hr hw
        | cyclicMutLoan hr _ hw => exact hf.cyclicMutLoan hwfs.variantsWf hr hw
        | resBorrowKeep hr hd _ hw => exact hf.resBorrowKeep hwfs.variantsWf hr hd hw
        | cyclicResBorrowKeep hr hd _ hw => exact hf.cyclicResBorrowKeep hwfs.variantsWf hr hd hw
        | activatedResBorrow hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResBorrow hwfs.variantsWf hr hw
        | resLoanKeep hr hd _ hw => exact hf.resLoanKeep hwfs.variantsWf hr hd hw
        | activatedResLoan hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResLoan hwfs.variantsWf hr hw
        | enlargeCyclicSets he => exact hf.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
        | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ _ _ hseq hw₁ =>
            exact hf.mutBorrowKill_of_below hwfs hΞs hb hl hdisj hα₀ (hsplit.imp (·.2) (·.2)) hw₀
              hseq hw₁ hhs (hgive _ _ hl trivial)
        | pinnedMutBorrowKill hb hl hdisj _ hsplit hw₀ _ _ hseq hw₁ =>
            exact hf.pinnedMutBorrowKill_of_below hwfs hΞs hb hl hdisj (hsplit.imp (·.2) (·.2))
              hw₀ hseq hw₁ hhs (hgive _ _ hl trivial)
        | cyclicMutBorrow hb hl hdisj hw₀ _ _ hseq hw₁ =>
            exact hf.cyclicMutBorrow_of_below hwfs hΞs hb hl hdisj hw₀ hseq hw₁ hhs
              (hgive _ _ hl trivial)
        | virtualMutLoan hl _ hsplit _ _ hseq hw =>
            exact hf.virtualMutLoan_of_below hwfs.variantsWf hl (hsplit.imp (·.2) (·.2)) hseq hw hhs
              (hgive _ _ hl trivial)
        | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
            exact hf.mutBorrowCyclic_of_below hwfs hΞs hb hl hα₀ (hsplit.imp (·.2) (·.2)) hwi hw
              hhs (hgive _ _ hb trivial)
        | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
            exact hf.pinnedMutBorrowCyclic_of_below hwfs hΞs hb hw hhs (hgive _ _ hb trivial)
        | resBorrowActivate hl hb _ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            exact hf.resBorrowActivate_of_below hwfs.variantsWf hl hb hdisj hseq hw₀ hw₁ hhs (hgive _ _ hb trivial)
        | resBorrowCyclic hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            exact hf.resBorrowCyclic_of_below hwfs.variantsWf hl hrb hwi hw hhs (hgive _ _ hl trivial)
        | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
            exact hf.cyclicResBorrow_of_below hwfs.variantsWf hl hb hdisj hseq hw₀ hw₁ hhs (hgive _ _ hb trivial)
        | cyclicResBorrowMutReturn hl _ _ _ _ _ _ hseq hβ hv hw =>
            subst hβ hv
            exact hf.cyclicResBorrowMutReturn_of_below hwfs.variantsWf hl hseq hw hhs (hgive _ _ hl trivial)
  /- The chains of the phase start are those of the exit: the steps keep the anchor pairs. -/
  have hchain : ∀ α₀, Env.chain Ω_f α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (ReorgEnd.hidden_iff htrace) (ReorgEnd.anchors_iff htrace)
  refine (key Ω_b .refl hsteps hhb hsrc hfb).frozenKillSteps hΞf
    (fun α₀ η hη => by rw [hchain]; exact Finset.mem_insert.mp hη) ?_
  /- EST: the borrows protected at the phase start that leave the protected set at the exit (the
     T1a residual of `reports/bc3-assess-tcur.md` §3.3) are re-typed from the state at the exit,
     as the moved borrows are (`Env.FrozenKillStepsKeepBelow.of_state`, read at the root of their
     binding with the leaving set as the tracked one), but for the typed containers (`hopen.2.2`). -/
  rintro ⟨p, Q⟩ ℓ α₀ α τ_p_0 τ_p w hPα ⟨hr, hnv, hcond, hfold⟩
  have hhf : ∀ a, a ∈ Ω_f.hidden ↔ a ∈ Ω.hidden := ReorgEnd.hidden_iff htrace
  have hPf : Env.prot K Ω_f = Env.prot K Ω :=
    Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htrace)
  set P' := Ω_f.hidden.toFinset \ (P \ Env.prot K Ω_f)
  obtain ⟨hwff, hanonf, ⟨Γvf, hvalf⟩, -⟩ := tfacts Ω_f .refl
  have hPX' : ∀ a ∈ P', a ∈ Ω_f.hidden := fun a ha =>
    List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
  have hfrΞ' : ∀ a ∈ Ξ.frozen, a ∈ K.frozen ∨ a ∈ P' := by
    intro a ha
    refine (Env.hctx_frozen_sub_prot ha).imp_right fun h => ?_
    rw [← hPf] at h
    exact Finset.mem_sdiff.mpr ⟨Env.prot_subset_hidden K Ω_f h,
      fun h' => (Finset.mem_sdiff.mp h').2 h⟩
  have hhwf : Ω_f.hidden.toFinset ∩ K.lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have hm : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr ((hhf x).mp (List.mem_toFinset.mp h1)),
          killSet_lifetimes_subset Γ Alpha h2⟩
      rw [hhw.2.1] at hm
      exact Finset.notMem_empty x hm
  /- EST at the exit (stage 8; T1a of `reports/bc3-assess-tcur.md` §3.3): TC-K at the leaving
     borrows below a typed container, the second half of the TC-K obligation above (`hdeadf`'s
     dead views are its `Ξ.kill α = Ξ` instance: the dead clause of the endable evidence of the
     root, `Env.ReorgInvariant.deadView_hasType`, for anonymous and endable named roots; R1 for
     `HardCovered`/`NoHard` roots at the CallPtr `End {γ}`). -/
  have hKf : ∀ π ℓ α₀ α τ_p_0 τ_p w, EnvRead Ω_f π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Ω_f.VisiblePath π → Ω_f.BelowTypedContainer π ℓ α₀ α τ_p_0 τ_p w →
      α₀ ∈ Ω_f.hidden.toFinset \ (Ω_f.hidden.toFinset \ (P \ Env.prot K Ω_f)) →
      (¬ Ω_f.InsideFoldedHidingChain π α₀) →
      Env.EstClauses D Δ Ξ Ω_f π α₀ α τ_p w := by
    intro π ℓ' α₀' α' τ_p_0' τ_p' w' hr' hnv' hbelow' hleave' hex'
    obtain ⟨-, hanonf', ⟨Γvf, hvalf'⟩, hwfE, hclf, hadf⟩ := tfacts Ω_f .refl
    have hsrcf : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S
        Ω_f := by
      intro pos x v hS hm
      exact Env.SourceAt.checked hKΞ hsteps hsrc hS hm
    exact tck Ω_f Ω_f.hidden Γvf hsteps .refl hwfE hclf hhf hhf hanonf' hvalf' hadf hsrcf π ℓ' α₀'
      α' τ_p_0' τ_p' w' hr' hnv' hbelow' (.inl ⟨hleave', hex'⟩)
  have hcond' : α₀ ∈ Ω_f.hidden.toFinset \ P' ∨
      (Ω_f.OutsideCurFrame ⟨p, Q⟩ ∧ α₀ ∉ K.frozen ∪ Ω_f.hidden.toFinset) := by
    rcases hcond with h | h
    · obtain ⟨hx, hnp⟩ := Finset.mem_sdiff.mp h
      exact .inl (Finset.mem_sdiff.mpr ⟨hx, fun h' =>
        (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mpr ⟨hPα, hnp⟩)⟩)
    · exact .inr h
  have hleave : α₀ ∈ Ω_f.hidden.toFinset \ P' := hcond'.resolve_right fun ⟨_, hnf⟩ =>
    hnf (Finset.mem_union_right _ (List.mem_toFinset.mpr ((hhf α₀).mpr
      (List.mem_toFinset.mp (Env.prot_subset_hidden Γ Ω hPα)))))
  obtain ⟨h₁, h₂⟩ := Env.FrozenKillStepsKeepBelow.of_state_at (π_w := ⟨p, []⟩) hD hwff
    (hliveΞ hhf) hanonf (hXfr hhf) hPX' hfrΞ' hr hnv hcond'
    (Env.TypedContainerBelow.of_leaving_at (P₀ := P) (K := K) hKf hr hnv hleave hfold)
  rw [← hΞf]
  exact ⟨fun ha => h₁ (.inl ha), h₂⟩

/-- **`frozen_kill_steps` before the wrap, after `Reorg-EndLifetimes` and its closing drop**
    (the full form needs the post-phase wrap, `Env.postPhaseWrap`) (route B of
    `reports/bc3-assess-fks-phase.md` §3.3): kept along the runtime phase
    (`ReorgEnd.frozenKillSteps`), transported by the closing End
    (`Env.ReorgInvariant.frozenKillSteps_endLifetimes`) and by the drop of the hidden shared
    loans at `∅` (`Env.FrozenKillStepsV1.dropDeadHidden`). -/
theorem Env.FrozenKillStepsPreWrap.reorgEnd_exit {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) (Alpha.filter (· ∉ Ω.hidden)) S Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  (hinvf.frozenKillStepsPreWrap_endLifetimes
    (ReorgEnd.frozenKillSteps hinv hinvf.group hbatch hsteps hinvf hsrc
      (ReorgEnd.tckResidual_of_trace hinv hbatch hsteps hinvf hSl hG19 S hS hSE)) hend).dropDeadHidden

/-- **(O) after `Reorg-EndLifetimes` and the closing drop** (the v2 twin of
    `Env.FrozenKillStepsV1.reorgEnd_exit`), modulo the typed-container fact. -/
theorem Env.OuterCurKillSteps.reorgEnd_exit {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hmove : Env.OuterViewMovingKept D Δ (Γ.kill Alpha) (Env.hctx (Γ.kill Alpha) Ω)
      Ω.hidden) :
    Env.OuterCurKillSteps D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  (hinvf.outerCurKillSteps_endLifetimes
    (ReorgEnd.outerCurKillSteps hinv hinvf.group (fun c hc =>
      hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq ((ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans
        hsteps.toReorgEnd)).symm ▸ hc)) hbatch hsteps hmove) hend).dropDeadHidden

/-- **The outer frames at the exit of `Reorg-EndLifetimes`, in `Γ^Ω`** (phase carry, Lean-only):
    `outer_frozen` and `outer_pinned` in `kill(Γ, Α)` after the closing End. The outer values are
    carried against the fixed set `F = Γ.frozen ∪ (prot(Γ, Ω) ∩ frz(Γ, Ω))` of the phase start:
    at the entry, `outer_frozen` (in `Γ^Ω`), `hidden_wf` (no hidden lifetime in a BC view) and
    `hidden_pinned` (a hidden initial lifetime is protected) put every outer lifetime in `F`;
    every lifetime of `F` is live in the phase context (frozen ones by `no_outlive_frozen`, the
    others hidden), so the steps and the End keep them (`Env.OuterFramesFrozen.reorgEnd_exit` at
    `Env.frozenCtx F`, `Env.OuterFramesFrozen.endLifetimes_mono`). At the exit, `F` lies in the
    frozen lifetimes of `kill(Γ, Α)^Ω'` (`frz` is reached from frozen, hence live, anchors, which
    the steps and the End keep), and its hidden lifetimes are protected in `kill(Γ, Α)`
    (`Env.prot_frz_subset`: the frozen lifetimes of `Γ` are live in `kill(Γ, Α)`). -/
theorem Env.SimInvariant.outerFrozenPinned_exit {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ξ : BC.LftCtx} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd D Δ Ξ Ω Ω_f)
    (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hΞ : ∀ a, a ∈ (Γ.kill Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a := by
      first
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 h) :
    Env.OuterFrozen (Γ.endLifetimes Alpha) Ω' ∧ Env.OuterPinned (Γ.endLifetimes Alpha) Ω' := by
  classical
  set K := Γ.kill Alpha
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hpin : Env.HiddenPinned Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenPinned
  have hOF : Env.OuterFrozen Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.core.outerFrozen
  have hcc : Ω.ClosedCycles := by simpa only [Env.consAnonList_nil] using hinv.closedCycles
  set F := Γ.frozen ∪ (Env.prot Γ Ω ∩ Env.frz Γ Ω)
  have h0 : Env.OuterFramesFrozen (Env.frozenCtx F) Ω := by
    intro x v hm a ha
    have hbind := Env.mem_bindings_of_mem_outFrames hm
    rcases Finset.mem_union.mp (hOF x v hm ha) with hf | hf
    · exact Finset.mem_union_left _ hf
    · have hah : a ∈ Ω.hidden.toFinset := Env.frz_subset_hidden Γ Ω hf
      rcases Finset.mem_union.mp ha with ha | ha
      · have hm' := Finset.mem_inter.mpr ⟨hah, ha⟩
        rw [hhw.2.2.1 x v hbind] at hm'
        exact absurd hm' (Finset.notMem_empty a)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hpin x v hbind (Finset.mem_inter.mpr ⟨hah, ha⟩), hf⟩)
  have hFlive : ∀ a ∈ F, BC.LftLive Ξ a := fun a ha => by
    rcases Finset.mem_union.mp ha with h | h
    · exact hΞ a (.inl (hgroup.frozen_live h))
    · exact hΞ a (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω (Finset.mem_inter.mp h).2)))
  have hFf := Env.OuterFramesFrozen.reorgEnd_exit (Γ := Env.frozenCtx F) (Alpha := ∅)
    (Env.frozenCtx_noOutlive F) h0 hcc hsteps (fun a ha => hFlive a (Env.frozenCtx_killSet_live ha))
  have hF' : Env.OuterFramesFrozen (Env.frozenCtx F) Ω' := hFf.endLifetimes_mono subset_rfl hnone hend
  have hanc := ReorgEnd.anchors_iff hsteps
  have hKfr : K.frozen = Γ.frozen := hgroup.killSet_frozen
  have hfrz : Env.frz Γ Ω ⊆ Env.frz K Ω' := by
    intro y hy
    have hy' : y ∈ Ω_f.reach Γ.frozen :=
      Env.reach_mono_of_anchors subset_rfl (fun p hp => (hanc p).mpr hp) hy
    obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hy'
    show y ∈ Ω'.reach K.frozen
    rw [hKfr]
    exact Env.mem_reach.mpr ⟨ζ, hζ, hend.transGen ht (Finset.mem_union_left _ (hgroup.frozen_live hζ))⟩
  have hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a =>
    (hend.mem_hidden a).trans (ReorgEnd.hidden_iff hsteps a)
  refine ⟨fun x v hm a ha => ?_, fun x v hm a ha => ?_⟩
  · have haF := hF' x v hm ha
    show a ∈ K.frozen ∪ Env.frz K Ω'
    rcases Finset.mem_union.mp haF with h | h
    · exact Finset.mem_union_left _ (hKfr ▸ h)
    · exact Finset.mem_union_right _ (hfrz (Finset.mem_inter.mp h).2)
  · obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
    have hahΩ : a ∈ Ω.hidden := (hhid a).mp (List.mem_toFinset.mp hah)
    rcases Finset.mem_union.mp (hF' x v hm (Finset.mem_union_right _ hai)) with h | h
    · exact absurd (Γ.frozenLive h) (hhw.not_live a hahΩ)
    · obtain ⟨hp, hf⟩ := Finset.mem_inter.mp h
      have h₁ : a ∈ Env.prot K Ω :=
        Env.prot_frz_subset (fun b hb => hgroup.frozen_live hb) a hp hf
      have h₂ : a ∈ Env.prot K Ω_f := by
        rw [Env.prot_congr_perm rfl hanc]
        exact h₁
      exact Env.prot_subset_of_prot hend.prot_subset h₂

/-! ### Gate-generic O1 (round 53, exported; `reports/bc3-inv-mbkeep.md` §1.3)

`Env.ClassKillForms` is generic over the subject class; the outer-gate class
`Env.OuterGateClass G` (an outer-frame member with a view `a` and a gate `G α₀ a`) is O1's shape
for any gate (G₁ of O1, G₂ of P2-K). Exported for the use sites (`mbKeepProt`, `mbKeepContainer`):
`ReorgEnd.p2kForms_run`. -/

/-- Proof-only (round 53): **the outer-gate class of a gate `G`**. -/
def Env.OuterGateClass (G : Lifetime → Lifetime → Prop) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun Ω π α₀ α => Ω.OutsideCurFrame π ∧ ∃ a, α = some a ∧ G α₀ a

/-- The outer-gate class is stable backwards along a write. -/
theorem Env.OuterGateClass.of_envWrite {G : Lifetime → Lifetime → Prop} {s t : Env} {π : Path}
    {nv : Value} (hw : EnvWrite s π nv t) :
    ∀ ρ a o, Env.OuterGateClass G t ρ a o → Env.OuterGateClass G s ρ a o := by
  rintro ρ a o ⟨hout, hg⟩
  refine ⟨?_, hg⟩
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [Env.curFrame_bindings_length_update] at hout

/-- **Route K's class in the current frame is its hidden-unprotected part** (m45): the class's
    other disjunct is outer at the phase start. -/
theorem ReorgEnd.KSClass.curFrame_hid_m45 {Γ : BC.LftCtx} {Ω₀ x : Env} {ρ : Path} {α₀ : Lifetime}
    {α : Option Lifetime} (h : ReorgEnd.KSClass Γ Ω₀ x ρ α₀ α) (hin : ¬ Ω₀.OutsideCurFrame ρ) :
    ReorgEnd.KSHidM17 Γ Ω₀ α₀ :=
  h.1.resolve_right fun h' => hin h'.1

/-- **The give-back rows' current-frame slice for the outer classes** (m45): at a give-back from
    `s` to `t` writing at a place `π_w` in the current frame of `t`, no landed member below `π_w` is
    in an outer class of the shared moving rest — OUT-A's (`ReorgEnd.KSClassA`), O1's
    (`ReorgEnd.KSClassO1M35`), M5's (`ReorgEnd.KSClassM41`) or a gate class read at `t`
    (`Env.OuterGateClass`, G₂) — and a member of Route K's class (`ReorgEnd.KSClass`) is in its
    hidden-unprotected part (`ReorgEnd.KSHidM17`). -/
theorem ReorgEnd.KSReach.curFrameClasses_m45 {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω s t : Env} (hR : ReorgEnd.KSReach D Δ Γ Alpha Ω s)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length) {π_w : Path}
    (hin : ¬ t.OutsideCurFrame π_w) (S : PathElems) (α₀ : Lifetime) (α : Option Lifetime) :
    ¬ ReorgEnd.KSClassA Γ Ω t (π_w ++ S) α₀ α ∧ ¬ ReorgEnd.KSClassO1M35 Γ Ω (π_w ++ S) α₀ α ∧
      ¬ ReorgEnd.KSClassM41 Ω (π_w ++ S) α₀ α ∧
      (∀ G, ¬ Env.OuterGateClass G t (π_w ++ S) α₀ α) ∧
      (ReorgEnd.KSClass Γ Ω t (π_w ++ S) α₀ α → ReorgEnd.KSHidM17 Γ Ω α₀) := by
  obtain ⟨hΩ, ht⟩ := hR.curFrame_m45 hlen hin S
  exact ⟨fun h => hΩ h.1, fun h => hΩ h.1, fun h => hΩ h.1, fun _ h => ht h.1,
    fun h => h.curFrame_hid_m45 hΩ⟩

/-- The outer-gate class is stable backwards along a step of the phase. -/
theorem Env.OuterGateClass.of_step {Δ : TyVarCtx} {Ξ : BC.LftCtx} {G : Lifetime → Lifetime → Prop}
    {s t : Env} (h : DirectReorgEnd D Δ Ξ s t) :
    ∀ ρ a o, Env.OuterGateClass G t ρ a o → Env.OuterGateClass G s ρ a o := by
  rintro ρ a o ⟨hout, hg⟩
  refine ⟨?_, hg⟩
  have hsb := Env.ShapeBack.of_directReorgEnd h
  unfold Env.OutsideCurFrame at hout ⊢
  rw [← hsb.2]
  exact hout

/-- The outer-gate class has no member at view `∅`: MutableBorrow-Keep's closure is vacuous. -/
theorem Env.OuterGateClass.keep {G : Lifetime → Lifetime → Prop} {s t : Env} {ρ : Path}
    {α₀ : Lifetime} {α : Option Lifetime} (h : Env.OuterGateClass G t ρ α₀ none) :
    Env.OuterGateClass G s ρ α₀ α := by
  obtain ⟨-, a, ha, -⟩ := h
  cases ha

/-- Proof-only (round 53): **P2-K's gate G₂ at the phase start** (`Env.FksViewKillProt`; constant
    along the phase). Gate-free since round m278B (P2-K-W; m274I's `Env.G2WGate_m274I`): no
    protection component. -/
def Env.G2Gate (Γ : BC.LftCtx) (Ω₀ : Env) (α₀ a : Lifetime) : Prop :=
  α₀ ∈ Ω₀.hidden.toFinset ∧ a ∉ Ω₀.hidden.toFinset ∧ a ∉ Γ.frozen

/-- **P2-K at the phase entry, as class kill-forms** (the twin of
    `Env.FrozenKillStepsV2.outerViewEntry`): lifted into the phase context. -/
theorem Env.FksViewKillProt.classEntry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (h : Env.FksViewKillProt D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) Ω := by
  classical
  rintro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ⟨hout, a, rfl, g₁, g₃, g₄⟩
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hk := h π_b ℓ α₀ a τ_p_0 τ_p w hr (hnv.resolve_right id) hout g₁ g₃ g₄
  unfold HasType at hk ⊢
  exact hk.mono (hle.kill (some a))

/-- **Exported (round 53): P2-K's kill-steps at the view along the End phase** (O1-G₂,
    `reports/bc3-inv-mbkeep.md` §1.3): at every state `s` of the phase's checked run, every
    non-visible outer mutable borrow with a view `a` whose gate G₂ held at the phase start has
    its kill-step at `a` in the phase context — given the moving steps' landed forms for the class
    (`hmove`, the shared residue with O1). -/
theorem ReorgEnd.p2kForms_run {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hmove : Env.ClassKillFormsMoving D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) (fun _ => True)) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hp2 : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := (hp2.classEntry (Alpha := Alpha) hhw hup_live).shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb
    fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw)
  exact Env.ClassKillFormsH.trace (fun h => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_step h))
    (fun _ _ _ _ _ _ _ _ _ _ _ hc => Env.OuterGateClass.keep hc) hmove hsteps (fun _ => trivial) hb


/-- **`ReorgEnd.p2kForms_run` with the reachable landed forms** (m6): the moving steps' landed
    forms for P2-K's class G₂ asked only at the run's step sources, which are reached
    (`ReorgEnd.KSReach`, from `ReorgEnd.orc_run`) and carry a phase witness (`Env.PhaseSrcM6`),
    instead of at every state (`fun _ => True`). -/
theorem ReorgEnd.p2kForms_run_m6 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hmove : Env.ClassKillFormsMoving D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hp2 : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := (hp2.classEntry (Alpha := Alpha) hhw hup_live).shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb
    fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw)
  exact Env.ClassKillFormsH.trace_m6 (fun h => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_step h))
    (fun _ _ _ _ _ _ _ _ _ _ _ hc => Env.OuterGateClass.keep hc) hmove hsteps
    (fun h => ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h) hb

/-- **`ReorgEnd.p2kForms_run_m6` from the rest, with the run's state facts** (m21): the rest for
    P2-K's class G₂ asked with the facts at the step source and target, and off the target's
    positions reached by forgettability (`Env.ClassKillFormsMoving.of_rest_m21`,
    `Env.ClassKillFormsH.trace_m21`). m223A: the run states also carry `outer_frozen` in the
    phase start's context (`ReorgEnd.Checked.outerFramesFrozen_m223A`, m212's `hOF`). -/
theorem ReorgEnd.p2kFormsRest_run_m21 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (Env.OuterGateClass (Env.G2Gate Γ Ω))
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧ Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Env.OuterGateClass (Env.G2Gate Γ Ω)) s := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hp2 : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hb := (hp2.classEntry (Alpha := Alpha) hhw hup_live).shrEnvEnd hbatch hwf.toWellFormed.variantsWf hsb
    fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw)
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1.1, h.1.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx hfr hr)
    (fun hw => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_envWrite hw)) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun h => Env.ClassBackM231.of_ungated (Env.OuterGateClass.of_step h))
    (fun _ _ _ _ _ _ _ _ _ _ _ hc => Env.OuterGateClass.keep hc) hmv hsteps
    (fun h => ⟨ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h,
      ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch h⟩) hF hb

end BorrowCheck.LLBCA

end
