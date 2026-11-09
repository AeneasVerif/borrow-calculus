module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DropHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TCur
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.OuterExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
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

variable {D : BC.DeclCtx}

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
    {τ : BC.Value} {ρ : Option Lifetime} {α₀ : Lifetime}
    (h : HasType D Δ (Ξ.kill ρ) Α w τ) (hle : BC.LftLe Ξ ρ (some α₀)) :
    HasType D Δ (Ξ.kill (some α₀)) Α w τ := by
  unfold HasType at h ⊢
  exact h.mono (BC.Ctx.Le.kill_le hle)

/-- **Kill-steps from forgettability** (the `forgettable` kind of `HidingEvidence`, G-frame,
    `reports/bc3-gframe.md` §1.3): a mutable borrow reached along forgettability steps from a
    forgettable well-formed content satisfies both forms of `frozen_kill_steps` that its current
    lifetime calls for: the killed form, and the live form when it is dead. -/
theorem Forgettable.killSteps {Δ : TyVarCtx} {Ξ : BC.LftCtx} (hD : D.WellFormed)
    {Α Α' : BC.LftSet} {inside a : Bool} {c w : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    (hf : Forgettable D Δ Ξ Α inside c) (hwf : c.WellFormed D Δ Ξ Α' a)
    (hlive : ∀ η ∈ c.hidden, η ∈ Ξ.live) (hP : c.ForgetAlong P)
    (hr : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (Ξ.kill (some α₀)) ∅ w τ_p ∧ (α = none → HasType D Δ Ξ ∅ w τ_p) := by
  have hk : HasType D Δ (Ξ.kill α) ∅ w τ_p :=
    Forgettable.forgetAlong_mutBorrow hD hf hwf hlive hP hr
  obtain ⟨Α'', hw⟩ := hwf.read hr hD
  refine ⟨HasType.kill_le hk hw.1, fun hα => ?_⟩
  subst hα
  exact hk

/-- **Kill-step of a forgettable reserved borrow view** (`reports/bc3-assess-res-fks.md` §2.2 (a)):
    the BC view `mutb(β^?, τ_f, latest)` that LLBCα forgettability records for a reserved
    borrow gives its kill-step at any `β₀` above `β^?`, and the forgettability of `latest`. -/
theorem BC.Forgettable.resKillStep {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {inside : Bool} {β : Option Lifetime} {β₀ : Lifetime} {τ_f τ_l : BC.Value}
    (hD : D.WellFormed) (hw : (BC.Value.mutBorrow β τ_f τ_l).WellFormed D Δ)
    (hf : BC.Forgettable D Δ Γ Α inside (.mutBorrow β τ_f τ_l))
    (hle : BC.LftLe Γ β (some β₀)) :
    BC.Subtype D Δ (Γ.kill (some β₀)) ∅ τ_l τ_f ∧
      BC.Forgettable D Δ Γ (BC.LftSet.filterLe Γ β Α) true τ_l := by
  obtain ⟨hsub, hfl⟩ := BC.Forgettable.mutBorrow_inv hD hw hf
  exact ⟨hsub.mono (BC.Ctx.Le.kill_le hle), hfl⟩

/-- The BC view of a reserved borrow's forgettability is well formed. -/
theorem resBorrowView_wellFormed {Δ : BC.TyVarCtx} {β : Option Lifetime}
    {τ_f τ_p : BC.Value} {τs : List BC.Value}
    (hc : BC.Compat D (latestFuture τ_p τs) τ_f) (hf : τ_f.WellFormed D Δ)
    (hp : τ_p.WellFormed D Δ) (hs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (BC.Value.mutBorrow β τ_f (latestFuture τ_p τs)).WellFormed D Δ := by
  refine BC.Value.WellFormed.mutBorrow_iff.mpr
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
    {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlong P →
    Read v P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    BC.Subtype D Δ.toBC (Γ.kill (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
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
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlong P →
    Read v P (.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) →
    BC.Subtype D Δ.toBC (Γ.kill (some β₀)) ∅ (latestFuture τ_p τs) τ_f ∧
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
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset →
    (α = none ∨ ¬ Ω.InsideFoldedHidingChain π_b α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding π_b α₀ → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).kill (some α₀)) ∅ w τ_p)

theorem Env.FrozenKillSteps.outer {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillSteps D Δ Γ Ω) : Env.OuterKillSteps D Δ Γ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv ho hn hf =>
    h π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, .inr ⟨ho, hn⟩, hf⟩

/-- **Entry of the phase** (`reports/bc3-assess-fks-phase.md` §1.1): the outer part of
    `frozen_kill_steps(Γ)` gives that of `frozen_kill_steps(kill(Γ, Α))`, by kill monotonicity;
    the frozen lifetimes survive the kill (`no_outlive_frozen`). -/
theorem Env.OuterKillSteps.killSet {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hgroup : BC.NoOutliveFrozen Γ Alpha) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (h : Env.OuterKillSteps D Δ Γ Ω) : Env.OuterKillSteps D Δ (Γ.killSet Alpha) Ω := by
  classical
  have hle := Env.hctx_le_mono (Ω := Ω) (BC.Ctx.Le.killSet_self Γ Alpha) hX
    (fun x hx hl => hX x hx (Finset.mem_filter.mp hl).1)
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
    (houter : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ w τ_p) :
    Env.FrozenKillStepsKeep D Δ (Γ.killSet Alpha) (Env.hctx (Γ.killSet Alpha) Ω)
      (Env.prot Γ Ω) (fun α₀ => insert α₀ (Env.chain Ω α₀)) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hfks : Env.FrozenKillSteps D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.frozenKillSteps.1
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.killSet Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold⟩
  rw [hgroup.killSet_frozen] at hcond
  set Ξ := Env.hctx (Γ.killSet Alpha) Ω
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
        | mem hn => exact (hn ((Env.hctx_live_mem_iff _ _ _).2
            (.inr (List.mem_toFinset.mp (Env.chain_subset_hidden Ω α₀ hx))))).elim
      · exact absurd h hP
    · exact houter π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout
        (fun h => hfr (Finset.mem_union_left _ h))
        (fun h => hfr (Finset.mem_union_right _ (List.mem_toFinset.mpr h))) hd hl
  by_cases hk : BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀
  · by_cases hα : α = none
    · subst hα
      obtain ⟨h₁, -⟩ := hfks π_b ℓ α₀ none τ_p_0 τ_p w ⟨hr, hnv, hcond, .inl rfl⟩
      exact ⟨fun _ => (h₁ (.inl rfl)).mono hle, fun h => absurd rfl h⟩
    · have hlive := hkeep hk.1 hk.2 hα
      refine ⟨fun _ => hlive, fun _ => ?_⟩
      unfold HasType at hlive ⊢
      exact hlive.mono (BC.Ctx.Le.kill_self _ _)
  · have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
      rcases hfold with h | h | h
      · exact .inl h
      · refine .inr fun hi => h ?_
        obtain ⟨η, hη, hi'⟩ := hi.exists_hiding
        exact ⟨η, Finset.mem_insert.mpr hη, hi'⟩
      · exact absurd h hk
    obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, hfold₀⟩
    refine ⟨fun ha => ?_, fun ha => (h₂ ha).mono (hle.kill _)⟩
    rcases ha with ha | ha | ha
    · exact (h₁ (.inl ha)).mono hle
    · exact (h₁ (.inr ha)).mono hle
    · exact absurd ha hk

/-! ### T-cur outside the current frame (`reports/bc3-r15w1-fksexit.md` Milestone 4) -/

/-- Killing a lifetime dead in a weaker context stays below it. -/
theorem BC.Ctx.Le.kill_of_dead {Γ₀ Ξ : BC.LftCtx} (h : BC.Ctx.Le Γ₀ Ξ) {a : Option Lifetime}
    (hd : BC.LftDead Ξ a) : BC.Ctx.Le (Γ₀.kill a) Ξ :=
  (h.kill a).trans (BC.Ctx.Le.kill_dead hd)

/-- The nodes whose content is reached neither by BC nor by forgettability nor through a
    forgettable well-formedness clause: the typed containers (PMB, CMB, ARL, ARB) and the folded or
    anchored ADT values. -/
def Value.IsTypedContainer : Value → Prop
  | .pinnedMutBorrow .. | .cyclicMutBorrow .. | .activatedResLoan ..
  | .activatedResBorrow .. => True
  | .adt _ _ cons _ _ _ _ ζ _ => cons = false ∨ ζ.isSome
  | _ => False

/-- A read either follows forgettability steps, or enters a child that forgettability skips. -/
theorem Read.forgetAlong_cover : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.ForgetAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some c ∧
      y.forgetChildAt e = none ∧ Read c R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_forgetChildAt hf).symm.trans hc)
          rcases Read.forgetAlong_cover hcx with h' | ⟨Q, e', R, y, d, hP, hQ, hy, hyf, hR⟩
          · exact .inl ⟨c', hf, h'⟩
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy,
              hyf, hR⟩

/-- An ADT value with a fold anchor. -/
def Value.IsAnchored : Value → Prop
  | .adt _ _ _ _ _ _ _ ζ _ => ζ.isSome
  | _ => False

/-- `Read.visibleAlong_cover`, recording that the prefix is visible. -/
theorem Read.visibleAlong_cover' : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.VisibleAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ v.VisibleAlong Q ∧ Read v Q y ∧
      y.childAt e = some c ∧ y.visibleChildAt e = none ∧ Read c R x
  | [], v, _, _ => .inl (Value.visibleAlong_nil v)
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.visibleChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, Value.visibleAlong_nil v, .base rfl rfl, hc, hf,
          hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hf).symm.trans hc)
          rcases Read.visibleAlong_cover' hcx with h' | ⟨Q, e', R, y, d, hP, hQv, hQ, hy, hyf, hR⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hf, h'⟩)
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Value.visibleAlong_cons.mpr ⟨c', hf, hQv⟩,
              Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy, hyf, hR⟩

/-- A read either is visible, or enters a child that `toBC` does not convert. -/
theorem Read.visibleAlong_cover : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.VisibleAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some c ∧
      y.visibleChildAt e = none ∧ Read c R x
  | [], v, _, _ => .inl (Value.visibleAlong_nil v)
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.visibleChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_visibleChildAt hf).symm.trans hc)
          rcases Read.visibleAlong_cover hcx with h' | ⟨Q, e', R, y, d, hP, hQ, hy, hyf, hR⟩
          · exact .inl (Value.visibleAlong_cons.mpr ⟨c', hf, h'⟩)
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy,
              hyf, hR⟩

theorem Value.forgetBlocked_cases {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hf : y.forgetChildAt e = none) : (∃ name, y = .var name c) ∨ y.IsTypedContainer := by
  cases y with
  | var name v =>
      cases e <;> simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      right
      cases ζ with
      | none =>
          cases e <;> simp_all [Value.childAt, Value.forgetChildAt]
      | some z => exact .inr rfl
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => exact .inr trivial
  | bot o τ =>
      cases o <;> cases e <;> simp_all [Value.childAt, Value.forgetChildAt]
  | _ => cases e <;> simp_all [Value.childAt, Value.forgetChildAt]

theorem Value.visibleBlocked_cases {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) :
    (∃ name, y = .var name c) ∨ y.IsTypedContainer ∨
      (∃ α₀ α τ_f τs, y = .virtualMutLoan α₀ α c τ_f τs) ∨
      (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, y = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs, y = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
      (∃ τ, y = .bot (some c) τ) := by
  cases y with
  | var name v =>
      cases e <;> simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | false => exact .inr (.inl (.inl rfl))
      | true => cases e <;> simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow =>
      exact .inr (.inl trivial)
  | virtualMutLoan α₀ α v τ_f τs =>
      cases e <;> simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inl ⟨_, _, _, _, rfl⟩))
  | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
      cases res with
      | true => cases e <;> simp_all [Value.childAt, Value.visibleChildAt]
      | false =>
          cases e <;> simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v =>
      cases e <;> simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩))))
  | bot o τ =>
      cases o with
      | none => cases e <;> simp [Value.childAt] at hc
      | some v =>
          cases e <;> simp [Value.childAt] at hc
          subst hc
          exact .inr (.inr (.inr (.inr (.inr ⟨_, rfl⟩))))
  | _ => cases e <;> simp_all [Value.childAt, Value.visibleChildAt]

/-- The children forgettability does not reach, in detail. -/
theorem Value.forgetBlocked_cases' {y c : Value} {e : PathElem} (hc : y.childAt e = some c)
    (hf : y.forgetChildAt e = none) :
    (∃ name, y = .var name c) ∨
      (∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ) ∨
      (∃ ℓ α₀ β_c τ_p_0 τ_p τ_c, y = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c ∧ e = .deref) ∨
      (∃ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c,
        y = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c ∧ e = .cycle) := by
  cases y with
  | var name v =>
      cases e <;> simp [Value.childAt] at hc
      exact .inl ⟨name, by rw [hc]⟩
  | adt T n cons αs τs vs ηs ζ φ =>
      cases ζ with
      | none => cases e <;> simp_all [Value.childAt, Value.forgetChildAt]
      | some z => exact .inr (.inl ⟨T, n, cons, αs, τs, vs, ηs, z, φ, rfl⟩)
  | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v =>
      cases e <;> simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inl ⟨ℓ, α₀, β_c, τ_p_0, τ_p, τ_c, rfl, rfl⟩))
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e <;> simp [Value.childAt] at hc
      subst hc
      exact .inr (.inr (.inr ⟨ℓ, Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, rfl, rfl⟩))
  | bot o τ =>
      cases o <;> cases e <;> simp_all [Value.childAt, Value.forgetChildAt]
  | _ => cases e <;> simp_all [Value.childAt, Value.forgetChildAt]

/-- `Read.forgetAlong_cover`, recording that the prefix follows forgettability steps. -/
theorem Read.forgetAlong_cover' : ∀ {P : PathElems} {v x : Value}, Read v P x →
    v.ForgetAlong P ∨ ∃ Q e R y c, P = Q ++ e :: R ∧ v.ForgetAlong Q ∧ Read v Q y ∧
      y.childAt e = some c ∧ y.forgetChildAt e = none ∧ Read c R x
  | [], _, _, _ => .inl trivial
  | e :: P, v, x, h => by
      obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp h
      cases hf : v.forgetChildAt e with
      | none => exact .inr ⟨[], e, P, v, c, rfl, trivial, .base rfl rfl, hc, hf, hcx⟩
      | some c' =>
          obtain rfl : c' = c :=
            Option.some.inj ((Value.childAt_of_forgetChildAt hf).symm.trans hc)
          rcases Read.forgetAlong_cover' hcx with h' | ⟨Q, e', R, y, d, hP, hFQ, hQ, hy, hyf, hR⟩
          · exact .inl ⟨c', hf, h'⟩
          · exact .inr ⟨e :: Q, e', R, y, d, by simp [hP], ⟨c', hf, hFQ⟩,
              Read.cons_iff.mpr ⟨c', hc, hQ⟩, hy, hyf, hR⟩

/-- Forgettability reaches every position along forgettability steps. -/
theorem Forgettable.forgetAlong_read {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed) :
    ∀ {Q : PathElems} {c y : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside c → c.WellFormed D Δ K Α' a → (∀ η ∈ c.hidden, η ∈ K.live) →
    c.ForgetAlong Q → Read c Q y → ∃ Α'' inside', Forgettable D Δ K Α'' inside' y
  | [], c, y, Α, _, inside, _, hf, _, _, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Α, inside, hf⟩
  | e :: Q, c, y, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨d, hd, hdQ⟩ := hP
      have hch := Value.childAt_of_forgetChildAt hd
      obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd'
      cases hd'
      have hr1 : Read c [e] d := Read.cons_iff.mpr ⟨d, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfd⟩ := hf.forgetChild hd hwf hlive
      exact Forgettable.forgetAlong_read hD hfd (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hdQ hrd

theorem Forgettable.pinnedMutBorrow_bc {Δ : TyVarCtx} {K : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Value} {v : Value}
    (h : Forgettable D Δ K Α inside (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v)) :
    BC.Forgettable D Δ.toBC K ∅ true τ_c := by
  generalize hy : Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v = y at h
  cases h with
  | pinnedMutBorrow ht _ hbc =>
      rw [← hy] at ht
      cases ht
      exact hbc.change_alpha_inside
  | _ => subst_vars; simp_all

theorem Forgettable.cyclicMutBorrow_bc {Δ : TyVarCtx} {K : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v : Value}
    (h : Forgettable D Δ K Α inside (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) :
    BC.Forgettable D Δ.toBC K ∅ true τ_c := by
  generalize hy : Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v = y at h
  cases h with
  | cyclicMutBorrow ht _ hbc =>
      rw [← hy] at ht
      cases ht
      exact hbc.change_alpha_inside
  | _ => subst_vars; simp_all

/-- **Kill-steps through pinned and cyclic mutable borrow contents** (`reports/bc3-gframe.md`
    §1.3 step 3): from a forgettable context, a mutable borrow has its kill-step at its current
    lifetime, the contents of the pinned and cyclic mutable borrows on the way being forgettable
    — their stored view `τ_c` is (Forgettable-PinnedMutableBorrow, -CyclicMutableBorrow), the
    content is below it (local WF), hence forgettable (Forgettable-Subtype,
    `Forgettable.of_toBC_inside`) — unless it lies below a var payload or an anchored ADT value. -/
theorem Forgettable.killStep_or_blocked {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {Γv : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} :
    ∀ {R : PathElems} {c : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ K Α inside c → c.WellFormed D Δ K Α' a →
    (∀ η ∈ c.hidden, η ∈ K.live) → c.AllValidLifetimes Γv →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    HasType D Δ (K.kill α) ∅ w τ_p ∨
      ∃ (Q : PathElems) (e : PathElem) (R' : PathElems) (y d : Value),
        R = Q ++ e :: R' ∧ Read c Q y ∧ y.childAt e = some d ∧
        Read d R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨
          ∃ T n cons αs τs υs ηs z φ, y = .adt T n cons αs τs υs ηs (some z) φ)
  | R, c, Α, Α', inside, a, hf, hwf, hlive, hval, hR => by
      rcases Read.forgetAlong_cover' hR with hFA | ⟨Q, e, R', y, d, rfl, hFQ, hy, hyd, hyf, hdR⟩
      · exact .inl (Forgettable.forgetAlong_mutBorrow hD hf hwf hlive hFA hR)
      obtain ⟨Α₁, inside₁, hfy⟩ := hf.forgetAlong_read hD hwf hlive hFQ hy
      have hwfy := hwf.read_at hy
      have hlivey : ∀ η ∈ y.hidden, η ∈ K.live := fun η hη => hlive η (hy.hidden_subset η hη)
      have hvaly := hval.read hy
      /- Through the content `d` of a pinned or cyclic mutable borrow, typed at a forgettable
         stored view. -/
      have hthrough : ∀ {τ_c : BC.Value} {Α_d : BC.LftSet},
          BC.Forgettable D Δ.toBC K ∅ true τ_c → HasType D Δ K ∅ d τ_c →
          d.WellFormed D Δ K Α_d true → d.AllValidLifetimes Γv →
          (∀ η ∈ d.hidden, η ∈ K.live) → (e = .deref ∨ e = .cycle) →
          HasType D Δ (K.kill α) ∅ w τ_p ∨
            ∃ (Q₁ : PathElems) (e₁ : PathElem) (R₁ : PathElems) (y₁ d₁ : Value),
              Q ++ e :: R' = Q₁ ++ e₁ :: R₁ ∧ Read c Q₁ y₁ ∧ y₁.childAt e₁ = some d₁ ∧
              Read d₁ R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
              ((∃ name, y₁ = .var name d₁) ∨
                ∃ T n cons αs τs υs ηs z φ, y₁ = .adt T n cons αs τs υs ηs (some z) φ) := by
        intro τ_c Α_d hfτ hty hwfd hvald hlived _
        have hfd : Forgettable D Δ K ∅ true d :=
          Forgettable.of_toBC_inside hD hwfd hvald rfl (.subtype hty hfτ)
        rcases Forgettable.killStep_or_blocked hD hfd hwfd hlived hvald hdR
          with hk | ⟨Q₂, e₂, R₂, y₂, d₂, rfl, hQ₂, hy₂, hR₂, hb⟩
        · exact .inl hk
        · refine .inr ⟨Q ++ e :: Q₂, e₂, R₂, y₂, d₂, by simp, ?_, hy₂, hR₂, hb⟩
          exact hy.append (Read.cons_iff.mpr ⟨d, hyd, hQ₂⟩)
      rcases Value.forgetBlocked_cases' hyd hyf with ⟨name, rfl⟩ |
          ⟨T, n', cons, αs, τs, υs, ηs, z, φ, rfl⟩ |
          ⟨ℓ', α₀', β_c, τ_p_0', τ_p', τ_c, rfl, rfl⟩ | ⟨ℓ', Α_c, β, τ_p_0', τ_p', τ_c_0, τ_c, rfl, rfl⟩
      · exact .inr ⟨Q, e, R', _, d, rfl, hy, hyd, hdR, .inl ⟨name, rfl⟩⟩
      · exact .inr ⟨Q, e, R', _, d, rfl, hy, hyd, hdR,
          .inr ⟨T, n', cons, αs, τs, υs, ηs, z, φ, rfl⟩⟩
      · obtain ⟨-, -, hty, hwfd, -, -⟩ := hwfy
        have hrd : Read (.pinnedMutBorrow ℓ' α₀' β_c τ_p_0' τ_p' τ_c d) [.deref] d :=
          Read.cons_iff.mpr ⟨d, rfl, .base rfl rfl⟩
        exact hthrough hfy.pinnedMutBorrow_bc hty hwfd (hvaly.read hrd)
          (fun η hη => hlivey η (hrd.hidden_subset η hη)) (.inl rfl)
      · obtain ⟨-, -, hty, hwfd, -⟩ := hwfy
        have hrd : Read (.cyclicMutBorrow ℓ' Α_c β τ_p_0' τ_p' τ_c_0 τ_c d) [.cycle] d :=
          Read.cons_iff.mpr ⟨d, rfl, .base rfl rfl⟩
        exact hthrough hfy.cyclicMutBorrow_bc hty hwfd (hvaly.read hrd)
          (fun η hη => hlivey η (hrd.hidden_subset η hη)) (.inr rfl)
termination_by R => R.length
decreasing_by all_goals (subst_vars; simp only [List.length_append, List.length_cons]; omega)

/-- **The kill-step of a tracked borrow at its current lifetime, from the state**
    (`reports/bc3-gframe.md` §1.3): a mutable borrow at a position BC does not see lies in a
    forgettable context — an anonymous binding (`Env.AnonDroppable`), or the content of a `⊥`, of
    a reserved loan that is not reserved, of a cyclic reserved loan or of a virtual loan (local
    WF) — which gives its kill-step at its current lifetime (`Forgettable.forgetAlong_mutBorrow`),
    or below a typed container; a var payload is frozen. -/
theorem Env.killStep_or_typedContainer {Δ : TyVarCtx} {K : BC.LftCtx} {E : Env} {ad : Bool}
    {Γv : BC.LftCtx} (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hval : ∀ p ∈ E.bindings, p.2.AllValidLifetimes Γv)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ E.VisiblePath π)
    (hfr : α₀ ∉ K.frozen) :
    HasType D Δ (K.kill α) ∅ w τ_p ∨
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
      HasType D Δ (K.kill α) ∅ w τ_p ∨
        ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
          EnvRead E π_y y ∧ y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y) ∧
          y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = p ∧
          P = π_y.projs ++ e :: R := by
    intro Q R c Α inside hQ hf hR hP
    obtain ⟨Α', hwfc⟩ := hwfr.read hQ hD
    rcases Forgettable.killStep_or_blocked hD hf hwfc (hlv hQ) ((hval _ hmem).read hQ) hR with
      hk | ⟨Q', e, R', y, d, rfl, hy, hyd, hdR, ⟨name, rfl⟩ |
        ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩⟩
    · exact .inl hk
    · obtain ⟨Α'', hwfy⟩ := hwfr.read (hQ.append hy) hD
      obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
      obtain ⟨hα₀, -⟩ := Value.Frozen.read hfz hdR
      exact absurd hα₀ hfr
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
          ⟨τ, rfl⟩
      · obtain ⟨τ, -, -, -, hfz, -⟩ := hwfy
        obtain ⟨hα₀, -⟩ := Value.Frozen.read hfz hcR
        exact absurd hα₀ hfr
      · exact .inr ⟨⟨p, Q⟩, y, e, c, R, .base hl' hy, htc,
          .inr ⟨x, root', hget, hQv.upToFolded⟩, hyc, hcR, rfl, rfl⟩
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc (hwfy.2.2.2.2.2.2.2.1 rfl).2.2 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.1 hcR hP

/-- The borrows of `Ω` below a path `π_w` that lie below an anchored ADT value, or below a typed
    container at a position visible up to folded values: the open part of the re-typing of the
    content a `ReorgEnd` step moves (CE-A1 for an anchored value; G-R2 for a folded field; a
    PMB/CMB/ARL/ARB content BC sees). PMB/CMB contents inside a forgettable context are re-typed
    (`Forgettable.killStep_or_blocked`). -/
def Env.TypedContainerBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Ξ : BC.LftCtx)
    (P : Finset Lifetime) (X : List Lifetime) (Ω : Env) (π_w : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value) (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
    EnvRead Ω (π_w ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath (π_w ++ S) →
    (α₀ ∈ X.toFinset \ P ∨ (Ω.OutsideCurFrame (π_w ++ S) ∧ α₀ ∉ Γ.frozen ∪ X.toFinset)) →
    EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
    y.childAt e = some c →
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π_y.pos = (π_w ++ S).pos →
    (π_w ++ S).projs = π_y.projs ++ e :: R →
    (α = none ∨ Ω.InsideFoldedNotHiding (π_w ++ S) α₀ ∨
        (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) →
      HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ (Ξ.kill (some α₀)) ∅ w τ_p)

/-- **The clauses below a written path, from the state** (G-frame, `reports/bc3-gframe.md` §1.3):
    from the kill-step at the current lifetime (`Env.killStep_or_typedContainer`), the killed
    form by kill monotonicity along `α ≤ α₀`, the live form when the current lifetime is `∅` or
    dead; a borrow inside a folded value not hiding its initial lifetime, and any borrow below a
    typed container, are `Env.TypedContainerBelow`. -/
theorem Env.FrozenKillStepsKeepBelow.of_state {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {P : Finset Lifetime} {C : Lifetime → Finset Lifetime}
    {X : List Lifetime} {Ω : Env} {π_w : Path} {ad : Bool} {Γv : BC.LftCtx} (hD : D.WellFormed)
    (hwfb : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Ξ ∅ ad)
    (hval : ∀ p ∈ Ω.bindings, p.2.AllValidLifetimes Γv)
    (hlive : ∀ η ∈ Ω.hidden, η ∈ Ξ.live)
    (hanon : Env.AnonDroppable D Δ Ξ Ω)
    (hXfr : ∀ a ∈ X, a ∉ Γ.frozen) (hPX : ∀ a ∈ P, a ∈ X)
    (hfrΞ : ∀ a ∈ Ξ.frozen, a ∈ Γ.frozen ∨ a ∈ P)
    (hres : Env.TypedContainerBelow D Δ Γ Ξ P X Ω π_w) :
    Env.FrozenKillStepsKeepBelow D Δ Γ Ξ P C X Ω π_w := by
  rintro S ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond, -⟩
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
  have hres' := fun π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆ =>
    hres S ℓ α₀ α τ_p_0 τ_p w π_y y e c R hr hnv hcond h₁ h₂ h₀ h₃ h₄ h₅ h₆
  rcases Env.killStep_or_typedContainer hD hwfb hval hlive hanon hr hnv hfr with hk |
    ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, h₆⟩
  · obtain ⟨Α, hv⟩ : ∃ Α, (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ K Α true := by
      cases hr with
      | base hl hrd =>
          obtain ⟨⟨b, root⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
          change root = _ at hroot
          subst hroot
          exact (hwfb _ (List.mem_of_getElem? hget)).read hrd hD
    refine ⟨fun ha => ?_, fun _ => HasType.kill_le hk hv.1⟩
    rcases ha with rfl | hi | ⟨hd, -⟩
    · exact hk
    · obtain ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, -, hυ, -⟩ := id hi
      have hr' : EnvRead Ω ⟨fp, Q ++ PathElem.field k :: S₀⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        obtain ⟨wp, Wp⟩ := π_w
        change fp = wp at hpos
        subst hpos
        change Wp ++ S = Q ++ PathElem.field k :: S₀ at hQ
        change EnvRead Ω ⟨fp, Wp ++ S⟩ _ at hr
        rwa [hQ] at hr
      obtain ⟨m, hm, hmr⟩ := EnvRead.split hr'
      obtain rfl := EnvRead.det hm hrf
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmr
      exact (hres' ⟨fp, Q⟩ _ (PathElem.field k) d S₀ hrf (.inl rfl) (.inr hvf) hd hdr hpos
        hQ).1 (.inr (.inl hi))
    · unfold HasType at hk ⊢
      exact hk.mono (BC.Ctx.Le.kill_dead hd)
  · exact hres' π_y y e c R h₁ h₂ h₀ h₃ h₄ h₅ h₆

/-- **T-cur outside the current frame, up to typed containers** (`reports/bc3-r15w1-fksexit.md`
    Milestone 4): a tracked mutable borrow whose current lifetime `a` is dead in
    `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}` lies in a forgettable context (an anonymous binding, or
    the content of a `⊥`, of a reserved loan that is not reserved, of a cyclic reserved loan or of
    a virtual loan), which gives its kill-step at `a` (`Forgettable.forgetAlong_mutBorrow`), hence
    its live form in `Ξ`; a var payload is frozen. What remains is the borrows below a typed
    container (`hres`). -/
theorem Env.SimInvariant.houter {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hres : ∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems) (ℓ : LoanId)
      (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
      y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      Ω.OutsideCurFrame π_y → α₀ ∉ Γ.frozen →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ w τ_p) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∉ Γ.frozen → α₀ ∉ Ω.hidden →
      BC.LftDead (Env.hctx (Γ.killSet Alpha) Ω) (some a) →
      BC.LftLive (Env.hctx (Γ.killSet Alpha) Ω) α₀ →
      HasType D Δ (Env.hctx (Γ.killSet Alpha) Ω) ∅ w τ_p := by
  classical
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hfr hnh hd hl
  have hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := hinv.core.anonDroppable
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  set K := Env.hctx Γ Ω
  set Ξ := Env.hctx (Γ.killSet Alpha) Ω
  have hle : BC.Ctx.Le K Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  have hkill : BC.Ctx.Le (K.kill (some a)) Ξ := BC.Ctx.Le.kill_of_dead hle hd
  have hlive : ∀ η ∈ Ω.hidden, η ∈ K.live :=
    fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr hη)
  have hfrK : α₀ ∉ K.frozen := fun h => hfr ((Env.mem_hctx_frozen_of_not_hidden hnh).mp h)
  rcases Env.killStep_or_typedContainer hD hwf.bindingsWf
      (fun p hp => id (hwf.allLive p hp)) hlive hanon hr hnv
      hfrK with
    hk | ⟨π_y, y, e, c, R, h₁, h₂, h₀, h₃, h₄, h₅, -⟩
  · unfold HasType at hk ⊢
    exact hk.mono hkill
  · refine hres π_y y e c R ℓ α₀ a τ_p_0 τ_p w h₁ h₂ h₀ h₃ h₄ ?_ hfr hd hl
    unfold Env.OutsideCurFrame at hout ⊢
    rw [h₅]
    exact hout

/-! ### The closing End -/

private theorem forall₂_getElem?_rel {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ i : Nat, Option.Rel R xs[i]? ys[i]?
  | _, _, .nil, _ => by simp
  | _, _, .cons h _, 0 => by simpa using Option.Rel.some h
  | _, _, .cons _ t, i + 1 => by simpa using forall₂_getElem?_rel t i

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
      cases res <;> cases e <;> simp only [Value.visibleChildAt] <;>
        first | exact .none | exact .some ‹_›
  | @tuple v w vs ws hv hw hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | _ => exact .none
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | _ => exact .none
  | _ =>
      subst_vars
      cases e <;> simp only [Value.visibleChildAt] <;> first | exact .none | exact .some ‹_›

/-- A closing End relates the children entered by paths visible up to folded values. -/
theorem Value.EndLifetimes.upToFoldedChildAt {Ξ : BC.LftCtx} {v w : Value}
    (h : Value.EndLifetimes D Ξ v w) (e : PathElem) :
    Option.Rel (Value.EndLifetimes D Ξ) (v.upToFoldedChildAt e) (w.upToFoldedChildAt e) := by
  cases h with
  | @resLoan v w c c' res =>
      subst_vars
      cases res <;> cases e <;> simp only [Value.upToFoldedChildAt] <;>
        first | exact .none | exact .some ‹_›
  | @tuple v w vs ws hv hw hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | _ => exact .none
  | @cons v w T n ts ts' vs ws hv hw hlenτ het hlen hes =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | _ => exact .none
  | @adt v w T n αs αs' θ₀ θ'₀ ts ts' vs ws ηs ζ ζ' φ hv hw hlenα hα hlenτ het hθ hlen hes hζ =>
      subst_vars
      cases e with
      | field i => exact getElem?_rel_of_pointwise hlen hes i
      | _ => exact .none
  | _ =>
      subst_vars
      cases e <;> simp only [Value.upToFoldedChildAt] <;> first | exact .none | exact .some ‹_›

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
      | cons e rest => cases e <;> simp [Env.frames] at h
  | cons e rest ih =>
      cases es' with
      | nil => cases e <;> simp [Env.frames] at h
      | cons e' rest' =>
          cases e <;> cases e'
          · simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at h
            simp only [Env.curFrame_cons_binding, Env.bindings_cons_binding, List.length_cons]
            exact congrArg (· + 1) (ih rest' h)
          · simp [Env.frames] at h
          · simp [Env.frames] at h
          · rfl

theorem Env.EndLifetimes.outsideCurFrame_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (π : Path) :
    Ω'.OutsideCurFrame π ↔ Ω.OutsideCurFrame π := by
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_of_frames hend.1]

theorem Env.EndLifetimes.visiblePath_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndLifetimes D Ξ Ω Ω') (π : Path) :
    Ω'.VisiblePath π ↔ Ω.VisiblePath π := by
  have hr := forall₂_getElem?_rel hend.2 π.pos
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
  have hr := forall₂_getElem?_rel hend.2 π.pos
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
    {αs : Option AdtHeader} {τs : List BC.Value} {υs : List Value}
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
    {αs : Option AdtHeader} {τs : List BC.Value} {υs : List Value}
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
    (hfks : Env.FrozenKillSteps D Δ (Γ.killSet Alpha) Ω)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω Ω') :
    Env.FrozenKillSteps D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hD : D.WellFormed := hinv.wellFormed.declsWf
  have hPsub : Env.prot (Γ.killSet Alpha) Ω ⊆ Env.prot (Γ.endLifetimes Alpha) Ω' :=
    Env.prot_subset_of_prot hend.prot_subset
  have hCsub : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain Ω' α₀ := fun α₀ =>
    Env.chain_map_of_chain (σ := id) (hend.chain_subset α₀)
  have hhid : Ω'.hidden = Ω.hidden := Env.EndLifetimes.hidden_eq hend
  have hK : Env.hctx (Γ.endLifetimes Alpha) Ω' = Env.hctx (Γ.killSet Alpha) Ω :=
    id (Env.EndLifetimes.hctx_eq hend)
  intro π_b ℓ α₀ α τ_p_0 τ_p w' ⟨hr, hnv, hcond, hfold⟩
  simp only [hK]
  rw [hhid] at hcond
  obtain ⟨src, hsrc, hendv⟩ := Env.EndLifetimes.read_right hend hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hcond₀ : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.killSet Alpha) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (Γ.killSet Alpha).frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp (fun h => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h).1,
        fun h' => (Finset.mem_sdiff.mp h).2 (hPsub h')⟩)
      fun h => ⟨(hend.outsideCurFrame_iff π_b).mp h.1, h.2⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hend.visiblePath_iff π_b).mpr h)
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
    refine hfold.imp_right fun hn hc => hn ?_
    obtain ⟨η, hη, hi⟩ := hc.exists_hiding
    exact (hend.insideFoldedHiding hi).toChain (hη.imp id (hCsub α₀ η))
  obtain ⟨h₁, h₂⟩ := hfks π_b ℓ α₀ α σ_p_0 σ_p w ⟨hsrc, hnv₀, hcond₀, hfold₀⟩
  obtain ⟨Α, hwb⟩ := hinv.wellFormed.readValue_hctx hsrc
  obtain ⟨-, -, -, hcw, hpw⟩ := hwb
  have hcbw := (hcw.weak hD).toBCWF
  set Ξ := Env.hctx (Γ.killSet Alpha) Ω
  obtain ⟨τ_w, hendw⟩ := BC.Value.exists_endLifetimes hD Ξ w.toBC hcbw
  have hsubw : BC.Subtype D Δ.toBC Ξ ∅ w'.toBC τ_w :=
    Value.EndLifetimes.toBCSubtype hD hendc hcbw.toL hcbw.closed hendw
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hty := h₁ (ha.imp_right hend.insideFoldedNotHiding)
    exact BC.Subtype.trans hsubw
      (BC.Subtype.endLifetimesCtx hD (BC.EndCtx.refl _) hty hcbw hendw hendp hpw.closed)
  · have hty := h₂ ha
    have hctx := (BC.EndCtx.refl Ξ).kill (some α₀)
    have hk : BC.Ctx.Le (Ξ.kill (Ξ.endLft (some α₀))) (Ξ.kill (some α₀)) := by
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
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → HasType D Δ (Γ.extend X []) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Γ.extend X []).kill (some α₀)) ∅ w τ_p)

/-- A pointwise End of the bindings in a fixed context `Ξ`, frames kept (`Env.EndLifetimes` is
    the instance `Ξ = kill(Γ, Α) ∪ {hidden(Ω), ∅}`). -/
def Env.EndRel (D : BC.DeclCtx) (Ξ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  Ω.frames = Ω'.frames ∧
  List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Value.EndLifetimes D Ξ p.2 p'.2) Ω.bindings Ω'.bindings

theorem Env.EndLifetimes.endRel {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') : Env.EndRel D (Γ.extend Ω.hidden []) Ω Ω' :=
  Env.EndLifetimes.iff_extend.mp h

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
      | cons e rest => cases e <;> simp [Env.frames] at hfr
  | cons e rest ih =>
      cases es' with
      | nil => cases e <;> simp [Env.frames] at hfr
      | cons e' rest' =>
          cases e <;> cases e'
          · simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at hfr
            exact ih rest' hfr
          · simp [Env.frames] at hfr
          · simp [Env.frames] at hfr
          · simpa [Env.frames, Env.outFrames] using hfr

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
      have hrel := forall₂_getElem?_rel h.2 π.pos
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
      have hrel := forall₂_getElem?_rel h.2 π.pos
      rw [hget] at hrel
      obtain ⟨⟨b', root'⟩, hget', -, hv⟩ := optionRel_some_left hrel
      obtain ⟨r, hr, he⟩ := hv.read_left hrd
      exact ⟨r, .base (by simp [Env.lookup, hget']) hr, he⟩

private theorem Env.EndRel.visiblePath_iff {Ξ : BC.LftCtx} {Ω Ω' : Env}
    (hend : Env.EndRel D Ξ Ω Ω') (π : Path) : Ω'.VisiblePath π ↔ Ω.VisiblePath π := by
  have hr := forall₂_getElem?_rel hend.2 π.pos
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
  have hr := forall₂_getElem?_rel hend.2 π.pos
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
    | none => exact .empty
    | some a => exact hdead a h
  have hend : ∀ α : Option Lifetime, Ξ.endLft α = none ∧ BC.LftDead K α ∨ Ξ.endLft α = α := by
    intro α
    by_cases h : BC.LftDead Ξ α
    · exact .inl ⟨if_pos h, hd h⟩
    · exact .inr (if_neg h)
  refine ⟨fun {α β} hle => ?_, fun {α} hdK => ?_⟩
  · rcases hend α with ⟨hα, -⟩ | hα
    · rw [hα]
      exact .deadLe .empty
    · rcases hend β with ⟨hβ, hdβ⟩ | hβ
      · rw [hα, hβ]
        exact .deadLe (hdβ.leDead hle)
      · rw [hα, hβ]
        exact hle
  · rcases hend α with ⟨hα, -⟩ | hα
    · rw [hα]
      exact .empty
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
      (τ_p_0 τ_p : BC.Value) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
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
  · have hk : BC.Ctx.Le (K.kill (Ξ.endLft (some α₀))) (K.kill (some α₀)) := by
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
      cases vis <;> cases α <;> cases e <;>
        simp_all [Value.dropDeadHidden, Value.visibleChildAt]
  | resLoan res =>
      cases res <;> cases e <;> simp [Value.dropDeadHidden, Value.visibleChildAt]
  | adt T n cons =>
      cases cons <;> cases e <;>
        simp [Value.dropDeadHidden, Value.visibleChildAt, Values.dropDeadHidden_eq_map]
  | bot v =>
      cases v <;> cases e <;> simp [Value.dropDeadHidden, Value.visibleChildAt]
  | _ =>
      cases e <;>
        simp [Value.dropDeadHidden, Value.visibleChildAt, Values.dropDeadHidden_eq_map]

theorem Value.dropDeadHidden_upToFoldedChildAt_isSome {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) (e : PathElem) :
    (v.dropDeadHidden.upToFoldedChildAt e).isSome = (v.upToFoldedChildAt e).isSome := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis <;> cases α <;> cases e <;>
        simp_all [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | resLoan res =>
      cases res <;> cases e <;> simp [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | bot v =>
      cases v <;> cases e <;> simp [Value.dropDeadHidden, Value.upToFoldedChildAt]
  | _ =>
      cases e <;>
        simp [Value.dropDeadHidden, Value.upToFoldedChildAt, Values.dropDeadHidden_eq_map]

/-- Outside the erased loans, the drop either leaves a value alone or drops its children. -/
theorem Value.dropDeadHidden_childAt_cases {v : Value}
    (hv : ∀ ℓ w, v ≠ .shrLoan false ℓ none w) :
    v.dropDeadHidden = v ∨ ∀ e d, v.dropDeadHidden.childAt e = some d →
      ∃ c, v.childAt e = some c ∧ d = c.dropDeadHidden := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis <;> cases α
      · exact absurd rfl (hv ℓ w)
      all_goals
        right
        intro e d h
        cases e <;> simp_all [Value.dropDeadHidden, Value.childAt]
  | bot v =>
      cases v
      · left; rfl
      · right
        intro e d h
        cases e <;> simp_all [Value.dropDeadHidden, Value.childAt]
  | tuple vs | adt _ _ _ _ _ vs =>
      right
      intro e d h
      cases e <;> simp only [Value.dropDeadHidden, Value.childAt, reduceCtorEq] at h
      rw [Values.dropDeadHidden_eq_map, List.getElem?_map] at h
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨c, by simpa [Value.childAt] using hc, rfl⟩
  | lit | fnPtr | resBorrow | cyclicResLoan | cyclicResBorrow | var | mutLoan
  | pinnedMutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | shrBorrow
  | deadShrBorrow => left; rfl
  | _ =>
      right
      intro e d h
      cases e <;> simp_all [Value.dropDeadHidden, Value.childAt]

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
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : v.dropDeadHidden = .adt T n false αs τs υs ηs ζ φ) :
    ∃ υs', v = .adt T n false αs τs υs' ηs ζ φ := by
  cases v with
  | shrLoan vis ℓ α w =>
      cases vis <;> cases α
      · exact absurd rfl (hv ℓ w)
      all_goals simp [Value.dropDeadHidden] at h
  | bot v => cases v <;> simp [Value.dropDeadHidden] at h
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
  | .shrBorrow .. | .deadShrBorrow .. | .box .. | .adt .. | .bot .. | .ifThenElse .. =>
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
theorem Env.FrozenKillSteps.dropDeadHidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FrozenKillSteps D Δ Γ Ω) : Env.FrozenKillSteps D Δ Γ Ω.dropDeadHidden := by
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
          cases vis <;> cases a
          · exact absurd rfl (hx ℓ' w)
          all_goals simp [Value.dropDeadHidden] at hu
      | bot v => cases v <;> simp [Value.dropDeadHidden] at hu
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
  have hfold₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain ⟨p, Q'⟩ α₀ := by
    refine hfold.imp_right fun hn hc => hn ?_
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

/-- **The kill-steps outside the current frame through the closing drop**, for a fixed reference
    context (as `Env.FrozenKillSteps.dropDeadHidden`). -/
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
          cases vis <;> cases a
          · exact absurd rfl (hx ℓ' w)
          all_goals simp [Value.dropDeadHidden] at hu
      | bot v => cases v <;> simp [Value.dropDeadHidden] at hu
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

/-- The kill-steps of the frames below the current one through the closing End of
    `Reorg-EndLifetimes` (`Env.KillStepsOutside.endRel` on the outer frames). -/
theorem Env.KillStepsOutside.endLifetimes_outFrames {Δ : TyVarCtx} {Γ Γ_k : BC.LftCtx}
    {F : Finset Lifetime} {X : List Lifetime} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.KillStepsOutside D Δ Γ F X Ω.outFrames) (hend : Env.EndLifetimes D Γ_k Ω Ω')
    (hdead : ∀ a, BC.LftDead (Γ_k.extend Ω.hidden []) (some a) →
      BC.LftDead (Γ.extend X []) (some a))
    (hsrc : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Value) (w : Value),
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

/-- **`frozen_kill_steps` along the runtime phase** (route B of `reports/bc3-assess-fks-phase.md`
    §3.3): the side relation `Env.FrozenKillStepsKeep` at the entry (`of_entry`), in the phase
    context `Ξ = Env.hctx (kill(Γ, Α)) Ω` with the protection and the chains of the phase start,
    kept by the batch of hard shared borrows (`shrEnvEnd`) and by each checked step: the lowering
    families by `Core/FksLower.lean`; the give-backs and the cyclic conversions are the open part
    below. -/
theorem ReorgEnd.frozenKillSteps {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.FrozenKillSteps D Δ (Γ.killSet Alpha) Ω_f := by
  classical
  set K := Γ.killSet Alpha
  set Ξ := Env.hctx K Ω
  set P := Env.prot Γ Ω
  set C : Lifetime → Finset Lifetime := fun α₀ => insert α₀ (Env.chain Ω α₀)
  /- TODO(selfref): the three conjuncts of `hopen` below, in order.
     (1) T-cur outside the current frame for a borrow below an anchored ADT value
     or below a typed container BC sees up to folded values (`Env.SimInvariant.houter` covers
     every forgettable context, PMB/CMB contents inside one included).
     (2) The moving rules (give-backs MB/PMB/CMB/VML, MB/PMB/RB-Cyclic, RB-Activate, CRB return
     and mut-return) are proven but for the moved borrows of `Env.TypedContainerBelow` below the
     written path (every other moved borrow is re-typed from the forgettability of its context,
     `Env.FrozenKillStepsKeepBelow.of_state`, through PMB/CMB contents by
     `Forgettable.killStep_or_blocked`).
     For (1) and (2) the remaining containers are: an anchored value (G-anchor ⊂ CE-A1, owner
     decision, `reports/bc3-gframe.md` §2.3); a folded field at a position visible up to folded
     values (W clause; G-R2 at a type-parameter position); a PMB/CMB/ARL/ARB content at such a
     position (no forgettability fact: its stored view is BC's).
     (3) EST at the exit (added in round 13; same containers) (`reports/bc3-assess-tcur.md` §3.3, T1a): the borrows protected at the
     phase start (`P`) and no longer protected at the exit are re-typed from the forgettability
     of their context (`Env.FrozenKillStepsKeepBelow.of_state`), but for the same typed
     containers, at the exit state. -/
  have hopen :
      (∀ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems) (ℓ : LoanId)
        (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
        EnvRead Ω π_y y → y.IsTypedContainer → (y.IsAnchored ∨ Ω.VisiblePathUpToFolded π_y) →
        y.childAt e = some c → Read c R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
        Ω.OutsideCurFrame π_y → α₀ ∉ Γ.frozen → BC.LftDead Ξ (some a) → BC.LftLive Ξ α₀ →
        HasType D Δ Ξ ∅ w τ_p) ∧
      (∀ (s t : Env) (π_l : Path) (v_l : Value), Env.WellFormed D Δ Ξ s true →
        (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
        (∃ (Γ₀ : BC.LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
          Ξ = Env.hctx (Γ₀.killSet A₀) s ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r s) →
        Env.FrozenKillStepsKeep D Δ K Ξ P C s → DirectReorgEnd D Δ Ξ s t →
        EnvRead s π_l v_l → v_l.IsMovingSite →
        Env.TypedContainerBelow D Δ K Ξ P s.hidden t π_l) ∧
      (∀ p : Nat, Env.TypedContainerBelow D Δ K Ξ
        (Ω_f.hidden.toFinset \ (P \ Env.prot K Ω_f)) Ω_f.hidden Ω_f ⟨p, []⟩) := by
    sorry
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hentry := Env.FrozenKillStepsKeep.of_entry hinv hgroup (hinv.houter hopen.1)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  obtain ⟨hfb, hhb⟩ := hentry.shrEnvEnd hbatch hsb
  have hbatchR : ReorgEnd D Δ Ξ Ω Ω_b := ShrEnvEnd.toReorgEnd' hbatch
  have htrace : ReorgEnd D Δ Ξ Ω Ω_f := hbatchR.trans hsteps.toReorgEnd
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
        ∃ Γv, ∀ p ∈ t.bindings, p.2.AllValidLifetimes Γv := by
    intro t ht
    have hof : ∀ {Γ₀ : BC.LftCtx} {A₀ : Finset Lifetime} {Ω_r : BC.Env},
        Ξ = Env.hctx (Γ₀.killSet A₀) t → Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r t →
        (∀ p ∈ t.bindings, p.2.WellFormed D Δ Ξ ∅ true) ∧ Env.AnonDroppable D Δ Ξ t ∧
          ∃ Γv, ∀ p ∈ t.bindings, p.2.AllValidLifetimes Γv := by
      intro Γ₀ A₀ Ω_r heq hri
      exact ⟨fun p hp => heq ▸ hri.wellFormed.bindingsWf p hp, heq ▸ hri.anonDroppable,
        _, hri.allValid⟩
    rcases Relation.ReflTransGen.cases_head ht with rfl | ⟨c, ⟨-, -, -, Γ₀, A₀, Ω_r, heq, hri⟩, -⟩
    · exact hof hΞf hinvf
    · exact hof heq hri
  have key : ∀ s, ReorgEnd.Checked D Δ Ξ s Ω_f → (∀ a, a ∈ s.hidden ↔ a ∈ Ω.hidden) →
      Env.FrozenKillStepsKeep D Δ K Ξ P C s →
      Env.FrozenKillStepsKeep D Δ K Ξ P C Ω_f := by
    intro s hs
    induction hs using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ h => h
    | @head s t hlast hrest ih =>
        intro hh hf
        obtain ⟨hwfs, -, hstep, hri⟩ := hlast
        have hhs : ∀ a, a ∈ t.hidden ↔ a ∈ s.hidden :=
          fun a => (DirectReorgEnd.hidden_perm hstep).mem_iff
        have hh' : ∀ a, a ∈ t.hidden ↔ a ∈ Ω.hidden := fun a => (hhs a).trans (hh a)
        refine ih hh' ?_
        have hΞs : Env.hctx Ξ s = Ξ := by
          obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
          rw [heq]
          exact Env.hctx_idem _ _
        obtain ⟨hwft, hanont, Γv, hvalt⟩ := tfacts t hrest
        have hgive : ∀ π_l v_l, EnvRead s π_l v_l → v_l.IsMovingSite →
            Env.FrozenKillStepsKeepBelow D Δ K Ξ P C s.hidden t π_l :=
          fun π_l v_l hl hg => Env.FrozenKillStepsKeepBelow.of_state hD hwft hvalt
            (hliveΞ hh') hanont (hXfr hh) (hPX hh) hfrΞ
            (hopen.2.1 s t π_l v_l hwfs hh hri hf hstep hl hg)
        cases hstep with
        | deadMutBorrow hr hw => exact hf.deadMutBorrow hwfs hΞs hr hw
        | deadShrBorrow hr hw => exact hf.deadShrBorrow hwfs hΞs hr hw
        | shrBorrowKeep hr hd _ hw => exact hf.shrBorrowKeep hr hd hw
        | shrBorrowKill hr hd hw =>
            obtain ⟨Α, hv⟩ := hwfs.readValue_ext hΞs hr
            exact hf.shrBorrowKill hr hv.1 hd hw
        | shrLoan hr _ hw => exact hf.shrLoan hr hw
        | mutBorrowKeep hr hd hl hw => exact hf.mutBorrowKeep hr hd hl hw
        | fakeMutLoan hr _ hw => exact hf.fakeMutLoan hr hw
        | cyclicMutBorrowKeep hr hw => exact hf.cyclicMutBorrowKeep hwfs hΞs hr hw
        | pinnedMutBorrowReset hr _ hw => exact hf.pinnedMutBorrowReset hwfs hΞs hr hw
        | cyclicMutLoan hr _ hw => exact hf.cyclicMutLoan hr hw
        | resBorrowKeep hr hd _ hw => exact hf.resBorrowKeep hr hd hw
        | cyclicResBorrowKeep hr hd _ hw => exact hf.cyclicResBorrowKeep hr hd hw
        | activatedResBorrow hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResBorrow hr hw
        | resLoanKeep hr hd _ hw => exact hf.resLoanKeep hr hd hw
        | activatedResLoan hr hα hβ hw =>
            subst hα hβ
            exact hf.activatedResLoan hr hw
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
            exact hf.virtualMutLoan_of_below hl (hsplit.imp (·.2) (·.2)) hseq hw hhs
              (hgive _ _ hl trivial)
        | mutBorrowCyclic hb hl hα₀ hsplit hwi hw =>
            exact hf.mutBorrowCyclic_of_below hwfs hΞs hb hl hα₀ (hsplit.imp (·.2) (·.2)) hwi hw
              hhs (hgive _ _ hb trivial)
        | pinnedMutBorrowCyclic hb _ _ _ _ hw =>
            exact hf.pinnedMutBorrowCyclic_of_below hwfs hΞs hb hw hhs (hgive _ _ hb trivial)
        | resBorrowActivate hl hb _ hdisj _ _ hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            exact hf.resBorrowActivate_of_below hl hb hdisj hseq hw₀ hw₁ hhs (hgive _ _ hb trivial)
        | resBorrowCyclic hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
            subst hvb hv'b hβ' hvis' hvl hv'l hv''l
            exact hf.resBorrowCyclic_of_below hl hrb hwi hw hhs (hgive _ _ hl trivial)
        | cyclicResBorrow hl hb hdisj _ _ hseq hw₀ hw₁ =>
            exact hf.cyclicResBorrow_of_below hl hb hdisj hseq hw₀ hw₁ hhs (hgive _ _ hb trivial)
        | cyclicResBorrowMutReturn hl _ _ _ _ _ _ hseq hβ hv hw =>
            subst hβ hv
            exact hf.cyclicResBorrowMutReturn_of_below hl hseq hw hhs (hgive _ _ hl trivial)
  /- The chains of the phase start are those of the exit: the steps keep the anchor pairs. -/
  have hchain : ∀ α₀, Env.chain Ω_f α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (ReorgEnd.hidden_iff htrace) (ReorgEnd.anchors_iff htrace)
  refine (key Ω_b hsteps hhb hfb).frozenKillSteps hΞf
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
  obtain ⟨hwff, hanonf, Γvf, hvalf⟩ := tfacts Ω_f .refl
  have hPX' : ∀ a ∈ P', a ∈ Ω_f.hidden := fun a ha =>
    List.mem_toFinset.mp (Finset.mem_sdiff.mp ha).1
  have hfrΞ' : ∀ a ∈ Ξ.frozen, a ∈ K.frozen ∨ a ∈ P' := by
    intro a ha
    refine (Env.hctx_frozen_sub_prot ha).imp_right fun h => ?_
    rw [← hPf] at h
    exact Finset.mem_sdiff.mpr ⟨Env.prot_subset_hidden K Ω_f h,
      fun h' => (Finset.mem_sdiff.mp h').2 h⟩
  have hbelow := Env.FrozenKillStepsKeepBelow.of_state (C := C) (π_w := ⟨p, []⟩) hD hwff hvalf
    (hliveΞ hhf) hanonf (hXfr hhf) hPX' hfrΞ' (hopen.2.2 p)
  have hcond' : α₀ ∈ Ω_f.hidden.toFinset \ P' ∨
      (Ω_f.OutsideCurFrame ⟨p, Q⟩ ∧ α₀ ∉ K.frozen ∪ Ω_f.hidden.toFinset) := by
    rcases hcond with h | h
    · obtain ⟨hx, hnp⟩ := Finset.mem_sdiff.mp h
      exact .inl (Finset.mem_sdiff.mpr ⟨hx, fun h' =>
        (Finset.mem_sdiff.mp h').2 (Finset.mem_sdiff.mpr ⟨hPα, hnp⟩)⟩)
    · exact .inr h
  have hfold' : α = none ∨ ¬ (∃ η ∈ C α₀, Ω_f.InsideFoldedHiding ⟨p, Q⟩ η) ∨
      (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) := by
    refine hfold.imp_right fun hn => .inl fun ⟨η, hη, hi⟩ => hn (hi.toChain ?_)
    rw [hchain]
    exact Finset.mem_insert.mp hη
  obtain ⟨h₁, h₂⟩ := hbelow Q ℓ α₀ α τ_p_0 τ_p w ⟨hr, hnv, hcond', hfold'⟩
  rw [← hΞf]
  exact ⟨fun ha => h₁ (ha.imp_right .inl), h₂⟩

/-- **`frozen_kill_steps` after `Reorg-EndLifetimes` and its closing drop** (route B of
    `reports/bc3-assess-fks-phase.md` §3.3): kept along the runtime phase
    (`ReorgEnd.frozenKillSteps`), transported by the closing End
    (`Env.ReorgInvariant.frozenKillSteps_endLifetimes`) and by the drop of the hidden shared
    loans at `∅` (`Env.FrozenKillSteps.dropDeadHidden`). -/
theorem Env.FrozenKillSteps.reorgEnd_exit {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f Ω' : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.killSet Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.killSet Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω') :
    Env.FrozenKillSteps D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden :=
  (hinvf.frozenKillSteps_endLifetimes
    (ReorgEnd.frozenKillSteps hinv hinvf.group hbatch hsteps hinvf) hend).dropDeadHidden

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
    (hnone : Ω_f.noLifetimeFor (Γ.killSet Alpha))
    (hend : Env.EndLifetimes D (Γ.killSet Alpha) Ω_f Ω')
    (hΞ : ∀ a, a ∈ (Γ.killSet Alpha).live ∨ a ∈ Ω.hidden → BC.LftLive Ξ a := by
      first
        | exact fun a h => (Env.hctx_live_mem_iff _ _ a).2 h) :
    Env.OuterFrozen (Γ.endLifetimes Alpha) Ω' ∧ Env.OuterPinned (Γ.endLifetimes Alpha) Ω' := by
  classical
  set K := Γ.killSet Alpha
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

end BorrowCheck.LLBCA

end
