module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact93
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit

@[expose] public section

/-! # Alternative F for `fks_view_all`: what its consumers need (round m99B)

Proof-only (`reports/bc3-wB-m99.md`). Alternative F of round m93B removes the conjunct
`fks_view_all` (`Env.FksViewAll`, false at reachable states) and serves its consumers otherwise.
The consumers C1–C3 (`Core/FksExit.lean`) read the kill-step at a view `a ≠ α₀` of the members of
a class at the start of an End phase, carry it along the run, and use it at a
MutableBorrow-Keep step, i.e. for a view that is dead in the phase context. This module states
the entries for the classes restricted to such views, without `fks_view_all`.

* (Moved by round m107B to `ViewFact107Pre.lean`, upstream of the consumers:
  `Env.lftLe_unprot_m99B`, `Env.SimInvariant.view_unprot_m99B` — the view of a live mutable borrow
  whose initial lifetime is hidden and unprotected is itself hidden and unprotected; the
  definition `Env.FksViewUnseen_m99B` and `Env.FksViewAll.unseen_m99B`. Moved into
  `Core/FksExit.lean`: `ReorgEnd.startClassFormsRestD_run_m99B`.)
* `Env.hidden_not_dead_killSet_m99B`, `Env.SimInvariant.view_unprot_not_dead_m99B`: such a view is
  dead in no phase context `kill(Γ, Α)^Ω`. So the part of C1 with a hidden initial lifetime asks
  nothing at a dying view (`ReorgEnd.entryViewFormsHD_m99B`).
* `ReorgEnd.KSClassD_m99B` (the FKS-subject class at the views `∅`, `α₀` or dead in the phase
  context), `ReorgEnd.ksClassD_entryH_m99B` (its entry, from FKS v2 alone),
  `ReorgEnd.startClassFormsRestD_run_m99B` (Route K's carry for a class closed under
  MutableBorrow-Keep at a dead view; now in `Core/FksExit.lean`) and `ReorgEnd.ksClassD_run_m99B`:
  the replacement of C1's chain at its MutableBorrow-Keep use.
* `ReorgEnd.dying_view_facts_m99B`: a dying view of a borrow with a hidden initial lifetime is a
  live, non-frozen, non-hidden lifetime of `Γ`, and the initial lifetime is protected.
* `Env.SimInvariant.varPayload_initNotHidden_m99B`: a borrow below a type-variable payload has a
  frozen, hence not hidden, initial lifetime.
* `ReorgEnd.EntryOuterDyingTC_m99B` (OC1, a named hypothesis), `ReorgEnd.outerDying_killStep_m99B`,
  `ReorgEnd.KSClassM41D_m99B` / `ReorgEnd.ksClassM41D_entry_m99B` (C3 at a dying view),
  `ReorgEnd.KSClassAD_m99B` / `ReorgEnd.ksClassAD_entry_m99B` (C2 at the views a
  MutableBorrow-Keep step reads): off the folds hiding the chain, the entries are the theorem of
  round m93B in a forgettability context, vacuous for an unprotected initial lifetime, and OC1
  elsewhere.
* `Env.FksViewUnseen_m99B` (adopted as the replacement of the conjunct; its definition is in
  `ViewFact107Pre.lean`): `Env.FksViewUnseen_m99B.not_subject_m99B`,
  `Env.FksViewUnseen_m99B.entryOuterDyingTC_m99B` (OC1 follows from it).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A hidden lifetime is dead in no phase context `kill(Γ, Α)^Ω`. -/
theorem Env.hidden_not_dead_killSet_m99B {Γ : BC.LftCtx} {Ω : Env} (Alpha : Finset Lifetime)
    {a : Lifetime} (ha : a ∈ Ω.hidden) :
    ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) := fun hd => by
  cases hd with
  | dead he hn =>
      obtain rfl := Option.some.inj he
      exact hn ((Env.hctx_live_mem_iff _ Ω _).2 (.inr ha))
  | emptyDead he => cases he

/-- **No End kills the view of a borrow whose initial lifetime is hidden and unprotected.** -/
theorem Env.SimInvariant.view_unprot_not_dead_m99B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) (Alpha : Finset Lifetime) {π : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hnp : α₀ ∉ Env.prot Γ Ω) : ¬ BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) :=
  Env.hidden_not_dead_killSet_m99B Alpha (h.view_unprot_m99B hr hh hnp).1

/-- Proof-only (round m99B): **G-V's hidden part at a dying view** — the clause of
    `ReorgEnd.EntryViewFormsH_m19` for the views that are dead in the phase context, the only
    ones a MutableBorrow-Keep step reads. -/
def ReorgEnd.EntryViewFormsHD_m99B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    ReorgEnd.KSClass Γ Ω Ω π α₀ (some a) → a ≠ α₀ → α₀ ∈ Ω.hidden.toFinset →
    BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **G-V's hidden part asks nothing at a dying view**: a member of the class with a hidden
    initial lifetime has it unprotected, so its view is hidden and no End kills it. No
    `fks_view_all`. -/
theorem ReorgEnd.entryViewFormsHD_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) : ReorgEnd.EntryViewFormsHD_m99B D Δ Γ Alpha Ω := by
  classical
  intro π ℓ α₀ a τ_p_0 τ_p w hr _ hc _ hh hd
  rcases hc.1 with hc₁ | ⟨-, hnf⟩
  · exact absurd hd (hinv.view_unprot_not_dead_m99B Alpha hr (List.mem_toFinset.mp hh)
      (Finset.mem_sdiff.mp hc₁).2)
  · exact absurd (Finset.mem_union_right _ hh) hnf.1

/-- Proof-only (round m99B): **the FKS-subject class at the views a MutableBorrow-Keep step
    reads**: `ReorgEnd.KSClass` at a view `∅`, at the initial lifetime, or at a view dead in the
    phase context `Ξ`. Closed under MutableBorrow-Keep (the kept borrow's view is dead). -/
def ReorgEnd.KSClassD_m99B (Γ Ξ : BC.LftCtx) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun s π α₀ α => ReorgEnd.KSClass Γ Ω₀ s π α₀ α ∧
    (α = none ∨ α = some α₀ ∨ BC.LftDead Ξ α)

/-- **The entry of `ReorgEnd.KSClassD_m99B`, from FKS v2 alone** (no `fks_view_all`): the view
    `∅` and the view `α₀` by FKS v2's first conjunct; a dying view `a ≠ α₀` by FKS v2's second
    conjunct for an initial lifetime that is not hidden, and never for a hidden one
    (`Env.SimInvariant.view_unprot_not_dead_m99B`). -/
theorem ReorgEnd.ksClassD_entryH_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSHidM17 Γ Ω)
      (ReorgEnd.KSClassD_m99B Γ (Env.hctx (Γ.kill Alpha) Ω) Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hfks2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
    have h := hinv.frozenKillSteps2.real.1
    simpa only [Env.consAnonList_nil] using h
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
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
  · obtain ⟨hk, hview⟩ := hc
    have hm := hfks2.1 π ℓ α₀ α τ_p_0 τ_p w
      ⟨hr, hv, hk.1.imp id (fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩), (Env.not_ifhChain_m231B hk.2)⟩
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
        · have hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) := by
            rcases hview with h | h | h
            · cases h
            · exact absurd (Option.some.inj h) ha
            · exact h
          by_cases hh : α₀ ∈ Ω.hidden.toFinset
          · rcases hk.1 with hc₁ | ⟨-, hnf⟩
            · exact absurd hd (hinv.view_unprot_not_dead_m99B Alpha hr (List.mem_toFinset.mp hh)
                (Finset.mem_sdiff.mp hc₁).2)
            · exact absurd (Finset.mem_union_right _ hh) hnf.1
          · rcases hk.1 with hc₁ | ⟨hout, hnf⟩
            · exact absurd (Finset.mem_sdiff.mp hc₁).1 hh
            · have hf := hfks2.2 π ℓ α₀ a τ_p_0 τ_p w
                ⟨hr, hv, hout, hh, hnf.2 a rfl, .inr fun hfr => hnf.1 (Finset.mem_union_left _ hfr)⟩
              unfold HasType at hf ⊢
              exact hf.mono (hle.kill (some a))

/-- **C1 restated: Route K's carry of the FKS-subject class at the views a MutableBorrow-Keep
    step reads**, from the simulation invariant of the phase start, the run's facts and the
    class's moving rest; no `fks_view_all` and no entry hypothesis. -/
theorem ReorgEnd.ksClassD_run_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b s : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (ReorgEnd.KSHidM17 Γ Ω)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)
        (fun _ π α₀ α => ReorgEnd.KSClassD_m99B Γ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω π α₀ α)
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω)))
      (fun s => ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSHidM17 Γ Ω)
      (fun _ π α₀ α => ReorgEnd.KSClassD_m99B Γ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω π α₀ α) s :=
  ReorgEnd.startClassFormsRestD_run_m99B hinv hgroup hup_live hbatch hsteps hF
    (C := fun π α₀ α => ReorgEnd.KSClassD_m99B Γ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω π α₀ α)
    (fun _ _ _ hd h => ⟨⟨h.1.1.imp id (fun ⟨ho, hnf, _⟩ => ⟨ho, hnf, fun a ha hm =>
      (ha ▸ hd).not_live ((Env.hctx_live_mem_iff _ Ω a).mpr
        (.inr (List.mem_toFinset.mp hm)))⟩), h.1.2⟩, .inr (.inr hd)⟩)
    (ReorgEnd.ksClassD_entryH_m99B hinv hup_live) hSl hrest

/-- **What a dying view of a borrow with a hidden initial lifetime is**: a live, non-frozen,
    non-hidden lifetime of `Γ`, and the initial lifetime is protected at the phase start. -/
theorem ReorgEnd.dying_view_facts_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha) {π : Path}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a)) :
    a ∈ Γ.live ∧ a ∉ Γ.frozen ∧ a ∉ Ω.hidden ∧ α₀ ∈ Env.prot Γ Ω := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hval := hwf.allLive_of_envRead hr
  simp only [Value.AllValidLifetimes] at hval
  have hlive : BC.LftLive (Env.hctx Γ Ω) a :=
    BC.LftLive.hctx_iff.mpr (BC.LftValid_some.mp hval.2.1)
  have hnh : a ∉ Ω.hidden := fun hm => Env.hidden_not_dead_killSet_m99B Alpha hm hd
  have hnl : a ∉ (Env.hctx (Γ.kill Alpha) Ω).live := by
    cases hd with
    | dead he hn =>
        obtain rfl := Option.some.inj he
        exact hn
    | emptyDead he => cases he
  refine ⟨((Env.hctx_live_mem_iff Γ Ω a).1 hlive).resolve_right hnh, fun hfz => ?_, hnh, ?_⟩
  · exact hnl ((Env.hctx_live_mem_iff _ Ω a).2 (.inl (hgroup a hfz)))
  · by_contra hnp
    exact hinv.view_unprot_not_dead_m99B Alpha hr hh hnp hd

/-- Proof-only (round m99B): **M5's class at a dying view**: `ReorgEnd.KSClassM41` for the views
    dead in the phase context `Ξ` (the views a MutableBorrow-Keep step reads). -/
def ReorgEnd.KSClassM41D_m99B (Ξ : BC.LftCtx) (Ω₀ : Env) :
    Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden ∧
    ∃ a, α = some a ∧ a ≠ α₀ ∧ BC.LftDead Ξ (some a)

/-- **A mutable borrow below a type-variable payload has a frozen, hence not hidden, initial
    lifetime** (`var_frozen` is stated in the stored `Γ`): the var-payload residue of
    `Forgettable.killStep_or_pinnedAnchored` is empty for the consumers of `fks_view_all`, which
    ask a hidden initial lifetime. -/
theorem Env.SimInvariant.varPayload_initNotHidden_m99B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) {pos : Nat} {b : BC.Binder} {v : Value}
    (hget : Ω.bindings[pos]? = some (b, v)) {Q R : PathElems} {name : String} {d : Value}
    (hy : Read v Q (.var name d)) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hd : Read d R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    α₀ ∈ Γ.frozen ∧ α₀ ∉ Ω.hidden := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using h.hiddenWf
  have hvf : Env.VarPayloadsFrozen Γ Ω := by simpa [Env.consAnonList] using h.varFrozen
  have hfz : d.Frozen Γ := hvf (b, v) (List.mem_of_getElem? hget) hy
  obtain ⟨hfr, -⟩ := Value.Frozen.read hfz hd
  exact ⟨hfr, fun hh => hhw.not_live α₀ hh (Γ.frozenLive hfr)⟩

/-- Proof-only (round m99B): **OC1, the entry of M5's class at a dying view in a typed
    container**. At the start of an End phase, a live mutable borrow outside the current frame,
    at a path that is not visible and not inside a fold hiding its chain, whose initial lifetime
    is hidden and protected and whose view `a ≠ α₀` dies in the phase, outside the forgettability
    contexts (or at the pinned-anchored residue of `Forgettable.killStep_or_pinnedAnchored`), has
    its kill-step at `a` in the phase context. Verdict (`reports/bc3-wB-m99.md`): TRUE-argued; the
    view is a lifetime revealed by the callee; no conjunct of the invariant gives it. -/
def ReorgEnd.EntryOuterDyingTC_m99B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (b : BC.Binder) (v : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π.pos]? = some (b, v) →
    Read v π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω → a ≠ α₀ →
    BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) → ¬ Ω.InsideFoldedHidingChain π α₀ →
    (¬ Value.ForgetContextAlong_m93B b v π.projs ∨
      ∃ (Q : PathElems) (e : PathElem) (R : PathElems) (y d : Value),
        π.projs = Q ++ e :: R ∧ Read v Q y ∧ y.childAt e = some d ∧
        Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        Value.PinnedAnchoredAt (Env.hctx Γ Ω) v Q y) →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- **The kill-step at a dying view of an outer borrow with a hidden protected initial
    lifetime, off the folds hiding its chain**: the theorem of round m93B in a forgettability
    context (its var-payload residue is empty, `Env.SimInvariant.varPayload_initNotHidden_m99B`),
    OC1 (`ReorgEnd.EntryOuterDyingTC_m99B`) elsewhere. -/
theorem ReorgEnd.outerDying_killStep_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hTC : ReorgEnd.EntryOuterDyingTC_m99B D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hout : Ω.OutsideCurFrame π) (hh : α₀ ∈ Ω.hidden) (hp : α₀ ∈ Env.prot Γ Ω) (ha : a ≠ α₀)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a))
    (hex : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  obtain ⟨b, v, hb, hrv⟩ := EnvRead.iff_bindings.mp hr
  by_cases hctx : Value.ForgetContextAlong_m93B b v π.projs
  · rcases hinv.killStep_forgetContext_m93B hb hrv hctx with hk | hres
    · unfold HasType at hk ⊢
      exact hk.mono (hle.kill (some a))
    · obtain ⟨Q, e, R, y, d, hP, hy, hyd, hdR, hcase⟩ := hres
      rcases hcase with ⟨name, rfl⟩ | hpa
      · exact absurd hh (hinv.varPayload_initNotHidden_m99B hb hy hdR).2
      · exact hTC π b v ℓ α₀ a τ_p_0 τ_p w hb hrv hnv hout hh hp ha hd hex
          (.inr ⟨Q, e, R, y, d, hP, hy, hyd, hdR, hpa⟩)
  · exact hTC π b v ℓ α₀ a τ_p_0 τ_p w hb hrv hnv hout hh hp ha hd hex (.inl hctx)

/-- **C3 restated: M5's class at a dying view, at the phase start**, without `fks_view_all`:
    inside the folds hiding the chain the entry `ReorgEnd.EntryIFHCM41`; off them, nothing for an
    unprotected initial lifetime (`Env.SimInvariant.view_unprot_not_dead_m99B`), and
    `ReorgEnd.outerDying_killStep_m99B` for a protected one. -/
theorem ReorgEnd.ksClassM41D_entry_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hIF : ReorgEnd.EntryIFHCM41 D Δ Γ Alpha Ω)
    (hTC : ReorgEnd.EntryOuterDyingTC_m99B D Δ Γ Alpha Ω) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (fun _ π α₀ α => ReorgEnd.KSClassM41D_m99B (Env.hctx (Γ.kill Alpha) Ω) Ω π α₀ α) Ω := by
  classical
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨hout, hh, a, rfl, ha, hd⟩ := hc
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  by_cases hex : Ω.InsideFoldedHidingChain π α₀
  · exact hIF π ℓ α₀ a τ_p_0 τ_p w hr hnv' hout hh ha hex
  · by_cases hp : α₀ ∈ Env.prot Γ Ω
    · exact ReorgEnd.outerDying_killStep_m99B hinv hup_live hTC hr hnv' hout hh hp ha hd hex
    · exact absurd hd (hinv.view_unprot_not_dead_m99B Alpha hr hh hp)

/-- Proof-only (round m99B): **the outer protected class at the views a MutableBorrow-Keep step
    reads** (`ReorgEnd.KSClassA` at a view `∅`, at the initial lifetime, or dead in `Ξ`). -/
def ReorgEnd.KSClassAD_m99B (Γ Ξ : BC.LftCtx) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun s π α₀ α => ReorgEnd.KSClassA Γ Ω₀ s π α₀ α ∧
    (α = none ∨ α = some α₀ ∨ BC.LftDead Ξ α)

/-- **C2 restated: the outer protected class's kill-forms at the phase start, at the views a
    MutableBorrow-Keep step reads**, without `fks_view_all` (and without P2-K): `outer_prot_forms`
    at the view `∅`, F-OUT2 at the view `α₀`, `ReorgEnd.outerDying_killStep_m99B` at a dying
    view. -/
theorem ReorgEnd.ksClassAD_entry_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hTC : ReorgEnd.EntryOuterDyingTC_m99B D Δ Γ Alpha Ω) :
    Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (ReorgEnd.KSClassAD_m99B Γ (Env.hctx (Γ.kill Alpha) Ω) Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hop : Env.OuterProtForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtForms
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
  obtain ⟨⟨hout, hh, hp, hfz, hex⟩, hview⟩ := hc
  have hnv' : ¬ Ω.VisiblePath π := hnv.resolve_right id
  cases α with
  | none =>
      have h := hop π ℓ α₀ τ_p_0 τ_p w hr (Env.not_ifhChain_m231B hex) hout hnv' hh hp hfz
      unfold HasType at h ⊢
      exact h.mono (hle.kill none)
  | some a =>
      by_cases ha : a = α₀
      · subst ha
        have h := hok π ℓ a a τ_p_0 τ_p w hr (Env.not_ifhChain_m231B hex) hout hnv' hh hp hfz
        unfold HasType at h ⊢
        exact h.mono (hle.kill (some a))
      · have hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a) := by
          rcases hview with h | h | h
          · cases h
          · exact absurd (Option.some.inj h) ha
          · exact h
        exact ReorgEnd.outerDying_killStep_m99B hinv hup_live hTC hr hnv' hout
          (List.mem_toFinset.mp hh) hp ha hd (Env.not_ifhChain_m231B hex)

/-! ### The replacement proposed for the conjunct (`reports/bc3-wB-m99.md`, alternative F′) -/

/-- **A live lifetime of `Γ` that is frozen, or the view of a borrow of the current frame, is not
    a view of the proposal**: the members of crates VF1, VF2, VF2-H, PIN are not subjects. -/
theorem Env.FksViewUnseen_m99B.not_subject_m99B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {π : Path} {a : Lifetime} (ha : a ∈ Γ.live)
    (hcur : ¬ Ω.OutsideCurFrame π ∨ a ∈ Γ.frozen) :
    ¬ (a ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π ∧ a ∉ Γ.frozen)) := by
  rintro (hh | ⟨hout, hnf⟩)
  · exact hhw.not_live a hh ha
  · rcases hcur with hc | hc
    · exact hc hout
    · exact hnf hc

/-- **OC1 from the proposal**: a view that dies in the phase is a live, non-frozen lifetime of
    `Γ` (`ReorgEnd.dying_view_facts_m99B`), so an outer member with such a view is a subject. -/
theorem Env.FksViewUnseen_m99B.entryOuterDyingTC_m99B {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω) : ReorgEnd.EntryOuterDyingTC_m99B D Δ Γ Alpha Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  intro π b v ℓ α₀ a τ_p_0 τ_p w hb hrv hnv hout hh _ ha hd hex _
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨b, v, hb, hrv⟩
  obtain ⟨-, hnf, -, -⟩ := ReorgEnd.dying_view_facts_m99B hinv hgroup hr hh hd
  have hk := h π ℓ α₀ a τ_p_0 τ_p w hr hnv (List.mem_toFinset.mpr hh) ha hex (.inr ⟨hout, hnf⟩)
  unfold HasType at hk ⊢
  exact hk.mono (hle.kill (some a))

end BorrowCheck.LLBCA

end
