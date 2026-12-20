module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Retarget
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core

@[expose] public section

/-! # Alternative F′ of `fks_view_all`: the upstream part (round m107B)

Proof-only (`reports/bc3-wB-m107.md`). The consumers of `fks_view_all` (`Core/FksExit.lean`,
`Call/Frame/ContainerCover.lean`, `Reorg/FoldHide.lean`) sit upstream of the modules of rounds
m93B–m103B (`ViewFact93/99/103.lean`). This module holds what those consumers need of
alternative F′ (`reports/bc3-wB-m99.md` §7, `reports/bc3-wB-m103.md`), so that they can be stated
against `Env.FksViewUnseen_m99B` instead of `Env.FksViewAll`.

* `Env.FksViewUnseen_m99B`, `Env.FksViewAll.unseen_m99B` (moved from `ViewFact99.lean`, statements
  unchanged): the replacement adopted for the conjunct and its weakening from the old conjunct.
* `Env.SimInvariant.fksViewHidUnprot_nil_m114D` (round m114D, replacing m107B's
  `fksViewUnseen_m107B`): **the single point where the consumers read the conjunct**, now
  `fks_view_hid` (F‴ₕ, `Env.FksViewHidUnprot_m112D`); `Env.FksViewOuter_m114D`: F′'s outer half,
  a named hypothesis of the residue rows (C2, C3); `Env.FksViewHidUnprot_m112D.of_values_m114D`:
  the conjunct across a step keeping every value at its position (`popFrame`).
* `Env.lftLe_unprot_m99B`, `Env.SimInvariant.view_unprot_m99B` (moved from `ViewFact99.lean`) with
  `Env.WellFormed.viewLe_m107B` (a copy of `Env.WellFormed.viewLe_m88B`): the view of a mutable
  borrow whose initial lifetime is hidden and unprotected is hidden and unprotected.
* `Env.SimInvariant.view_unprot_held_m107B`: the same at a state with held values.
* `Env.estPair_of_killStep_m107B`: the clauses of `Env.EstClauses` from the kill-step at the view
  (TC-K is stated with those clauses since round m107B).
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only (round m99B; moved here by round m107B), **alternative F′** of `fks_view_all`
    (`reports/bc3-wB-m99.md` §7): `fks_view_all` for the views BC cannot see in the types of the
    borrow's frame — a hidden view, or, outside the current frame, a view that is not frozen (a
    lifetime revealed by a callee). It is `Env.FksViewAll` with one more premise. **Not adopted**:
    its realization-pass residue is false (crate MP, `reports/bc3-wD-m108.md`); the conjunct is
    F‴ₕ (`Env.FksViewHidUnprot_m112D`, round m114D). Kept for its outer half
    (`Env.FksViewOuter_m114D`) and the proved lemmas of rounds m99B–m108D. -/
def Env.FksViewUnseen_m99B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    (a ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ a ∉ Γ.frozen)) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- The proposal is a slice of `fks_view_all`. -/
theorem Env.FksViewAll.unseen_m99B {Γ : BC.LftCtx} {Ω : Env} (h : Env.FksViewAll D Δ Γ Ω) :
    Env.FksViewUnseen_m99B D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha hex _ => h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh ha hex

/- Round m114D: `Env.SimInvariant.fksViewUnseen_m107B` / `_nil_m107B` (F′ read off the old conjunct
   `fks_view_all`) are deleted: the conjunct is now `Env.FksViewHidUnprot_m112D`, which does not
   give F′. Its single consumer-side read is `Env.SimInvariant.fksViewHidUnprot_nil_m114D`. -/

/-- **The conjunct `fks_view_hid` (F‴ₕ) without held values** (round m114D): the single point where
    the consumers of the view clause (C1, `ReorgEnd.EntryViewFormsH_m19.of_hidUnprot_m114D`) read
    the invariant. -/
theorem Env.SimInvariant.fksViewHidUnprot_nil_m114D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
  simpa only [Env.consAnonList_nil] using h.fksViewHidUnprot

/-- Proof-only (round m114D): **the outer half of F′** (`Env.FksViewUnseen_m99B`'s second gate
    disjunct): the kill-step at a view `a ≠ α₀` that is not frozen, for a borrow outside the
    current frame with a hidden `α₀`, off the folds hiding its chain. It is the entry of the
    consumers C2 (`ReorgEnd.ksClassAF_entry_m107B`) and C3 (`ReorgEnd.ksClassM41F_entry_m107B`) at
    such a view. **Not a conjunct** (the conjunct is F‴ₕ): it is a named hypothesis inside the
    negated carries of the residue rows `ReorgEnd.tckResidual_open_TODO` (`hRKA`) and
    `Env.CallerContainerBelow.residual_rest_TODO` (`mbKeepExempt`, M5; deleted round m278B).
    Verdict of that slice:
    TRUE-argued — no known member (consumer OC1 has no witness: the only construction is rejected
    by `TypeDecl.WfExists`, crate HVPD, `reports/bc3-wD-m112.md` cp. 4). -/
def Env.FksViewOuter_m114D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.OutsideCurFrame π_b → a ∉ Γ.frozen →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- F′ gives its outer half. -/
theorem Env.FksViewUnseen_m99B.outer_m114D {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω) : Env.FksViewOuter_m114D D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hout hnf =>
    h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex (.inr ⟨hout, hnf⟩)

/-- **The view of a mutable borrow is below its initial lifetime in `Γ^Ω`** (a copy of
    `Env.WellFormed.viewLe_m88B`, which sits downstream). -/
theorem Env.WellFormed.viewLe_m107B {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {a : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ a τ_p_0 τ_p w)) :
    BC.LftLe (Env.hctx Γ Ω) a (some α₀) := by
  obtain ⟨b, v, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hmem : (b, v) ∈ Ω.bindings := List.mem_of_getElem? hb
  obtain ⟨Α', hw⟩ := (hwf.bindingsWf _ hmem).read hrd hwf.declsWf
  simp only [Value.WellFormed] at hw
  exact hw.1

/-- **Below a hidden unprotected lifetime of `Γ^Ω` there are only hidden unprotected lifetimes**
    (and dead ones): a constraint of `Γ^Ω` whose longer side is hidden is an anchor pair, and an
    anchor that is live in `Γ` or protected protects the lifetime it anchors. (Round m99B; moved
    here by round m107B.) -/
theorem Env.lftLe_unprot_m99B {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    {α β : Option Lifetime} (hle : BC.LftLe (Env.hctx Γ Ω) α β) :
    ∀ {b : Lifetime}, β = some b → b ∈ Ω.hidden → b ∉ Env.prot Γ Ω →
      ¬ BC.LftDead (Env.hctx Γ Ω) α → ∃ a, α = some a ∧ a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω := by
  induction hle with
  | refl heq =>
      intro b hβ hb hnp _
      exact ⟨b, heq.trans hβ, hb, hnp⟩
  | assum hc =>
      intro b hβ hb hnp _
      cases hβ
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, hs⟩ | ⟨-, -, -, hnh⟩
      · exact absurd (Γ.liveValid _ hc).2 (hnl _ hb)
      · rcases hs with hs | hs
        · exact absurd (Env.mem_reach.mpr ⟨_, hs, .single ⟨ha, hb⟩⟩) hnp
        · refine ⟨_, rfl, hs, fun hp => hnp ?_⟩
          obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hp
          exact Env.mem_reach.mpr ⟨ζ, hζ, hr.tail ⟨ha, hb⟩⟩
      · exact absurd hb hnh
  | trans h₁ _ ih₁ ih₂ =>
      intro b hβ hb hnp hnd
      obtain ⟨m, rfl, hm, hmp⟩ := ih₂ hβ hb hnp fun hd => hnd (hd.leDead h₁)
      exact ih₁ rfl hm hmp hnd
  | deadLe hd =>
      intro b _ _ _ hnd
      exact absurd hd hnd

/-- **Below a hidden unprotected lifetime of `Γ^Ω`, every live lifetime is itself or in its
    anchor chain.** -/
theorem Env.lftLe_unprot_chain {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    {α β : Option Lifetime} (hle : BC.LftLe (Env.hctx Γ Ω) α β) :
    ∀ {b : Lifetime}, β = some b → b ∈ Ω.hidden → b ∉ Env.prot Γ Ω →
      ¬ BC.LftDead (Env.hctx Γ Ω) α →
      ∃ a, α = some a ∧ a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω ∧ (a = b ∨ a ∈ Env.chain Ω b) := by
  induction hle with
  | refl heq =>
      intro b hβ hb hnp _
      exact ⟨b, heq.trans hβ, hb, hnp, .inl rfl⟩
  | assum hc =>
      intro b hβ hb hnp _
      cases hβ
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, hs⟩ | ⟨-, -, -, hnh⟩
      · exact absurd (Γ.liveValid _ hc).2 (hnl _ hb)
      · rcases hs with hs | hs
        · exact absurd (Env.mem_reach.mpr ⟨_, hs, .single ⟨ha, hb⟩⟩) hnp
        · refine ⟨_, rfl, hs, fun hp => hnp ?_, .inr (Env.mem_chain.mpr (.single ⟨ha, hs⟩))⟩
          obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hp
          exact Env.mem_reach.mpr ⟨ζ, hζ, hr.tail ⟨ha, hb⟩⟩
      · exact absurd hb hnh
  | trans h₁ _ ih₁ ih₂ =>
      intro b hβ hb hnp hnd
      obtain ⟨m, rfl, hm, hmp, hmb⟩ := ih₂ hβ hb hnp fun hd => hnd (hd.leDead h₁)
      obtain ⟨a, rfl, ha, hap, ham⟩ := ih₁ rfl hm hmp hnd
      refine ⟨a, rfl, ha, hap, ?_⟩
      rcases ham with rfl | ham
      · exact hmb
      · rcases hmb with rfl | hmb
        · exact .inr ham
        · exact .inr (Env.mem_chain.mpr ((Env.mem_chain.mp ham).trans (Env.mem_chain.mp hmb)))
  | deadLe hd =>
      intro b _ _ _ hnd
      exact absurd hd hnd

/-- **The view of a live mutable borrow whose initial lifetime is hidden and unprotected is hidden
    and unprotected**, at a well-formed and live environment with `hidden_wf`. -/
theorem Env.WellFormedAndLive.view_unprot_m107B {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π : Path} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hnp : α₀ ∉ Env.prot Γ Ω) : a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω := by
  have hle := hwf.toWellFormed.viewLe_m107B hr
  have hval := hwf.allLive_of_envRead hr
  simp only [Value.AllValidLifetimes] at hval
  have hlive : BC.LftLive (Env.hctx Γ Ω) a :=
    BC.LftLive.hctx_iff.mpr (BC.LftValid_some.mp hval.2.1)
  have hnd : ¬ BC.LftDead (Env.hctx Γ Ω) (some a) := fun hd => by
    cases hd with
    | dead he hn =>
        obtain rfl := Option.some.inj he
        exact hn hlive
    | emptyDead he => cases he
  obtain ⟨a', ha', hm, hmp⟩ := Env.lftLe_unprot_m99B hhw.not_live hle rfl hh hnp hnd
  obtain rfl : a = a' := Option.some.inj ha'
  exact ⟨hm, hmp⟩

/-- **The view of a mutable borrow with a hidden unprotected initial lifetime is hidden and
    unprotected**, at every state of the simulation invariant. (Round m99B; moved here by round
    m107B.) -/
theorem Env.SimInvariant.view_unprot_m99B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hnp : α₀ ∉ Env.prot Γ Ω) : a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using h.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using h.core.wellFormedAndLive
  exact hwf.view_unprot_m107B hhw hr hh hnp

/-- **The clauses of `frozen_kill_steps` at a borrow from its kill-step at its view** (the body
    of `Env.EstClauses`, `Core/FksExit.lean`): the live form when the view is `∅` or dead, the
    killed form at `α₀` by kill monotonicity along `α ≤ α₀`. -/
theorem Env.estPair_of_killStep_m107B {Ξ : BC.LftCtx} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {w : Value} (hle : BC.LftLe Ξ α (some α₀))
    (ht : HasType D Δ (Ξ.killOpt α) ∅ w τ_p) :
    (α = none ∨ (BC.LftDead Ξ α ∧ BC.LftLive Ξ α₀) → HasType D Δ Ξ ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p) := by
  refine ⟨fun ha => ?_, fun _ => ?_⟩
  · rcases ha with rfl | ⟨hd, -⟩
    · rwa [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at ht
    · rwa [BC.LftCtx.kill_eq_of_dead hd] at ht
  · unfold HasType at ht ⊢
    exact ht.mono (BC.Ctx.Le.kill_le hle)

/-- `Env.SimInvariant.view_unprot_m99B` at a state with held values (the environment
    `Ω_H = consAnonList held Ω`). -/
theorem Env.SimInvariant.view_unprot_held_m107B {Γ : BC.LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hh : α₀ ∈ (Env.consAnonList held Ω).hidden)
    (hnp : α₀ ∉ Env.prot Γ (Env.consAnonList held Ω)) :
    a ∈ (Env.consAnonList held Ω).hidden ∧ a ∉ Env.prot Γ (Env.consAnonList held Ω) :=
  h.core.wellFormedAndLive.view_unprot_m107B h.hiddenWf hr hh hnp

/-- **A mutable borrow at a visible path has a view that is not hidden**: its BC view is part of
    the BC view of its named binding (`Read.toBC_lifetimes_subset`), which mentions no hidden
    lifetime (`hidden_wf`). -/
theorem Env.HiddenWf.visible_view_not_hidden_m107B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hv : Ω.VisiblePath π) : a ∉ Ω.hidden := by
  intro ha
  obtain ⟨x, v, hb, hva⟩ := hv
  obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  have hsub := Read.toBC_lifetimes_subset hrv hva
  have hmb : a ∈ (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC.lifetimes := by
    simp [Value.toBC, BC.Ty.lifetimes]
  have hmem : (BC.Binder.named x, v) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hempty := hhw.2.2.1 x v hmem
  have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hsub hmb⟩
  rw [hempty] at hin
  exact Finset.notMem_empty a hin

/-- **`fks_view_hid` across a step that keeps every value at its position** (round m114D; the
    `popFrame` part of the return, which makes the callee's bindings anonymous): the hidden
    lifetimes and the anchor pairs, hence `Γ^Ω`, `prot` and the chains, are kept; a subject of the
    target is a subject of the source at the same position, not visible there since its view is
    hidden (`Env.WellFormedAndLive.view_unprot_m107B`) while a visible borrow's view is not
    (`Env.HiddenWf.visible_view_not_hidden_m107B`). -/
theorem Env.FksViewHidUnprot_m112D.of_values_m114D {Γ : BC.LftCtx} {E E' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ E) (hhw : Env.HiddenWf Γ E)
    (h : Env.FksViewHidUnprot_m112D D Δ Γ E)
    (hval : ∀ j : Nat, (E'.bindings[j]?).map Prod.snd = (E.bindings[j]?).map Prod.snd)
    (hH : ∀ a, a ∈ E'.hidden ↔ a ∈ E.hidden) (hA : ∀ p, p ∈ E'.anchors ↔ p ∈ E.anchors)
    (hU : E'.upConstraints = E.upConstraints := by rfl) :
    Env.FksViewHidUnprot_m112D D Δ Γ E' := by
  have hK : Env.hctx Γ E' = Env.hctx Γ E := Env.hctx_congr hH hA hU
  have hP : Env.prot Γ E' = Env.prot Γ E := Env.prot_congr_perm rfl hA
  have hch : ∀ α₀, Env.chain E' α₀ = Env.chain E α₀ := Env.chain_congr_perm hH hA
  have hread : ∀ {ρ : Path} {y : Value}, EnvRead E' ρ y ↔ EnvRead E ρ y := by
    intro ρ y
    rw [EnvRead.iff_bindings, EnvRead.iff_bindings]
    constructor
    · rintro ⟨b, v, hb, hrv⟩
      have hm := hval ρ.pos
      rw [hb] at hm
      obtain ⟨⟨b₀, v₀⟩, hb₀, hv₀⟩ := Option.map_eq_some_iff.mp hm.symm
      cases hv₀
      exact ⟨b₀, v, hb₀, hrv⟩
    · rintro ⟨b, v, hb, hrv⟩
      have hm := hval ρ.pos
      rw [hb] at hm
      obtain ⟨⟨b₀, v₀⟩, hb₀, hv₀⟩ := Option.map_eq_some_iff.mp hm
      cases hv₀
      exact ⟨b₀, v, hb₀, hrv⟩
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hne hnp
  have hrE := hread.mp hr
  have hIFHC : ∀ x, E.InsideFoldedHidingChain π x → E'.InsideFoldedHidingChain π x := by
    rintro x ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
    refine ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hread.mpr hrf, ?_⟩
    rwa [hch x]
  have hnpE : (α₀ ∈ E.hidden.toFinset ∧ α₀ ∉ Env.prot Γ E ∧ ¬ E.InsideFoldedHidingChain π α₀) ∨
      (a ∈ E.hidden.toFinset ∧ a ∉ Env.prot Γ E ∧ ¬ E.InsideFoldedHidingChain π a) := by
    rw [hP] at hnp
    exact hnp.imp
      (fun ⟨hh, hp, hex⟩ => ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hp,
        fun hi => hex (hIFHC α₀ hi)⟩)
      (fun ⟨hh, hp, hex⟩ => ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hp,
        fun hi => hex (hIFHC a hi)⟩)
  have hva : a ∈ E.hidden := by
    rcases hnpE with ⟨hh, hα, -⟩ | ⟨hah, -⟩
    · exact (hwf.view_unprot_m107B hhw hrE (List.mem_toFinset.mp hh) hα).1
    · exact List.mem_toFinset.mp hah
  rw [hK]
  exact h π ℓ α₀ a τ_p_0 τ_p w hrE (fun hv => hhw.visible_view_not_hidden_m107B hrE hv hva) hne hnpE

end BorrowCheck.LLBCA

end
