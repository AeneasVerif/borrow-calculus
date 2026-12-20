module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact99
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryKit

@[expose] public section

/-! # Attack on alternative F′ of `fks_view_all`: structure of its subjects (round m103B)

Proof-only (`reports/bc3-wB-m103.md`). Alternative F′ of round m99B replaces the conjunct
`fks_view_all` by `Env.FksViewUnseen_m99B`: the same clause for a hidden view, or, outside the
current frame, a view that is not frozen. This module records what the attack established about
the subjects of F′ and about its two frame-change transports.

* `Env.lftLe_hidden_chain_m103B`, `Env.SimInvariant.hiddenView_mem_chain_m103B`: **a hidden view
  `a ≠ α₀` of a live mutable borrow whose initial lifetime `α₀` is hidden lies in the anchor
  chain of `α₀`** (`Env.chain`). So a fold hiding the view hides a lifetime of the chain, and the
  subjects of the hidden half of F′ lie outside every fold hiding their view
  (`Env.SimInvariant.hiddenView_not_insideFoldedHiding_m103B`).
* `Env.FksViewHidden_m103B` (the hidden half of F′), `Env.FksViewUnseen_m99B.hiddenHalf_m103B`,
  `Env.FksViewHidden_m103B.unseen_freeze_m103B`: **at `Γ.freeze` (call entry) F′ is its hidden
  half**: a view is hidden or live, hence frozen, so the outer half has no subject.
* `Env.CallerViewUnseen_m103B`, `Env.FksViewUnseen_m99B.restore_m103B`: **at the context
  restoration of a return F′ needs a caller carry**: the clause for the views of the frames below
  the caller that were frozen during the call and are not frozen after it. With that carry F′
  moves across the restoration by monotonicity.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **Above a hidden lifetime of `Γ^Ω` there are only lifetimes of its forward anchor chain**: a
    constraint of `Γ^Ω` whose shorter side is hidden is an anchor pair, whose longer side is
    hidden. -/
theorem Env.lftLe_hidden_chain_m103B {Γ : BC.LftCtx} {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hup : Ω.upConstraints = ∅)
    {α β : Option Lifetime} (hle : BC.LftLe (Env.hctx Γ Ω) α β) :
    ∀ {a : Lifetime}, α = some a → a ∈ Ω.hidden →
      ∃ b, β = some b ∧ (a = b ∨ Relation.TransGen (Env.ChainStep Ω) a b) := by
  induction hle with
  | refl heq =>
      intro a hα _
      exact ⟨a, heq.symm.trans hα, .inl rfl⟩
  | assum hc =>
      intro a hα ha
      cases hα
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hanc, -⟩ | ⟨hmem, -⟩
      · exact absurd (Γ.liveValid _ hc).1 (hnl _ ha)
      · exact ⟨_, rfl, .inr (.single ⟨hanc, ha⟩)⟩
      · rw [hup] at hmem
        exact absurd hmem (Finset.notMem_empty _)
  | trans _ _ ih₁ ih₂ =>
      intro a hα ha
      obtain ⟨m, hm, ham⟩ := ih₁ hα ha
      have hmh : m ∈ Ω.hidden := by
        rcases ham with rfl | ham
        · exact ha
        · rcases Relation.TransGen.tail'_iff.mp ham with ⟨c, -, hc⟩
          exact Env.mem_hidden_of_mem_anchors hc.1
      obtain ⟨b, hb, hmb⟩ := ih₂ hm hmh
      refine ⟨b, hb, ?_⟩
      rcases ham with rfl | ham
      · exact hmb
      · rcases hmb with rfl | hmb
        · exact .inr ham
        · exact .inr (ham.trans hmb)
  | deadLe hd =>
      intro a hα ha
      exfalso
      cases hd with
      | dead he hn =>
          obtain rfl := Option.some.inj (hα.symm.trans he)
          exact hn ((Env.hctx_live_mem_iff Γ Ω _).2 (.inr ha))
      | emptyDead he => cases hα.symm.trans he

/-- **A hidden view `a ≠ α₀` of a live mutable borrow lies in the anchor chain of its initial
    lifetime**, at every state of the simulation invariant. -/
theorem Env.SimInvariant.hiddenView_mem_chain_m103B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hup : Ω.upConstraints = ∅)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (ha : a ∈ Ω.hidden)
    (hne : a ≠ α₀) : a ∈ Env.chain Ω α₀ := by
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using h.hiddenWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using h.core.wellFormedAndLive
  have hle := hwf.toWellFormed.viewLe_m88B hr
  obtain ⟨b, hb, hab⟩ := Env.lftLe_hidden_chain_m103B hhw.not_live hup hle rfl ha
  obtain rfl : α₀ = b := Option.some.inj hb
  rcases hab with rfl | hab
  · exact absurd rfl hne
  · exact Env.mem_chain.mpr hab

/-- **A subject of the hidden half of F′ lies in no fold hiding its view**: such a fold hides a
    lifetime of the anchor chain of the initial lifetime, which the clause exempts. -/
theorem Env.SimInvariant.hiddenView_not_insideFoldedHiding_m103B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) (hup : Ω.upConstraints = ∅)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (ha : a ∈ Ω.hidden)
    (hne : a ≠ α₀) (hex : ¬ Ω.InsideFoldedHidingChain π α₀) : ¬ Ω.InsideFoldedHiding π a := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
  exact hex ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf,
    .inr ⟨a, hm, h.hiddenView_mem_chain_m103B hup hr ha hne⟩⟩

/-- Proof-only (round m103B): **the hidden half of F′** — `Env.FksViewUnseen_m99B` for the hidden
    views only, in every frame. -/
def Env.FksViewHidden_m103B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ → a ∈ Ω.hidden →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- The hidden half is a slice of F′. -/
theorem Env.FksViewUnseen_m99B.hiddenHalf_m103B {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω) : Env.FksViewHidden_m103B D Δ Γ Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex ha =>
    h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex (.inl ha)

/-- **At `Γ.freeze` F′ is its hidden half** (call entry): the view of a mutable borrow is live in
    `Γ^Ω`, so it is hidden or live in `Γ`, hence frozen in `Γ.freeze`; the outer half of F′ has no
    subject. -/
theorem Env.FksViewHidden_m103B.unseen_freeze_m103B {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ.freeze Ω allowDead)
    (h : Env.FksViewHidden_m103B D Δ Γ.freeze Ω) : Env.FksViewUnseen_m99B D Δ Γ.freeze Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hview
  have hv := BC.LftValid_some.mp (hwf.allLive_read_hctx hr).2.1
  have ha : a ∈ Ω.hidden := by
    rcases hview with ha | ⟨-, hnf⟩
    · exact ha
    · rcases (Env.hctx_live_mem_iff Γ.freeze Ω a).mp hv with hl | hh'
      · exact absurd (Finset.mem_union_left _ hl) hnf
      · exact hh'
  exact h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex ha

/-- Proof-only (round m103B): **the caller carry F′ needs at a return** — the clause of F′ for
    the borrows outside the current frame whose view was frozen during the call (in `F`, the
    callee's frozen set) and is not frozen in the restored context `Γ'`. The twin, for a hidden
    initial lifetime, of the pair predicate of `Env.CallerKillStepsV` in
    `simInvariant_restore_held`. -/
def Env.CallerViewUnseen_m103B (D : BC.DeclCtx) (Δ : TyVarCtx) (F : Finset Lifetime)
    (Γ' : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.OutsideCurFrame π_b → a ∈ F → a ∉ Γ'.frozen →
    HasType D Δ ((Env.hctx Γ' Ω).killOpt (some a)) ∅ w τ_p

/-- **F′ across the context restoration of a return**, given the caller carry: a hidden view, and
    an outer view that was not frozen during the call, move by monotonicity of the hidden
    extension; an outer view that the restoration unfreezes is the carry. -/
theorem Env.FksViewUnseen_m99B.restore_m103B {Γ Γ' : BC.LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω))
    (h : Env.FksViewUnseen_m99B D Δ Γ Ω)
    (hc : Env.CallerViewUnseen_m103B D Δ Γ.frozen Γ' Ω) : Env.FksViewUnseen_m99B D Δ Γ' Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hview
  rcases hview with ha | ⟨hout, hnf⟩
  · exact HasType.mono (hle.kill _) (h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex (.inl ha))
  · by_cases haf : a ∈ Γ.frozen
    · exact hc π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hout haf hnf
    · exact HasType.mono (hle.kill _)
        (h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex (.inr ⟨hout, haf⟩))

/-- **Without the carry the restoration fails exactly on the unfrozen outer views**: the carry is
    implied by F′ at the restored context (so it is necessary, not only sufficient). -/
theorem Env.FksViewUnseen_m99B.callerCarry_m103B {Γ' : BC.LftCtx} {Ω : Env} (F : Finset Lifetime)
    (h : Env.FksViewUnseen_m99B D Δ Γ' Ω) : Env.CallerViewUnseen_m103B D Δ F Γ' Ω :=
  fun π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hout _ hnf =>
    h π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex (.inr ⟨hout, hnf⟩)

end BorrowCheck.LLBCA
