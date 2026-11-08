module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.Proofs.RawRepresentationWrites
public import BorrowCheck.LLBCA.Proofs.WfCtxP1
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx

/-!
# The context `Env.wfCtx Γ Ω`: refinement and reorganization lemmas

Proof-only. More lemmas on `Env.wfCtx Γ Ω`, read through `Env.wfCtx_eq_extend`. Each lemma also
holds of the hidden extension `Γ^Ω` (`Env.hctx`); its docstring names that twin.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Adding a live lifetime that anchors no fold commutes with `Env.wfCtx`
    (twin: `Env.hctx_addLive`). -/
theorem Env.wfCtx_addLive {Γ : LftCtx} {Ω : Env} {α : Lifetime}
    (hanch : ∀ p ∈ Ω.anchors, p.1 ≠ α) :
    Env.wfCtx (Γ.addLive α) Ω = (Env.wfCtx Γ Ω).addLive α := by
  have _ := hanch  -- the side condition of the `Env.hctx` twin
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  ext a
  · rw [BC.LftCtx.extend_nil_live]
    change (a ∈ insert α Γ.live ∨ a ∈ Ω.hidden) ↔ a ∈ insert α (Γ.extend Ω.hidden []).live
    rw [Finset.mem_insert, Finset.mem_insert, BC.LftCtx.extend_nil_live]
    tauto
  · rw [BC.LftCtx.extend_nil_frozen]
    change a ∈ Γ.frozen ↔ a ∈ (Γ.extend Ω.hidden []).frozen
    rw [BC.LftCtx.extend_nil_frozen]
  · rw [BC.LftCtx.mem_extend_nil_constraints]
    change a ∈ Γ.constraints ↔ a ∈ (Γ.extend Ω.hidden []).constraints
    rw [BC.LftCtx.mem_extend_nil_constraints]

/-- A lifetime fresh in `Γ`, not hidden and anchoring no fold, is fresh in `Env.wfCtx Γ Ω`
    (twin: `Env.hctx_fresh`). -/
theorem Env.wfCtx_fresh {Γ : LftCtx} {Ω : Env} {α : Lifetime} (hfresh : Γ.fresh α)
    (hαX : α ∉ Ω.hidden) (hanch : ∀ p ∈ Ω.anchors, p.1 ≠ α) : (Env.wfCtx Γ Ω).fresh α := by
  have _ := hanch  -- the side condition of the `Env.hctx` twin
  rw [Env.wfCtx_eq_extend]
  refine ⟨fun hl => ?_, ?_, fun c hc => hfresh.2.2 c (BC.LftCtx.mem_extend_nil_constraints.mp hc)⟩
  · rcases (BC.LftCtx.extend_nil_live Γ Ω.hidden α).1 hl with hl | hl
    · exact hfresh.1 hl
    · exact hαX hl
  · rw [BC.LftCtx.extend_nil_frozen]
    exact hfresh.2.1

/-- A read value has valid lifetimes in `Env.wfCtx Γ Ω` (`Env.wfCtx` form of
    `Env.WellFormedAndLive.allLive_read`; twin: `Value.AllValidLifetimes.read` of `allLive`). -/
theorem Env.WellFormedAndLive.allLive_read_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π : Path} {v : Value} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hread : EnvRead Ω π v) :
    Value.AllValidLifetimes (Env.wfCtx Γ Ω) v :=
  Value.AllValidLifetimes.wfCtx_iff.mpr (hwf.allLive_read hread)



/-! ### From `Γ ∪ {hidden(Ω), ∅}` to `Env.wfCtx Γ Ω`

`Env.wfCtx Γ Ω` derives the constraints of `Γ ∪ {hidden(Ω), ∅}` and has the same live lifetimes,
so the judgements of a value move from the former to the latter. -/

/-- A value well-formed in `Γ ∪ {hidden(Ω), ∅}` is well-formed in `Env.wfCtx Γ Ω`. -/
theorem Value.WellFormed.toWfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (h : v.WellFormed D Δ (Γ.extend Ω.hidden []) Α allowDead) :
    v.WellFormed D Δ (Env.wfCtx Γ Ω) Α allowDead :=
  Value.WellFormed.mono hD (Env.extend_le_wfCtx Γ Ω)
    (by rw [BC.LftCtx.extend_nil_frozen]; exact Env.frozen_subset_wfCtx Γ Ω)
    (fun _ _ hd => BC.LftDead.wfCtx_iff.mp hd) h
    (fun η _ hη => (Env.wfCtx_live_iff Γ Ω η).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp hη))

/-- Mutable-borrow linkage in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.wfCtx Γ Ω`. -/
theorem Value.MutBorrowLinked.toWfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₀ : Env} {v : Value} (h : v.MutBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω₀) :
    v.MutBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω₀ := fun hr => by
  obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel⟩ := h hr
  exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hl, hrel.1, hrel.2.mono (Env.extend_le_wfCtx Γ Ω)⟩

/-- Shared-borrow linkage in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.wfCtx Γ Ω`. -/
theorem Value.SharedBorrowLinked.toWfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₀ : Env} {v : Value} (h : v.SharedBorrowLinked D Δ (Γ.extend Ω.hidden []) Ω₀) :
    v.SharedBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω₀ := fun hr => by
  obtain ⟨π_l, vis, β, v_l, hl, hle, hsub⟩ := h hr
  exact ⟨π_l, vis, β, v_l, hl, (Env.extend_le_wfCtx Γ Ω).lftLe hle,
    hsub.mono (Env.extend_le_wfCtx Γ Ω)⟩

/-- Forgettability in `Γ ∪ {hidden(Ω), ∅}` gives it in `Env.wfCtx Γ Ω`. -/
theorem Forgettable.toWfCtx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (Γ.extend Ω.hidden []) Α inside v) :
    Forgettable D Δ (Env.wfCtx Γ Ω) Α inside v :=
  Forgettable.mono (Env.extend_le_wfCtx Γ Ω) h
    (fun η _ hη => (Env.wfCtx_live_iff Γ Ω η).mpr ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp hη))

/-- The mutable borrows of a read value are linked in `Env.wfCtx Γ Ω` (`Env.wfCtx` form of
    `Env.WellFormedAndLive.mutBorrowLinkedH_of_envRead`; twin: the same, in `Env.hctx Γ Ω`). -/
theorem Env.WellFormedAndLive.mutBorrowLinked_of_envRead_wfCtx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.MutBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
  exact h.mbToMlH (hread.append hr)

/-- The shared borrows of a read value are linked in `Env.wfCtx Γ Ω` (`Env.wfCtx` form of
    `Env.WellFormedAndLive.sharedBorrowLinkedH_of_envRead`; twin: the same, in `Env.hctx Γ Ω`). -/
theorem Env.WellFormedAndLive.sharedBorrowLinked_of_envRead_wfCtx {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.WellFormedAndLive D Δ Γ Ω) {π : Path} {v : Value}
    (hread : EnvRead Ω π v) :
    v.SharedBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω := by
  intro Q ℓ α₀ τ₀ α τ hr
  exact h.sbToSlH (hread.append hr)

/-- A lifetime substitution whose tight image of `Γ ∪ {hidden(Ω), ∅}` is the extension of the
    image of `Γ` by the image hidden lifetimes maps `Env.wfCtx Γ Ω` into
    `Env.wfCtx (σ Γ) (σ Ω)`: compatibly, below its constraints, with the same live lifetimes and
    fewer frozen ones (twins: `LftSubstCompat.hctx`, `Env.hctx_tight_le`,
    `Env.hctx_tight_frozen`, `Env.hctx_tight_live`). -/
theorem Env.wfCtx_subst_of_extend {σ : Lifetime → Lifetime} {Γ : LftCtx} {Ω : Env}
    [LftSubstCompat σ Γ]
    (hH : ∃ hc : LftSubstCompat σ (Γ.extend Ω.hidden []),
      @BC.LftCtx.substLifetimesTight σ (Γ.extend Ω.hidden []) hc =
        (BC.LftCtx.substLifetimesTight σ Γ).extend (Ω.substLifetimes σ).hidden []) :
    ∃ hc : LftSubstCompat σ (Env.wfCtx Γ Ω),
      BC.Ctx.Le (@BC.LftCtx.substLifetimesTight σ (Env.wfCtx Γ Ω) hc)
        (Env.wfCtx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)) ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.wfCtx Γ Ω) hc).frozen ⊆
        (Env.wfCtx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).frozen ∧
      (@BC.LftCtx.substLifetimesTight σ (Env.wfCtx Γ Ω) hc).live =
        (Env.wfCtx (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)).live := by
  rw [Env.wfCtx_eq_extend Γ Ω,
    Env.wfCtx_eq_extend (BC.LftCtx.substLifetimesTight σ Γ) (Ω.substLifetimes σ)]
  obtain ⟨hc, he⟩ := hH
  exact ⟨hc, by rw [he]; exact BC.Ctx.Le.refl _, by rw [he], by rw [he]⟩

/-- A context-changing step: `Env.wfCtx` is monotone in the context, given the extension's
    ordering and that every anchor pair of `Ω` whose anchor is live is kept by `Ω'` or has its
    anchor dead in `Γ'^Ω'` (twin: `Env.hctx_le`). -/
theorem Env.wfCtx_le {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (hle : BC.Ctx.Le (Γ.extend Ω.hidden []) (Γ'.extend Ω'.hidden []))
    (ha : ∀ ζ η, (ζ, η) ∈ Ω.anchors → ζ ∈ (Env.hctx Γ Ω).live →
      (ζ, η) ∈ Ω'.anchors ∨ ζ ∉ (Env.hctx Γ' Ω').live) :
    BC.Ctx.Le (Env.wfCtx Γ Ω) (Env.wfCtx Γ' Ω') := by
  have _ := ha  -- the side condition of the `Env.hctx` twin
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  exact hle

/-- More frozen lifetimes in the context give more frozen lifetimes in `Env.wfCtx`
    (twin: `Env.hctx_frozen` with `Env.reach_mono`). -/
theorem Env.wfCtx_frozen_mono {Γ Γ' : LftCtx} {Ω : Env} (h : Γ.frozen ⊆ Γ'.frozen) :
    (Env.wfCtx Γ Ω).frozen ⊆ (Env.wfCtx Γ' Ω).frozen := by
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend, BC.LftCtx.extend_nil_frozen,
    BC.LftCtx.extend_nil_frozen]
  exact h


/-- A step that hides no new lifetime and drops no anchor pair weakens `Env.wfCtx` (twin:
    `Env.hctx_le_of_anchors`). -/
theorem Env.wfCtx_le_of_anchors {Γ : LftCtx} {Ω Ω' : Env}
    (hh : ∀ x, x ∈ Ω'.hidden → x ∈ Ω.hidden)
    (ha : ∀ p, p ∈ Ω.anchors → p ∈ Ω'.anchors) :
    BC.Ctx.Le (Env.wfCtx Γ Ω) (Env.wfCtx Γ Ω') := by
  have _ := ha  -- the side condition of the `Env.hctx` twin
  rw [Env.wfCtx_eq_extend, Env.wfCtx_eq_extend]
  refine ⟨fun c hc => .assum (BC.LftCtx.mem_extend_nil_constraints'.mpr
    (BC.LftCtx.mem_extend_nil_constraints'.mp hc)), fun x hx => .mem fun hl => hx ?_⟩
  exact (BC.LftCtx.extend_nil_live _ _ x).mpr (((BC.LftCtx.extend_nil_live _ _ x).mp hl).imp id
    (hh x))

/-- An environment well formed and valid in `Γ` is so in its own `Env.wfCtx Γ Ω`
    (twin: the same, from `Env.hctx_idem`). -/
theorem Env.WellFormedAndLive.wfCtx_self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) :
    Env.WellFormedAndLive D Δ (Env.wfCtx Γ Ω) Ω := by
  rw [Env.wfCtx_eq_extend]
  exact h.extend_hidden hX

/-- The hidden lifetimes of a read value are live in `Env.wfCtx Γ Ω` (body-independent, from
    `Env.wfCtx_live_iff`; twin: the same, from `Env.hctx_live_iff`). -/
theorem EnvRead.hiddenLive_wfCtx {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (Γ : LftCtx) : v.HiddenLive (Env.wfCtx Γ Ω) :=
  fun η hη => (Env.wfCtx_live_iff Γ Ω η).mpr (.inr (h.hidden_subset η hη))

/-- A derivation of `Γ` from a lifetime that is not hidden is a derivation of `Env.wfCtx Γ Ω`
    (twin: `Env.lftLe_hctx_of_live` from a live lifetime; from a dead one, `deadLe`, since a
    lifetime dead in `Γ` and not hidden is dead in `Γ^Ω`). -/
theorem BC.LftLe.wfCtx_of_not_hidden {Γ : LftCtx} {Ω : Env} {a b : Option Lifetime}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (h : BC.LftLe Γ a b)
    (ha : ∀ x, a = some x → x ∉ Ω.hidden) : BC.LftLe (Env.wfCtx Γ Ω) a b := by
  rw [Env.wfCtx_eq_extend]
  exact BC.LftLe.extend_nil hX h ha

end BorrowCheck.LLBCA

end
