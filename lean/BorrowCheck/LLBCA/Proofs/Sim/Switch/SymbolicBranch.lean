/-
  Shared obligations of the symbolic SWITCH simulations (main statement case and
  source/call case). See doc/Proofs/llbca.typ, Eval-Switch-Symbolic, and
  doc/BC/13-statements.typ, Eval-Switch-Symbolic.

  The LLBCα rule refines the environment (`RawRefine`) and then expands the
  guard (`Env.expandSymb`). The simulation splits this into:
  * `symbolic_switch_refinement`: an actual refinement whose BC image is exactly
    BC's write of the selected singleton, keeping the full invariant and a
    physical literal tagged by the guard;
  * `Env.SimInvariant.expandSymb` (ExpandSymbInvariant.lean): expansion
    preserves the full invariant when every conditional on the guard selects
    the observed branch;
  * `Env.toBCWithSymbols_expandSymb` (Proofs/ExpandSymb.lean): the BC image of
    the expansion is the expanded BC image.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Switch.ExpandSymbInvariant
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- A physical literal tagged by `s` fixes the branch selected by every
    conditional guarded by `s` (`symbolicConditionalAgreement`). -/
theorem Env.WellFormed.guardsAgree_of_tag {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    {ρ : Path} {s : SymbolId} {vis transparent c : Bool}
    (hr : EnvRead Ω ρ (.lit (some (s, vis)) ⟨transparent, .bool c⟩)) :
    Ω.GuardsAgree s c := by
  intro π b w τ hite
  have h := hwf.symbolicConditionalAgreement hr hite
  simp only [BC.Literal.Val.bool.injEq] at h
  exact h.symm

/-- **Refinement step of the symbolic SWITCH.** From a well-formed state whose
    place `p` is observed as a physical Boolean literal tagged by the guard
    `s`, refine the state so that its BC image is exactly BC's write of the
    selected singleton at the accessed path, keeping the full invariant and a
    physical literal tagged by `s` with the selected value.

    Intended construction (not yet mechanized; see
    reports/report-opus-switch.md, "Remaining obligation"):
    * descent: the BC access path either ends at a physical leaf reached
      through a visible spine of the current-frame binding of `p.var`, or
      stops at the first shared borrow on it (the analogue, for the target
      `.symbolic s .bool`, of `updateViewPlace_of_access`, which is stated for
      an ADT target only);
    * physical leaf: the leaf is `.lit (some (s, true)) ⟨t, .bool c⟩`; replace it
      by `.lit (some (s, false)) ⟨true, .bool c⟩` (`EqModComp-Literal`, then
      `Subtype-Symbolic-Elim`), so that it converts to `.lit (.val (.bool c))`.
      This is a raw step: the transparent literal is *below* the opaque one, so
      the checked generators (`DirectRefine.physical`, `EnvWrite.retarget_preserves`,
      whose `hback` needs `new.toBC ≤ old.toBC`) do not apply. Preservation
      follows the template of `freshSymbolic_place_invariant`
      (Sim/Reorg/NamespaceFreshSymbolic.lean), generalized from mutable paths to
      the immutable visible spine (shared loans included);
    * shared borrow: replace the first borrow's current view by BC's written
      view (`EqModComp-SharedBorrow`; `.lit (.val c) ⋢ .symbolic s .bool`, so
      checked `DirectRefine.current` does not apply) and strengthen the initial
      views on the physical path down to the literal to
      `.symbolic s (.val (.bool c))` (checked `DirectRefine.initial` for nested
      borrows, as the ADT preparation `shared_access_preparation` does), so that
      `sbToSl` and `initial ⊑ current` hold again.
    Both constructions modify the current frame's BC image only at the written
    place: outer frames keep their BC images (initial views are not part of
    the image), and no opaque payload is touched. -/
theorem symbolic_switch_refinement {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {s : SymbolId} {vis transparent c : Bool} {π_v : Path} {Ω_w : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s .bool) π)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.lit (.val (.bool c))) Ω_w) :
    ∃ Ω', RawRefine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBCWithSymbols ν = Ω_w ∧
      (∃ ρ vis' transparent',
        EnvRead Ω' ρ (.lit (some (s, vis')) ⟨transparent', .bool c⟩)) ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  /- TODO(symbolic-switch-refinement): construction described above. -/
  sorry

/-- The refined and expanded state of a symbolic SWITCH: the actual LLBCα
    premises, the full invariant, and the exact checked BC image. -/
theorem symbolic_switch_branch_state {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place} {π : BC.Path}
    {s : SymbolId} {vis transparent c : Bool} {π_v : Path} {Ω_w : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic s .bool) π)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v)
    (hwr : BC.EnvWrite (Ω.toBCWithSymbols ν) π (.lit (.val (.bool c))) Ω_w) :
    ∃ Ω', RawRefine D Δ Γ Ω Ω' ∧
      Env.SimInvariant D Δ Γ [] (Ω'.expandSymb s c) ∧
      (Ω'.expandSymb s c).toBCWithSymbols ν = Ω_w.expandSymb (ν s) c ∧
      Ω'.GuardsAgree s c ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ (Ω'.expandSymb s c).bindings, ∀ {P name w},
          Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  obtain ⟨Ω', href, hinv', himage, ⟨ρ, vis', transparent', hr⟩, hframes, hvars⟩ :=
    symbolic_switch_refinement hD hinj hinv hacc hplace hwr
  have hwf : Env.WellFormed D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hinv'.core.wellFormedAndLive.toWellFormed
  have hagree : Ω'.GuardsAgree s c := hwf.guardsAgree_of_tag hr
  refine ⟨Ω', href, hinv'.expandSymb hagree, ?_, hagree, hframes, ?_⟩
  · rw [Env.toBCWithSymbols_expandSymb hinj hagree, himage]
  · intro Γ₀ hv
    exact Env.varPayloads_expandSymb (hvars Γ₀ hv)

end BorrowCheck.LLBCA

end
