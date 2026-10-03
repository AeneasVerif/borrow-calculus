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
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.OwnedSwitch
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

/-- **Shared case of the symbolic SWITCH refinement.** BC's access of the
    switched place crosses a shared borrow `SB ℓ P_b α₀ τ₀ α σ`, reached along
    a physical spine `C` of the current-frame binding `i` of `p.var`; BC
    accessed `symbolic s bool` inside the current view `σ` and wrote the
    selected singleton there, giving `σ'`.

    TODO(symbolic-switch-shared): construct the refinement. The intended
    construction replaces the borrow's current view `σ` by `σ'`
    (`EqModComp-SharedBorrow`; checked `DirectRefine.current` does not apply,
    since `.lit (.val (.bool c)) ⋢ .symbolic s .bool`) and its initial view by
    some `τ'₀` with `τ'₀ ⊑ τ₀` (other shared views of this borrow, typed by
    `SharedSubtypeVT.shrBorrow`, go through `τ₀`), `τ'₀ ⊑ σ'` (well-formedness
    of the borrow) and `v' ≤VT τ'₀` for the loan contents `v'` (`sbToSl`).
    When `τ₀` already shows `symbolic s (val c)` at the accessed position,
    `τ'₀ = τ₀` works; when it shows `symbolic s bool`, it must be strengthened
    to `symbolic s (val c)`, and shared borrows crossed by the loan contents
    along the corresponding path must have their own initial views
    strengthened as well (checked `DirectRefine.initial`), as the ADT
    preparation `shared_access_preparation_fuel_supported`
    (Refinement/Preparation/SharedAccessPreparation.lean) does for the `match`
    statement. Example: `y = &z` with `z` symbolic, `x = &y`, `switch **x`:
    `x`'s new initial view is `shrBorrow _ (symbolic s (val c))`, which forces
    `y`'s initial view down to `symbolic s (val c)`, while `y`'s current view
    stays `symbolic s bool`. No rule, invariant or theorem statement needs to
    change; this is missing proof work only. -/
theorem symbolic_switch_shared_refinement {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {s : SymbolId} {vis transparent c : Bool}
    {π_v : Path} {i : Nat} {C : SpineCtx} {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime} {σ σ' : BC.Value} {Q : Projs}
    {Pi_b : BC.PathElems}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hplace : Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool c⟩) π_v)
    (hfind : Ω.findVarPos p.var = some i)
    (hl : Ω.lookup i = some (C.plug (.shrBorrow ℓ P_b α₀ τ₀ α σ)))
    (hC : C.Valid) (hα : α ≠ none)
    (hacc : BC.Access Γ σ Q .immut (.symbolic s .bool) Pi_b)
    (hwr : BC.Write σ Pi_b (.lit (.val (.bool c))) σ')
    (himg : ∀ x : Value, x.toBC = .shrBorrow α σ' → (Ω.update i (C.plug x)).toBC = Ω_c) :
    ∃ Ω', RawRefine D Δ Γ Ω Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_c ∧
      (∃ ρ vis' transparent',
        EnvRead Ω' ρ (.lit (some (s, vis')) ⟨transparent', .bool c⟩)) ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      ∀ Γ₀ : LftCtx,
        (∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ q ∈ Ω'.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀ := by
  sorry

/-- **Refinement step of the symbolic SWITCH.** From a well-formed state whose
    place `p` is observed as a physical Boolean literal tagged by the guard
    `s`, refine the state so that its BC image is exactly BC's write of the
    selected singleton at the accessed path, keeping the full invariant and a
    physical literal tagged by `s` with the selected value.

    BC's access is followed through the binding of `p.var`
    (`symbolicDescentPlace`). When it reaches the observed literal
    `.lit (some (s, true)) ⟨false, .bool c⟩` physically, the literal is made
    transparent and its tag hidden (`owned_switch_refinement`), so that it
    converts to `.lit (.val (.bool c))`. When it stops at a shared borrow, the
    borrow's views are refined (`symbolic_switch_shared_refinement`). Both
    constructions modify the current frame's BC image only at the written
    place. -/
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
  classical
  obtain ⟨ι, hι⟩ := hinj.hasLeftInverse
  have hid : ι ∘ ν = id := funext hι
  have hwr₀ := hwr.substSymbols ι
  simp only [Env.toBCWithSymbols, BC.Env.substSymbols_comp, hid,
    BC.Env.substSymbols_id, BC.Value.substSymbols] at hwr₀
  -- An identity-namespace refinement with image `Ω_w.substSymbols ι` has image
  -- `Ω_w` in the namespace `ν`, by determinism of BC's write.
  have transport : ∀ {Ω' : Env}, Ω'.toBC = Ω_w.substSymbols ι →
      Ω'.toBCWithSymbols ν = Ω_w := by
    intro Ω' himg
    have hw' : BC.EnvWrite Ω.toBC π (.lit (.val (.bool c))) Ω'.toBC := himg ▸ hwr₀
    have hw'' := hw'.substSymbols ν
    simp only [BC.Value.substSymbols] at hw''
    exact BC.EnvWrite.det hw'' hwr
  obtain ⟨i, root, hfind, hl, hcase⟩ := symbolicDescentPlace hinv hacc hwr₀
  rcases hcase with ⟨C, c', hC, rfl, himg⟩ |
    ⟨C, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b, hC, rfl, hα, hacc_b, hwr_b, himg⟩
  · have hwf : Env.WellFormed D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
    obtain ⟨ρ, hρ⟩ := hplace.envRead
    have hagree := hwf.symbolicAgreement (π := ⟨i, C.path⟩) (.base hl (SpineCtx.read hC)) hρ
    simp only [BC.Literal.Val.bool.injEq] at hagree
    subst hagree
    obtain ⟨href, hinv', hread', hframes, hvars⟩ :=
      owned_switch_refinement hD hinv hfind hl hC
    exact ⟨_, href, hinv', transport (himg _ (by simp [Value.toBC, Literal.toBC])),
      ⟨_, false, true, hread'⟩, hframes, hvars⟩
  · obtain ⟨Ω', href, hinv', himg', hread', hframes, hvars⟩ :=
      symbolic_switch_shared_refinement hD hinv hplace hfind hl hC hα hacc_b hwr_b himg
    exact ⟨Ω', href, hinv', transport himg', hread', hframes, hvars⟩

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
