module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Rvalue
public import BorrowCheck.LLBC.Proofs.Sim.Statement.ExecutionPreservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Rvalues
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Statements
public import BorrowCheck.LLBC.Proofs.Sim.Weak.FreshShared
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Overwritable
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.held_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    {Γ' : LftCtx} (h : EvalRv D Δ Γ Ω rv v Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ (Env.consAnon v Ω') := by
  have hhid := h.hiddenAdt_subset hs.2.1
  have hdist := hs.2.2.of_le h.hiddenAdtM_le
  obtain ⟨hs, hΩ, hd⟩ := hs
  refine ⟨⟨?_, h.closed_preserves hs.1 hs.2⟩, hhid, hdist⟩
  cases h with
  | op hrv hop =>
      exact (hop.weak_preserves hs).1.1
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      exact ((EvalRv.mutBorrow rfl hp hc hvalid hβ hα hfresh hw hv).mutBorrow_weak_preserves hs).1
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      exact ((EvalRv.resBorrow rfl hp hfresh hα hβ hle hpc hpf hpLive hfLive hw
          hv).resBorrow_weak_preserves hs).1
  | shrBorrowFresh hrv hp hβ hα hΓ' hhcv hview hvalid hfresh hw hv =>
      subst hv
      have hva := hs.1.read hp.read_at_output
      have hτ := hview.wellFormed_weak hs.1.declsWf hva
      have hs' := FreshShared.weak_insert hs.1 hp.read_at_output hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowBorrow hrv he hp hr hβ hα hproj hΓ' hhcv hview hvalid hfresh hw hv =>
      subst hv
      have hs := Env.ClosedCycles.enlargeCyclicSets he hs
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hs.1.read hread
      have hτ := hview.wellFormed_weak hs.1.declsWf hva
      have hs' := FreshShared.weak_insert hs.1 hread hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | shrBorrowLoan hrv he hp hβ hα hproj hΓ' hhcv hview hvalid hfresh hw hv =>
      subst hv
      have hs := Env.ClosedCycles.enlargeCyclicSets he hs
      have hr := hp.read_at_output
      have hread := hproj.read_at_output (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      have hva := hs.1.read hread
      have hτ := hview.wellFormed_weak hs.1.declsWf hva
      have hs' := FreshShared.weak_insert hs.1 hread hw hfresh
      exact hs'.cons_shrBorrow ⟨.refl rfl, hτ, hτ⟩
  | boolNot hrv hop hscalar hv =>
      subst hv
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop.weak_preserves hs).1) _).1
  | binOpArith hrv hop₁ hscalar₁ hop₂ hscalar₂ hab hv =>
      subst hv
      have hs₁ := WeakOperands.tail_lit (hop₁.weak_preserves hs).1
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop₂.weak_preserves hs₁).1) _).1
  | binOpCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      have hs₁ := WeakOperands.tail_lit (hop₁.weak_preserves hs).1
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop₂.weak_preserves hs₁).1) _).1
  | binOpBoolCmp hrv hop₁ hscalar₁ hop₂ hscalar₂ hv =>
      subst hv
      have hs₁ := WeakOperands.tail_lit (hop₁.weak_preserves hs).1
      exact (WeakOperands.cons_lit (WeakOperands.tail_lit (hop₂.weak_preserves hs₁).1) _).1
  | new hrv hop hv =>
      subst hv
      exact (ExecutionState.box ⟨(hop.weak_preserves hs).1, hop.hiddenAdt_subset hΩ,
        hd.of_le hop.hiddenAdtM_le⟩).1.1
  | @fnPtr Γ' _ _ _ _ f f_d n κs τs _ _ βs τ_fn C τs' τ' hrv hf hlα hlτ _ _ _ _ hfresh hsig hτ hκ _ _
      hwτ _ _ _ hv hΩ =>
      subst hv hΩ
      have hc : BC.Compat D
          (f_d.sig βs (BC.LftVar.openFreeList (List.map some βs) κs) τs) τ_fn := by
        rw [hsig, BC.DeclCtx.HasFunDecl.fnSig_eq hf]
        exact .refl rfl
      have hws : τ_fn.WellFormed D Δ.toBC := by
        rw [hsig, BC.DeclCtx.HasFunDecl.fnSig_eq hf]
        exact fnPtr_sig_wellFormed hs.1.declsWf hf hlτ hwτ
      exact (WeakOperands.cons_fnPtr hs ⟨hwτ, hws, f_d, hf,
        ⟨_, _, by simpa only [BC.LftVar.openFreeList, List.length_map] using hlα, hc⟩, hlτ,
        .refl rfl, hws⟩).1

/-- Extending the context with constraints whose longer lifetimes are hidden keeps the
    execution state: it kills nothing, keeps the hidden lifetimes, and only adds constraints. -/
theorem ExecutionState.extendC_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {C : Finset BC.LftConstraint} {Ω : Env}
    (hΓ' : Γ'.IsExtendC Γ C) (hC : ∀ c ∈ C, c.longer ∈ Γ.hidden)
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ' Ω := by
  obtain ⟨hlive, hfrozen, hcons⟩ := LftCtx.extendC_hidden hC
  have hctx : Γ'.toLftCtx = Γ.extendC C := hΓ'.1
  have hlive' : Γ'.live = Γ.live := by
    rw [show Γ'.live = Γ'.toLftCtx.live from rfl, hctx, hlive]
  have hhid : Γ'.hidden = Γ.hidden := by
    rw [hΓ'.2, hlive']
    exact Finset.inter_eq_left.mpr Γ.hiddenLive
  have hsub : Γ.constraints ⊆ Γ'.constraints := by
    intro c hc
    show c ∈ Γ'.toLftCtx.constraints
    rw [hctx]
    exact (hcons c).mpr (Or.inl hc)
  have hctxLe := LftCtx.ctxLe_of_constraints_subset hlive' hsub
  have hle : Γ.toLftCtx.Le Γ'.toLftCtx := by
    refine ⟨fun α hα => ?_, fun α hα => ?_, fun _ _ h => hctxLe.lftLe h⟩
    case refine_1 =>
      show α ∈ Γ'.live
      rw [hlive']
      exact hα
    case refine_2 =>
      show α ∈ Γ'.toLftCtx.frozen
      rw [hctx, hfrozen]
      exact hα
  refine ⟨⟨hs.1.1.mono hle, hs.1.2⟩, ?_, hs.2.2⟩
  rw [hhid]
  exact hs.2.1

/-- The constraints recorded by a shared borrow of a value read in `Ω` have hidden longer
    lifetimes. -/
private theorem sharedHiddenConstraints_longer_hidden {Γ Γ₁ : LftCtx} {Ω : Env} {π : Path}
    {v_a : Value} {m : BC.ExtSubtypeMode} (hr : EnvRead Ω π v_a)
    (hΩ : Ω.hiddenAdt ⊆ Γ.hidden) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ₁ m v_a, c.longer ∈ Γ.hidden := by
  intro c hc
  obtain ⟨P, T, n, cons, αs?, τs, vs, ηs, hread, hη⟩ := Value.sharedHiddenConstraints_longer hc
  have hadt : c.longer ∈ (Value.adt T n cons αs? τs vs ηs).hiddenAdt :=
    Value.mem_hiddenAdt_adt.mpr (Or.inr hη)
  exact hΩ (hr.hiddenAdt_subset (hread.hiddenAdt_subset hadt))

/-- The weak invariant in `Γ' = shc_close(Γ, Ω, β, v_a)`: every step adds constraints whose
    longer lifetimes are hidden ADT lifetimes of `Ω`. -/
private theorem ExecutionState.shcClose {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω : Env} {π : Path} {β : Lifetime} {v v_a : Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v Ω)) (hr : EnvRead Ω π v_a)
    (h : Γ'.IsShcClose Γ Ω β v_a) : ExecutionState D Δ Γ' (Env.consAnon v Ω) := by
  have hΩ : Ω.hiddenAdt ⊆ Γ.hidden := (Env.hiddenAdt_consAnon_subset.mp hs.2.1).2
  refine (LftCtx.IsShcClose.induction (fun Γ₁ => ExecutionState D Δ Γ₁ (Env.consAnon v Ω))
    ?hlong ?hstep hs h).1
  case hlong =>
    intro Γ₁ c _ hc
    rcases hc with hc | ⟨π_b, ℓ, α_k, τ₀, α, τ, π_l, vis, ρ, v_k, -, -, hl, hc⟩
    · exact sharedHiddenConstraints_longer_hidden hr hΩ c hc
    · exact sharedHiddenConstraints_longer_hidden
        (hl.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hΩ c hc
  case hstep =>
    intro Γ₁ Γ₂ C hP _ hC hext
    exact ExecutionState.extendC_hidden hext hC hP

/-- The weak invariant after an rvalue, in the rvalue's output context `Γ'`. -/
theorem EvalRv.held_executionState_out {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {rv : BC.Rvalue} {v : Value}
    {Γ' : LftCtx} (h : EvalRv D Δ Γ Ω rv v Γ' Ω') (hs : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ' (Env.consAnon v Ω') := by
  have h₀ := h.held_executionState hs
  cases h with
  | op => exact h₀
  | mutBorrow => exact h₀
  | resBorrow => exact h₀
  | boolNot => exact h₀
  | binOpArith => exact h₀
  | binOpCmp => exact h₀
  | binOpBoolCmp => exact h₀
  | new => exact h₀
  | fnPtr => exact h₀
  | shrBorrowFresh _ _ _ _ hΓ' _ _ _ _ hw _ =>
      exact ExecutionState.shcClose h₀
        (hw.read_written.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hΓ'
  | shrBorrowBorrow _ _ _ _ _ _ _ hΓ' _ _ _ _ hw _ =>
      exact ExecutionState.shcClose h₀
        (hw.read_written.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hΓ'
  | shrBorrowLoan _ _ _ _ _ _ hΓ' _ _ _ _ hw _ =>
      exact ExecutionState.shcClose h₀
        (hw.read_written.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hΓ'

theorem ExecutionState.store {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v old : Value}
    (hs : ExecutionState D Δ Γ (Env.consAnon v Ω)) (hp : Place Γ Ω p .mut old π)
    (hc : Compat D v old) (hw : EnvWrite Ω π v Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon old) := by
  obtain ⟨hv, hΩ⟩ := Env.hiddenAdt_consAnon_subset.mp hs.2.1
  have hM := hw.hiddenAdtM_add hp.read_at_output
  refine ⟨EnvWrite.weak_store hs.1 hp hc hw, Env.hiddenAdt_pushAnon_subset.mpr
    ⟨hp.read_at_output.hiddenAdt_subset_of hΩ, hw.hiddenAdt_subset hΩ hv⟩, hs.2.2.of_le ?_⟩
  rw [Env.hiddenAdtM_pushAnon, Env.hiddenAdtM_consAnon, add_comm, hM]
  exact le_of_eq (add_comm _ _)

theorem ExecutionState.free {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ τ_b : BC.Value}
    (hs : ExecutionState D Δ Γ Ω) (hp : Place Γ Ω p .mut (.box v) π)
    (ht : v.toBC = τ) (hf : Forgettable₀ D Δ (.ext Γ) ∅ false v)
    (hover : Overwritable Ω v)
    (hc : BC.Compat D τ_b (.box τ)) (hw : EnvWrite Ω π (.bot none τ_b) Ω') :
    ExecutionState D Δ Γ (Ω'.pushAnon v) := by
  have he : EvalStmt D Δ Γ Ω 0 (.free p) (.state .unit Γ (Ω'.pushAnon v)) :=
    .free rfl hp hf (by simpa only [ht] using hc) hover hw rfl rfl
  exact he.free_executionState hs

theorem Compat.toLLBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v v' : Value} {w w' : LLBC.Value} (hD : D.WellFormed)
    (ht : OperandPreservation.LayoutTree D Δ v)
    (ht' : OperandPreservation.LayoutTree D Δ v')
    (hc : Compat D v v') (hv : ToLLBC D Δ v w) (hv' : ToLLBC D Δ v' w')
    (hΔc : Δ.TypesClosed := by types_closed) :
    LLBC.ValuesCompatible D w w' := by
  obtain ⟨μ, hμ, hcμ⟩ := OperandSimulation.field_compatible hD ht hc hv
  obtain ⟨ν, hν, hcν⟩ := OperandPreservation.LayoutTree.compatible hD ht' hv'
  exact ⟨μ, ν, hμ, hν, hcμ.trans hcν.symm⟩

end BorrowCheck.LLBCA

end
