module

public import BorrowCheck.LLBC.Proofs.Sim.ExecutionState

@[expose] public section

namespace BorrowCheck.LLBCA

private def boxedHeadPath (π : Path) : Path :=
  if π.pos = 0 then ⟨0, .deref :: π.projs⟩ else π

private theorem boxedHeadPath_pos (π : Path) : (boxedHeadPath π).pos = π.pos := by
  unfold boxedHeadPath
  split
  next h => exact h.symm
  next h => rfl

private theorem boxedHeadPath_injective : Function.Injective boxedHeadPath := by
  intro π ρ he
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  have hij : i = j := by
    have h := congrArg Path.pos he
    simpa only [boxedHeadPath_pos] using h
  subst j
  cases i with
  | zero => simpa [boxedHeadPath, Path.mk.injEq] using he
  | succ i => simpa [boxedHeadPath, Path.mk.injEq] using he

private theorem read_boxed_head {Ω : Env} {v u : Value} {π : Path}
    (h : EnvRead (Env.consAnon v Ω) π u) :
    EnvRead (Env.consAnon (.box v) Ω) (boxedHeadPath π) u := by
  obtain ⟨i, P⟩ := π
  cases h with
  | @base root hl hr =>
      cases i with
      | zero =>
          simp [Env.consAnon, Env.lookup, Env.bindings] at hl
          subst root
          exact .base rfl (.derefBox rfl rfl hr)
      | succ i =>
          simp only [boxedHeadPath, Nat.succ_ne_zero, ↓reduceIte]
          exact .base (by simpa only [consAnon_lookup_succ] using hl) hr

private theorem read_unboxed_head {Ω : Env} {v u : Value} {π : Path}
    (h : EnvRead (Env.consAnon (.box v) Ω) π u) (hn : u ≠ .box v) :
    ∃ ρ, EnvRead (Env.consAnon v Ω) ρ u := by
  obtain ⟨i, P⟩ := π
  cases h with
  | @base root hl hr =>
      cases i with
      | zero =>
          simp [Env.consAnon, Env.lookup, Env.bindings] at hl
          subst root
          cases P with
          | nil => exact (hn (hr.det (.base rfl rfl))).elim
          | cons e P =>
              obtain ⟨child, hg, hchild⟩ := Read.cons_iff.mp hr
              have he : e = .deref ∧ child = v := by
                unfold Value.childAt at hg
                grind
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨⟨0, P⟩, .base rfl hchild⟩
      | succ i =>
          exact ⟨⟨i + 1, P⟩, .base (by simpa only [consAnon_lookup_succ] using hl) hr⟩

theorem OperandPreservation.Context.unbox {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : OperandPreservation.Context D Δ Γ (Env.consAnon (.box v) Ω)) :
    OperandPreservation.Context D Δ Γ (Env.consAnon v Ω) := by
  refine ⟨h.declsWf, ?_, ?_, ?_⟩
  · intro π u hr
    exact h.layout (read_boxed_head hr)
  · apply OperandSafety.Facts.intro
    · intro π ℓ β tp tc body hr
      exact h.runtime.cmb_safe (read_boxed_head hr)
    · intro π vis ℓ τ ts hr hf
      obtain ⟨ρ, β, tp, tc, body, hb, hm⟩ := h.runtime.cml_shape (read_boxed_head hr) hf
      obtain ⟨ρ', hb'⟩ := read_unboxed_head hb (by intro he; cases he)
      exact ⟨ρ', β, tp, tc, body, hb', hm⟩
    · intro π vis ℓ body hr π_b P α₀ τ₀ α τ hb
      exact h.runtime.no_sharedBorrow (read_boxed_head hr) (read_boxed_head hb)
    · intro π π' ℓ u u' hr hr' hi hi'
      exact boxedHeadPath_injective
        (h.runtime.loan_unique (read_boxed_head hr) (read_boxed_head hr') hi hi')
  · constructor
    · intro i u hl
      cases i with
      | zero =>
          simp [Env.consAnon, Env.lookup, Env.bindings] at hl
          subst u
          exact (h.mutable.root (i := 0) rfl).box_inner
      | succ i =>
          exact h.mutable.root (i := i + 1)
            (by simpa only [consAnon_lookup_succ] using hl)
    · intro π ℓ β tp tc body hr
      exact h.mutable.cmb (read_boxed_head hr)

theorem RefinementSimulation.State.consAnon {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω : Env} {v : Value} (h : RefinementSimulation.State D Δ Ω)
    (hv : v.MemoryWf D Δ) (hp : v.CyclicBaseShape) :
    RefinementSimulation.State D Δ (Env.consAnon v Ω) := by
  refine ⟨h.memory.cons .anon hv, ?_⟩
  intro π u hr
  obtain ⟨i, P⟩ := π
  cases hr with
  | @base root hl hr =>
      cases i with
      | zero =>
          simp [Env.consAnon, Env.lookup, Env.bindings] at hl
          subst root
          exact hp.read hr
      | succ i =>
          exact h.cyclic (EnvRead.base (π := ⟨i, P⟩)
            (by simpa only [consAnon_lookup_succ] using hl) hr)

theorem ExecutionState.unbox {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : ExecutionState D Δ Γ (Env.consAnon (.box v) Ω)) :
    ExecutionState D Δ Γ (Env.consAnon v Ω) := by
  refine ⟨h.operands.unbox, ⟨h.refinement.memory.declsWf, ?_⟩, ?_⟩
  · intro π u hr
    exact h.refinement.memory.atRead (read_boxed_head hr)
  · intro π u hr
    exact h.refinement.cyclic (read_boxed_head hr)

theorem ExecutionState.relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Value}
    (h : ExecutionState D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    ExecutionState D Δ Γ (Env.consAnon v Ω') := by
  have hr := hp.read_at_output
  have hv : v.MemoryWf D Δ := h.refinement.memory.read hr
  have ht := (BC.Compat.wellFormed_iff h.operands.declsWf hc).mp hv.root.layout.bcWf
  have hbot : BC.Compat D v.toBC (Value.bot none τ).toBC := by
    simp only [Value.toBC]
    exact hc.trans (BC.Compat.bot rfl (.refl rfl)).symm
  have hnext := h.refinement.write hr hw (.botNone ht)
    (by simp [Value.CyclicBaseShape]) hbot
  exact ⟨h.operands.move hp hc hw, hnext.consAnon hv (h.refinement.cyclic hr)⟩

theorem EvalStmt.free_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {n : Nat} {p : BC.Place}
    (he : EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω'))
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ Ω' := by
  cases he with
  | free hsyntax hp ht hf hc hw henv hout =>
      cases hout
      rw [henv]
      have hwhole := hs.relocate hp
        (by simpa only [Value.toBC, ht.toBC_eq] using hc.symm) hw
      exact hwhole.unbox
  | abort he | nop he | «return» he | «break» he | «continue» he | assign he
  | switchBranch he | switchFallback he | matchCons he | matchAdt he
  | loopOutOfFuel he | loopContinue he | loopExit he | callOutOfFuel he
  | callBodyReturn he | callBodyStop he => cases he

end BorrowCheck.LLBCA

end
