module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.ExecutionState
public import BorrowCheck.BC.Proofs.Basic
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
    ∃ ρ, π = boxedHeadPath ρ ∧ EnvRead (Env.consAnon v Ω) ρ u := by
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
              exact ⟨⟨0, P⟩, rfl, .base rfl hchild⟩
      | succ i =>
          exact ⟨⟨i + 1, P⟩, by simp [boxedHeadPath],
            .base (by simpa only [consAnon_lookup_succ] using hl) hr⟩

theorem OperandPreservation.Context.unbox {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : OperandPreservation.Context D Δ Γ (Env.consAnon (.box v) Ω)) :
    OperandPreservation.Context D Δ Γ (Env.consAnon v Ω) := by
  refine ⟨h.declsWf, ?_, ?_, ?_⟩
  · intro π u hr
    exact h.layout (read_boxed_head hr)
  · apply OperandSafety.Facts.intro
    · intro π ℓ A β tp₀ tp tc₀ tc body hr
      exact h.runtime.cmb_safe (read_boxed_head hr)
    · intro π vis ℓ A τ ts hr hf
      obtain ⟨ρ, β, tp₀, tp, tc₀, tc, body, hb, hm⟩ := h.runtime.cml_shape (read_boxed_head hr) hf
      obtain ⟨ρ', hρ', hb'⟩ := read_unboxed_head hb (by intro he; cases he)
      exact ⟨ρ', β, tp₀, tp, tc₀, tc, body, hb', hm⟩
    · intro π vis ℓ body hr π_b α₀ τ₀ α τ hb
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
    · intro π ℓ A β tp₀ tp tc₀ tc body hr
      exact h.mutable.cmb (read_boxed_head hr)
    · intro π vis ℓ A β₀ β tf ts body hr
      exact h.mutable.crl (read_boxed_head hr)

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

private theorem boxedHeadPath_append (π : Path) (e : PathElem) :
    boxedHeadPath (π ++ [e]) = boxedHeadPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem unbox_placeEval {Γ : BC.LftCtx} {v : Value} {Ω : Env}
    {π π' : Path} {w w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon (.box v) Ω) π w P k w' π') :
    ∀ ρ, π = boxedHeadPath ρ →
      ∃ ρ', π' = boxedHeadPath ρ' ∧ PlaceEval Γ (Env.consAnon v Ω) ρ w P k w' ρ' := by
  induction h with
  | base hP hv =>
      intro ρ hρ
      exact ⟨ρ, hρ, .base hP hv⟩
  | ifThenElse hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ :=
        ih (ρ ++ [PathElem.ifThenElse]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .ifThenElse hv hp'⟩
  | derefBox hv hP hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.deref]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .derefBox hv hP hp'⟩
  | derefMutBorrow hv hP hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.deref]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .derefMutBorrow hv hP hk hp'⟩
  | derefMutBorrowDerefCapa hv hP hk hl hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.deref]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .derefMutBorrowDerefCapa hv hP hk hl hp'⟩
  | derefPinnedMutBorrow hv hP hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.deref]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .derefPinnedMutBorrow hv hP hk hp'⟩
  | derefShrBorrow hv hr hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ_l, hρ_l, hr'⟩ := read_unboxed_head hr (by intro he; cases he)
      subst hρ_l
      obtain ⟨ρ', he, hp'⟩ := ih (ρ_l ++ [PathElem.loan]) (by rw [boxedHeadPath_append])
      exact ⟨ρ', he, .derefShrBorrow hv hr' hk hp'⟩
  | cyclicMutLoan hv hr hp ih =>
      intro ρ hρ
      obtain ⟨ρ_b, hρ_b, hr'⟩ := read_unboxed_head hr (by intro he; cases he)
      subst hρ_b
      obtain ⟨ρ', he, hp'⟩ := ih (ρ_b ++ [PathElem.cycle]) (by rw [boxedHeadPath_append])
      exact ⟨ρ', he, .cyclicMutLoan hv hr' hp'⟩
  | cyclicResBorrow hv hP hk hr hp ih =>
      intro ρ hρ
      obtain ⟨ρ_l, hρ_l, hr'⟩ := read_unboxed_head hr (by intro he; cases he)
      subst hρ_l
      obtain ⟨ρ', he, hp'⟩ := ih (ρ_l ++ [PathElem.loan]) (by rw [boxedHeadPath_append])
      exact ⟨ρ', he, .cyclicResBorrow hv hP hk hr' hp'⟩
  | enterActivatedResBorrow hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterActivatedResBorrow hv hp'⟩
  | enterActivatedResLoan hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterActivatedResLoan hv hp'⟩
  | enterReservedLoan hv hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterReservedLoan hv hk hp'⟩
  | enterSharedLoan hv hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterSharedLoan hv hk hp'⟩
  | enterVirtualMutLoan hv hk hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterVirtualMutLoan hv hk hp'⟩
  | enterFakeMutLoan hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.loan]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterFakeMutLoan hv hp'⟩
  | enterVirtualBottom hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.bot]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterVirtualBottom hv hp'⟩
  | enterDeadMutBorrow hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.bot]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterDeadMutBorrow hv hp'⟩
  | enterDeadShrBorrow hv hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.bot]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .enterDeadShrBorrow hv hp'⟩
  | fieldTuple hv hg hP hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.field _]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .fieldTuple hv hg hP hp'⟩
  | fieldAdt hv hg hP hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.field _]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .fieldAdt hv hg hP hp'⟩
  | fieldVariants hv hg hP hp ih =>
      intro ρ hρ
      obtain ⟨ρ', he, hp'⟩ := ih (ρ ++ [PathElem.field _]) (by rw [boxedHeadPath_append, hρ])
      exact ⟨ρ', he, .fieldVariants hv hg hP hp'⟩

private theorem boxedHeadPath_prefix {π ρ : Path}
    (h : Path.IsPrefix (boxedHeadPath π) (boxedHeadPath ρ)) : Path.IsPrefix π ρ := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  have he : i = j := by simpa only [boxedHeadPath_pos] using h.1
  subst j
  cases i with
  | zero => simpa [boxedHeadPath, Path.IsPrefix, List.cons_prefix_cons] using h
  | succ i => simpa [boxedHeadPath, Path.IsPrefix] using h

theorem ExecutionState.box {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : ExecutionState D Δ Γ (Env.consAnon v Ω)) :
    ExecutionState D Δ Γ (Env.consAnon (.box v) Ω) := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Env.bindings_consAnon, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simpa only [Value.WeakWellFormed] using h.1.bindingsWf (.anon, v) (by simp)
      · exact h.1.bindingsWf p (by
          simp only [Env.bindings_consAnon, List.mem_cons]
          exact Or.inr hp)
    · intro π π' ℓ u u' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_unboxed_head hr (by intro he; rw [he] at hid; simp [Value.loanId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_unboxed_head hr' (by intro he; rw [he] at hid'; simp [Value.loanId] at hid')
      exact congrArg boxedHeadPath (h.1.loanUnique hs hs' hid hid')
    · intro π π' ℓ u u' hr hr' hid hid'
      obtain ⟨ρ, rfl, hs⟩ := read_unboxed_head hr (by intro he; rw [he] at hid; simp [Value.mutBorrowId] at hid)
      obtain ⟨ρ', rfl, hs'⟩ := read_unboxed_head hr' (by intro he; rw [he] at hid'; simp [Value.mutBorrowId] at hid')
      exact congrArg boxedHeadPath (h.1.borrowUnique hs hs' hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_unboxed_head hr (by intro he; cases he)
      obtain ⟨σ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb hs
      exact ⟨boxedHeadPath σ, β₀, β, tp₀, tp, vc,
        hb.imp read_boxed_head (fun ⟨τ_c, hb⟩ => ⟨τ_c, read_boxed_head hb⟩), ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨ρ, he, hs⟩ := read_unboxed_head hr (by intro he; cases he)
      obtain ⟨σ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl hs
      exact ⟨boxedHeadPath σ, vis, β₀, β, τ, ts, read_boxed_head hl, ht⟩
    · intro π vis ℓ A α τ ts hr
      obtain ⟨ρ, he, hs⟩ := read_unboxed_head hr (by intro he; cases he)
      obtain ⟨σ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb hs
      exact ⟨boxedHeadPath σ, β, tp₀, tp, tc₀, tc, vc, read_boxed_head hb, ht⟩
    · intro π ℓ A β tp₀ tp tc₀ tc vc hr
      obtain ⟨ρ, he, hs⟩ := read_unboxed_head hr (by intro he; cases he)
      obtain ⟨σ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml hs
      exact ⟨boxedHeadPath σ, vis, α, τ, ts, read_boxed_head hl, ht⟩
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_unboxed_head hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_unboxed_head hb (by intro he; cases he)
      exact h.1.rlRbCompat hl₀ hb₀
    · intros; rename_i hl hb
      obtain ⟨ρ_l, he_l, hl₀⟩ := read_unboxed_head hl (by intro he; cases he)
      obtain ⟨ρ_b, he_b, hb₀⟩ := read_unboxed_head hb (by intro he; cases he)
      exact h.1.crlCrbCompat hl₀ hb₀
  · exact Env.ClosedCycles.consAnon (Env.ClosedCycles.tail_consAnon h.2)
      (Value.ClosedCycles.box (Env.ClosedCycles.head_consAnon h.2))

theorem ExecutionState.unbox {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v : Value} (h : ExecutionState D Δ Γ (Env.consAnon (.box v) Ω)) :
    ExecutionState D Δ Γ (Env.consAnon v Ω) := by
  constructor
  · refine ⟨h.1.declsWf, h.1.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Env.bindings_consAnon, List.mem_cons] at hp
      rcases hp with rfl | hp
      · simpa only [Value.WeakWellFormed] using
          h.1.bindingsWf (.anon, .box v) (by simp)
      · exact h.1.bindingsWf _ (by simp only [Env.bindings_consAnon, List.mem_cons]; exact Or.inr hp)
    · intro π π' ℓ w w' hr hr' hid hid'
      exact boxedHeadPath_injective
        (h.1.loanUnique (read_boxed_head hr) (read_boxed_head hr') hid hid')
    · intro π π' ℓ w w' hr hr' hid hid'
      exact boxedHeadPath_injective
        (h.1.borrowUnique (read_boxed_head hr) (read_boxed_head hr') hid hid')
    · intro π vis ℓ α₀ α τ ts hr
      obtain ⟨ρ, β₀, β, tp₀, tp, vc, hb, ht⟩ := h.1.mlToMb (read_boxed_head hr)
      rcases hb with hb | ⟨τ_c, hb⟩
      · obtain ⟨ρ', he, hb'⟩ := read_unboxed_head hb (by intro he; cases he)
        exact ⟨ρ', β₀, β, tp₀, tp, vc, Or.inl hb', ht⟩
      · obtain ⟨ρ', he, hb'⟩ := read_unboxed_head hb (by intro he; cases he)
        exact ⟨ρ', β₀, β, tp₀, tp, vc, Or.inr ⟨τ_c, hb'⟩, ht⟩
    · intro π ℓ α₀ α tp₀ tp vc hr
      obtain ⟨ρ, vis, β₀, β, τ, ts, hl, ht⟩ := h.1.mbToMl (read_boxed_head hr)
      obtain ⟨ρ', he, hl'⟩ := read_unboxed_head hl (by intro he; cases he)
      exact ⟨ρ', vis, β₀, β, τ, ts, hl', ht⟩
    · intro π vis ℓ A α τ ts hr
      obtain ⟨ρ, β, tp₀, tp, tc₀, tc, vc, hb, ht⟩ := h.1.cmlToCmb (read_boxed_head hr)
      obtain ⟨ρ', he, hb'⟩ := read_unboxed_head hb (by intro he; cases he)
      exact ⟨ρ', β, tp₀, tp, tc₀, tc, vc, hb', ht⟩
    · intro π ℓ A β tp₀ tp tc₀ tc vc hr
      obtain ⟨ρ, vis, α, τ, ts, hl, ht⟩ := h.1.cmbToCml (read_boxed_head hr)
      obtain ⟨ρ', he, hl'⟩ := read_unboxed_head hl (by intro he; cases he)
      exact ⟨ρ', vis, α, τ, ts, hl', ht⟩
    · intros; rename_i hl hb
      exact h.1.rlRbCompat (read_boxed_head hl) (read_boxed_head hb)
    · intros; rename_i hl hb
      exact h.1.crlCrbCompat (read_boxed_head hl) (read_boxed_head hb)
  · exact h.2.tail_consAnon.consAnon h.2.head_consAnon.unbox

theorem ExecutionState.popFrame {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (h : ExecutionState D Δ Γ Ω) :
    ExecutionState D Δ Γ Ω.popFrame :=
  ⟨h.1.popFrame, Env.ClosedCycles.popFrame h.2⟩

theorem ExecutionState.relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {π : Path} {v : Value} {τ : BC.Ty}
    (h : ExecutionState D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hc : BC.Compat D v.toBC τ) (hw : EnvWrite Ω π (.bot none τ) Ω') :
    ExecutionState D Δ Γ (Env.consAnon v Ω') :=
  EnvWrite.weak_move h hp hc hw

theorem EvalStmt.free_executionState {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {n : Nat} {p : BC.Place}
    (he : EvalStmt D Δ Γ Ω n (.free p) (.state .unit Γ Ω'))
    (hs : ExecutionState D Δ Γ Ω) : ExecutionState D Δ Γ Ω' := by
  cases he with
  | free hsyntax hp hf hc hover hw henv hout =>
      cases hout
      rw [henv]
      have hwhole := hs.relocate hp
        (by simpa only [Value.toBC] using hc.symm) hw
      exact hwhole.unbox
  | abort he | nop he | «return» he | «break» he | «continue» he | assign he | assignAbort he
  | switchBranch he | switchFallback he | switchSymbolic he | «match» he | matchVariants he
  | loopOutOfFuel he | loopContinue he | loopExit he | callOutOfFuel he
  | callBodyReturn he | callBodyStop he | callPtrOutOfFuel he | callPtrBodyReturn he
  | callPtrBodyStop he => cases he

end BorrowCheck.LLBCA

end
