module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.ReorgLegacy
public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Proofs.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Proofs.WfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

/-! ### The frame shape of an environment

`Env.frames` is the component that `Env.EndLifetimes` carries on top of its
pointwise `List.Forall₂` over `Env.bindings`: it is what makes that lifting
relate the two environments *element by element*, matching a binding with a
binding and a `Frame` with a `Frame`. `EnvSubtype` needs no such component: it
threads an accumulating loan set and is therefore already a recursion over
`Env.elems`, which forces the same shape
(`doc/Proofs/llbca.typ`, § Lifetime ending). Most consumers only look at the
`List.Forall₂` component; the equations below are what a *producer* uses to
discharge the frame component, and what
`Env.forall₂_outFrames_bindings` uses to restrict a pointwise lifting to the
outer frames. -/

@[simp] theorem Env.frames_nil (U : Finset BC.LftConstraint) : (Env.mk [] U).frames = [] := rfl

@[simp] theorem Env.frames_cons_binding (b : Binder) (v : Value)
    (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.binding b v :: rest) U).frames = false :: (Env.mk rest U).frames := rfl

@[simp] theorem Env.frames_cons_frame (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.frame :: rest) U).frames = true :: (Env.mk rest U).frames := rfl

@[simp] theorem Env.frames_pushFrame (Ω : Env) :
    Ω.pushFrame.frames = true :: Ω.frames := rfl

@[simp] theorem Env.frames_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).frames = false :: Ω.frames := rfl

@[simp] theorem Env.frames_pushAnon (Ω : Env) (v : Value) :
    (Env.pushAnon Ω v).frames = false :: Ω.frames := rfl

/-- `Env.update` rewrites the value stored at one binding position and moves no
    element, so it leaves the frame shape alone. -/
@[simp] theorem Env.frames_update : ∀ (Ω : Env) (i : Nat) (v : Value),
    (Ω.update i v).frames = Ω.frames
  | ⟨[], _⟩, _, _ => rfl
  | ⟨.frame :: rest, U⟩, i, v =>
      congrArg (fun l => true :: l) (Env.frames_update ⟨rest, U⟩ i v)
  | ⟨.binding _ _ :: _, _⟩, 0, _ => rfl
  | ⟨.binding _ _ :: rest, U⟩, i + 1, v =>
      congrArg (fun l => false :: l) (Env.frames_update ⟨rest, U⟩ i v)

/-- Mapping the elements with a function that sends a binding to a binding and a
    `Frame` to a `Frame` preserves the frame shape. Every pointwise
    transformation of an environment (`Env.substLifetimes`,
    `Env.endHardShrBorrows`, `Env.dropDeadHidden`) is of that shape. -/
theorem Env.frames_map (f : EnvElem → EnvElem)
    (hbinding : ∀ (b : Binder) (v : Value),
      ∃ b' v', f (.binding b v) = .binding b' v')
    (hframe : f .frame = .frame) (Ω : Env) (U : Finset BC.LftConstraint) :
    (Env.mk (Ω.elems.map f) U).frames = Ω.frames := by
  cases Ω with
  | mk elems U₀ =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              show (Env.mk (f .frame :: rest.map f) U).frames =
                true :: (Env.mk rest U₀).frames
              rw [hframe, Env.frames_cons_frame, ih]
          | binding b v =>
              obtain ⟨b', v', hf⟩ := hbinding b v
              show (Env.mk (f (.binding b v) :: rest.map f) U).frames =
                false :: (Env.mk rest U₀).frames
              rw [hf, Env.frames_cons_binding, ih]

/-- The current frame holds no `Frame` of its own, so its shape is determined by
    how many bindings it has. -/
theorem Env.frames_curFrame (Ω : Env) :
    Ω.curFrame.frames = List.replicate Ω.curFrame.bindings.length false := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              show false :: (Env.mk rest U).curFrame.frames =
                List.replicate ((b, v) :: (Env.mk rest U).curFrame.bindings).length
                  false
              rw [ih]
              rfl

/-- The frame-shape counterpart of `Env.bindings_eq_curFrame_append`. -/
theorem Env.frames_curFrame_append (Ω : Env) :
    Ω.curFrame.frames ++ Ω.afterCurFrame.frames = Ω.frames := by
  cases Ω with
  | mk elems U =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              show (false :: (Env.mk rest U).curFrame.frames) ++
                (Env.mk rest U).afterCurFrame.frames =
                  false :: (Env.mk rest U).frames
              rw [List.cons_append, ih]

/-- Replacing the current frame by a list of the same length keeps the frame
    shape: `Env.withCurFrame` writes bindings only and keeps every outer frame
    verbatim. This is what lets `Reorg-Subtype`'s retargeting, which rewrites the
    current frame, produce an `EnvSubtype`. -/
theorem Env.frames_withCurFrame (Ω : Env) (bl : List (Binder × Value))
    (h : bl.length = Ω.curFrame.bindings.length) :
    (Ω.withCurFrame bl).frames = Ω.frames := by
  have hcur : (Ω.withCurFrame bl).curFrame.frames =
      List.replicate bl.length false := by
    rw [Env.frames_curFrame, Env.curFrame_bindings_withCurFrame]
  rw [← (Ω.withCurFrame bl).frames_curFrame_append, ← Ω.frames_curFrame_append,
    hcur, Env.afterCurFrame_withCurFrame, Env.frames_curFrame, h]

/-- Every binding of an outer frame is a binding of the environment. -/
theorem Env.mem_bindings_of_mem_outFrames {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.outFrames.bindings) : p ∈ Ω.bindings := by
  rw [Ω.bindings_eq_curFrame_append]
  rw [Ω.outFrames_bindings] at hp
  exact List.mem_append_right _ hp

@[simp] theorem Env.outFrames_cons_frame (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.frame :: rest) U).outFrames = Env.mk rest ∅ := rfl

@[simp] theorem Env.outFrames_cons_binding (b : Binder) (v : Value)
    (rest : List EnvElem) (U : Finset BC.LftConstraint) :
    (Env.mk (.binding b v :: rest) U).outFrames = (Env.mk rest U).outFrames := rfl

/-- The frame shape decides where the outer frames begin, so a pointwise
    relation between two environments of the same shape restricts to their outer
    frames. This is what lets an element-by-element lifting — `EnvSubtype`,
    `Env.EndLifetimes` — transport the *outer frames are frozen* invariant. -/
theorem Env.forall₂_outFrames_bindings
    {P : Binder × Value → Binder × Value → Prop}
    {U U' : Finset BC.LftConstraint} :
    ∀ (el el' : List EnvElem),
      (Env.mk el U).frames = (Env.mk el' U').frames →
      List.Forall₂ P (Env.mk el U).bindings (Env.mk el' U').bindings →
      List.Forall₂ P (Env.mk el U).outFrames.bindings
        (Env.mk el' U').outFrames.bindings := by
  intro el
  induction el with
  | nil =>
      intro el' hframes _
      cases el' with
      | nil => exact .nil
      | cons e' rest' =>
          cases e' with
          | frame => simp at hframes
          | binding _ _ => simp at hframes
  | cons e rest ih =>
      intro el' hframes h
      cases e with
      | frame =>
          cases el' with
          | nil => simp at hframes
          | cons e' rest' =>
              cases e' with
              | frame =>
                  rw [Env.bindings_cons_frame, Env.bindings_cons_frame] at h
                  rw [Env.outFrames_cons_frame, Env.outFrames_cons_frame]
                  exact h
              | binding _ _ => simp at hframes
      | binding _ _ =>
          cases el' with
          | nil => simp at hframes
          | cons e' rest' =>
              cases e' with
              | frame => simp at hframes
              | binding _ _ =>
                  rw [Env.frames_cons_binding, Env.frames_cons_binding,
                    List.cons_inj_right] at hframes
                  rw [Env.bindings_cons_binding,
                    Env.bindings_cons_binding] at h
                  cases h with
                  | cons _ htail =>
                      rw [Env.outFrames_cons_binding,
                        Env.outFrames_cons_binding]
                      exact ih rest' hframes htail

/-! ### Environment subtyping

`EnvSubtypeAux` threads an accumulating loan set across the elements, exactly as
`Subtype-Tuple` and `Subtype-Adt` thread theirs across sibling fields; without
that accumulation two bindings could mint the same fresh loan identifier
(`doc/Proofs/llbca.typ`, § Environment subtyping). The threaded set only ever
*grows* from the seed `Ω.loanSet`, and `Subtype` is antitone in it
(`Subtype.narrowLoans`), so a consumer that only wants the pointwise relation at
the seed can always recover it — that is `EnvSubtype.forall₂` below. Producers,
on the other hand, must supply the accumulated form. -/

/-- The loans of one binding are loans of the environment. -/
theorem Env.loanSet_subset_of_mem_bindings {Ω : Env} {p : Binder × Value}
    (hp : p ∈ Ω.bindings) : p.2.loanSet ⊆ Ω.loanSet := by
  intro ℓ hℓ
  simp only [Value.loanSet, List.mem_toFinset] at hℓ
  simp only [Env.loanSet, Env.loans, List.mem_toFinset, List.mem_flatMap]
  exact ⟨p, hp, hℓ⟩

/-- `EnvSubtypeAux` is antitone in the threaded loan set, because `Subtype` is
    (`Subtype.narrowLoans`) and because shrinking the seed shrinks every
    accumulated set uniformly. -/
theorem EnvSubtypeAux.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (el el' : List EnvElem) (Λ Λ' : Finset LoanId),
      EnvSubtypeAux D Δ Γ Λ' el el' → Λ ⊆ Λ' →
      EnvSubtypeAux D Δ Γ Λ el el' := by
  intro el
  induction el with
  | nil =>
      intro el' Λ Λ' h _
      cases el' with
      | nil => exact h
      | cons e' rest' => exact h.elim
  | cons e rest ih =>
      intro el' Λ Λ' h hΛ
      cases e with
      | frame =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame => exact ih rest' Λ Λ' h hΛ
              | binding _ _ => exact h.elim
      | binding _ _ =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame => exact h.elim
              | binding _ v' =>
                  obtain ⟨hb, hsub, htail⟩ := h
                  exact ⟨hb, hsub.narrowLoans hΛ,
                    ih rest' (Λ ∪ v'.loanSet) (Λ' ∪ v'.loanSet) htail
                      (Finset.union_subset_union hΛ Finset.Subset.rfl)⟩

/-- The recursion of `EnvSubtypeAux` matches a binding with a binding and a
    `Frame` with a `Frame`, so it forces the same frame shape. -/
theorem EnvSubtypeAux.frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U U' : Finset BC.LftConstraint} :
    ∀ (el el' : List EnvElem) (Λ : Finset LoanId),
      EnvSubtypeAux D Δ Γ Λ el el' →
      (Env.mk el U).frames = (Env.mk el' U').frames := by
  intro el
  induction el with
  | nil =>
      intro el' Λ h
      cases el' with
      | nil => rfl
      | cons e' rest' => exact h.elim
  | cons e rest ih =>
      intro el' Λ h
      cases e with
      | frame =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame =>
                  rw [Env.frames_cons_frame, Env.frames_cons_frame,
                    ih rest' Λ h]
              | binding _ _ => exact h.elim
      | binding _ _ =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame => exact h.elim
              | binding _ v' =>
                  obtain ⟨_, _, htail⟩ := h
                  rw [Env.frames_cons_binding, Env.frames_cons_binding,
                    ih rest' (Λ ∪ v'.loanSet) htail]

/-- The pointwise relation at a *fixed* loan set, recovered from the accumulated
    form: the threaded set only grows, so `Subtype.narrowLoans` applies at every
    binding. -/
theorem EnvSubtypeAux.forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U U' : Finset BC.LftConstraint} :
    ∀ (el el' : List EnvElem) (Λ₀ Λ : Finset LoanId),
      EnvSubtypeAux D Δ Γ Λ el el' → Λ₀ ⊆ Λ →
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ Λ₀ p.2 p'.2)
        (Env.mk el U).bindings (Env.mk el' U').bindings := by
  intro el
  induction el with
  | nil =>
      intro el' Λ₀ Λ h _
      cases el' with
      | nil => exact .nil
      | cons e' rest' => exact h.elim
  | cons e rest ih =>
      intro el' Λ₀ Λ h hΛ
      cases e with
      | frame =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame =>
                  rw [Env.bindings_cons_frame, Env.bindings_cons_frame]
                  exact ih rest' Λ₀ Λ h hΛ
              | binding _ _ => exact h.elim
      | binding _ _ =>
          cases el' with
          | nil => exact h.elim
          | cons e' rest' =>
              cases e' with
              | frame => exact h.elim
              | binding _ v' =>
                  obtain ⟨hb, hsub, htail⟩ := h
                  rw [Env.bindings_cons_binding, Env.bindings_cons_binding]
                  exact .cons ⟨hb, hsub.narrowLoans hΛ⟩
                    (ih rest' Λ₀ (Λ ∪ v'.loanSet) htail
                      (hΛ.trans Finset.subset_union_left))

/-- Reflexivity of `EnvSubtypeAux` at any threaded loan set. -/
theorem EnvSubtypeAux.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (el : List EnvElem) (Λ : Finset LoanId), EnvSubtypeAux D Δ Γ Λ el el := by
  intro el
  induction el with
  | nil => intro _; trivial
  | cons e rest ih =>
      intro Λ
      cases e with
      | frame => exact ih Λ
      | binding _ v => exact ⟨rfl, .refl rfl, ih (Λ ∪ v.loanSet)⟩

/-- Rewriting the value stored at a single binding position yields an
    `EnvSubtypeAux` *at the seed*: every binding the recursion passes before
    reaching position `i` keeps its source value, whose loans are already in the
    seed, so the accumulated loan set collapses back to the seed. -/
theorem EnvSubtypeAux.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {U : Finset BC.LftConstraint} :
    ∀ (el : List EnvElem) (Λ : Finset LoanId) (i : Nat) (b : Binder)
      (v out : Value),
      (Env.mk el U).bindings[i]? = some (b, v) →
      Subtype D Δ Γ ∅ Λ v out →
      (∀ p ∈ (Env.mk el U).bindings, p.2.loanSet ⊆ Λ) →
      EnvSubtypeAux D Δ Γ Λ el (Env.updateElems el i out) := by
  intro el
  induction el with
  | nil =>
      intro Λ i b v out hget _ _
      rw [Env.bindings_nil] at hget
      simp at hget
  | cons e rest ih =>
      intro Λ i b v out hget hsub hloans
      cases e with
      | frame =>
          rw [Env.bindings_cons_frame] at hget hloans
          show EnvSubtypeAux D Δ Γ Λ (.frame :: rest)
            (.frame :: Env.updateElems rest i out)
          exact ih Λ i b v out hget hsub hloans
      | binding b₀ v₀ =>
          rw [Env.bindings_cons_binding] at hget hloans
          have hv₀ : v₀.loanSet ⊆ Λ :=
            hloans (b₀, v₀) (List.mem_cons_self ..)
          have htail : ∀ p ∈ (Env.mk rest U).bindings, p.2.loanSet ⊆ Λ :=
            fun p hp => hloans p (List.mem_cons_of_mem _ hp)
          cases i with
          | zero =>
              rw [List.getElem?_cons_zero, Option.some.injEq,
                Prod.mk.injEq] at hget
              obtain ⟨hb, hv⟩ := hget
              subst hb
              subst hv
              exact ⟨rfl, hsub, EnvSubtypeAux.refl rest (Λ ∪ out.loanSet)⟩
          | succ i =>
              rw [List.getElem?_cons_succ] at hget
              have hunion : Λ ∪ v₀.loanSet = Λ :=
                Finset.union_eq_left.mpr hv₀
              show EnvSubtypeAux D Δ Γ Λ (.binding b₀ v₀ :: rest)
                (.binding b₀ v₀ :: Env.updateElems rest i out)
              refine ⟨rfl, .refl rfl, ?_⟩
              rw [hunion]
              exact ih Λ i b v out hget hsub htail

/-- The old, weaker shape of environment subtyping: the pointwise relation at the
    seed `Ω.loanSet`, recovered from the accumulated form. -/
theorem EnvSubtype.forall₂_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') :
    List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet p.2 p'.2)
      Ω.bindings Ω'.bindings :=
  EnvSubtypeAux.forall₂ (U := Ω.upConstraints) (U' := Ω'.upConstraints)
    Ω.elems Ω'.elems Ω.loanSet Ω.loanSet h.1 Finset.Subset.rfl

/-- Environment subtyping forces the same frame shape. -/
theorem EnvSubtype.frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') : Ω.frames = Ω'.frames :=
  EnvSubtypeAux.frames (U := Ω.upConstraints) (U' := Ω'.upConstraints)
    Ω.elems Ω'.elems Ω.loanSet h.1

namespace ReorgEnd

theorem refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} :
    ReorgEnd D Δ Γ Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd D Δ Γ Ω Ω₁)
    (h₁ : ReorgEnd D Δ Γ Ω₁ Ω') :
    ReorgEnd D Δ Γ Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    ReorgEnd D Δ Γ Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

/-! ### Reorganizations as the closure of the direct rules

The definition layer states `Reorg` as in the reference: one inductive judgement
whose rules include Reorg-Refl and Reorg-Trans. The proofs were written against
an earlier presentation, where `Reorg` was the reflexive-transitive closure of a
judgement `DirectReorg` holding the other rules (with the former freshness
predicate `LftCtx.fresh`, equivalent to `α ∉ Γ`). This section restores that
presentation in the proof layer: `DirectReorg`, the inclusion
`DirectReorg.toReorg`, the conversions `Reorg.toRTG`/`Reorg.ofRTG`, the closure
combinators and the eliminators `Reorg.legacyRec` (on the last step, registered
as the default `induction` eliminator) and `Reorg.headInduction` (on the first
step). -/

/-- The reorganization rules other than Reorg-Refl and Reorg-Trans, with their
    former premises. -/
inductive DirectReorg (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (Γ' : LftCtx) (Ω' : Env) : Prop where
  /- `Reorg-Equiv`: a lifetime context may be replaced by an equivalent one,
     the environment being left untouched. -/
  | equiv :
      BC.LftCtx.Le Γ Γ' →
      BC.LftCtx.Le Γ' Γ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshLifetime : ∀ {α : Lifetime},
      (hfresh : Γ.fresh α) →
      Γ' = Γ.addLive α →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addConstraint : ∀ {α β : Lifetime},
      (hα : LftLive Γ α) →
      (hβ : LftLive Γ β) →
      Γ' = Γ.addConstraint ⟨α, β⟩ →
      Ω' = Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /- `Reorg-CollapseLifetimes`. See `BC.DirectReorg.collapseLifetimes`: `σ`
     collapses the single non-frozen lifetime `α` onto `β` and fixes every
     other lifetime, `Γ ⊢ α = β` keeping the collapse sound. -/
  | collapseLifetimes : ∀ {σ : Lifetime → Lifetime} {α β : Lifetime},
      (hmap : σ α = β) →
      (heq : BC.LftEq Γ (some α) (some β)) →
      α ∉ Γ.frozen →
      (hfixed : ∀ α' ≠ α, σ α' = α') →
      α ∉ Ω.hidden →
      β ∉ Ω.hidden →
      Γ' = BC.LftCtx.substLifetimes σ Γ →
      Ω' = Env.substLifetimes σ Ω →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | substLifetimes : ∀ {σ : Lifetime → Lifetime},
      (hinj : Function.Injective σ) →
      (hfixed : ∀ α ∈ Γ.frozen, σ α = α) →
      BC.LftCtx.substLifetimes σ Γ = Γ' →
      Env.substLifetimes σ Ω = Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | subtype :
      Γ' = Γ →
      EnvSubtype D Δ Γ Ω Ω' →
      Env.AllValidLifetimes Γ Ω' →
      Env.VariantsValid Γ Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-EnlargeCyclicSets -/
  | enlargeCyclicSets :
      EnlargeCyclicSets Γ Ω Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | endLifetimes : ∀ {Α : Finset Lifetime} {Ω_e : Env},
      BC.NoOutliveFrozen Γ Α →
      Env.EndableDying D Δ (Γ.kill Α) Ω →
      Γ' = Γ.kill Α →
      ReorgEnd D Δ (Env.hctx (Γ.kill Α) Ω) Ω Ω_e →
      Ω_e.noLifetimeFor (Γ.kill Α) →
      /- Phase-exit condition: no cycle may be left broken when the phase ends,
         which is exactly the simulation invariant's own requirement. -/
      Ω_e.ClosedCycles →
      Env.EndLifetimes D (Γ.kill Α) Ω_e Ω' →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | freshSymbolic : ∀ {s : SymbolicId} {p : BC.Place} {π : Path}
      {q : Option (SymbolicId × Bool)} {v_lit : Literal},
      s ∉ Ω.symbolicIds →
      Place Γ Ω p .mut (.lit q v_lit) π →
      (q = none ∨ ∃ s₀, q = some (s₀, false)) →
      EnvWrite Ω π (.lit (some (s, true)) v_lit) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseTrue : ∀ {s : SymbolicId} {p p' : BC.Place} {π π' : Path}
      {v : Value} {τ' : BC.Ty} {vis transparent : Bool},
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool true⟩) π →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s true v τ' τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  | addIfThenElseFalse : ∀ {s : SymbolicId} {p p' : BC.Place} {π π' : Path}
      {v : Value} {τ' : BC.Ty} {vis transparent : Bool},
      Place Γ Ω p .immut (.lit (some (s, vis)) ⟨transparent, .bool false⟩) π →
      Place Γ Ω p' .mut v π' →
      BC.Compat D v.toBC τ' →
      τ'.ValidLifetimes Γ →
      τ'.WellFormed D Δ.toBC →
      EnvWrite Ω π' (.ifThenElse s false v τ' τ') Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Fold: fold the constructor application at a place reached with `mut`,
      hiding the lifetimes `γs`, which are removed from `Γ` with outgoing constraints
      moved to `Ω'.up`. -/
  | fold : ∀ {p : BC.Place} {π : Path} {v v' : Value} {γs : List Lifetime}
      {Ω_w : Env} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut v π →
      FoldValue D Δ Γ none γs v v' →
      γs.toFinset ⊆ Γ.live →
      γs.toFinset ∩ Γ.frozen = ∅ →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset) →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ γs.toFinset) →
      EnvWrite Ω π v' Ω_w →
      U = Γ.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter) →
      Ω' = Ω_w.withUp (Ω.upConstraints ∪ U) →
      Γ' = Γ.kill γs.toFinset →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Unfold: unfold a structure at a place reached with `mut`, revealing its
      hidden lifetimes under the fresh names `γs`, renamed in all of `Ω` and restoring
      their upward hidden constraints into `Γ'`. -/
  | unfold : ∀ {p : BC.Place} {π : Path} {T : String} {T_d : BC.TypeDecl}
      {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
      {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {ρ : Lifetime → Lifetime} {Ω_w : Env} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut (.adt T 0 false (some (αs, θ₀)) τs υs ηs ζ φ) π →
      LftDead (Env.hctx Γ Ω) ζ →
      D.HasTypeDecl T T_d →
      T_d.constructors.length = 1 →
      BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset)) →
      ρ = renameMap ηs γs →
      U = (Ω.rename ρ).upConstraints.filter (fun c => c.shorter ∈ γs.toFinset) →
      Γ' = extendUp Γ γs U →
      EnvWrite (Ω.rename ρ) π
        (.adt T 0 true none τs (υs.map (Value.rename ρ)) [] none false) Ω_w →
      Ω' = Ω_w.withUp ((Ω.rename ρ).upConstraints \ U) →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-Forget-MutableBorrow (see `Reorg.forgetMutBorrow`). -/
  | forgetMutBorrow : ∀ {p : BC.Place} {π : Path} {ℓ : LoanId} {β₀ β : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {v₀ : Value} {n : Nat}
      {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
      {H : Finset Lifetime} {Ω_w : Env} {U : Finset BC.LftConstraint},
      Place Γ Ω p .mut (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀) π →
      (hlenPi : Pis.length = γss.length) →
      (hlenγ : γss.length = n) →
      H = γss.flatten.toFinset →
      (hlenv : vs.length = n + 1) →
      (hlenu : us.length = n) →
      (hlenu' : us'.length = n) →
      vs[0] = v₀ →
      (∀ k (hk : k < n),
        vs[k].NoBorrowLoanPath Pis[k] ∧
        Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
        Write vs[k] Pis[k] us'[k] vs[k + 1]) →
      (∀ k (hk : k < n), γss[k] ≠ []) →
      γss.flatten.Nodup →
      H ⊆ Γ.live →
      H ∩ Γ.frozen = ∅ →
      β ∉ H →
      (∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.longer ∉ H) →
      (∀ c ∈ Ω.upConstraints, c.longer ∉ H) →
      EnvWrite Ω π
        (.bot (some (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]))
          (.mutBorrow (some β) τ_p v₀.toBC)) Ω_w →
      U = Γ.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter) →
      Ω' = Ω_w.withUp (Ω.upConstraints ∪ U) →
      Γ' = (Γ.kill H).extendConstraints (U.image (fun c => (⟨β, c.longer⟩ : BC.LftConstraint))) →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-RenameHidden -/
  | renameHidden : ∀ {ρ : Lifetime → Lifetime},
      Function.Injective ρ →
      (∀ α ∈ Γ.lifetimes, ρ α = α) →
      (∀ x v α, (BC.Binder.named x, v) ∈ Ω.bindings →
        α ∈ v.toBC.lifetimes → ρ α = α) →
      Γ' = Γ →
      Ω' = Ω.rename ρ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-EndDeadSharedBorrow -/
  | endDeadShrBorrow : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty},
      EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ none τ) →
      EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'
  /-- Reorg-PinDeadMutableBorrow -/
  | pinDeadMutBorrow : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
      {v_c : Value},
      EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p →
      EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω' →
      Γ' = Γ →
      DirectReorg D Δ Γ Ω Γ' Ω'

section ReorgLegacy

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- A direct rule is a reorganization. -/
theorem DirectReorg.toReorg {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' := by
  cases h with
  | equiv hle hle' hΩ =>
      subst hΩ
      exact .equiv hle hle'
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ hΩ
      exact .freshLifetime (BC.LftCtx.fresh_iff.mp hfresh)
  | addConstraint hα hβ hΓ hΩ =>
      subst hΓ hΩ
      exact .addConstraint hα hβ
  | collapseLifetimes hmap heq hfr hfixed hα hβ hΓ hΩ =>
      subst hΓ hΩ
      exact .collapseLifetimes hmap heq hfr hfixed hα hβ
  | substLifetimes hinj hfixed hΓ hΩ => exact .substLifetimes hinj hfixed hΓ hΩ
  | subtype hΓ hsub hval hvv =>
      subst hΓ
      exact .subtype hsub hval hvv
  | enlargeCyclicSets h hΓ =>
      subst hΓ
      exact .enlargeCyclicSets h
  | endLifetimes hno hend hΓ hre hnl hcc hΩ => exact .endLifetimes hno hend hΓ hre hnl hcc hΩ
  | freshSymbolic hs hp hq hw hΓ =>
      subst hΓ
      exact .freshSymbolic hs hp hq hw
  | addIfThenElseTrue hp hp' hc hv hw hW hΓ =>
      subst hΓ
      exact .addIfThenElseTrue hp hp' hc hv hw hW
  | addIfThenElseFalse hp hp' hc hv hw hW hΓ =>
      subst hΓ
      exact .addIfThenElseFalse hp hp' hc hv hw hW
  | fold hp hf hl hfr hc hup hw hU hΩ hΓ => exact .fold hp hf hl hfr hc hup hw hU hΩ hΓ
  | unfold hp hd hT h1 hfr hρ hU hΓ hw hΩ => exact .unfold hp hd hT h1 hfr hρ hU hΓ hw hΩ
  | forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne hnd hl hfr hβ hc hup hw
      hU hΩ hΓ =>
      exact .forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne hnd hl hfr hβ
        hc hup hw hU hΩ hΓ
  | renameHidden hinj hfix hnamed hΓ hΩ =>
      subst hΓ
      exact .renameHidden hinj hfix hnamed hΩ
  | endDeadShrBorrow hr hw hΓ =>
      subst hΓ
      exact .endDeadShrBorrow hr hw
  | pinDeadMutBorrow hr hs hw hΓ =>
      subst hΓ
      exact .pinDeadMutBorrow hr hs hw

/-- The reflexive-transitive closure of the direct rules, on pairs. -/
abbrev DirectReorgRTG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (Γ' : LftCtx)
    (Ω' : Env) : Prop :=
  Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2)
    (Γ, Ω) (Γ', Ω')

/-- A reorganization is a sequence of direct rules. -/
theorem Reorg.toRTG {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') :
    DirectReorgRTG D Δ Γ Ω Γ' Ω' := by
  induction h using Reorg.rec with
  | refl => exact .refl
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | equiv hle hle' => exact .single (.equiv hle hle' rfl)
  | freshLifetime hfresh => exact .single (.freshLifetime (BC.LftCtx.fresh_iff.mpr hfresh) rfl rfl)
  | addConstraint hα hβ => exact .single (.addConstraint hα hβ rfl rfl)
  | collapseLifetimes hmap heq hfr hfixed hα hβ =>
      exact .single (.collapseLifetimes hmap heq hfr hfixed hα hβ rfl rfl)
  | substLifetimes hinj hfixed hΓ hΩ => exact .single (.substLifetimes hinj hfixed hΓ hΩ)
  | subtype hsub hval hvv => exact .single (.subtype rfl hsub hval hvv)
  | enlargeCyclicSets h => exact .single (.enlargeCyclicSets h rfl)
  | endLifetimes hno hend hΓ hre hnl hcc hΩ =>
      exact .single (.endLifetimes hno hend hΓ hre hnl hcc hΩ)
  | freshSymbolic hs hp hq hw => exact .single (.freshSymbolic hs hp hq hw rfl)
  | addIfThenElseTrue hp hp' hc hv hw hW =>
      exact .single (.addIfThenElseTrue hp hp' hc hv hw hW rfl)
  | addIfThenElseFalse hp hp' hc hv hw hW =>
      exact .single (.addIfThenElseFalse hp hp' hc hv hw hW rfl)
  | fold hp hf hl hfr hc hup hw hU hΩ hΓ => exact .single (.fold hp hf hl hfr hc hup hw hU hΩ hΓ)
  | unfold hp hd hT h1 hfr hρ hU hΓ hw hΩ => exact .single (.unfold hp hd hT h1 hfr hρ hU hΓ hw hΩ)
  | forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne hnd hl hfr hβ hc hup hw
      hU hΩ hΓ =>
      exact .single (.forgetMutBorrow hp hlenPi hlenγ hH hlenv hlenu hlenu' h0 hsteps hne hnd
        hl hfr hβ hc hup hw hU hΩ hΓ)
  | renameHidden hinj hfix hnamed hΩ => exact .single (.renameHidden hinj hfix hnamed rfl hΩ)
  | endDeadShrBorrow hr hw => exact .single (.endDeadShrBorrow hr hw rfl)
  | pinDeadMutBorrow hr hs hw => exact .single (.pinDeadMutBorrow hr hs hw rfl)

/-- A sequence of direct rules is a reorganization. -/
theorem Reorg.ofRTG {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : DirectReorgRTG D Δ Γ Ω Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' := by
  have key : ∀ (t : LftCtx × Env), Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) (Γ, Ω) t →
      Reorg D Δ Γ Ω t.1 t.2 := by
    intro t hr
    induction hr with
    | refl => exact .refl
    | tail _ hbc ih => exact .trans ih hbc.toReorg
  exact key (Γ', Ω') h

theorem Reorg.iff_RTG {Γ Γ' : LftCtx} {Ω Ω' : Env} :
    Reorg D Δ Γ Ω Γ' Ω' ↔ DirectReorgRTG D Δ Γ Ω Γ' Ω' :=
  ⟨Reorg.toRTG, Reorg.ofRTG⟩

theorem Reorg.single {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : DirectReorg D Δ Γ Ω Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  h.toReorg

theorem Reorg.tail {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env} (h : Reorg D Δ Γ Ω Γ₁ Ω₁)
    (hd : DirectReorg D Δ Γ₁ Ω₁ Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  .trans h hd.toReorg

theorem Reorg.head {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env} (hd : DirectReorg D Δ Γ Ω Γ₁ Ω₁)
    (h : Reorg D Δ Γ₁ Ω₁ Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  .trans hd.toReorg h

/-- Induction on a reorganization, on its last direct step. -/
@[induction_eliminator]
theorem Reorg.legacyRec {Γ : LftCtx} {Ω : Env}
    {motive : (Γ' : LftCtx) → (Ω' : Env) → Reorg D Δ Γ Ω Γ' Ω' → Prop}
    (refl : motive Γ Ω .refl)
    (tail : ∀ {Γ₁ Γ' : LftCtx} {Ω₁ Ω' : Env} (h : Reorg D Δ Γ Ω Γ₁ Ω₁)
      (hd : DirectReorg D Δ Γ₁ Ω₁ Γ' Ω'), motive Γ₁ Ω₁ h → motive Γ' Ω' (h.tail hd))
    {Γ' : LftCtx} {Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') : motive Γ' Ω' h := by
  have key : ∀ (t : LftCtx × Env) (hr : Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) (Γ, Ω) t),
      motive t.1 t.2 (Reorg.ofRTG hr) := by
    intro t hr
    induction hr with
    | refl => exact refl
    | @tail b c hab hbc ih => exact tail (Reorg.ofRTG hab) hbc ih
  exact key (Γ', Ω') h.toRTG

/-- Induction on a reorganization, on its first direct step. -/
theorem Reorg.headInduction {Γ' : LftCtx} {Ω' : Env}
    {motive : (Γ : LftCtx) → (Ω : Env) → Reorg D Δ Γ Ω Γ' Ω' → Prop}
    (refl : motive Γ' Ω' .refl)
    (head : ∀ {Γ Γ₁ : LftCtx} {Ω Ω₁ : Env} (hd : DirectReorg D Δ Γ Ω Γ₁ Ω₁)
      (h : Reorg D Δ Γ₁ Ω₁ Γ' Ω'), motive Γ₁ Ω₁ h → motive Γ Ω (Reorg.head hd h))
    {Γ : LftCtx} {Ω : Env} (h : Reorg D Δ Γ Ω Γ' Ω') : motive Γ Ω h := by
  have key : ∀ (s : LftCtx × Env) (hr : Relation.ReflTransGen
      (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s (Γ', Ω')),
      motive s.1 s.2 (Reorg.ofRTG hr) := by
    intro s hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact refl
    | head hab hbc ih => exact head hab (Reorg.ofRTG hbc) ih
  exact key (Γ, Ω) h.toRTG

end ReorgLegacy

end BorrowCheck.LLBCA

end
