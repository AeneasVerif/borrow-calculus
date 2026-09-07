module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.ToBC
public import BorrowCheck.LLBCA.Proofs.Subtyping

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

@[simp] theorem Env.frames_nil : (Env.mk []).frames = [] := rfl

@[simp] theorem Env.frames_cons_binding (b : TypedBinder) (v : Value)
    (rest : List EnvElem) :
    (Env.mk (.binding b v :: rest)).frames = false :: (Env.mk rest).frames := rfl

@[simp] theorem Env.frames_cons_frame (rest : List EnvElem) :
    (Env.mk (.frame :: rest)).frames = true :: (Env.mk rest).frames := rfl

@[simp] theorem Env.frames_pushFrame (Ω : Env) :
    Ω.pushFrame.frames = true :: Ω.frames := rfl

@[simp] theorem Env.frames_consAnon (v : Value) (Ω : Env) :
    (Env.consAnon v Ω).frames = false :: Ω.frames := rfl

@[simp] theorem Env.frames_pushAnon (Ω : Env) (τ : BC.Value) (v : Value) :
    (Env.pushAnon Ω τ v).frames = false :: Ω.frames := rfl

/-- `Env.update` rewrites the value stored at one binding position and moves no
    element, so it leaves the frame shape alone. -/
@[simp] theorem Env.frames_update : ∀ (Ω : Env) (i : Nat) (v : Value),
    (Ω.update i v).frames = Ω.frames
  | ⟨[]⟩, _, _ => rfl
  | ⟨.frame :: rest⟩, i, v =>
      congrArg (fun l => true :: l) (Env.frames_update ⟨rest⟩ i v)
  | ⟨.binding _ _ :: _⟩, 0, _ => rfl
  | ⟨.binding _ _ :: rest⟩, i + 1, v =>
      congrArg (fun l => false :: l) (Env.frames_update ⟨rest⟩ i v)

/-- Mapping the elements with a function that sends a binding to a binding and a
    `Frame` to a `Frame` preserves the frame shape. Every pointwise
    transformation of an environment (`Env.substLifetimes`,
    `Env.endHardShrBorrows`, `Env.dropDeadHidden`) is of that shape. -/
theorem Env.frames_map (f : EnvElem → EnvElem)
    (hbinding : ∀ (b : TypedBinder) (v : Value),
      ∃ b' v', f (.binding b v) = .binding b' v')
    (hframe : f .frame = .frame) (Ω : Env) :
    (Env.mk (Ω.elems.map f)).frames = Ω.frames := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              show (Env.mk (f .frame :: rest.map f)).frames =
                true :: (Env.mk rest).frames
              rw [hframe, Env.frames_cons_frame, ih]
          | binding b v =>
              obtain ⟨b', v', hf⟩ := hbinding b v
              show (Env.mk (f (.binding b v) :: rest.map f)).frames =
                false :: (Env.mk rest).frames
              rw [hf, Env.frames_cons_binding, ih]

/-- The current frame holds no `Frame` of its own, so its shape is determined by
    how many bindings it has. -/
theorem Env.frames_curFrame (Ω : Env) :
    Ω.curFrame.frames = List.replicate Ω.curFrame.bindings.length false := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              show false :: (Env.mk rest).curFrame.frames =
                List.replicate ((b, v) :: (Env.mk rest).curFrame.bindings).length
                  false
              rw [ih]
              rfl

/-- The frame-shape counterpart of `Env.bindings_eq_curFrame_append`. -/
theorem Env.frames_curFrame_append (Ω : Env) :
    Ω.curFrame.frames ++ Ω.afterCurFrame.frames = Ω.frames := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              show (false :: (Env.mk rest).curFrame.frames) ++
                (Env.mk rest).afterCurFrame.frames =
                  false :: (Env.mk rest).frames
              rw [List.cons_append, ih]

/-- Replacing the current frame by a list of the same length keeps the frame
    shape: `Env.withCurFrame` writes bindings only and keeps every outer frame
    verbatim. This is what lets `Reorg-Subtype`'s retargeting, which rewrites the
    current frame, produce an `EnvSubtype`. -/
theorem Env.frames_withCurFrame (Ω : Env) (bl : List (TypedBinder × Value))
    (h : bl.length = Ω.curFrame.bindings.length) :
    (Ω.withCurFrame bl).frames = Ω.frames := by
  have hcur : (Ω.withCurFrame bl).curFrame.frames =
      List.replicate bl.length false := by
    rw [Env.frames_curFrame, Env.curFrame_bindings_withCurFrame]
  rw [← (Ω.withCurFrame bl).frames_curFrame_append, ← Ω.frames_curFrame_append,
    hcur, Env.afterCurFrame_withCurFrame, Env.frames_curFrame, h]

/-- Every binding of an outer frame is a binding of the environment. -/
theorem Env.mem_bindings_of_mem_outFrames {Ω : Env} {p : TypedBinder × Value}
    (hp : p ∈ Ω.outFrames.bindings) : p ∈ Ω.bindings := by
  rw [Ω.bindings_eq_curFrame_append]
  rw [Ω.outFrames_bindings] at hp
  exact List.mem_append_right _ hp

@[simp] theorem Env.outFrames_cons_frame (rest : List EnvElem) :
    (Env.mk (.frame :: rest)).outFrames = Env.mk rest := rfl

@[simp] theorem Env.outFrames_cons_binding (b : TypedBinder) (v : Value)
    (rest : List EnvElem) :
    (Env.mk (.binding b v :: rest)).outFrames = (Env.mk rest).outFrames := rfl

/-- The frame shape decides where the outer frames begin, so a pointwise
    relation between two environments of the same shape restricts to their outer
    frames. This is what lets an element-by-element lifting — `EnvSubtype`,
    `Env.EndLifetimes` — transport the *outer frames are frozen* invariant. -/
theorem Env.forall₂_outFrames_bindings
    {P : TypedBinder × Value → TypedBinder × Value → Prop} :
    ∀ (el el' : List EnvElem),
      (Env.mk el).frames = (Env.mk el').frames →
      List.Forall₂ P (Env.mk el).bindings (Env.mk el').bindings →
      List.Forall₂ P (Env.mk el).outFrames.bindings
        (Env.mk el').outFrames.bindings := by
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
theorem Env.loanSet_subset_of_mem_bindings {Ω : Env} {p : TypedBinder × Value}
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
theorem EnvSubtypeAux.frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (el el' : List EnvElem) (Λ : Finset LoanId),
      EnvSubtypeAux D Δ Γ Λ el el' →
      (Env.mk el).frames = (Env.mk el').frames := by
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
theorem EnvSubtypeAux.forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (el el' : List EnvElem) (Λ₀ Λ : Finset LoanId),
      EnvSubtypeAux D Δ Γ Λ el el' → Λ₀ ⊆ Λ →
      List.Forall₂
        (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ Λ₀ p.2 p'.2)
        (Env.mk el).bindings (Env.mk el').bindings := by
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
theorem EnvSubtypeAux.update {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (el : List EnvElem) (Λ : Finset LoanId) (i : Nat) (b : TypedBinder)
      (v out : Value),
      (Env.mk el).bindings[i]? = some (b, v) →
      Subtype D Δ Γ ∅ Λ v out →
      (∀ p ∈ (Env.mk el).bindings, p.2.loanSet ⊆ Λ) →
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
          have htail : ∀ p ∈ (Env.mk rest).bindings, p.2.loanSet ⊆ Λ :=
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
theorem EnvSubtype.forall₂ {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') :
    List.Forall₂
      (fun p p' => p.1 = p'.1 ∧ Subtype D Δ Γ ∅ Ω.loanSet p.2 p'.2)
      Ω.bindings Ω'.bindings :=
  EnvSubtypeAux.forall₂ Ω.elems Ω'.elems Ω.loanSet Ω.loanSet h
    Finset.Subset.rfl

/-- Environment subtyping forces the same frame shape. -/
theorem EnvSubtype.frames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') : Ω.frames = Ω'.frames :=
  EnvSubtypeAux.frames Ω.elems Ω'.elems Ω.loanSet h

namespace ReorgEnd

theorem refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    ReorgEnd D Δ Γ Alpha Ω Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₁ Ω' : Env}
    (h₀ : ReorgEnd D Δ Γ Alpha Ω Ω₁)
    (h₁ : ReorgEnd D Δ Γ Alpha Ω₁ Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω' : Env}
    (h : DirectReorgEnd D Δ Γ Alpha Ω Ω') :
    ReorgEnd D Δ Γ Alpha Ω Ω' :=
  Relation.ReflTransGen.single h

end ReorgEnd

namespace Reorg

theorem refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} : Reorg D Δ Γ Ω Γ Ω :=
  Relation.ReflTransGen.refl

theorem trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ Γ' : LftCtx} {Ω Ω₁ Ω' : Env}
    (h₀ : Reorg D Δ Γ Ω Γ₁ Ω₁) (h₁ : Reorg D Δ Γ₁ Ω₁ Γ' Ω') :
    Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.trans h₀ h₁

theorem single {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    (h : DirectReorg D Δ Γ Ω Γ' Ω') : Reorg D Δ Γ Ω Γ' Ω' :=
  Relation.ReflTransGen.single h

end Reorg

/-- Ending a lifetime group preserves convertibility to BC: the rules keep the
    constructor index and the `cons` flag of every ADT sub-value. -/
theorem Value.EndLifetimes.consIndexed {D : BC.DeclCtx} {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes D Alpha v' → v.ConsIndexed → v'.ConsIndexed := by
  intro v v' hend
  induction hend with
  | lit hs ho => intro _; subst_vars; trivial
  | var hs ho _ _ => intro _; subst_vars; trivial
  | tuple hs ho hlen _ ih =>
      intro h
      subst_vars
      refine Values.ConsIndexed.of_get _ (fun i hi => ?_)
      exact ih i (by omega) (Values.ConsIndexed.get h i (by omega))
  | mutLoan hs ho _ _ _ => intro _; subst_vars; trivial
  | mutBorrow hs ho _ _ ih => intro h; subst_vars; exact ih h
  | deadMutBorrowNone hs ho _ _ => intro _; subst_vars; trivial
  | deadMutBorrowSome hs ho _ _ _ _ => intro _; subst_vars; trivial
  | cyclicMutLoan hs ho _ _ _ => intro _; subst_vars; trivial
  | cyclicMutBorrow hs ho _ _ _ _ => intro _; subst_vars; trivial
  | virtualMutLoan hs ho _ _ _ _ _ => intro _; subst_vars; trivial
  | fakeMutLoan hs ho _ ih => intro h; subst_vars; exact ih h
  | shrLoan hs ho _ ih => intro h; subst_vars; exact ih h
  | shrBorrow hs ho _ _ => intro _; subst_vars; trivial
  | deadShrBorrowNone hs ho _ => intro _; subst_vars; trivial
  | deadShrBorrowSome hs ho _ _ _ => intro _; subst_vars; trivial
  | box hs ho _ ih => intro h; subst_vars; exact ih h
  | adt hs ho hlenτ _ hlenυ _ ih =>
      intro h
      subst_vars
      intro hc
      obtain ⟨hn, hυ⟩ := h hc
      refine ⟨hn, Values.ConsIndexed.of_get _ (fun k hk => ?_)⟩
      exact ih k (by omega) (Values.ConsIndexed.get hυ k (by omega))
  | botNone hs ho _ => intro _; subst_vars; trivial
  | botSome hs ho _ _ _ => intro _; subst_vars; trivial

end BorrowCheck.LLBCA

end
