/-
  BorrowCheck.LLBCA.Proofs.RetargetBotTargets — LLBCα subtyping keeps the bottoms holding a
  value.

  No subtyping rule discards a `⊥(v₀, τ)`: Subtype-Bot-Bot-Value keeps it with `v₀ ⊑ v'₀`,
  Subtype-Bot only wraps the target, the Dead-Left rules drop a wrapper but keep its content,
  and the Right rules add a wrapper. Used to transport the bottom roots of
  `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) across a
  retargeting.
-/
module

public import BorrowCheck.LLBCA.Proofs.RetargetLinks

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Lean-only: every bottom holding a value `v₀` read in `source` has an image read in
    `target`, a bottom holding a value reached from `v₀` by subtyping steps in `Γx`. -/
structure Value.BotTargets (D : BC.DeclCtx) (Δ : TyVarCtx) (Γx : BC.ExtLftCtx)
    (source target : Value) : Prop where
  read : ∀ {Q : PathElems} {v₀ : Value} {τ : BC.Value}, Read source Q (.bot (some v₀) τ) →
    ∃ Q' v'₀ τ', Read target Q' (.bot (some v'₀) τ') ∧
      Relation.ReflTransGen (fun a b => ∃ Α Λ, Subtype D Δ Γx Α Λ a b) v₀ v'₀

namespace Value.BotTargets

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}

theorem refl {v : Value} : Value.BotTargets D Δ Γx v v :=
  ⟨fun {Q} {v₀} {τ} hr => ⟨Q, v₀, τ, hr, .refl⟩⟩

theorem trans {v₀ v₁ v₂ : Value} (h₀₁ : Value.BotTargets D Δ Γx v₀ v₁)
    (h₁₂ : Value.BotTargets D Δ Γx v₁ v₂) : Value.BotTargets D Δ Γx v₀ v₂ := by
  constructor
  intro Q w τ hr
  obtain ⟨Q₁, w₁, τ₁, hr₁, hs₁⟩ := h₀₁.read hr
  obtain ⟨Q₂, w₂, τ₂, hr₂, hs₂⟩ := h₁₂.read hr₁
  exact ⟨Q₂, w₂, τ₂, hr₂, hs₁.trans hs₂⟩

/-- The structural case: a bottom root of `source` has an image root in `target`, and every
    child of `source` has a child of `target` at the same projection. -/
theorem children {source target : Value}
    (hroot : ∀ v₀ τ, source = .bot (some v₀) τ → ∃ v'₀ τ', target = .bot (some v'₀) τ' ∧
      Relation.ReflTransGen (fun a b => ∃ Α Λ, Subtype D Δ Γx Α Λ a b) v₀ v'₀)
    (hchild : ∀ e c, source.childAt e = some c →
      ∃ c', target.childAt e = some c' ∧ Value.BotTargets D Δ Γx c c') :
    Value.BotTargets D Δ Γx source target := by
  constructor
  intro Q v₀ τ hr
  cases Q with
  | nil =>
      have hw := Read.det hr (.base rfl rfl)
      obtain ⟨v'₀, τ', rfl, hs⟩ := hroot v₀ τ hw.symm
      exact ⟨[], v'₀, τ', .base rfl rfl, hs⟩
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hbt⟩ := hchild e c hc
      obtain ⟨Q', v'₀, τ', hr', hs⟩ := hbt.read hrc
      exact ⟨e :: Q', v'₀, τ', Read.cons_iff.mpr ⟨c', hc', hr'⟩, hs⟩

/-- A wrapper of `source` removed by subtyping (the Dead-Left rules): its only child is
    entered by `loan`. -/
theorem dropLeft {source child target : Value}
    (hk : ∀ v₀ τ, source ≠ .bot (some v₀) τ)
    (hc : source.childAt .loan = some child)
    (honly : ∀ e c, source.childAt e = some c → e = .loan)
    (h : Value.BotTargets D Δ Γx child target) :
    Value.BotTargets D Δ Γx source target := by
  constructor
  intro Q v₀ τ hr
  cases Q with
  | nil =>
      have hw := Read.det hr (.base rfl rfl)
      exact (hk v₀ τ hw.symm).elim
  | cons e Q =>
      obtain ⟨c, hc', hrc⟩ := Read.cons_iff.mp hr
      have he := honly e c hc'
      subst he
      rw [hc] at hc'
      cases hc'
      exact h.read hrc

/-- A wrapper added around the target by subtyping (Subtype-Bot, the Right rules). -/
theorem addRight {source child target : Value} {e : PathElem}
    (hc : target.childAt e = some child)
    (h : Value.BotTargets D Δ Γx source child) :
    Value.BotTargets D Δ Γx source target := by
  constructor
  intro Q v₀ τ hr
  obtain ⟨Q', v'₀, τ', hr', hs⟩ := h.read hr
  exact ⟨e :: Q', v'₀, τ', Read.cons_iff.mpr ⟨child, hc, hr'⟩, hs⟩

/-- Componentwise case (tuples, ADT values): the children are the fields. -/
theorem fields {source target : Value} {vs vs' : List Value}
    (hroot : ∀ v₀ τ, source ≠ .bot (some v₀) τ)
    (hsrc : ∀ e c, source.childAt e = some c → ∃ i, e = .field i ∧ vs[i]? = some c)
    (htgt : ∀ i, target.childAt (.field i) = vs'[i]?)
    (hlen : vs.length = vs'.length)
    (h : ∀ i (hi : i < vs.length), Value.BotTargets D Δ Γx vs[i] vs'[i]) :
    Value.BotTargets D Δ Γx source target := by
  refine Value.BotTargets.children (fun v₀ τ hs => (hroot v₀ τ hs).elim) ?_
  intro e c hc
  obtain ⟨i, rfl, hi⟩ := hsrc e c hc
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨vs'[i]'(hlen ▸ hlt), ?_, h i hlt⟩
  rw [htgt i]
  exact List.getElem?_eq_getElem _

/-- Single-child case: the only child of `source` is at `e₀`, and `target` has a child
    there. -/
theorem child {source target c c' : Value} (e₀ : PathElem)
    (hroot : ∀ v₀ τ, source ≠ .bot (some v₀) τ)
    (hsrc : ∀ e c₁, source.childAt e = some c₁ → e = e₀ ∧ c₁ = c)
    (htgt : target.childAt e₀ = some c')
    (h : Value.BotTargets D Δ Γx c c') :
    Value.BotTargets D Δ Γx source target := by
  refine Value.BotTargets.children (fun v₀ τ hs => (hroot v₀ τ hs).elim) ?_
  intro e c₁ hc
  obtain ⟨rfl, rfl⟩ := hsrc e c₁ hc
  exact ⟨c', htgt, h⟩

/-- Leaf case: `source` is not a bottom holding a value and has no child. -/
theorem leaf {source target : Value}
    (hroot : ∀ v₀ τ, source ≠ .bot (some v₀) τ)
    (hsrc : ∀ e c, source.childAt e = some c → False) :
    Value.BotTargets D Δ Γx source target :=
  Value.BotTargets.children (fun v₀ τ hs => (hroot v₀ τ hs).elim)
    fun e c hc => (hsrc e c hc).elim

end Value.BotTargets

/-- **LLBCα subtyping keeps the bottoms holding a value**, with subtyped contents. -/
theorem Subtype.botTargets {D : BC.DeclCtx} {Δ : TyVarCtx} {Γx : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γx Α Λ v v') : Value.BotTargets D Δ Γx v v' := by
  induction hsub with
  | refl heq =>
      subst heq
      exact Value.BotTargets.refl
  | transRule _ _ ih₀₁ ih₁₂ => exact ih₀₁.trans ih₁₂
  | literalValue =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      subst_vars
      refine Value.BotTargets.child .deref (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      subst_vars
      refine Value.BotTargets.child .cycle (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | cycle => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrBorrow =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutLoan =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutLoan =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanDeadLeft =>
      rename_i v v' v_inner α₀ α τ_f τ_s vl hv _ hlen h0 hn _ _ ih
      subst hv
      have hchain : ∀ k (hk : k < vl.length), Value.BotTargets D Δ Γx vl[0] vl[k] := by
        intro k
        induction k with
        | zero => exact fun _ => Value.BotTargets.refl
        | succ k ihk =>
            intro hk
            exact Value.BotTargets.trans (ihk (by omega)) (ih k (by omega))
      have hall : Value.BotTargets D Δ Γx vl[0] vl[(τ_f :: τ_s).length] :=
        hchain _ (by omega)
      rw [h0, hn] at hall
      refine Value.BotTargets.dropLeft (fun _ _ h => by cases h) rfl ?_ hall
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoanDeadLeft =>
      subst_vars
      refine Value.BotTargets.dropLeft (fun _ _ h => by cases h) rfl ?_ ‹_›
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resBorrow =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResBorrow =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowLeft =>
      subst_vars
      refine Value.BotTargets.dropLeft (fun _ _ h => by cases h) rfl ?_ ‹_›
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrowRight =>
      subst_vars
      exact Value.BotTargets.addRight (e := .loan) rfl Value.BotTargets.refl
  | resLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanLeft =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoanRight =>
      subst_vars
      exact Value.BotTargets.addRight (e := .loan) rfl Value.BotTargets.refl
  | ghost =>
      subst_vars
      refine Value.BotTargets.child .loan (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | loan => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | box =>
      subst_vars
      refine Value.BotTargets.child .deref (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | deref => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | fnPtr =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot =>
      subst_vars
      exact Value.BotTargets.addRight (e := .bot) rfl ‹_›
  | botBotEmpty =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | botBotValue hv hv' _ hinner _ _ ih =>
      subst hv hv'
      refine Value.BotTargets.children ?_ ?_
      · intro v₀ τ hs
        simp only [Value.bot.injEq, Option.some.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        exact ⟨_, _, rfl, .single ⟨_, _, hinner⟩⟩
      · intro e c hc
        cases e with
        | bot =>
            cases hc
            exact ⟨_, rfl, ih⟩
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoanDeadLeft hv _ _ ih =>
      subst hv
      refine Value.BotTargets.dropLeft (fun _ _ h => by cases h) rfl ?_ ih
      intro e c hc
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoanRight =>
      subst_vars
      exact Value.BotTargets.addRight (e := .loan) rfl ‹_›
  | fakeMutLoanRight =>
      subst_vars
      exact Value.BotTargets.addRight (e := .loan) rfl ‹_›
  | shrLoanRight =>
      subst_vars
      exact Value.BotTargets.addRight (e := .loan) rfl ‹_›
  | tuple =>
      rename_i vs vs' hs ht hlen _ ih
      subst hs ht
      refine Value.BotTargets.fields (vs := vs) (vs' := vs') (fun _ _ h => by cases h) ?_
        (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt =>
      rename_i T n cons cons' αs? αs'? τs τs' vs vs' ηs hs ht _ _ _ _ _ hlen _ _ ih
      subst hs ht
      refine Value.BotTargets.fields (vs := vs) (vs' := vs') (fun _ _ h => by cases h) ?_
        (fun _ => rfl) hlen ih
      intro e c hc
      cases e with
      | field i => exact ⟨i, rfl, hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | symbolicElim =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | symbolicSubtype =>
      subst_vars
      refine Value.BotTargets.leaf (fun _ _ h => by cases h) ?_
      intro e c hc
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse =>
      subst_vars
      refine Value.BotTargets.child .ifThenElse (fun _ _ h => by cases h) ?_ rfl ‹_›
      intro e c hc
      cases e with
      | ifThenElse => exact ⟨rfl, (Option.some.inj hc).symm⟩
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc

/-- Subtyping steps in `ext(Γ)` are `SubtypeSteps`. -/
theorem SubtypeSteps.of_reflTransGen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value}
    (h : Relation.ReflTransGen (fun a b => ∃ Α Λ, Subtype D Δ (.ext Γ) Α Λ a b) a b) :
    SubtypeSteps D Δ Γ a b := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
      obtain ⟨Α, Λ, hs⟩ := hbc
      exact .trans ih (.step hs)

end BorrowCheck.LLBCA

end
