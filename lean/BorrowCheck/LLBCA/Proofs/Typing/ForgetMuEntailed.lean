module

public import BorrowCheck.LLBCA.Proofs.Typing.HiddenConeMono
public import BorrowCheck.BC.Proofs.ExtMuEntailed

@[expose] public section

/-! # An entailed innermost forgotten borrow in LLBCα forgettability

LLBCα forgettability at `μ^?` consults `μ^?` only through the assumptions `μ^? ≤ η⃗` (and
`μ^? ≤ γ⃗`) of Forgettable-Adt and through the BC leaves (`chain_forget`, ExtForgettable-Cons-
Exists); the borrow rules reset it. When the context entails `μ^? ≤ x` for every lifetime the
derivation may assume above `μ^?` (the hidden lifetimes of the value, the binding budget and the
bindable lifetimes of the context), the derivation is one at `μ^? = ∅`, in the same context.
Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `chain_forget` at an entailed `μ^?` is `chain_forget` at `∅`. -/
theorem chainForget.mu_none_of_le {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (hU : ∀ x ∈ U, BC.LftLe Γ.ctx μ (some x)) (hX : ∀ x ∈ Γ.exists, BC.LftLe Γ.ctx μ (some x))
    (h : chainForget D Δ Γ μ Α U inside τ) : chainForget D Δ Γ none Α U inside τ := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  refine ⟨Y₁, X, τ', hY, hc, hch, BC.ExtForgettable.mu_none_of_le (fun γ hγ => ?_) hf⟩
  rcases Finset.mem_union.mp hγ with hγ | hγ
  · exact hX γ hγ
  · exact hU γ (Multiset.mem_of_le ((Multiset.le_add_left _ _).trans hY) (Finset.mem_val.mpr hγ))

/-- **LLBCα forgettability at an entailed `μ^?` is forgettability at `∅`**: when the context
    entails `μ^? ≤ x` for every `x ∈ E`, and the budget, the hidden lifetimes of the value and the
    bindable lifetimes of the context lie in `E`. The fields of a folded ADT value move from
    `Γ ∪ {μ^? ≤ η⃗}` to the equivalent `Γ ∪ {∅ ≤ η⃗}`; the contents of borrows keep their own
    `μ^?`. -/
theorem ForgettableU.mu_none_of_le {Δ : TyVarCtx} {E : Finset Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} {v : Value} (hf : ForgettableU D Δ Γ μ Α Y U inside v) :
    (∀ x ∈ E, BC.LftLe Γ.ctx μ (some x)) → (∀ x ∈ Γ.exists, x ∈ E) → U ≤ Y →
      (∀ x ∈ Y, x ∈ E) → (∀ x ∈ v.hiddenOf, x ∈ E) →
      ForgettableU D Δ Γ none Α Y U inside v := by
  induction hf with
  | var hv ht => exact fun _ _ _ _ _ => .var hv ht
  | lit hv => exact fun _ _ _ _ _ => .lit hv
  | deadMutBorrow hv hnf => exact fun _ _ _ _ _ => .deadMutBorrow hv hnf
  | mutLoan hv hbc =>
      intro hE hX hUY hY _
      exact .mutLoan hv (hbc.mu_none_of_le (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx)))
        (fun x hx => hE x (hX x hx)))
  | cyclicMutLoan hv hbc =>
      intro hE hX hUY hY _
      exact .cyclicMutLoan hv (hbc.mu_none_of_le
        (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
  | cyclicMutBorrow hv hY₁ hcs hch hfv _ =>
      exact fun _ _ _ _ _ => .cyclicMutBorrow hv hY₁ hcs hch hfv
  | virtualMutLoan hv hbc _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .virtualMutLoan rfl (hbc.mu_none_of_le
          (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
        (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | fakeMutLoan hv hallow _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .fakeMutLoan rfl hallow (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | shrLoan hv hvis _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .shrLoan rfl hvis (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | shrBorrow hv => exact fun _ _ _ _ _ => .shrBorrow hv
  | deadShrBorrow hv => exact fun _ _ _ _ _ => .deadShrBorrow hv
  | resBorrow hv hbcT hbcF =>
      intro hE hX hUY hY _
      have hU := fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))
      have hX' := fun x hx => hE x (hX x hx)
      exact .resBorrow hv (fun h => (hbcT h).mu_none_of_le hU hX')
        (fun h => (hbcF h).mu_none_of_le hU hX')
  | activatedResBorrow hv hbc _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .activatedResBorrow rfl (hbc.mu_none_of_le
          (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
        (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | cyclicResBorrow hv hbc =>
      intro hE hX hUY hY _
      exact .cyclicResBorrow hv (hbc.mu_none_of_le
        (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
  | resLoan hv hY₁ hcs hch hnf hfc hbc _ =>
      intro hE hX hUY hY _
      exact .resLoan hv hY₁ hcs hch hnf hfc (hbc.mu_none_of_le
        (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
  | activatedResLoan hv hnf hbc _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .activatedResLoan rfl hnf (hbc.mu_none_of_le
          (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
        (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | ghost hv _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .ghost rfl (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .loan) rfl hvE))
  | cyclicResLoan hv hbc =>
      intro hE hX hUY hY _
      exact .cyclicResLoan hv (hbc.mu_none_of_le
        (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx)))
  | box hv _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .box rfl (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .deref) rfl hvE))
  | bot hv => exact fun _ _ _ _ _ => .bot hv
  | fnPtr hv => exact fun _ _ _ _ _ => .fnPtr hv
  | tuple hv hlenY hsum hfund hlenU hsumU hUs _ ih =>
      intro hE hX hUY hY hvE
      subst hv
      refine .tuple rfl hlenY hsum hfund hlenU hsumU hUs (fun i hi hi' hi'' => ?_)
      exact ih i hi hi' hi'' hE hX (hUs i hi'' hi')
        (fun x hx => hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hi') hsum) hx))
        (Value.hiddenOf_child_sub (u := .tuple _) (e := .field i)
          (List.getElem?_eq_getElem hi) hvE)
  | mutBorrow hv hY₁ hcs hch hnf hfv _ =>
      exact fun _ _ _ _ _ => .mutBorrow hv hY₁ hcs hch hnf hfv
  | @adt Γ μ₀ _ _ _ _ _ _ _ _ cons _ _ _ ηs γs _ Ys Us hv hd hshape hlenτ hm hlenvs hclause hnil hγ
      hγcs hΓ₁ hlenY hlenU hconsY hnconsY hUs _ ih =>
      intro hE hX hUY hY hvE
      subst hv hΓ₁
      have hηs : ∀ η ∈ ηs, η ∈ E := fun η hη => hvE η (by
        simp only [Value.hiddenOf, Value.hiddenAdt, Multiset.mem_add, Finset.mem_val,
          Finset.mem_union, List.mem_toFinset]
        exact Or.inl (Or.inr hη))
      have hγE : ∀ γ ∈ γs, γ ∈ E := by
        intro γ hγ'
        cases hcons : cons
        case false =>
          rw [hnil hcons] at hγ'
          exact absurd hγ' List.not_mem_nil
        case true =>
          exact hY γ (Multiset.mem_of_le hUY (Multiset.mem_of_le
            ((Multiset.le_add_right _ _).trans (hconsY hcons).2.1) (by simpa using hγ')))
      have hηγ : ∀ η ∈ ηs ++ γs, BC.LftLe Γ.ctx μ₀ (some η) := fun η h =>
        hE η ((List.mem_append.mp h).elim (hηs η) (hγE η))
      have hEq := BC.ExtLftCtx.extendC_leEach_equiv (Γ := Γ) hηγ
      rw [← BC.ExtLftCtx.extendC_leEach_union, ← BC.ExtLftCtx.extendC_leEach_union] at hEq
      have hle : BC.Ctx.Le Γ.ctx (Γ.extendC (BC.LftOptConstraint.leEach μ₀ ηs ∪
          BC.LftOptConstraint.leEach μ₀ γs)).ctx := BC.ExtLftCtx.ctxLe_extendC Γ _
      refine .adt rfl hd hshape hlenτ hm hlenvs (fun hc => ?_) hnil hγ hγcs rfl hlenY hlenU
        hconsY hnconsY hUs (fun k hk hk' hk'' => ?_)
      · obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.mu_none_of_le
          (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx))) (fun x hx => hE x (hX x hx))⟩
      · have hvk : ∀ x ∈ _, x ∈ E :=
          Value.hiddenOf_child_sub (u := .adt _ _ _ _ _ _ _) (e := .field k)
            (List.getElem?_eq_getElem hk) hvE
        have hYk : ∀ x ∈ Ys[k], x ∈ E := by
          cases hcons : cons
          case false =>
            rw [hnconsY hcons k hk hk']
            exact hvk
          case true =>
            exact fun x hx =>
              hY x (Multiset.mem_of_le (le_trans (lftBudgetSum_ge hk') (hconsY hcons).1) hx)
        have hchild := ih k hk hk' hk'' (fun x hx => hle.lftLe (hE x hx))
          (fun x hx => by
            have hx' : x ∈ (Γ.extendC (BC.LftOptConstraint.leEach μ₀ ηs ∪
                BC.LftOptConstraint.leEach μ₀ γs)).exists := by
              split at hx <;> exact hx
            simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend] at hx'
            exact hX x (Finset.mem_inter.mp hx').1)
          (hUs k hk'' hk') hYk hvk
        refine hchild.equiv ⟨?_, ?_, ?_, ?_⟩
        · exact hEq.1
        · exact hEq.2.1
        · simp only [BC.ExtLftCtx.withConsumed]
          exact hEq.2.2.1
        · simp only [BC.ExtLftCtx.withConsumed, BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend]
          exact subset_rfl
  | ifThenElse hv _ hbc ih =>
      intro hE hX hUY hY hvE
      subst hv
      exact .ifThenElse rfl
        (ih hE hX hUY hY (Value.hiddenOf_child_sub (e := .ifThenElse) rfl hvE))
        (hbc.mu_none_of_le (fun x hx => hE x (hY x (Multiset.mem_of_le hUY hx)))
          (fun x hx => hE x (hX x hx)))

end BorrowCheck.LLBCA

end
