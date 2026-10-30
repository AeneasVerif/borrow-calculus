module

public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.BC.Proofs.ExtResBorrowSource

@[expose] public section

/-!
# `chain_forget` of a reserved-borrow image

The `chain_forget` premise of a reserved borrow, on its image `&α res(τ_p | β | τ_f)`, gives,
with no hypothesis on the reservation lifetime `α`:
- **L0** (`chainForget.notForbidden_of_resBorrow`): `β` is not forbidden;
- **L2** (`chainForget.mutBorrow_of_resBorrow_any`): the `chain_forget` of the mutable-borrow
  image `&β mut(τ_f | τ_p)` the reserved borrow stands for.

Both invert the first step of the chain and replay it from the mutable-borrow image
(`BC.ExtSubtype.resBorrow_replay`); an empty chain ends on ExtForgettable-ReservedBorrow, whose
premise is the forgettability of the mutable-borrow image. Proof-only.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The first step of a chain** with a finite budget: either the chain is empty, or its first
    step binds a set `X ⊆ Y` and the rest of the chain runs in the budget `Y ∖ X`. -/
theorem Chain.uncons_multiset {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a c : BC.Value}
    (h : Chain D Δ Γ (LftMultiset.ofMultiset Y) Α m a c) :
    a = c ∨ ∃ (X : Finset Lifetime) (b : BC.Value), X.val ≤ Y ∧
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b ∧
      Chain D Δ Γ (LftMultiset.ofMultiset (Y - X.val)) Α m b c := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  cases n with
  | zero =>
    left
    rw [← h0, ← hn]
    rfl
  | succ n =>
    right
    have hcount : ∀ γ, (if γ ∈ Xs 0 then 1 else 0) +
        (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card ≤ Y.count γ := by
      intro γ
      have h := hX γ
      rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter] at h
      exact h
    have hval : ∀ γ, (Xs 0).val.count γ = if γ ∈ Xs 0 then 1 else 0 := by
      intro γ
      by_cases hγ : γ ∈ Xs 0
      · rw [if_pos hγ]
        exact Multiset.count_eq_one_of_mem (Xs 0).nodup hγ
      · rw [if_neg hγ]
        exact Multiset.count_eq_zero.mpr hγ
    refine ⟨Xs 0, τs 1, ?_, ?_, n, fun i => τs i.succ, fun i => Xs i.succ, rfl, ?_, ?_, ?_⟩
    · rw [Multiset.le_iff_count]
      intro γ
      rw [hval γ]
      exact (Nat.le_add_right _ _).trans (hcount γ)
    · rw [← h0]
      exact hsteps 0
    · show τs (Fin.last n).succ = c
      rw [Fin.succ_last, hn]
    · intro γ
      show (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card ≤
        (Y - (Xs 0).val).count γ
      rw [Multiset.count_sub, hval γ]
      have := hcount γ
      omega
    · intro i
      have e : i.succ.castSucc = i.castSucc.succ := rfl
      have h := hsteps i.succ
      rw [e] at h
      exact h

/-- **Prepending a binding step to a chain**: a step binding `X ⊆ Y` followed by a chain in the
    budget `Y ∖ X` is a chain in the budget `Y`. -/
theorem Chain.cons_bind_multiset {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b c : BC.Value} {X : Finset Lifetime}
    (hX : X.val ≤ Y) (h' : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α m a b)
    (h : Chain D Δ Γ (LftMultiset.ofMultiset (Y - X.val)) Α m b c) :
    Chain D Δ Γ (LftMultiset.ofMultiset Y) Α m a c := by
  have hstep : Chain D Δ Γ (LftMultiset.ofMultiset X.val) Α m a b :=
    .of_step (fun γ hγ => Multiset.count_pos.mpr (Finset.mem_val.mpr hγ)) h'
  refine hstep.append h fun γ => ?_
  show X.val.count γ + (Y - X.val).count γ ≤ Y.count γ
  rw [Multiset.count_sub]
  have := Multiset.le_iff_count.mp hX γ
  omega

/-- **L0.** The borrow lifetime `β` of a reserved-borrow image with a `chain_forget` is not
    forbidden: the first step of the chain (`ExtSubtype.resBorrow_replay`) or, for an empty
    chain, ExtForgettable-ReservedBorrow and -MutableBorrow check it. -/
theorem chainForget.notForbidden_of_resBorrow {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (h : chainForget D Δ Γ μ Α U inside (.resBorrow α τ_p β τ_f)) : Γ.NotForbidden β := by
  obtain ⟨Y₁, X, τ', -, -, hch, hf⟩ := h
  rcases Chain.uncons_multiset hch with heq | ⟨X₀, b, -, hstep, -⟩
  · subst heq
    exact hf.resBorrow_inv.mutBorrow_notForbidden.mono fun x hx => by
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx ⊢
      tauto
  · exact (hstep.resBorrow_replay α β τ_p τ_f rfl rfl).1.mono fun x hx => by
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hx ⊢
      tauto

/-- **L2.** The `chain_forget` of a reserved-borrow image `&α res(τ_p | β | τ_f)` gives that of
    the mutable-borrow image `&β mut(τ_f | τ_p)`, whatever `α`: the first step of the chain is
    replayed from the mutable-borrow image (`BC.ExtSubtype.resBorrow_replay`), binding the same
    lifetimes. -/
theorem chainForget.mutBorrow_of_resBorrow_any {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value}
    (h : chainForget D Δ Γ μ Α U inside (.resBorrow α τ_p β τ_f)) :
    chainForget D Δ Γ μ Α U inside (.mutBorrow β τ_f τ_p) := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  rcases Chain.uncons_multiset hch with heq | ⟨X₀, b, hX₀, hstep, hrest⟩
  · subst heq
    exact ⟨Y₁, X, _, hY, hc, Chain.refl _, hf.resBorrow_inv⟩
  · obtain ⟨-, hB⟩ := hstep.resBorrow_replay α β τ_p τ_f rfl rfl
    exact ⟨Y₁, X, τ', hY, hc, Chain.cons_bind_multiset hX₀ hB hrest, hf⟩

end BorrowCheck.LLBCA

end
