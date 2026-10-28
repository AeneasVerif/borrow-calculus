module

public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBorrow

@[expose] public section

/-!
# Side conditions of the `chain_forget` head decompositions, for budgets of hidden lifetimes

The head decompositions (`ChainForgetBox` / `-Ite` / `-Tuple` / `-Borrow` / `-BorrowOut` /
`-ResFuture`, and `chainForget.none_mu`) take hypotheses on the budget `Y`:
- `hlive`: no budget lifetime is dead;
- `hΑY`: no enclosing shared-loan lifetime is a budget lifetime;
- `hnb`: no budget lifetime is below `μ^?` (resp. below the borrow lifetime `β`);
- `hY` of the kill halves: a budget lifetime below the borrow lifetime is dead.

The budgets of N3 are hidden lifetimes (`hidden(v) ⊆ Γ.hidden` by `hidden_wf`). The structure
of an LLBC^α lifetime context makes the hidden lifetimes live (`hiddenLive`) and closed upward
(`hiddenConstraints`: a constraint whose shorter lifetime is hidden has a hidden longer
lifetime), so a hidden lifetime is below no lifetime BC sees. Hence all four side conditions hold
as soon as the index, `μ^?` and the borrow lifetimes are not hidden.

The hypothesis `β ≤ x` of `chainForget.mutBorrow_content` (inside a mutable borrow, at
`inside = true`) is NOT among them: the hidden constraints `λ ≤ η` are justified by
`hidden_constraints_valid`, which does not put every hidden lifetime of a borrow's content above
the borrow lifetime.

Proof-only. -/

namespace BorrowCheck.LLBCA

/-- A hidden lifetime is live. -/
theorem LftCtx.not_dead_of_hidden {Γ : LftCtx} {γ : Lifetime} (h : γ ∈ Γ.hidden) :
    ¬ BC.LftDead (Γ : BC.LftCtx) (some γ) := by
  intro hd
  cases hd with
  | mem hn => exact hn (Γ.hiddenLive h)

/-- A hidden lifetime is below no lifetime that is not hidden (in particular not below `∅`). -/
theorem LftCtx.not_le_of_hidden {Γ : LftCtx} {x : Lifetime} {b : Option Lifetime}
    (hx : x ∈ Γ.hidden) (hb : ∀ y, b = some y → y ∉ Γ.hidden) :
    ¬ BC.LftLe (Γ : BC.LftCtx) (some x) b := by
  intro hle
  obtain ⟨y, rfl, hy⟩ := LftCtx.hidden_of_le hx hle
  exact hb y rfl hy

/-- **The side conditions of the head decompositions for a budget of hidden lifetimes**: no budget
    lifetime is dead, the enclosing shared-loan lifetimes avoid the budget, and no budget lifetime
    is below `μ^?`, provided the index and `μ^?` are not hidden. -/
theorem budget_hidden_side {Γ : LftCtx} {Y : Multiset Lifetime} {Α : BC.LftSet}
    {μ : Option Lifetime} (hY : ∀ γ ∈ Y, γ ∈ Γ.hidden)
    (hΑ : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Γ.hidden) (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) :
    (∀ γ ∈ Y, ¬ BC.LftDead (Γ : BC.LftCtx) (some γ)) ∧
      (∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) ∧
      (∀ x ∈ Y, ¬ BC.LftLe (Γ : BC.LftCtx) (some x) μ) :=
  ⟨fun γ hγ => LftCtx.not_dead_of_hidden (hY γ hγ),
    fun γ hγ a ha haY => hΑ γ hγ a ha (hY a haY),
    fun x hx => LftCtx.not_le_of_hidden (hY x hx) hμ⟩

/-- The side condition of the kill halves (`chainForget.spine_kill`, `.mutBorrow_kill`,
    `.resLoan_kill`) for a budget of hidden lifetimes and a borrow lifetime that is not hidden:
    no budget lifetime is below it. -/
theorem budget_hidden_kill {Γ : LftCtx} {Y : Multiset Lifetime} {β : Option Lifetime}
    (hY : ∀ γ ∈ Y, γ ∈ Γ.hidden) (hβ : ∀ a, β = some a → a ∉ Γ.hidden) :
    ∀ x ∈ Y, BC.LftLe (Γ : BC.LftCtx) (some x) β → BC.LftDead (Γ : BC.LftCtx) (some x) :=
  fun x hx hle => absurd hle (LftCtx.not_le_of_hidden (hY x hx) hβ)

end BorrowCheck.LLBCA

end
