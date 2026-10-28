module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetLoan

@[expose] public section

/-!
# The `chain_forget` head decompositions at mutable borrows (D-N3)

The content of a mutable borrow of lifetime `α^?` is typed (HasType-MutableBorrow) and subtyped
(ExtSubtype-MutableBorrow) at the filtered set `filter(Γ, α^?, Α)`, while Forgettable-MutableBorrow
checks a chain from the content to the promise at `∅` in `kill(Γ, α^?)`. Every member of
`filter(Γ, α^?, Α)` is below `α^?`, hence dead in `kill(Γ, α^?)`: a shared loan that a step at the
filtered set removes with ExtSubtype-SharedLoan-Subsumed (witness `δ ≤ γ ≤ α^?`) is removed in
`kill(Γ, α^?)` by ExtSubtype-SharedLoan-Dead-Left. So a chain at the filtered set is a chain at
`∅` in `kill(Γ, α^?)` (`Chain.kill_filterLe`), provided killing `α^?` kills no lifetime the chain
binds (the cone condition of `BC.ExtSubtype.mono_gen`).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Every member of `filter(Γ₀, α^?, Α)` is dead in `kill(Γ₀, α^?)`. -/
theorem _root_.BorrowCheck.BC.LftSet.Retarget.filterLe_kill {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} {Α : BC.LftSet} :
    BC.LftSet.Retarget (Γ₀.kill α) (BC.LftSet.filterLe Γ₀ α Α) ∅ := by
  intro β hβ
  cases α with
  | none =>
      simp [BC.LftSet.filterLe] at hβ
  | some a =>
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hβ
      obtain ⟨γ, ⟨-, hle, -⟩, rfl⟩ := hβ
      exact Or.inr (BC.LftDead.of_le_kill (hle.kill_mono (some a)))

/-- Killing `α^?` gives a bindable lifetime no new upper bound when the bindable lifetimes below
    `α^?` are dead. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Cone.kill_of_notBelow {Γ₀ : BC.LftCtx}
    {α : Option Lifetime} {X : Finset Lifetime}
    (hX : ∀ x ∈ X, BC.LftLe Γ₀ (some x) α → BC.LftDead Γ₀ (some x)) :
    (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).Cone ⟨Γ₀.kill α, X, ∅⟩ := by
  intro γ hγ δ hle
  by_cases hd : BC.LftDead Γ₀ (some γ)
  case pos => exact .deadLe hd
  case neg =>
    have hl : γ ∈ Γ₀.live := by
      by_contra hn
      exact hd (.mem hn)
    cases α with
    | none => exact hle
    | some a =>
        have hnle : ¬ BC.LftLe Γ₀ (some γ) (some a) := fun h => hd (hX γ hγ h)
        have hl' : γ ∈ (Γ₀.kill (some a)).live := BC.LftLive.kill_some_iff.mpr ⟨hl, hnle⟩
        exact BC.LftLe.killSet_live_inv (Alpha := {a}) hle hl'

/-- **A chain at the filtered set `filter(Γ₀, α^?, Α)` is a chain at `∅` in `kill(Γ₀, α^?)`**,
    when the budget binds no live lifetime below `α^?`: the members of the filtered set are
    dead after the kill (`BC.LftSet.Retarget.filterLe_kill`), and the kill gives the bound
    lifetimes no new upper bound (`BC.ExtLftCtx.Cone.kill_of_notBelow`). -/
theorem Chain.kill_filterLe (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {α : Option Lifetime}
    {Y : LftMultiset} {Α : BC.LftSet} {a b : BC.Value}
    (h : Chain D Δ (.ext Γ₀) Y (BC.LftSet.filterLe Γ₀ α Α) .regular a b)
    (hw : a.WellFormed D Δ.toBC)
    (hY : ∀ x, 0 < Y.count x → BC.LftLe Γ₀ (some x) α → BC.LftDead Γ₀ (some x)) :
    Chain D Δ ((BC.ExtLftCtx.ext Γ₀).kill α) Y ∅ .regular a b := by
  rw [BC.ExtLftCtx.kill_ext]
  refine h.mapInv (fun c => c.WellFormed D Δ.toBC) id hw (fun _ => le_rfl) ?_
  intro X hX c c' hc hcc'
  rw [Chain.ext_ctx] at hcc' ⊢
  have hc' : c'.WellFormed D Δ.toBC := hcc'.wf_fwd hD hc
  have hmono : (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).MonoLeX ⟨Γ₀.kill α, X, ∅⟩ :=
    ⟨BC.Ctx.Le.kill_self Γ₀ α, subset_rfl, subset_rfl, subset_rfl,
      fun _ _ hx => absurd hx (Finset.notMem_empty _)⟩
  have hcone : (⟨Γ₀, X, ∅⟩ : BC.ExtLftCtx).Cone ⟨Γ₀.kill α, X, ∅⟩ :=
    BC.ExtLftCtx.Cone.kill_of_notBelow (fun x hx => hY x (hX x hx))
  exact ⟨hc', BC.ExtSubtype.mono_gen.1 hcc' hD hc hc' _ ∅ .regular hmono (Or.inr hcone)
    BC.LftSet.Retarget.filterLe_kill (BC.ExtSubtypeMode.Relax.refl _)
    (BC.ExtSubtypeMode.ModeOk.regular _)⟩

end BorrowCheck.LLBCA

end
