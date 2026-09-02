module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DissolvePath

@[expose] public section

/-!
# The restored sequence of a cyclic mutable borrow

`Env.ReorgInvariant.restore_cyclicMutBorrow` is to
`ReorgEnd-CyclicMutableBorrow` what `Env.ReorgInvariant.restore_mutBorrow`
(`Restore.lean`) is to `ReorgEnd-MutableBorrow-Kill`: given the borrow, it
produces the partner loan, the path dichotomy, and the backward-transported
value the rule writes at the loan's place.

It is *shorter* than its ordinary counterpart, because
`Env.WellFormed.cmbToCml` already carries the cross-value typing link
`HasType D Δ (Γ.killSet Alpha) v_c τ_f` — so no `hfuture` premise is needed —
and because a cyclic mutable borrow has no fixed lifetime to match against the
loan's.

This module is separate from `Restore.lean` on purpose: it consumes
`EnvRead.cyclicMutLoan_disjoint_or_inside` from `DissolvePath.lean`, which
itself imports `Restore.lean`.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **W3** — the backward transport feeding `ReorgEnd-CyclicMutableBorrow`.

    The dichotomy is stated with the loan's path first
    (`Path.Disjoint π_l π_b`), matching `restore_mutBorrow` and
    `EnvRead.cyclicMutLoan_disjoint_or_inside`; note that the rule itself wants
    the other orientation, `Path.Disjoint π_b π_l`. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow_at {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ β τ_p τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      RestoredSequenceAt D Δ (Γ.killSet Alpha) Γ Ω
        (Ω.alphaAt π_l) v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.2.2.2.2.2.1.cmbToCml hborrow
  have hdisj :
      Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l :=
    EnvRead.cyclicMutLoan_disjoint_or_inside hloan hborrow
  obtain ⟨τ_cur, hto_c, hsub_c⟩ := hcurrent
  /- The loan's future sequence and the borrow's retained value are read at two
     *independent* existential indices (`Value.WellFormed.read` cannot pin
     either). They are reconciled here without a join: the cyclic-mutable-borrow
     clause states its payload's well-formedness at `∅` — the payload sits
     behind a borrow indirection — so it lifts to the loan's index by
     `of_empty_alpha`, and `cmbToCml`'s typing is likewise at `∅`. -/
  have hwfLoan :=
    Env.wellFormed_read_at hinv.2.2.2.2.2.1.bindingsWf hloan
  obtain ⟨_, hwfBorrow⟩ :=
    hinv.2.2.2.2.2.1.wellFormed_read hborrow
  have hseq :
      subtypeSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l)
        τ_cur (τ_f :: τs) :=
    ⟨hsub_c.of_empty_alpha, hwfLoan.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true :=
    hwfBorrow.2.2.2.1.of_empty_alpha
  have hvalueValid :=
    (hinv.2.2.2.1.read hborrow).2.2.2
  have hroot :=
    hborrow.append
      (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.2.2.2.1.read hloan
  obtain ⟨v_f, hsequence, hto_f, hwf_f,
      hvalidOut, hclean_f⟩ :=
    transportSubtypeSequenceBackward
      hinv.2.2.2.2.2.1.declsWf
      (BC.IsEndableLftGroup.killSet_wellFormed
        hinv.2.1 hinv.1)
      (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
      Finset.Subset.rfl hroot.loanSet_subset
      hvalueWf hto_c
      (BC.LftCtx.UpClosed.killSet Alpha hinv.1.2)
      (fun _ hx => hx.1) hvalueValid
      (by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hloanValid.2.1
        · exact hloanValid.2.2 t ht)
      hseq
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.2.1 hinv.1
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
    ⟨v_f, hsequence, by
        simpa [latestFuture] using hto_f,
      hwf_f, hvalidOut, hclean_f,
      subtypedValSequence.links
        hinv.2.2.2.2.2.1.declsWf hkillWf hvalueWf hsequence⟩⟩

/-- The index-existential form of
    `Env.ReorgInvariant.restore_cyclicMutBorrow_at`. -/
theorem Env.ReorgInvariant.restore_cyclicMutBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    {π_b : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v_c : Value}
    (hborrow : EnvRead Ω π_b
      (.cyclicMutBorrow ℓ β τ_p τ_c v_c)) :
    ∃ π_l vis α_l τ_f τs,
      EnvRead Ω π_l (.cyclicMutLoan vis ℓ α_l τ_f τs) ∧
      (Path.Disjoint π_l π_b ∨
        Path.IsPrefix (π_b ++ [PathElem.cycle]) π_l) ∧
      RestoredSequence D Δ (Γ.killSet Alpha) Γ Ω v_c τ_f τs := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, hrestored⟩ :=
    hinv.restore_cyclicMutBorrow_at hborrow
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, _, hrestored⟩

end BorrowCheck.LLBCA

end
