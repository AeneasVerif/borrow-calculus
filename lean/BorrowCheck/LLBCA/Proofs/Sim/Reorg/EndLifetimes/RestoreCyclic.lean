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
    the other orientation, `Path.Disjoint π_b π_l`.

    The six fields after `v_f` are `RestoredSequenceAt`'s, spelled out so the
    seventh can name `v_f`: **when the loan's place lies outside the current
    frame the restored value is frozen.** That is what the *outer frames are
    frozen* invariant needs of the value the rule writes at `π_l`
    (`doc/Proofs/llbca.typ`, § Environments), and it is obtained by running the
    very same transport in the frozen context `Γ` with `live := Γ.frozen`
    instead of `Γ` itself: `transportSubtypeSequenceBackward` relates its
    validity context to nothing, because every lifetime of the value it builds
    is either retained from the source or read off a target type. Both are
    frozen here — the source `v_c` because `Env.CyclicPairsSameFrame` puts the
    partner borrow outside the current frame too, and the targets `τ_f :: τs`
    because they are the loan's own future views. -/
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
      ∃ v_f : Value,
        subtypedValSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l)
          Ω.loanSet v_c (τ_f :: τs) v_f ∧
        ToBC v_f (latestFuture τ_f τs) ∧
        v_f.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true ∧
        v_f.AllValidLifetimes Γ ∧
        (∀ Α : Finset Lifetime,
          (∀ α ∈ Α, BC.LftDead (Γ.killSet Alpha) (some α)) →
          v_f.hardCount Α ≤ v_c.hardCount Α) ∧
        SequenceLinks D Δ (Γ.killSet Alpha) Ω.loanSet v_c v_f ∧
        (¬ π_l.pos < Ω.curFrame.bindings.length →
          Value.FrozenLifetimes Γ v_f) := by
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hcurrent⟩ :=
    hinv.wellFormed.cmbToCml hborrow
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
    Env.wellFormed_read_at hinv.wellFormed.bindingsWf hloan
  obtain ⟨_, hwfBorrow⟩ :=
    hinv.wellFormed.wellFormed_read hborrow
  have hseq :
      subtypeSequence D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l)
        τ_cur (τ_f :: τs) :=
    ⟨hsub_c.of_empty_alpha, hwfLoan.2.1⟩
  have hvalueWf :
      v_c.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt π_l) true :=
    hwfBorrow.2.2.2.1.of_empty_alpha
  have hvalueValid :=
    (hinv.allValid.read hborrow).2.2.2
  have hroot :=
    hborrow.append
      (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  have hloanValid :=
    hinv.allValid.read hloan
  have hkillWf :=
    BC.IsEndableLftGroup.killSet_wellFormed
      hinv.group hinv.lftCtxWf
  by_cases hcur : π_l.pos < Ω.curFrame.bindings.length
  case pos =>
    obtain ⟨v_f, hsequence, hto_f, hwf_f,
        hvalidOut, hclean_f⟩ :=
      transportSubtypeSequenceBackward
        hinv.wellFormed.declsWf hkillWf
        (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
        Finset.Subset.rfl hroot.loanSet_subset
        hvalueWf hto_c
        hvalueValid
        (by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hloanValid.2.1
          · exact hloanValid.2.2 t ht)
        hseq
    exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
      v_f, hsequence, by simpa [latestFuture] using hto_f,
      hwf_f, hvalidOut, hclean_f,
      subtypedValSequence.links
        hinv.wellFormed.declsWf hkillWf hvalueWf hsequence,
      fun hout => absurd hcur hout⟩
  case neg =>
    /- Outside the current frame. The partner borrow is outside it too
       (`Env.CyclicPairsSameFrame`), so both the retained value and the loan's
       future views are frozen, and the transport may be run in the frozen
       context. -/
    have hborrowOut : ¬ π_b.pos < Ω.curFrame.bindings.length :=
      fun hb => hcur ((hinv.cyclicPairsSameFrame hloan hborrow).mpr hb)
    have hborrowFrozen :
        Value.FrozenLifetimes Γ
          (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c) :=
      Env.frozenLifetimes_of_envRead_not_curFrame
        hinv.outerFrozen hborrow hborrowOut
    have hloanFrozen :
        Value.FrozenLifetimes Γ
          (Value.cyclicMutLoan vis ℓ α_l τ_f τs) :=
      Env.frozenLifetimes_of_envRead_not_curFrame
        hinv.outerFrozen hloan hcur
    have hvalueFrozen :
        v_c.AllValidLifetimes { Γ with live := Γ.frozen } :=
      hborrowFrozen.2.2.2
    obtain ⟨v_f, hsequence, hto_f, hwf_f,
        hfrozenOut, hclean_f⟩ :=
      transportSubtypeSequenceBackward
        hinv.wellFormed.declsWf hkillWf
        (Λ₀ := Ω.loanSet) (Λ := Ω.loanSet)
        Finset.Subset.rfl hroot.loanSet_subset
        hvalueWf hto_c
        hvalueFrozen
        (by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hloanFrozen.2.1
          · exact hloanFrozen.2.2 t ht)
        hseq
    exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj,
      v_f, hsequence, by simpa [latestFuture] using hto_f,
      hwf_f,
      Value.AllValidLifetimes.monoLive
        (Γ := { Γ with live := Γ.frozen })
        (fun _ hα => hinv.lftCtxWf.1 hα) hfrozenOut,
      hclean_f,
      subtypedValSequence.links
        hinv.wellFormed.declsWf hkillWf hvalueWf hsequence,
      fun _ => hfrozenOut⟩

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
  obtain ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, v_f, hsequence,
      hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f, _⟩ :=
    hinv.restore_cyclicMutBorrow_at hborrow
  exact ⟨π_l, vis, α_l, τ_f, τs, hloan, hdisj, _,
    v_f, hsequence, hto_f, hwf_f, hvalid_f, hclean_f, hlinks_f⟩

end BorrowCheck.LLBCA

end
