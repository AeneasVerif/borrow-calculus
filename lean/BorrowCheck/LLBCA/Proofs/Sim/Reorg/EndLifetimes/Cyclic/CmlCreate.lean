module

public import BorrowCheck.LLBCA.Proofs.Typing.PositionalWrite
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableNative
public import BorrowCheck.BC.Proofs.ExtLoanLower

@[expose] public section

/-! # The cyclic-loan creation `ML → CML`

`ReorgEnd-MutableBorrow-Cyclic` turns the mutable loan `ML(vis, ℓ, α₀, α_l, τ_f, τ⃗)` into the
cyclic mutable loan `CML(vis, ℓ, ∅, α'_l, τ_f, τ⃗)` with `α'_l ∈ {α_l, ∅}`. The image steps down
(`Value.cmlCreate_step`), the forgettability carries over (`ForgettableU.cmlCreate_nf`: the
loan lifetime is lowered to `∅` along the whole forgetting chain, `chainForget.mutLoan_none`),
and the positional typing of an enclosing value follows (`HasType.cmlCreate_write_back`). -/

namespace BorrowCheck.LLBCA

open scoped Classical

theorem ForgettableU.mutLoan_chainForget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α τ_f τs)) :
    chainForget D Δ Γ μ Α U inside
      (.mutLoan (some α) (latestFuture τ_f τs)) := by
  cases h with
  | mutLoan htarget hbc =>
      injection htarget with _ _ _ hα hτf hτs
      subst hα
      subst hτf
      subst hτs
      exact hbc
  | var hv | lit hv | deadMutBorrow hv | cyclicMutLoan hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv | activatedResBorrow hv | cyclicResBorrow hv | resLoan hv
  | activatedResLoan hv | cyclicResLoan hv | box hv | bot hv | fnPtr hv | tuple hv
  | mutBorrow hv | adt hv | ifThenElse hv | ghost hv => cases hv

/-! ### The leaf of the cyclic-loan creation `ML → CML` (positional write-back) -/

/-- The cyclic-loan creation `ML(vis, ℓ, α₀, α_l, τ_f, τs) → CML(vis, ℓ, ∅, α'_l, τ_f, τs)`, with
    `α'_l ∈ {α_l, ∅}`, steps the image down by ExtSubtype-MutableLoan with a reflexive content
    (equal images when the loan is hidden), in every context binding nothing. -/
theorem Value.cmlCreate_step {D : BC.DeclCtx} {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    (hnf : Γ.NoForbidden (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC) :
    BC.ExtSubtype D Δ.toBC Γ Α .regular (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC ∧
    Γ.NoForbidden (Value.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs).toBC := by
  cases vis with
  | false =>
    simp only [Value.toBC] at hnf ⊢
    exact ⟨.refl rfl rfl hnf, hnf⟩
  | true =>
    simp only [Value.toBC] at hnf ⊢
    have hαl : Γ.NotForbidden (some α_l) := fun a ha =>
      BC.ExtLftCtx.noForbidden_iff.mp hnf a (by
        cases ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    have hα'n : Γ.NotForbidden α'_l := by
      rcases hα' with rfl | rfl
      · exact hαl
      · exact fun a ha => by cases ha
    have hL : Γ.NoForbidden (latestFuture τ_f τs) :=
      BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ => BC.ExtLftCtx.noForbidden_iff.mp hnf γ (by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ)
    have hle : BC.LftLe Γ.ctx α'_l (some α_l) := by
      rcases hα' with rfl | rfl
      · exact BC.LftLe.refl rfl
      · exact BC.LftLe.deadLe .empty
    refine ⟨.mutLoan rfl rfl hle ⟨hα'n, hαl⟩ (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hL)),
      ?_⟩
    rw [BC.ExtLftCtx.noForbidden_iff] at hL ⊢
    intro γ hγ
    simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
    rcases hγ with hγ | hγ
    · exact hα'n.not_mem hγ
    · exact hL γ hγ

/-- **Lowering loan lifetimes along a chain** (`BC.ExtSubtype.loanLower_both` at every step):
    the steps of a chain from a well-formed closed type give steps, with the same bound sets,
    from any lowering of it, ending in a lowering of the last type. -/
theorem Chain.loanLower_steps {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime),
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
        (τs i.castSucc) (τs i.succ)) →
      (τs 0).WellFormedL D Δ.toBC → (τs 0).Closed →
      ∀ a, BC.Value.LoanLower a (τs 0) →
      ∃ τs' : Fin (n + 1) → BC.Value, τs' 0 = a ∧
        BC.Value.LoanLower (τs' (Fin.last n)) (τs (Fin.last n)) ∧
        ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
          (τs' i.castSucc) (τs' i.succ)
  | 0, τs, _, _, _, _, a, hlow => ⟨fun _ => a, rfl, hlow, fun i => i.elim0⟩
  | n + 1, τs, Xs, hsteps, hw, hc, a, hlow => by
    have hs0 : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs 0)) Α m
        (τs 0) (τs (Fin.succ 0)) := hsteps 0
    obtain ⟨b, hb, hsb⟩ := (BC.ExtSubtype.loanLower_both hD).1 hs0 a hlow hw hc
    obtain ⟨τt, ht0, htl, htsteps⟩ := Chain.loanLower_steps hD n (fun i => τs i.succ)
      (fun i => Xs i.succ) (fun i => hsteps i.succ) ((hs0.wellFormedL_iff hD hc).mp hw)
      ((hs0.closed_iff hD).mp hc) b hb
    refine ⟨Fin.cons a τt, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ]
      exact htl
    · intro i
      induction i using Fin.cases with
      | zero =>
        have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
        rw [e, Fin.cons_zero, Fin.cons_succ, ht0]
        exact hsb
      | succ i =>
        have e : i.succ.castSucc = i.castSucc.succ := rfl
        rw [e, Fin.cons_succ, Fin.cons_succ]
        exact htsteps i

/-- A `chain_forget` of `mutl(α, τ)` gives one of `mutl(∅, τ)` (the dead loan lifetime of the
    cyclic-loan creation replaced by `∅`): the loan lifetime is lowered along the whole chain
    (`chain_loanLower`), and the forgettability of the last type goes down with it. -/
theorem chainForget.mutLoan_none {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime} {inside : Bool} {α : Lifetime}
    {τ : BC.Value} (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed)
    (h : chainForget D Δ Γ μ Α U inside (.mutLoan (some α) τ)) :
    chainForget D Δ Γ μ Α U inside (.mutLoan none τ) := by
  obtain ⟨Y₁, X, τ', hY, hcons, ⟨n, τs, Xs, h0, hlast, hcount, hsteps⟩, hf⟩ := h
  have hw0 : (τs 0).WellFormedL D Δ.toBC := by
    rw [h0, BC.Value.WellFormedL]
    exact hw
  have hc0 : (τs 0).Closed := by
    rw [h0]
    exact ⟨by simp [BC.LftVar.ClosedIn], hc⟩
  have hlow : BC.Value.LoanLower (.mutLoan none τ) (τs 0) :=
    .mutLoan (β' := none) (β := some α) rfl h0 (Or.inl rfl) (.refl rfl)
  obtain ⟨τs', h0', hlast', hsteps'⟩ := Chain.loanLower_steps hD n τs Xs hsteps hw0 hc0 _ hlow
  rw [hlast] at hlast'
  exact ⟨Y₁, X, τs' (Fin.last n), hY, hcons, ⟨n, τs', Xs, h0', rfl, hcount, hsteps'⟩,
    (BC.ExtSubtype.loanLower_both hD).2 hf _ hlast'⟩

/-- The latest future view of a weakly well-formed mutable loan is well formed. -/
theorem Value.WeakWellFormed.mutLoan_latest {D : BC.DeclCtx} {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WeakWellFormed D Δ) :
    BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
  rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
  · rw [he]
    exact h.1
  · exact (h.2 _ hm).1

/-- `cmlCreate_forget` without an avoidance hypothesis (the leaf transport of
    `HasType.write_back_of_step_nf`). -/
theorem ForgettableU.cmlCreate_nf {D : BC.DeclCtx} {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hlw : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs))
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    ForgettableU D Δ Γ μ Α Y U inside (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
  have hcf := ForgettableU.mutLoan_chainForget h
  rcases hα' with rfl | rfl
  · exact .cyclicMutLoan rfl hcf
  · exact .cyclicMutLoan rfl (hcf.mutLoan_none hD hlw.toL (hlw.closed _))

/-- LLBCα forgettability of the created cyclic loan from that of the loan, in a context binding
    nothing in which the loan's image avoids the forbidden lifetimes: the leaf `chain_forget` of
    Forgettable-MutableLoan gets the step `mutl(α'_l, τ) ≤ mutl(α_l, τ)` prepended. -/
theorem ForgettableU.cmlCreate {D : BC.DeclCtx} {Δ : TyVarCtx} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hD : D.WellFormed) (hlw : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs))
    (hα' : α'_l = some α_l ∨ α'_l = none) {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    (hnf : Γ.NoForbidden (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC)
    (h : ForgettableU D Δ Γ μ Α Y U inside (.mutLoan vis ℓ α₀ α_l τ_f τs)) :
    ForgettableU D Δ Γ μ Α Y U inside (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) := by
  have hcf := ForgettableU.mutLoan_chainForget h
  rcases hα' with rfl | rfl
  · exact .cyclicMutLoan rfl hcf
  · cases vis with
    | true =>
      have hs := (Value.cmlCreate_step (D := D) (Δ := Δ) (vis := true) (ℓ := ℓ) (α₀ := α₀)
        (α_l := α_l) (α'_l := none) (τ_f := τ_f) (τs := τs) (Or.inr rfl) (Α := Α) hnf).1
      simp only [Value.toBC] at hs
      exact .cyclicMutLoan rfl (hcf.cons hs)
    | false => exact .cyclicMutLoan rfl (hcf.mutLoan_none hD hlw.toL (hlw.closed _))


/-- **Positional typing through the cyclic-loan creation** (`HasType.write_back_of_step_nf`
    with the leaf `ML → CML`). -/
theorem HasType.cmlCreate_write_back {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hα' : α'_l = some α_l ∨ α'_l = none)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hwf : v.WeakWellFormed D Δ) (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value}
    (hr : Read v P (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hw : Write v P (.cyclicMutLoan vis ℓ ∅ α'_l τ_f τs) out) : HasType D Δ Γ Α out τ := by
  have hlw := Value.WeakWellFormed.mutLoan_latest (hwf.read hr)
  exact HasType.write_back_of_step_nf hD (by simp only [Value.hiddenAdt])
    (by simp only [Value.retained])
    (fun hΓ ht => HasTypeY.leaf_of_step hD (hwf.read hr)
      (by simp only [Value.hiddenAdt])
      (by simp only [Value.retained]) (by simp only [Value.own]) (by trivial)
      (fun _ hnf => Value.cmlCreate_step hα' hnf)
      (fun _ hnf hf => ForgettableU.cmlCreate hD hlw hα' hnf hf) hΓ ht)
    (fun _ hnf => Value.cmlCreate_step hα' hnf)
    (fun _ hf => ForgettableU.cmlCreate_nf hD hlw hα' hf)
    hwf h hr hw

end BorrowCheck.LLBCA

end
