module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotLocal
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A single source table works for every occurrence of a cyclic mutable borrow.
    Its entries at unused identifiers are immaterial. -/
theorem Env.WellFormed.snapshot_table
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    (hΩ : Env.WellFormed D Δ Γ Ω allow) :
    ∃ bases : LoanId → BC.Value,
      ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
        {τ_p τ_c : BC.Value} {v : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v) → bases ℓ = v.toBC := by
  classical
  have chooseEntry : ∀ ℓ : LoanId, ∃ σ : BC.Value,
      ∀ {π : Path} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p τ_c : BC.Value} {v : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v) → σ = v.toBC := by
    intro ℓ
    by_cases hex : ∃ π Α_c β τ_p τ_c v, EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v)
    · obtain ⟨π, Α_c, β, τ_p, τ_c, v, hr⟩ := hex
      refine ⟨v.toBC, ?_⟩
      intro π' Α_c' β' τ_p' τ_c' v' hr'
      have hπ := hΩ.cmbUnique hr hr'
      subst π'
      have heq := hr.det hr'
      cases heq
      rfl
    · refine ⟨.tuple [], ?_⟩
      intro π Α_c β τ_p τ_c v hr
      exact (hex ⟨π, Α_c, β, τ_p, τ_c, v, hr⟩).elim
  choose bases hbase using chooseEntry
  exact ⟨bases, fun hr => hbase _ hr⟩

theorem Env.WellFormed.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allow : Bool}
    {bases : LoanId → BC.Value} {i : Nat} {v : Value}
    (hΩ : Env.WellFormed D Δ Γ Ω allow)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) → bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) (hlive : v.AllValidLifetimes Γ) :
    v.SnapshotBounds D Δ Γ bases := by
  constructor
  · intro P vis ℓ A α τ_f τs hr
    obtain ⟨π_b, β, τ_p, τ_c, c, hc, ht⟩ :=
      hΩ.cmlToCmb (EnvRead.base (π := ⟨i, P⟩) hlook hr)
    rw [htable hc]
    obtain ⟨Α, hcw⟩ := hΩ.wellFormed_read hc
    exact ⟨hcw.2.2.2.1.toBC, ht⟩
  · intro P α β p f c hr
    exact (hlive.read hr).2.1

theorem Env.WellFormedAndLive.snapshot_bounds
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {bases : LoanId → BC.Value} {i : Nat} {v : Value}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) → bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    v.SnapshotBounds D Δ Γ bases :=
  hΩ.toWellFormed.snapshot_bounds htable hlook
    (hΩ.allLive_of_envRead (.base (π := ⟨i, []⟩) hlook (.base rfl rfl)))

/-- Every source loan's selected payload lies in its own source binding.
    Containment comes from ClosedCycles, not a new guard on refinement. -/
theorem Env.ClosedCycles.snapshot_partners
    {Ω : Env} {bases : LoanId → BC.Value} {i : Nat} {v : Value}
    (hclosed : Ω.ClosedCycles)
    (htable : ∀ {π : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p τ_c : BC.Value} {c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) → bases ℓ = c.toBC)
    (hlook : Ω.lookup i = some v) :
    ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧
        bases ℓ = c.toBC := by
  intro P vis ℓ Α_c α τ_f τs hr
  obtain ⟨π_b, β, τ_p, τ_c, c, hc, hprefix⟩ :=
    hclosed.1 (EnvRead.base (π := ⟨i, P⟩) hlook hr)
  have hpos : π_b.pos = i := hprefix.1
  have heq := htable hc
  cases hc with
  | base hlook' hread =>
      rw [hpos, hlook] at hlook'
      cases hlook'
      exact ⟨π_b.projs, β, τ_p, τ_c, c, hread, heq⟩

/-- The new retained contract uses the SOURCE payload image, not a circular
    equation with the target image. Local target W is still a separate check. -/
theorem Value.cyclicSnapshot_pairs
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {allow : Bool} {v : Value}
    {bases : LoanId → BC.Value} (hidden : Bool)
    (hD : D.WellFormed) (hv : v.WellFormed D Δ Γ Α allow)
    (hb : v.SnapshotBounds D Δ Γ bases)
    (hp : ∀ P vis ℓ Α_c α τ_f τs, Read v P (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      ∃ Q β τ_p τ_c c, Read v Q (.cyclicMutBorrow ℓ Α_c β τ_p τ_c c) ∧
        bases ℓ = c.toBC)
    (hpairs : CyclicPairs D Δ Γ v)
    (hw : (v.cyclicSnapshot bases hidden).WellFormed D Δ Γ Α allow) :
    CyclicPairs D Δ Γ (v.cyclicSnapshot bases hidden) := by
  have hrel := v.cyclicSnapshot_repr hidden hD hv hb
  constructor
  · intro P vis ℓ A α τ_f τs hr
    obtain ⟨old, hold, hsub⟩ := hrel.read_back hr
    obtain ⟨oldBase, oldSuffix, heq, hbase, hsuffix⟩ := hsub.invert_back
    subst old
    obtain ⟨mode, hout⟩ := hold.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hout
    have heq := hr.det hout
    cases heq
    obtain ⟨Q, β, τ_p, τ_c, c, hc, htable⟩ := hp _ _ _ _ _ _ _ hold
    obtain ⟨mode, hcout⟩ := hc.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hcout
    have hcw := (hv.read_at hc).2.2.2.1
    have hcw' := (hw.read_at hcout).2.2.2.1
    have hcb := hb.subread hc
    have hpayloadBounds := hcb.subread (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
    have hpayloadRepr := c.cyclicSnapshot_repr true hD hcw hpayloadBounds
    have hdec := hpayloadRepr.toBC_subtype
      (c.cyclicSnapshot_ordinaryBases true hpayloadBounds) hcw hcw'
    refine ⟨Q, β, τ_p, τ_c, c.cyclicSnapshot bases true, hcout, ?_⟩
    rw [htable]
    have _ := hdec
    /- TODO(proof): same gap as `Value.cyclicSnapshot_wellFormed` (CMB case): the CMB
       content is well formed at the stored `Α_c`, so `CyclicRepr.toBC_subtype` gives the
       decrease `hdec` only at `Α_c`, while `CyclicPairs` asks for typing at `∅`. Needs
       `CyclicRepr.toBC_subtype` at an index independent of the well-formedness index. -/
    sorry
  · intro P vis ℓ A β₀ β f ts current hr
    obtain ⟨old, hold, hsub⟩ := hrel.read_back hr
    obtain ⟨c, rfl, hcurrent⟩ := hsub.invert_back
    obtain ⟨mode, hout⟩ := hold.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hout
    have heq := hr.det hout
    cases heq
    obtain ⟨Q, b, fb, p, tsb, hborrow, ht, hf⟩ := hpairs.2 hold
    obtain ⟨mode, hborrow'⟩ := hborrow.cyclicSnapshot bases hidden
    rw [Value.cyclicSnapshot] at hborrow'
    have hcw := (hv.read_at hold).2.2.2.1
    have hcw' := (hw.read_at hout).2.2.2.1
    have hbc := (hb.subread hold).subread (Read.cyclicResLoan rfl rfl (.base rfl rfl))
    have hdec := (c.cyclicSnapshot_repr true hD hcw hbc).toBC_subtype
      (c.cyclicSnapshot_ordinaryBases true hbc) hcw hcw'
    have _ := hdec
    /- TODO(proof): as in the cyclic-mutable case above, the CRL content is well formed
       at the stored `Α_c`, so the snapshot decrease `hdec` is only available at `Α_c`,
       while `CyclicPairs` asks for typing at `∅`. -/
    exact ⟨Q, b, fb, p, _, hborrow', sorry, hf⟩

end BorrowCheck.LLBCA

end
