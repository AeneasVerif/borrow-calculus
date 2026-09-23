module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The hidden mode at an endpoint is determined by its physical path, not
    by a choice of read derivation. Entering a CMB permanently enables it. -/
theorem Read.cyclicSnapshot_exact
    {v r : Value} {P : PathElems} (h : Read v P r)
    (bases : LoanId → BC.Value) (hidden : Bool) :
    Read (v.cyclicSnapshot bases hidden) P
      (r.cyclicSnapshot bases (if PathElem.cycle ∈ P then true else hidden)) := by
  induction h generalizing hidden with
  | base hP hr =>
      subst_vars
      simp only [List.not_mem_nil, ↓reduceIte]
      exact .base rfl rfl
  | var hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.var (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | derefBox hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.derefBox (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | derefMutBorrow hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.derefMutBorrow (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | deadMutBorrow hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.deadMutBorrow (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt])
          rfl (ih hidden))
  | deadShrBorrow hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.deadShrBorrow (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt])
          rfl (ih hidden))
  | cyclicMutBorrow hv hP hr ih =>
      subst_vars
      have hi := ih true
      simp only [ite_self] at hi
      simpa only [List.mem_cons, true_or, ↓reduceIte] using
        (Read.cyclicMutBorrow (by rw [Value.cyclicSnapshot]) rfl hi)
  | virtualMutLoan hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.virtualMutLoan (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.fakeMutLoan (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | bot hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.bot (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt]) rfl (ih hidden))
  | shrLoan hv hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.shrLoan (by rw [Value.cyclicSnapshot]) rfl (ih hidden))
  | fieldTuple hv hget hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.fieldTuple (by rw [Value.cyclicSnapshot])
          (Values.cyclicSnapshot_lookup hget) rfl (ih hidden))
  | fieldAdt hv hget hP hr ih =>
      subst_vars
      simpa only [List.mem_cons, reduceCtorEq, false_or] using
        (Read.fieldAdt (by rw [Value.cyclicSnapshot])
          (Values.cyclicSnapshot_lookup hget) rfl (ih hidden))

theorem Env.cyclicSnapshot_lookup
    {Ω : Env} {i : Nat} {v : Value} (h : Ω.lookup i = some v)
    (bases : LoanId → BC.Value) :
    (Ω.cyclicSnapshot bases).lookup i = some (v.cyclicSnapshot bases false) := by
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp h
  simp only at heq
  subst old
  simp only [Env.lookup, Env.cyclicSnapshot_bindings, hget, Option.map_some]

theorem EnvRead.cyclicSnapshot
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (v.cyclicSnapshot bases (if PathElem.cycle ∈ π.projs then true else false)) := by
  cases h with
  | base hlook hr =>
      exact .base (Env.cyclicSnapshot_lookup hlook bases) (hr.cyclicSnapshot_exact bases false)

theorem EnvRead.cyclicSnapshot_cml
    {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : EnvRead Ω π (.cyclicMutLoan vis ℓ α τ_f τs)) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutLoan vis ℓ α (bases ℓ) (List.replicate τs.length (bases ℓ))) := by
  simpa only [Value.cyclicSnapshot] using h.cyclicSnapshot bases

theorem EnvRead.cyclicSnapshot_cmb
    {Ω : Env} {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (h : EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v)) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutBorrow ℓ β τ_p τ_c (v.cyclicSnapshot bases true)) := by
  simpa only [Value.cyclicSnapshot] using h.cyclicSnapshot bases

/-- Retained currents become their initial types without changing either
    lifetime. In particular, an empty current lifetime remains empty. -/
theorem EnvRead.cyclicSnapshot_retained_sharedBorrow
    {Ω : Env} {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hh : PathElem.cycle ∈ π.projs) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π (.shrBorrow ℓ P α₀ τ₀ α τ₀) := by
  simpa only [if_pos hh, Value.cyclicSnapshot, ↓reduceIte] using h.cyclicSnapshot bases

theorem EnvRead.cyclicSnapshot_retained_adt
    {Ω : Env} {π : Path} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : EnvRead Ω π (.adt T n cons αs τs vs))
    (hh : PathElem.cycle ∈ π.projs) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.adt T n true (if cons then αs else none) τs (Values.cyclicSnapshot bases true vs)) := by
  cases cons with
  | false | true =>
      simpa only [if_pos hh, Value.cyclicSnapshot, Bool.or_true, Bool.not_false,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        using h.cyclicSnapshot bases

end BorrowCheck.LLBCA

end
