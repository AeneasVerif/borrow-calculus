module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotPass

@[expose] public section

namespace BorrowCheck.LLBCA

def Value.snapshotChildMode : Value → Bool → Bool
  | .cyclicMutBorrow .., _ | .cyclicResLoan .., _ => true
  | _, hidden => hidden

def Value.snapshotPathMode (v : Value) : PathElems → Bool → Bool :=
  fun P hidden =>
    P.rec (motive := fun _ => Value → Bool → Bool)
      (fun _ mode => mode)
      (fun e _ next source mode =>
        match source.childAt e with
        | none => mode
        | some child => next child (source.snapshotChildMode mode))
      v hidden

private theorem Value.snapshotChildMode_snapshot (v : Value)
    (bases : LoanId → BC.Value) (hidden mode : Bool) :
    (v.cyclicSnapshot bases hidden).snapshotChildMode mode = v.snapshotChildMode mode := by
  cases v with
  | lit | var | tuple | box | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | bot | adt | resLoan | resBorrow | activatedResLoan | activatedResBorrow
  | cyclicResLoan | cyclicResBorrow | ifThenElse =>
      simp only [Value.cyclicSnapshot, Value.snapshotChildMode]

private theorem Value.cyclicSnapshot_child {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (bases : LoanId → BC.Value) (hidden : Bool) :
    (v.cyclicSnapshot bases hidden).childAt e =
      some (c.cyclicSnapshot bases (v.snapshotChildMode hidden)) := by
  cases v with
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
      | var | deref | bot | cycle | loan | field => cases hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow =>
      cases e with
      | var | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | var =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
      | deref | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | box | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
      | var | bot | cycle | loan | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
      | var | deref | bot | loan | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan
  | activatedResBorrow | cyclicResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst c
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α p t inner | deadShrBorrow α t inner | bot inner t =>
      cases e with
      | bot =>
          cases inner with
          | none => simp [Value.childAt] at hc
          | some w =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst c
              simp only [Value.cyclicSnapshot, Value.childAt, Value.cyclicSnapshotOpt,
                Value.snapshotChildMode]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple | adt =>
      cases e with
      | field i =>
          simp only [Value.cyclicSnapshot, Value.childAt, Value.snapshotChildMode]
          exact Values.cyclicSnapshot_lookup hc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

theorem Read.cyclicSnapshot_mode {v r : Value} {P : PathElems}
    (hr : Read v P r) (bases : LoanId → BC.Value) (hidden : Bool) :
    Read (v.cyclicSnapshot bases hidden) P
      (r.cyclicSnapshot bases (v.snapshotPathMode P hidden)) := by
  induction P generalizing v hidden with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst r
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      simp only [Value.snapshotPathMode, hc]
      exact Read.cons_iff.mpr ⟨_, Value.cyclicSnapshot_child hc bases hidden, ih hi _⟩

theorem Read.snapshotPathMode_snapshot {v r : Value} {P : PathElems}
    (hr : Read v P r) (bases : LoanId → BC.Value) (hidden mode : Bool) :
    (v.cyclicSnapshot bases hidden).snapshotPathMode P mode = v.snapshotPathMode P mode := by
  induction P generalizing v hidden mode with
  | nil => rfl
  | cons e P ih =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      simp only [Value.snapshotPathMode, hc, Value.cyclicSnapshot_child hc,
        Value.snapshotChildMode_snapshot]
      exact ih hi _ _

def Env.snapshotPathMode (Ω : Env) (π : Path) : Bool :=
  match Ω.lookup π.pos with
  | none => false
  | some v => v.snapshotPathMode π.projs false

/-- Entering an old cyclic owner, or starting in hidden mode, permanently
    enables hidden mode. CRL also enables it through its retained `.loan`
    child, so absence of `.cycle` alone does not determine the mode. -/
theorem Read.cyclicSnapshot_exact
    {v r : Value} {P : PathElems} (h : Read v P r)
    (bases : LoanId → BC.Value) (hidden : Bool)
    (hh : hidden = true ∨ PathElem.cycle ∈ P) :
    Read (v.cyclicSnapshot bases hidden) P
      (r.cyclicSnapshot bases true) := by
  induction h generalizing hidden with
  | ifThenElse hv hP hr ih =>
      subst_vars
      exact Read.ifThenElse (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | base hP hr =>
      subst_vars
      simp only [List.not_mem_nil, or_false] at hh
      subst hidden
      exact .base rfl rfl
  | var hv hP hr ih =>
      subst_vars
      exact Read.var (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | derefBox hv hP hr ih =>
      subst_vars
      exact Read.derefBox (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | derefMutBorrow hv hP hr ih =>
      subst_vars
      exact Read.derefMutBorrow (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | deadMutBorrow hv hP hr ih =>
      subst_vars
      exact Read.deadMutBorrow (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt])
        rfl (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | deadShrBorrow hv hP hr ih =>
      subst_vars
      exact Read.deadShrBorrow (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt])
        rfl (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | cyclicMutBorrow hv hP hr ih =>
      subst_vars
      exact Read.cyclicMutBorrow (by rw [Value.cyclicSnapshot]) rfl (ih true (.inl rfl))
  | cyclicResLoan hv hP hr ih =>
      subst_vars
      exact Read.cyclicResLoan (by rw [Value.cyclicSnapshot]) rfl (ih true (.inl rfl))
  | resLoan hv hP hr ih =>
      subst_vars
      exact Read.resLoan (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | activatedResLoan hv hP hr ih =>
      subst_vars
      exact Read.activatedResLoan (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | activatedResBorrow hv hP hr ih =>
      subst_vars
      exact Read.activatedResBorrow (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | virtualMutLoan hv hP hr ih =>
      subst_vars
      exact Read.virtualMutLoan (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | fakeMutLoan hv hP hr ih =>
      subst_vars
      exact Read.fakeMutLoan (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | bot hv hP hr ih =>
      subst_vars
      exact Read.bot (by rw [Value.cyclicSnapshot, Value.cyclicSnapshotOpt]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | shrLoan hv hP hr ih =>
      subst_vars
      exact Read.shrLoan (by rw [Value.cyclicSnapshot]) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | fieldTuple hv hget hP hr ih =>
      subst_vars
      exact Read.fieldTuple (by rw [Value.cyclicSnapshot])
        (Values.cyclicSnapshot_lookup hget) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))
  | fieldAdt hv hget hP hr ih =>
      subst_vars
      exact Read.fieldAdt (by rw [Value.cyclicSnapshot])
        (Values.cyclicSnapshot_lookup hget) rfl
        (ih hidden (by simpa only [List.mem_cons, reduceCtorEq, false_or] using hh))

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
      (v.cyclicSnapshot bases (Ω.snapshotPathMode π)) := by
  cases h with
  | base hlook hr =>
      simp only [Env.snapshotPathMode, hlook]
      exact .base (Env.cyclicSnapshot_lookup hlook bases) (hr.cyclicSnapshot_mode bases false)

theorem EnvRead.snapshotPathMode_snapshot
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (bases : LoanId → BC.Value) :
    (Ω.cyclicSnapshot bases).snapshotPathMode π = Ω.snapshotPathMode π := by
  cases h with
  | base hlook hr =>
      simp only [Env.snapshotPathMode, hlook, Env.cyclicSnapshot_lookup hlook]
      exact hr.snapshotPathMode_snapshot bases false false

theorem EnvRead.cyclicSnapshot_retained
    {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (hh : PathElem.cycle ∈ π.projs) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π (v.cyclicSnapshot bases true) := by
  cases h with
  | base hlook hr =>
      exact .base (Env.cyclicSnapshot_lookup hlook bases)
        (hr.cyclicSnapshot_exact bases false (.inr hh))

theorem EnvRead.cyclicSnapshot_cml
    {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutLoan vis ℓ Α_c α (bases ℓ) (List.replicate τs.length (bases ℓ))) := by
  simpa only [Value.cyclicSnapshot] using h.cyclicSnapshot bases

theorem EnvRead.cyclicSnapshot_cmb
    {Ω : Env} {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (h : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v)) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.cyclicMutBorrow ℓ Α_c β τ_p τ_c (v.cyclicSnapshot bases true)) := by
  simpa only [Value.cyclicSnapshot] using h.cyclicSnapshot bases

/-- Retained currents become their initial types without changing either
    lifetime. In particular, an empty current lifetime remains empty. -/
theorem EnvRead.cyclicSnapshot_retained_sharedBorrow
    {Ω : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hh : PathElem.cycle ∈ π.projs) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π (.shrBorrow ℓ α₀ τ₀ α τ₀) := by
  simpa only [Value.cyclicSnapshot, ↓reduceIte] using h.cyclicSnapshot_retained hh bases

theorem EnvRead.cyclicSnapshot_retained_adt
    {Ω : Env} {π : Path} {T : String} {n : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : EnvRead Ω π (.adt T n cons αs τs vs))
    (hh : PathElem.cycle ∈ π.projs) (bases : LoanId → BC.Value) :
    EnvRead (Ω.cyclicSnapshot bases) π
      (.adt T n true (if cons then αs else none) τs (Values.cyclicSnapshot bases true vs)) := by
  cases cons with
  | false | true =>
      simpa only [Value.cyclicSnapshot, Bool.or_true, Bool.not_false,
        Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        using h.cyclicSnapshot_retained hh bases

end BorrowCheck.LLBCA

end
