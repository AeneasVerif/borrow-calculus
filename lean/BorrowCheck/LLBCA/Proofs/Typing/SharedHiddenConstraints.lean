/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedHiddenConstraints — properties of
  `shared_hidden_constraints(Γ, m, v)` (`doc/Proofs/llbca.typ`, § Rvalues).
-/
module

public import BorrowCheck.LLBCA.EvalRvalue
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSat

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The path conditions of `hidden_constraints_valid` for a constraint of shorter lifetime
    `λ`, read below `v` at `P`: `P` enters no cyclic mutable borrow and no cyclic reserved
    loan, and `λ` is below the initial lifetime of every mutable borrow dereferenced by `P` and
    of every reserved loan entered by `P`. -/
def ShcPath (Γ : BC.LftCtx) («λ» : Lifetime) (v : Value) (P : PathElems) : Prop :=
  (∀ P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, P = P₁ ++ PathElem.cycle :: P₂ →
    ¬ Read v P₁ (.cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)) ∧
  (∀ P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c, P = P₁ ++ PathElem.loan :: P₂ →
    ¬ Read v P₁ (.cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)) ∧
  (∀ P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c, P = P₁ ++ PathElem.deref :: P₂ →
    Read v P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c) → BC.LftLe Γ (some «λ») (some α₀)) ∧
  (∀ P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, P = P₁ ++ PathElem.loan :: P₂ →
    Read v P₁ (.resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs) →
    BC.LftLe Γ (some «λ») (some α₀))

theorem ShcPath.nil {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} : ShcPath Γ «λ» v [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P₁ P₂ _ _ _ _ _ _ _ _ hP
    exact absurd hP.symm (List.append_ne_nil_of_right_ne_nil P₁ (List.cons_ne_nil _ _))
  · intro P₁ P₂ _ _ _ _ _ _ _ _ hP
    exact absurd hP.symm (List.append_ne_nil_of_right_ne_nil P₁ (List.cons_ne_nil _ _))
  · intro P₁ P₂ _ _ _ _ _ _ hP
    exact absurd hP.symm (List.append_ne_nil_of_right_ne_nil P₁ (List.cons_ne_nil _ _))
  · intro P₁ P₂ _ _ _ _ _ _ _ _ _ _ _ hP
    exact absurd hP.symm (List.append_ne_nil_of_right_ne_nil P₁ (List.cons_ne_nil _ _))

theorem ShcPath.mono {Γ Γ' : BC.LftCtx} {«λ» : Lifetime} {v : Value} {P : PathElems}
    (hle : BC.Ctx.Le Γ Γ') (h : ShcPath Γ «λ» v P) : ShcPath Γ' «λ» v P :=
  ⟨h.1, h.2.1,
    fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr => hle.lftLe (h.2.2.1 P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr),
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr =>
      hle.lftLe (h.2.2.2 P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr)⟩

/-- One step of a read path: the conditions below the child, and the conditions at `v`
    itself: `v` is not a cyclic mutable borrow entered by `cycle` nor a cyclic reserved loan
    entered by `loan`, and the lifetime condition when `v` is a mutable borrow entered by
    `deref` or a reserved loan entered by `loan`. -/
theorem ShcPath.step {Γ : BC.LftCtx} {«λ» : Lifetime} {v w : Value} {e : PathElem}
    {P : PathElems} (hc : v.childAt e = some w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v = .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c →
      BC.LftLe Γ (some «λ») (some α₀))
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v = .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs → BC.LftLe Γ (some «λ») (some α₀))
    (h : ShcPath Γ «λ» w P) : ShcPath Γ «λ» v (e :: P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hr
    cases P₁ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        have hv := Read.det hr (Read.base rfl rfl)
        exact hcmb ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP.1 hv.symm
    | cons e' P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        exact h.1 P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP (Read.after_child hr hc)
  · intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c hP hr
    cases P₁ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        have hv := Read.det hr (Read.base rfl rfl)
        exact hcrl vis' ℓ' Α_c β₀ β τ_f τs v_c hP.1 hv.symm
    | cons e' P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        exact h.2.1 P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c hP (Read.after_child hr hc)
  · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr
    cases P₁ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        have hv := Read.det hr (Read.base rfl rfl)
        exact hmb ℓ' α₀ α τ_p_0 τ_p v_c hP.1 hv.symm
    | cons e' P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        exact h.2.2.1 P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP (Read.after_child hr hc)
  · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr
    cases P₁ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at hP
        have hv := Read.det hr (Read.base rfl rfl)
        exact hrl res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP.1 hv.symm
    | cons e' P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        exact h.2.2.2 P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP (Read.after_child hr hc)

/-- A value whose children `shared_hidden_constraints` visits is neither a cyclic mutable
    borrow nor a cyclic reserved loan. -/
theorem Value.ShcOpaque.not_cyclicMutBorrow {v : Value} (hop : ¬ v.ShcOpaque)
    {e : PathElem} : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c := by
  intro _ _ _ _ _ _ _ _ _ hv
  subst hv
  exact hop trivial

theorem Value.ShcOpaque.not_cyclicResLoan {v : Value} (hop : ¬ v.ShcOpaque)
    {e : PathElem} : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c := by
  intro _ _ _ _ _ _ _ _ _ hv
  subst hv
  exact hop trivial

/-- The witness of a recorded constraint `c ∈ shared_hidden_constraints(Γ, m, v)`: the mode
    is `shared-exists(ρ)` with `Γ ⊢ c.shorter ≤ ρ`, and `v` holds, at a path `P` satisfying
    the conditions of `hidden_constraints_valid` for `c.shorter`, an ADT value whose hidden
    list contains `c.longer`. -/
def ShcWitness (Γ : LftCtx) (m : BC.ExtSubtypeMode) (c : BC.LftConstraint) (v : Value) :
    Prop :=
  ∃ ρ, m = .sharedExists (some ρ) ∧ BC.LftLe Γ (some c.shorter) (some ρ) ∧
    ∃ P T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) ∧ c.longer ∈ ηs ∧
      ShcPath Γ c.shorter v P

/-- A witness (`ShcWitness`) whose read path only goes through values whose children
    `shared_hidden_constraints` visits (`Value.ShcEdges`). -/
def ShcWitnessE (Γ : LftCtx) (m : BC.ExtSubtypeMode) (c : BC.LftConstraint) (v : Value) :
    Prop :=
  ∃ ρ, m = .sharedExists (some ρ) ∧ BC.LftLe Γ (some c.shorter) (some ρ) ∧
    ∃ P T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) ∧ c.longer ∈ ηs ∧
      ShcPath Γ c.shorter v P ∧ v.ShcEdges P

theorem Value.ShcEdges.nil {v : Value} : v.ShcEdges [] := by
  intro P₁ e P₂ x hP
  exact absurd hP.symm (List.append_ne_nil_of_right_ne_nil P₁ (List.cons_ne_nil _ _))

theorem Value.ShcEdges.step {v w : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some w) (hv : ¬ v.ShcOpaque) (h : w.ShcEdges P) :
    v.ShcEdges (e :: P) := by
  intro P₁ e' P₂ x hP hr
  cases P₁ with
  | nil =>
      have hx := Read.det hr (Read.base rfl rfl)
      subst hx
      exact hv
  | cons e₁ P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      exact h P₁ e' P₂ x hP (Read.after_child hr hc)

theorem Value.ShcEdges.tail {v w : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some w) (h : v.ShcEdges (e :: P)) : w.ShcEdges P := by
  intro P₁ e' P₂ x hP hr
  exact h (e :: P₁) e' P₂ x (by rw [hP]; rfl) (Read.cons_iff.mpr ⟨w, hc, hr⟩)

theorem Value.ShcEdges.head {v : Value} {e : PathElem} {P : PathElems}
    (h : v.ShcEdges (e :: P)) : ¬ v.ShcOpaque :=
  h [] e P v rfl (Read.base rfl rfl)

private theorem ShcWitness.step {Γ : LftCtx} {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    {v w : Value} {e : PathElem} (hc : v.childAt e = some w)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs)
    (hop : ¬ v.ShcOpaque)
    (h : ShcWitnessE Γ m c w) : ShcWitnessE Γ m c v := by
  obtain ⟨ρ, hm, hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP, hE⟩ := h
  refine ⟨ρ, hm, hle, e :: P, T, n, cons, αs?, τs, vs, ηs,
    Read.cons_iff.mpr ⟨w, hc, hr⟩, hη,
    ShcPath.step hc (Value.ShcOpaque.not_cyclicMutBorrow hop)
      (Value.ShcOpaque.not_cyclicResLoan hop) ?_ ?_ hP, hE.step hc hop⟩
  · intro ℓ' α₀ α τ_p_0 τ_p v_c he hv
    exact absurd hv (hmb ℓ' α₀ α τ_p_0 τ_p v_c he)
  · intro res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he hv
    exact absurd hv (hrl res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he)

/-- Crossing a mutable borrow or a reserved loan of initial lifetime `α₀`. -/
private theorem ShcWitness.cross {Γ : LftCtx} {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    {v w : Value} {e : PathElem} {α₀ : Lifetime} (hc : v.childAt e = some w)
    (hmb : ∀ ℓ' α₀' α τ_p_0 τ_p v_c, e = .deref → v = .mutBorrow ℓ' α₀' α τ_p_0 τ_p v_c →
      α₀' = α₀)
    (hrl : ∀ res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v = .resLoan res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs → α₀' = α₀)
    (hop : ¬ v.ShcOpaque)
    (h : ShcWitnessE Γ (BC.ExtSubtypeMode.cross Γ m (some α₀)) c w) :
    ShcWitnessE Γ m c v := by
  obtain ⟨ρ', hm', hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP, hE⟩ := h
  have key : ∃ ρ, m = .sharedExists (some ρ) ∧ BC.LftLe Γ (some ρ') (some ρ) ∧
      BC.LftLe Γ (some ρ') (some α₀) := by
    match m, hm' with
    | .sharedExists (some ρ), hm' =>
        simp only [BC.ExtSubtypeMode.cross] at hm'
        split_ifs at hm' with h₁ h₂
        · cases hm'
          exact ⟨ρ', rfl, BC.LftLe.refl rfl, h₁⟩
        · cases hm'
          exact ⟨ρ, rfl, h₂, BC.LftLe.refl rfl⟩
    | .sharedExists none, hm' =>
        simp only [BC.ExtSubtypeMode.cross] at hm'
        split_ifs at hm' with h₁ h₂
        · cases hm'
        · exact absurd (BC.LftLe.deadLe BC.LftDead.empty) h₁
    | .sharedStrict, hm' => simp [BC.ExtSubtypeMode.cross] at hm'
    | .regular, hm' => simp [BC.ExtSubtypeMode.cross] at hm'
    | .fnptr, hm' => simp [BC.ExtSubtypeMode.cross] at hm'
  obtain ⟨ρ, hm, hρ, hα⟩ := key
  refine ⟨ρ, hm, hle.trans hρ, e :: P, T, n, cons, αs?, τs, vs, ηs,
    Read.cons_iff.mpr ⟨w, hc, hr⟩, hη,
    ShcPath.step hc (Value.ShcOpaque.not_cyclicMutBorrow hop)
      (Value.ShcOpaque.not_cyclicResLoan hop) ?_ ?_ hP, hE.step hc hop⟩
  · intro ℓ' α₀' α τ_p_0 τ_p v_c he hv
    rw [hmb ℓ' α₀' α τ_p_0 τ_p v_c he hv]
    exact hle.trans hα
  · intro res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs he hv
    rw [hrl res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs he hv]
    exact hle.trans hα

private theorem shc_wrap {Γ : LftCtx} {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    {v : Value} {S : Finset BC.LftConstraint}
    (h : m ≠ .sharedStrict → Value.sharedHiddenConstraints Γ m v = S)
    (hc : c ∈ Value.sharedHiddenConstraints Γ m v) : c ∈ S := by
  by_cases hm : m = .sharedStrict
  · subst hm
    simp [Value.sharedHiddenConstraints] at hc
  · rw [h hm] at hc
    exact hc

private theorem shc_leaf {Γ : LftCtx} {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    {v : Value} (h : m ≠ .sharedStrict → Value.sharedHiddenConstraints Γ m v = ∅)
    (hc : c ∈ Value.sharedHiddenConstraints Γ m v) : False := by
  by_cases hm : m = .sharedStrict
  · subst hm
    simp [Value.sharedHiddenConstraints] at hc
  · rw [h hm] at hc
    exact Finset.notMem_empty c hc

private theorem mem_foldl_shc {Γ : LftCtx} {m : BC.ExtSubtypeMode} {c : BC.LftConstraint}
    {vs : List Value}
    (h : c ∈ vs.foldl (fun acc v => acc ∪ Value.sharedHiddenConstraints Γ m v) ∅) :
    ∃ k, ∃ hk : k < vs.length, c ∈ Value.sharedHiddenConstraints Γ m vs[k] := by
  obtain h | ⟨w, hw, hc⟩ := (mem_foldl_union _ vs ∅ c).mp h
  · exact absurd h (Finset.notMem_empty c)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact ⟨k, hk, hc⟩

/-- Every constraint recorded by `shared_hidden_constraints(Γ, m, v)` has a witness along a
    path that `shared_hidden_constraints` visits. -/
theorem Value.sharedHiddenConstraints_witnessE {Γ : LftCtx} :
    ∀ (v : Value) (m : BC.ExtSubtypeMode) (c : BC.LftConstraint),
      c ∈ Value.sharedHiddenConstraints Γ m v → ShcWitnessE Γ m c v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode)
      (c : BC.LftConstraint), c ∈ Value.sharedHiddenConstraints Γ m v →
      ShcWitnessE Γ m c v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m c hc
        have ihc : ∀ {w : Value} {e : PathElem}, v.childAt e = some w →
            ∀ m c, c ∈ Value.sharedHiddenConstraints Γ m w → ShcWitnessE Γ m c w :=
          fun hw => ih _ (by have := Value.sizeOf_childAt hw; omega)
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            exact (shc_leaf (fun _ => by simp [Value.sharedHiddenConstraints]) hc).elim
        | bot v_b τ =>
            cases v_b with
            | none =>
                exact (shc_leaf (fun _ => by simp [Value.sharedHiddenConstraints]) hc).elim
            | some w =>
                have hcw : (Value.bot (some w) τ).childAt .bot = some w := rfl
                refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
                  (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw m c ?_)
                exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | box w =>
            have hcw : (Value.box w).childAt .deref = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ _ hv => by cases hv)
              (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | virtualMutLoan α₀ α w τ_f τs =>
            have hcw : (Value.virtualMutLoan α₀ α w τ_f τs).childAt .loan = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | fakeMutLoan α w =>
            have hcw : (Value.fakeMutLoan α w).childAt .loan = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | shrLoan vis ℓ α w =>
            have hcw : (Value.shrLoan vis ℓ α w).childAt .loan = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | activatedResBorrow α τ_p β τ_f w =>
            have hcw : (Value.activatedResBorrow α τ_p β τ_f w).childAt .loan = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            have hcw : (Value.activatedResLoan α τ_p τ_c β τ_f w ηs).childAt .loan = some w :=
              rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | ghost w ηs =>
            have hcw : (Value.ghost w ηs).childAt .loan = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | ifThenElse s b w τ_i_0 τ =>
            have hcw : (Value.ifThenElse s b w τ_i_0 τ).childAt .ifThenElse = some w := rfl
            refine ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw m c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            have hcw : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).childAt .deref = some w := rfl
            refine ShcWitness.cross (α₀ := α₀) hcw
              (fun _ _ _ _ _ _ _ hv => by cases hv; rfl)
              (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw _ c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            have hcw : (Value.resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs).childAt .loan =
                some w := rfl
            refine ShcWitness.cross (α₀ := α₀) hcw
              (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv; rfl) (fun h => h) (ihc hcw _ c ?_)
            exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
        | tuple vs =>
            have hc' : c ∈ vs.foldl
                (fun acc v => acc ∪ Value.sharedHiddenConstraints Γ m v) ∅ := by
              exact shc_wrap (fun _ => by simp [Value.sharedHiddenConstraints]) hc
            obtain ⟨k, hk, hck⟩ := mem_foldl_shc hc'
            have hcw : (Value.tuple vs).childAt (.field k) = some vs[k] := by
              simp [Value.childAt, hk]
            exact ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw m c hck)
        | adt T n cons αs? τs vs ηs =>
            match m, hc with
            | .sharedExists (some ρ), hc =>
                simp only [Value.sharedHiddenConstraints, Finset.mem_union,
                  List.mem_toFinset, List.mem_map] at hc
                rcases hc with ⟨η, hη, rfl⟩ | hc
                · exact ⟨ρ, rfl, BC.LftLe.refl rfl, [], T, n, cons, αs?, τs, vs, ηs,
                    Read.base rfl rfl, hη, ShcPath.nil, Value.ShcEdges.nil⟩
                · obtain ⟨k, hk, hck⟩ := mem_foldl_shc hc
                  have hcw : (Value.adt T n cons αs? τs vs ηs).childAt (.field k) =
                      some vs[k] := by
                    simp [Value.childAt, hk]
                  exact ShcWitness.step hcw (fun _ _ _ _ _ _ he => by cases he)
                    (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (ihc hcw _ c hck)
            | .sharedExists none, hc => simp [Value.sharedHiddenConstraints] at hc
            | .sharedStrict, hc => simp [Value.sharedHiddenConstraints] at hc
            | .regular, hc => simp [Value.sharedHiddenConstraints] at hc
            | .fnptr, hc => simp [Value.sharedHiddenConstraints] at hc
  intro v m c hc
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m c hc

/-- Every constraint recorded by `shared_hidden_constraints(Γ, m, v)` has a witness. -/
theorem Value.sharedHiddenConstraints_witness {Γ : LftCtx} :
    ∀ (v : Value) (m : BC.ExtSubtypeMode) (c : BC.LftConstraint),
      c ∈ Value.sharedHiddenConstraints Γ m v → ShcWitness Γ m c v := by
  intro v m c hc
  obtain ⟨ρ, hm, hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP, -⟩ :=
    Value.sharedHiddenConstraints_witnessE v m c hc
  exact ⟨ρ, hm, hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩

theorem ShcPath.tail {Γ : BC.LftCtx} {«λ» : Lifetime} {v w : Value} {e : PathElem}
    {P : PathElems} (hc : v.childAt e = some w) (h : ShcPath Γ «λ» v (e :: P)) :
    ShcPath Γ «λ» w P :=
  ⟨fun P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hr =>
      h.1 (e :: P₁) P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c (by rw [hP]; rfl)
        (Read.cons_iff.mpr ⟨w, hc, hr⟩),
    fun P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c hP hr =>
      h.2.1 (e :: P₁) P₂ vis' ℓ' Α_c β₀ β τ_f τs v_c (by rw [hP]; rfl)
        (Read.cons_iff.mpr ⟨w, hc, hr⟩),
    fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr =>
      h.2.2.1 (e :: P₁) P₂ ℓ' α₀ α τ_p_0 τ_p v_c (by rw [hP]; rfl)
        (Read.cons_iff.mpr ⟨w, hc, hr⟩),
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr =>
      h.2.2.2 (e :: P₁) P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs (by rw [hP]; rfl)
        (Read.cons_iff.mpr ⟨w, hc, hr⟩)⟩

/-- **Converse of the witness lemma**: an ADT value read along a path that
    `shared_hidden_constraints` visits, satisfying the path conditions for `λ`, records
    `λ ≤ η` in `shared-exists(λ)` for each `η` of its hidden list. -/
theorem Value.mem_sharedHiddenConstraints_of_read {Γ : LftCtx} {«λ» η : Lifetime}
    {v x : Value} {P : PathElems} (hr : Read v P x) :
    ∀ {T n cons αs? τs vs ηs}, x = .adt T n cons αs? τs vs ηs → η ∈ ηs →
      ShcPath Γ «λ» v P → v.ShcEdges P →
      (⟨«λ», η⟩ : BC.LftConstraint) ∈
        Value.sharedHiddenConstraints Γ (.sharedExists (some «λ»)) v := by
  induction hr with
  | base hP hv =>
      intro T n cons αs? τs vs ηs hx hη _ _
      subst hP hv hx
      simp only [Value.sharedHiddenConstraints, Finset.mem_union, List.mem_toFinset,
        List.mem_map]
      exact Or.inl ⟨η, hη, rfl⟩
  | var hv hP _ _ =>
      intro T n cons αs? τs vs ηs _ _ _ hE
      subst hv hP
      exact absurd trivial hE.head
  | cyclicMutBorrow hv hP _ _ =>
      intro T n cons αs? τs vs ηs _ _ _ hE
      subst hv hP
      exact absurd trivial hE.head
  | cyclicResLoan hv hP _ _ =>
      intro T n cons αs? τs vs ηs _ _ _ hE
      subst hv hP
      exact absurd trivial hE.head
  | derefBox hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | derefMutBorrow hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      have hα := hS.2.2.1 [] _ _ _ _ _ _ _ rfl (Read.base rfl rfl)
      simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | virtualMutLoan hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | fakeMutLoan hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | bot hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | shrLoan hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | activatedResBorrow hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | resLoan hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      have hα := hS.2.2.2 [] _ _ _ _ _ _ _ _ _ _ _ _ rfl (Read.base rfl rfl)
      simp only [Value.sharedHiddenConstraints, BC.ExtSubtypeMode.cross, if_pos hα]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | activatedResLoan hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | ghost hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)
  | @fieldTuple v₀ v' v_i ws i projs Pi hv hi hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      have hi : (Value.tuple ws).childAt (.field i) = some v_i := hi
      simp only [Value.sharedHiddenConstraints]
      exact (mem_foldl_union _ _ ∅ _).mpr
        (Or.inr ⟨_, List.mem_of_getElem? (by exact hi), ih hx hη (hS.tail hi) (hE.tail hi)⟩)
  | @fieldAdt v₀ v' υ_f T' n' cons' αs'? τs' υs ηs' f projs Pi hv hi hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      have hi : (Value.adt T' n' cons' αs'? τs' υs ηs').childAt (.field f) = some υ_f := hi
      simp only [Value.sharedHiddenConstraints, Finset.mem_union]
      exact Or.inr ((mem_foldl_union _ _ ∅ _).mpr
        (Or.inr ⟨_, List.mem_of_getElem? (by exact hi), ih hx hη (hS.tail hi) (hE.tail hi)⟩))
  | ifThenElse hv hP _ ih =>
      intro T n cons αs? τs vs ηs hx hη hS hE
      subst hv hP
      simp only [Value.sharedHiddenConstraints]
      exact ih hx hη (hS.tail rfl) (hE.tail rfl)

/-- `cross` only depends on the entailment of the context. -/
theorem BC.ExtSubtypeMode.cross_congr {Γ Γ' : BC.LftCtx}
    (h : ∀ a b, BC.LftLe Γ a b ↔ BC.LftLe Γ' a b) (m : BC.ExtSubtypeMode)
    (β : Option Lifetime) : BC.ExtSubtypeMode.cross Γ m β = BC.ExtSubtypeMode.cross Γ' m β := by
  cases m with
  | sharedExists ρ =>
      simp only [BC.ExtSubtypeMode.cross]
      by_cases h₁ : BC.LftLe Γ ρ β
      · rw [if_pos h₁, if_pos ((h ρ β).mp h₁)]
      · rw [if_neg h₁, if_neg (fun h' => h₁ ((h ρ β).mpr h'))]
        by_cases h₂ : BC.LftLe Γ β ρ
        · rw [if_pos h₂, if_pos ((h β ρ).mp h₂)]
        · rw [if_neg h₂, if_neg (fun h' => h₂ ((h β ρ).mpr h'))]
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl

/-- `shared_hidden_constraints(Γ, m, v)` only depends on the entailment of `Γ`. -/
theorem Value.sharedHiddenConstraints_congr {Γ Γ' : LftCtx}
    (h : ∀ a b, BC.LftLe Γ a b ↔ BC.LftLe Γ' a b) :
    ∀ (m : BC.ExtSubtypeMode) (v : Value),
      Value.sharedHiddenConstraints Γ m v = Value.sharedHiddenConstraints Γ' m v := by
  have key : ∀ n, ∀ (v : Value), sizeOf v < n → ∀ (m : BC.ExtSubtypeMode),
      Value.sharedHiddenConstraints Γ m v = Value.sharedHiddenConstraints Γ' m v := by
    intro n
    induction n with
    | zero => intro v hv; omega
    | succ n ih =>
        intro v hv m
        by_cases hm : m = .sharedStrict
        · subst hm
          simp [Value.sharedHiddenConstraints]
        have hfold : ∀ (m' : BC.ExtSubtypeMode) (vs : List Value), sizeOf vs < sizeOf v →
            vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ m' w) ∅ =
              vs.foldl (fun acc w => acc ∪ Value.sharedHiddenConstraints Γ' m' w) ∅ := by
          intro m' vs hvs
          apply List.foldl_ext
          intro acc w hw
          have := List.sizeOf_lt_of_mem hw
          rw [ih w (by omega) m']
        cases v with
        | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr =>
            simp [Value.sharedHiddenConstraints]
        | bot v_b τ =>
            cases v_b with
            | none => simp [Value.sharedHiddenConstraints]
            | some w =>
                simp only [Value.sharedHiddenConstraints]
                exact ih w (by simp at hv; omega) m
        | box w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | fakeMutLoan α w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | shrLoan vis ℓ α w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResBorrow α τ_p β τ_f w =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | activatedResLoan α τ_p τ_c β τ_f w ηs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ghost w ηs =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | ifThenElse s b w τ_i_0 τ =>
            simp only [Value.sharedHiddenConstraints]
            exact ih w (by simp at hv; omega) m
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.sharedHiddenConstraints]
            rw [BC.ExtSubtypeMode.cross_congr h]
            exact ih w (by simp at hv; omega) _
        | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
            simp only [Value.sharedHiddenConstraints]
            rw [BC.ExtSubtypeMode.cross_congr h]
            exact ih w (by simp at hv; omega) _
        | tuple vs =>
            simp only [Value.sharedHiddenConstraints]
            exact hfold m vs (by simp)
        | adt T n cons αs? τs vs ηs =>
            match m, hm with
            | .sharedExists (some ρ), _ =>
                simp only [Value.sharedHiddenConstraints]
                rw [hfold _ vs (by simp; omega)]
            | .sharedExists none, _ => simp [Value.sharedHiddenConstraints]
            | .regular, _ => simp [Value.sharedHiddenConstraints]
            | .fnptr, _ => simp [Value.sharedHiddenConstraints]
  intro m v
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) m

/-- `shc_closed(Γ, Ω)` only depends on the entailment and the hidden lifetimes of `Γ`. -/
theorem ShcClosed.congr {Γ Γ' : LftCtx} {Ω : Env}
    (h : ∀ a b, BC.LftLe Γ a b ↔ BC.LftLe Γ' a b) (hh : Γ'.hidden = Γ.hidden)
    (hs : ShcClosed Γ Ω) : ShcClosed Γ' Ω := by
  intro π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb hα hl c hc
  rw [← Value.sharedHiddenConstraints_congr h] at hc
  exact (h _ _).mp (hs π_b ℓ α₀ τ₀ α τ π_l vis ρ v_l hb (hh ▸ hα) hl c hc)

/-- In the mode `shared-exists(∅)` nothing is recorded. -/
theorem Value.sharedHiddenConstraints_none {Γ : LftCtx} (v : Value) :
    Value.sharedHiddenConstraints Γ (.sharedExists none) v = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro c hc
  obtain ⟨ρ, hm, -⟩ := Value.sharedHiddenConstraints_witness v _ c hc
  cases hm

/-- The longer lifetime of a recorded constraint is a hidden lifetime of an ADT value of
    `v`. -/
theorem Value.sharedHiddenConstraints_longer {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {c : BC.LftConstraint} (hc : c ∈ Value.sharedHiddenConstraints Γ m v) :
    ∃ P T n cons αs? τs vs ηs, Read v P (.adt T n cons αs? τs vs ηs) ∧ c.longer ∈ ηs := by
  obtain ⟨_, _, _, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, _⟩ :=
    Value.sharedHiddenConstraints_witness v m c hc
  exact ⟨P, T, n, cons, αs?, τs, vs, ηs, hr, hη⟩

/-- Hidden lifetimes are only below hidden lifetimes (`LftCtx.hiddenConstraints`; a hidden
    lifetime is live, so `Lft-Dead-Le` does not apply): a lifetime below one which is not hidden
    is not hidden. -/
theorem LftCtx.not_hidden_of_le {Γ : LftCtx} {a b : Lifetime}
    (h : BC.LftLe Γ (some a) (some b)) (hb : b ∉ Γ.hidden) : a ∉ Γ.hidden := by
  have key : ∀ {x y : Option Lifetime}, BC.LftLe Γ x y → ∀ a, x = some a → a ∈ Γ.hidden →
      ∃ b, y = some b ∧ b ∈ Γ.hidden := by
    intro x y hxy
    induction hxy with
    | refl heq =>
        intro a hx ha
        exact ⟨a, heq ▸ hx, ha⟩
    | assum hc =>
        intro a hx ha
        cases hx
        exact ⟨_, rfl, Γ.hiddenConstraints _ hc ha⟩
    | trans _ _ ih₁ ih₂ =>
        intro a hx ha
        obtain ⟨b, hb, hbh⟩ := ih₁ a hx ha
        exact ih₂ b hb hbh
    | deadLe hd =>
        intro a hx ha
        subst hx
        cases hd with
        | mem hn => exact absurd (Γ.hiddenLive ha) hn
  intro ha
  obtain ⟨b', hb', hbh⟩ := key h a rfl ha
  cases hb'
  exact hb hbh

/-- The shorter lifetime of a constraint recorded in `shared-exists(β)` is below `β`, hence not
    hidden when `β` is not. -/
theorem Value.sharedHiddenConstraints_shorter_not_hidden {Γ : LftCtx} {β : Lifetime}
    {v : Value} {c : BC.LftConstraint} (hβ : β ∉ Γ.hidden)
    (hc : c ∈ Value.sharedHiddenConstraints Γ (.sharedExists (some β)) v) :
    c.shorter ∉ Γ.hidden := by
  obtain ⟨ρ, hm, hle, -⟩ := Value.sharedHiddenConstraints_witness v _ c hc
  cases hm
  exact LftCtx.not_hidden_of_le hle hβ

/-- A child read in the same mode records no more than its parent. -/
theorem Value.sharedHiddenConstraints_child_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {v w : Value}
    (h : m ≠ .sharedStrict →
      Value.sharedHiddenConstraints Γ m v = Value.sharedHiddenConstraints Γ m w) :
    Value.sharedHiddenConstraints Γ m w ⊆ Value.sharedHiddenConstraints Γ m v := by
  by_cases hm : m = .sharedStrict
  · subst hm
    simp [Value.sharedHiddenConstraints]
  · rw [h hm]

theorem Value.sharedHiddenConstraints_tuple_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {vs : List Value} (k : Nat) (hk : k < vs.length) :
    Value.sharedHiddenConstraints Γ m vs[k] ⊆ Value.sharedHiddenConstraints Γ m (.tuple vs) := by
  intro c hc
  by_cases hm : m = .sharedStrict
  · subst hm
    simp [Value.sharedHiddenConstraints] at hc
  · simp only [Value.sharedHiddenConstraints]
    exact (mem_foldl_union _ vs ∅ c).mpr (Or.inr ⟨vs[k], List.getElem_mem hk, hc⟩)

theorem Value.sharedHiddenConstraints_adt_subset {Γ : LftCtx} {m : BC.ExtSubtypeMode}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} (k : Nat) (hk : k < vs.length) :
    Value.sharedHiddenConstraints Γ m vs[k] ⊆
      Value.sharedHiddenConstraints Γ m (.adt T n cons αs? τs vs ηs) := by
  intro c hc
  obtain ⟨ρ, rfl, -⟩ := Value.sharedHiddenConstraints_witness _ _ c hc
  simp only [Value.sharedHiddenConstraints, Finset.mem_union]
  exact Or.inr ((mem_foldl_union _ vs ∅ c).mpr (Or.inr ⟨vs[k], List.getElem_mem hk, hc⟩))

theorem Value.sharedHiddenConstraints_adt_mem {Γ : LftCtx} {ρ : Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} (l : Nat) (hl : l < ηs.length) :
    (⟨ρ, ηs[l]⟩ : BC.LftConstraint) ∈
      Value.sharedHiddenConstraints Γ (.sharedExists (some ρ)) (.adt T n cons αs? τs vs ηs) := by
  simp only [Value.sharedHiddenConstraints, Finset.mem_union, List.mem_toFinset, List.mem_map]
  exact Or.inl ⟨ηs[l], List.getElem_mem hl, rfl⟩

/-- The constraints recorded for a child read in the same mode hold when those of the parent
    hold. -/
theorem Value.sharedHiddenConstraints_hyp_child {Γ₀ : LftCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {v w : Value}
    (h : m ≠ .sharedStrict →
      Value.sharedHiddenConstraints Γ₀ m v = Value.sharedHiddenConstraints Γ₀ m w)
    (hs : ∀ c ∈ Value.sharedHiddenConstraints Γ₀ m v, BC.LftLe Γ (some c.shorter) (some c.longer)) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ₀ m w, BC.LftLe Γ (some c.shorter) (some c.longer) :=
  fun c hc => hs c (Value.sharedHiddenConstraints_child_subset h hc)

/-- Nothing is recorded in `shared-strict`. -/
theorem Value.sharedHiddenConstraints_sharedStrict_hyp {Γ₀ : LftCtx} {Γ : BC.LftCtx}
    {v : Value} :
    ∀ c ∈ Value.sharedHiddenConstraints Γ₀ .sharedStrict v,
      BC.LftLe Γ (some c.shorter) (some c.longer) := by
  intro c hc
  simp [Value.sharedHiddenConstraints] at hc

/-- In a shared mode, the recorded constraints hold when they hold in every mode
    `shared-exists(ρ)` with `ρ` a lifetime (nothing is recorded otherwise). -/
theorem Value.sharedHiddenConstraints_hyp_cases {Γ₀ : LftCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {v : Value} (hm : m.IsShared)
    (hex : ∀ ρ, m = .sharedExists (some ρ) →
      ∀ c ∈ Value.sharedHiddenConstraints Γ₀ m v, BC.LftLe Γ (some c.shorter) (some c.longer)) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ₀ m v, BC.LftLe Γ (some c.shorter) (some c.longer) := by
  rcases hm with hm | ⟨ρ, hm⟩
  · subst hm
    exact Value.sharedHiddenConstraints_sharedStrict_hyp
  · cases ρ with
    | none =>
        subst hm
        intro c hc
        simp [Value.sharedHiddenConstraints_none] at hc
    | some ρ => exact hex ρ hm

/-! ### `Γ ∪ C` for hidden constraints -/

/-- Extending `Γ` with constraints whose longer lifetimes are hidden (hence live) kills
    nothing: the lifetime context of `Γ ∪ C` has the live and frozen lifetimes of `Γ`, and
    its constraints are those of `Γ` and those of `C` between live lifetimes. -/
theorem LftCtx.extendC_hidden {Γ : LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.longer ∈ Γ.hidden) :
    (Γ.extendC C).live = Γ.live ∧ (Γ.extendC C).frozen = Γ.frozen ∧
      ∀ c, c ∈ (Γ.extendC C).constraints ↔
        c ∈ Γ.constraints ∨ (c ∈ C ∧ c.shorter ∈ Γ.live) := by
  have hkilled : Γ.toLftCtx.extendKilled []
      (C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint))) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨-, c, hc, -, hdead⟩ := BC.LftCtx.mem_extendKilled.mp hx
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    have hl : c'.longer ∈ Γ.live := Γ.hiddenLive (hC c' (Finset.mem_toList.mp hc'))
    cases hdead with
    | mem hn => exact hn (BC.LftCtx.mem_extendPre_live.mpr (Or.inl hl))
  have heq : Γ.extendC C = (Γ.toLftCtx.extendPre []
      (C.toList.map (fun c => (⟨some c.shorter, some c.longer⟩ : BC.LftOptConstraint)))).killSet
        ∅ := by
    rw [← hkilled]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    ext x
    simp [BC.LftCtx.killSet, BC.LftCtx.extendPre]
  · rw [heq]
    ext x
    simp [BC.LftCtx.killSet, BC.LftCtx.extendPre]
  · intro c
    rw [heq]
    obtain ⟨u, v⟩ := c
    simp only [BC.LftCtx.killSet, BC.LftCtx.extendPre, Finset.notMem_empty, false_and,
      exists_false, not_false_eq_true, Finset.mem_union, Finset.mem_filter, List.mem_toFinset,
      List.mem_filterMap, List.mem_map, Finset.mem_toList, List.toFinset_nil, Finset.union_empty,
      and_true, exists_exists_and_eq_and, Option.some.injEq, BC.LftConstraint.mk.injEq]
    constructor
    · rintro (h | ⟨⟨c', hc', rfl, rfl⟩, hu, -⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc', hu⟩
    · rintro (h | ⟨hc, hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨⟨u, v⟩, hc, rfl, rfl⟩, hu, Γ.hiddenLive (hC _ hc)⟩

/-- `Γ ∪ C`, for constraints whose longer lifetimes are hidden, is a well-formed LLBCα
    context with the hidden lifetimes of `Γ`. -/
theorem LftCtx.exists_extendC_hidden {Γ : LftCtx} {C : Finset BC.LftConstraint}
    (hC : ∀ c ∈ C, c.longer ∈ Γ.hidden) :
    ∃ Γ' : LftCtx, Γ'.IsExtendC Γ C ∧ Γ'.hidden = Γ.hidden ∧ Γ'.live = Γ.live ∧
      Γ'.frozen = Γ.frozen ∧
      ∀ c, c ∈ Γ'.constraints ↔ c ∈ Γ.constraints ∨ (c ∈ C ∧ c.shorter ∈ Γ.live) := by
  obtain ⟨hlive, hfrozen, hcons⟩ := LftCtx.extendC_hidden hC
  refine ⟨⟨Γ.extendC C, Γ.hidden, hlive ▸ Γ.hiddenLive, hfrozen ▸ Γ.hiddenFrozen, ?_⟩,
    ⟨rfl, ?_⟩, rfl, hlive, hfrozen, hcons⟩
  · intro c hc hs
    rcases (hcons c).mp hc with hc | ⟨hc, -⟩
    · exact Γ.hiddenConstraints c hc hs
    · exact hC c hc
  · show Γ.hidden = Γ.hidden ∩ (Γ.extendC C).live
    rw [hlive]
    exact (Finset.inter_eq_left.mpr Γ.hiddenLive).symm

/-- Adding hidden constraints (`c.longer` hidden) leaves BC's view unchanged:
    `toBC(Γ') = toBC(Γ)`. -/
theorem LftCtx.toBC_eq_of_hiddenConstraints {Γ Γ' : LftCtx}
    (hhidden : Γ'.hidden = Γ.hidden) (hlive : Γ'.live = Γ.live) (hfrozen : Γ'.frozen = Γ.frozen)
    (hcons : ∀ c, c ∈ Γ'.constraints ↔ c ∈ Γ.constraints ∨ (c.longer ∈ Γ.hidden ∧ c ∈ Γ'.constraints)) :
    Γ'.toBC = Γ.toBC := by
  apply BC.LftCtx.ext
  · simp only [LftCtx.toBC, hlive, hhidden]
  · simp only [LftCtx.toBC, hfrozen]
  · ext c
    simp only [LftCtx.toBC, Finset.mem_filter, hhidden]
    constructor
    · rintro ⟨hc, hs, hl⟩
      rcases (hcons c).mp hc with hc | ⟨hh, -⟩
      · exact ⟨hc, hs, hl⟩
      · exact absurd hh hl
    · rintro ⟨hc, hs, hl⟩
      exact ⟨(hcons c).mpr (Or.inl hc), hs, hl⟩

/-- `Γ ≤ Γ'` when `Γ'` only adds constraints and keeps the live lifetimes. -/
theorem LftCtx.ctxLe_of_constraints_subset {Γ Γ' : LftCtx} (hlive : Γ'.live = Γ.live)
    (hsub : Γ.constraints ⊆ Γ'.constraints) : BC.Ctx.Le Γ Γ' :=
  ⟨fun _ hc => BC.LftLe.assum (hsub hc),
    fun x hx => BC.LftDead.mem (fun h => hx (by
      show x ∈ Γ.live
      rw [← hlive]
      exact h))⟩

/-! ### Saturation of the hidden constraints inside a value (Lean-only)

The provenance of a `shared-exists(ρ)` mode that `SharedSubtypeVT.trans` needs: every hidden
constraint `λ ≤ η` justified inside the viewed value for a lifetime `λ` below `ρ` is entailed.
It holds for the content of a shared loan `SL(ℓ, ρ_ℓ, v_l)` of a saturated environment and a
mode lifetime `ρ ≤ ρ_ℓ` not hidden, and it is inherited by the components of the value (with
the crossing lifetimes of mutable borrows and reserved loans). -/

/-- The path conditions of `hidden_constraints_valid` are those of `ShcPath`. -/
theorem shcPath_iff {Γ : BC.LftCtx} {«λ» : Lifetime} {v : Value} {P : PathElems} :
    ShcPath Γ «λ» v P ↔ HiddenPathConds Γ «λ» v P :=
  Iff.rfl

theorem HiddenLogicalRead.mono {Γ Γ' : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v w : Value}
    (hle : BC.Ctx.Le Γ Γ') (h : HiddenLogicalRead Γ Ω «λ» v w) : HiddenLogicalRead Γ' Ω «λ» v w := by
  induction h with
  | read hr hP => exact .read hr (ShcPath.mono hle hP)
  | cml hr hP hb _ ih => exact .cml hr (ShcPath.mono hle hP) hb ih
  | crb hr hP hl hβ _ ih => exact .crb hr (ShcPath.mono hle hP) hl (hle.lftLe hβ) ih

/-- A logical read transports to a context entailing the orderings from its shorter lifetime. -/
theorem HiddenLogicalRead.map_le {Γ Γ' : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v w : Value}
    (f : ∀ x, BC.LftLe Γ (some «λ») (some x) → BC.LftLe Γ' (some «λ») (some x))
    (h : HiddenLogicalRead Γ Ω «λ» v w) : HiddenLogicalRead Γ' Ω «λ» v w := by
  have hc : ∀ {u : Value} {P : PathElems}, HiddenPathConds Γ «λ» u P → HiddenPathConds Γ' «λ» u P :=
    fun hP => ⟨hP.1, hP.2.1,
      fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hQ hb => f _ (hP.2.2.1 P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hQ hb),
      fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hQ hb =>
        f _ (hP.2.2.2 P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hQ hb)⟩
  induction h with
  | read hr hP => exact .read hr (hc hP)
  | cml hr hP hb _ ih => exact .cml hr (hc hP) hb ih
  | crb hr hP hl hβ _ ih => exact .crb hr (hc hP) hl (f _ hβ) ih

/-- Lean-only: the jump targets of `Ω'` (the cyclic mutable borrows and the cyclic reserved
    loans, with their contents) are jump targets of `Ω`. -/
def Env.JumpsIn (Ω' Ω : Env) : Prop :=
  (∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω' π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π', EnvRead Ω π' (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)) ∧
  (∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω' π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π', EnvRead Ω π' (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c))

theorem Env.JumpsIn.refl (Ω : Env) : Env.JumpsIn Ω Ω :=
  ⟨fun {π _ _ _ _ _ _ _ _} hr => ⟨π, hr⟩, fun {π _ _ _ _ _ _ _ _} hr => ⟨π, hr⟩⟩

theorem Env.JumpsIn.trans {Ω₁ Ω₂ Ω₃ : Env} (h₁₂ : Env.JumpsIn Ω₁ Ω₂) (h₂₃ : Env.JumpsIn Ω₂ Ω₃) :
    Env.JumpsIn Ω₁ Ω₃ := by
  constructor
  · intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hr
    obtain ⟨π', hr'⟩ := h₁₂.1 hr
    exact h₂₃.1 hr'
  · intro π vis ℓ Α β₀ β τ_f τs v_c hr
    obtain ⟨π', hr'⟩ := h₁₂.2 hr
    exact h₂₃.2 hr'

theorem HiddenLogicalRead.of_jumpsIn {Γ : BC.LftCtx} {Ω Ω' : Env} {«λ» : Lifetime} {v w : Value}
    (hin : Env.JumpsIn Ω Ω') (h : HiddenLogicalRead Γ Ω «λ» v w) : HiddenLogicalRead Γ Ω' «λ» v w := by
  induction h with
  | read hr hP => exact .read hr hP
  | cml hr hP hb _ ih =>
      obtain ⟨π', hb'⟩ := hin.1 hb
      exact .cml hr hP hb' ih
  | crb hr hP hl hβ _ ih =>
      obtain ⟨π', hl'⟩ := hin.2 hl
      exact .crb hr hP hl' hβ ih

/-- The values below a root of `hidden_constraints_valid` that the justification of a
    constraint uses: an ADT value (the end of the logical read), the start of a jump (a cyclic
    mutable loan or a cyclic reserved borrow), or a bottom holding a value (a root). Proof-only. -/
def Value.HiddenRootHead : Value → Prop
  | .adt .. => True
  | .cyclicMutLoan .. => True
  | .cyclicResBorrow .. => True
  | .bot (some _) _ => True
  | _ => False

/-- The first segment of a logical read to an ADT value reads a `Value.HiddenRootHead`. -/
theorem HiddenLogicalRead.first {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v₀ v : Value}
    (h : HiddenLogicalRead Γ Ω «λ» v₀ v) (hv : v.HiddenRootHead) :
    ∃ P r, Read v₀ P r ∧ r.HiddenRootHead := by
  cases h with
  | read hr _ => exact ⟨_, _, hr, hv⟩
  | cml hr _ _ _ => exact ⟨_, _, hr, trivial⟩
  | crb hr _ _ _ _ => exact ⟨_, _, hr, trivial⟩

/-- Transport of a root of `hidden_constraints_valid` to an environment holding its shared loan,
    its anonymous binding or its bottom. -/
theorem HiddenRoot.of_reads {Γ : BC.LftCtx} {Ω Ω' : Env} {«λ» : Lifetime} {v₀ : Value}
    (hsl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {ρ : Option Lifetime},
      EnvRead Ω π (.shrLoan vis ℓ ρ v₀) → ∃ π', EnvRead Ω' π' (.shrLoan vis ℓ ρ v₀))
    (hanon : (.anon, v₀) ∈ Ω.bindings → (.anon, v₀) ∈ Ω'.bindings)
    (hbot : ∀ {π : Path} {τ : BC.Value},
      EnvRead Ω π (.bot (some v₀) τ) → ∃ π', EnvRead Ω' π' (.bot (some v₀) τ))
    (h : HiddenRoot Γ Ω «λ» v₀) : HiddenRoot Γ Ω' «λ» v₀ := by
  cases h with
  | sharedLoan hr hle =>
      obtain ⟨π', hr'⟩ := hsl hr
      exact .sharedLoan hr' hle
  | anon hm => exact .anon (hanon hm)
  | bot hr =>
      obtain ⟨π', hr'⟩ := hbot hr
      exact .bot hr'

/-- A root of `hidden_constraints_valid` in another context, when the shared-loan ordering
    transports. -/
theorem HiddenRoot.map_le {Γ Γ' : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v₀ : Value}
    (hle : ∀ ρ : Option Lifetime, BC.LftLe Γ (some «λ») ρ → BC.LftLe Γ' (some «λ») ρ)
    (h : HiddenRoot Γ Ω «λ» v₀) : HiddenRoot Γ' Ω «λ» v₀ := by
  cases h with
  | sharedLoan hr hρ => exact .sharedLoan hr (hle _ hρ)
  | anon hm => exact .anon hm
  | bot hr => exact .bot hr

/-- A root of `hidden_constraints_valid` in a context whose order contains the old one. -/
theorem HiddenRoot.mono {Γ Γ' : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v₀ : Value}
    (hle : ∀ {a b : Option Lifetime}, BC.LftLe Γ a b → BC.LftLe Γ' a b)
    (h : HiddenRoot Γ Ω «λ» v₀) : HiddenRoot Γ' Ω «λ» v₀ := by
  cases h with
  | sharedLoan hr hρ => exact .sharedLoan hr (hle hρ)
  | anon hm => exact .anon hm
  | bot hr => exact .bot hr

/-- What lies logically below a value of `Ω` is a value of `Ω`. -/
theorem HiddenLogicalRead.envRead {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v w : Value}
    {π : Path} (hv : EnvRead Ω π v) (h : HiddenLogicalRead Γ Ω «λ» v w) :
    ∃ π', EnvRead Ω π' w := by
  induction h generalizing π with
  | read hr _ => exact ⟨_, hv.append hr⟩
  | cml _ _ hb _ ih => exact ih (hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
  | crb _ _ hl _ _ ih => exact ih (hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))

/-- Prepending one step of a read to the first segment of a logical read. -/
theorem HiddenLogicalRead.step {Γ : BC.LftCtx} {Ω : Env} {«λ» : Lifetime} {v w x : Value}
    {e : PathElem} (hc : v.childAt e = some w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v = .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c →
      BC.LftLe Γ (some «λ») (some α₀))
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v = .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs → BC.LftLe Γ (some «λ») (some α₀))
    (h : HiddenLogicalRead Γ Ω «λ» w x) : HiddenLogicalRead Γ Ω «λ» v x := by
  cases h with
  | read hr hP => exact .read (Read.cons_iff.mpr ⟨w, hc, hr⟩) (ShcPath.step hc hcmb hcrl hmb hrl hP)
  | cml hr hP hb hrest => exact .cml (Read.cons_iff.mpr ⟨w, hc, hr⟩) (ShcPath.step hc hcmb hcrl hmb hrl hP) hb hrest
  | crb hr hP hl hβ hrest =>
      exact .crb (Read.cons_iff.mpr ⟨w, hc, hr⟩) (ShcPath.step hc hcmb hcrl hmb hrl hP) hl hβ hrest

/-- **Transporting a logical read** along a relation `R` between the values of `Ω` and of `Ω'`
    at the start of the segments, `R'` at their ends, and a renaming `f` of lifetimes: every
    segment transports (`hseg`), a cyclic mutable loan or a cyclic reserved borrow keeps its
    loan identifier (and the renamed initial lifetime), and every jump target of `Ω` has a
    partner in `Ω'` with a related content. The segments need only transport when they end at a
    value satisfying `E` (cyclic mutable loans, cyclic reserved borrows and the final value). -/
theorem HiddenLogicalRead.transportE {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {«λ» μ : Lifetime}
    (f : Lifetime → Lifetime) (R R' : Value → Value → Prop) (E : Value → Prop)
    (hβ : ∀ x, BC.LftLe Γ (some «λ») (some x) → BC.LftLe Γ' (some μ) (some (f x)))
    (hseg : ∀ {v v' w : Value} {P : PathElems}, R v v' → Read v P w →
      HiddenPathConds Γ «λ» v P → E w →
      ∃ P' w', Read v' P' w' ∧ HiddenPathConds Γ' μ v' P' ∧ R' w w')
    (hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {w' : Value}, R' (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs')
    (hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧ R v_c v_c')
    (hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      R' (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (f β₀) β' τ_f_0' τ_f' τ_p' τs')
    (hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (f β₀) β' τ_f' τs' v_c') ∧ R v_c v_c')
    (hEcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value}, E (.cyclicMutLoan vis ℓ Α α τ_f τs))
    (hEcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value},
      E (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs))
    {v v' w : Value} (h : HiddenLogicalRead Γ Ω «λ» v w) (hE : E w) (hR : R v v') :
    ∃ w', HiddenLogicalRead Γ' Ω' μ v' w' ∧ R' w w' := by
  induction h generalizing v' with
  | read hr hP =>
      obtain ⟨P', w', hr', hP', hRw⟩ := hseg hR hr hP hE
      exact ⟨w', .read hr' hP', hRw⟩
  | cml hr hP hb _ ih =>
      obtain ⟨P', w', hr', hP', hRw⟩ := hseg hR hr hP hEcml
      obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := hcml hRw
      obtain ⟨π', Α'', β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', hb', hRc⟩ := hcmb hb
      obtain ⟨x, hx, hRx⟩ := ih hE hRc
      exact ⟨x, .cml hr' hP' hb' hx, hRx⟩
  | crb hr hP hl hβi _ ih =>
      obtain ⟨P', w', hr', hP', hRw⟩ := hseg hR hr hP hEcrb
      obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := hcrb hRw
      obtain ⟨π', vis', Α'', β'', τ_f'', τs'', v_c', hl', hRc⟩ := hcrl hl
      obtain ⟨x, hx, hRx⟩ := ih hE hRc
      exact ⟨x, .crb hr' hP' hl' (hβ _ hβi) hx, hRx⟩

/-- `HiddenLogicalRead.transportE` without condition on the ends of the segments. -/
theorem HiddenLogicalRead.transport {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {«λ» μ : Lifetime}
    (f : Lifetime → Lifetime) (R R' : Value → Value → Prop)
    (hβ : ∀ x, BC.LftLe Γ (some «λ») (some x) → BC.LftLe Γ' (some μ) (some (f x)))
    (hseg : ∀ {v v' w : Value} {P : PathElems}, R v v' → Read v P w →
      HiddenPathConds Γ «λ» v P →
      ∃ P' w', Read v' P' w' ∧ HiddenPathConds Γ' μ v' P' ∧ R' w w')
    (hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value} {w' : Value}, R' (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs')
    (hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧ R v_c v_c')
    (hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      R' (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (f β₀) β' τ_f_0' τ_f' τ_p' τs')
    (hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (f β₀) β' τ_f' τs' v_c') ∧ R v_c v_c')
    {v v' w : Value} (h : HiddenLogicalRead Γ Ω «λ» v w) (hR : R v v') :
    ∃ w', HiddenLogicalRead Γ' Ω' μ v' w' ∧ R' w w' :=
  h.transportE f R R' (fun _ => True) hβ (fun hR hr hP _ => hseg hR hr hP) hcml hcmb hcrb
    hcrl trivial trivial trivial hR

/-- Lean-only: every hidden constraint `λ ≤ η` justified *logically* below `v` for a lifetime
    `λ` below `ρ` (as in `hidden_constraints_valid`: an ADT value whose hidden list contains `η`
    lies below `v` by a `HiddenLogicalRead` for `λ`, jumping through the cyclic pairs of `Ω`)
    is entailed by `Γ`. -/
def Value.HiddenSatBelow (Γ : LftCtx) (Ω : Env) (ρ : Lifetime) (v : Value) : Prop :=
  ∀ (lam η : Lifetime) (w : Value), BC.LftLe Γ (some lam) (some ρ) →
    HiddenLogicalRead Γ Ω lam v w →
    (∃ T n cons αs? τs vs ηs, w = .adt T n cons αs? τs vs ηs ∧ η ∈ ηs) →
    BC.LftLe Γ (some lam) (some η)

/-- Lean-only: the provenance of the shared mode `m` for `v`: in `shared-exists(ρ)`, `v` is
    saturated below `ρ`. -/
def Value.ShcProv (Γ : LftCtx) (Ω : Env) (m : BC.ExtSubtypeMode) (v : Value) : Prop :=
  ∀ ρ, m = .sharedExists (some ρ) → Value.HiddenSatBelow Γ Ω ρ v

/-- Lean-only: the contents of the shared loans of `Ω` are saturated below every lifetime
    which is not hidden and is below the loan's lifetime. -/
def Env.LoansHiddenSat (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {ρ_ℓ : Option Lifetime} {v_l : Value}
    {ρ : Lifetime}, EnvRead Ω π_l (.shrLoan vis ℓ ρ_ℓ v_l) → BC.LftLe Γ (some ρ) ρ_ℓ →
    ρ ∉ Γ.hidden → Value.HiddenSatBelow Γ Ω ρ v_l

/-- The content of the cyclic mutable borrow of a cyclic mutable loan lies logically at the
    loan's place (PlaceProj-CyclicMutableLoan). -/
theorem Value.HiddenSatBelow.cml_content {Γ : LftCtx} {Ω : Env} {ρ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet} {α β : Option Lifetime}
    {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {π : Path} {v_c : Value}
    (hb : EnvRead Ω π (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (h : Value.HiddenSatBelow Γ Ω ρ (.cyclicMutLoan vis ℓ Α α τ_f τs)) :
    Value.HiddenSatBelow Γ Ω ρ v_c :=
  fun lam η w hlam hlog hadt => h lam η w hlam (.cml (.base rfl rfl) ShcPath.nil hb hlog) hadt

theorem Value.ShcProv.cml_content {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode}
    {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet} {α β : Option Lifetime}
    {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {π : Path} {v_c : Value}
    (hb : EnvRead Ω π (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (h : Value.ShcProv Γ Ω m (.cyclicMutLoan vis ℓ Α α τ_f τs)) : Value.ShcProv Γ Ω m v_c :=
  fun ρ hm => (h ρ hm).cml_content hb

theorem Value.ShcProv.sharedStrict {Γ : LftCtx} {Ω : Env} {v : Value} :
    Value.ShcProv Γ Ω .sharedStrict v :=
  fun _ h => by cases h

theorem Value.ShcProv.modeStrict {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode} {v : Value} :
    Value.ShcProv Γ Ω m.strict v := by
  intro ρ h
  cases m with
  | sharedExists _ => simp [BC.ExtSubtypeMode.strict] at h
  | regular => simp [BC.ExtSubtypeMode.strict] at h
  | fnptr => simp [BC.ExtSubtypeMode.strict] at h
  | sharedStrict => simp [BC.ExtSubtypeMode.strict] at h

/-- **The hypothesis of `SharedSubtypeVT.trans` from the provenance of the mode.** -/
theorem Value.ShcProv.shc {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode} {v : Value}
    (h : Value.ShcProv Γ Ω m v) :
    ∀ c ∈ Value.sharedHiddenConstraints Γ m v, BC.LftLe Γ (some c.shorter) (some c.longer) := by
  intro c hc
  obtain ⟨ρ, hm, hle, P, T, n, cons, αs?, τs, vs, ηs, hr, hη, hP⟩ :=
    Value.sharedHiddenConstraints_witness v m c hc
  exact h ρ hm c.shorter c.longer _ hle (.read hr hP) ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩

theorem Value.HiddenSatBelow.mono {Γ : LftCtx} {Ω : Env} {ρ ρ' : Lifetime} {v : Value}
    (hle : BC.LftLe Γ (some ρ') (some ρ)) (h : Value.HiddenSatBelow Γ Ω ρ v) :
    Value.HiddenSatBelow Γ Ω ρ' v :=
  fun lam η w hlam hlog hadt => h lam η w (hlam.trans hle) hlog hadt

/-- A component of `v` reached without crossing a mutable borrow or a reserved loan. -/
theorem Value.HiddenSatBelow.child {Γ : LftCtx} {Ω : Env} {ρ : Lifetime} {v w : Value}
    {e : PathElem} (hc : v.childAt e = some w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs)
    (h : Value.HiddenSatBelow Γ Ω ρ v) : Value.HiddenSatBelow Γ Ω ρ w := by
  intro lam η x hlam hlog hadt
  refine h lam η x hlam (hlog.step hc hcmb hcrl ?_ ?_) hadt
  · intro ℓ' α₀ α τ_p_0 τ_p v_c he hv
    exact absurd hv (hmb ℓ' α₀ α τ_p_0 τ_p v_c he)
  · intro res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he hv
    exact absurd hv (hrl res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs he)

/-- The content of a mutable borrow or a reserved loan of initial lifetime `α₀`, below a
    lifetime `ρ'` which is below both `ρ` and `α₀`. -/
theorem Value.HiddenSatBelow.cross {Γ : LftCtx} {Ω : Env} {ρ ρ' α₀ : Lifetime} {v w : Value}
    {e : PathElem} (hc : v.childAt e = some w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀' α τ_p_0 τ_p v_c, e = .deref → v = .mutBorrow ℓ' α₀' α τ_p_0 τ_p v_c →
      α₀' = α₀)
    (hrl : ∀ res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v = .resLoan res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs → α₀' = α₀)
    (hρ : BC.LftLe Γ (some ρ') (some ρ)) (hα : BC.LftLe Γ (some ρ') (some α₀))
    (h : Value.HiddenSatBelow Γ Ω ρ v) : Value.HiddenSatBelow Γ Ω ρ' w := by
  intro lam η x hlam hlog hadt
  refine h lam η x (hlam.trans hρ) (hlog.step hc hcmb hcrl ?_ ?_) hadt
  · intro ℓ' α₀' α τ_p_0 τ_p v_c he hv
    rw [hmb ℓ' α₀' α τ_p_0 τ_p v_c he hv]
    exact hlam.trans hα
  · intro res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs he hv
    rw [hrl res ℓ' α₀' α τ_p v_c vis' β₀ β τ_f τs he hv]
    exact hlam.trans hα

/-- The provenance of the mode is inherited by a component reached without crossing a mutable
    borrow or a reserved loan. -/
theorem Value.ShcProv.child {Γ : LftCtx} {Ω : Env} {m : BC.ExtSubtypeMode} {v w : Value}
    {e : PathElem}
    (hc : v.childAt e = some w)
    (hcmb : ∀ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c, e = .cycle →
      v ≠ .cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c)
    (hmb : ∀ ℓ' α₀ α τ_p_0 τ_p v_c, e = .deref → v ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p v_c)
    (hrl : ∀ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs, e = .loan →
      v ≠ .resLoan res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs)
    (h : Value.ShcProv Γ Ω m v) : Value.ShcProv Γ Ω m w :=
  fun ρ hm => (h ρ hm).child hc hcmb hcrl hmb hrl


end BorrowCheck.LLBCA

end
