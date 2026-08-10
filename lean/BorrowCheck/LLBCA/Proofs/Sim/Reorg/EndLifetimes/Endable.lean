import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic

namespace BorrowCheck.LLBCA

variable {Δ : TyVarCtx}

private theorem Values.Endable.get
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value} (h : Values.Endable Δ Γ Alpha hidden vs)
    (i : Nat) (hi : i < vs.length) :
    vs[i].Endable Δ Γ Alpha hidden := by
  simp only [Values.Endable] at h
  exact h vs[i] (List.getElem_mem hi)

private theorem Values.Endable.of_get
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {hidden : Bool}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length),
      vs[i].Endable Δ Γ Alpha hidden) :
    Values.Endable Δ Γ Alpha hidden vs := by
  simp only [Values.Endable]
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h i hi

private theorem BC.Values.Endable.get
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {τs : List BC.Value} (h : BC.Values.Endable Δ.toBC Γ Alpha τs)
    (i : Nat) (hi : i < τs.length) :
    τs[i].Endable Δ.toBC Γ Alpha := by
  simp only [BC.Values.Endable] at h
  exact h τs[i] (List.getElem_mem hi)

theorem Value.Endable.hidden
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.Endable Δ Γ Alpha true := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
      cases v with
      | lit =>
          simp [Value.Endable]
      | var name v =>
          simp only [Value.Endable]
          exact ih (sizeOf v) (by
            simp only [Value.var.sizeOf_spec] at hsize
            omega) rfl
      | tuple vs =>
          simp only [Value.Endable]
          exact Values.Endable.of_get (fun i hi =>
            ih (sizeOf vs[i]) (by
              have hlt := Value.getElem_size_lt vs i hi
              omega) rfl)
      | mutLoan =>
          simp [Value.Endable]
      | mutBorrow =>
          simp [Value.Endable]
      | deadMutBorrow α τ_p τ_c inner =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | virtualMutLoan α₀ α value τ_f τs =>
          simp only [Value.Endable]
          exact ⟨ih (sizeOf value) (by
                simp at hsize ⊢
                omega) rfl,
            by simp⟩
      | fakeMutLoan α value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrLoan ℓ α value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrBorrow =>
          simp [Value.Endable]
      | deadShrBorrow α τ inner =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | box value =>
          simp only [Value.Endable]
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | bot inner τ =>
          cases inner with
          | none =>
              simp [Value.Endable]
          | some value =>
              simp only [Value.Endable]
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl

theorem Value.Endable.of_toBC
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ)
    (hend : τ.Endable Δ.toBC Γ Alpha) :
    v.Endable Δ Γ Alpha false := by
  induction hto with
  | lit hv hτ =>
      subst_vars
      simp [Value.Endable]
  | var hv hτ =>
      subst_vars
      /-
      Semantic blocker: `ToBC (Var a v) a` erases `v`, and BC endability
      of the type variable is always true, while LLBCα endability recurses
      into `v`. For example, `Var a (MB ℓ α₀ α? (bool | 0u32))` can have
      a non-endable inner mutable borrow even though `a` is BC-endable.
      -/
      sorry
  | tuple hv hτ hlen htos ih =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact Values.Endable.of_get (fun i hi =>
        ih i hi (BC.Values.Endable.get hend i (by grind)))
  | mutLoan hv hτ =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact fun _ => hend
  | mutBorrow hv htoInner hτ ih =>
      subst_vars
      rename_i α τ_p v_c τ_c
      by_cases hpending : α = none ∨ BC.LftMem α Alpha
      · simp [BC.Value.Endable, Value.Endable,
          hpending] at hend ⊢
        exact ⟨τ_c, htoInner, hend⟩
      · simp [BC.Value.Endable, Value.Endable,
          hpending] at hend ⊢
        exact ih hend
  | deadMutBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden
  | virtualMutLoan hv hτ =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ⟨Value.Endable.hidden, fun _ => hend⟩
  | fakeMutLoan hv htoInner hτ ih =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend
  | shrLoan hv htoInner hτ ih =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend
  | shrBorrow hv hτ =>
      subst_vars
      simp [Value.Endable]
  | deadShrBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden
  | box hv htoInner hτ ih =>
      subst_vars
      simp only [Value.Endable]
      simp only [BC.Value.Endable] at hend
      exact ih hend
  | bot hv hτ =>
      subst_vars
      rename_i inner τ_inner
      cases inner with
      | none =>
          simp [Value.Endable]
      | some v =>
          simp only [Value.Endable]
          exact Value.Endable.hidden

theorem Value.Endable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    (hend : v.Endable Δ Γ Alpha hidden)
    (hread : Read v P r) :
    ∃ hidden', r.Endable Δ Γ Alpha hidden' := by
  induction hread generalizing hidden with
  | base hP hr =>
      subst_vars
      exact ⟨hidden, hend⟩
  | derefBox hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | @derefMutBorrow source target ℓ α₀ α τ_p current
      projs Pi hv hP hinner ih =>
      subst source
      subst projs
      cases hidden with
      | true =>
          exact ⟨true, Value.Endable.hidden⟩
      | false =>
          by_cases hpending : α = none ∨ BC.LftMem α Alpha
          · exact ⟨true, Value.Endable.hidden⟩
          · simp [Value.Endable, hpending] at hend
            exact ih hend
  | deadMutBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | deadShrBorrow hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | virtualMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend.1
  | fakeMutLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | bot hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | shrLoan hv hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      exact ih hend
  | fieldTuple hv hlookup hP hinner ih =>
      subst_vars
      simp only [Value.Endable] at hend
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      apply ih
      rw [← hget]
      exact Values.Endable.get hend _ hi

theorem Endable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hend : Endable Δ Γ Alpha Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.Endable Δ Γ Alpha hidden := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      have hrootEndable :=
        hend p (List.mem_of_getElem? hp)
      exact hrootEndable.read hinner

theorem Env.ReorgInvariant.read_endable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Δ Γ Alpha Ω'_r Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.Endable Δ Γ Alpha hidden :=
  hinv.2.2.1.read hread

theorem Value.Endable.hide
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value}
    (_ : v.Endable Δ Γ Alpha false) :
    v.Endable Δ Γ Alpha true :=
  Value.Endable.hidden

end BorrowCheck.LLBCA
