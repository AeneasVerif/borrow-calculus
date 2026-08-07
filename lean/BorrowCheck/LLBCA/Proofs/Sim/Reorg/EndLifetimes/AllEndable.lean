import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic

namespace BorrowCheck.LLBCA

theorem Value.AllEndable.hidden
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value}, v.AllEndable Γ Alpha true := by
  intro v
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
      cases v with
      | lit =>
          trivial
      | pair v₀ v₁ =>
          exact ⟨ih (sizeOf v₀) (by
                simp at hsize ⊢
                omega) rfl,
            ih (sizeOf v₁) (by
                simp at hsize ⊢
                omega) rfl⟩
      | mutLoan =>
          simp [Value.AllEndable]
      | mutBorrow =>
          simp [Value.AllEndable]
      | deadMutBorrow α τ_p τ_c inner =>
          cases inner with
          | none =>
              trivial
          | some value =>
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | virtualMutLoan α₀ α value τ_f τs =>
          exact ⟨ih (sizeOf value) (by
                simp at hsize ⊢
                omega) rfl,
            by simp⟩
      | fakeMutLoan α value =>
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrLoan ℓ α value =>
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | shrBorrow =>
          trivial
      | deadShrBorrow α τ inner =>
          cases inner with
          | none =>
              trivial
          | some value =>
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl
      | box value =>
          exact ih (sizeOf value) (by
            simp at hsize ⊢
            omega) (v := value) rfl
      | bot inner τ =>
          cases inner with
          | none =>
              trivial
          | some value =>
              exact ih (sizeOf value) (by
                simp at hsize ⊢
                omega) (v := value) rfl

theorem Value.AllEndable.of_toBC
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value} {τ : BC.Value}
    (hto : ToBC v τ)
    (hend : τ.AllEndable Γ Alpha) :
    v.AllEndable Γ Alpha false := by
  induction hto with
  | lit hv hτ =>
      subst_vars
      trivial
  | pair hv hτ hto₀ hto₁ ih₀ ih₁ =>
      subst_vars
      exact ⟨ih₀ hend.1, ih₁ hend.2⟩
  | mutLoan hv hτ =>
      subst_vars
      exact fun _ => hend
  | mutBorrow hv htoInner hτ ih =>
      subst_vars
      rename_i α τ_p v_c τ_c
      by_cases hpending : α = none ∨ BC.LftMem α Alpha
      · simp [BC.Value.AllEndable, Value.AllEndable,
          hpending] at hend ⊢
        exact ⟨τ_c, htoInner, hend⟩
      · simp [BC.Value.AllEndable, Value.AllEndable,
          hpending] at hend ⊢
        exact ih hend
  | deadMutBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          trivial
      | some v =>
          exact Value.AllEndable.hidden
  | virtualMutLoan hv hτ =>
      subst_vars
      exact ⟨Value.AllEndable.hidden, fun _ => hend⟩
  | fakeMutLoan hv htoInner hτ ih =>
      subst_vars
      exact ih hend
  | shrLoan hv htoInner hτ ih =>
      subst_vars
      exact ih hend
  | shrBorrow hv hτ =>
      subst_vars
      trivial
  | deadShrBorrow hv hτ =>
      subst_vars
      rename_i inner
      cases inner with
      | none =>
          trivial
      | some v =>
          exact Value.AllEndable.hidden
  | box hv htoInner hτ ih =>
      subst_vars
      exact ih hend
  | bot hv hτ =>
      subst_vars
      rename_i inner τ_inner
      cases inner with
      | none =>
          trivial
      | some v =>
          exact Value.AllEndable.hidden

theorem Value.AllEndable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    (hend : v.AllEndable Γ Alpha hidden)
    (hread : Read v P r) :
    ∃ hidden', r.AllEndable Γ Alpha hidden' := by
  induction hread generalizing hidden with
  | base hP hr =>
      subst_vars
      exact ⟨hidden, hend⟩
  | derefBox hv hP hinner ih =>
      subst_vars
      exact ih hend
  | @derefMutBorrow source target ℓ α₀ α τ_p current
      projs Pi hv hP hinner ih =>
      subst source
      subst projs
      cases hidden with
      | true =>
          exact ⟨true, Value.AllEndable.hidden⟩
      | false =>
          by_cases hpending : α = none ∨ BC.LftMem α Alpha
          · exact ⟨true, Value.AllEndable.hidden⟩
          · simp [Value.AllEndable, hpending] at hend
            exact ih hend
  | deadMutBorrow hv hP hinner ih =>
      subst_vars
      exact ih hend
  | deadShrBorrow hv hP hinner ih =>
      subst_vars
      exact ih hend
  | virtualMutLoan hv hP hinner ih =>
      subst_vars
      exact ih hend.1
  | fakeMutLoan hv hP hinner ih =>
      subst_vars
      exact ih hend
  | bot hv hP hinner ih =>
      subst_vars
      exact ih hend
  | shrLoan hv hP hinner ih =>
      subst_vars
      exact ih hend
  | fieldFst hv hP hinner ih =>
      subst_vars
      exact ih hend.1
  | fieldSnd hv hP hinner ih =>
      subst_vars
      exact ih hend.2

theorem AllEndable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hend : AllEndable Γ Alpha Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.AllEndable Γ Alpha hidden := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hroot⟩ :=
        Option.map_eq_some_iff.mp hlook
      subst hroot
      have hrootEndable :=
        hend p (List.mem_of_getElem? hp)
      exact hrootEndable.read hinner

theorem Env.ReorgInvariant.read_allEndable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.AllEndable Γ Alpha hidden :=
  hinv.2.2.1.read hread

theorem Value.AllEndable.hide
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {v : Value}
    (_ : v.AllEndable Γ Alpha false) :
    v.AllEndable Γ Alpha true :=
  Value.AllEndable.hidden

end BorrowCheck.LLBCA
