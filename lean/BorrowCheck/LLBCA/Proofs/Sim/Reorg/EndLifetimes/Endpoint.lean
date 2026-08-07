import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LocalCleanup

namespace BorrowCheck.LLBCA

private theorem Write.read_source
    {v new out : Value} {P : BC.PathElems}
    (hwrite : Write v P new out) :
    ∃ old, Read v P old := by
  induction hwrite with
  | base hP hout =>
      exact ⟨_, .base hP rfl⟩
  | derefBox hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefBox hv hP hread⟩
  | derefMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .derefMutBorrow hv hP hread⟩
  | deadMutBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadMutBorrow hv hP hread⟩
  | deadShrBorrow hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .deadShrBorrow hv hP hread⟩
  | virtualMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .virtualMutLoan hv hP hread⟩
  | fakeMutLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fakeMutLoan hv hP hread⟩
  | bot hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .bot hv hP hread⟩
  | shrLoan hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .shrLoan hv hP hread⟩
  | fieldFst hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldFst hv hP hread⟩
  | fieldSnd hv hP hout hinner ih =>
      obtain ⟨old, hread⟩ := ih
      exact ⟨old, .fieldSnd hv hP hread⟩

theorem BC.Value.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {v old new out : Value} {τ' : BC.Value}
    {P : BC.PathElems}
    (hend : v.toBC.EndLifetimes Alpha τ')
    (hread : Read v P old)
    (hwrite : Write v P new out)
    (hsame : ∀ {target},
      old.toBC.EndLifetimes Alpha target →
      new.toBC.EndLifetimes Alpha target) :
    out.toBC.EndLifetimes Alpha τ' := by
  induction hwrite generalizing old τ' with
  | base hP hout =>
      subst_vars
      have hold := hread.det (.base rfl rfl)
      subst old
      exact hsame hend
  | derefBox hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefBox rfl rfl hread₀)
      subst old
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend ⊢
      obtain ⟨target, rfl, hinnerEnd⟩ := hend
      exact ⟨target, rfl,
        ih hinnerEnd hread₀ hsame⟩
  | derefMutBorrow hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.derefMutBorrow rfl rfl hread₀)
      subst old
      obtain ⟨τ'_p, τ'_c, rfl, hp, hc⟩ :=
        hend.mutBorrow_inv
      have hc' := ih hc hread₀ hsame
      rename_i v_n ℓ α₀ α τ_p current current' Pi
      by_cases hα : BC.LftMem α Alpha
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hp, hc']
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hp, hc']
  | deadMutBorrow hv hP hout hinner ih =>
      subst_vars
      exact hend
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      exact hend
  | virtualMutLoan hv hP hout hinner ih =>
      subst_vars
      exact hend
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fakeMutLoan rfl rfl hread₀)
      subst old
      obtain ⟨target, rfl, hinnerEnd⟩ :=
        hend.mutLoan_inv
      have hinnerEnd' :=
        ih hinnerEnd hread₀ hsame
      rename_i v_n inner out α Pi
      by_cases hα : BC.LftMem α Alpha
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hinnerEnd']
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hinnerEnd']
  | bot hv hP hout hinner ih =>
      subst_vars
      rfl
  | shrLoan hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.shrLoan rfl rfl hread₀)
      subst old
      obtain ⟨target, rfl, hinnerEnd⟩ :=
        hend.shrLoan_inv
      have hinnerEnd' :=
        ih hinnerEnd hread₀ hsame
      rename_i v_n inner out ℓ α Pi
      by_cases hα : BC.LftMem α Alpha
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hinnerEnd']
      · simp [Value.toBC, BC.Value.EndLifetimes,
          BC.endLifetime, hα, hinnerEnd']
  | fieldFst hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldFst rfl rfl hread₀)
      subst old
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend ⊢
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend
      exact ⟨target₀, target₁, rfl,
        ih hend₀ hread₀ hsame, hend₁⟩
  | fieldSnd hv hP hout hinner ih =>
      subst_vars
      obtain ⟨old₀, hread₀⟩ := hinner.read_source
      have hold : old = old₀ :=
        hread.det (.fieldSnd rfl rfl hread₀)
      subst old
      simp only [Value.toBC, BC.Value.EndLifetimes] at hend ⊢
      obtain ⟨target₀, target₁, rfl, hend₀, hend₁⟩ :=
        hend
      exact ⟨target₀, target₁, rfl, hend₀,
        ih hend₁ hread₀ hsame⟩

private theorem bindingsToBC_endLifetimes_set_left
    {Alpha : Finset Lifetime} :
    ∀ {bindings : List (TypedBinder × Value)}
      {targets : List (String × BC.Value)}
      {i : Nat} {b : TypedBinder} {root root' : Value},
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC bindings) targets →
      bindings[i]? = some (b, root) →
      (∀ {target},
        root.toBC.EndLifetimes Alpha target →
        root'.toBC.EndLifetimes Alpha target) →
      List.Forall₂
        (fun p p' =>
          p.1 = p'.1 ∧
          p.2.EndLifetimes Alpha p'.2)
        (bindingsToBC (bindings.set i (b, root'))) targets := by
  intro bindings
  induction bindings with
  | nil =>
      intro targets i b root root' hend hget
      simp at hget
  | cons p bindings ih =>
      intro targets i b root root' hend hget hsame
      obtain ⟨b₀, v₀⟩ := p
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          cases hget
          simp only [List.set_cons_zero]
          cases b with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using hend
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons
                        ⟨hhead.1, hsame hhead.2⟩ htail
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ]
          cases b₀ with
          | mk binder ty =>
              cases binder with
              | anon =>
                  simpa [bindingsToBC] using
                    ih hend hget hsame
              | named x =>
                  simp only [bindingsToBC,
                    List.filterMap_cons] at hend ⊢
                  cases hend with
                  | cons hhead htail =>
                      exact .cons hhead
                        (ih htail hget hsame)

theorem BC.Env.EndLifetimes.write_left_llbca
    {Alpha : Finset Lifetime}
    {Ω Ω' : Env} {Ω_r : BC.Env} {π : BC.Path}
    {old new : Value}
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r)
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω')
    (hsame : ∀ {target},
      old.toBC.EndLifetimes Alpha target →
      new.toBC.EndLifetimes Alpha target) :
    BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          rw [hlook] at hlook'
          injection hlook' with hroot
          subst root
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          cases Ω with
          | mk bindings =>
              cases Ω_r with
              | mk targets =>
                  unfold Env.update
                  simp only [hget]
                  exact bindingsToBC_endLifetimes_set_left
                    hend hget (fun hrootEnd =>
                      BC.Value.EndLifetimes.write_left_llbca
                        hrootEnd hread hwrite hsame)

theorem DirectSimpleEnd.endTarget
    {Alpha : Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hstep : DirectSimpleEnd Γ Alpha Ω Ω')
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r) :
    BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  cases hstep with
  | deadMutBorrow hread hmem hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)
  | deadShrBorrow hread hmem hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)
  | shrLoan hread hmem hdead hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)
  | fakeMutLoan hread hmem hdead hwrite =>
      exact BC.Env.EndLifetimes.write_left_llbca
        hend hread hwrite (by
        intro target hold
        simpa [Value.toBC, BC.Value.EndLifetimes,
          hmem] using hold)

theorem SimpleReorgEnd.endTarget
    {Alpha : Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_r : BC.Env}
    (hsteps : SimpleReorgEnd Γ Alpha Ω Ω')
    (hend : BC.Env.EndLifetimes Alpha Ω.toBC Ω_r) :
    BC.Env.EndLifetimes Alpha Ω'.toBC Ω_r := by
  induction hsteps with
  | refl =>
      exact hend
  | tail hprefix hlast ih =>
      exact hlast.endTarget ih

end BorrowCheck.LLBCA
