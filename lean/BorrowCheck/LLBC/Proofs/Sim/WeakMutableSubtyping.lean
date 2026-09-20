module

public import BorrowCheck.LLBC.Proofs.Sim.WeakInitialRefinement
public import BorrowCheck.LLBC.Proofs.Sim.WeakStatements

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem values_mem_loans {vs : List Value} {ℓ : LoanId} :
    ℓ ∈ Values.loans vs ↔ ∃ v ∈ vs, ℓ ∈ v.loans := by
  induction vs with
  | nil => simp [Values.loans]
  | cons v vs ih => simp [Values.loans, ih, or_and_right, exists_or]

theorem Write.loans_subset_of_nil {v out new : Value} {P : PathElems}
    (h : Write v P new out) (hn : new.loans = []) :
    ∀ ℓ ∈ out.loans, ℓ ∈ v.loans := by
  induction h with
  | base hP hout =>
      subst hout
      simp [hn]
  | var hv hP hout hw ih | derefBox hv hP hout hw ih
  | deadMutBorrow hv hP hout hw ih | deadShrBorrow hv hP hout hw ih
  | virtualMutLoan hv hP hout hw ih | fakeMutLoan hv hP hout hw ih | bot hv hP hout hw ih =>
      subst hv; subst hout
      simpa only [Value.loans] using ih hn
  | derefMutBorrow hv hP hout hw ih | cyclicMutBorrow hv hP hout hw ih
  | shrLoan hv hP hout hw ih =>
      subst hv; subst hout
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons] at hℓ ⊢
      rcases hℓ with hℓ | hℓ
      · exact .inl hℓ
      · exact .inr (ih hn ℓ hℓ)
  | fieldTuple hv hg hP hout hw ih | fieldAdt hv hg hP hout hw ih =>
      subst hv; subst hout
      intro ℓ hℓ
      simp only [Value.loans] at hℓ ⊢
      obtain ⟨u, hu, hm⟩ := values_mem_loans.mp hℓ
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact Values.loans_of_mem hu hm
      · exact Values.loans_of_getElem?_eq_some hg (ih hn ℓ hm)

theorem EnvWrite.loanSet_subset_of_nil {Ω Ω' : Env} {π : Path} {new : Value}
    (h : EnvWrite Ω π new Ω') (hn : new.loans = []) : Ω'.loanSet ⊆ Ω.loanSet := by
  cases h with
  | @base root out hl hw hΩ =>
      subst Ω'
      intro ℓ hℓ
      simp only [Env.loanSet, List.mem_toFinset, Env.loans, List.mem_flatMap] at hℓ ⊢
      obtain ⟨p, hp, hm⟩ := hℓ
      rcases Env.mem_bindings_update Ω π.pos out p hp with hp | ⟨he, rest⟩
      · exact ⟨p, hp, hm⟩
      · rw [he] at hm
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        exact ⟨(b, root), hb, hw.loans_subset_of_nil hn ℓ hm⟩

theorem EnvWrite.held_loanSet_subset {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Value}
    (h : EnvWrite Ω π (.bot none τ) Ω') (hr : EnvRead Ω π v) :
    (Env.consAnon v Ω').loanSet ⊆ Ω.loanSet := by
  intro ℓ hℓ
  have hm : ℓ ∈ v.loanSet ∨ ℓ ∈ Ω'.loanSet := by
    simpa [Env.loanSet, Env.loans, Env.bindings_consAnon, Value.loanSet] using hℓ
  rcases hm with hm | hm
  · exact hr.loanSet_subset hm
  · exact h.loanSet_subset_of_nil (by simp [Value.loans]) hm

theorem EnvWrite.weak_subtype_mutable
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {v v' : Value}
    (hs : LLBC.SimInv D Δ Γ Ω) (hp : Place Γ Ω p .mut v π)
    (hsub : Subtype D Δ Γ ∅ Ω.loanSet v v') (hw : EnvWrite Ω π v' Ω') :
    LLBC.SimInv D Δ Γ Ω' := by
  have hv := hs.1.read hp.read_at_output
  have hv' := hv.subtype hs.1.declsWf hsub
  have hcompat : BC.Compat D v.toBC v'.toBC :=
    BC.Compat.ofShape hv.toBC hv'.toBC hsub.toBC_shape
  have hnc := hp.mutable_no_cycle hs.2
  cases hp with
  | @base i root hfind hlook hpe =>
      rcases place_mut_read hpe rfl with ⟨Pi, hpath, hread⟩ | hcycle
      · simp only [List.nil_append] at hpath
        subst π
        have hplace : Place Γ Ω p .mut v ⟨i, Pi⟩ := .base hfind hlook hpe
        cases hw with
        | @base root' out hlook' hwrite hΩ =>
            have he : root' = root := Option.some.inj (hlook'.symm.trans hlook)
            subst root'
            subst Ω'
            obtain ⟨botRoot, hbot⟩ := read_write_exists hread.toRead (.bot none v.toBC)
            have hbotEnv : EnvWrite Ω ⟨i, Pi⟩ (.bot none v.toBC) (Ω.update i botRoot) :=
              .base hlook hbot rfl
            have hheld := hbotEnv.weak_move hs hplace (.refl rfl)
            have hentry := EnvSubtype.update_lookup (Ω := Env.consAnon v (Ω.update i botRoot))
              (i := 0) rfl (hsub.narrowLoans (hbotEnv.held_loanSet_subset hplace.read_at_output))
            have hnew : LLBC.SimInv D Δ Γ (Env.consAnon v' (Ω.update i botRoot)) :=
              ⟨hentry.weak_preservation hheld.1, hentry.closedCycles hheld.2⟩
            have hback : EnvWrite (Ω.update i out) ⟨i, Pi⟩ (.bot none v.toBC)
                (Ω.update i botRoot) :=
              .base (Env.lookup_update_self hlook) (hwrite.replace hbot) Env.update_override.symm
            refine ⟨hnew.1.restore_move (Env.lookup_update_self hlook)
              (hread.write_new hwrite) hcompat.symm hback, ?_⟩
            exact Env.ClosedCycles.envWrite hs.2 (.base hlook hwrite rfl)
              (Env.ClosedCycles.head_consAnon hnew.2) hnc
      · exact (hnc hcycle).elim

theorem Subtype.mutable_write_transfer
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    {p : BC.Place} {π : Path} {v v' : Value}
    (hsub : Subtype D Δ Γ ∅ Ω.loanSet v v')
    (hp : Place Γ Ω p .mut v π) (hw : EnvWrite Ω π v' Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧
      LLBC.SimInv D Δ Γ Ω' := by
  have hr := hp.read_at_output
  have hv := hs.1.read hr
  have hv' := hv.subtype hs.1.declsWf hsub
  have hcompat : BC.Compat D v.toBC v'.toBC :=
    BC.Compat.ofShape hv.toBC hv'.toBC hsub.toBC_shape
  have hstate := RefinementSimulation.State.of_simInv hs
  obtain ⟨Ω'_l, hreorg, hrel, hmem⟩ :=
    RefinementSimulation.write_transfer hstate hEnv hr hw (by
      intro w hval
      obtain ⟨w', hval', hchange, hm'⟩ := SubtypingSimulation.subtype_value hsub hs.1.declsWf
        (hstate.memory.read hr) hval
      exact ⟨w', hval', hchange, hm', hv'.cyclicBaseShape, hcompat⟩)
  exact ⟨Ω'_l, hreorg, hrel, hw.weak_subtype_mutable hs hp hsub⟩

end BorrowCheck.LLBCA

end
