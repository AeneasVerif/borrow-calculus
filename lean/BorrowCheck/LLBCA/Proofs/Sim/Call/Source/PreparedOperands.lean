module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem fold_symbols_subset {α : Type} (f : α → Finset SymbolId)
    (xs : List α) (S : Finset SymbolId) :
    xs.foldl (fun acc x => acc ∪ f x) ∅ ⊆ S ↔ ∀ x ∈ xs, f x ⊆ S := by
  constructor
  · intro h x hx s hs
    exact h ((mem_foldl_union f xs ∅ s).mpr (Or.inr ⟨x, hx, hs⟩))
  · intro h s hs
    obtain hs | ⟨x, hx, hs⟩ := (mem_foldl_union f xs ∅ s).mp hs
    · exact False.elim (Finset.notMem_empty s hs)
    · exact h x hx hs

theorem read_symbols_subset {v w : BC.Value} {P : BC.PathElems}
    (h : BC.Read v P w) : w.symbols ⊆ v.symbols := by
  induction h with
  | base hp hw => subst hw; exact Finset.Subset.rfl
  | derefBox hv hp h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | derefMutBorrow hv hp h ih =>
      subst hv
      simp only [BC.Value.symbols]
      exact ih.trans Finset.subset_union_right
  | derefShrBorrow hv hp h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | mutLoan hv hp h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | shrLoan hv hp h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | resLoan hv hp h ih =>
      subst hv
      simp only [BC.Value.symbols]
      exact ih.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  | fieldTuple hv hg hp h ih =>
      subst hv
      simp only [BC.Value.symbols]
      exact ih.trans ((fold_symbols_subset BC.Value.symbols _ _).mp
        Finset.Subset.rfl _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp h ih =>
      subst hv
      simp only [BC.Value.symbols]
      exact ih.trans ((fold_symbols_subset BC.Value.symbols _ _).mp
        Finset.Subset.rfl _ (List.mem_of_getElem? hg))

theorem envRead_symbols_subset {Ω : BC.Env} {π : BC.Path} {v : BC.Value}
    (h : BC.EnvRead Ω π v) : v.symbols ⊆ Ω.symbols := by
  cases h with
  | base hl hr =>
      obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
      exact (read_symbols_subset hr).trans (he ▸
        (fold_symbols_subset (fun p : String × BC.Value => p.2.symbols) _ _).mp
          Finset.Subset.rfl p (List.mem_of_getElem? hp))

private theorem symbols_set_subset {α : Type} (f : α → Finset SymbolId)
    {xs : List α} {x : α} {S : Finset SymbolId} (i : Nat)
    (hx : f x ⊆ S) (hs : ∀ y ∈ xs, f y ⊆ S) :
    ∀ y ∈ xs.set i x, f y ⊆ S := by
  intro y hy
  obtain hy | hy := List.mem_or_eq_of_mem_set hy
  · exact hs y hy
  · simpa only [hy] using hx

theorem write_symbols_subset {v new out : BC.Value} {P : BC.PathElems}
    {S : Finset SymbolId} (h : BC.Write v P new out)
    (hv : v.symbols ⊆ S) (hn : new.symbols ⊆ S) : out.symbols ⊆ S := by
  induction h with
  | base hp ho => subst ho; exact hn
  | derefBox he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      exact ih hv hn
  | derefMutBorrow he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      exact Finset.union_subset (Finset.union_subset_iff.mp hv).1
        (ih (Finset.union_subset_iff.mp hv).2 hn)
  | derefShrBorrow he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      exact ih hv hn
  | mutLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      exact ih hv hn
  | shrLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      exact ih hv hn
  | resLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      obtain ⟨hpc, hf⟩ := Finset.union_subset_iff.mp hv
      obtain ⟨hp, hc⟩ := Finset.union_subset_iff.mp hpc
      exact Finset.union_subset (Finset.union_subset hp (ih hc hn)) hf
  | fieldTuple he hg hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      have hs := (fold_symbols_subset BC.Value.symbols _ S).mp hv
      exact (fold_symbols_subset BC.Value.symbols _ S).mpr
        (symbols_set_subset _ _ (ih (hs _ (List.mem_of_getElem? hg)) hn) hs)
  | fieldCons he hg hp ho h ih =>
      subst he; subst ho
      simp only [BC.Value.symbols] at hv ⊢
      have hs := (fold_symbols_subset BC.Value.symbols _ S).mp hv
      exact (fold_symbols_subset BC.Value.symbols _ S).mpr
        (symbols_set_subset _ _ (ih (hs _ (List.mem_of_getElem? hg)) hn) hs)

theorem envWrite_symbols_subset {Ω Ω' : BC.Env} {π : BC.Path} {new : BC.Value}
    (h : BC.EnvWrite Ω π new Ω') (hn : new.symbols ⊆ Ω.symbols) :
    Ω'.symbols ⊆ Ω.symbols := by
  cases h with
  | @base root out hl hw he =>
      subst Ω'
      cases hg : Ω.bindings[π.pos]? with
      | none =>
          simp only [BC.Env.lookup, hg, Option.map_none] at hl
          cases hl
      | some p =>
          have hr : p.2 = root := by simpa only [BC.Env.lookup, hg, Option.map_some,
            Option.some.injEq] using hl
          have hs := (fold_symbols_subset
            (fun p : String × BC.Value => p.2.symbols) Ω.bindings Ω.symbols).mp
              Finset.Subset.rfl
          have hout := write_symbols_subset hw (hr ▸ hs p (List.mem_of_getElem? hg)) hn
          simp only [BC.Env.update, hg, BC.Env.symbols]
          exact (fold_symbols_subset _ _ _).mpr (symbols_set_subset _ _ hout hs)

theorem copy_symbols_subset {Δ : BC.TyVarCtx} {v w : BC.Value}
    (h : BC.Copy Δ v w) : w.symbols ⊆ v.symbols := by
  induction h with
  | lit hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | var hv hw hc => subst hv; subst hw; exact Finset.Subset.rfl
  | symbolic hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrBorrow hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrLoan hv h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | ifThenElse hv hw h₀ h₁ ih₀ ih₁ =>
      subst hv; subst hw
      simp only [BC.Value.symbols]
      exact Finset.union_subset_union
        (Finset.union_subset_union Finset.Subset.rfl ih₀) ih₁
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      rename_i vs ws
      simp only [BC.Value.symbols]
      apply (fold_symbols_subset BC.Value.symbols ws _).mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hiv : i < vs.length := by omega
      exact (ih i hiv).trans ((fold_symbols_subset BC.Value.symbols vs _).mp
        Finset.Subset.rfl _ (List.getElem_mem hiv))

private theorem env_chain_symbols {n : Nat} {Ωs : List BC.Env} {S : Finset SymbolId}
    (hlen : Ωs.length = n + 1) (hzero : Ωs[0].symbols ⊆ S)
    (hstep : ∀ k (hk : k < n), Ωs[k + 1].symbols ⊆ Ωs[k].symbols) :
    ∀ k (hk : k ≤ n), Ωs[k].symbols ⊆ S := by
  intro k
  induction k with
  | zero => intro hk; exact hzero
  | succ k ih => intro hk; exact (hstep k (by omega)).trans (ih (by omega))

/-- Operand rules cannot create semantic symbols; MOVE's bottom annotation
    and constructor type arguments contribute no semantic support. -/
theorem evalOp_symbols_subset {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (h : BC.EvalOp D Δ Γ Ω op τ Ω') :
    τ.symbols ⊆ Ω.symbols ∧ Ω'.symbols ⊆ Ω.symbols := by
  induction h with
  | move hop ha hmove hw =>
      exact ⟨envRead_symbols_subset (envAccess_read ha),
        envWrite_symbols_subset hw (by simp only [BC.Value.symbols, Finset.empty_subset])⟩
  | copy hop ha hc he =>
      subst he
      exact ⟨(copy_symbols_subset hc).trans (envRead_symbols_subset (envAccess_read ha)),
        Finset.Subset.rfl⟩
  | lit hop ht he =>
      subst ht; subst he
      exact ⟨by simp only [BC.Literal.Val.toType, BC.Value.symbols, Finset.empty_subset],
        Finset.Subset.rfl⟩
  | literalValue hop ht he =>
      subst ht; subst he
      exact ⟨by simp only [BC.Value.symbols, Finset.empty_subset], Finset.Subset.rfl⟩
  | tuple hop ht henv hzero hlast htypes hs ih =>
      subst hop; subst ht
      rename_i Ω Ω' ops vs Ωs
      have hstart : Ωs[0].symbols ⊆ Ω.symbols := by rw [hzero]
      have hstates := env_chain_symbols henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates ops.length (by omega)⟩
      simp only [BC.Value.symbols]
      apply (fold_symbols_subset BC.Value.symbols vs Ω.symbols).mpr
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (ih k (by omega)).1.trans (hstates k (by omega))
  | cons hop ht hd hn hα hty hαlive hargsWF
      henv hzero hlast htypes hs hf hlenf hcompat ih =>
      subst hop; subst ht
      rename_i Ω Ω' T n αs ts ops vs τf Ωs T_d
      have hstart : Ωs[0].symbols ⊆ Ω.symbols := by rw [hzero]
      have hstates := env_chain_symbols henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates ops.length (by omega)⟩
      simp only [BC.Value.symbols]
      apply (fold_symbols_subset BC.Value.symbols vs Ω.symbols).mpr
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (ih k (by omega)).1.trans (hstates k (by omega))

theorem evalOp_prepared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value} {F K : Finset SymbolId}
    (hp : PreparedSourceNamespace F K Ω) (he : BC.EvalOp D Δ Γ Ω op τ Ω') :
    PreparedSourceNamespace F (K ∪ τ.symbols) Ω' := by
  obtain ⟨hτ, hΩ⟩ := evalOp_symbols_subset he
  apply Finset.disjoint_left.mpr
  intro s hs hf
  apply Finset.disjoint_left.mp hp _ hf
  obtain hs | hs := Finset.mem_union.mp hs
  · exact Finset.mem_union_left K (hΩ hs)
  · obtain hs | hs := Finset.mem_union.mp hs
    · exact Finset.mem_union_right Ω.symbols hs
    · exact Finset.mem_union_left K (hτ hs)

/-- Writes admit the same conjugation as subtyping. A MOVE application must
    separately reconcile its newly created bottom annotation with its result. -/
theorem envWrite_instantiateWithSymbols
    {Ω Ω' : BC.Env} {π : BC.Path} {v : BC.Value}
    (ν : SymbolId → SymbolId) (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (he : BC.EnvWrite Ω π v Ω') :
    BC.EnvWrite (instantiateEnvWithSymbols ν σ Ω) π
      (instantiateValueWithSymbols ν σ v) (instantiateEnvWithSymbols ν σ Ω') := by
  have hr := he.substSymbols η.symm
  have hs := envWrite_subst (σ := σ) hr
  have ht := hs.substSymbols η
  simpa only [instantiateEnvWithSymbols_conjugate ν σ η hη,
    instantiateValueWithSymbols_conjugate ν σ η hη] using ht

end BorrowCheck.LLBCA.Call
