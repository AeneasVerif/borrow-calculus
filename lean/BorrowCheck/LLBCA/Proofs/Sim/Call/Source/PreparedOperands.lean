module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.BC.Proofs.SymbolsMoveable
public import BorrowCheck.LLBCA.Proofs.RenSubst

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
    (h : BC.Copy D Δ v w) : w.symbols ⊆ v.symbols := by
  induction h with
  | lit hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | var hv hw hc => subst hv; subst hw; exact Finset.Subset.rfl
  | symbolic hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrBorrow hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrLoan hv h ih => subst hv; simpa only [BC.Value.symbols] using ih
  | fnPtr hv hw => subst hv; subst hw; exact Finset.Subset.rfl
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
  | adt hv hw _ _ _ _ => subst hv; subst hw; exact Finset.Subset.rfl
  | cons hv hw hlen hs ih =>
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
  | copy hop ha hc =>
      exact ⟨(copy_symbols_subset hc).trans (envRead_symbols_subset (envAccess_read ha)),
        Finset.Subset.rfl⟩
  | lit hop ht =>
      subst ht
      exact ⟨by simp only [BC.Literal.Val.toType, BC.Value.symbols, Finset.empty_subset],
        Finset.Subset.rfl⟩
  | literalValue hop ht =>
      subst ht
      exact ⟨by simp only [BC.Value.symbols, Finset.empty_subset], Finset.Subset.rfl⟩
  | tuple hop ht hops hτs henv hzero hlast hs ih =>
      subst hop; subst ht
      rename_i Ω Ω' n ops vs Ωs
      have hstart : Ωs[0].symbols ⊆ Ω.symbols := by rw [hzero]
      have hstates := env_chain_symbols henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates n (by omega)⟩
      simp only [BC.Value.symbols]
      apply (fold_symbols_subset BC.Value.symbols vs Ω.symbols).mpr
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (ih k (by omega)).1.trans (hstates k (by omega))
  | cons hop ht hd hn hty hargsWF hm hops hυs
      henv hzero hlast hs hσ hcompat ih =>
      subst hop; subst ht
      rename_i Ω Ω' T n m ts ops vs Ωs T_d σ
      have hstart : Ωs[0].symbols ⊆ Ω.symbols := by rw [hzero]
      have hstates := env_chain_symbols henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates m (by omega)⟩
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
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (he : BC.EnvWrite Ω π v Ω') :
    BC.EnvWrite (instantiateEnvWithSymbols ν σ Ω) π
      (instantiateValueWithSymbols ν σ v) (instantiateEnvWithSymbols ν σ Ω') := by
  have hr := he.substSymbols η.symm
  have hs := envWrite_subst (σ := σ) hr
  have ht := hs.substSymbols η
  simpa only [instantiateEnvWithSymbols_conjugate ν σ η hη,
    instantiateValueWithSymbols_conjugate ν σ η hη] using ht

theorem instantiateValueWithSymbols_wellFormed
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    {τ : BC.Value} (hw : τ.WellFormedV D Δ_d) :
    (instantiateValueWithSymbols ν σ τ).WellFormedV D Δ := by
  simpa only [instantiateValueWithSymbols_conjugate ν σ η hη] using
    (subst_wellFormedV_of_full hσ _ (hw.substSymbols η.symm)).substSymbols η

theorem instantiateValueWithSymbols_compat
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ τ : BC.Value, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    {τ : BC.Value} (hw : τ.WellFormedV D Δ_d) :
    BC.Compat D (τ.subst σ) (instantiateValueWithSymbols ν σ τ) := by
  have hc := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hw.toL
    (hw.substSymbols η.symm).toL (hw.compat_substSymbols η.symm)
  simpa only [instantiateValueWithSymbols_conjugate ν σ η hη] using
    hc.trans ((subst_wellFormedV_of_full hσ _
      (hw.substSymbols η.symm)).compat_substSymbols η)

theorem envAccess_instantiateWithSymbols
    {Ξ Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : BC.Path}
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (ha : BC.EnvAccess Ξ Ω p k τ π) :
    BC.EnvAccess Γ (instantiateEnvWithSymbols ν σ Ω) p (substCapa σ k)
      (instantiateValueWithSymbols ν σ τ) π := by
  have h₀ := ha.substSymbols η.symm
  have h₁ := envAccess_subst hm hlive h₀
  have h₂ := h₁.substSymbols η
  simpa only [instantiateEnvWithSymbols_conjugate ν σ η hη,
    instantiateValueWithSymbols_conjugate ν σ η hη] using h₂

/-- Construct unchanged Op-Move from a related actual input. The returned
    semantic type is also the exact annotation written by that rule. -/
theorem move_instantiateWithSymbols_layout
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' Ω_a : BC.Env} {p : BC.Place} {τ : BC.Value} {π : BC.Path}
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hw : ∀ b ∈ Ω.bindings, b.2.WellFormedV D Δ_d)
    (hwa : ∀ b ∈ Ω_a.bindings, b.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω))
    (ha : BC.EnvAccess Ξ Ω p .mut τ π)
    (hτ : τ.isMoveable D Δ_d) (hwrite : BC.EnvWrite Ω π (.bot τ) Ω') :
    ∃ τ_a Ω_a',
      BC.EvalOp D Δ Γ Ω_a (.move p) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (instantiateValueWithSymbols ν σ τ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
      τ_a.WellFormedV D Δ ∧ ∀ b ∈ Ω_a'.bindings, b.2.WellFormedV D Δ := by
  have hat : BC.EnvAccess Γ (instantiateEnvWithSymbols ν σ Ω) p .mut
      (instantiateValueWithSymbols ν σ τ) π := by
    simpa only [substCapa] using envAccess_instantiateWithSymbols ν σ η hη hm hlive ha
  obtain ⟨τ_a, haa, hτa⟩ := hr.access hat
  have hwt := envAccess_wellFormed hw ha
  have hwta := envAccess_wellFormed hwa haa
  have hwti := instantiateValueWithSymbols_wellFormed ν σ η hη hσ hwt
  have hmti : (instantiateValueWithSymbols ν σ τ).isMoveable D Δ := by
    have hm₀ := (BC.Value.isMoveable_substSymbols τ η.symm).mpr hτ
    have hm₁ := hmove _ hm₀
    have hm₂ := (BC.Value.isMoveable_substSymbols _ η).mpr hm₁
    simpa only [instantiateValueWithSymbols_conjugate ν σ η hη] using hm₂
  have hc : BC.Compat D τ_a (τ.subst σ) :=
    (hτa.compatV hD hwta.toL hwti).trans
      (instantiateValueWithSymbols_compat ν σ η hη hD hσ hwt).symm
  have hwt' := envWrite_instantiateWithSymbols ν σ η hη hwrite
  simp only [instantiateValueWithSymbols] at hwt'
  obtain ⟨Ω_a', hwa', hr'⟩ := hr.write (.bot rfl rfl hc) hwt'
  exact ⟨τ_a, Ω_a', .move rfl haa ((hτa.isMoveable Δ).mpr hmti) hwa',
    hτa, hr', hwta,
    envWrite_wellFormed hD hwa' (envAccess_read haa) hwa (.bot rfl (.refl))⟩

private theorem related_operand_chain {n : Nat}
    (R : Fin (n + 1) → BC.Env → Prop)
    (P : Fin n → BC.Env → BC.Value → BC.Env → Prop)
    (step : ∀ (i : Fin n) E, R i.castSucc E →
      ∃ τ E', P i E τ E' ∧ R i.succ E')
    (E : BC.Env) (he : R 0 E) :
    ∃ (Es : Fin (n + 1) → BC.Env) (ts : Fin n → BC.Value),
      Es 0 = E ∧ (∀ i, R i (Es i)) ∧
      ∀ i, P i (Es i.castSucc) (ts i) (Es i.succ) := by
  induction n generalizing E with
  | zero =>
      refine ⟨fun _ => E, Fin.elim0, rfl, ?_, ?_⟩
      · intro i
        have hi : i = 0 := Fin.eq_zero i
        simpa only [hi] using he
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨τ, E', hp, hr⟩ := step 0 E he
      obtain ⟨Es, ts, hzero, hs, hsteps⟩ :=
        ih (fun i => R i.succ) (fun i => P i.succ)
          (fun i E hi => step i.succ E hi) E' hr
      refine ⟨Fin.cases E Es, Fin.cases τ ts, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases he (fun j => hs j) i
      · intro i
        refine Fin.cases ?_ (fun j => hsteps j) i
        change P 0 E τ (Es 0)
        rw [hzero]
        exact hp

theorem evalOp_instantiateWithSymbols_layout
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Value}
    (ν : SymbolId → SymbolId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ υ : BC.Value, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Value, υ.isMoveable D Δ_d → (υ.subst σ).isMoveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' → BC.Copy D Δ (υ.subst σ) (υ'.subst σ))
    (he : BC.EvalOp D Δ_d Ξ Ω op τ Ω')
    (hw : ∀ b ∈ Ω.bindings, b.2.WellFormedV D Δ_d)
    (Ω_a : BC.Env) (hwa : ∀ b ∈ Ω_a.bindings, b.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbols ν σ Ω)) :
    ∃ τ_a Ω_a',
      BC.EvalOp D Δ Γ Ω_a (instantiateOperandWithSymbols ν σ op) τ_a Ω_a' ∧
      BC.Value.LayoutEquivalent D τ_a (instantiateValueWithSymbols ν σ τ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbols ν σ Ω') ∧
      τ_a.WellFormedV D Δ ∧ ∀ b ∈ Ω_a'.bindings, b.2.WellFormedV D Δ := by
  induction he generalizing Ω_a with
  | move hop ha hτ hwrite =>
      subst hop
      simp only [instantiateOperandWithSymbols]
      exact move_instantiateWithSymbols_layout ν σ η hη hD hm hlive hσ hmove
        hw hwa hr ha hτ hwrite
  | copy hop ha hc =>
      subst hop
      have hat := envAccess_instantiateWithSymbols ν σ η hη hm hlive ha
      simp only [substCapa] at hat
      have hc₀ := hc.substSymbols η.symm
      have hc₁ := hcopy _ _ hc₀
      have hc₂ := hc₁.substSymbols η
      simp only [instantiateValueWithSymbols_conjugate ν σ η hη] at hc₂
      obtain ⟨υ, hυ, hrel⟩ := hr.access hat
      obtain ⟨τ_a, hca, hrτ⟩ := hrel.copy hc₂
      simp only [instantiateOperandWithSymbols]
      exact ⟨τ_a, Ω_a, .copy rfl hυ hca, hrτ, hr,
        copy_wellFormed hca (envAccess_wellFormed hwa hυ), hwa⟩
  | lit hop ht =>
      subst hop; subst ht
      simp only [instantiateOperandWithSymbols]
      refine ⟨_, Ω_a, .lit rfl rfl, ?_, hr, ?_, hwa⟩
      · simp only [BC.Literal.Val.toType, instantiateValueWithSymbols]
        exact .refl rfl
      · simp only [BC.Literal.Val.toType]
        exact ⟨trivial, by simp only [BC.Value.WellFormedL]⟩
  | literalValue hop ht =>
      subst hop; subst ht
      simp only [instantiateOperandWithSymbols]
      refine ⟨_, Ω_a, .literalValue rfl rfl, ?_, hr, ?_, hwa⟩
      · simp only [instantiateValueWithSymbols]
        exact .refl rfl
      · exact ⟨trivial, by simp only [BC.Value.WellFormedL]⟩
  | tuple hop ht hops htypes henv hzero hlast hs ih =>
      subst hop; subst ht
      rename_i Ω Ω' n ops vs Ωs
      subst hops
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_subst hD hm hlive hσ hmove
          (fun υ υ' hc => ⟨_, hcopy υ υ' hc, .refl rfl⟩) (hs k hk) hwk).choose_spec.2.2.2)
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ b ∈ E.bindings, b.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E (instantiateEnvWithSymbols ν σ Ωs[i.val]))
        (fun i E υ E' => BC.EvalOp D Δ Γ E
          (instantiateOperandWithSymbols ν σ ops[i.val]) υ E' ∧
          BC.Value.LayoutEquivalent D υ (instantiateValueWithSymbols ν σ vs[i.val]) ∧
          υ.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨υ, E', he, hυ, hr', hwυ, hwE'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨υ, E', ⟨he, hυ, hwυ⟩, hwE', hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      refine ⟨.tuple (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [instantiateOperandWithSymbols]
        refine .tuple (n := ops.length) (Ωs := List.ofFn Es) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [List.length_map]
        · simp only [List.length_ofFn]
        · simp only [List.length_ofFn]
        · simpa using hEs
        · simp only [List.getElem_ofFn]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using (hPs ⟨i, hi⟩).1
      · simp only [instantiateValueWithSymbols]
        refine .tuple rfl rfl ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
      · refine BC.Value.WellFormedV.tuple_iff.mpr ?_
        intro v hv
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact (hPs i).2.2
      · exact (hRs ⟨ops.length, by omega⟩).1
  | cons hop ht hd hn hty hargsWFi hmf hops htypes henv hzero hlast hs hσd hcompatσ ih =>
      subst hop; subst ht
      rename_i Ω Ω' T n m τargs ops vs Ωs T_d σd
      subst hops hσd
      have hargsWF : ∀ v ∈ τargs, BC.Value.WellFormed D Δ_d v := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hargsWFi j hj
      obtain ⟨τf, hf⟩ : ∃ τf, T_d.fieldTypes n T_d.emptyLftArgs τargs = τf := ⟨_, rfl⟩
      have hlenf : vs.length = τf.length := by
        rw [← hf, BC.TypeDecl.length_fieldTypes]
        omega
      have hcompat : ∀ k (hk : k < vs.length), BC.Compat D τf[k] vs[k] := by
        intro k hk
        subst hf
        rw [fieldTypes_getElem_subst]
        exact hcompatσ k (by omega)
      have hstates := env_chain_wellFormed henv (hzero ▸ hw)
        (fun k hk hwk => (evalOp_subst hD hm hlive hσ hmove
          (fun υ υ' hc => ⟨_, hcopy υ υ' hc, .refl rfl⟩) (hs k hk) hwk).choose_spec.2.2.2)
      have hvals : ∀ k (hk : k < vs.length), vs[k].WellFormedV D Δ_d := by
        intro k hk
        exact (evalOp_subst hD hm hlive hσ hmove (fun υ υ' hc => ⟨_, hcopy υ υ' hc, .refl rfl⟩)
          (hs k (by omega)) (hstates k (by omega))).choose_spec.2.2.1
      obtain ⟨Es, ts, hEs, hRs, hPs⟩ := related_operand_chain
        (n := ops.length)
        (fun i E => (∀ b ∈ E.bindings, b.2.WellFormedV D Δ) ∧
          BC.Env.LayoutEquivalent D E (instantiateEnvWithSymbols ν σ Ωs[i.val]))
        (fun i E υ E' => BC.EvalOp D Δ Γ E
          (instantiateOperandWithSymbols ν σ ops[i.val]) υ E' ∧
          BC.Value.LayoutEquivalent D υ (instantiateValueWithSymbols ν σ vs[i.val]) ∧
          υ.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨υ, E', he, hυ, hr', hwυ, hwE'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨υ, E', ⟨he, hυ, hwυ⟩, hwE', hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      have hfields : ∀ i (hi : i < vs.length),
          BC.Compat D (τf[i].subst σ) (ts ⟨i, by omega⟩) := by
        intro i hi
        have hwv := hvals i hi
        have hwf := ((hcompat i hi).wellFormedL_iff hD).mpr hwv.toL
        have hc₀ := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hwf hwv.toL
          (hcompat i hi)
        have hc₁ := instantiateValueWithSymbols_compat ν σ η hη hD hσ hwv
        have hc₂ := ((hPs ⟨i, by omega⟩).2.1.compatV hD (hPs ⟨i, by omega⟩).2.2.toL
          (instantiateValueWithSymbols_wellFormed ν σ η hη hσ hwv)).symm
        exact hc₀.trans (hc₁.trans hc₂)
      have hf' : T_d.fieldTypes n T_d.emptyLftArgs (τargs.map (BC.Value.subst σ)) =
          τf.map (BC.Value.subst σ) := by
        rw [← hf, fieldTypes_subst (σ := σ) (n := n) hD hd (Nat.le_of_eq hty)]
        simp [BC.TypeDecl.emptyLftArgs]
      have heval : BC.EvalOp D Δ Γ Ω_a
          (instantiateOperandWithSymbols ν σ (.cons T n τargs ops))
          (.cons T n (τargs.map (BC.Value.subst σ)) (List.ofFn ts))
          (Es ⟨ops.length, by omega⟩) := by
        simp only [instantiateOperandWithSymbols]
        refine .cons (m := ops.length) (Ωs := List.ofFn Es)
          rfl rfl hd hn (by simpa only [List.length_map] using hty) ?_ hmf (by simp)
          (by simp) (by simp) ?_ ?_ ?_ rfl ?_
        · intro j hj
          rw [List.getElem_map]
          exact hσ _ (hargsWFi j (by simpa using hj))
        · simpa using hEs
        · simp only [List.getElem_ofFn]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using (hPs ⟨i, hi⟩).1
        · intro k hk
          have hk₁ : k < (T_d.fieldTypes n T_d.emptyLftArgs
              (τargs.map (BC.Value.subst σ))).length := by
            rw [BC.TypeDecl.length_fieldTypes]
            omega
          rw [← fieldTypes_getElem_subst hk₁]
          simp only [hf', List.getElem_map, List.getElem_ofFn]
          exact hfields k (by omega)
      refine ⟨_, _, heval, ?_, ?_, ?_, (hRs ⟨ops.length, by omega⟩).1⟩
      · simp only [instantiateValueWithSymbols]
        refine .cons rfl rfl rfl (fun _ _ => .refl) ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
      · have hfold : BC.Compat D
            (.cons T n (τargs.map (BC.Value.subst σ)) (List.ofFn ts))
            (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt)
              (τargs.map (BC.Value.subst σ))) := by
          refine .consAdtOld rfl rfl hd ?_ rfl (fun _ _ => .refl) hn hf' ?_ ?_
            (by simpa only [List.length_map] using hty.symm)
          · simp [BC.TypeDecl.emptyLftArgs]
          · simp only [List.length_map, List.length_ofFn]
            omega
          · intro i hi
            simpa only [List.getElem_ofFn, List.getElem_map] using
              (hfields i (by simp only [List.length_ofFn] at hi; omega)).symm
        have hconsC : (BC.Value.cons T n (τargs.map (BC.Value.subst σ)) (List.ofFn ts)).Closed := by
          refine ⟨BC.Values.LC_iff.mpr fun υ hυ => ?_, BC.Values.LC_iff.mpr fun υ hυ => ?_⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
            exact (hσ v (hargsWF v hv)).closed
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hυ
            exact (hPs i).2.2.1
        refine ⟨hconsC, ?_⟩
        apply (hfold.wellFormedL_iff hD hconsC).mpr
        simp only [BC.Value.WellFormedL]
        refine ⟨⟨T_d, hd, by simp [BC.TypeDecl.emptyLftArgs],
          by simpa only [List.length_map] using hty⟩, ?_⟩
        intro υ hυ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
        exact (hσ v (hargsWF v hv)).toL

end BorrowCheck.LLBCA.Call
