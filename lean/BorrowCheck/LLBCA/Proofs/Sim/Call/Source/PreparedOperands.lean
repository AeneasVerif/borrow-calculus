module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyOperand
public import BorrowCheck.BC.Proofs.LayoutEquivalentCapabilities
public import BorrowCheck.BC.Proofs.SymbolsMoveable
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem fold_symbolicIds_subset {α : Type} (f : α → Finset SymbolicId)
    (xs : List α) (S : Finset SymbolicId) :
    xs.foldl (fun acc x => acc ∪ f x) ∅ ⊆ S ↔ ∀ x ∈ xs, f x ⊆ S := by
  constructor
  · intro h x hx s hs
    exact h ((mem_foldl_union f xs ∅ s).mpr (Or.inr ⟨x, hx, hs⟩))
  · intro h s hs
    obtain hs | ⟨x, hx, hs⟩ := (mem_foldl_union f xs ∅ s).mp hs
    · exact False.elim (Finset.notMem_empty s hs)
    · exact h x hx hs

theorem read_symbolicIds_subset {v w : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.Read v P w) : w.symbolicIds ⊆ v.symbolicIds := by
  induction h with
  | empty hp hw => subst hw; exact Finset.Subset.rfl
  | derefBox hv hp h ih => subst hv; simpa only [BC.Ty.symbolicIds] using ih
  | mutBorrow hv hp h ih =>
      subst hv
      simp only [BC.Ty.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | shrBorrow hv hp h ih => subst hv; simpa only [BC.Ty.symbolicIds] using ih
  | mutLoan hv hp h ih => subst hv; simpa only [BC.Ty.symbolicIds] using ih
  | shrLoan hv hp h ih => subst hv; simpa only [BC.Ty.symbolicIds] using ih
  | resLoan hv hp h ih =>
      subst hv
      simp only [BC.Ty.symbolicIds]
      exact ih.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  | fieldTuple hv hg hp h ih =>
      subst hv
      simp only [BC.Ty.symbolicIds]
      exact ih.trans ((fold_symbolicIds_subset BC.Ty.symbolicIds _ _).mp
        Finset.Subset.rfl _ (List.mem_of_getElem? hg))
  | fieldCons hv hg hp h ih =>
      subst hv
      simp only [BC.Ty.symbolicIds]
      exact ih.trans ((fold_symbolicIds_subset BC.Ty.symbolicIds _ _).mp
        Finset.Subset.rfl _ (List.mem_of_getElem? hg))

theorem envRead_symbolicIds_subset {Ω : BC.Env} {π : BC.Path} {v : BC.Ty}
    (h : BC.Env.Read Ω π v) : v.symbolicIds ⊆ Ω.symbolicIds := by
  cases h with
  | base hl hr =>
      obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
      exact (read_symbolicIds_subset hr).trans (he ▸
        (fold_symbolicIds_subset (fun p : String × BC.Ty => p.2.symbolicIds) _ _).mp
          Finset.Subset.rfl p (List.mem_of_getElem? hp))

private theorem symbolicIds_set_subset {α : Type} (f : α → Finset SymbolicId)
    {xs : List α} {x : α} {S : Finset SymbolicId} (i : Nat)
    (hx : f x ⊆ S) (hs : ∀ y ∈ xs, f y ⊆ S) :
    ∀ y ∈ xs.set i x, f y ⊆ S := by
  intro y hy
  obtain hy | hy := List.mem_or_eq_of_mem_set hy
  · exact hs y hy
  · simpa only [hy] using hx

theorem write_symbolicIds_subset {v new out : BC.Ty} {P : BC.PathElems}
    {S : Finset SymbolicId} (h : BC.Ty.Write v P new out)
    (hv : v.symbolicIds ⊆ S) (hn : new.symbolicIds ⊆ S) : out.symbolicIds ⊆ S := by
  induction h with
  | empty hp ho => subst ho; exact hn
  | derefBox he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      exact ih hv hn
  | mutBorrow he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      exact Finset.union_subset (Finset.union_subset_iff.mp hv).1
        (ih (Finset.union_subset_iff.mp hv).2 hn)
  | shrBorrow he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      exact ih hv hn
  | mutLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      exact ih hv hn
  | shrLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      exact ih hv hn
  | resLoan he hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      obtain ⟨hpc, hf⟩ := Finset.union_subset_iff.mp hv
      obtain ⟨hp, hc⟩ := Finset.union_subset_iff.mp hpc
      exact Finset.union_subset (Finset.union_subset hp (ih hc hn)) hf
  | fieldTuple he hg hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      have hs := (fold_symbolicIds_subset BC.Ty.symbolicIds _ S).mp hv
      exact (fold_symbolicIds_subset BC.Ty.symbolicIds _ S).mpr
        (symbolicIds_set_subset _ _ (ih (hs _ (List.mem_of_getElem? hg)) hn) hs)
  | fieldCons he hg hp ho h ih =>
      subst he; subst ho
      simp only [BC.Ty.symbolicIds] at hv ⊢
      have hs := (fold_symbolicIds_subset BC.Ty.symbolicIds _ S).mp hv
      exact (fold_symbolicIds_subset BC.Ty.symbolicIds _ S).mpr
        (symbolicIds_set_subset _ _ (ih (hs _ (List.mem_of_getElem? hg)) hn) hs)

theorem envWrite_symbolicIds_subset {Ω Ω' : BC.Env} {π : BC.Path} {new : BC.Ty}
    (h : BC.Env.Write Ω π new Ω') (hn : new.symbolicIds ⊆ Ω.symbolicIds) :
    Ω'.symbolicIds ⊆ Ω.symbolicIds := by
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
          have hs := (fold_symbolicIds_subset
            (fun p : String × BC.Ty => p.2.symbolicIds) Ω.bindings Ω.symbolicIds).mp
              Finset.Subset.rfl
          have hout := write_symbolicIds_subset hw (hr ▸ hs p (List.mem_of_getElem? hg)) hn
          simp only [BC.Env.update, hg, BC.Env.symbolicIds]
          exact (fold_symbolicIds_subset _ _ _).mpr (symbolicIds_set_subset _ _ hout hs)

theorem copy_symbolicIds_subset {Δ : BC.TyVarCtx} {v w : BC.Ty}
    (h : BC.Copy D Δ v w) : w.symbolicIds ⊆ v.symbolicIds := by
  induction h with
  | lit hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | var hv hw hc => subst hv; subst hw; exact Finset.Subset.rfl
  | symbolic hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrBorrow hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | shrLoan hv h ih => subst hv; simpa only [BC.Ty.symbolicIds] using ih
  | fnPtr hv hw => subst hv; subst hw; exact Finset.Subset.rfl
  | ifThenElse hv hw h₀ h₁ ih₀ ih₁ =>
      subst hv; subst hw
      simp only [BC.Ty.symbolicIds]
      exact Finset.union_subset_union
        (Finset.union_subset_union Finset.Subset.rfl ih₀) ih₁
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      rename_i vs ws
      simp only [BC.Ty.symbolicIds]
      apply (fold_symbolicIds_subset BC.Ty.symbolicIds ws _).mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hiv : i < vs.length := by omega
      exact (ih i hiv).trans ((fold_symbolicIds_subset BC.Ty.symbolicIds vs _).mp
        Finset.Subset.rfl _ (List.getElem_mem hiv))
  | adt hv hw _ _ _ _ => subst hv; subst hw; exact Finset.Subset.rfl
  | cons hv hw hlen hs ih =>
      subst hv; subst hw
      rename_i vs ws
      simp only [BC.Ty.symbolicIds]
      apply (fold_symbolicIds_subset BC.Ty.symbolicIds ws _).mpr
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hiv : i < vs.length := by omega
      exact (ih i hiv).trans ((fold_symbolicIds_subset BC.Ty.symbolicIds vs _).mp
        Finset.Subset.rfl _ (List.getElem_mem hiv))
  | variants hv hw hlen hnone hlens hs ih =>
      subst hv; subst hw
      intro s hs'
      rw [BC.Ty.mem_symbolicIds_variants] at hs' ⊢
      obtain ⟨υs', hυs', υ', hυ', hm⟩ := hs'
      obtain ⟨n, hn'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ : ∃ υs, BC.Variants.lookup _ n = some υs :=
        Option.ne_none_iff_exists'.mp (fun h => by simp [(hnone n).mp h] at hn')
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ'
      have hl := hlens n υs υs' ⟨hn, hn'⟩
      exact ⟨υs, BC.Variants.lookup_mem hn, υs[k], List.getElem_mem (by omega),
        ih n υs υs' ⟨hn, hn'⟩ k (by omega) hk hm⟩

private theorem env_chain_symbolicIds {n : Nat} {Ωs : List BC.Env} {S : Finset SymbolicId}
    (hlen : Ωs.length = n + 1) (hzero : Ωs[0].symbolicIds ⊆ S)
    (hstep : ∀ k (hk : k < n), Ωs[k + 1].symbolicIds ⊆ Ωs[k].symbolicIds) :
    ∀ k (hk : k ≤ n), Ωs[k].symbolicIds ⊆ S := by
  intro k
  induction k with
  | zero => intro hk; exact hzero
  | succ k ih => intro hk; exact (hstep k (by omega)).trans (ih (by omega))

/-- Operand rules cannot create semantic symbolic ids; MOVE's bottom annotation
    and constructor type arguments contribute no semantic support. -/
theorem evalOp_symbolicIds_subset {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Ty}
    (h : BC.EvalOp D Δ Γ Ω op τ Ω') :
    τ.symbolicIds ⊆ Ω.symbolicIds ∧ Ω'.symbolicIds ⊆ Ω.symbolicIds := by
  induction h with
  | move hop ha hmove hw =>
      exact ⟨envRead_symbolicIds_subset (envAccess_read ha),
        envWrite_symbolicIds_subset hw (by simp only [BC.Ty.symbolicIds, Finset.empty_subset])⟩
  | copy hop ha hc =>
      exact ⟨(copy_symbolicIds_subset hc).trans (envRead_symbolicIds_subset (envAccess_read ha)),
        Finset.Subset.rfl⟩
  | literal hop ht =>
      subst ht
      exact ⟨by simp only [BC.Literal.Val.toType, BC.Ty.symbolicIds, Finset.empty_subset],
        Finset.Subset.rfl⟩
  | literalValue hop ht =>
      subst ht
      exact ⟨by simp only [BC.Ty.symbolicIds, Finset.empty_subset], Finset.Subset.rfl⟩
  | tuple hop ht hops hτs henv hzero hlast hs ih =>
      subst hop; subst ht
      rename_i Ω Ω' n ops vs Ωs
      have hstart : Ωs[0].symbolicIds ⊆ Ω.symbolicIds := by rw [hzero]
      have hstates := env_chain_symbolicIds henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates n (by omega)⟩
      simp only [BC.Ty.symbolicIds]
      apply (fold_symbolicIds_subset BC.Ty.symbolicIds vs Ω.symbolicIds).mpr
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (ih k (by omega)).1.trans (hstates k (by omega))
  | cons hop ht hd hn hty hargsWF hm hops hυs
      henv hzero hlast hs hσ hcompat ih =>
      subst hop; subst ht
      rename_i Ω Ω' T n m ts ops vs Ωs T_d σ
      have hstart : Ωs[0].symbolicIds ⊆ Ω.symbolicIds := by rw [hzero]
      have hstates := env_chain_symbolicIds henv hstart
        (fun k hk => (ih k hk).2)
      refine ⟨?_, hlast ▸ hstates m (by omega)⟩
      simp only [BC.Ty.symbolicIds]
      apply (fold_symbolicIds_subset BC.Ty.symbolicIds vs Ω.symbolicIds).mpr
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (ih k (by omega)).1.trans (hstates k (by omega))

theorem evalOp_prepared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Ty} {F K : Finset SymbolicId}
    (hp : PreparedSourceNamespace F K Ω) (he : BC.EvalOp D Δ Γ Ω op τ Ω') :
    PreparedSourceNamespace F (K ∪ τ.symbolicIds) Ω' := by
  obtain ⟨hτ, hΩ⟩ := evalOp_symbolicIds_subset he
  apply Finset.disjoint_left.mpr
  intro s hs hf
  apply Finset.disjoint_left.mp hp _ hf
  obtain hs | hs := Finset.mem_union.mp hs
  · exact Finset.mem_union_left K (hΩ hs)
  · obtain hs | hs := Finset.mem_union.mp hs
    · exact Finset.mem_union_right Ω.symbolicIds hs
    · exact Finset.mem_union_left K (hτ hs)

/-- Writes admit the same conjugation as subtyping. A MOVE application must
    separately reconcile its newly created bottom annotation with its result. -/
theorem envWrite_instantiateWithSymbolicIds
    {Ω Ω' : BC.Env} {π : BC.Path} {v : BC.Ty}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (he : BC.Env.Write Ω π v Ω') :
    BC.Env.Write (instantiateEnvWithSymbolicIds ν σ Ω) π
      (instantiateValueWithSymbolicIds ν σ v) (instantiateEnvWithSymbolicIds ν σ Ω') := by
  have hr := he.substSymbolicIds η.symm
  have hs := envWrite_subst (σ := σ) hr
  have ht := hs.substSymbolicIds η
  simpa only [instantiateEnvWithSymbolicIds_conjugate ν σ η hη,
    instantiateValueWithSymbolicIds_conjugate ν σ η hη] using ht

theorem instantiateValueWithSymbolicIds_wellFormed
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    {τ : BC.Ty} (hw : τ.WellFormedV D Δ_d) :
    (instantiateValueWithSymbolicIds ν σ τ).WellFormedV D Δ := by
  simpa only [instantiateValueWithSymbolicIds_conjugate ν σ η hη] using
    (subst_wellFormedV_of_full hσ _ (hw.substSymbolicIds η.symm)).substSymbolicIds η

theorem instantiateValueWithSymbolicIds_compat
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hσ : ∀ τ : BC.Ty, τ.WellFormed D Δ_d → (τ.subst σ).WellFormed D Δ)
    {τ : BC.Ty} (hw : τ.WellFormedV D Δ_d) :
    BC.Compat D (τ.subst σ) (instantiateValueWithSymbolicIds ν σ τ) := by
  have hc := compat_subst_wfl (σ := σ) hD (substClosed_of_wellFormed hσ) hw.toL
    (hw.substSymbolicIds η.symm).toL (hw.compat_substSymbolicIds η.symm)
  simpa only [instantiateValueWithSymbolicIds_conjugate ν σ η hη] using
    hc.trans ((subst_wellFormedV_of_full hσ _
      (hw.substSymbolicIds η.symm)).compat_substSymbolicIds η)

theorem envAccess_instantiateWithSymbolicIds
    {Ξ Γ : BC.LftCtx} {Ω : BC.Env} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Ty} {π : BC.Path}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (ha : BC.Env.PlaceProj Ξ Ω p k τ π) :
    BC.Env.PlaceProj Γ (instantiateEnvWithSymbolicIds ν σ Ω) p (substCapa σ k)
      (instantiateValueWithSymbolicIds ν σ τ) π := by
  have h₀ := ha.substSymbolicIds η.symm
  have h₁ := envAccess_subst hm hlive h₀
  have h₂ := h₁.substSymbolicIds η
  simpa only [instantiateEnvWithSymbolicIds_conjugate ν σ η hη,
    instantiateValueWithSymbolicIds_conjugate ν σ η hη] using h₂

/-- Construct unchanged Op-Move from a related actual input. The returned
    semantic type is also the exact annotation written by that rule. -/
theorem move_instantiateWithSymbolicIds_layout
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' Ω_a : BC.Env} {p : BC.Place} {τ : BC.Ty} {π : BC.Path}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hw : ∀ b ∈ Ω.bindings, b.2.WellFormedV D Δ_d)
    (hwa : ∀ b ∈ Ω_a.bindings, b.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω))
    (ha : BC.Env.PlaceProj Ξ Ω p .mut τ π)
    (hτ : τ.Moveable D Δ_d) (hwrite : BC.Env.Write Ω π (.bot τ) Ω') :
    ∃ τ_a Ω_a',
      BC.EvalOp D Δ Γ Ω_a (.move p) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (instantiateValueWithSymbolicIds ν σ τ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbolicIds ν σ Ω') ∧
      τ_a.WellFormedV D Δ ∧ ∀ b ∈ Ω_a'.bindings, b.2.WellFormedV D Δ := by
  have hat : BC.Env.PlaceProj Γ (instantiateEnvWithSymbolicIds ν σ Ω) p .mut
      (instantiateValueWithSymbolicIds ν σ τ) π := by
    simpa only [substCapa] using envAccess_instantiateWithSymbolicIds ν σ η hη hm hlive ha
  obtain ⟨τ_a, haa, hτa⟩ := hr.access hat
  have hwt := envAccess_wellFormed hw ha
  have hwta := envAccess_wellFormed hwa haa
  have hwti := instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ hwt
  have hmti : (instantiateValueWithSymbolicIds ν σ τ).Moveable D Δ := by
    have hm₀ := (BC.Ty.isMoveable_substSymbolicIds τ η.symm).mpr hτ
    have hm₁ := hmove _ hm₀
    have hm₂ := (BC.Ty.isMoveable_substSymbolicIds _ η).mpr hm₁
    simpa only [instantiateValueWithSymbolicIds_conjugate ν σ η hη] using hm₂
  have hc : BC.Compat D τ_a (τ.subst σ) :=
    (hτa.compatV hD hwta.toL hwti).trans
      (instantiateValueWithSymbolicIds_compat ν σ η hη hD hσ hwt).symm
  have hwt' := envWrite_instantiateWithSymbolicIds ν σ η hη hwrite
  simp only [instantiateValueWithSymbolicIds] at hwt'
  obtain ⟨Ω_a', hwa', hr'⟩ := hr.write (.bot rfl rfl hc) hwt'
  exact ⟨τ_a, Ω_a', .move rfl haa ((hτa.isMoveable Δ).mpr hmti) hwa',
    hτa, hr', hwta,
    envWrite_wellFormed hD hwa' (envAccess_read haa) hwa (.bot rfl (.refl))⟩

private theorem related_operand_chain {n : Nat}
    (R : Fin (n + 1) → BC.Env → Prop)
    (P : Fin n → BC.Env → BC.Ty → BC.Env → Prop)
    (step : ∀ (i : Fin n) E, R i.castSucc E →
      ∃ τ E', P i E τ E' ∧ R i.succ E')
    (E : BC.Env) (he : R 0 E) :
    ∃ (Es : Fin (n + 1) → BC.Env) (ts : Fin n → BC.Ty),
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

theorem evalOp_instantiateWithSymbolicIds_layout
    {D : BC.DeclCtx} {Δ Δ_d : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {op : BC.Operand} {τ : BC.Ty}
    (ν : SymbolicId → SymbolicId) (σ : BC.RenSubst) (η : Equiv.Perm SymbolicId)
    (hη : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν)
    (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ Γ)
    (hlive : ∀ α, BC.LftLive Ξ α → BC.LftLive Γ (σ.applyLft α))
    (hσ : ∀ υ : BC.Ty, υ.WellFormed D Δ_d → (υ.subst σ).WellFormed D Δ)
    (hmove : ∀ υ : BC.Ty, υ.Moveable D Δ_d → (υ.subst σ).Moveable D Δ)
    (hcopy : ∀ υ υ', BC.Copy D Δ_d υ υ' → BC.Copy D Δ (υ.subst σ) (υ'.subst σ))
    (he : BC.EvalOp D Δ_d Ξ Ω op τ Ω')
    (hw : ∀ b ∈ Ω.bindings, b.2.WellFormedV D Δ_d)
    (Ω_a : BC.Env) (hwa : ∀ b ∈ Ω_a.bindings, b.2.WellFormedV D Δ)
    (hr : BC.Env.LayoutEquivalent D Ω_a (instantiateEnvWithSymbolicIds ν σ Ω)) :
    ∃ τ_a Ω_a',
      BC.EvalOp D Δ Γ Ω_a (instantiateOperandWithSymbolicIds ν σ op) τ_a Ω_a' ∧
      BC.Ty.LayoutEquivalent D τ_a (instantiateValueWithSymbolicIds ν σ τ) ∧
      BC.Env.LayoutEquivalent D Ω_a' (instantiateEnvWithSymbolicIds ν σ Ω') ∧
      τ_a.WellFormedV D Δ ∧ ∀ b ∈ Ω_a'.bindings, b.2.WellFormedV D Δ := by
  induction he generalizing Ω_a with
  | move hop ha hτ hwrite =>
      subst hop
      simp only [instantiateOperandWithSymbolicIds]
      exact move_instantiateWithSymbolicIds_layout ν σ η hη hD hm hlive hσ hmove
        hw hwa hr ha hτ hwrite
  | copy hop ha hc =>
      subst hop
      have hat := envAccess_instantiateWithSymbolicIds ν σ η hη hm hlive ha
      simp only [substCapa] at hat
      have hc₀ := hc.substSymbolicIds η.symm
      have hc₁ := hcopy _ _ hc₀
      have hc₂ := hc₁.substSymbolicIds η
      simp only [instantiateValueWithSymbolicIds_conjugate ν σ η hη] at hc₂
      obtain ⟨υ, hυ, hrel⟩ := hr.access hat
      obtain ⟨τ_a, hca, hrτ⟩ := hrel.copy hc₂
      simp only [instantiateOperandWithSymbolicIds]
      exact ⟨τ_a, Ω_a, .copy rfl hυ hca, hrτ, hr,
        copy_wellFormed hca (envAccess_wellFormed hwa hυ), hwa⟩
  | literal hop ht =>
      subst hop; subst ht
      simp only [instantiateOperandWithSymbolicIds]
      refine ⟨_, Ω_a, .literal rfl rfl, ?_, hr, ?_, hwa⟩
      · simp only [BC.Literal.Val.toType, instantiateValueWithSymbolicIds]
        exact .refl rfl
      · simp only [BC.Literal.Val.toType]
        exact ⟨trivial, by simp only [BC.Ty.WellFormedL]⟩
  | literalValue hop ht =>
      subst hop; subst ht
      simp only [instantiateOperandWithSymbolicIds]
      refine ⟨_, Ω_a, .literalValue rfl rfl, ?_, hr, ?_, hwa⟩
      · simp only [instantiateValueWithSymbolicIds]
        exact .refl rfl
      · exact ⟨trivial, by simp only [BC.Ty.WellFormedL]⟩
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
          BC.Env.LayoutEquivalent D E (instantiateEnvWithSymbolicIds ν σ Ωs[i.val]))
        (fun i E υ E' => BC.EvalOp D Δ Γ E
          (instantiateOperandWithSymbolicIds ν σ ops[i.val]) υ E' ∧
          BC.Ty.LayoutEquivalent D υ (instantiateValueWithSymbolicIds ν σ vs[i.val]) ∧
          υ.WellFormedV D Δ)
        (fun i E hi => by
          obtain ⟨υ, E', he, hυ, hr', hwυ, hwE'⟩ :=
            ih i.val i.isLt (hstates i.val (by omega)) E hi.1 hi.2
          exact ⟨υ, E', ⟨he, hυ, hwυ⟩, hwE', hr'⟩)
        Ω_a ⟨hwa, by simpa only [Fin.val_zero, hzero] using hr⟩
      refine ⟨.tuple (List.ofFn ts), Es ⟨ops.length, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [instantiateOperandWithSymbolicIds]
        refine .tuple (n := ops.length) (Ωs := List.ofFn Es) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
        · simp only [List.length_map]
        · simp only [List.length_ofFn]
        · simp only [List.length_ofFn]
        · simpa using hEs
        · simp only [List.getElem_ofFn]
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map, Fin.castSucc, Fin.castAdd,
            Fin.castLE, Fin.succ] using (hPs ⟨i, hi⟩).1
      · simp only [instantiateValueWithSymbolicIds]
        refine .tuple rfl rfl ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
      · refine BC.Ty.WellFormedV.tuple_iff.mpr ?_
        intro v hv
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact (hPs i).2.2
      · exact (hRs ⟨ops.length, by omega⟩).1
  | cons hop ht hd hn hty hargsWFi hmf hops htypes henv hzero hlast hs hσd hcompatσ ih =>
      subst hop; subst ht
      rename_i Ω Ω' T n m τargs ops vs Ωs T_d σd
      subst hops hσd
      have hargsWF : ∀ v ∈ τargs, BC.Ty.WellFormed D Δ_d v := by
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
          BC.Env.LayoutEquivalent D E (instantiateEnvWithSymbolicIds ν σ Ωs[i.val]))
        (fun i E υ E' => BC.EvalOp D Δ Γ E
          (instantiateOperandWithSymbolicIds ν σ ops[i.val]) υ E' ∧
          BC.Ty.LayoutEquivalent D υ (instantiateValueWithSymbolicIds ν σ vs[i.val]) ∧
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
        have hc₁ := instantiateValueWithSymbolicIds_compat ν σ η hη hD hσ hwv
        have hc₂ := ((hPs ⟨i, by omega⟩).2.1.compatV hD (hPs ⟨i, by omega⟩).2.2.toL
          (instantiateValueWithSymbolicIds_wellFormed ν σ η hη hσ hwv)).symm
        exact hc₀.trans (hc₁.trans hc₂)
      have hf' : T_d.fieldTypes n T_d.emptyLftArgs (τargs.map (BC.Ty.subst σ)) = τf.map (BC.Ty.subst σ) := by
        rw [← hf,
          fieldTypes_subst (σ := σ) (n := n) hD hd (Nat.le_of_eq hty)]
        simp [BC.TypeDecl.emptyLftArgs]
      have heval : BC.EvalOp D Δ Γ Ω_a
          (instantiateOperandWithSymbolicIds ν σ (.cons T n τargs ops))
          (.cons T n (τargs.map (BC.Ty.subst σ)) (List.ofFn ts))
          (Es ⟨ops.length, by omega⟩) := by
        simp only [instantiateOperandWithSymbolicIds]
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
              (τargs.map (BC.Ty.subst σ))).length := by
            rw [BC.TypeDecl.length_fieldTypes]
            omega
          rw [← fieldTypes_getElem_subst hk₁]
          simp only [hf', List.getElem_map, List.getElem_ofFn]
          exact hfields k (by omega)
      refine ⟨_, _, heval, ?_, ?_, ?_, (hRs ⟨ops.length, by omega⟩).1⟩
      · simp only [instantiateValueWithSymbolicIds]
        refine .cons rfl rfl rfl (fun _ _ => .refl) ?_ ?_
        · simp only [List.length_ofFn, List.length_map]
          exact htypes.symm
        · intro i hi
          simpa only [List.getElem_ofFn, List.getElem_map] using
            (hPs ⟨i, by simpa only [List.length_ofFn] using hi⟩).2.1
      · simpa only [hlast] using (hRs ⟨ops.length, by omega⟩).2
      · have hfold : BC.Compat D
            (.cons T n (τargs.map (BC.Ty.subst σ)) (List.ofFn ts))
            (.adt T (T_d.emptyLftArgs.map BC.LftVar.ofOpt)
              (τargs.map (BC.Ty.subst σ))) := by
          refine .consAdtOld rfl rfl hd ?_ rfl (fun _ _ => .refl) hn hf' ?_ ?_
            (by simpa only [List.length_map] using hty.symm)
          · simp [BC.TypeDecl.emptyLftArgs]
          · simp only [List.length_map, List.length_ofFn]
            omega
          · intro i hi
            simpa only [List.getElem_ofFn, List.getElem_map] using
              (hfields i (by simp only [List.length_ofFn] at hi; omega)).symm
        have hconsC : (BC.Ty.cons T n (τargs.map (BC.Ty.subst σ)) (List.ofFn ts)).Closed := by
          refine ⟨BC.Tys.LC_iff.mpr fun υ hυ => ?_, BC.Tys.LC_iff.mpr fun υ hυ => ?_⟩
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
            exact (hσ v (hargsWF v hv)).closed
          · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hυ
            exact (hPs i).2.2.1
        refine ⟨hconsC, ?_⟩
        apply (hfold.wellFormedL_iff hD hconsC).mpr
        simp only [BC.Ty.WellFormedL]
        refine ⟨⟨T_d, hd, by simp [BC.TypeDecl.emptyLftArgs],
          by simpa only [List.length_map] using hty⟩, ?_⟩
        intro υ hυ
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hυ
        exact (hσ v (hargsWF v hv)).toL

end BorrowCheck.LLBCA.Call
