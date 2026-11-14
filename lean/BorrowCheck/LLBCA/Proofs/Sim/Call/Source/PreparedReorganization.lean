module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.LLBCA.Proofs.RenSubst

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Direct reorganization preserves well-formedness. -/
theorem directReorg_wellFormed_full {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ :=
  directReorg_wellFormed hD h hw

theorem value_substSymbolicIds_substLifetimes (ρ : SymbolicId → SymbolicId)
    (σ : Lifetime → Lifetime) (v : BC.Ty) :
    (v.substLifetimes σ).substSymbolicIds ρ = (v.substSymbolicIds ρ).substLifetimes σ := by
  apply BC.Ty.rec
    (motive_1 := fun v =>
      (v.substLifetimes σ).substSymbolicIds ρ = (v.substSymbolicIds ρ).substLifetimes σ)
    (motive_2 := fun vs =>
      (vs.map (BC.Ty.substLifetimes σ)).map (BC.Ty.substSymbolicIds ρ) =
        (vs.map (BC.Ty.substSymbolicIds ρ)).map (BC.Ty.substLifetimes σ))
    (t := v)
  case lit => intro l; simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  case var => intro a; simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  case tuple =>
    intro vs ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihs, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc]
  case shrBorrow =>
    intro α v ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case mutLoan =>
    intro α v ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case shrLoan =>
    intro α v ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihp, ihc, ihf]
  case box =>
    intro v ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case adt =>
    intro T αs vs ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, ihv]
  case bot =>
    intro v ih
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  case symbolic =>
    intro s l
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds]
  case ifThenElse =>
    intro s a b iha ihb
    simp only [BC.Ty.substLifetimes, BC.Ty.substSymbolicIds, iha, ihb]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

theorem env_substSymbolicIds_substLifetimes (ρ : SymbolicId → SymbolicId)
    (σ : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes σ).substSymbolicIds ρ = (Ω.substSymbolicIds ρ).substLifetimes σ := by
  simp only [BC.Env.substLifetimes, BC.Env.substSymbolicIds, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (value_substSymbolicIds_substLifetimes ρ σ p.2)

theorem env_allValid_substSymbolicIds {Ξ : BC.LftCtx} {Ω : BC.Env}
    (ρ : SymbolicId → SymbolicId) (h : BC.Env.ValidLifetimes Ξ Ω) :
    BC.Env.ValidLifetimes Ξ (Ω.substSymbolicIds ρ) := by
  intro x τ hp
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
  exact (allValidLifetimes_substSymbolicIds ρ Ξ q.2).mpr (h q.1 q.2 hq)

theorem value_subst_avoids {σ : BC.RenSubst} {s : SymbolicId}
    (hσ : ∀ a, s ∉ (σ.applyTy a).symbolicIds) (v : BC.Ty)
    (hv : s ∉ v.symbolicIds) : s ∉ (v.subst σ).symbolicIds := by
  induction v using BC.Ty.induct generalizing σ with
  | lit => simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.notMem_empty, not_false_eq_true]
  | var a => simpa only [BC.Ty.subst, BC.RenSubst.applyTy, BC.RenSubst.toSubst_ty] using hσ a
  | bot => simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.notMem_empty, not_false_eq_true]
  | symbolic => simpa only [BC.Ty.subst] using hv
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.mem_union, not_or] at hv ⊢
      exact ⟨ihp hσ hv.1, ihc hσ hv.2⟩
  | shrBorrow α v ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      exact ih hσ hv
  | mutLoan α v ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      exact ih hσ hv
  | shrLoan α v ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      exact ih hσ hv
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.mem_union, not_or] at hv ⊢
      exact ⟨ihp hσ hv.1, ihf hσ hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.mem_union, not_or] at hv ⊢
      exact ⟨⟨ihp hσ hv.1.1, ihc hσ hv.1.2⟩, ihf hσ hv.2⟩
  | box v ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      exact ih hσ hv
  | ifThenElse t a b iha ihb =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.mem_union,
        not_or] at hv ⊢
      exact ⟨⟨hv.1.1, iha hσ hv.1.2⟩, ihb hσ hv.2⟩
  | tuple vs ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Ty.symbolicIds (vs.map (BC.Ty.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ih w hw hσ (fun hs => hv ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | adt T αs vs ih =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Ty.symbolicIds (vs.map (BC.Ty.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ih w hw hσ (fun hs => hv ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | cons T n ts vs iht ihv =>
      simp only [BC.Ty.subst, BC.Ty.symbolicIds] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Ty.symbolicIds (vs.map (BC.Ty.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ihv w hw hσ (fun hs => hv ((mem_foldl_union BC.Ty.symbolicIds vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | fnPtr n C τs τ ihs ih =>
      have hσ' : ∀ a, s ∉ (σ.shift.applyTy a).symbolicIds := fun a => by
        simpa only [BC.RenSubst.shift, BC.RenSubst.applyTy, BC.Ty.symbolicIds_shiftLft] using hσ a
      simp only [BC.Ty.subst, BC.Ty.symbolicIds, Finset.mem_union, not_or] at hv ⊢
      refine ⟨?_, ih hσ' hv.2⟩
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Ty.symbolicIds (τs.map (BC.Ty.subst σ.shift)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ihs w hw hσ' (fun hs => hv.1 ((mem_foldl_union BC.Ty.symbolicIds τs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs

theorem env_subst_avoids {σ : BC.RenSubst} {s : SymbolicId} {Ω : BC.Env}
    (hσ : ∀ a, s ∉ (σ.applyTy a).symbolicIds) (hΩ : s ∉ Ω.symbolicIds) :
    s ∉ (substEnv σ Ω).symbolicIds := by
  intro hs
  obtain hs | ⟨p, hp, hs⟩ :=
    (mem_foldl_union (fun p : String × BC.Ty => p.2.symbolicIds)
      (substEnv σ Ω).bindings ∅ s).mp hs
  · exact Finset.notMem_empty s hs
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact value_subst_avoids hσ q.2 (fun hs => hΩ
      ((mem_foldl_union (fun p : String × BC.Ty => p.2.symbolicIds) Ω.bindings ∅ s).mpr
        (.inr ⟨q, hq, hs⟩))) hs



/-- Extend the current physical namespace while retaining the fixed caller
    agreement. Checking names pull back outside imported physical identities;
    no claim is made about all hidden runtime support. -/
theorem prepared_runtime_permutation
    (E : Env) {ν₀ ν ρ : SymbolicId → SymbolicId} {imported protectedSymbols K : Finset SymbolicId}
    (hν : Function.Injective ν)
    (hagree : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hρ : PreparedCheckingMap (imported.image ν₀) K ρ) :
    ∃ η : Equiv.Perm SymbolicId,
      E.toBCWithSymbolicIds η = E.toBCWithSymbolicIds ν ∧
      NamespaceAgrees (imported ∪ protectedSymbols) ν₀ η ∧
      ∀ s, η.symm (ρ s) ∉ imported := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (E.symbolicIds ∪ (imported ∪ protectedSymbols))
  have hfix : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ η :=
    fun s hs => (hη s (Finset.mem_union_right E.symbolicIds hs)).trans (hagree s hs)
  refine ⟨η, E.toBCWithSymbolicIds_congr_of_symbolicIds
    (fun s hs => hη s (Finset.mem_union_left _ hs)), hfix, ?_⟩
  intro s hs
  have he := hfix (η.symm (ρ s)) (Finset.mem_union_left protectedSymbols hs)
  rw [η.apply_symm_apply] at he
  exact hρ.2.2 s (Finset.mem_image.mpr ⟨η.symm (ρ s), hs, he.symm⟩)

end BorrowCheck.LLBCA.Call
