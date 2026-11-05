module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.HR.ReorgLCv

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Direct reorganization preserves well-formedness. -/
theorem directReorg_wellFormed_full {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ :=
  directReorg_wellFormed hD h hw

theorem value_substSymbols_substLifetimes (ρ : SymbolId → SymbolId)
    (σ : Lifetime → Lifetime) (v : BC.Value) :
    (v.substLifetimes σ).substSymbols ρ = (v.substSymbols ρ).substLifetimes σ := by
  apply BC.Value.rec
    (motive_1 := fun v =>
      (v.substLifetimes σ).substSymbols ρ = (v.substSymbols ρ).substLifetimes σ)
    (motive_2 := fun vs =>
      (vs.map (BC.Value.substLifetimes σ)).map (BC.Value.substSymbols ρ) =
        (vs.map (BC.Value.substSymbols ρ)).map (BC.Value.substLifetimes σ))
    (t := v)
  case lit => intro l; simp only [BC.Value.substLifetimes, BC.Value.substSymbols]
  case var => intro a; simp only [BC.Value.substLifetimes, BC.Value.substSymbols]
  case tuple =>
    intro vs ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case fnPtr =>
    intro n C τs τ ihs ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihs, ih]
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihc]
  case shrBorrow =>
    intro α v ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case mutLoan =>
    intro α v ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case shrLoan =>
    intro α v ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihf]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihp, ihc, ihf]
  case box =>
    intro v ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case adt =>
    intro T αs vs ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ih]
  case cons =>
    intro T n ts vs iht ihv
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, ihv]
  case bot =>
    intro v ih
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols]
  case symbolic =>
    intro s l
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols]
  case ifThenElse =>
    intro s a b iha ihb
    simp only [BC.Value.substLifetimes, BC.Value.substSymbols, iha, ihb]
  case nil => rfl
  case cons =>
    intro v vs ih ihs
    simp only [List.map_cons, ih, ihs]

theorem env_substSymbols_substLifetimes (ρ : SymbolId → SymbolId)
    (σ : Lifetime → Lifetime) (Ω : BC.Env) :
    (Ω.substLifetimes σ).substSymbols ρ = (Ω.substSymbols ρ).substLifetimes σ := by
  simp only [BC.Env.substLifetimes, BC.Env.substSymbols, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (value_substSymbols_substLifetimes ρ σ p.2)

theorem env_allValid_substSymbols {Ξ : BC.LftCtx} {Ω : BC.Env}
    (ρ : SymbolId → SymbolId) (h : BC.Env.AllValidLifetimes Ξ Ω) :
    BC.Env.AllValidLifetimes Ξ (Ω.substSymbols ρ) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (allValidLifetimes_substSymbols ρ Ξ q.2).mpr (h q hq)

theorem value_subst_avoids {σ : BC.Subst} {s : SymbolId}
    (hσ : ∀ a, s ∉ (σ.applyTy a).symbols) (v : BC.Value)
    (hv : s ∉ v.symbols) : s ∉ (v.subst σ).symbols := by
  induction v using BC.Value.induct generalizing σ with
  | lit => simp only [BC.Value.subst, BC.Value.symbols, Finset.notMem_empty, not_false_eq_true]
  | var a => simpa only [BC.Value.subst, BC.Subst.applyTy] using hσ a
  | bot => simp only [BC.Value.subst, BC.Value.symbols, Finset.notMem_empty, not_false_eq_true]
  | symbolic => simpa only [BC.Value.subst] using hv
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.subst, BC.Value.symbols, Finset.mem_union, not_or] at hv ⊢
      exact ⟨ihp hσ hv.1, ihc hσ hv.2⟩
  | shrBorrow α v ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      exact ih hσ hv
  | mutLoan α v ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      exact ih hσ hv
  | shrLoan α v ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      exact ih hσ hv
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.subst, BC.Value.symbols, Finset.mem_union, not_or] at hv ⊢
      exact ⟨ihp hσ hv.1, ihf hσ hv.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.subst, BC.Value.symbols, Finset.mem_union, not_or] at hv ⊢
      exact ⟨⟨ihp hσ hv.1.1, ihc hσ hv.1.2⟩, ihf hσ hv.2⟩
  | box v ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      exact ih hσ hv
  | ifThenElse t a b iha ihb =>
      simp only [BC.Value.subst, BC.Value.symbols, Finset.mem_union,
        not_or] at hv ⊢
      exact ⟨⟨hv.1.1, iha hσ hv.1.2⟩, ihb hσ hv.2⟩
  | tuple vs ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Value.symbols (vs.map (BC.Value.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ih w hw hσ (fun hs => hv ((mem_foldl_union BC.Value.symbols vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | adt T αs vs ih =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Value.symbols (vs.map (BC.Value.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ih w hw hσ (fun hs => hv ((mem_foldl_union BC.Value.symbols vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | cons T n ts vs iht ihv =>
      simp only [BC.Value.subst, BC.Value.symbols] at hv ⊢
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Value.symbols (vs.map (BC.Value.subst σ)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ihv w hw hσ (fun hs => hv ((mem_foldl_union BC.Value.symbols vs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs
  | fnPtr n C τs τ ihs ih =>
      have hσ' : ∀ a, s ∉ (σ.shift.applyTy a).symbols := fun a => by
        simpa only [BC.Subst.shift, BC.Subst.applyTy, BC.Value.symbols_shiftLft] using hσ a
      simp only [BC.Value.subst, BC.Value.symbols, Finset.mem_union, not_or] at hv ⊢
      refine ⟨?_, ih hσ' hv.2⟩
      intro hs
      obtain hs | ⟨v, hv', hs⟩ :=
        (mem_foldl_union BC.Value.symbols (τs.map (BC.Value.subst σ.shift)) ∅ s).mp hs
      · exact Finset.notMem_empty s hs
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
        exact ihs w hw hσ' (fun hs => hv.1 ((mem_foldl_union BC.Value.symbols τs ∅ s).mpr
          (.inr ⟨w, hw, hs⟩))) hs

theorem env_subst_avoids {σ : BC.Subst} {s : SymbolId} {Ω : BC.Env}
    (hσ : ∀ a, s ∉ (σ.applyTy a).symbols) (hΩ : s ∉ Ω.symbols) :
    s ∉ (substEnv σ Ω).symbols := by
  intro hs
  obtain hs | ⟨p, hp, hs⟩ :=
    (mem_foldl_union (fun p : String × BC.Value => p.2.symbols)
      (substEnv σ Ω).bindings ∅ s).mp hs
  · exact Finset.notMem_empty s hs
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact value_subst_avoids hσ q.2 (fun hs => hΩ
      ((mem_foldl_union (fun p : String × BC.Value => p.2.symbols) Ω.bindings ∅ s).mpr
        (.inr ⟨q, hq, hs⟩))) hs



/-- Extend the current physical namespace while retaining the fixed caller
    agreement. Checking names pull back outside imported physical identities;
    no claim is made about all hidden runtime support. -/
theorem prepared_runtime_permutation
    (E : Env) {ν₀ ν ρ : SymbolId → SymbolId} {imported protectedSymbols K : Finset SymbolId}
    (hν : Function.Injective ν)
    (hagree : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν)
    (hρ : PreparedCheckingMap (imported.image ν₀) K ρ) :
    ∃ η : Equiv.Perm SymbolId,
      E.toBCWithSymbols η = E.toBCWithSymbols ν ∧
      NamespaceAgrees (imported ∪ protectedSymbols) ν₀ η ∧
      ∀ s, η.symm (ρ s) ∉ imported := by
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν (E.symbols ∪ (imported ∪ protectedSymbols))
  have hfix : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ η :=
    fun s hs => (hη s (Finset.mem_union_right E.symbols hs)).trans (hagree s hs)
  refine ⟨η, E.toBCWithSymbols_congr_of_symbols
    (fun s hs => hη s (Finset.mem_union_left _ hs)), hfix, ?_⟩
  intro s hs
  have he := hfix (η.symm (ρ s)) (Finset.mem_union_left protectedSymbols hs)
  rw [η.apply_symm_apply] at he
  exact hρ.2.2 s (Finset.mem_image.mpr ⟨η.symm (ρ s), hs, he.symm⟩)

end BorrowCheck.LLBCA.Call
