module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.HR.ReorgLCv

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem forall₂_wellFormedV {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {R : (String × BC.Value) → (String × BC.Value) → Prop}
    {xs ys : List (String × BC.Value)}
    (hmap : ∀ p q, R p q → p.2.WellFormedV D Δ → q.2.LCv [])
    (h : List.Forall₂ R xs ys) :
    (∀ p ∈ xs, p.2.WellFormedV D Δ) → ∀ q ∈ ys, q.2.LCv [] := by
  induction h with
  | nil => intro hw q hq; simp at hq
  | @cons p q xs ys hp ht ih =>
      intro hw r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hmap p r hp (hw p (List.mem_cons_self ..))
      · exact ih (fun s hs => hw s (List.mem_cons_of_mem _ hs)) r hr

/-- Direct reorganization keeps the bindings closed outside the layout
    annotations. -/
private theorem directReorg_lcv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.LCv [] := by
  cases h with
  | freshSymbolic hf ha hwrite hΓ =>
      exact fun q hq => (envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.symbolic rfl (.refl rfl)) trivial q hq).1
  | addIfThenElseTrue hg ha hc hl hv hwrite hΓ =>
      exact fun q hq => (envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.ifThenElse rfl (.refl rfl) hc.symm)
        ⟨(envAccess_wellFormed hw ha).1, hl.toLCv⟩ q hq).1
  | addIfThenElseFalse hg ha hc hl hv hwrite hΓ =>
      exact fun q hq => (envWrite_wellFormed hD hwrite (envAccess_read ha) hw
        (.ifThenElse rfl hc.symm (.refl rfl))
        ⟨hl.toLCv, (envAccess_wellFormed hw ha).1⟩ q hq).1
  | subtype hΓ hs hv => exact fun q hq => (hv q hq).toLCv
  | equiv hle hge hΩ => subst Ω'; exact fun q hq => (hw q hq).1
  | freshLifetime hf hΓ hΩ => subst Ω'; exact fun q hq => (hw q hq).1
  | addConstraint ha hb hΓ hΩ => subst Ω'; exact fun q hq => (hw q hq).1
  | collapseLifetimes hm he hn hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.LCv_substLifetimes _ (hw p hp).1
  | substLifetimes hinj hfixed hΓ hΩ =>
      subst Ω'
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.LCv_substLifetimes _ (hw p hp).1
  | endLifetimes hgroup he hfinish hΓ =>
      exact forall₂_wellFormedV (fun _ _ hs hw => hs.2.LCv hw.1) hfinish hw

/-- Direct reorganization preserves well-formedness outside the layout
    annotations. -/
theorem directReorg_wellFormed_full {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} (hD : D.WellFormed)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) :
    ∀ q ∈ Ω'.bindings, q.2.WellFormedV D Δ := fun q hq =>
  ⟨directReorg_lcv hD h hw q hq, directReorg_wellFormed hD h (fun p hp => (hw p hp).2) q hq⟩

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

theorem directReorg_renameSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolId → SymbolId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω') :
    BC.DirectReorg D Δ Ξ (Ω.substSymbols ρ) Ξ' (Ω'.substSymbols ρ) := by
  cases h with
  | @freshSymbolic s p π l hf ha hwrite hΓ =>
      refine .freshSymbolic (s := ρ s) (p := p) (π := π) (τ_lit := l) ?_ ?_ ?_ hΓ
      · rw [BC.Env.symbols_substSymbols]
        intro hs
        obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hs
        exact hf (hρ he ▸ hs)
      · simpa only [BC.Value.substSymbols] using ha.substSymbols ρ
      · simpa only [BC.Value.substSymbols] using hwrite.substSymbols ρ
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseTrue (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbols ρ)
        (hc.substSymbolsRec hva.2 hw'.toL hva.1 (BC.Value.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbols ρ) ?_ hΓ
      · simpa only [BC.Value.substSymbols] using hg.substSymbols ρ
      · exact (allValidLifetimes_substSymbols ρ _ _).mpr hl
      · simpa only [BC.Value.substSymbols] using hwrite.substSymbols ρ
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseFalse (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbols ρ)
        (hc.substSymbolsRec hva.2 hw'.toL hva.1 (BC.Value.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbols ρ) ?_ hΓ
      · simpa only [BC.Value.substSymbols] using hg.substSymbols ρ
      · exact (allValidLifetimes_substSymbols ρ _ _).mpr hl
      · simpa only [BC.Value.substSymbols] using hwrite.substSymbols ρ
  | subtype hΓ hs hv =>
      exact .subtype hΓ (envSubtype_renameSymbols ρ hD hw (fun p hp => (hv p hp).toLCv) hs)
        (env_allValid_substSymbols ρ hv)
  | equiv hle hge hΩ => exact .equiv hle hge (congrArg (BC.Env.substSymbols ρ) hΩ)
  | freshLifetime hn hΓ hΩ =>
      exact .freshLifetime hn hΓ (congrArg (BC.Env.substSymbols ρ) hΩ)
  | addConstraint ha hb hΓ hΩ =>
      exact .addConstraint ha hb hΓ (congrArg (BC.Env.substSymbols ρ) hΩ)
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      refine .collapseLifetimes hm he hn hf hΓ ?_
      rw [hΩ, env_substSymbols_substLifetimes]
  | substLifetimes hi hf hΓ hΩ =>
      refine .substLifetimes hi hf hΓ ?_
      rw [← hΩ, env_substSymbols_substLifetimes]
  | endLifetimes hg he hf hΓ =>
      exact .endLifetimes hg
        (he.substSymbolsRec hD (fun p hp => (hw p hp).2) (fun p hp => (hw p hp).1) ρ)
        (hf.substSymbols ρ) hΓ

theorem reorg_renameSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolId → SymbolId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ Ξ (Ω.substSymbols ρ) Ξ' (Ω'.substSymbols ρ) ∧
      Ξ'.frozen = Ξ.frozen ∧ (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D Δ) →
      BC.Reorg D Δ s.1 (s.2.substSymbols ρ) t.1 (t.2.substSymbols ρ) ∧
        t.1.frozen = s.1.frozen ∧ (∀ p ∈ t.2.bindings, p.2.WellFormedV D Δ) := by
    intro s t hr
    induction hr with
    | refl => intro hw; exact ⟨.refl, rfl, hw⟩
    | @tail t u hpre hstep ih =>
        intro hw
        obtain ⟨hr, hf, hw'⟩ := ih hw
        exact ⟨hr.tail (directReorg_renameSymbols hρ hD hw' hstep),
          (directReorg_frozen_eq hstep).trans hf, directReorg_wellFormed_full hD hstep hw'⟩
  exact key h hw

theorem reorg_prepare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {F K : Finset SymbolId} (hD : D.WellFormed)
    (hp : PreparedSourceNamespace F K Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap F (Ω.symbols ∪ K) ρ ∧
      BC.Reorg D Δ Ξ (Ω.substSymbols ρ) Ξ' (Ω'.substSymbols ρ) ∧
      Ω.substSymbols ρ = Ω ∧ Ξ'.frozen = Ξ.frozen ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      PreparedSourceNamespace F K (Ω'.substSymbols ρ) := by
  have hrefl : BC.EnvSubtype D Δ Ξ Ω Ω := by
    apply List.forall₂_same.mpr
    intro p hp
    exact ⟨rfl, BC.Subtype.refl' p.2⟩
  obtain ⟨ρ, hρ, hr, hfix, hprepared⟩ :=
    envSubtype_prepare hD hp hw (fun p hp => (hw p hp).1) hrefl
  obtain ⟨hrenamed, hfrozen, hw'⟩ := reorg_renameSymbols hρ.1 hD hw h
  refine ⟨ρ, hρ, hrenamed, hfix, hfrozen, hw', ?_⟩
  apply Finset.disjoint_left.mpr
  intro s hs hf
  obtain hs | hs := Finset.mem_union.mp hs
  · rw [BC.Env.symbols_substSymbols] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact hρ.2.2 t hf
  · exact Finset.disjoint_left.mp hp (Finset.mem_union_right Ω.symbols hs) hf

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
