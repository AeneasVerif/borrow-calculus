module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.BC.Proofs.ExtRenameSymbols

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

/-- Renaming symbols keeps the lifetimes of a BC environment. -/
theorem env_allLifetimes_substSymbols (ρ : SymbolId → SymbolId) (Ω : BC.Env) :
    (Ω.substSymbols ρ).allLifetimes = Ω.allLifetimes := by
  unfold BC.Env.allLifetimes BC.Env.substSymbols
  simp only
  generalize (∅ : Finset Lifetime) = acc
  induction Ω.bindings generalizing acc with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons, BC.Value.allLifetimes_substSymbols]
      exact ih _

/-- The extended environment subtyping renamed by `ρ` (the extended counterpart of
    `envSubtype_renameSymbols`). -/
theorem extEnvSubtype_renameSymbols
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx} {Ω Ω' : BC.Env}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) (hX : Γ.exists ∩ Γ.consumed = ∅)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.ExtEnvSubtype D Δ Γ Ω Ω') :
    BC.ExtEnvSubtype D Δ Γ (Ω.substSymbols ρ) (Ω'.substSymbols ρ) := by
  obtain ⟨Γs, hs, hl₁, hl₂, hall⟩ := h
  refine ⟨Γs, hs, by simpa only [BC.Env.substSymbols, List.length_map] using hl₁,
    by simpa only [BC.Env.substSymbols, List.length_map] using hl₂, fun i hi => ?_⟩
  obtain ⟨x, τ, τ', h₁, h₂, hsub⟩ := hall i hi
  refine ⟨x, τ.substSymbols ρ, τ'.substSymbols ρ, ?_, ?_, ?_⟩
  · simp only [BC.Env.substSymbols, List.getElem?_map, h₁, Option.map_some]
  · simp only [BC.Env.substSymbols, List.getElem?_map, h₂, Option.map_some]
  · have hwτ := hw (x, τ) (List.mem_of_getElem? h₁)
    exact BC.ExtSubtype.substSymbolsRec hD ρ hsub hwτ.2 hwτ.1
      (BC.ExtLftCtx.disj_split hX hs i hi)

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
        (hc.substSymbolsRec hva.toL hw'.toL hva.1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbols ρ) ?_ hΓ
      · simpa only [BC.Value.substSymbols] using hg.substSymbols ρ
      · exact (allValidLifetimes_substSymbols ρ _ _).mpr hl
      · simpa only [BC.Value.substSymbols] using hwrite.substSymbols ρ
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseFalse (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbols ρ)
        (hc.substSymbolsRec hva.toL hw'.toL hva.1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbols ρ) ?_ hΓ
      · simpa only [BC.Value.substSymbols] using hg.substSymbols ρ
      · exact (allValidLifetimes_substSymbols ρ _ _).mpr hl
      · simpa only [BC.Value.substSymbols] using hwrite.substSymbols ρ
  | subtype hΓ hs hv =>
      exact .subtype hΓ (envSubtype_renameSymbols ρ hD hw hs)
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
        (he.substSymbolsRec hD (fun p hp => (hw p hp).toL) (fun p hp => (hw p hp).1) ρ)
        (hf.substSymbols ρ) hΓ
  | subtypeExists hΑ hΑf hcons hΒ hC hΓ₁ hsub hΓ'' hval hΓ' =>
      refine .subtypeExists hΑ hΑf hcons (by rw [env_allLifetimes_substSymbols]; exact hΒ) hC hΓ₁
        (extEnvSubtype_renameSymbols ρ hD ?_ hw hsub) hΓ'' (env_allValid_substSymbols ρ hval) hΓ'
      subst hΓ₁
      exact Finset.inter_empty _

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
    envSubtype_prepare hD hp hw hrefl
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



/-- Range avoidance supplies the FreshSymbolic premise which raw callee
    substitution lacks. The CALL auxiliary operates after checking renaming;
    lifetime-only SubstFresh is not a symbol-freshness premise. -/
theorem callee_directReorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbols)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbols θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbols θ)) := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hwθ : ∀ p ∈ (Ω.substSymbols θ).bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hwΩ q hq).substSymbols θ
  have htypes : ∀ a ∈ f_d.tyVarCtx.names, (σ.applyTy a).WellFormed D Δ := by
    intro a ha
    change a ∈ f_d.typeVars at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hZ : ∀ a, (σ.ty a).allLifetimes ⊆ BC.Values.allLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Value.allLifetimes] at hx
  cases h with
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      have hnewθ : θ s ∉ (Ω.substSymbols θ).symbols := by
        rw [BC.Env.symbols_substSymbols]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      refine .freshSymbolic (p := p) (π := π) (τ_lit := l)
        (env_subst_avoids (havoid s) hnewθ) ?_ ?_ rfl
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa,
          LftCtx.ofBC_toLftCtx] using envAccess_subst_lift hm (ha.substSymbols θ)
      · simpa only [BC.Value.substSymbols, BC.Value.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbols θ)
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      have hcθ := hc.substSymbolsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbols θ
      have hl'θ := (allValidLifetimes_substSymbols θ _ _).mpr hl'
      refine .addIfThenElseTrue (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbols θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa,
          LftCtx.ofBC_toLftCtx] using envAccess_subst_lift hm (hg.substSymbols θ)
      · simpa only [BC.Value.substSymbols, BC.Value.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbols θ)
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      have hcθ := hc.substSymbolsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Value.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbols θ
      have hl'θ := (allValidLifetimes_substSymbols θ _ _).mpr hl'
      refine .addIfThenElseFalse (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbols θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa,
          LftCtx.ofBC_toLftCtx] using envAccess_subst_lift hm (hg.substSymbols θ)
      · simpa only [BC.Value.substSymbols, BC.Value.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbols θ)
  | subtype hΓ hs hv =>
      subst Ξ'
      exact callee_reorg_subtype hD hσlft hσty hfallback hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hw hl hf hcl hwθ
        (envSubtype_renameSymbols θ hD hwΩ hs)
        (env_allValid_substSymbols θ hv)
  | equiv hle hge hΩ =>
      subst Ω'
      exact callee_reorg_equiv hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hle hge
  | freshLifetime hn hΓ hΩ =>
      subst Ξ'; subst Ω'
      exact callee_reorg_fresh hσlft hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hn
  | addConstraint ha hb hΓ hΩ =>
      subst Ξ'; subst Ω'
      exact callee_reorg_addConstraint (Γ := .ofBC Γ) ha hb
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rw [env_substSymbols_substLifetimes]
      exact callee_reorg_collapseLifetimes hσlft hσty hfallback hfresh hsig hm he hn hf
  | substLifetimes hi hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rw [env_substSymbols_substLifetimes]
      exact callee_reorg_substLifetimes hσlft hσty hfallback hfresh hsig hi hf
  | endLifetimes hg he hfinish hΓ =>
      subst Ξ'
      exact callee_reorg_end hD hσlft hσty hfallback hfresh hsig hw hl heargs hf
        hcl _ hZ hwθ hg
        (he.substSymbolsRec hD (fun p hp => (hwΩ p hp).toL) (fun p hp => (hwΩ p hp).1) θ)
        (hfinish.substSymbols θ)
  | subtypeExists =>
      -- TODO(exadt-w3): BC Reorg-Subtype-Exists transported into the callee context (as
      -- `callee_reorg_subtype` for Reorg-Subtype): the extended environment subtyping in
      -- `⟨Ξ ∪ C, Α ∪ Β, ∅⟩` instantiated by `σ` into `liftContext Γ (Ξ ∪ C) σ`, with `σ(Α)`,
      -- `σ(Β)` fresh for the caller (off-signature lifetimes, `SubstFresh`), and the result
      -- context `liftContext Γ Γ'' σ`. Missing: extended subtyping/forgettability under the
      -- callee instantiation, i.e. (a) a non-injective lifetime morphism `σ.applyLft`
      -- (signature lifetimes, frozen in `Ξ`, collapse onto caller lifetimes; only permutations
      -- are covered, `ExtSubtype.substLifetimes`) — the extended counterpart of
      -- `Subtype.substDeclCS` (BC/Proofs/Substitution.lean), including `kill` and the
      -- exists/consumed sets; (b) the lift `σ(Ξ) ⊆ liftContext Γ Ξ σ` (`ExtSubtype.mono_gen_rp`);
      -- (c) the type-variable substitution in the lifted context (`ExtSubtype.refl`/ExtForgettable
      -- at `σ(a)`, from the caller's forgettability).
      sorry
/-- Compatibility name for prepared direct checking transport. -/
alias callee_directReorg_checking := callee_directReorg

/-- Transport the prepared source closure, deriving intermediate signature
    and value premises from preservation rather than assuming them. -/
theorem callee_reorg_preserving_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbols)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbols θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbols θ)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.Reorg D Δ (liftContext Γ s.1 σ.applyLft) (substEnv σ (s.2.substSymbols θ))
        (liftContext Γ t.1 σ.applyLft) (substEnv σ (t.2.substSymbols θ)) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl => intro hs hw; exact ⟨.refl, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀
        obtain ⟨hr, hs', hw'⟩ := ih hs hw₀
        refine ⟨hr.tail (callee_directReorg hD hσlft hσty hfallback hfresh
          hs' hw hl heargs hf hθ havoid hw' hstep), ?_,
          directReorg_wellFormed_full hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h hsig hwΩ

theorem callee_reorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbols)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbols θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbols θ)) :=
  (callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hsig hw hl heargs hf
    hθ havoid hwΩ h).1

/-- Compatibility name used by prepared statement transport. -/
alias callee_reorg_checking := callee_reorg

/-- Both checking derivations and their prepared endpoint, without a runtime
    map or frame claim. Caller-image avoidance is derived from original support. -/
theorem callee_prepared_reorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    {ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d (.ofBC Γ) αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hν : Function.Injective ν)
    (himport : sourceCallerSymbols f_d σ saved ⊆ imported)
    (hp : PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolId → SymbolId,
      PreparedCheckingMap (imported.image ν) (Ω.symbols ∪ protectedSymbols.image ν) ρ ∧
      BC.Reorg D f_d.tyVarCtx Ξ (Ω.substSymbols ρ) Ξ' (Ω'.substSymbols ρ) ∧
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (liftContext Γ Ξ' σ.applyLft)
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) ∧
      Ω.substSymbols ρ = Ω ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν)
        (Ω'.substSymbols ρ) := by
  obtain ⟨ρ, hρ, hr, hfix, hfr, hw', hp'⟩ := reorg_prepare hD hp hwΩ h
  have himages : ∀ a, (σ.applyTy a).symbols ⊆ imported := by
    intro a s hs
    by_cases ha : a ∈ f_d.typeVars
    · apply himport
      apply Finset.mem_union_right
      exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
        (.inr ⟨a, ha, hs⟩)
    · simp only [hfallback a ha, BC.Value.symbols, Finset.notMem_empty] at hs
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν imported
  have hηimages : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν :=
    fun a => BC.Value.substSymbols_congr _ (fun s hs => hη s (himages a hs))
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ.1
  have havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbols := by
    intro s a hs
    have hmem := himages a hs
    have he : ν (θ s) = ρ s := by
      rw [← hη _ hmem]
      exact η.apply_symm_apply (ρ s)
    exact hρ.2.2 s (he ▸ Finset.mem_image.mpr ⟨θ s, hmem, rfl⟩)
  have hraw := callee_reorg_checking hD hσlft hσty hfallback hfresh hsig hw hl heargs hf
    hθ havoid hwΩ h
  have hwraw : ∀ p ∈ (substEnv σ (Ω.substSymbols θ)).bindings,
      p.2.WellFormedV D Δ.toBC := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact callee_wellFormedV_subst hD hnd hlenτ.symm hσty (fun τ hτ => (hw τ hτ).toV)
      ((hwΩ r hr).substSymbols θ)
  have hinst := (reorg_renameSymbols η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hηimages (E.substSymbols ρ)
  rw [hconj Ω, hconj Ω'] at hinst
  refine ⟨ρ, hρ, hr, hinst, hfix, ?_, hw', hp'⟩
  intro α ha
  rw [hfr]
  exact hsig α ha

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
