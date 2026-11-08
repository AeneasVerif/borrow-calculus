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

theorem directReorg_renameSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolicId → SymbolicId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.DirectReorg D Δ Ξ Ω Ξ' Ω') :
    BC.DirectReorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' (Ω'.substSymbolicIds ρ) := by
  cases h with
  | @freshSymbolic s p π l hf ha hwrite hΓ =>
      refine .freshSymbolic (s := ρ s) (p := p) (π := π) (τ_lit := l) ?_ ?_ ?_ hΓ
      · rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hs
        exact hf (hρ he ▸ hs)
      · simpa only [BC.Ty.substSymbolicIds] using ha.substSymbolicIds ρ
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseTrue (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbolicIds ρ)
        (hc.substSymbolicIdsRec hva.toL hw'.toL hva.1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbolicIds ρ) ?_ hΓ
      · simpa only [BC.Ty.substSymbolicIds] using hg.substSymbolicIds ρ
      · exact (allValidLifetimes_substSymbolicIds ρ _ _).mpr hl
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl hw' hwrite hΓ =>
      have hva := envAccess_wellFormed hw ha
      refine .addIfThenElseFalse (s := ρ s) (p := p) (π := π) ?_ (ha.substSymbolicIds ρ)
        (hc.substSymbolicIdsRec hva.toL hw'.toL hva.1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) ρ) ?_ (hw'.substSymbolicIds ρ) ?_ hΓ
      · simpa only [BC.Ty.substSymbolicIds] using hg.substSymbolicIds ρ
      · exact (allValidLifetimes_substSymbolicIds ρ _ _).mpr hl
      · simpa only [BC.Ty.substSymbolicIds] using hwrite.substSymbolicIds ρ
  | subtype hΓ hs hv =>
      exact .subtype hΓ (envSubtype_renameSymbolicIds ρ hD hw hs)
        (env_allValid_substSymbolicIds ρ hv)
  | equiv hle hge hΩ => exact .equiv hle hge (congrArg (BC.Env.substSymbolicIds ρ) hΩ)
  | freshLifetime hn hΓ hΩ =>
      exact .freshLifetime hn hΓ (congrArg (BC.Env.substSymbolicIds ρ) hΩ)
  | addConstraint ha hb hΓ hΩ =>
      exact .addConstraint ha hb hΓ (congrArg (BC.Env.substSymbolicIds ρ) hΩ)
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      refine .collapseLifetimes hm he hn hf hΓ ?_
      rw [hΩ, env_substSymbolicIds_substLifetimes]
  | substLifetimes hi hf hΓ hΩ =>
      refine .substLifetimes hi hf hΓ ?_
      rw [← hΩ, env_substSymbolicIds_substLifetimes]
  | endLifetimes hg he hf hΓ =>
      exact .endLifetimes hg
        (he.substSymbolicIdsRec hD (fun p hp => (hw p hp).toL) (fun p hp => (hw p hp).1) ρ)
        (hf.substSymbolicIds ρ) hΓ

theorem reorg_renameSymbolicIds
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {ρ : SymbolicId → SymbolicId} (hρ : Function.Injective ρ) (hD : D.WellFormed)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' (Ω'.substSymbolicIds ρ) ∧
      Ξ'.frozen = Ξ.frozen ∧ (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D Δ) →
      BC.Reorg D Δ s.1 (s.2.substSymbolicIds ρ) t.1 (t.2.substSymbolicIds ρ) ∧
        t.1.frozen = s.1.frozen ∧ (∀ p ∈ t.2.bindings, p.2.WellFormedV D Δ) := by
    intro s t hr
    induction hr with
    | refl => intro hw; exact ⟨.refl, rfl, hw⟩
    | @tail t u hpre hstep ih =>
        intro hw
        obtain ⟨hr, hf, hw'⟩ := ih hw
        exact ⟨hr.tail (directReorg_renameSymbolicIds hρ hD hw' hstep),
          (directReorg_frozen_eq hstep).trans hf, directReorg_wellFormed_full hD hstep hw'⟩
  exact key h.toRTG hw

theorem reorg_prepare
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env}
    {F K : Finset SymbolicId} (hD : D.WellFormed)
    (hp : PreparedSourceNamespace F K Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ)
    (h : BC.Reorg D Δ Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap F (Ω.symbolicIds ∪ K) ρ ∧
      BC.Reorg D Δ Ξ (Ω.substSymbolicIds ρ) Ξ' (Ω'.substSymbolicIds ρ) ∧
      Ω.substSymbolicIds ρ = Ω ∧ Ξ'.frozen = Ξ.frozen ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ) ∧
      PreparedSourceNamespace F K (Ω'.substSymbolicIds ρ) := by
  have hrefl : BC.Env.Subtype D Δ Ξ Ω Ω := by
    apply BC.Env.Subtype.iff_forall₂.mpr
    apply List.forall₂_same.mpr
    intro p hp
    exact ⟨rfl, BC.Subtype.refl' p.2⟩
  obtain ⟨ρ, hρ, hr, hfix, hprepared⟩ :=
    envSubtype_prepare hD hp hw hrefl
  obtain ⟨hrenamed, hfrozen, hw'⟩ := reorg_renameSymbolicIds hρ.1 hD hw h
  refine ⟨ρ, hρ, hrenamed, hfix, hfrozen, hw', ?_⟩
  apply Finset.disjoint_left.mpr
  intro s hs hf
  obtain hs | hs := Finset.mem_union.mp hs
  · rw [BC.Env.symbolicIds_substSymbolicIds] at hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact hρ.2.2 t hf
  · exact Finset.disjoint_left.mp hp (Finset.mem_union_right Ω.symbolicIds hs) hf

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



/-- Range avoidance supplies the FreshSymbolic premise which raw callee
    substitution lacks. The CALL auxiliary operates after checking renaming;
    lifetime-only SubstFresh is not a symbol-freshness premise. -/
theorem callee_directReorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.DirectReorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.DirectReorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbolicIds θ)) := by
  have hm := liftContext_source_morphism hσlft hfresh
    (fun α ha => Ξ.frozenLive (hsig α ha))
  have hwθ : ∀ p ∈ (Ω.substSymbolicIds θ).bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hwΩ q hq).substSymbolicIds θ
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
  have hZ : ∀ a, (σ.ty a).fullLifetimes ⊆ BC.Tys.fullLifetimes τs := by
    intro a x hx
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (mem_foldl_union _ _ _ _).mpr (Or.inr ⟨_,
        List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)), hx⟩)
    · have : σ.ty a = .var a := hfallback a ha
      rw [this] at hx
      simp [BC.Ty.fullLifetimes] at hx
  cases h with
  | @freshSymbolic s p π l hnew ha hwrite hΓ =>
      subst Ξ'
      have hnewθ : θ s ∉ (Ω.substSymbolicIds θ).symbolicIds := by
        rw [BC.Env.symbolicIds_substSymbolicIds]
        intro hs
        obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
        exact hnew (hθ he ▸ ht)
      refine .freshSymbolic (p := p) (π := π) (τ_lit := l)
        (env_subst_avoids (havoid s) hnewθ) ?_ ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (ha.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | @addIfThenElseTrue s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      have hcθ := hc.substSymbolicIdsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbolicIds θ
      have hl'θ := (allValidLifetimes_substSymbolicIds θ _ _).mpr hl'
      refine .addIfThenElseTrue (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbolicIds θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | @addIfThenElseFalse s p p' π π' τ τ' hg ha hc hl' hw' hwrite hΓ =>
      subst Ξ'
      have hcθ := hc.substSymbolicIdsRec (envAccess_wellFormed hwΩ ha).toL hw'.toL
        (envAccess_wellFormed hwΩ ha).1.toLCv (BC.Ty.ClosedIn.toLCv hw'.closed) θ
      have hw'θ := hw'.substSymbolicIds θ
      have hl'θ := (allValidLifetimes_substSymbolicIds θ _ _).mpr hl'
      refine .addIfThenElseFalse (s := θ s) (p := p) (π := π)
        ?_ (envAccess_subst_lift hm (ha.substSymbolicIds θ))
        (compat_subst_of_closed hD hcl hw'θ.arityOk hcθ.symm).symm
        (callee_allValid_subst hσty hfallback hcl hl hl'θ)
        (value_subst_wellFormed hD σ htypes hw'θ) ?_ rfl
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbolicIds θ)
      · simpa only [BC.Ty.substSymbolicIds, BC.Ty.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbolicIds θ)
  | subtype hΓ hs hv =>
      subst Ξ'
      exact callee_reorg_subtype hD hσlft hσty hfallback hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hw hl hf hcl hwθ
        (envSubtype_renameSymbolicIds θ hD hwΩ hs)
        (env_allValid_substSymbolicIds θ hv)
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
      exact callee_reorg_addConstraint ha hb
  | collapseLifetimes hm he hn hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rw [env_substSymbolicIds_substLifetimes]
      exact callee_reorg_collapseLifetimes hσlft hσty hfallback hfresh hfull hsig hm he hn hf
  | substLifetimes hi hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rw [env_substSymbolicIds_substLifetimes]
      exact callee_reorg_substLifetimes hσlft hσty hfallback hfresh hfull hsig hi hf
  | endLifetimes hg he hfinish hΓ =>
      subst Ξ'
      exact callee_reorg_end hD hσlft hσty hfallback hfresh hsig hw hl heargs hf
        hcl _ hZ hwθ hg
        (he.substSymbolicIdsRec hD (fun p hp => (hwΩ p hp).toL) (fun p hp => (hwΩ p hp).1) θ)
        (hfinish.substSymbolicIds θ)
/-- Compatibility name for prepared direct checking transport. -/
alias callee_directReorg_checking := callee_directReorg

/-- Transport the prepared source closure, deriving intermediate signature
    and value premises from preservation rather than assuming them. -/
theorem callee_reorg_preserving_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbolicIds θ)) ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
  have key : ∀ {s t : BC.LftCtx × BC.Env},
      Relation.ReflTransGen (fun s t : BC.LftCtx × BC.Env =>
        BC.DirectReorg D f_d.tyVarCtx s.1 s.2 t.1 t.2) s t →
      (∀ α ∈ f_d.lifetimes, α ∈ s.1.frozen) →
      (∀ p ∈ s.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.Reorg D Δ (liftContext Γ s.1 σ.applyLft) (substEnv σ (s.2.substSymbolicIds θ))
        (liftContext Γ t.1 σ.applyLft) (substEnv σ (t.2.substSymbolicIds θ)) ∧
        (∀ α ∈ f_d.lifetimes, α ∈ t.1.frozen) ∧
        (∀ p ∈ t.2.bindings, p.2.WellFormedV D f_d.tyVarCtx) := by
    intro s t hr
    induction hr with
    | refl => intro hs hw; exact ⟨.refl, hs, hw⟩
    | @tail t u hpre hstep ih =>
        intro hs hw₀
        obtain ⟨hr, hs', hw'⟩ := ih hs hw₀
        refine ⟨hr.tail (callee_directReorg hD hσlft hσty hfallback hfresh hfull
          hs' hw hl heargs hf hθ havoid hw' hstep), ?_,
          directReorg_wellFormed_full hD hstep hw'⟩
        intro α ha
        rw [directReorg_frozen_eq hstep]
        exact hs' α ha
  exact key h.toRTG hsig hwΩ

theorem callee_reorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolicId → SymbolicId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hθ : Function.Injective θ)
    (havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbolicIds θ))
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ (Ω'.substSymbolicIds θ)) :=
  (callee_reorg_preserving_source hD hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hθ havoid hwΩ h).1

/-- Compatibility name used by prepared statement transport. -/
alias callee_reorg_checking := callee_reorg

/-- Both checking derivations and their prepared endpoint, without a runtime
    map or frame claim. Caller-image avoidance is derived from original support. -/
theorem callee_prepared_reorg
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.RenSubst} {αs : List Lifetime} {τs : List BC.Ty}
    {saved : Env} {Ω Ω' : BC.Env}
    {ν : SymbolicId → SymbolicId} {imported protectedSymbols : Finset SymbolicId}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ.applyLft f_d Γ αs τs saved) (hfull : SubstFreshFull σ f_d τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hl : ∀ τ ∈ τs, τ.ValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.varIsForget j = true →
      BC.Forgettable D Δ.toBC Γ ∅ false τ)
    (hν : Function.Injective ν)
    (himport : sourceCallerSymbolicIds f_d σ saved ⊆ imported)
    (hp : PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν) Ω)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    ∃ ρ : SymbolicId → SymbolicId,
      PreparedCheckingMap (imported.image ν) (Ω.symbolicIds ∪ protectedSymbols.image ν) ρ ∧
      BC.Reorg D f_d.tyVarCtx Ξ (Ω.substSymbolicIds ρ) Ξ' (Ω'.substSymbolicIds ρ) ∧
      BC.Reorg D Δ.toBC (liftContext Γ Ξ σ.applyLft)
        (instantiateEnvWithSymbolicIds ν σ (Ω.substSymbolicIds ρ))
        (liftContext Γ Ξ' σ.applyLft)
        (instantiateEnvWithSymbolicIds ν σ (Ω'.substSymbolicIds ρ)) ∧
      Ω.substSymbolicIds ρ = Ω ∧
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
      (∀ p ∈ Ω'.bindings, p.2.WellFormedV D f_d.tyVarCtx) ∧
      PreparedSourceNamespace (imported.image ν) (protectedSymbols.image ν)
        (Ω'.substSymbolicIds ρ) := by
  obtain ⟨ρ, hρ, hr, hfix, hfr, hw', hp'⟩ := reorg_prepare hD hp hwΩ h
  have himages : ∀ a, (σ.applyTy a).symbolicIds ⊆ imported := by
    intro a s hs
    by_cases ha : a ∈ f_d.typeVars
    · apply himport
      apply Finset.mem_union_right
      exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
        (.inr ⟨a, ha, hs⟩)
    · simp only [hfallback a ha, BC.Ty.symbolicIds, Finset.notMem_empty] at hs
  obtain ⟨η, hη⟩ := exists_namespace_permutation hν imported
  have hηimages : ∀ a, (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν :=
    fun a => BC.Ty.substSymbolicIds_congr _ (fun s hs => hη s (himages a hs))
  let θ : SymbolicId → SymbolicId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ.1
  have havoid : ∀ s a, θ s ∉ (σ.applyTy a).symbolicIds := by
    intro s a hs
    have hmem := himages a hs
    have he : ν (θ s) = ρ s := by
      rw [← hη _ hmem]
      exact η.apply_symm_apply (ρ s)
    exact hρ.2.2 s (he ▸ Finset.mem_image.mpr ⟨θ s, hmem, rfl⟩)
  have hraw := callee_reorg_checking hD hσlft hσty hfallback hfresh hfull hsig hw hl heargs hf
    hθ havoid hwΩ h
  have hwraw : ∀ p ∈ (substEnv σ (Ω.substSymbolicIds θ)).bindings,
      p.2.WellFormedV D Δ.toBC := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact callee_wellFormedV_subst hD hnd hlenτ.symm hσty (fun τ hτ => (hw τ hτ).toV)
      ((hwΩ r hr).substSymbolicIds θ)
  have hinst := (reorg_renameSymbolicIds η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbolicIds θ)).substSymbolicIds η =
        instantiateEnvWithSymbolicIds ν σ (E.substSymbolicIds ρ) := by
    rw [← BC.Env.substSymbolicIds_comp]
    exact instantiateEnvWithSymbolicIds_conjugate ν σ η hηimages (E.substSymbolicIds ρ)
  rw [hconj Ω, hconj Ω'] at hinst
  refine ⟨ρ, hρ, hr, hinst, hfix, ?_, hw', hp'⟩
  intro α ha
  rw [hfr]
  exact hsig α ha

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
