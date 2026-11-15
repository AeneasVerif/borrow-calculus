module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedOperands
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.HR.ReorgLCv
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Symbols
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtInstantiate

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
  | @subtypeExists Α Β C Γ₁ Γ'' hΑ hΑfrozen hend hcons hΒ hC hΓ₁ hsub hΓ'' hall hΓ =>
      have ht : Γ₁.Tidy := by
        subst hΓ₁
        refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x _ hc => ?_⟩
        · simp only [BC.ExtLftCtx.exists, Finset.mem_union] at hx
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
          rcases hx with hx | hx
          · exact Finset.mem_union_left _ (hΑ hx)
          · exact Finset.mem_union_right _ hx
        · exact Finset.eq_empty_iff_forall_notMem.mp hΒ x
            (Finset.mem_inter.mpr ⟨hr, Finset.mem_union_left _ (Finset.mem_union_left _ (hΑ hx))⟩)
        · exact Finset.notMem_empty x hc
      exact .subtypeExists hΑ hΑfrozen
        (fun hne => (hend hne).substSymbolsRec hD (fun p hp => (hw p hp).toL)
          (fun p hp => (hw p hp).1) ρ) hcons hΒ hC hΓ₁
        (BC.ExtEnvSubtype.substSymbols hD ρ ht hsub hw (BC.ExtEnvSubtype.wellFormedV hD hsub hw))
        hΓ'' (env_allValid_substSymbols ρ hall) hΓ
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

/-- Off the signature, the lifetime renaming of a call is injective against every
    lifetime: a signature lifetime is renamed to an argument, which a renamed
    non-signature lifetime avoids. -/
theorem callee_applyLft_inj {Γ : LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs : List Lifetime} {τs : List BC.Value} {saved : Env}
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hfresh : SubstFresh σ f_d Γ αs τs saved) {x y : Lifetime} (hx : x ∉ f_d.lifetimes)
    (he : σ.applyLft x = σ.applyLft y) : x = y := by
  by_cases hy : y ∈ f_d.lifetimes
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hm := List.mem_of_getElem? (hσlft i _ (List.getElem?_eq_getElem hi))
    rw [← he] at hm
    exact absurd hm (hfresh.2 x hx).2.1
  · exact hfresh.1 x y hx hy he

/-- Killing no lifetime changes nothing. -/
theorem lftCtx_killSet_empty (Ξ : BC.LftCtx) : Ξ.killSet ∅ = Ξ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- **Type instantiation of a callee's extended environment subtyping** (the premise of
    a callee's Reorg-Subtype-Exists): `Γ₁ = ⟨Ξ ∪ {Β, 𝒞}, Α, Β, ∅⟩` is mapped to
    `Γ₁' = ⟨liftContext(Γ, Ξ, σ) ∪ {σ(Β), σ(𝒞)}, σ(Α), σ(Β), ∅⟩`. -/
theorem callee_extEnvSubtype_subst
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint}
    {Γ₁ Γ₁' : BC.ExtLftCtx} {Ω Ω' : BC.Env}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hΑ : Α ⊆ Ξ.live) (hΑfrozen : Α ∩ Ξ.frozen = ∅)
    (hcons : ∀ c ∈ Ξ.constraints, c.shorter ≠ c.longer → c.shorter ∉ Α ∧ c.longer ∉ Α)
    (hΒ : Β ∩ Ξ.lifetimes = ∅)
    (hC : (↑C : Set BC.LftConstraint) ⊆
      {c | ∃ «λ» ∈ Ξ.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩})
    (hΓ₁ : Γ₁.ctx.live = Ξ.live ∪ Β ∧ Γ₁.ctx.frozen = Ξ.frozen ∧
      Γ₁.ctx.constraints = Ξ.constraints ∪ C ∧ Γ₁.hide = Α ∧ Γ₁.reveal = Β ∧
      Γ₁.consumed = ∅)
    (hΓ₁' : Γ₁'.ctx.live = (liftContext Γ Ξ σ.applyLft).live ∪ Β.image σ.applyLft ∧
      Γ₁'.ctx.frozen = (liftContext Γ Ξ σ.applyLft).frozen ∧
      Γ₁'.ctx.constraints = (liftContext Γ Ξ σ.applyLft).constraints ∪
        C.image (BC.LftConstraint.substLifetimes σ.applyLft) ∧
      Γ₁'.hide = Α.image σ.applyLft ∧ Γ₁'.reveal = Β.image σ.applyLft ∧
      Γ₁'.consumed = ∅)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : BC.ExtEnvSubtype D f_d.tyVarCtx Γ₁ Ω Ω') :
    BC.ExtEnvSubtype D Δ Γ₁' (substEnv σ Ω) (substEnv σ Ω') := by
  classical
  obtain ⟨hl₁, hf₁, hc₁, hh₁, hr₁, hy₁⟩ := hΓ₁
  obtain ⟨hl₁', hf₁', hc₁', hh₁', hr₁', hy₁'⟩ := hΓ₁'
  have hinj := fun {x y : Lifetime} (hx : x ∉ f_d.lifetimes)
      (he : σ.applyLft x = σ.applyLft y) => callee_applyLft_inj hσlft hfresh hx he
  have hsigΞ : ∀ x ∈ f_d.lifetimes, x ∈ Ξ.live := fun x hx => Ξ.frozenLive (hsig x hx)
  have hlifeΞ : ∀ x ∈ Ξ.live, x ∈ Ξ.lifetimes := fun x hx => by
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  have hnsigΑ : ∀ x ∈ Α, x ∉ f_d.lifetimes := fun x hx hs =>
    Finset.eq_empty_iff_forall_notMem.mp hΑfrozen x (Finset.mem_inter.mpr ⟨hx, hsig x hs⟩)
  have hnsigΒ : ∀ x ∈ Β, x ∉ f_d.lifetimes := fun x hx hs =>
    Finset.eq_empty_iff_forall_notMem.mp hΒ x
      (Finset.mem_inter.mpr ⟨hx, hlifeΞ x (hsigΞ x hs)⟩)
  have hΒΞ : ∀ x ∈ Β, x ∉ Ξ.live := fun x hx hl =>
    Finset.eq_empty_iff_forall_notMem.mp hΒ x (Finset.mem_inter.mpr ⟨hx, hlifeΞ x hl⟩)
  have hcaller : ∀ x, x ∉ f_d.lifetimes → σ.applyLft x ∉ (Γ : BC.LftCtx).live :=
    fun x hx hm => (hfresh.2 x hx).1 hm
  have hnsigE : ∀ x ∈ Γ₁.exists, x ∉ f_d.lifetimes := by
    intro x hx
    simp only [BC.ExtLftCtx.exists, hh₁, hr₁, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hnsigΑ x hx
    · exact hnsigΒ x hx
  -- the live lifetimes of the two contexts
  have hlive₁ : ∀ x, x ∈ Γ₁.ctx.live ↔ x ∈ Ξ.live ∨ x ∈ Β := by
    intro x; rw [hl₁, Finset.mem_union]
  have hlive₁' : ∀ x, x ∈ Γ₁'.ctx.live ↔
      BC.LftLive (liftContext Γ Ξ σ.applyLft) x ∨ x ∈ Β.image σ.applyLft := by
    intro x; rw [hl₁', Finset.mem_union]; rfl
  have hΑ' : ∀ x ∈ Α, σ.applyLft x ∈ Γ₁'.ctx.live := fun x hx =>
    (hlive₁' _).mpr (Or.inl ((liftContext_live _ _ _ _).mpr (Or.inr ⟨x, hΑ hx, rfl⟩)))
  have hΒ' : ∀ x ∈ Β, σ.applyLft x ∈ Γ₁'.ctx.live := fun x hx =>
    (hlive₁' _).mpr (Or.inr (Finset.mem_image_of_mem _ hx))
  have hdead : ∀ x, x ∉ Γ₁.ctx.live → σ.applyLft x ∉ Γ₁'.ctx.live := by
    intro x hx hm
    have hxs : x ∉ f_d.lifetimes := fun hs => hx ((hlive₁ x).mpr (Or.inl (hsigΞ x hs)))
    rcases (hlive₁' _).mp hm with hm | hm
    · rcases (liftContext_live _ _ _ _).mp hm with hm | ⟨y, hy, he⟩
      · exact hcaller x hxs hm
      · exact hx ((hlive₁ x).mpr (Or.inl ((hinj hxs he.symm) ▸ hy)))
    · obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hm
      exact hx ((hlive₁ x).mpr (Or.inr ((hinj hxs he.symm) ▸ hb)))
  -- the finite adapter of `σ`
  set F : Finset Lifetime := Γ₁.ctx.lifetimes ∪
    Ω.bindings.foldl (fun acc p => acc ∪ p.2.allLifetimes) ∅ ∪
    Ω'.bindings.foldl (fun acc p => acc ∪ p.2.allLifetimes) ∅ with hF
  have hFΩ : ∀ p ∈ Ω.bindings, ∀ x ∈ p.2.allLifetimes, x ∈ F := fun p hp x hx =>
    Finset.mem_union_left _ (Finset.mem_union_right _
      ((mem_foldl_union (fun p : String × BC.Value => p.2.allLifetimes) _ _ x).mpr
        (Or.inr ⟨p, hp, hx⟩)))
  have hFΩ' : ∀ p ∈ Ω'.bindings, ∀ x ∈ p.2.allLifetimes, x ∈ F := fun p hp x hx =>
    Finset.mem_union_right _
      ((mem_foldl_union (fun p : String × BC.Value => p.2.allLifetimes) _ _ x).mpr
        (Or.inr ⟨p, hp, hx⟩))
  have hFlive : ∀ x ∈ Γ₁.ctx.live, x ∈ F := fun x hx => by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ F.image σ.applyLft ∪ Γ₁'.ctx.live)
  simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at he
  obtain ⟨⟨heF, heσ⟩, heL⟩ := he
  set g : Lifetime → Lifetime := fun z =>
    if z ∈ F then σ.applyLft z else if z ∈ Γ₁'.ctx.live then e else z with hg
  have hgF : ∀ z ∈ F, g z = σ.applyLft z := fun z hz => if_pos hz
  have hgL : ∀ z, z ∉ F → z ∈ Γ₁'.ctx.live → g z = e := fun z hz hl => by
    simp only [hg, if_neg hz, if_pos hl]
  have hgO : ∀ z, z ∉ F → z ∉ Γ₁'.ctx.live → g z = z := fun z hz hl => by
    simp only [hg, if_neg hz, if_neg hl]
  have hgE : ∀ x ∈ Γ₁.exists, g x = σ.applyLft x := by
    intro x hx
    refine hgF x (hFlive x ?_)
    simp only [BC.ExtLftCtx.exists, hh₁, hr₁, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact (hlive₁ x).mpr (Or.inl (hΑ hx))
    · exact (hlive₁ x).mpr (Or.inr hx)
  -- `g` maps the image of a non-live lifetime to a non-live one
  have hgdead : ∀ x, x ∉ Γ₁.ctx.live → g x ∉ Γ₁'.ctx.live := by
    intro x hx
    by_cases hxF : x ∈ F
    · rw [hgF x hxF]; exact hdead x hx
    · by_cases hxL : x ∈ Γ₁'.ctx.live
      · rw [hgL x hxF hxL]; exact heL
      · rw [hgO x hxF hxL]; exact hxL
  have hm : BC.LftMorph (Option.map g) Γ₁.ctx Γ₁'.ctx := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl,
      ⟨F ∪ F.image σ.applyLft ∪ Γ₁'.ctx.live ∪ {e}, fun x hx => ?_⟩⟩
    · have hs := Γ₁.ctx.liveValid k hk
      simp only [Option.map_some, hgF _ (hFlive _ hs.1), hgF _ (hFlive _ hs.2)]
      rw [hc₁] at hk
      have hk' : k.substLifetimes σ.applyLft ∈ Γ₁'.ctx.constraints := by
        rw [hc₁']
        rcases Finset.mem_union.mp hk with hk | hk
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk)
      exact BC.LftLe.assum hk'
    · simp only [Option.map_some]
      exact .mem (hgdead x hx)
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or,
        not_exists, not_and] at hx
      obtain ⟨⟨⟨hxF, hxσ⟩, hxL⟩, hxe⟩ := hx
      refine ⟨by simp only [Option.map_some, hgO x hxF hxL], fun a ha => ?_⟩
      rcases a with _ | b
      · cases ha
      · simp only [Option.map_some, Option.some.injEq] at ha
        by_cases hbF : b ∈ F
        · rw [hgF b hbF] at ha
          exact absurd ha (hxσ b hbF)
        · by_cases hbL : b ∈ Γ₁'.ctx.live
          · rw [hgL b hbF hbL] at ha
            exact absurd ha.symm hxe
          · rw [hgO b hbF hbL] at ha
            rw [ha]
  -- `σ(Α)` and `σ(Β)` reflect into `Α` and `Β`
  have hinvΑ : ∀ x, g x ∈ Α.image σ.applyLft → x ∈ Α := by
    intro x hx
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    by_cases hxF : x ∈ F
    · rw [hgF x hxF] at he
      rw [← hinj (hnsigΑ a ha) he]; exact ha
    · by_cases hxL : x ∈ Γ₁'.ctx.live
      · rw [hgL x hxF hxL] at he
        exact absurd (he ▸ hΑ' a ha) heL
      · rw [hgO x hxF hxL] at he
        exact absurd (he ▸ hΑ' a ha) hxL
  have hinvΒ : ∀ x, g x ∈ Β.image σ.applyLft → x ∈ Β := by
    intro x hx
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hx
    by_cases hxF : x ∈ F
    · rw [hgF x hxF] at he
      rw [← hinj (hnsigΒ b hb) he]; exact hb
    · by_cases hxL : x ∈ Γ₁'.ctx.live
      · rw [hgL x hxF hxL] at he
        exact absurd (he ▸ hΒ' b hb) heL
      · rw [hgO x hxF hxL] at he
        exact absurd (he ▸ hΒ' b hb) hxL
  -- the images of the existential lifetimes are unconstrained in `Γ₁'`
  have hun : ∀ x ∈ Γ₁.exists, BC.LftCtx.Unconstrained Γ₁'.ctx (σ.applyLft x) := by
    intro x hx
    have hxs := hnsigE x hx
    have hxE := hx
    simp only [BC.ExtLftCtx.exists, hh₁, hr₁, Finset.mem_union] at hxE
    refine ⟨?_, fun c hc hcs => ?_⟩
    · rcases hxE with hxE | hxE
      · exact hΑ' x hxE
      · exact hΒ' x hxE
    · rw [hc₁'] at hc
      rcases Finset.mem_union.mp hc with hc | hc
      · rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd (hcs ▸ ((Γ : BC.LftCtx).liveValid c hc).1) (hcaller x hxs)
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
          have hdx : d.shorter = x := (hinj hxs hcs.symm).symm
          rcases hxE with hxE | hxE
          · by_cases hne : d.shorter = d.longer
            · simp only [BC.LftConstraint.substLifetimes]
              rw [← hne, hdx]
            · exact absurd (hdx ▸ hxE) (hcons d hd hne).1
          · exact absurd (hdx ▸ (Ξ.liveValid d hd).1) (hΒΞ x hxE)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨«λ», hlam, β, -, rfl⟩ := hC (Finset.mem_coe.mpr hd)
        have hlx : «λ» = x := (hinj hxs hcs.symm).symm
        obtain ⟨hlam, hlamΑ⟩ := Finset.mem_sdiff.mp hlam
        rcases hxE with hxE | hxE
        · exact absurd (hlx ▸ hxE) hlamΑ
        · exact absurd (hlx ▸ hlam) (hΒΞ x hxE)
  have hM : BC.ExtMorph g Γ₁ Γ₁' := by
    refine ⟨hm, fun x hx => ?_, fun x hx => Or.inl ?_, fun x hx => Or.inl ?_,
      fun x hx => ?_, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx _ => ?_, fun x hx => ?_⟩
    · rw [hy₁'] at hx; exact absurd hx (Finset.notMem_empty _)
    · rw [hh₁'] at hx; rw [hh₁]; exact hinvΑ x hx
    · rw [hr₁'] at hx; rw [hr₁]; exact hinvΒ x hx
    · rw [hh₁] at hx
      rw [hh₁', hgE x (Finset.mem_union_left _ (hh₁ ▸ hx))]
      exact Finset.mem_image_of_mem _ hx
    · rw [hr₁] at hx
      rw [hr₁', hgE x (Finset.mem_union_right _ (hr₁ ▸ hx))]
      exact Finset.mem_image_of_mem _ hx
    · rw [hgE x hx, hgE y hy] at hxy
      exact hinj (hnsigE x hx) hxy
    · rw [hgE x hx]; exact hun x hx
    · refine Finset.mem_union_left _ ?_
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      refine Or.inl (Or.inl ?_)
      simp only [BC.ExtLftCtx.exists, hh₁, hr₁, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact (hlive₁ x).mpr (Or.inl (hΑ hx))
      · exact (hlive₁ x).mpr (Or.inr hx)
  -- the lifetimes
  have hcol := BC.ExtEnvSubtype.collapses hM h
  have hagree : ∀ Ω₀ : BC.Env, (∀ p ∈ Ω₀.bindings, ∀ x ∈ p.2.allLifetimes, x ∈ F) →
      Ω₀.substLifetimes g = Ω₀.substLifetimes σ.applyLft := by
    intro Ω₀ hΩ₀
    simp only [BC.Env.substLifetimes, BC.Env.mk.injEq]
    refine List.map_congr_left fun p hp => ?_
    exact congrArg (Prod.mk p.1) (BC.Value.substLifetimes_congr p.2 fun x hx => hgF x (hΩ₀ p hp x hx))
  rw [hagree Ω hFΩ, hagree Ω' hFΩ'] at hcol
  -- the types
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  have hτs : ∀ a ∈ f_d.typeVars, σ.applyTy a ∈ τs := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi))
  have hforb : ∀ x ∈ Γ₁'.forbidden, ∃ y, y ∉ f_d.lifetimes ∧ x = σ.applyLft y := by
    intro x hx
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.exists, hh₁', hr₁', hy₁', Finset.union_empty,
      Finset.mem_union, Finset.mem_image] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨y, hnsigΑ y hy, rfl⟩
    · exact ⟨y, hnsigΒ y hy, rfl⟩
  have hI : BC.InstOk σ.ty Γ₁' := by
    refine ⟨hcl, fun a x hx hxF => ?_, ⟨fun x hx => ?_, fun x hx hr => ?_, fun x _ hc => ?_⟩,
      fun x hx hl => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hforb x hxF
      by_cases ha : a ∈ f_d.typeVars
      · exact (hfresh.2 y hy).2.2.1 _ (hτs a ha) hx
      · have : σ.ty a = .var a := hfallback a ha
        rw [this] at hx
        simp [BC.Value.allLifetimes] at hx
    · refine Finset.mem_union_left _ ?_
      simp only [BC.LftCtx.lifetimes, Finset.mem_union]
      refine Or.inl (Or.inl ?_)
      simp only [BC.ExtLftCtx.exists, hh₁', hr₁', Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact hΑ' y hy
      · exact hΒ' y hy
    · rw [hh₁'] at hx
      rw [hr₁'] at hr
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hr
      rw [hinj (hnsigΒ b hb) he] at hb
      exact hΒΞ a hb (hΑ ha)
    · rw [hy₁'] at hc; exact absurd hc (Finset.notMem_empty _)
    · simp only [BC.ExtLftCtx.exists, hh₁', hr₁', Finset.mem_union, Finset.mem_image] at hx
      have hx' : ∃ y ∈ Γ₁.exists, x = σ.applyLft y := by
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact ⟨y, by simp only [BC.ExtLftCtx.exists, hh₁, hr₁]; exact Finset.mem_union_left _ hy,
            rfl⟩
        · exact ⟨y, by simp only [BC.ExtLftCtx.exists, hh₁, hr₁]; exact Finset.mem_union_right _ hy,
            rfl⟩
      obtain ⟨y, hy, rfl⟩ := hx'
      exact hun y hy
  have hF : BC.ForgetOk D f_d.tyVarCtx Δ σ.ty Γ₁' := by
    intro a ha
    refine ⟨(Γ : BC.LftCtx), callee_type_variable_forgettable hD hσty hw hl hf
      (fun c hc => .assum hc) a ha, (callee_type_variable_wellFormed hσty hw a ha).toV,
      fun x hx => ?_, fun c hc => ?_, fun x hx hxF => ?_⟩
    · by_cases hta : a ∈ f_d.typeVars
      · exact BC.Value.AllValidLifetimes.live_of_mem _ (hl _ (hτs a hta)) hx
      · have : σ.ty a = .var a := hfallback a hta
        rw [this] at hx
        simp [BC.Value.lifetimes] at hx
    · have hc' : c ∈ Γ₁'.ctx.constraints := by
        rw [hc₁']
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
      exact BC.LftLe.assum hc'
    · obtain ⟨y, hy, rfl⟩ := hforb x hxF
      exact hcaller y hy hx
  have hwσ : ∀ Ω₀ : BC.Env, (∀ p ∈ Ω₀.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      ∀ p ∈ (Ω₀.substLifetimes σ.applyLft).bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro Ω₀ hΩ₀ p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hwq := hΩ₀ q hq
    simp only [BC.Value.substLifetimes_eq_mapOpt]
    exact ⟨BC.Value.LC_mapOptLifetimes _ _ hwq.closed,
      (BC.Value.WellFormedL.mapOptLifetimes_iff hD _ _ hwq.closed).mpr hwq.toL⟩
  have hty := BC.ExtEnvSubtype.substTy (Δ := Δ) hD hI hF hcol (hwσ Ω hwΩ)
    (hwσ Ω' (BC.ExtEnvSubtype.wellFormedV hD h hwΩ))
  have hsubst : ∀ Ω₀ : BC.Env, substEnv σ Ω₀ =
      ⟨(Ω₀.substLifetimes σ.applyLft).bindings.map
        (fun p => (p.1, p.2.subst ⟨id, σ.ty⟩))⟩ := by
    intro Ω₀
    simp only [substEnv, BC.Env.substLifetimes, List.map_map, BC.Env.mk.injEq]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, BC.Value.subst_eq_substLifetimes_ty p.2 σ]
    rfl
  rw [hsubst Ω, hsubst Ω']
  exact hty

/-- The premises of a BC Reorg-Subtype-Exists step from `Γ, Ω` to `Γ'', Ω'` hiding `Α`,
    revealing `Β` with the lower bounds `𝒞`, the extended context `Γ₁` and the target
    context `Γ''` given field by field. Proof-only. -/
structure SubtypeExistsPremises (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (Ω : BC.Env) (Γ'' : BC.LftCtx) (Ω' : BC.Env) (Α Β : Finset Lifetime)
    (C : Finset BC.LftConstraint) (Γ₁ : BC.ExtLftCtx) : Prop where
  hide : Α ⊆ Γ.live
  hideFrozen : Α ∩ Γ.frozen = ∅
  endable : Α ≠ ∅ → BC.Endable D Δ Γ Ω
  cons : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ Α ∧ c.longer ∉ Α
  reveal : Β ∩ Γ.lifetimes = ∅
  bounds : (↑C : Set BC.LftConstraint) ⊆ {c | ∃ «λ» ∈ Γ.live \ Α, ∃ β ∈ Β, c = ⟨«λ», β⟩}
  extLive : Γ₁.ctx.live = Γ.live ∪ Β
  extFrozen : Γ₁.ctx.frozen = Γ.frozen
  extConstraints : Γ₁.ctx.constraints = Γ.constraints ∪ C
  extHide : Γ₁.hide = Α
  extReveal : Γ₁.reveal = Β
  extConsumed : Γ₁.consumed = ∅
  sub : BC.ExtEnvSubtype D Δ Γ₁ Ω Ω'
  live : Γ''.live = (Γ.live \ Α) ∪ Β
  frozen : Γ''.frozen = Γ.frozen
  constraints : Γ''.constraints =
    Γ.constraints.filter (fun c => c.shorter ∉ Α ∧ c.longer ∉ Α) ∪ C
  valid : BC.Env.AllValidLifetimes Γ'' Ω'

namespace SubtypeExistsPremises

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γ'' : BC.LftCtx} {Ω Ω' : BC.Env}
  {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint} {Γ₁ : BC.ExtLftCtx}

/-- The premises give the step. -/
theorem directReorg (h : SubtypeExistsPremises D Δ Γ Ω Γ'' Ω' Α Β C Γ₁) :
    BC.DirectReorg D Δ Γ Ω Γ'' Ω' := by
  obtain ⟨hΑ, hΑfrozen, hend, hcons, hΒ, hC, hl₁, hf₁, hc₁, hh₁, hr₁, hy₁, hsub, hl'', hf'',
    hc'', hall⟩ := h
  obtain ⟨⟨L, F, Cs, hFL, hCL⟩, hh, hr, hy⟩ := Γ₁
  simp only at hl₁ hf₁ hc₁ hh₁ hr₁ hy₁
  subst hl₁ hf₁ hc₁ hh₁ hr₁ hy₁
  exact .subtypeExists hΑ hΑfrozen hend hcons hΒ hC rfl hsub (BC.LftCtx.ext hl'' hf'' hc'')
    hall rfl

/-- The extended context of the step is tidy. -/
theorem tidy (h : SubtypeExistsPremises D Δ Γ Ω Γ'' Ω' Α Β C Γ₁) : Γ₁.Tidy := by
  refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x _ hc => ?_⟩
  · simp only [BC.ExtLftCtx.exists, h.extHide, h.extReveal, Finset.mem_union] at hx
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    rw [h.extLive]
    rcases hx with hx | hx
    · exact Finset.mem_union_left _ (h.hide hx)
    · exact Finset.mem_union_right _ hx
  · rw [h.extHide] at hx
    rw [h.extReveal] at hr
    exact Finset.eq_empty_iff_forall_notMem.mp h.reveal x
      (Finset.mem_inter.mpr ⟨hr, Finset.mem_union_left _ (Finset.mem_union_left _ (h.hide hx))⟩)
  · rw [h.extConsumed] at hc
    exact Finset.notMem_empty x hc

/-- The premises of a step are those of the step with renamed symbols. -/
theorem substSymbols (hD : D.WellFormed) (h : SubtypeExistsPremises D Δ Γ Ω Γ'' Ω' Α Β C Γ₁)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ) (ρ : SymbolId → SymbolId) :
    SubtypeExistsPremises D Δ Γ (Ω.substSymbols ρ) Γ'' (Ω'.substSymbols ρ) Α Β C Γ₁ :=
  { h with
    endable := fun hne => (h.endable hne).substSymbolsRec hD (fun p hp => (hw p hp).toL)
      (fun p hp => (hw p hp).1) ρ
    sub := BC.ExtEnvSubtype.substSymbols hD ρ h.tidy h.sub hw
      (BC.ExtEnvSubtype.wellFormedV hD h.sub hw)
    valid := env_allValid_substSymbols ρ h.valid }

end SubtypeExistsPremises

/-- **A callee's Reorg-Subtype-Exists at the caller level**: the premises of the callee's
    step instantiate to those of a step in `liftContext(Γ, Ξ, σ)` hiding `σ(Α)` and revealing
    `σ(Β)` with the lower bounds `σ(𝒞)`. -/
theorem callee_subtypeExists_premises
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    {Α Β : Finset Lifetime} {C : Finset BC.LftConstraint} {Γ₁ : BC.ExtLftCtx}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (h : SubtypeExistsPremises D f_d.tyVarCtx Ξ Ω Ξ' Ω' Α Β C Γ₁) :
    ∃ Γ₁' : BC.ExtLftCtx, SubtypeExistsPremises D Δ (liftContext Γ Ξ σ.applyLft)
      (substEnv σ (Ω.substSymbols θ)) (liftContext Γ Ξ' σ.applyLft)
      (substEnv σ (Ω'.substSymbols θ)) (Α.image σ.applyLft) (Β.image σ.applyLft)
      (C.image (BC.LftConstraint.substLifetimes σ.applyLft)) Γ₁' := by
  have hwθ : ∀ p ∈ (Ω.substSymbols θ).bindings, p.2.WellFormedV D f_d.tyVarCtx := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hwΩ q hq).substSymbols θ
  have hcl : ∀ a, (σ.ty a).ClosedIn [] := by
    intro a
    by_cases ha : a ∈ f_d.typeVars
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (hw _ (List.mem_of_getElem? (hσty i _ (List.getElem?_eq_getElem hi)))).closed
    · have : σ.ty a = .var a := hfallback a ha
      rw [this]
      trivial
  obtain ⟨hΑ, hΑfrozen, hend, hcons, hΒ, hC, hl₁, hf₁, hc₁, hh₁, hr₁, hy₁, hsub, hl'', hf'',
    hc'', hall⟩ := h
  obtain ⟨⟨L, F, Cs, hFL, hCL⟩, hh, hr, hy⟩ := Γ₁
  simp only at hl₁ hf₁ hc₁ hh₁ hr₁ hy₁
  subst L F Cs hh hr hy
  have hinj := fun {x y : Lifetime} (hx : x ∉ f_d.lifetimes)
      (he : σ.applyLft x = σ.applyLft y) => callee_applyLft_inj hσlft hfresh hx he
  have hsigΞ : ∀ x ∈ f_d.lifetimes, x ∈ Ξ.live := fun x hx => Ξ.frozenLive (hsig x hx)
  have hnsigΑ : ∀ x ∈ Α, x ∉ f_d.lifetimes := fun x hx hs =>
    Finset.eq_empty_iff_forall_notMem.mp hΑfrozen x
      (Finset.mem_inter.mpr ⟨hx, hsig x hs⟩)
  have hlifeΞ : ∀ x ∈ Ξ.live, x ∈ Ξ.lifetimes := fun x hx => by
    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
    exact Or.inl (Or.inl hx)
  have hnsigΒ : ∀ x ∈ Β, x ∉ f_d.lifetimes := fun x hx hs =>
    Finset.eq_empty_iff_forall_notMem.mp hΒ x
      (Finset.mem_inter.mpr ⟨hx, hlifeΞ x (hsigΞ x hs)⟩)
  have hcaller : ∀ x, x ∉ f_d.lifetimes → σ.applyLft x ∉ (Γ : BC.LftCtx).live :=
    fun x hx hm => (hfresh.2 x hx).1 hm
  -- a lifetime of `Ξ` is renamed into `σ(Α)` exactly when it is in `Α`
  have himgΑ : ∀ y, σ.applyLft y ∈ Α.image σ.applyLft ↔ y ∈ Α := by
    intro y
    constructor
    · intro hm
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hm
      rw [← hinj (hnsigΑ a ha) he]
      exact ha
    · exact fun hy => Finset.mem_image_of_mem _ hy
  have hcallerΑ : ∀ x ∈ (Γ : BC.LftCtx).live, x ∉ Α.image σ.applyLft := by
    intro x hx hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact hcaller a (hnsigΑ a ha) hx
  have ht : (⟨⟨Ξ.live ∪ Β, Ξ.frozen, Ξ.constraints ∪ C,
      fun _ hα => Finset.mem_union_left _ (Ξ.frozenLive hα),
      by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact ⟨Finset.mem_union_left _ (Ξ.liveValid c hc).1,
            Finset.mem_union_left _ (Ξ.liveValid c hc).2⟩
        · obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hC (Finset.mem_coe.mpr hc)
          exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hlam).1,
            Finset.mem_union_right _ hβ⟩⟩, Α, Β, ∅⟩ : BC.ExtLftCtx).Tidy := by
    refine ⟨fun x hx => ?_, fun x hx hr => ?_, fun x _ hc => ?_⟩
    · simp only [BC.ExtLftCtx.exists, Finset.mem_union] at hx
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      rcases hx with hx | hx
      · exact Finset.mem_union_left _ (hΑ hx)
      · exact Finset.mem_union_right _ hx
    · exact Finset.eq_empty_iff_forall_notMem.mp hΒ x
        (Finset.mem_inter.mpr ⟨hr, hlifeΞ x (hΑ hx)⟩)
    · exact Finset.notMem_empty x hc
  have hsubθ := BC.ExtEnvSubtype.substSymbols hD θ ht hsub hwΩ
    (BC.ExtEnvSubtype.wellFormedV hD hsub hwΩ)
  have hA₁ : Α.image σ.applyLft ⊆ (liftContext Γ Ξ σ.applyLft).live := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (liftContext_live _ _ _ _).mpr (Or.inr ⟨a, hΑ ha, rfl⟩)
  have hA₂ : Α.image σ.applyLft ∩ (liftContext Γ Ξ σ.applyLft).frozen = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxΑ, hxF⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_union.mp hxF with hxF | hxF
    · exact hcallerΑ x hxF hxΑ
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxF
      have hyΑ := (himgΑ y).mp hxΑ
      exact Finset.eq_empty_iff_forall_notMem.mp hΑfrozen y
        (Finset.mem_inter.mpr ⟨hyΑ, hy⟩)
  have hA₃ : Α.image σ.applyLft ≠ ∅ →
          BC.Endable D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ (Ω.substSymbols θ)) := by
    intro hne
    have hΑne : Α ≠ ∅ := fun he => hne (by rw [he, Finset.image_empty])
    have he := (hend hΑne).substSymbolsRec hD (fun p hp => (hwΩ p hp).toL)
      (fun p hp => (hwΩ p hp).1) θ
    have hgroup : BC.NoOutliveFrozen Ξ ∅ := by
      rintro ⟨α, hα, hd⟩
      rw [lftCtx_killSet_empty] at hd
      exact BC.LftDead.some_iff.mp hd (Ξ.frozenLive hα)
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hq' := callee_endable_subst (Alpha := ∅) hD hσlft hσty hfallback hfresh hsig
      hgroup hw hl heargs hf (hwθ q hq).toLayout
      (by rw [lftCtx_killSet_empty]; exact he q hq)
    rwa [Finset.image_empty, lftCtx_killSet_empty] at hq'
  have hA₄ : ∀ c ∈ (liftContext Γ Ξ σ.applyLft).constraints, c.shorter ≠ c.longer →
          c.shorter ∉ Α.image σ.applyLft ∧ c.longer ∉ Α.image σ.applyLft := by
    intro c hc hne
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨hcallerΑ _ ((Γ : BC.LftCtx).liveValid c hc).1,
        hcallerΑ _ ((Γ : BC.LftCtx).liveValid c hc).2⟩
    · change c ∈ Ξ.constraints.image (BC.LftConstraint.substLifetimes σ.applyLft) at hc
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
      have hne' : d.shorter ≠ d.longer := fun he => hne (by
        simp only [BC.LftConstraint.substLifetimes, he])
      obtain ⟨hs, hl'⟩ := hcons d hd hne'
      exact ⟨fun hm => hs ((himgΑ _).mp hm), fun hm => hl' ((himgΑ _).mp hm)⟩
  have hA₅ : Β.image σ.applyLft ∩ (liftContext Γ Ξ σ.applyLft).lifetimes = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxΒ, hxL⟩ := Finset.mem_inter.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxΒ
    have hbL : ∀ y ∈ Ξ.live, σ.applyLft b ≠ σ.applyLft y := fun y hy he =>
      Finset.eq_empty_iff_forall_notMem.mp hΒ b
        (Finset.mem_inter.mpr ⟨hb, hinj (hnsigΒ b hb) he ▸ hlifeΞ y hy⟩)
    have hlive : ¬ BC.LftLive (liftContext Γ Ξ σ.applyLft) (σ.applyLft b) := by
      intro hm
      rcases (liftContext_live _ _ _ _).mp hm with hm | ⟨y, hy, he⟩
      · exact hcaller b (hnsigΒ b hb) hm
      · exact hbL y hy he.symm
    simp only [BC.LftCtx.lifetimes, Finset.mem_union] at hxL
    rcases hxL with (hxL | hxL) | hxL
    · exact hlive hxL
    · exact hlive ((liftContext Γ Ξ σ.applyLft).frozenLive hxL)
    · simp only [BC.LftConstraint.lifetimes, Finset.mem_union, Finset.mem_image] at hxL
      rcases hxL with ⟨c, hc, hm⟩ | ⟨c, hc, hm⟩
      · exact hlive (hm ▸ ((liftContext Γ Ξ σ.applyLft).liveValid c hc).1)
      · exact hlive (hm ▸ ((liftContext Γ Ξ σ.applyLft).liveValid c hc).2)
  have hA₆ : (↑(C.image (BC.LftConstraint.substLifetimes σ.applyLft)) :
      Set BC.LftConstraint) ⊆
          {c | ∃ «λ» ∈ (liftContext Γ Ξ σ.applyLft).live \ Α.image σ.applyLft, ∃ β ∈ Β.image σ.applyLft, c = ⟨«λ», β⟩} := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hC (Finset.mem_coe.mpr hd)
    obtain ⟨hlam, hlamΑ⟩ := Finset.mem_sdiff.mp hlam
    refine ⟨σ.applyLft «λ», Finset.mem_sdiff.mpr ⟨(liftContext_live _ _ _ _).mpr
      (Or.inr ⟨«λ», hlam, rfl⟩), fun hm => hlamΑ ((himgΑ _).mp hm)⟩,
      σ.applyLft β, Finset.mem_image_of_mem _ hβ, rfl⟩
  have hlive : (liftContext Γ Ξ' σ.applyLft).live =
      ((liftContext Γ Ξ σ.applyLft).live \ Α.image σ.applyLft) ∪ Β.image σ.applyLft := by
    ext x
    simp only [liftContext, BC.LftCtx.substLifetimes, Finset.mem_union, Finset.mem_image,
      Finset.mem_sdiff, hl'']
    constructor
    · rintro (hx | ⟨a, (⟨ha, haΑ⟩ | ha), rfl⟩)
      · exact Or.inl ⟨Or.inl hx, fun ⟨b, hb, he⟩ =>
          hcaller b (hnsigΑ b hb) (by rw [he]; exact hx)⟩
      · refine Or.inl ⟨Or.inr ⟨a, ha, rfl⟩, fun ⟨b, hb, he⟩ => haΑ ?_⟩
        rw [← hinj (hnsigΑ b hb) he]
        exact hb
      · exact Or.inr ⟨a, ha, rfl⟩
    · rintro (⟨hx | ⟨a, ha, rfl⟩, hn⟩ | ⟨a, ha, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a, Or.inl ⟨ha, fun haΑ => hn ⟨a, haΑ, rfl⟩⟩, rfl⟩
      · exact Or.inr ⟨a, Or.inr ha, rfl⟩
  have hcons'' : (liftContext Γ Ξ' σ.applyLft).constraints =
          (liftContext Γ Ξ σ.applyLft).constraints.filter
            (fun c => c.shorter ∉ Α.image σ.applyLft ∧ c.longer ∉ Α.image σ.applyLft) ∪
            C.image (BC.LftConstraint.substLifetimes σ.applyLft) := by
    ext c
    simp only [liftContext, BC.LftCtx.substLifetimes, hc'', Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (hc | hc)
      · exact Or.inl ⟨Or.inl hc, hcallerΑ _ ((Γ : BC.LftCtx).liveValid c hc).1,
          hcallerΑ _ ((Γ : BC.LftCtx).liveValid c hc).2⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨hd, hds, hdl⟩ := Finset.mem_filter.mp hd
          exact Or.inl ⟨Or.inr (Finset.mem_image_of_mem _ hd),
            fun hm => hds ((himgΑ _).mp hm), fun hm => hdl ((himgΑ _).mp hm)⟩
        · exact Or.inr (Finset.mem_image_of_mem _ hd)
    · rintro (⟨hc | hc, hs, hl'⟩ | hc)
      · exact Or.inl hc
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        refine Or.inr (Finset.mem_image_of_mem _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hd, fun hm => hs ((himgΑ _).mpr hm),
            fun hm => hl' ((himgΑ _).mpr hm)⟩)))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
        exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_union_right _ hd))
  have hvalid : BC.Env.AllValidLifetimes (liftContext Γ Ξ' σ.applyLft)
      (substEnv σ (Ω'.substSymbols θ)) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hv := callee_allValid_subst (Γ := Γ) hσty hfallback hcl hl
      (env_allValid_substSymbols θ hall q hq)
    refine hv.mono fun α hα => ?_
    change α ∈ (liftContext Γ Ξ' σ.applyLft).live
    rw [hlive]
    rcases (liftContext_live _ _ _ _).mp hα with hα | ⟨y, hy, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨(liftContext_live _ _ _ _).mpr (Or.inl hα), hcallerΑ α hα⟩)
    · have hy : y ∈ Ξ.live \ Α ∪ Β := hl'' ▸ hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨hy, hyΑ⟩ := Finset.mem_sdiff.mp hy
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨(liftContext_live _ _ _ _).mpr (Or.inr ⟨y, hy, rfl⟩),
            fun hm => hyΑ ((himgΑ _).mp hm)⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
  refine ⟨⟨⟨(liftContext Γ Ξ σ.applyLft).live ∪ Β.image σ.applyLft,
      (liftContext Γ Ξ σ.applyLft).frozen,
      (liftContext Γ Ξ σ.applyLft).constraints ∪
        C.image (BC.LftConstraint.substLifetimes σ.applyLft),
      fun _ hα => Finset.mem_union_left _ ((liftContext Γ Ξ σ.applyLft).frozenLive hα), by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact ⟨Finset.mem_union_left _ ((liftContext Γ Ξ σ.applyLft).liveValid c hc).1,
            Finset.mem_union_left _ ((liftContext Γ Ξ σ.applyLft).liveValid c hc).2⟩
        · obtain ⟨«λ», hlam, β, hβ, rfl⟩ := hA₆ (Finset.mem_coe.mpr hc)
          exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hlam).1,
            Finset.mem_union_right _ hβ⟩⟩, Α.image σ.applyLft, Β.image σ.applyLft, ∅⟩,
    hA₁, hA₂, hA₃, hA₄, hA₅, hA₆, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hlive,
    by simp only [liftContext, BC.LftCtx.substLifetimes, hf''], hcons'',
    hvalid⟩
  exact callee_extEnvSubtype_subst hD hσlft hσty hfallback hfresh hsig hw hl hf hΑ
      hΑfrozen hcons hΒ hC ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hwθ hsubθ

/-- Range avoidance supplies the FreshSymbolic premise which raw callee
    substitution lacks. The CALL auxiliary operates after checking renaming;
    lifetime-only SubstFresh is not a symbol-freshness premise. -/
theorem callee_directReorg
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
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
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa] using
          envAccess_subst_lift hm (ha.substSymbols θ)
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
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbols θ)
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
      · simpa only [BC.Value.substSymbols, BC.Value.subst, substCapa] using
          envAccess_subst_lift hm (hg.substSymbols θ)
      · simpa only [BC.Value.substSymbols, BC.Value.subst] using
          envWrite_subst (σ := σ) (hwrite.substSymbols θ)
  | subtype hΓ hs hv =>
      subst Ξ'
      exact callee_reorg_subtype hD hσlft hσty hfallback hfresh
        (fun α ha => Ξ.frozenLive (hsig α ha)) hw hl hf hcl hwθ
        (envSubtype_renameSymbols θ hD hwΩ hs)
        (env_allValid_substSymbols θ hv)
  | @subtypeExists Α Β C Γ₁ Γ'' hΑ hΑfrozen hend hcons hΒ hC hΓ₁ hsub hΓ'' hall hΓ =>
      subst hΓ hΓ₁
      obtain ⟨Γ₁', h'⟩ := callee_subtypeExists_premises (θ := θ) (Ξ' := Ξ') hD hσlft hσty
        hfallback hfresh hsig hw hl heargs hf hwΩ
        ⟨hΑ, hΑfrozen, hend, hcons, hΒ, hC, rfl, rfl, rfl, rfl, rfl, rfl, hsub, by rw [hΓ''],
          by rw [hΓ''], by rw [hΓ''], hall⟩
      exact h'.directReorg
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
      rw [env_substSymbols_substLifetimes]
      exact callee_reorg_collapseLifetimes hσlft hσty hfallback hfresh hsig hm he hn hf
  | substLifetimes hi hf hΓ hΩ =>
      subst Ξ'; subst Ω'
      rw [env_substSymbols_substLifetimes]
      exact callee_reorg_substLifetimes hσlft hσty hfallback hfresh hsig hi hf
  | endLifetimes hg he hfinish hΓ =>
      subst Ξ'
      exact callee_reorg_end (Ξ := { toLftCtx := Ξ, hidden := ∅ }) hD hσlft hσty hfallback
        hfresh hsig hw hl heargs hf
        hcl _ hZ hwθ hg
        (he.substSymbolsRec hD (fun p hp => (hwΩ p hp).toL) (fun p hp => (hwΩ p hp).1) θ)
        (hfinish.substSymbols θ)
/-- Compatibility name for prepared direct checking transport. -/
alias callee_directReorg_checking := callee_directReorg

/-- Transport the prepared source closure, deriving intermediate signature
    and value premises from preservation rather than assuming them. -/
theorem callee_reorg_preserving_source
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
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
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env} {θ : SymbolId → SymbolId}
    (hD : D.WellFormed)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    {ν : SymbolId → SymbolId} {imported protectedSymbols : Finset SymbolId}
    (hD : D.WellFormed) (hnd : f_d.typeVars.Nodup)
    (hlenτ : f_d.typeVars.length = τs.length)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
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
