module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Expand the initial annotation of a shared borrow so that it admits the
    program projections. The borrow's well-formedness only relates `τ₀` to `σ`
    by extended subtyping (`shared-exists(α₀)`), whose views may instantiate
    existential lifetimes; such views have no plain expansion, so the plain
    shared bound `hsub` is taken as a hypothesis, as in
    `shared_access_preparation_supported`. -/
theorem prepare_initial_access_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ))
    (hsub : BC.SharedSubtype D Δ.toBC Γ τ₀ σ)
    (ha : BC.Access Γ σ Q .immut (.adt T αs τs) Pi) :
    ∃ Ω₁ expanded leaf Pi₀,
      SupportedInitialPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ π_b (.shrBorrow ℓ α₀ expanded α σ) ∧
      BC.SharedSubtype D Δ.toBC Γ expanded τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ expanded ∧
      BC.Access Γ expanded Q .immut leaf Pi₀ ∧
      BC.SharedSubtype D Δ.toBC Γ leaf (.adt T αs τs) ∧
      (∀ Ξ, τ₀.AllValidLifetimes Ξ → expanded.AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ τ₀ → BCValueAllFrozenDeep Ξ expanded) ∧
      BC.WriteRelated D Δ.toBC Γ expanded Pi₀ σ Pi ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
  obtain ⟨π_l, vis, β, v_l, hloan, hle, hvU⟩ := hwf.sbToSl hr
  have hr_p := hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))
  have hall := hwf.allLive_of_envRead hr
  have hsatΓ : Value.SatBelowMode Γ ∅ (.sharedExists (some α₀)) v_l ∧
      Value.SatBelow Γ Γ.hidden (.sharedExists (some α₀)) v_l := by
    /- TODO(exadt-w3): S-ADT. The linked shared loan's content `v_l` is seen in
       `shared-exists(α₀)`; the shared view of `sb_to_sl` holds up to the saturation of the hidden
       constraints, and `SharedSubtypeVT.trans` needs `shared_hidden_constraints(Γ,
       shared-exists(α₀), v_l)` in `Γ` (`α₀ ≤ η` for the hidden `η` of its folded ADT values):
       the hidden constraints of `v_l` below `α₀` in `Γ` itself, which `sb_to_sl` does not record
       and which no saturation of `Γ` provides at this point. -/
    exact sorry
  have hv := hvU.here hw.2.2.1 hsatΓ.2
  have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
    hwf.accessCoherent hinv.borrowDepAcyclic
      ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun ρ hρ hd => by
        cases hρ
        exact hd.not_live hall.1⟩ hr_p hv
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel⟩ :=
    hsub.initial_access hwf.declsWf hw.2.2.1 hall.2.1 hco
      hall.2.2.2 ha
  have hv' := SharedSubtypeVT.trans (BC.ExtSubtypeMode.isShared_sharedExists _) hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf hr_p hwf.declsWf) (Γs := Γ)
    hsatΓ.1.shc hv
    (BC.SharedSubtype.toExt (BC.ExtSubtypeMode.isShared_sharedExists _) he)
  have hlink : (Value.shrBorrow ℓ α₀ expanded α σ).SharedBorrowLinked D Δ Γ Ω := by
    intro R id γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_l, vis, β, v_l, hloan, hle,
      SharedSubtypeVT.UpToSat.ofStrict hwf.declsWf (BC.ExtSubtypeMode.isShared_sharedExists _) hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists (new := .shrBorrow ℓ α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hb hl hf hlink
  have hprep : SupportedInitialPreparation D Δ Γ Ω Ω₁ :=
    ⟨⟨href, hwrite.initialViews_at hr hb, hwrite.curFrame_bindings_length⟩,
      initial_write_support hl hf hr hwrite⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ α₀ expanded α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  have hi := href.preserves hinv
  exact ⟨Ω₁, expanded, leaf, Pi₀, hprep, hr₁, hb, he, ha₀, hs, hl, hf, hwriteRel,
    hi, hprep.toBC_eq⟩

end BorrowCheck.LLBCA.Call
