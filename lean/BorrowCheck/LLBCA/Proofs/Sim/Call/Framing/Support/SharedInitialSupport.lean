module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem prepare_constructor_initial_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b pre π : Path} {ℓ : LoanId} {P_b : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {σ : BC.Value} {T : String} {T_d : BC.TypeDecl}
    {c : Nat} {cons : Bool} {αs : List (Option Lifetime)}
    {αs_a : Option (List (Option Lifetime))}
    {τs τs_a : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hread : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ))
    (hselected : PlaceEval Γ Ω pre (.shrBorrow ℓ P_b α₀ (.adt T αs τs) α σ)
      [.deref] .immut (.adt T c cons αs_a τs_a vs) π) :
    ∃ Ω', SupportedInitialPreparation D Δ Γ S Ω Ω' ∧
      EnvRead Ω' π_b (.shrBorrow ℓ P_b α₀
        (.cons T c τs (T_d.fieldTypes c αs τs)) α σ) ∧
      Env.SimInvariant D Δ Γ S [] Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
  have hrefl : BC.SharedSubtype D Δ.toBC Γ (.adt T αs τs) (.adt T αs τs) := .refl rfl
  obtain ⟨hbelow, hcommon, hlive⟩ :=
    hrefl.constructor_common_refinement_of_subtype hwf.declsWf hT hc hlocal.2.2.1
  have hfrozen (Ξ : BC.LftCtx) := BCValueAllFrozenDeep.constructor
    (Γ := Ξ) hwf.declsWf hT hc hlocal.2.2.1
  have hlink : (Value.shrBorrow ℓ P_b α₀
      (.cons T c τs (T_d.fieldTypes c αs τs)) α σ).SharedBorrowLinked D Δ Γ S Ω :=
    hwf.shared_borrow_constructor_link hinv.borrowDepAcyclic hT hread hselected
  obtain ⟨Ω', hwrite⟩ := hread.write_exists
    (new := .shrBorrow ℓ P_b α₀ (.cons T c τs (T_d.fieldTypes c αs τs)) α σ)
  have href := hwrite.initialRefine hinv hread hbelow hlive (hfrozen Γ) hlink
  have hprep : SupportedInitialPreparation D Δ Γ S Ω Ω' :=
    ⟨⟨href, hwrite.initialViews_at hread
        (ResolvedSharedSubtype.of_sharedSubtype_target hwf.declsWf hbelow hlocal.2.2.1),
        hwrite.curFrame_bindings_length⟩,
      initial_write_support hlive hfrozen hread hwrite⟩
  have hread' : EnvRead Ω' π_b (.shrBorrow ℓ P_b α₀
      (.cons T c τs (T_d.fieldTypes c αs τs)) α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  exact ⟨Ω', hprep, hread', href.preserves hinv⟩

theorem prepare_initial_access_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {P_b Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ S [] Ω)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ P_b α₀ τ₀ α σ))
    (ha : BC.Access Γ σ Q .immut (.adt T αs τs) Pi) :
    ∃ Ω₁ expanded leaf Pi₀,
      SupportedInitialPreparation D Δ Γ S Ω Ω₁ ∧
      EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) ∧
      BC.SharedSubtype D Δ.toBC Γ expanded τ₀ ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ expanded ∧
      BC.Access Γ expanded Q .immut leaf Pi₀ ∧
      BC.SharedSubtype D Δ.toBC Γ leaf (.adt T αs τs) ∧
      (∀ Ξ, τ₀.AllValidLifetimes Ξ → expanded.AllValidLifetimes Ξ) ∧
      (∀ Ξ, BCValueAllFrozenDeep Ξ τ₀ → BCValueAllFrozenDeep Ξ expanded) ∧
      BC.WriteRelated D Δ.toBC Γ expanded Pi₀ σ Pi ∧
      Env.SimInvariant D Δ Γ S [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ S Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hw := Env.wellFormed_read_at hwf.bindingsWf hr
  obtain ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv⟩ := hwf.sbToSl hr
  obtain ⟨ρ_p, hr_p⟩ :=
    hp.envRead_output (hloan.append (Read.shrLoan rfl rfl (.base rfl rfl)))
  have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr_p hv
  have hall := hwf.allLive_of_envRead hr
  -- S-migration blocker: `Value.WellFormed` of a shared borrow now retains only the
  -- resolved bound `ResolvedSharedSubtype … S τ₀ σ` (approved ValueWF change); the raw
  -- `BC.SharedSubtype τ₀ σ` consumed by `SharedSubtype.initial_access` is not derivable
  -- from the invariant when `τ₀` contains a guard-known `ifThenElse`.  This auxiliary
  -- has no callers; restating it over `S.resolve τ₀` (or retiring it) is an owner decision.
  have hraw : BC.SharedSubtype D Δ.toBC Γ τ₀ σ := sorry
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel⟩ :=
    hraw.initial_access hwf.declsWf hw.2.2.1 hall.2.1 hco hall.2.2.2 ha
  have hv' := SharedSubtypeVT.trans hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf hr_p) hv he
  have hlink : (Value.shrBorrow ℓ P_b α₀ expanded α σ).SharedBorrowLinked D Δ Γ S Ω := by
    intro R id P γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_l, π_p, vis, β, v_l, v_p, hloan, hle, hp, hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists (new := .shrBorrow ℓ P_b α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hb hl (hf Γ) hlink
  have hprep : SupportedInitialPreparation D Δ Γ S Ω Ω₁ :=
    ⟨⟨href, hwrite.initialViews_at hr
      (ResolvedSharedSubtype.of_sharedSubtype_target hwf.declsWf hb hw.2.2.1), hwrite.curFrame_bindings_length⟩,
      initial_write_support hl hf hr hwrite⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ P_b α₀ expanded α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  have hi := href.preserves hinv
  exact ⟨Ω₁, expanded, leaf, Pi₀, hprep, hr₁, hb, he, ha₀, hs, hl, hf, hwriteRel,
    hi, hprep.toBC_eq⟩

end BorrowCheck.LLBCA.Call
