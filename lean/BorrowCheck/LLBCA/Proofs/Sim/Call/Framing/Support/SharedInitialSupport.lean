module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem prepare_initial_access_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π_b : Path} {ℓ : LoanId} {Q : Projs} {α₀ : Lifetime}
    {α : Option Lifetime} {τ₀ σ : BC.Value} {Pi : BC.PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ))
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
  obtain ⟨π_l, vis, β, v_l, hloan, hle, hv⟩ := hwf.sbToSl hr
  have hr_p := hloan.append (Read.shrLoan rfl rfl (.base rfl rfl))
  have hco : BC.AccessCoherent D Δ.toBC Γ τ₀ :=
    hwf.accessCoherent hinv.borrowDepAcyclic hr_p hv
  have hall := hwf.allLive_read_selfref hr
  obtain ⟨expanded, leaf, Pi₀, hb, he, ha₀, hs, hl, hf, hwriteRel⟩ :=
    (hw.2.1.mono (BC.Ctx.Le.extend_nil Γ _)).initial_access hwf.declsWf hw.2.2.1 hall.2.1 hco
      hall.2.2.2 ha
  have hwexp := hb.wf_bwd hwf.declsWf hw.2.2.1
  have hbH : BC.SharedSubtype D Δ.toBC (Γ.extend Ω.hidden []) expanded τ₀ :=
    BC.SharedSubtype.extend_nil_of_valid hwf.declsWf (hl Γ hall.2.1) hall.2.1 hwexp.toL
      (BC.Value.WellFormed.closed _ hwexp) (BC.Value.WellFormed.closed _ hw.2.2.1) hb
  have heH : BC.SharedSubtype D Δ.toBC (Γ.extend Ω.hidden []) τ₀ expanded :=
    BC.SharedSubtype.extend_nil_of_valid hwf.declsWf hall.2.1 (hl Γ hall.2.1) hw.2.2.1.toL
      (BC.Value.WellFormed.closed _ hw.2.2.1) (BC.Value.WellFormed.closed _ hwexp) he
  obtain ⟨π_lH, visH, βH, v_lH, hloanH, hleH, hvH⟩ := hwf.sbToSlH hr
  have hv' := SharedSubtypeVT.trans hwf.declsWf
    (Env.wellFormed_read_at hwf.bindingsWf
      (hloanH.append (Read.shrLoan rfl rfl (.base rfl rfl))) hwf.declsWf) hvH heH
  have hlink : (Value.shrBorrow ℓ α₀ expanded α σ).SharedBorrowLinked D Δ
      (Γ.extend Ω.hidden []) Ω := by
    intro R id γ₀ initial γ current hread
    obtain ⟨hR, heq⟩ := hread.shrBorrow_eq
    cases heq
    exact ⟨π_lH, visH, βH, v_lH, hloanH, hleH, hv'⟩
  obtain ⟨Ω₁, hwrite⟩ := hr.write_exists (new := .shrBorrow ℓ α₀ expanded α σ)
  have href := hwrite.initialRefine hinv hr hbH hl (hf _) hlink
  have hprep : SupportedInitialPreparation D Δ Γ Ω Ω₁ :=
    ⟨⟨href, hwrite.initialViews_at hr hb, hwrite.curFrame_bindings_length⟩,
      initial_write_support hl hf hr hwrite⟩
  have hr₁ : EnvRead Ω₁ π_b (.shrBorrow ℓ α₀ expanded α σ) := by
    simpa only [List.append_nil] using hwrite.read_append.mpr (Read.base rfl rfl)
  have hi := href.preserves hinv
  exact ⟨Ω₁, expanded, leaf, Pi₀, hprep, hr₁, hb, he, ha₀, hs, hl, hf, hwriteRel,
    hi, hprep.toBC_eq⟩

end BorrowCheck.LLBCA.Call
