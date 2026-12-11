module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinePlace


@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem update_outFrames_current (Ω : Env) (i : Nat) (v : Value)
    (hi : i < Ω.curFrame.bindings.length) :
    (Ω.update i v).outFrames = Ω.outFrames := by
  cases Ω with
  | mk es =>
      induction es generalizing i with
      | nil => simp [Env.curFrame, Env.bindings] at hi
      | cons e es ih =>
          cases e with
          | frame => simp [Env.curFrame, Env.bindings] at hi
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  exact ih i (by simpa [Env.curFrame, Env.bindings] using hi)

theorem write_outFrames_current {Ω Ω' : Env} {π : Path} {v : Value}
    (hi : π.pos < Ω.curFrame.bindings.length) (hw : EnvWrite Ω π v Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases hw with
  | base hl hv he =>
      subst Ω'
      exact update_outFrames_current _ _ _ hi

theorem updateViewPlace_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {τ : BC.Ty}
    (h : UpdateViewPlace D Δ Γ Ω p τ Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases h with
  | place hf hl hv hw =>
      exact write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hf) hw

theorem finish_constructor_caller_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω₁) η τ')
    (hchosen : ∀ η,
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC := by
  obtain ⟨η, hr₁, hs₁⟩ := h.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ :=
    hwfinal.visible_current_constructor_refines hinv₁ hfind₁ hr₁ hs₁
      hready hacc hT hc hex hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, houtputs.trans hbc,
    (congrArg Env.toBC hout).trans (preparation_caller_image h)⟩


/-- The actual selected Match refinement has the original caller BC image.
Shared access may alter caller representation during preparation; its final
current-view write is nevertheless at the original current-frame variable. -/
theorem refinePlace_caller_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option AdtHeader}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs ζ φ) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC := by
  rcases updateViewPlace_constructionF hD hinv hacc hT hex hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, π_w, w, hfind, hwrite⟩ := hphysical.refines hT hex hinv
    have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
    exact ⟨Ω_l, hr, hi, he, congrArg Env.toBC hout⟩
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_read hread
    have hστ : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ := hlocal.2.1
    have hacc_w : BC.Ty.PlaceProj (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) (.deref :: Q)
        .immut (.adt T αs τs) (.deref :: Pi_b) :=
      .derefShrBorrowOld rfl rfl rfl (Or.inl rfl)
        (hhw.visibleSpine_access hfind hspine hread hacc_b)
    have hview_w : SharedSubtypeVT D Δ (Env.hctx Γ Ω)
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl) hστ
    have hal_w : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) :=
      (BC.Ty.ValidLifetimes.ofUnfoldStep
        ⟨BC.LftValidV_free.mpr (Env.extend_live_subset_hctx Γ Ω _ hal.1),
          BC.Ty.ValidLifetimes.monoLive (Env.extend_live_subset_hctx Γ Ω) hal.2.2.2⟩)
    obtain ⟨v, π', hpe, hview, hlv⟩ :=
      placeEval_shared_subtype_hctx hwf
        hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _ hview_w π_b π_b hal_w hread
    obtain ⟨c', cons', αs', τs', vs', π'', ηs', ζ', φ', hc, hpe', -⟩ | ⟨c', τs', vs', V', π'', hc, hpe', -⟩ :=
      hpe.normalize_adt_aux_hctx Ω.loanSet.card hwf (BC.Ctx.Le.refl _)
        (fun h => hwf.allLive_read_hctx h)
        hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
    case inr =>
      exact (Place.adt_variants_absurd hwf.toWellFormed hpl (hlift _ _ hpe')).elim
    obtain ⟨heq, -⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
    cases heq
    have hview_i : SharedSubtypeVT D Δ (Env.hctx Γ Ω)
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
      .shrBorrow rfl rfl (.refl) (.refl)
    have hal_i :
        BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.shrBorrow (some α₀) τ₀) :=
      (BC.Ty.ValidLifetimes.ofUnfoldStep
        ⟨BC.LftValidV_free.mpr (Env.extend_live_subset_hctx Γ Ω _ hal.1),
          BC.Ty.ValidLifetimes.monoLive (Env.extend_live_subset_hctx Γ Ω) hal.2.1⟩)
    have hw_i : BC.Ty.WellFormedV D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
      BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hlocal.2.2.1.toV, BC.LftVar.LC_ofOpt [] (some α₀)⟩
    have hbelow : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω)
        (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
      .shrBorrow (α := some α₀) (β := some α₀) rfl rfl (.refl) hστ
    have hwrite_w : BC.Ty.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
        (.cons T c τs (T_d.fieldTypes c αs τs)) (.shrBorrow (some α₀) σ') :=
      .shrBorrow (α := some α₀) rfl rfl rfl hwr_b
    obtain ⟨Ω₁, w, η, hprep, hrw, hvw, -, hη, -, -, -⟩ :=
      shared_access_preparation hinv hread hview_i hw_i hal_i hal_w
        hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hex hpe' hwrite_w
    obtain ⟨τ₁, hr₁, -⟩ := hprep.visible_shared_spine hread hspine
    have heq := hrw.det hr₁
    cases heq
    have hinv₁ := hprep.refinement.preserves hinv
    have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
      simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
    have hwhole := hvw.trans hwf₁.declsWf
      (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
    have hreadyH :=
      (hwhole.shrBorrow_components (Env.extend_live_subset_hctx Γ Ω _ hal.1)).2
    simp only [← hprep.refinement.hctx_eq hwf₁.declsWf] at hreadyH
    apply finish_constructor_caller_image hprep hinv hfind hread hspine
      hacc_b hT hc hex hwr_b ⟨τ₁, hr₁, hreadyH⟩
    intro initial
    obtain ⟨selected, hbc, hw⟩ := hcont initial
    exact ⟨selected, hw, hbc⟩

end BorrowCheck.LLBCA.Call

end
