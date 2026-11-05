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
    {Ω Ω' : Env} {p : BC.Place} {τ : BC.Value}
    (h : UpdateViewPlace D Δ Γ Ω p τ Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases h with
  | place hf hl hv hw =>
      exact write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hf) hw

theorem finish_constructor_caller_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC (Γ.extend Ω₁.hidden []) η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC := by
  obtain ⟨η, hr₁, hs₁, hbelow⟩ := h.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η hbelow (hready.mono (BC.Ctx.Le.extend_nil Γ _))
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ :=
    hwfinal.visible_current_constructor_refines hinv₁ hfind₁ hr₁ hs₁
      hready hacc hD hT hc hex hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, houtputs.trans hbc,
    (congrArg Env.toBC hout).trans (preparation_caller_image h)⟩


/-- The actual selected Match refinement has the original caller BC image.
Shared access may alter caller representation during preparation; its final
current-view write is nevertheless at the original current-frame variable. -/
theorem refinePlace_caller_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs ζ φ) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs [])) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC := by
  rcases updateViewPlace_construction hD hinv hacc hT hex hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, π_w, w, hfind, hwrite⟩ := hphysical.refines hT hex hinv
    have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
    exact ⟨Ω_l, hr, hi, he, congrArg Env.toBC hout⟩
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_read_selfref hread
    have hστ : BC.SharedSubtype D Δ.toBC Γ τ₀ σ := hlocal.2.1.mono (BC.Ctx.Le.extend_nil Γ _)
    have hacc_w : BC.Access Γ (.shrBorrow (some α₀) σ) (.deref :: Q) .immut
        (.adt T αs τs) (.deref :: Pi_b) :=
      .derefSharedBorrow rfl rfl rfl (Or.inl rfl) hacc_b
    have hview_w : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl rfl) hστ
    have hal_w : BC.Value.AllValidLifetimes Γ (.shrBorrow (some α₀) σ) :=
      (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨BC.LftLiveOptV_free.mpr hal.1, hal.2.2.2⟩)
    obtain ⟨v, π', hpe, hview, hlv⟩ :=
      placeEval_shared_subtype hwf hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _
        hview_w (.deref :: Q) rfl (.shrBorrow (some α₀) σ) rfl
        π_b π_b hal hal_w hread
    obtain ⟨c', cons', αs', τs', vs', π'', ηs', ζ', φ', hc, hpe₀', hrel⟩ :=
      hpe.normalize_adt_aux Ω.loanSet.card hwf hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
    have hpe' := hpe₀'.changeCtx_of_ne_deref (Γ' := Γ.extend Ω.hidden [])
      (fun _ h => by cases h)
    obtain ⟨heq, hrest⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
    cases heq
    have hview_i : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
      .shrBorrow rfl rfl (.refl rfl) (.refl rfl)
    have hal_i : BC.Value.AllValidLifetimes Γ (.shrBorrow (some α₀) τ₀) :=
      (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨BC.LftLiveOptV_free.mpr hal.1, hal.2.1⟩)
    have hw_i : BC.Value.WellFormedV D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
      BC.Value.WellFormedV.shrBorrow_iff.mpr ⟨hlocal.2.2.1.toV, BC.LftVar.LC_ofOpt [] (some α₀)⟩
    have hbelow : BC.SharedSubtype D Δ.toBC Γ
        (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
      .shrBorrow (α := some α₀) (β := some α₀) rfl rfl (.refl rfl) hστ
    have hwrite_w : BC.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
        (.cons T c τs (T_d.fieldTypes c αs τs [])) (.shrBorrow (some α₀) σ') :=
      .derefShrBorrow (α := some α₀) rfl rfl rfl hwr_b
    obtain ⟨Ω₁, w, η, hprep, hrw, hvw, hη₀, hη, hvalid, hfrozen, hctor⟩ :=
      shared_access_preparation hinv hread hview_i hw_i hal_i hal_w
        hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hex hpe' hwrite_w
    obtain ⟨τ₁, hr₁, hs₁, hbelow₁⟩ := hprep.visible_shared_spine hread hspine
    have heq := hrw.det hr₁
    cases heq
    have hinv₁ := hprep.refinement.preserves hinv
    have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
      simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
    have hwhole := hvw.trans hwf₁.declsWf
      (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
    have hready := hwhole.shrBorrow_components.2
    have hσ' : σ'.AllValidLifetimes Γ := by
      have hacc' := hacc_b
      rw [coeLft_eq_map] at hacc'
      have hleaf := hacc'.wellFormed hlocal.2.2.2.toL
      obtain ⟨Td, hd, hlenα, -⟩ := (BC.Value.WellFormedL.adt_iff.mp hleaf).1
      obtain rfl := hT.unique hd
      exact (hacc'.write_constructor_refinement hD hT hc
        (by simpa only [List.length_map] using hlenα.symm) hex hwr_b hal.2.2.2 hlocal.2.2.2).2
    have hal₁ := hwf₁.allLive_read_selfref hr₁
    have hwτ₁ := (Env.wellFormed_read_at hwf₁.bindingsWf hr₁ hwf₁.declsWf).2.2.1
    have hwσ' := hready.wf_fwd hwf₁.declsWf hwτ₁
    have hreadyH := BC.SharedSubtype.extend_nil_of_valid (X := Ω₁.hidden) hwf₁.declsWf
      hal₁.2.1 hσ' hwτ₁.toL (BC.Value.WellFormed.closed _ hwτ₁)
      (BC.Value.WellFormed.closed _ hwσ') hready
    apply finish_constructor_caller_image hprep hinv hfind hread hspine
      hacc_b hD hT hc hex hwr_b ⟨τ₁, hr₁, hreadyH⟩
    intro initial hbelow hready
    obtain ⟨selected, hbc, hw⟩ := hcont initial hbelow hready
    exact ⟨selected, hw, hbc⟩

end BorrowCheck.LLBCA.Call

end
