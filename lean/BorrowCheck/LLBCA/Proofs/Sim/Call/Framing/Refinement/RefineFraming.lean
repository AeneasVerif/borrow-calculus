module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PreparationCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryPrep297


@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem physical_view_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (h : PhysicalViewUpdatePlaceResultF D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨π, w, Ω_l, ⟨hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc, hfk, hrk, hak, hbot⟩, hff, hvis, hhdr⟩ := h
  have hwfBC := hwfw.toBC
  rw [htow] at hwfBC
  simp only [BC.Ty.WellFormedL] at hwfBC
  obtain ⟨T_d', hT', -, hc, -⟩ := hwfBC.2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hwfold := hwf.toBC
  rw [hto] at hwfold
  simp only [BC.Ty.WellFormedL] at hwfold
  obtain ⟨⟨T_d', hT', hα, harity⟩, -⟩ := hwfold
  cases hT'.unique hT
  have hback : ∀ (Ξ : BC.LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Ξ Α w.toBC v.toBC := by
    intro Ξ Α
    rw [htow, hto]
    exact .consAdtOld rfl (by rw [coeLft_eq_map]) hT
      (by simpa only [coeLft_eq_map, List.length_map] using hα.symm) rfl (fun j hj => .refl)
      hc rfl rfl (fun i hi => .refl) harity.symm hex
  have hlft : w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
    rw [htow, hto, coeLft_eq_map]
    exact BC.Ty.cons_fieldTypes_lifetimes_subset
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hkept := Value.ForgetKept.of_foldsKept (ad := false) hwfΩ.declsWf hfk hback hhdr hwf
    (hwfw.to_allowDead hwfΩ.declsWf) halw (fun η hη => hr.hiddenLive_hctx _ η (hsub.hidden_subset η hη))
  have hi :=
    hwrite.retarget_preservesOn hinv hfind hphysical hsub hkept hrk hback hwfw halw hmb hsb hlft
      hbot hak hff hvis
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hkept hrk hback hwfw halw hmb hsb
    (EnvWrite.physicalHidden_selfref hinv hfind hphysical hsub hlft)
    (by simpa only [Env.consAnonList_nil] using hinv.varFrozen) hbot hak hff hvis
  have hnoVar : PathElem.var ∉ π.projs := by
    cases hr with
    | base hl hread => exact writeRead_no_var (hphysical _ hl)
  have hv := write_subtype_var_frozen_no_var hvars hr hwrite hnoVar hsub
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω_l, href, hi, hbc, hv, hframe,
    fun _ _ _ => href.killCarry_of_outFrames hwfΩ.declsWf hout,
    /- round m342B: the refinement keeps the frames below, the hidden lifetimes and the anchor
       pairs -/
    fun _ => Env.RCarryF_m297A.of_outFrames hout
      (fun q hq => (href.anchors_iff hwfΩ.declsWf q).mp hq)
      (fun a ha => by rwa [href.hidden_eq] at ha)
      (Env.hctx_le_of_anchors (fun a ha => by rwa [href.hidden_eq] at ha)
        fun q hq => (href.anchors_iff hwfΩ.declsWf q).mpr hq)⟩

theorem physical_view_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (h : PhysicalViewUpdatePlaceResultF D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ BCEnvSkel Ω_l.outFrames.toBC = BCEnvSkel Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf, -⟩ :=
    physical_view_frameTransport hT hex hinv hvars h
  exact ⟨Ω_l, he, hi, hb, hf.toBC_skel, hv, hf.outerFramesFrozen houter⟩

theorem finish_constructor_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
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
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨η, hr₁, hs₁⟩ := h.preparation.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.preparation.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hi⟩ := hwfinal.visible_current_constructor_refines hinv₁
    hfind₁ hr₁ hs₁ hready hacc hT hc hex hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  have hv := write_var_frozen_no_var (h.support.payloads Γ₀ hvars) hwfinal hnoVar
    (by intro Q name w hread; obtain ⟨he, hv⟩ := hread.shrBorrow_eq; cases hv)
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact (preparation_frameTransport h).outFrames
  exact ⟨Ω_l, h.refinement.trans href, hi, houtputs.trans hbc, hv, hframe,
    fun _ _ _ => (h.preparation.killCarry hinv).trans
      (href.killCarry_of_outFrames hinv.core.wellFormedAndLive.declsWf hout),
    /- round m342B: the match preparation (`MatchPreparation.rCarryF_m297A`), then the
       refinement keeping the frames below -/
    fun _ => (MatchPreparation.rCarryF_m297A h.preparation hinv).trans
      (Env.RCarryF_m297A.of_outFrames hout
        (fun q hq => (href.anchors_iff hinv₁.core.wellFormedAndLive.declsWf q).mp hq)
        (fun a ha => by rwa [href.hidden_eq] at ha)
        (Env.hctx_le_of_anchors (fun a ha => by rwa [href.hidden_eq] at ha)
          fun q hq => (href.anchors_iff hinv₁.core.wellFormedAndLive.declsWf q).mpr hq))⟩

theorem finish_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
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
      Ω_l.toBC = Ω_c ∧ BCEnvSkel Ω_l.outFrames.toBC = BCEnvSkel Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf, -⟩ :=
    finish_constructor_frameTransport h hinv hvars hfind hnoVar hr hs
      hacc hT hc hex hwr hready hchosen
  exact ⟨Ω_l, he, hi, hb, hf.toBC_skel, hv, hf.outerFramesFrozen houter⟩

/-- Actual arbitrary Match preserves a complete caller-tail transport
certificate; no original older-frame frozen condition is assumed. -/
theorem refinePlace_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option AdtHeader}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs ζ φ) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  rcases updateViewPlace_constructionF hD hinv hacc hT hex hpl hwr with hphysical | hshared
  · exact physical_view_frameTransport hT hex hinv hvars hphysical
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hnoVar : PathElem.var ∉ π_b.projs := by
      cases hread with
      | base hl hr => exact writeRead_no_var (hphysical _ hl)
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
    obtain ⟨c', cons', αs', τs', vs', π'', ηs', ζ', φ', hc, hpe', -⟩ :=
      hpe.normalize_adt_aux_hctx Ω.loanSet.card hwf (BC.Ctx.Le.refl _)
        (fun h => hwf.allLive_read_hctx h)
        hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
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
      shared_access_preparation_supported hinv hread hview_i hw_i hal_i hal_w
        hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hex hpe' hwrite_w
    obtain ⟨τ₁, hr₁, -⟩ := hprep.preparation.visible_shared_spine hread hspine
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
    apply finish_constructor_frameTransport hprep hinv hvars hfind hnoVar
      hread hspine hacc_b hT hc hex hwr_b ⟨τ₁, hr₁, hreadyH⟩
    intro initial
    obtain ⟨selected, hbc, hw⟩ := hcont initial
    exact ⟨selected, hw, hbc⟩

/-- Full arbitrary Match realization, including shared/cyclic preparation,
with exact caller image and original-context payload/older-frame provenance. -/
theorem refinePlace_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option AdtHeader}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs ζ φ) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ BCEnvSkel Ω_l.outFrames.toBC = BCEnvSkel Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf, -⟩ :=
    refinePlace_frameTransport hD hinv hvars hacc hT hex hpl hwr
  exact ⟨Ω_l, he, hi, hb, hf.toBC_skel, hv, hf.outerFramesFrozen houter⟩

end BorrowCheck.LLBCA.Call
