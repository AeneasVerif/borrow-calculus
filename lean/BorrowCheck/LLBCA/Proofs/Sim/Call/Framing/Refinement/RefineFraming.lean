module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlaceAgreementVariants

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A completed physical view update whose new leaf image is below the old
    one (in every context) is a checked refinement preserving the invariant,
    with the exact chosen BC environment and frozen variables. -/
theorem physical_frameTransport_of_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {τ_p τ_n : BC.Ty}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v τ_p τ_n Ω_c)
    (hback : ∀ (Ξ : BC.LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC Ξ Α τ_n τ_p) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨π, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc⟩ := h
  have hback' : ∀ (Ξ : BC.LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Ξ Α w.toBC v.toBC := by
    intro Ξ Α
    rw [htow, hto]
    exact hback Ξ Α
  have hi :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback' hwfw halw hmb hsb
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback' hwfw halw hmb hsb
  have hnoVar : PathElem.var ∉ π.projs := by
    cases hr with
    | base hl hread => exact writeRead_no_var (hphysical _ hl)
  have hv := write_subtype_var_frozen_no_var hvars hr hwrite hnoVar hsub
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω_l, href, hi, hbc, hv, hframe⟩

theorem physical_view_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨π, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc⟩ := h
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
  refine physical_frameTransport_of_back hinv hvars
    ⟨π, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
      halw, hwfw, hml, hmb, hsb, hwrite, hbc⟩ ?_
  intro Ξ Α
  exact .consAdtOld rfl (by rw [coeLft_eq_map]) hT
    (by simpa only [coeLft_eq_map, List.length_map] using hα.symm) rfl (fun j hj => .refl)
    hc rfl rfl (fun i hi => .refl) harity.symm

theorem physical_view_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    physical_view_frameTransport hT hinv hvars h
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

/-- `finish_constructor_frameTransport` for any match target. -/
theorem finish_target_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {τ_p τ_n : BC.Ty}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut τ_p Pi) (htgt : BC.Ty.MatchTarget T T_d c τ_p τ_n)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Ty.Write τ Pi τ_n τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨η, hr₁, hs₁, hbelow⟩ := h.preparation.visible_shared_spine hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η hbelow hready
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.preparation.write_visible_image hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hi⟩ := hwfinal.visible_current_target_refines hinv₁
    hfind₁ hr₁ hs₁ hready hacc htgt hT hc hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  have hv := write_var_frozen_no_var (h.support.payloads Γ₀ hvars) hwfinal hnoVar
    (by intro Q name w hread; obtain ⟨he, hv⟩ := hread.shrBorrow_eq; cases hv)
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact (preparation_frameTransport h).outFrames
  exact ⟨Ω_l, h.refinement.trans href, hi, houtputs.trans hbc, hv, hframe⟩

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
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  rw [coeLft_eq_map] at hacc
  exact finish_target_frameTransport h hinv hvars hfind hnoVar hr hs hacc
    (Or.inl ⟨αs, τs, rfl, rfl⟩) hT hc hwr hready hchosen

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
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    finish_constructor_frameTransport h hinv hvars hfind hnoVar hr hs
      hacc hT hc hwr hready hchosen
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

/-- Actual arbitrary Match preserves a complete caller-tail transport
certificate; no original older-frame frozen condition is assumed. -/
theorem refinePlace_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · exact physical_view_frameTransport hT hinv hvars hphysical
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hnoVar : PathElem.var ∉ π_b.projs := by
      cases hread with
      | base hl hr => exact writeRead_no_var (hphysical _ hl)
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_of_envRead hread
    have hacc_w : BC.Ty.PlaceProj Γ (.shrBorrow (some α₀) σ) (.deref :: Q) .immut
        (.adt T αs τs) (.deref :: Pi_b) :=
      .derefShrBorrow rfl rfl rfl hacc_b (Or.inl rfl)
    have hview_w : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl) hlocal.2.1
    have hal_w : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) σ) :=
      (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.2.2⟩)
    obtain ⟨v, π', hpe, hview, hlv⟩ :=
      placeEval_shared_subtype hwf hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _
        hview_w (.deref :: Q) rfl (.shrBorrow (some α₀) σ) rfl
        π_b π_b hal hal_w hread
    obtain ⟨c', cons', αs', τs', vs', π'', hc, hpe', hrel⟩ | ⟨c', τs', vs', V', π'', hc, hpe', -⟩ :=
      hpe.normalize_adt_aux Ω.loanSet.card hwf hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
    case inr =>
      exact (Place.adt_variants_absurd hwf.toWellFormed hpl (hlift _ _ hpe')).elim
    obtain ⟨heq, hrest⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
    cases heq
    have hview_i : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
      .shrBorrow rfl rfl (.refl) (.refl)
    have hal_i : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) τ₀) :=
      (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.1⟩)
    have hw_i : BC.Ty.WellFormedV D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
      BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hlocal.2.2.1.toV, BC.LftVar.LC_ofOpt [] (some α₀)⟩
    have hbelow : BC.SharedSubtype D Δ.toBC Γ
        (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
      .shrBorrow (α := some α₀) (β := some α₀) rfl rfl (.refl) hlocal.2.1
    have hwrite_w : BC.Ty.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
        (.cons T c τs (T_d.fieldTypes c αs τs)) (.shrBorrow (some α₀) σ') :=
      .shrBorrow (α := some α₀) rfl rfl rfl hwr_b
    obtain ⟨Ω₁, w, η, hprep, hrw, hvw, hη₀, hη, hvalid, hfrozen, hctor⟩ :=
      shared_access_preparation_supported hinv hread hview_i hw_i hal_i hal_w
        hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hpe' hwrite_w
    obtain ⟨τ₁, hr₁, hs₁, hbelow₁⟩ :=
      hprep.preparation.visible_shared_spine hread hspine
    have heq := hrw.det hr₁
    cases heq
    have hinv₁ := hprep.refinement.preserves hinv
    have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
      simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
    have hwhole := hvw.trans hwf₁.declsWf
      (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
    have hready := (hwhole.shrBorrow_components hal.1).2
    apply finish_constructor_frameTransport hprep hinv hvars hfind hnoVar
      hread hspine hacc_b hT hc hwr_b ⟨τ₁, hr₁, hready⟩
    intro initial hbelow hready
    obtain ⟨selected, hbc, hw⟩ := hcont initial hbelow hready
    exact ⟨selected, hw, hbc⟩

/-- A place holding a set of variants is never physically viewed at a folded
    ADT type (the BC view of a physical set of variants is a set of variants):
    its view update goes through a shared borrow. -/
theorem updateViewPlace_variants_shared {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {c : Nat} {αs : List (Option Lifetime)} {τs τs₀ : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {π_v : Path} {τ_n : BC.Ty}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hpl : Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v)
    (hwr : BC.Env.Write Ω.toBC π τ_n Ω_c) :
    SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.adt T αs τs) τ_n Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc trivial hwr with
    ⟨π_w, Α_w, w, hr, hfind, hphysical, hΑ, hwf, hal, hcyc, hto, hnsl, hnfml,
      ⟨π', hp⟩, hcont⟩ |
    hshared
  · exfalso
    subst Α_w
    apply Value.toBC_cases hto
    case adt =>
        intros
        rename_i hv hτ
        subst w
        exact hp.adt_variants_absurd hΩ.toWellFormed hpl
    case mutLoanHidden =>
        intros
        rename_i hv hτ
        have hh : w.HiddenMutLoan (.adt T αs τs) := ⟨_, _, _, _, _, hv, hτ.symm⟩
        exact hh.absurd hwf hal
    case cyclicMutLoanHidden =>
        intros
        rename_i hv hτ
        subst w
        exact hcyc.ne_cyclicMutLoan
    case shrLoanHidden =>
        intros
        rename_i hv hinner hτ
        subst w
        exact hnsl (by simp [Value.IsSharedLoan])
    case litUntagged | litHidden =>
        intros
        rename_i hv hτ
        cases hτ
    case litVisible | ifThenElseTrue | ifThenElseFalse =>
        intros
        rename_i hτ
        cases hτ
    case tuple =>
        intros
        rename_i hv hτ hlen hfields
        cases hτ
    case variants =>
        intros
        rename_i hv hτ
        cases hτ
    case var | box | mutLoanVisible | cyclicMutLoanVisible | mutBorrow
        | deadMutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | cons | bot
        | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
        | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
        intros
        rename_i hτ
        cases hτ
    case cyclicResLoanHidden =>
        intro ℓ β₀ β f ts current hv hτ
        subst w
        have hd := hwf.2.1 rfl
        exact fun _ => hd.not_live hal.2.1
    case resLoanHidden =>
        intro ℓ a₀ a p current b₀ b f ts hv hτ
        subst w
        exact ((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1
    case fnPtr =>
        intro f τs' τ_fn τ_fn_0 hv hτ
        subst w
        obtain ⟨n, C, τs_fn, τ_ret, rfl⟩ := hwf.fnPtr_shape
        cases hτ
  · exact hshared

/-- `refinePlace_frameTransport` when the matched place holds a set of variants
    (necessarily reached through a shared borrow). -/
theorem refinePlace_frameTransport_variants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs τs₀ : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hpl : Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
    hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ :=
    updateViewPlace_variants_shared hD hinv hacc hpl hwr
  have hnoVar : PathElem.var ∉ π_b.projs := by
    cases hread with
    | base hl hr => exact writeRead_no_var (hphysical _ hl)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
  have hal := hwf.allLive_of_envRead hread
  have hacc_w : BC.Ty.PlaceProj Γ (.shrBorrow (some α₀) σ) (.deref :: Q) .immut
      (.adt T αs τs) (.deref :: Pi_b) :=
    .derefShrBorrow rfl rfl rfl hacc_b (Or.inl rfl)
  have hview_w : SharedSubtypeVT D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
    .shrBorrow rfl rfl (.refl) hlocal.2.1
  have hal_w : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) σ) :=
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.2.2⟩)
  obtain ⟨v, π', hpe, hview, hlv⟩ :=
    placeEval_shared_subtype hwf hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _
      hview_w (.deref :: Q) rfl (.shrBorrow (some α₀) σ) rfl
      π_b π_b hal hal_w hread
  obtain ⟨c', cons', αs', τs', vs', π'', -, hpe', -⟩ | ⟨c', τs', vs', V', π'', -, hpe', -⟩ :=
    hpe.normalize_adt_aux Ω.loanSet.card hwf hinv.borrowDepAcyclic
      (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
      hread hview hlv Env.ZeroReach.empty
  · exact ((hlift _ _ hpe').adt_variants_absurd hwf.toWellFormed hpl).elim
  obtain ⟨heq, -⟩ := (hlift _ _ hpe').variants_agree hwf.toWellFormed hpl
  cases heq
  have hview_i : SharedSubtypeVT D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
    .shrBorrow rfl rfl (.refl) (.refl)
  have hal_i : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) τ₀) :=
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.1⟩)
  have hw_i : BC.Ty.WellFormedV D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
    BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hlocal.2.2.1.toV, BC.LftVar.LC_ofOpt [] (some α₀)⟩
  have hbelow : BC.SharedSubtype D Δ.toBC Γ
      (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
    .shrBorrow (α := some α₀) (β := some α₀) rfl rfl (.refl) hlocal.2.1
  have hwrite_w : BC.Ty.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
      (.cons T c τs (T_d.fieldTypes c αs τs)) (.shrBorrow (some α₀) σ') :=
    .shrBorrow (α := some α₀) rfl rfl rfl hwr_b
  obtain ⟨Ω₁, w, η, hprep, hrw, hvw, hη₀, hη, hvalid, hfrozen, hctor⟩ :=
    shared_access_preparation_supported_leaf hinv hread hview_i hw_i hal_i hal_w
      hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hpe' (Or.inr ⟨_, _, _, rfl⟩)
      hwrite_w
  obtain ⟨τ₁, hr₁, hs₁, hbelow₁⟩ :=
    hprep.preparation.visible_shared_spine hread hspine
  have heq := hrw.det hr₁
  cases heq
  have hinv₁ := hprep.refinement.preserves hinv
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  have hwhole := hvw.trans hwf₁.declsWf
    (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
  have hready := (hwhole.shrBorrow_components hal.1).2
  apply finish_constructor_frameTransport hprep hinv hvars hfind hnoVar
    hread hspine hacc_b hT hc hwr_b ⟨τ₁, hr₁, hready⟩
  intro initial hbelow hready
  obtain ⟨selected, hbc, hw⟩ := hcont initial hbelow hready
  exact ⟨selected, hw, hbc⟩

/-- The physical branch of `Eval-Match-Variants`: the set of variants at the place
    becomes its constructor application (`Subtype-Variants-Cons`), whose image is
    below the old one (`cons_to_variants_set`). -/
theorem physical_variants_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {T : String} {c : Nat} {τs τs₀ : List BC.Ty}
    {W V : List (Option (List BC.Ty))} {υs : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hlk : BC.Variants.lookup W c = some υs)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p (.variants T c τs₀ vs V)
      (.variants T τs W) (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  refine physical_frameTransport_of_back hinv hvars h ?_
  obtain ⟨_, _, _, -, -, -, hwf, hto, -⟩ := h
  obtain ⟨-, ⟨T_d, hd, hn, hVwf, -⟩, -⟩ := hwf
  simp only [Value.toBC, BC.Ty.variants.injEq, true_and] at hto
  obtain ⟨rfl, rfl⟩ := hto
  have hlt := BC.Variants.lt_length_of_lookup hlk
  rw [List.length_set] at hlt
  rw [BC.Variants.lookup_set_self hlt] at hlk
  cases Option.some.inj hlk
  intro Ξ Α
  exact BC.SubtypeM.cons_to_variants_set hVwf hd hn

/-- The shared branch of `Eval-Match-Variants`: the BC access to the set of
    variants `W` stops at a shared borrow whose current view `σ` is accessed at
    `W` and written with `T.C_c⟨τs⟩ W(c)`; the shared match preparation at this
    target (`shared_access_preparation_supported_target`) gives the refined
    initial view of that borrow. -/
theorem refinePlace_frameTransport_variantsView
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τs υs : List BC.Ty}
    {W : List (Option (List BC.Ty))} {v : Value} {π_v : Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hT : D.HasTypeDecl T T_d) (hlk : BC.Variants.lookup W c = some υs)
    (hpl : Place Γ Ω p .immut v π_v)
    (hshape : (∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime))) (τs₀ : List BC.Ty)
        (vs : List Value), v = .adt T c cons αs₀ τs₀ vs) ∨
      ∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
        v = .variants T c τs₀ vs V)
    (hshared : SharedViewUpdatePlaceOutcome D Δ Γ Ω p (.variants T τs W)
      (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
    hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
  have hnoVar : PathElem.var ∉ π_b.projs := by
    cases hread with
    | base hl hr => exact writeRead_no_var (hphysical _ hl)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
  have hal := hwf.allLive_of_envRead hread
  have htgt : BC.Ty.MatchTarget T T_d c (.variants T τs W) (.cons T c τs υs) :=
    Or.inr ⟨τs, W, υs, rfl, hlk, rfl⟩
  have hc : c < T_d.constructors.length := by
    obtain ⟨-, ⟨T_d', hd, -, hlenV, -⟩, -⟩ :=
      BC.Ty.WellFormedL.variants_iff.mp (hacc_b.wellFormedWF hlocal.2.2.2).toL
    obtain rfl := hT.unique hd
    exact hlenV ▸ BC.Variants.lt_length_of_lookup hlk
  have hacc_w : BC.Ty.PlaceProj Γ (.shrBorrow (some α₀) σ) (.deref :: Q) .immut
      (.variants T τs W) (.deref :: Pi_b) :=
    .derefShrBorrow rfl rfl rfl hacc_b (Or.inl rfl)
  have hview_w : SharedSubtypeVT D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
    .shrBorrow rfl rfl (.refl) hlocal.2.1
  have hal_w : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) σ) :=
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.2.2⟩)
  obtain ⟨w₀, π', hpe, hview, hlv⟩ :=
    placeEval_shared_subtype hwf hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _
      hview_w (.deref :: Q) rfl (.shrBorrow (some α₀) σ) rfl
      π_b π_b hal hal_w hread
  obtain ⟨out, π'', hpe', hleaf⟩ : ∃ out π'', PlaceEval Γ Ω π_b (.shrBorrow ℓ α₀ τ₀ α σ)
      (.deref :: Q) .immut out π'' ∧ out.ConsLeaf T c := by
    rcases hpe.normalize_variants_aux Ω.loanSet.card hwf hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) (Or.inl rfl) hread hview hlv Env.ZeroReach.empty with
      ⟨c', μs, cons', αs', τs', vs', π'', -, hpe', -⟩ |
      ⟨c', μs, τs', vs', V', π'', -, hpe', -⟩
    · rcases hshape with ⟨cons, αs₀, τs₀, vs, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
      · obtain ⟨heq, -⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
        cases heq
        exact ⟨_, π'', hpe', Or.inl ⟨_, _, _, _, rfl⟩⟩
      · exact ((hlift _ _ hpe').adt_variants_absurd hwf.toWellFormed hpl).elim
    · rcases hshape with ⟨cons, αs₀, τs₀, vs, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
      · exact (hpl.adt_variants_absurd hwf.toWellFormed (hlift _ _ hpe')).elim
      · obtain ⟨heq, -⟩ := (hlift _ _ hpe').variants_agree hwf.toWellFormed hpl
        cases heq
        exact ⟨_, π'', hpe', Or.inr ⟨_, _, _, rfl⟩⟩
  have hview_i : SharedSubtypeVT D Δ Γ
      (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
    .shrBorrow rfl rfl (.refl) (.refl)
  have hal_i : BC.Ty.ValidLifetimes Γ (.shrBorrow (some α₀) τ₀) :=
    (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.1⟩)
  have hw_i : BC.Ty.WellFormedV D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
    BC.Ty.WellFormedV.shrBorrow_iff.mpr ⟨hlocal.2.2.1.toV, BC.LftVar.LC_ofOpt [] (some α₀)⟩
  have hbelow : BC.SharedSubtype D Δ.toBC Γ
      (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
    .shrBorrow (α := some α₀) (β := some α₀) rfl rfl (.refl) hlocal.2.1
  have hwrite_w : BC.Ty.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
      (.cons T c τs υs) (.shrBorrow (some α₀) σ') :=
    .shrBorrow (α := some α₀) rfl rfl rfl hwr_b
  obtain ⟨Ω₁, w, η, hprep, hrw, hvw, hη₀, hη, hvalid, hfrozen, hctor⟩ :=
    shared_access_preparation_supported_target hinv hread hview_i hw_i hal_i hal_w
      hbelow hacc_w htgt hT hc hpe' hleaf hwrite_w
  obtain ⟨τ₁, hr₁, hs₁, hbelow₁⟩ :=
    hprep.preparation.visible_shared_spine hread hspine
  have heq := hrw.det hr₁
  cases heq
  have hinv₁ := hprep.refinement.preserves hinv
  have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  have hwhole := hvw.trans hwf₁.declsWf
    (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
  have hready := (hwhole.shrBorrow_components hal.1).2
  apply finish_target_frameTransport hprep hinv hvars hfind hnoVar
    hread hspine hacc_b htgt hT hc hwr_b ⟨τ₁, hr₁, hready⟩
  intro initial hbelow hready
  obtain ⟨selected, hbc, hw⟩ := hcont initial hbelow hready
  exact ⟨selected, hw, hbc⟩

/-- `refinePlace_frameTransport` for `Eval-Match-Variants`: the place holds the
    actual constructor `c` of the accessed set of variants `W`; the BC write of the
    branch entry `T.C_c⟨τs⟩ W(c)` is realized by a checked refinement. -/
theorem refinePlace_frameTransport_matchVariants
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τs υs : List BC.Ty}
    {W : List (Option (List BC.Ty))} {v : Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.variants T τs W) π)
    (hT : D.HasTypeDecl T T_d) (hlk : BC.Variants.lookup W c = some υs)
    (hpl : Place Γ Ω p .immut v π_v)
    (hshape : (∃ (cons : Bool) (αs₀ : Option (List (Option Lifetime))) (τs₀ : List BC.Ty)
        (vs : List Value), v = .adt T c cons αs₀ τs₀ vs) ∨
      ∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
        v = .variants T c τs₀ vs V)
    (hwr : BC.Env.Write Ω.toBC π (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  rcases hshape with ⟨cons, αs₀, τs₀, vs, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
  · exact refinePlace_frameTransport_variantsView hinv hvars hT hlk hpl
      (Or.inl ⟨cons, αs₀, τs₀, vs, rfl⟩)
      (updateViewPlace_adt_variants_shared hD hinv hacc hpl hwr)
  · rcases updateViewPlace_construction_variants hD hinv hacc hlk hpl hwr with hphys | hshared
    · exact physical_variants_frameTransport hinv hvars hlk hphys
    · exact refinePlace_frameTransport_variantsView hinv hvars hT hlk hpl
        (Or.inr ⟨τs₀, vs, V, rfl⟩) hshared

/-- Full arbitrary Match realization, including shared/cyclic preparation,
with exact caller image and original-context payload/older-frame provenance. -/
theorem refinePlace_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    refinePlace_frameTransport hD hinv hvars hacc hT hpl hwr
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

end BorrowCheck.LLBCA.Call
