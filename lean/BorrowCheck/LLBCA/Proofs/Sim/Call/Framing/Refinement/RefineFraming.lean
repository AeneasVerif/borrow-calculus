module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PreparationCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryPrep297

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.PlaceAgreementVariants

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A completed physical view update whose new leaf image is below the old one (in every
    context), mentions no other lifetime, keeps the old value's forgettability, the fields of its
    folds and the visibility of its position, is a checked refinement preserving the invariant,
    with the exact chosen BC environment and frozen variables, the frames below, and the kill and
    reservation carries (merge m638: OURS's form of main's lemma, as `physical_view_frameTransport`). -/
theorem physical_frameTransport_of_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {τ_p τ_n : BC.Ty} {π_w : Path} {w : Value} {Ω_w : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hat : PhysicalViewUpdatePlaceAt D Δ Γ Ω p v τ_p τ_n Ω_c π_w w Ω_w)
    (hff : v.FoldFieldsKept w)
    (hvis : ∀ root, Ω.lookup π_w.pos = some root → root.VisibleAlong π_w.projs)
    (hkept : v.ForgetKept D Δ (Env.hctx Γ Ω) (Ω.alphaAt (Env.hctx Γ Ω) π_w) w)
    (hback : ∀ (Ξ : BC.LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC Ξ Α w.toBC v.toBC)
    (hlft : w.toBC.lifetimes ⊆ v.toBC.lifetimes) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨hr, hfind, hphysical, -, -, hsub, -, halw, hwfw, -, hmb, hsb, hwrite, hbc, -, hrk, hak,
    hbot, hvk⟩ := hat
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hi :=
    hwrite.retarget_preservesOn hinv hfind hphysical hsub hkept hrk hback hwfw halw hmb hsb hlft
      hbot hak hff hvk hvis
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hkept hrk hback hwfw halw hmb hsb
    (EnvWrite.physicalHidden_selfref hinv hfind hphysical hsub hlft)
    (by simpa only [Env.consAnonList_nil] using hinv.varFrozen) hbot hak hff hlft hvk hvis
  have hnoVar : PathElem.var ∉ π_w.projs := by
    cases hr with
    | base hl hread => exact writeRead_no_var (hphysical _ hl)
  have hv := write_subtype_var_frozen_no_var hvars hr hwrite hnoVar hsub
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
  have hframe : FrameTransport Ω.outFrames Ω_w.outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω_w, href, hi, hbc, hv, hframe,
    fun _ _ _ => href.killCarry_of_outFrames hwfΩ.declsWf hout,
    fun _ => Env.RCarryF_m297A.of_outFrames hout
      (fun q hq => (href.anchors_iff hwfΩ.declsWf q).mp hq)
      (fun a ha => by rwa [href.hidden_eq] at ha)
      (Env.hctx_le_of_anchors (fun a ha => by rwa [href.hidden_eq] at ha)
        (fun q hq => (href.anchors_iff hwfΩ.declsWf q).mpr hq)
        (Env.hctx_up_of_sub (by rw [href.upConstraints_eq])
          (fun x hx => .inl (by rwa [href.hidden_eq]))
          (fun _ _ hl hnh => ⟨hl, fun hm => hnh (by rwa [href.hidden_eq] at hm)⟩)))⟩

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
    halw, hwfw, hml, hmb, hsb, hwrite, hbc, hfk, hrk, hak, hbot, hvk⟩, hff, hvis, hhdr⟩ := h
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
      hbot hak hff hvk hvis
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hkept hrk hback hwfw halw hmb hsb
    (EnvWrite.physicalHidden_selfref hinv hfind hphysical hsub hlft)
    (by simpa only [Env.consAnonList_nil] using hinv.varFrozen) hbot hak hff hlft hvk hvis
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
        (fun q hq => (href.anchors_iff hwfΩ.declsWf q).mpr hq)
        (Env.hctx_up_of_sub (by rw [href.upConstraints_eq])
          (fun x hx => .inl (by rwa [href.hidden_eq]))
          (fun _ _ hl hnh => ⟨hl, fun hm => hnh (by rwa [href.hidden_eq] at hm)⟩)))⟩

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

/-- `finish_constructor_frameTransport` for any match target (merge m638: OURS's form of main's
    lemma: prepared view in `Env.hctx`, kill and reservation carries). -/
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
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η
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
  exact ⟨Ω_l, h.refinement.trans href, hi, houtputs.trans hbc, hv, hframe,
    fun _ _ _ => (h.preparation.killCarry hinv).trans
      (href.killCarry_of_outFrames hinv.core.wellFormedAndLive.declsWf hout),
    fun _ => (MatchPreparation.rCarryF_m297A h.preparation hinv).trans
      (Env.RCarryF_m297A.of_outFrames hout
        (fun q hq => (href.anchors_iff hinv₁.core.wellFormedAndLive.declsWf q).mp hq)
        (fun a ha => by rwa [href.hidden_eq] at ha)
        (Env.hctx_le_of_anchors (fun a ha => by rwa [href.hidden_eq] at ha)
          (fun q hq => (href.anchors_iff hinv₁.core.wellFormedAndLive.declsWf q).mpr hq)
          (Env.hctx_up_of_sub (by rw [href.upConstraints_eq])
            (fun x hx => .inl (by rwa [href.hidden_eq]))
            (fun _ _ hl hnh => ⟨hl, fun hm => hnh (by rwa [href.hidden_eq] at hm)⟩))))⟩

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
          (fun q hq => (href.anchors_iff hinv₁.core.wellFormedAndLive.declsWf q).mpr hq)
          (Env.hctx_up_of_sub (by rw [href.upConstraints_eq])
            (fun x hx => .inl (by rwa [href.hidden_eq]))
            (fun _ _ hl hnh => ⟨hl, fun hm => hnh (by rwa [href.hidden_eq] at hm)⟩))))⟩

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
    SharedViewUpdatePlaceOutcome Γ Ω p (.adt T αs τs) τ_n Ω_c := by
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  rcases updateViewPlace_of_access hD hinv hacc trivial hwr with
    ⟨π_w, Α_w, w, -, -, -, -, -, hΑ, hwf, hal, hcyc, hto, hnsl, -, ⟨π', hp⟩, -⟩ |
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
    case litUntagged | litHidden | variants =>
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
    case var | box | mutLoanVisible | cyclicMutLoanVisible | mutBorrow
        | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | cons | bot
        | resLoanReserved | resLoanVisible | resBorrowReserved | resBorrowMutable
        | activatedResLoan | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow =>
        intros
        rename_i hτ
        cases hτ
    case cyclicResLoanHidden =>
        intro ℓ Α_c β₀ β f ts inner hv hτ
        subst w
        have hd := hwf.2.1 rfl
        exact hd.not_live hal.2.1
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
    (necessarily reached through a shared borrow). Merge m638: OURS's form of main's lemma
    (`hex`, prepared view in `Env.hctx`, kill and reservation carries). -/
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
    (hex : T_d.ctorExists c = [])
    (hpl : Place Γ Ω p .immut (.variants T c τs₀ vs V) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
    hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ :=
    updateViewPlace_variants_shared hD hinv hacc hpl hwr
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
  obtain ⟨c', cons', αs', τs', vs', π'', ηs', ζ', φ', -, hpe', -⟩ |
      ⟨c', τs', vs', V', π'', -, hpe', -⟩ :=
    hpe.normalize_adt_aux_hctx Ω.loanSet.card hwf (BC.Ctx.Le.refl _)
      (fun h => hwf.allLive_read_hctx h)
      hinv.borrowDepAcyclic
      (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
      hread hview hlv Env.ZeroReach.empty
  · exact ((hlift _ _ hpe').adt_variants_absurd hwf.toWellFormed hpl).elim
  obtain ⟨heq, -⟩ := (hlift _ _ hpe').variants_agree hwf.toWellFormed hpl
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
    shared_access_preparation_supported_leaf hinv hread hview_i hw_i hal_i hal_w
      hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hex hpe' (Or.inr ⟨_, _, _, rfl⟩)
      hwrite_w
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

/-- The physical branch of `Eval-Match-Variants`: the set of variants at the place
    becomes its constructor application (`Subtype-Variants-Cons`), whose image is
    below the old one (`PhysicalViewUpdatePlaceResultK.variants_back`). -/
theorem physical_variants_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {T : String} {c : Nat} {τs τs₀ : List BC.Ty}
    {W V : List (Option (List BC.Ty))} {υs : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hlk : BC.Variants.lookup W c = some υs)
    (h : PhysicalViewUpdatePlaceResultK D Δ Γ Ω p (.variants T c τs₀ vs V)
      (.variants T τs W) (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨π_w, w, Ω_w, hat, hff, hvis, hkept, hback, hlft⟩ := h.variants_back hlk
  exact physical_frameTransport_of_back hinv hvars hat hff hvis hkept hback hlft

/-- The shared branch of `Eval-Match-Variants`: the BC access to the set of
    variants `W` stops at a shared borrow whose current view `σ` is accessed at
    `W` and written with `T.C_c⟨τs⟩ W(c)`; the shared match preparation at this
    target (`shared_access_preparation_supported_target`) gives the refined
    initial view of that borrow. Merge m638: OURS's form (`Env.hctx`, 9-ary ADT, carries). -/
theorem refinePlace_frameTransport_variantsView
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {τs υs : List BC.Ty}
    {W : List (Option (List BC.Ty))} {v : Value} {π_v : Path}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hT : D.HasTypeDecl T T_d) (hlk : BC.Variants.lookup W c = some υs)
    (hpl : Place Γ Ω p .immut v π_v)
    (hshape : (∃ (cons : Bool) (αs₀ : Option AdtHeader) (τs₀ : List BC.Ty)
        (vs : List Value) (φ : Bool), v = .adt T c cons αs₀ τs₀ vs [] none φ) ∨
      ∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
        v = .variants T c τs₀ vs V)
    (hshared : SharedViewUpdatePlaceOutcome Γ Ω p (.variants T τs W)
      (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
    hread, hfind, hphysical, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
  have hnoVar : PathElem.var ∉ π_b.projs := by
    cases hread with
    | base hl hr => exact writeRead_no_var (hphysical _ hl)
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
  have hal := hwf.allLive_read hread
  have hστ : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ := hlocal.2.1
  have htgt : BC.Ty.MatchTarget T T_d c (.variants T τs W) (.cons T c τs υs) :=
    Or.inr ⟨τs, W, υs, rfl, hlk, rfl⟩
  have hc : c < T_d.constructors.length := by
    obtain ⟨-, ⟨T_d', hd, -, hlenV, -⟩, -⟩ :=
      BC.Ty.WellFormedL.variants_iff.mp (hacc_b.wellFormedWF hlocal.2.2.2).toL
    obtain rfl := hT.unique hd
    exact hlenV ▸ BC.Variants.lt_length_of_lookup hlk
  have hacc_w : BC.Ty.PlaceProj (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) (.deref :: Q)
      .immut (.variants T τs W) (.deref :: Pi_b) :=
    .derefShrBorrowOld rfl rfl rfl (Or.inl rfl)
      (hhw.visibleSpine_access hfind hspine hread hacc_b)
  have hview_w : SharedSubtypeVT D Δ (Env.hctx Γ Ω)
      (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
    .shrBorrow rfl rfl (.refl) hστ
  have hal_w : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) :=
    (BC.Ty.ValidLifetimes.ofUnfoldStep
      ⟨BC.LftValidV_free.mpr (Env.extend_live_subset_hctx Γ Ω _ hal.1),
        BC.Ty.ValidLifetimes.monoLive (Env.extend_live_subset_hctx Γ Ω) hal.2.2.2⟩)
  obtain ⟨w₀, π', hpe, hview, hlv⟩ :=
    placeEval_shared_subtype_hctx hwf
      hinv.borrowDepAcyclic hacc_w (.immut rfl rfl) _ hview_w π_b π_b hal_w hread
  obtain ⟨out, π'', hpe', hleaf⟩ : ∃ out π'', PlaceEval (Env.hctx Γ Ω) Ω π_b
      (.shrBorrow ℓ α₀ τ₀ α σ) (.deref :: Q) .immut out π'' ∧ out.ConsLeaf T c := by
    rcases hpe.normalize_variants_aux_hctx Ω.loanSet.card hwf (BC.Ctx.Le.refl _)
        (fun h => hwf.allLive_read_hctx h) hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) (Or.inl rfl) hread hview hlv Env.ZeroReach.empty with
      ⟨c', μs, cons', αs', τs', vs', π'', φ', -, hpe', -⟩ |
      ⟨c', μs, τs', vs', V', π'', -, hpe', -⟩
    · rcases hshape with ⟨cons, αs₀, τs₀, vs, φ, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
      · obtain ⟨heq, -⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
        cases heq
        exact ⟨_, π'', hpe', Or.inl ⟨_, _, _, _, _, _, _, rfl⟩⟩
      · exact ((hlift _ _ hpe').adt_variants_absurd hwf.toWellFormed hpl).elim
    · rcases hshape with ⟨cons, αs₀, τs₀, vs, φ, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
      · exact (hpl.adt_variants_absurd hwf.toWellFormed (hlift _ _ hpe')).elim
      · obtain ⟨heq, -⟩ := (hlift _ _ hpe').variants_agree hwf.toWellFormed hpl
        cases heq
        exact ⟨_, π'', hpe', Or.inr ⟨_, _, _, rfl⟩⟩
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
      (.cons T c τs υs) (.shrBorrow (some α₀) σ') :=
    .shrBorrow (α := some α₀) rfl rfl rfl hwr_b
  obtain ⟨Ω₁, w, η, hprep, hrw, hvw, -, hη, -, -, -⟩ :=
    shared_access_preparation_supported_target hinv hread hview_i hw_i hal_i hal_w
      hbelow hacc_w htgt hT hc hpe' hleaf hwrite_w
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
  apply finish_target_frameTransport hprep hinv hvars hfind hnoVar
    hread hspine hacc_b htgt hT hc hwr_b ⟨τ₁, hr₁, hreadyH⟩
  intro initial
  obtain ⟨selected, hbc, hw⟩ := hcont initial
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
    (hshape : (∃ (cons : Bool) (αs₀ : Option AdtHeader) (τs₀ : List BC.Ty)
        (vs : List Value) (φ : Bool), v = .adt T c cons αs₀ τs₀ vs [] none φ) ∨
      ∃ (τs₀ : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))),
        v = .variants T c τs₀ vs V)
    (hwr : BC.Env.Write Ω.toBC π (.cons T c τs υs) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.KillCarry D Δ L Φ Γ Ω Γ Ω_l) ∧
      ∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ Ω Γ Ω_l := by
  rcases hshape with ⟨cons, αs₀, τs₀, vs, φ, rfl⟩ | ⟨τs₀, vs, V, rfl⟩
  · exact refinePlace_frameTransport_variantsView hinv hvars hT hlk hpl
      (Or.inl ⟨cons, αs₀, τs₀, vs, φ, rfl⟩)
      (updateViewPlace_adt_variants_shared hD hinv hacc hpl hwr)
  · rcases updateViewPlace_construction_variantsK hD hinv hacc hlk hpl hwr with hphys | hshared
    · exact physical_variants_frameTransport hinv hvars hlk hphys
    · exact refinePlace_frameTransport_variantsView hinv hvars hT hlk hpl
        (Or.inr ⟨τs₀, vs, V, rfl⟩) hshared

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
