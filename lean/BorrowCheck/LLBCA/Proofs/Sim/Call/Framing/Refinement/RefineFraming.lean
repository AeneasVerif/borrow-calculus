module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.BC.Proofs.PathMode

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem physical_view_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  obtain ⟨π, w, Ω_l, hr, hfind, hphysical, hwf, hto, hsub, htow,
    halw, hwfw, hml, hmb, hsb, hwrite, hbc, hkeep, hleafw, hretw⟩ := h
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  by_cases hex : T_d.ctorExists c = []
  case neg =>
    -- TODO(exadt-w3): retargeting a folded ADT at a constructor with existential lifetimes
    -- (as in `PhysicalViewUpdatePlaceResult.refines`): the BC image folds back into
    -- `T⟨α?⃗, τ⃗⟩` only by extended subtyping (ExtSubtype-Cons-Adt binding `γ⃗`), while
    -- `EnvWrite.retarget_preserves`/`physicalRefine` take a plain BC subtype.
    -- A physical leaf is reached without crossing a shared borrow, so its BC path mode is
    -- `regular`: InstExists-View is excluded, and InstExists-None has no existential
    -- lifetime; this case only arises from InstExists-Reveal (`source_match_instExists`).
    sorry
  replace htow : w.toBC = .cons T c τs (T_d.fieldTypes c αs τs []) := by
    rw [htow, BC.TypeDecl.fieldTypes_of_ctorExists_nil hex,
      BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
  have hwfBC := hwfw.toBC
  rw [htow] at hwfBC
  obtain ⟨T_d', hT', hlenτ, hc, hlen, hfields⟩ := (BC.Value.WellFormedL.cons_iff.mp hwfBC).2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hsrc := hwf.toBC
  rw [hto] at hsrc
  obtain ⟨⟨Td, hd, ha, _⟩, _⟩ := BC.Value.WellFormedL.adt_iff.mp hsrc
  obtain rfl := hT.unique hd
  have hback : ∀ (Γ' : LftCtx) (Α' : BC.LftSet),
      BC.Subtype D Δ.toBC Γ' Α' w.toBC v.toBC := by
    intro Γ' Α'
    rw [htow, hto]
    exact .consAdt rfl (by rw [coeLft_eq_map]) hT
      (by simpa only [coeLft_eq_map, List.length_map] using ha.symm) rfl (fun _ _ => .refl rfl)
      hc hex rfl rfl (fun i hi => .refl rfl)
  have hlftw : w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
    rw [htow, hto, coeLft_eq_map]
    exact BC.Value.cons_fieldTypes_lifetimes_subset
  replace hretw : ∀ a ∈ w.retained, a ∈ Γ.hidden := by
    intro a ha
    rw [hretw] at ha
    exact (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf : HiddenWf D Γ Ω).hiddenOf_hidden
      hr a (Multiset.mem_add.mpr (Or.inr ha))
  have hi :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback hwfw halw hmb hsb hkeep hleafw
      hlftw hretw
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback hwfw halw hmb hsb hkeep
    hleafw (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hlftw hretw
  have hnoVar : PathElem.var ∉ π.projs := by
    cases hr with
    | base hl hread => exact writeRead_no_var (hphysical _ hl)
  have hv := write_subtype_var_frozen_no_var hvars hr hwrite hnoVar hsub
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact FrameTransport.refl _
  exact ⟨Ω_l, href, hi, hbc, hv, hframe⟩

theorem physical_view_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (houter : Env.OuterFramesFrozen (.ofBC Γ₀) Ω.outFrames)
    (h : PhysicalViewUpdatePlaceResult D Δ Γ Ω p v (.adt T αs τs)
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      Env.OuterFramesFrozen (.ofBC Γ₀) Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    physical_view_frameTransport hT hinv hvars h
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

theorem finish_constructor_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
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
  obtain ⟨href, hi⟩ := hwfinal.visible_current_constructor_refines hinv₁
    hfind₁ hr₁ hs₁ hready hacc hD hT hc hex hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  have hv := write_var_frozen_no_var (h.support.payloads (payloadBase Γ₀ Γ.hidden) hvars)
    hwfinal hnoVar
    (by intro Q name w hread; obtain ⟨he, hv⟩ := hread.shrBorrow_eq; cases hv)
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact (preparation_frameTransport h).outFrames
  exact ⟨Ω_l, h.refinement.trans href, hi, houtputs.trans hbc, hv, hframe⟩

theorem finish_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (houter : Env.OuterFramesFrozen (.ofBC Γ₀) Ω.outFrames)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      Env.OuterFramesFrozen (.ofBC Γ₀) Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    finish_constructor_frameTransport h hinv hvars hfind hnoVar hr hs
      hacc hD hT hc hex hwr hready hchosen
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

/-- Actual arbitrary Match preserves a complete caller-tail transport
certificate; no original older-frame frozen condition is assumed. -/
theorem refinePlace_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c)
    (hmode : ∀ m, BC.PathMode Γ Ω.toBC π m → T_d.MatchInstMode c γs m) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · exact physical_view_frameTransport hT hinv hvars hphysical
  · -- TODO(exadt-w3): shared case, as in `refinePlace_sim` before the migration (git
    -- 51b27373^). Two certificate migrations are missing, for every constructor:
    -- (1) `shared_access_preparation_supported` (moded wrapper views in `shared-exists(α₀)`,
    -- extended `sbToSl` link) is itself pending (its own TODO); (2) `finish_constructor_frameTransport`
    -- needs a plain `BC.SharedSubtype η τ'` for the prepared initial view, while
    -- the components of a shared-borrow view are only related by `ExtSubtype` in the view mode,
    -- and no conversion of extended shared subtyping to plain shared subtyping exists.
    -- For a constructor with existential lifetimes, additionally (3)
    -- `Access.write_constructor_refinement` and the shared-borrow clause of `CyclicRepr`
    -- (used by `EnvWrite.visible_currentRefine`) relate the new current view to the old one by
    -- plain `BC.SharedSubtype`, whose Cons-Adt rule requires `ctorExists c = []`: they must
    -- become extended subtypings in `shared-exists(α₀)`, where ExtSubtype-Shared-Cons-Adt-Exists
    -- at the path mode `shared-exists(ρ)` instantiates with `existsArgs c ρ`, i.e. `γs` by
    -- `hmode` (with `exists_shared_covariant` for `BC.TypeDecl.fieldTypes_lowerExists` on the
    -- loan content, whose SharedSubtype-ADT-View gives fields at its hidden `ηs`). That last
    -- step needs `ηs ≥ ρ` for the BC path-mode lifetime `ρ`, i.e. that the LLBCα view mode at
    -- the ADT is not below `ρ` (not checked; it fails if a mode lowering is needed).
    sorry

/-- Full arbitrary Match realization, including shared/cyclic preparation,
with exact caller image and original-context payload/older-frame provenance. -/
theorem refinePlace_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path} {γs : List (Option Lifetime)}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
      w.Frozen (payloadBase Γ₀ Γ.hidden))
    (houter : Env.OuterFramesFrozen (.ofBC Γ₀) Ω.outFrames)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c)
    (hmode : ∀ m, BC.PathMode Γ Ω.toBC π m → T_d.MatchInstMode c γs m) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) →
        w.Frozen (payloadBase Γ₀ Γ.hidden)) ∧
      Env.OuterFramesFrozen (.ofBC Γ₀) Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    refinePlace_frameTransport hD hinv hvars hacc hT hpl hwr hmode
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

end BorrowCheck.LLBCA.Call
