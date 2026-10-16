module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem physical_view_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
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
  simp only [BC.Value.WellFormedL] at hwfBC
  obtain ⟨T_d', hT', -, hc, -⟩ := hwfBC.2.1
  have hdecl := hT'.unique hT
  subst T_d'
  have hwfold := hwf.toBC
  rw [hto] at hwfold
  simp only [BC.Value.WellFormedL] at hwfold
  obtain ⟨⟨T_d', hT', hα, -⟩, -⟩ := hwfold
  cases hT'.unique hT
  have hback : ∀ (Ξ : BC.LftCtx) (Α : BC.LftSet),
      BC.Subtype D Δ.toBC Ξ Α w.toBC v.toBC := by
    intro Ξ Α
    rw [htow, hto]
    exact .consAdt rfl rfl hT hα.symm rfl (fun j hj => .refl rfl)
      hc rfl rfl (fun i hi => .refl rfl)
  have hi :=
    hwrite.retarget_preserves hinv hfind hphysical hsub hback hwfw halw hmb hsb
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have href := hwrite.physicalRefine hwfΩ hfind hphysical hsub hback hwfw halw hmb hsb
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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {Ω_c : BC.Env}
    {p : BC.Place} {v : Value} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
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

theorem finish_constructor_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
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
  obtain ⟨href, hi⟩ := hwfinal.visible_current_constructor_refines hinv₁
    hfind₁ hr₁ hs₁ hready hacc hD hT hc hwr
  have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind₁) hwfinal
  have hv := write_var_frozen_no_var (h.support.payloads Γ₀ hvars) hwfinal hnoVar
    (by intro Q name w hread; obtain ⟨he, hv⟩ := hread.shrBorrow_eq; cases hv)
  have hframe : FrameTransport Ω.outFrames Ω_l.outFrames := by
    rw [hout]
    exact (preparation_frameTransport h).outFrames
  exact ⟨Ω_l, h.refinement.trans href, hi, houtputs.trans hbc, hv, hframe⟩

theorem finish_constructor_supported
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : SupportedMatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hfind : Ω.findVarPos x = some π.pos) (hnoVar : PathElem.var ∉ π.projs)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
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
      hacc hD hT hc hwr hready hchosen
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

/-- Actual arbitrary Match preserves a complete caller-tail transport
certificate; no original older-frame frozen condition is assumed. -/
theorem refinePlace_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω_l.outFrames := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · exact physical_view_frameTransport hT hinv hvars hphysical
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

/-- Full arbitrary Match realization, including shared/cyclic preparation,
with exact caller image and original-context payload/older-frame provenance. -/
theorem refinePlace_framed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed) (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀)
    (houter : Env.OuterFramesFrozen Γ₀ Ω.outFrames)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC ∧
      (∀ b ∈ Ω_l.bindings, ∀ {Q name w}, Read b.2 Q (.var name w) → w.Frozen Γ₀) ∧
      Env.OuterFramesFrozen Γ₀ Ω_l.outFrames := by
  obtain ⟨Ω_l, he, hi, hb, hv, hf⟩ :=
    refinePlace_frameTransport hD hinv hvars hacc hT hpl hwr
  exact ⟨Ω_l, he, hi, hb, hf.toBC_eq, hv, hf.outerFramesFrozen houter⟩

end BorrowCheck.LLBCA.Call
