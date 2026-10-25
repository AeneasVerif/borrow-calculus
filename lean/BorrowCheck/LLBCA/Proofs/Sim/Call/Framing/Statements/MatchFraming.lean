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

theorem updateViewPlace_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p : BC.Place} {τ : BC.Value}
    (h : UpdateViewPlace D Δ Γ Ω p τ Ω') :
    Ω'.outFrames = Ω.outFrames := by
  cases h with
  | place hf hl hv hw =>
      exact write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hf) hw

theorem finish_constructor_caller_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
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
      BC.SharedSubtype D Δ.toBC Γ η τ')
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
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η hbelow hready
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
theorem refinePlace_caller_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path} {γs : List (Option Lifetime)}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c ∧ Ω_l.outFrames.toBC = Ω.outFrames.toBC := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, π_w, w, hfind, hwrite⟩ := hphysical.refines hT hinv
    have hout := write_outFrames_current (Env.lt_curFrame_length_of_findVarPos hfind) hwrite
    exact ⟨Ω_l, hr, hi, he, congrArg Env.toBC hout⟩
  · -- TODO(exadt-w3): shared case, as in `refinePlace_sim`: the wrapper views of the
    -- selected shared borrow are moded (`shared-exists(α₀)`, extended link `hlocal.2.1`),
    -- `shared_access_preparation` must be applied in that mode (certificate migration
    -- pending), then `finish_constructor_caller_image` as before the migration (git HEAD).
    sorry

end BorrowCheck.LLBCA.Call

end
