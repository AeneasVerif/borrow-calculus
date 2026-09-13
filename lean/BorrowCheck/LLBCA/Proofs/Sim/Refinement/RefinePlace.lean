/-
  Checked preparation for the original selected constructor write. The
  construction layer remains below shared preparation to avoid an import cycle.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedAccessPreparation

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Checked refinement for the selected exact BC constructor write, from the
    original environment and with its full invariant and counted acyclicity. -/
theorem refinePlace_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs₀ : List (Option Lifetime)} {τs τs₀ : List BC.Value}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T (some c) cons αs₀ τs₀ vs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c αs τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.BorrowDepAcyclic ∧
      Ω_l.toBC = Ω_c := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, -, hr, hi, ha, he⟩ := hphysical.refines hT hinv hacyc
    exact ⟨Ω_l, hr, hi, ha, he⟩
  · obtain ⟨π_b, ℓ, P_b, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, -, hspine, hnonempty, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_of_envRead hread
    /- The wrapper uses the initial lifetime only in proof views. The actual
       SB, its current lifetime, and the original inner Access/Write stay fixed. -/
    have hacc_w : BC.Access Γ (.shrBorrow (some α₀) σ) (.deref :: Q) .immut
        (.adt T αs τs) (.deref :: Pi_b) :=
      .derefSharedBorrow rfl rfl rfl (Or.inl rfl) hacc_b
    have hview_w : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ P_b α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl rfl) hlocal.2.1
    have hal_w : BC.Value.AllValidLifetimes Γ (.shrBorrow (some α₀) σ) :=
      ⟨hal.1, hal.2.2.2⟩
    obtain ⟨v, π', hpe, hview, hlv⟩ :=
      placeEval_shared_subtype hwf hacyc hacc_w (.immut rfl rfl) _
        hview_w (.deref :: Q) rfl (.shrBorrow (some α₀) σ) rfl
        π_b π_b hal hal_w hread
    obtain ⟨c', cons', αs', τs', vs', π'', hc, hpe', -⟩ :=
      hpe.normalize_adt_aux Ω.loanSet.card hwf hacyc
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
    obtain ⟨heq, -⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
    cases heq
    have hview_i : SharedSubtypeVT D Δ Γ
        (.shrBorrow ℓ P_b α₀ τ₀ α σ) (.shrBorrow (some α₀) τ₀) :=
      .shrBorrow rfl rfl (.refl rfl) (.refl rfl)
    have hw_i : BC.Value.WellFormed D Δ.toBC (.shrBorrow (some α₀) τ₀) :=
      BC.Value.WellFormed.shrBorrow_iff.mpr hlocal.2.2.1
    have hal_i : BC.Value.AllValidLifetimes Γ (.shrBorrow (some α₀) τ₀) :=
      ⟨hal.1, hal.2.1⟩
    have hbelow : BC.SharedSubtype D Δ.toBC Γ
        (.shrBorrow (some α₀) τ₀) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl rfl) hlocal.2.1
    have hwrite_w : BC.Write (.shrBorrow (some α₀) σ) (.deref :: Pi_b)
        (.cons T c αs τs (T_d.fieldTypes c αs τs)) (.shrBorrow (some α₀) σ') :=
      .derefShrBorrow rfl rfl rfl hwr_b
    obtain ⟨Ω₁, w, η, hprep, hrw, hvw, -, hη, -, -, -⟩ :=
      shared_access_preparation hinv hacyc hread hview_i hw_i hal_i hal_w
        hbelow hacc_w hT hc hpe' hwrite_w
    obtain ⟨τ₁, hr₁, -, -⟩ := hprep.shared_spine hinv hacyc hread hspine
    have heq := hrw.det hr₁
    cases heq
    obtain ⟨hinv₁, -⟩ := hprep.refinement.preserves hinv hacyc
    have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
      simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
    have hwhole := hvw.trans hwf₁.declsWf
      (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
    have hready := (hwhole.shrBorrow_components hal.1).2
    apply hprep.finish_constructor hinv hacyc hfind hread hspine hnonempty
      hacc_b hT hc hwr_b ⟨τ₁, hr₁, hready⟩
    intro initial hbelow hready
    obtain ⟨selected, -, hbc, hw⟩ := hcont initial hbelow hready
    exact ⟨selected, hw, hbc⟩

end BorrowCheck.LLBCA

end
