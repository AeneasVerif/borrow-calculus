/-
  Checked preparation for the original selected constructor write. The
  construction layer remains below shared preparation to avoid an import cycle.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.VisibleCurrentConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


/-- Checked refinement for the selected exact BC constructor write, from the
    original environment and with its full invariant and counted acyclicity. -/
theorem refinePlace_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {Ω_c : BC.Env} {p : BC.Place} {π : BC.Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {αs₀ : Option (List (Option Lifetime))}
    {τs τs₀ : List BC.Ty}
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.Env.Write Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, -⟩ := hphysical.refines hT hinv
    exact ⟨Ω_l, hr, hi, he⟩
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, -, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_of_envRead hread
    /- The wrapper uses the initial lifetime only in proof views. The actual
       SB, its current lifetime, and the original inner Access/Write stay fixed. -/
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
    obtain ⟨c', cons', αs', τs', vs', π'', hc, hpe', -⟩ | ⟨c', τs', vs', V', π'', hc, hpe', -⟩ :=
      hpe.normalize_adt_aux Ω.loanSet.card hwf hinv.borrowDepAcyclic
        (Finset.empty_subset _) (by simp) hT (Or.inl rfl)
        hread hview hlv Env.ZeroReach.empty
    case inr =>
      exact (Place.adt_variants_absurd hwf.toWellFormed hpl (hlift _ _ hpe')).elim
    obtain ⟨heq, -⟩ := (hlift _ _ hpe').adt_agree hwf.toWellFormed hpl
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
    obtain ⟨Ω₁, w, η, hprep, hrw, hvw, -, hη, -, -, -⟩ :=
      shared_access_preparation hinv hread hview_i hw_i hal_i hal_w
        hbelow (by rw [← coeLft_eq_map]; exact hacc_w) hT hc hpe' hwrite_w
    obtain ⟨τ₁, hr₁, -, -⟩ := hprep.visible_shared_spine hread hspine
    have heq := hrw.det hr₁
    cases heq
    have hinv₁ := hprep.refinement.preserves hinv
    have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
      simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
    have hwhole := hvw.trans hwf₁.declsWf
      (Env.wellFormed_read_at hwf₁.bindingsWf hr₁) hη
    have hready := (hwhole.shrBorrow_components hal.1).2
    apply hprep.finish_visible_constructor hinv hfind hread hspine
      hacc_b hT hc hwr_b ⟨τ₁, hr₁, hready⟩
    intro initial hbelow hready
    obtain ⟨selected, hbc, hw⟩ := hcont initial hbelow hready
    exact ⟨selected, hw, hbc⟩

end BorrowCheck.LLBCA

end
