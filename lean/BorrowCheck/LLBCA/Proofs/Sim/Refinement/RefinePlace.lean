/-
  Checked preparation for the original selected constructor write. The
  construction layer remains below shared preparation to avoid an import cycle.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.VisibleCurrentConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


/-- A BC access below a shared borrow on the visible spine of a named binding carries over to
    `Γ ∪ {hidden(Ω), ∅}`: the current view of that borrow is part of the binding's BC view,
    which avoids the hidden lifetimes (`hidden_wf`). -/
theorem Env.HiddenWf.visibleSpine_access {Γ : LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {x : String} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ σ τ : BC.Ty} {α : Option Lifetime} {Q : BC.Projs} {Pi : BC.PathElems}
    (hfind : Ω.findVarPos x = some π.pos)
    (hspine : ∀ root, Ω.lookup π.pos = some root →
      VisibleViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α σ))
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α σ))
    (hacc : BC.Ty.PlaceProj Γ σ Q .immut τ Pi) :
    BC.Ty.PlaceProj (Env.hctx Γ Ω) σ Q .immut τ Pi := by
  refine BC.Access.hctx_of hhw.not_live hacc ?_ (fun _ h => by cases h)
  intro y hy hm
  cases hr with
  | base hlook hread =>
      obtain ⟨⟨b, v⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hv
      subst hv
      have hnamed := Env.binder_of_findVarPos hfind hget
      subst hnamed
      exact hhw.not_mem_named (List.mem_of_getElem? hget) y
        ((hspine _ hlook).toBC_lifetimes_subset
          (by simp [Value.toBC, BC.Ty.lifetimes, hm])) hy

/-- Checked refinement for the selected exact BC constructor write, from the
    original environment and with its full invariant and counted acyclicity. -/
theorem refinePlace_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  rcases updateViewPlace_constructionF hD hinv hacc hT hex hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, -⟩ := hphysical.refines hT hex hinv
    exact ⟨Ω_l, hr, hi, he⟩
  · obtain ⟨π_b, ℓ, α₀, τ₀, α, σ, σ', Q, Pi_b,
      hread, hfind, -, hspine, -, hacc_b, hwr_b, hlift, hcont⟩ := hshared
    have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
    have hhw : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hwfH := hwf.hctx_self hhw.not_live
    have hlocal := Env.wellFormed_read_at hwf.bindingsWf hread
    have hal := hwf.allLive_read_hctx hread
    have hστ : BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ σ := hlocal.2.1
    /- The wrapper uses the initial lifetime only in proof views. The actual
       SB, its current lifetime, and the original inner Access/Write stay fixed. -/
    have hacc_w : BC.Ty.PlaceProj (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) (.deref :: Q)
        .immut (.adt T αs τs) (.deref :: Pi_b) :=
      .derefShrBorrowOld rfl rfl rfl (Or.inl rfl)
        (hhw.visibleSpine_access hfind hspine hread hacc_b)
    have hview_w : SharedSubtypeVT D Δ (Env.hctx Γ Ω)
        (.shrBorrow ℓ α₀ τ₀ α σ) (.shrBorrow (some α₀) σ) :=
      .shrBorrow rfl rfl (.refl) hστ
    have hal_w : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.shrBorrow (some α₀) σ) :=
      (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.2.2⟩)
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
      (BC.Ty.ValidLifetimes.ofUnfoldStep ⟨BC.LftValidV_free.mpr hal.1, hal.2.1⟩)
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
    have hreadyH := (hwhole.shrBorrow_components hal.1).2
    rw [← hprep.refinement.hctx_eq hwf₁.declsWf] at hreadyH
    apply hprep.finish_visible_constructor hinv hfind hread hspine
      hacc_b hT hc hex hwr_b ⟨τ₁, hr₁, hreadyH⟩
    intro initial
    obtain ⟨selected, hbc, hw⟩ := hcont initial
    exact ⟨selected, hw, hbc⟩

end BorrowCheck.LLBCA

end
