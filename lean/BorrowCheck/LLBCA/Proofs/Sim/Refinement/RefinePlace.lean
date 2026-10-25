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
    {τs τs₀ : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {π_v : Path} {γs : List (Option Lifetime)}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs ηs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs γs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, -⟩ := hphysical.refines hT hinv
    exact ⟨Ω_l, hr, hi, he⟩
  · -- TODO(exadt-w3): shared case: the wrapper views of the selected shared borrow are
    -- now moded (`SharedSubtypeVT` in `shared-exists(α₀)`, whose link `hlocal.2.1` is an
    -- EXTENDED subtyping), and `shared_access_preparation` (moded, certificate migration
    -- pending) must be applied in that mode; then as before the migration (git HEAD):
    -- normalize the ADT view, prepare the access, finish the visible constructor.
    sorry

end BorrowCheck.LLBCA

end
