/-
  Checked preparation for the original selected constructor write. The
  construction layer remains below shared preparation to avoid an import cycle.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.SharedAccessPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.VisibleCurrentConstruction
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate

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
    {vs : List Value} {π_v : Path}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π)
    (hT : D.HasTypeDecl T T_d)
    (hpl : Place Γ Ω p .immut (.adt T c cons αs₀ τs₀ vs) π_v)
    (hwr : BC.EnvWrite Ω.toBC π
      (.cons T c τs (T_d.fieldTypes c αs τs)) Ω_c) :
    ∃ Ω_l,
      Refine D Δ Γ Ω Ω_l ∧
      Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  rcases updateViewPlace_construction hD hinv hacc hT hpl hwr with hphysical | hshared
  · obtain ⟨Ω_l, hr, hi, he, -⟩ := hphysical.refines hT hinv
    exact ⟨Ω_l, hr, hi, he⟩
  · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

end BorrowCheck.LLBCA

end
