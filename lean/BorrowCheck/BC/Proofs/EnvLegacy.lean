/-
  BorrowCheck.BC.Proofs.EnvLegacy — environment-level judgements in their
  former presentation.

  The definition layer states `Env.Subtype` by recursion on the two binding
  lists and `Env.StrongEndLifetimes` through the list of ended types, as in the
  reference. The proofs were written against an earlier presentation as a
  `List.Forall₂` relation between the binding lists; this module relates the
  two presentations.
-/
module

public import BorrowCheck.BC.StrongReorganization
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace BorrowCheck.BC

/-- `𝒟, Δ, Γ ⊢ Ω <: Ω'`, as the former `List.Forall₂` relation between the
    binding lists. -/
theorem Env.Subtype.iff_forall₂ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} :
    Env.Subtype D Δ Γ Ω Ω' ↔
      List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Subtype D Δ Γ ∅ p.2 p'.2)
        Ω.bindings Ω'.bindings := by
  rcases Ω with ⟨bs⟩
  rcases Ω' with ⟨bs'⟩
  induction bs generalizing bs' with
  | nil =>
      cases bs' with
      | nil => simp [Env.Subtype]
      | cons b' bs' => simp [Env.Subtype]
  | cons b bs ih =>
      cases bs' with
      | nil => simp [Env.Subtype]
      | cons b' bs' =>
          rcases b with ⟨x, τ⟩
          rcases b' with ⟨x', τ'⟩
          simp only [Env.Subtype, List.forall₂_cons]
          rw [ih]
          exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, h₃⟩, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, h₂, h₃⟩⟩

/-- `𝒟, Δ, Γ ⊢ Ω <: Ω'` from the former `List.Forall₂` relation. -/
theorem Env.Subtype.of_forall₂ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Subtype D Δ Γ ∅ p.2 p'.2)
      Ω.bindings Ω'.bindings) : Env.Subtype D Δ Γ Ω Ω' :=
  Env.Subtype.iff_forall₂.mpr h

/-- Strong lifetime ending of an environment, binding by binding. -/
theorem Env.StrongEndLifetimes.forall₂ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : Ω.StrongEndLifetimes D Δ Γ Ω') :
    List.Forall₂ (fun p p' => p.1 = p'.1 ∧ Ty.StrongEndLifetimes D Δ Γ p.2 p'.2)
      Ω.bindings Ω'.bindings := by
  obtain ⟨τs', hlen, hb, hs⟩ := h
  rw [hb]
  refine List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  exact ⟨rfl, hs i h₁⟩

end BorrowCheck.BC

end
