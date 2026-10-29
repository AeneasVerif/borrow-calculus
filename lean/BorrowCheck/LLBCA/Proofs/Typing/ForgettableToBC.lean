module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Inverting BC's `Forgettable-MutableLoan`: no other BC forgettability rule
    concludes about a BC mutable loan, so the wrapped view is itself forgettable.
    Needed because `toBC`'s hidden-ML case erases the loan wrapper, leaving only
    that view in the BC image. -/
private theorem bcForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {β : Option BC.LftVar}
    {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | var hv => simp at hv
  | box hv => simp at hv
  | tuple hv => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv => simp at hv
  | shrBorrow hv => simp at hv
  | mutLoan hv hinner => injection hv with _ hτ; subst hτ; exact hinner
  | shrLoan hv => simp at hv
  | adt hv => simp at hv
  | cons hv => simp at hv
  | struct hv => simp at hv
  | bot hv => simp at hv
  | fnPtr hv => simp at hv
  | resLoan hv | resBorrow hv => cases hv

/-- An LLBCα lifetime, read as a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- An LLBCα lifetime, lifted monadically to a BC lifetime variable, is
    locally closed. -/
theorem lftVar_LC_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- `transportForgettableBackward_budget_cone` at the root budget `hidden(v)`, when `μ^?` and the
    lifetimes of the image are not hidden (the cone condition then follows from the upward
    closure of the hidden lifetimes, `HiddenCone.of_not_hidden`). -/
theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) (hvis : ∀ a ∈ τ.lifetimes, a ∉ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α v.hiddenOf inside v :=
  transportForgettableBackward_budget_cone hD hwf (le_refl _) hdist hhid
    (.of_not_hidden hhid hμ (hto ▸ hvis)) hto hforget

/-- The value may be well formed at an index `Α'` retargeted into `Α`
    (`transportForgettableBackward_budget_cone_w`). -/
theorem Forgettable.of_toBC_inside {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    (hret : AlphaRetargetHidden Γ v.hiddenOf.toFinset Α' Α) (hdist : v.HiddenDistinct)
    (hhid : ∀ a ∈ v.hiddenOf, a ∈ Γ.hidden)
    (hμ : ∀ a, μ = some a → a ∉ Γ.hidden) (hvis : ∀ a ∈ τ.lifetimes, a ∉ Γ.hidden)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α true τ) :
    Forgettable D Δ (.ext Γ) μ Α v.hiddenOf true v :=
  transportForgettableBackward_budget_cone_w hD hwf hret (le_refl _) hdist hhid
    (.of_not_hidden hhid hμ (hto ▸ hvis)) hto hforget

end BorrowCheck.LLBCA

end
