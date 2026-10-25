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

/-- For a consistent source, annotated forgettability implies BC-image
    (extended) forgettability. A hidden mutable view exposes the forgettable future
    payload. The WF ambient index is independent of the forgettability index, as
    visible shared-loan descent requires. -/
theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ (.ext Γ) μ Α inside v)
    (hwf : v.WellFormed D Δ Γ Αwf allowDead) :
    BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside v.toBC := by
  -- TODO(exadt-w3): re-prove by `Forgettable.rec` against the new rules (the old
  -- proof, HEAD, is the template): the μ^? index, `Forgettable-Adt` extending the
  -- context by `μ^? ≤ η⃗` (target: `ExtForgettable-Cons-Exists`), and the hidden
  -- lifetimes bindable in the `Forgettable-MutableBorrow`/`-ReservedLoan`
  -- premises, which `ExtForgettable-MutableBorrow` does not bind.
  sorry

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

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α inside τ) :
    Forgettable D Δ (.ext Γ) μ Α inside v := by
  exact transportForgettableBackward hD hwf hval hto hforget

/-- At `inside = true` the forgettability index is inert, so the value may be
    well formed at any index `Α'`. -/
theorem Forgettable.of_toBC_inside {Δ : TyVarCtx}
    {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    {Γv : LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.ExtForgettable D Δ.toBC (.ext Γ) μ Α true τ) :
    Forgettable D Δ (.ext Γ) μ Α true v :=
  (transportForgettableBackward hD hwf hval hto
    (hforget.change_alpha (fun _ _ => Or.inl rfl))).change_alpha (fun _ _ => Or.inl rfl)


end BorrowCheck.LLBCA

end
