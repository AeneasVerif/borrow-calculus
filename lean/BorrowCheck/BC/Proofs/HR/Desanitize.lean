/-
  BorrowCheck.BC.Proofs.HR.Desanitize — forgettability of a value closed
  outside its layout annotations follows from the forgettability of its
  sanitized form.

  Sanitizing (`HR/Closing.lean`) replaces every dangling bound lifetime by `∅`.
  On a value closed outside its layout annotations (`Value.LCv`), it only
  changes the layout annotations (the contents of bottoms and the type arguments
  of constructor applications), which forgettability does not inspect, except
  through the subtyping premise of `Forgettable-MutableBorrow`. That premise is
  transported along the layout equivalence between a value and its sanitized
  form. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.HR.LCvSubst

@[expose] public section

namespace BorrowCheck.BC

private theorem map_sanitize_of_LC {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftVar.ClosedIn [] α) : αs.map (LftVar.sanitize []) = αs := by
  conv_rhs => rw [← List.map_id αs]
  exact List.map_congr_left (fun α hα => LftVar.sanitize_of_LC (h α hα))

/-- The layout subtypings between a closed value and its sanitized form, which is
    itself. (For a value only closed outside its layout annotations they fail: a
    dangling bound lifetime in a bottom annotation is not compatible with its
    `∅`-sanitized form.) -/
theorem Value.sanitize_subtypes {Δ : TyVarCtx} {D : DeclCtx}
    {Γ : LftCtx} {Α : LftSet} {v : Value} (hc : v.Closed) :
    Subtype D Δ Γ Α v (v.sanitize []) ∧ Subtype D Δ Γ Α (v.sanitize []) v := by
  rw [Value.sanitize_of_LC v [] hc]
  exact ⟨.refl rfl, .refl rfl⟩

/-- **Desanitizing forgettability**, for a closed value (which is its own
    sanitized form). -/
theorem Forgettable.of_sanitize {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value} (hc : v.Closed)
    (h : Forgettable D Δ Γ Α inside (v.sanitize [])) :
    Forgettable D Δ Γ Α inside v := by
  rwa [Value.sanitize_of_LC v [] hc] at h

/-- `TypeDecl.fieldTypes_forgettableLC`, with the closedness of the arguments as a
    list. -/
theorem TypeDecl.fieldTypes_forgettableV {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (_hlenα : T_d.lifetimes.length = αs.length)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : Values.ClosedIn [] τs)
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Forgettable D Δ Γ ∅ false τ :=
  /- GAMMA-TODO(Forget-adt-callable): `TypeDecl.fieldTypes_forgettableLC` needs the
     arguments `τs` `callable` at the `Callable`-marked parameters of `T` and their
     `callable` part of `well_formed` (`Value.WellFormedCS`): the variance transport of
     the declared header compares the ADTs of the field by Subtype-Adt, and the
     instantiation needs well-formed arguments. Both follow from `well_formed` of
     `T<αs, τs>`, but this variant and its callers only carry `WellFormedL`:
     `SnapErasure.forgettable` (BC), LLBCα `TransportForgettableBackward` and
     `Reorg/EndLifetimes/Schedule` (views of LLBCα values, cf. D2/D4). The
     Transitivity Subtype-Cons-Adt case uses `fieldTypes_forgettableLC` directly. -/
  TypeDecl.fieldTypes_forgettableLC hD hd hlen hargs (Values.LC_iff.mp hτlc) hlft hvars
    sorry sorry n hτ

end BorrowCheck.BC

end
