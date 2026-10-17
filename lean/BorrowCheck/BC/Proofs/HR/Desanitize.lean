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

/-- Layout equivalence preserves local closure outside the layout annotations. -/
theorem Value.LayoutEquivalent.lcv {D : DeclCtx} {v w : Value}
    (h : Value.LayoutEquivalent D v w) : ∀ {A : List Nat}, v.LCv A → w.LCv A := by
  induction h with
  | refl he => intro A hv; subst he; exact hv
  | tuple hv hw hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc _ (List.getElem_mem (by omega)))
  | mutBorrow hv hw _ _ ihp ihc =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2⟩
  | shrBorrow hv hw _ ih | mutLoan hv hw _ ih | shrLoan hv hw _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ih hlc.2⟩
  | resBorrow hv hw _ _ ihp ihf =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, hlc.2.2.1, ihf hlc.2.2.2⟩
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨hlc.1, ihp hlc.2.1, ihc hlc.2.2.1, hlc.2.2.2.1, ihf hlc.2.2.2.2⟩
  | box hv hw _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ih hlc
  | adt hv hw _ hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      refine ⟨hlc.1, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc.2 _ (List.getElem_mem (by omega)))
  | cons hv hw _ _ hlen _ ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ih i (by omega) (hlc _ (List.getElem_mem (by omega)))
  | bot hv hw _ =>
      intro A _
      subst hv; subst hw
      simp only [Value.LCv]
  | fnPtr hv hw hlen _ _ ihs ih =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv, Values.LCv_iff] at hlc ⊢
      refine ⟨hlc.1, fun x hx => ?_, ih hlc.2.2⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ihs i (by omega) (hlc.2.1 _ (List.getElem_mem (by omega)))
  | ifThenElse hv hw _ _ ih₀ ih₁ =>
      intro A hlc
      subst hv; subst hw
      simp only [Value.LCv] at hlc ⊢
      exact ⟨ih₀ hlc.1, ih₁ hlc.2⟩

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
  TypeDecl.fieldTypes_forgettableLC hD hd hlen hargs (Values.LC_iff.mp hτlc) hlft hvars n hτ

end BorrowCheck.BC

end
