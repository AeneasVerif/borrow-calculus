module

public import BorrowCheck.BC.Subtyping

@[expose] public section

/-! Counterexample to "every field type of a non-pending endable ADT has an
endable supertype", once claimed by the deleted `TypeDecl.fieldTypes_endable_equivWF`.

```text
enum W⟨Z⁻⟩ forget(Z) := (no constructor)
struct O⟨'b, 'c, Y, X⟩ forget(Y) :=
  (W⟨box (mut_loan 'b (res_loan 'b (Y, X) (Y, X) 'c (Y, ⊥ X)))⟩)
```

The field is forgettable in `O`'s context (checked below): by
Forgettable-Subtype it is below `W⟨box (mut_loan 'c (Y, ⊥ X))⟩`, the
contravariant argument being compared by Subtype-MutableLoan-RightForget, whose
premise kills `'b` and so enables Subtype-ReservedLoan-Dead-Right.

Instantiate at `'b, 'c ↦ b, c` (live), `Y ↦ &e mut (u32 | bool)` (`e` live:
endable, not forgettable) and `X ↦ W⟨&d mut (u32 | bool)⟩` (`d` dead: no
endable subtype). `O⟨b, c, Y, X⟩` is endable (not pending, `Y` endable). The
only supertypes of the instantiated field that drop the reserved loan's
current type `(Y, X)` go through Subtype-MutableLoan-RightForget again, which now
needs `mut_loan c (Y, ⊥ X)` forgettable inside, hence `Y` forgettable; every
other route keeps a subtype of `X` in an endable-traversed position. So the
instantiated field has no endable supertype (argued on paper, not checked
here). -/

namespace BorrowCheck.BC.Tests.FieldEndableSource

open BorrowCheck.BC

/-- The declared field of `O`. -/
def field (b c : Lifetime) : Ty :=
  .adt "W" [] [.box (.mutLoan (some (.free b))
    (.resLoan (some (.free b)) (.tuple [.var "Y", .var "X"]) (.tuple [.var "Y", .var "X"])
      (some (.free c)) (.tuple [.var "Y", .bot (.var "X")])))]

/-- The forgettable supertype of the field. -/
def target (c : Lifetime) : Ty :=
  .adt "W" [] [.box (.mutLoan (some (.free c)) (.tuple [.var "Y", .bot (.var "X")]))]

theorem field_forgettable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {W_d : TypeDecl}
    (hW : D.HasTypeDecl "W" W_d) (hWl : W_d.lifetimes = [])
    (hWtv : W_d.typeVars = [⟨"Z", .contravariant⟩]) (hWcall : W_d.call = [false])
    (hWlc : W_d.lifetimeConstraints = ∅)
    (hY : TyVarForget Δ "Y") (b c : Lifetime) :
    Forgettable D Δ Γ ∅ false (field b c) := by
  have hcur : Forgettable D Δ Γ ∅ true (.tuple [.var "Y", .bot (.var "X")]) := by
    refine .tuple rfl fun i hi => ?_
    match i, hi with
    | 0, _ => exact .var rfl hY
    | 1, _ => exact .bot rfl
  have hloan : Forgettable D Δ Γ ∅ true
      (.mutLoan (some (.free c)) (.tuple [.var "Y", .bot (.var "X")])) :=
    .mutLoan (β := some c) rfl hcur (.inl rfl)
  have hdead : LftDead (Γ.killOpt (some b)) (some b) := by
    refine .mem fun hb => ?_
    simp only [LftCtx.killOpt, LftCtx.killOpt, Finset.mem_filter] at hb
    exact hb.2 ⟨b, Finset.mem_singleton_self b, .refl rfl⟩
  have hres : SubtypeM D Δ (Γ.killOpt (some b)) ∅ .regular
      (.mutLoan (some (.free c)) (.tuple [.var "Y", .bot (.var "X")]))
      (.resLoan (some (.free b)) (.tuple [.var "Y", .var "X"]) (.tuple [.var "Y", .var "X"])
        (some (.free c)) (.tuple [.var "Y", .bot (.var "X")])) := by
    refine .resLoanDeadRight (α := some b) (β := some c) rfl rfl (by simp) hdead
      (.refl rfl) (.tuple rfl rfl rfl fun i hi => ?_)
    match i, hi with
    | 0, _ => exact .refl rfl
    | 1, _ => exact .symm (.bot rfl (.refl rfl))
  have hinner : SubtypeM D Δ Γ ∅ .regular
      (.box (.mutLoan (some (.free c)) (.tuple [.var "Y", .bot (.var "X")])))
      (.box (.mutLoan (some (.free b))
        (.resLoan (some (.free b)) (.tuple [.var "Y", .var "X"]) (.tuple [.var "Y", .var "X"])
          (some (.free c)) (.tuple [.var "Y", .bot (.var "X")])))) :=
    .box rfl rfl (.mutLoanRightForget (α := some b) rfl rfl (by simp) hres hloan)
  have hsub : SubtypeM D Δ Γ ∅ .regular (field b c) (target c) := by
    refine .adt (αs := []) (αs' := []) rfl rfl hW rfl (fun i hi => by simp at hi) rfl
      fun j hj => ?_
    match j, hj with
    | 0, _ =>
        have hv : W_d.tyVarVariance 0 = .contravariant := by
          simp [TypeDecl.tyVarVariance, hWtv]
        have hm : W_d.adtMode 0 .regular = .regular := by
          simp [TypeDecl.adtMode, hWcall]
        rw [hv, hm]
        exact .contravariant hinner
  have htarget : Forgettable D Δ Γ ∅ false (target c) := by
    refine .adt (αs := []) rfl hW (by simp [hWl]) (by simp [hWtv]) ?_ ?_
    · exact ⟨W_d, hW, by simp [hWlc]⟩
    · intro j hj hsel
      match j, hj with
      | 0, _ => exact .box rfl hloan
  exact .subtype hsub htarget

end BorrowCheck.BC.Tests.FieldEndableSource

end
