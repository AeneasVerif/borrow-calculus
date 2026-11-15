module

public import BorrowCheck.BC.Proofs.ExtSubtypingCut

@[expose] public section

/-! Counterexample to the cut property `ExtSubtype.HideCut` of VR-E (#19).

```text
struct S := ∃'x. S { f : bool }
```

* VR-E's ghost link: the unfolded content view `κ = S{false-free bool}` (the constructor
  application `cons S 0 [] [bool]`) folds to the ghost `S` at the hidden `γ`
  (ExtSubtype-Cons-Adt, hide set `{γ}`).
* A plain BC ghost step (no hide, no reveal) anticipates a mutable loan on the ghost:
  `S ≤ mut_loan ∅ S` (ExtSubtype-MutableLoan-Same).
* No hide-only extended subtyping derivation relates any renaming of `κ` to
  `mut_loan ∅ S`: every rule concluding with a mutable loan on the right seals its
  premise, and sealed (plain) subtyping does not fold
  (`ExtSubtype.not_cons_mutLoan_adt`).

The step needs no reveal and no hide, so restricting the cut to hide-only or reveal-only
ghost steps does not help either. -/

namespace BorrowCheck.BC.Tests.ExtSubtypingCutCounterexample

open BorrowCheck.BC

/-- `struct S := ∃'x. S { f : bool }`. -/
def S_d : TypeDecl where
  name := "S"
  lifetimes := []
  typeVars := []
  constructors :=
    [{ name := none, «exists» := [⟨"x"⟩], fields := [{ name := none, type := .lit .bool }] }]
  move := none
  copy := none
  forget := []
  call := []
  lifetimeConstraints := ∅

def D : DeclCtx := ⟨[S_d], []⟩

theorem hasTypeDecl_S : D.HasTypeDecl "S" S_d := by
  simp [DeclCtx.HasTypeDecl, D, S_d]

theorem allCtorsExist_S : D.AllCtorsExist "S" := by
  intro T_d hT_d n hn
  simp only [DeclCtx.HasTypeDecl, D, S_d, List.find?_cons, decide_true,
    Option.some.injEq] at hT_d
  subst hT_d
  simp only [List.length_cons, List.length_nil] at hn
  obtain rfl : n = 0 := by omega
  simp [TypeDecl.ctorExists, TypeDecl.ctor]

/-- The content view: the unfolded constructor application. -/
def κ : Value := .cons "S" 0 [] [.lit .bool]

/-- The folded ghost. -/
def τ : Value := .adt "S" [] []

theorem fieldTypes_S (γ : Lifetime) :
    S_d.fieldTypes 0 [] [] ([γ].map some) = [.lit .bool] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, S_d, Constructor.types, Value.substDecl]

/-- VR-E's ghost link: `κ` folds to `τ` at the hidden `γ`. -/
theorem link (Δ : TyVarCtx) (Γ : LftCtx) (γ : Lifetime) :
    ExtSubtype D Δ ⟨Γ, {γ}, ∅, ∅⟩ ∅ .regular κ τ := by
  refine .consAdt (T_d := S_d) (n := 0) (αs' := []) (τs := []) (τs' := [])
    (υs := [.lit .bool]) (τf := [.lit .bool]) (γs := [γ])
    (Γs := [⟨Γ, ∅, ∅, ∅⟩]) rfl rfl hasTypeDecl_S rfl rfl (fun _ hj => by simp at hj)
    (by simp [S_d]) rfl (by simp) (by simp) (fun _ hi => by simp at hi)
    (fun _ hj => by simp at hj) (fieldTypes_S γ) rfl ?_ rfl ?_
  · refine ⟨fun k => ?_, ?_, ?_, ?_, ?_⟩
    · match k with
      | ⟨0, _⟩ => rfl
    · simp [ExtLftCtx.withHide]
    · simp [ExtLftCtx.withHide]
    · intro k j hkj
      match k, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hkj
    · intro k
      simp [ExtLftCtx.withHide, ExtLftCtx.exists]
  · intro k hk _
    match k, hk with
    | 0, _ => exact .refl rfl rfl (by simp [ExtLftCtx.NoForbidden, ExtLftCtx.forbidden,
        ExtLftCtx.exists])

/-- A plain BC ghost step: anticipating a mutable loan. -/
theorem step (Δ : TyVarCtx) (Γ : LftCtx) :
    ExtSubtype D Δ ⟨Γ, ∅, ∅, ∅⟩ ∅ .regular τ (.mutLoan none τ) :=
  .mutLoanSame (α := none) rfl rfl (fun _ h => by cases h)
    (.refl rfl rfl (by simp [ExtLftCtx.NoForbidden, τ, Value.lifetimes]))

/-- The cut property of VR-E's ghost link fails. -/
theorem not_hideCut : ¬ ExtSubtype.HideCut := by
  intro hcut
  obtain ⟨ρ', H', -, -, h⟩ := hcut D .empty .empty .empty {⟨"γ"⟩} {⟨"γ"⟩} ∅ ∅ id κ τ
    (.mutLoan none τ) subset_rfl (fun _ _ => rfl)
    (by rw [Value.substLifetimes_id]; exact link .empty .empty ⟨"γ"⟩)
    (step .empty .empty) id (by simp)
  have hκ : κ.substLifetimes ρ' = κ := by
    simp [κ, Value.substLifetimes]
  rw [hκ] at h
  exact ExtSubtype.not_cons_mutLoan_adt allCtorsExist_S h

/--
info: 'BorrowCheck.BC.Tests.ExtSubtypingCutCounterexample.not_hideCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_hideCut

end BorrowCheck.BC.Tests.ExtSubtypingCutCounterexample

end
