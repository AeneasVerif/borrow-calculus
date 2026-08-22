/-
  Scratch.Alternation — is a two-step `consAdt`/`adtStruct` alternation
  INHABITED?

  §0.005 reduced the growth question to: does the *field*-premise endpoint graph
  admit arbitrarily long **inhabited** paths?  This module attacks the weakest
  link at the cheapest size — **two** steps.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTCompose

namespace BorrowCheck.BC
namespace Alternation

abbrev Δ : TyVarCtx := TyVarCtx.empty
abbrev Γ : LftCtx := LftCtx.empty
def x : Value := .lit .i32

/-- `J⟨W⟩`, one **nullary** constructor — the alternation's floor. -/
def Jdecl : TypeDecl where
  lifetimes := []
  typeVars := [⟨"W", .covariant⟩]
  constructors := [⟨[]⟩]
  move := none
  forget := none
  «end» := [false]
  lifetimeConstraints := ∅

def A : Value := .adt "J" [] [x]
def C : Value := .cons "J" 0 [] [x] []

/-- `K`, one constructor whose single field type is the **constructor value**
    `C`.  ⚠ This is the shape §0.005.3 found `WfVariance` permits
    (`DeclWellFormed.lean:192-194`) and which the shape argument therefore
    cannot exclude. -/
def Kdecl : TypeDecl where
  lifetimes := []
  typeVars := []
  constructors := [⟨[C]⟩]
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def Dk : DeclCtx :=
  ⟨fun s => if s = "J" then some Jdecl else if s = "K" then some Kdecl else none⟩

theorem J_ctors : (Dk.lookup "J").constructors.length = 1 := rfl
theorem J_fields : (Dk.lookup "J").fieldTypes 0 [] [x] = [] := rfl
theorem K_ctors : (Dk.lookup "K").constructors.length = 1 := rfl
/-- ✅ `substDecl` leaves the closed field type alone, so `K`'s field type really
    is the constructor value `C`. -/
theorem K_fields : (Dk.lookup "K").fieldTypes 0 [] [] = [C] := by
  simp [TypeDecl.fieldTypes, TypeDecl.ctor, Kdecl, Dk, DeclCtx.lookup,
    Value.substDecl, C, x]

/-! ## Step 2 (inner): `adtStruct`, `A ≤ C` -/

def hInner : SubtypeT Dk Δ Γ A C :=
  .adtStruct 1 rfl rfl J_ctors (.refl rfl) J_fields rfl
    (fun k hk => absurd hk (by simp))

/-! ## Step 1 (outer): `consAdt`, whose FIELD premise is `hInner` -/

def KC : Value := .cons "K" 0 [] [] [A]
def KA : Value := .adt "K" [] []

def hOuter : SubtypeT Dk Δ Γ KC KA :=
  .consAdt 2 rfl rfl (.refl rfl) (by rw [K_ctors]; omega) K_fields rfl
    (fun k hk => match k, hk with
      | 0, _ => hInner
      | (_ + 1), hk => absurd hk (by simp))

/-! ## ⚠⚠ THE ANSWER: it IS inhabited, and both steps are unfolding nodes -/

/-- ✅✅ **A two-step alternation exists**: a `consAdt` whose field premise is
    itself derived by `adtStruct`.  `hOuter` elaborates, so the path
    `(cons K …, adt K …) →consAdt-field (adt J …, cons J …) →adtStruct` is
    **inhabited**. -/
theorem two_step_alternation_inhabited :
    ∃ h : SubtypeT Dk Δ Γ KC KA, h = hOuter := ⟨hOuter, rfl⟩

/-- ✅ Both steps really are ADT-unfolding nodes — the derivation carries **two**
    stamps, `2` (the `consAdt`) and `1` (the `adtStruct`).  So the alternation is
    not an artefact of some non-unfolding shortcut. -/
theorem hOuter_stamps : DerivSkel.stamps hOuter.nodes = [2, 1] := by
  simp [hOuter, hInner, SubtypeT.nodes, SubtypeT.skel,
    DerivSkel.nodes_unfold .consAdt rfl, DerivSkel.nodes_unfold .adtStruct rfl,
    DerivSkel.nodes_ordinary .refl rfl, DerivSkel.stamps, DerivSkel.stamp,
    listUpTo]

/-! ## ⚠ …but it BOTTOMS OUT, and here is exactly why

`J`'s constructor is **nullary**, so the inner `adtStruct` has **no** field
premises and the path stops at depth 2.

📐 To iterate, each `adtStruct` would have to present a field premise that is
again a `consAdt` — i.e. `J`'s constructor would need a field whose substituted
type is a `.cons`, and the constructor **value** on the other side would have to
supply a matching component. ⚠ **Both sides' components come from the endpoint
values**, which are fixed and finite: `consAdt` takes `υs[k] ⊂ v₀` and
`adtStruct` takes `υs[k] ⊂ v₁`. **Every iteration consumes one level of nesting
from one of the two endpoint values.**

⚠ **So iteration at FIXED endpoints is bounded by the endpoints' nesting depth
unless `substDecl` reintroduces depth** — and in this witness it cannot, because
`K`'s field type is a **closed** value, constant in the type arguments.  Making
it depend on the arguments is the next experiment, and is what §0.005.4's
"inhabited path" question really turns on. -/

theorem bottoms_out : (Dk.lookup "J").fieldTypes 0 [] [x] = [] := J_fields

#print axioms two_step_alternation_inhabited
#print axioms hOuter_stamps

end Alternation
end BorrowCheck.BC
