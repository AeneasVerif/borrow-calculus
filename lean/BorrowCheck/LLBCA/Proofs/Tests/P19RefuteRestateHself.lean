module

public import BorrowCheck.BC.Proofs.ExtSubtypingCut

@[expose] public section

/-! Scratch (never imported, never committed): the hypothesis `hself` of
`Selfref19Restate.Deep.persist` is unsatisfiable for every declared `T`.

`hself` quantifies over *every* argument list `τs` (no arity premise), and asks that field `k0`
be `Box(T⟨αs, τs⟩)` verbatim. The declared field type has a fixed shape, so its instance cannot
echo argument lists of two different lengths. Hence `Deep.persist` only applies to undeclared
`T`, for which no ExtSubtype rule that reads a declaration (Adt, Adt-Struct, Cons-Adt) fires. -/

namespace BorrowCheck.BC.P19RefuteRestate

/-- The hypothesis `hself` of `Deep.persist`, verbatim. -/
def HSelf (D : DeclCtx) (T : String) (k0 : Nat) : Prop :=
  ∀ T_d, D.HasTypeDecl T T_d → ∀ αs τs γs τf, αs.length = T_d.lifetimes.length →
    T_d.fieldTypes 0 αs τs γs = τf →
    τf[k0]? = some (.box (.adt T (αs.map LftVar.ofOpt) τs))

private theorem subst_box_adt {B : TypeDecl} {L : List (Option LftVar)} {d : Value}
    {T : String} {L' : List (Option LftVar)}
    (h0 : d.substDecl B L [] = .box (.adt T L' []))
    (h1 : d.substDecl B L [.var "Z"] = .box (.adt T L' [.var "Z"])) :
    False := by
  cases d with
  | box d' =>
      simp only [Value.substDecl, Value.box.injEq] at h0 h1
      cases d' with
      | var a =>
          simp only [Value.substDecl, TypeDecl.tyArg] at h0
          split at h0
          · simp at h0
          · simp at h0
      | adt U βs υs =>
          simp only [Value.substDecl, Value.adt.injEq] at h0 h1
          have l0 := congrArg List.length h0.2.2
          have l1 := congrArg List.length h1.2.2
          simp only [List.length_map, List.length_nil, List.length_cons] at l0 l1
          omega
      | lit _ => simp [Value.substDecl] at h0
      | tuple _ => simp [Value.substDecl] at h0
      | mutBorrow _ _ _ => simp [Value.substDecl] at h0
      | shrBorrow _ _ => simp [Value.substDecl] at h0
      | mutLoan _ _ => simp [Value.substDecl] at h0
      | shrLoan _ _ => simp [Value.substDecl] at h0
      | resBorrow _ _ _ _ => simp [Value.substDecl] at h0
      | resLoan _ _ _ _ _ => simp [Value.substDecl] at h0
      | box _ => simp [Value.substDecl] at h0
      | cons _ _ _ _ => simp [Value.substDecl] at h0
      | bot _ => simp [Value.substDecl] at h0
      | fnPtr _ _ _ _ => simp [Value.substDecl] at h0
      | symbolic _ _ => simp [Value.substDecl] at h0
      | ifThenElse _ _ _ => simp [Value.substDecl] at h0
  | var a =>
      simp only [Value.substDecl, TypeDecl.tyArg] at h0
      split at h0
      · simp at h0
      · simp at h0
  | lit _ => simp [Value.substDecl] at h0
  | tuple _ => simp [Value.substDecl] at h0
  | mutBorrow _ _ _ => simp [Value.substDecl] at h0
  | shrBorrow _ _ => simp [Value.substDecl] at h0
  | mutLoan _ _ => simp [Value.substDecl] at h0
  | shrLoan _ _ => simp [Value.substDecl] at h0
  | resBorrow _ _ _ _ => simp [Value.substDecl] at h0
  | resLoan _ _ _ _ _ => simp [Value.substDecl] at h0
  | adt _ _ _ => simp [Value.substDecl] at h0
  | cons _ _ _ _ => simp [Value.substDecl] at h0
  | bot _ => simp [Value.substDecl] at h0
  | fnPtr _ _ _ _ => simp [Value.substDecl] at h0
  | symbolic _ _ => simp [Value.substDecl] at h0
  | ifThenElse _ _ _ => simp [Value.substDecl] at h0

/-- **`hself` is false for every declared `T`.** -/
theorem hself_false {D : DeclCtx} {T : String} {k0 : Nat} {T_d : TypeDecl}
    (hT : D.HasTypeDecl T T_d) : ¬ HSelf D T k0 := by
  intro h
  let αs : List (Option Lifetime) := List.replicate T_d.lifetimes.length none
  have hα : αs.length = T_d.lifetimes.length := List.length_replicate
  have h0 := h T_d hT αs [] [] _ hα rfl
  have h1 := h T_d hT αs [.var "Z"] [] _ hα rfl
  simp only [TypeDecl.fieldTypes, List.getElem?_map] at h0 h1
  cases hd : (T_d.ctor 0).types[k0]? with
  | none => rw [hd] at h0; simp at h0
  | some d =>
      rw [hd] at h0 h1
      simp only [Option.map_some, Option.some.injEq] at h0 h1
      exact subst_box_adt h0 h1

/--
info: 'BorrowCheck.BC.P19RefuteRestate.hself_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms hself_false

end BorrowCheck.BC.P19RefuteRestate

end
