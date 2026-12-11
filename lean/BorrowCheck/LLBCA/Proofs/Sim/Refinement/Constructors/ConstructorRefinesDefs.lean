module

public import BorrowCheck.BC.Compatibility
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor information added to an initial annotation, preserving its own
    arguments, borrow/loan lifetimes, and ordinary-borrow promises. Empty mutable loans and nonempty
    borrows admit changes underneath. Empty-future reserved loans refine their
    future, and nonempty-future reserved borrows refine their promise view;
    their other metadata and the remaining opaque forms stay fixed. A folded
    ADT is refined only to a constructor without existential lifetimes, as
    Eval-Match-Adt does when it instantiates none. A set of variants refines to
    the view of one of its present constructors (BC `Eval-Match-Variants` through a shared
    borrow), its fields refining pointwise. -/
def ConstructorRefines (D : DeclCtx) (old new : Ty) : Prop :=
  match old, new with
  | .box σ, .box η => ConstructorRefines D σ η
  | .mutBorrow (some α) promise σ, .mutBorrow (some β) promise' η =>
      β = α ∧ promise' = promise ∧ ConstructorRefines D σ η
  | .shrBorrow (some α) σ, .shrBorrow (some β) η =>
      β = α ∧ ConstructorRefines D σ η
  | .mutLoan none σ, .mutLoan none η => ConstructorRefines D σ η
  | .shrLoan α σ, .shrLoan β η => β = α ∧ ConstructorRefines D σ η
  | .tuple σs, .tuple ηs =>
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .cons T c τs σs, .cons U n υs ηs =>
      U = T ∧ n = c ∧ υs = τs ∧
      σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | .adt T αs τs, .cons U n υs ηs =>
      U = T ∧ υs = τs ∧ ∃ T_d, D.HasTypeDecl T T_d ∧
      n < T_d.constructors.length ∧ T_d.ctorExists n = [] ∧
      (T_d.fieldTypes n (αs.map LftVar.toFree?) τs).length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < (T_d.fieldTypes n (αs.map LftVar.toFree?) τs).length),
        ConstructorRefines D (T_d.fieldTypes n (αs.map LftVar.toFree?) τs)[i] ηs[i]
  | .resLoan α p c none f, .resLoan α' p' c' none f' =>
      α' = α ∧ p' = p ∧ c' = c ∧ ConstructorRefines D f f'
  | .resBorrow α p (some β) f, .resBorrow α' p' (some β') f' =>
      α' = α ∧ β' = β ∧ f' = f ∧ ConstructorRefines D p p'
  | .variants T τs V, .cons U n υs ηs =>
      U = T ∧ υs = τs ∧ ∃ σs, Variants.lookup V n = some σs ∧ σs.length = ηs.length ∧
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ConstructorRefines D σs[i] ηs[i]
  | _, _ => new = old
termination_by sizeOf new
decreasing_by
  all_goals
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

/-- Proof-only companion of `ConstructorRefines`, clause for clause: the refinement changes the
    reservation view of a reserved borrow only when its reservation lifetime is dead. The
    reservation view of a live reserved borrow is not accessible (no `PlaceProj` rule enters it),
    so nothing constrains the source below it; constructor refinements reaching the pullback
    lemmas never refine there. -/
def ResStable (D : DeclCtx) (Γ : LftCtx) (old new : Ty) : Prop :=
  match old, new with
  | .box σ, .box η => ResStable D Γ σ η
  | .mutBorrow (some _) _ σ, .mutBorrow (some _) _ η => ResStable D Γ σ η
  | .shrBorrow (some _) σ, .shrBorrow (some _) η => ResStable D Γ σ η
  | .mutLoan none σ, .mutLoan none η => ResStable D Γ σ η
  | .shrLoan _ σ, .shrLoan _ η => ResStable D Γ σ η
  | .tuple σs, .tuple ηs =>
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ResStable D Γ σs[i] ηs[i]
  | .cons _ _ _ σs, .cons _ _ _ ηs =>
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ResStable D Γ σs[i] ηs[i]
  | .adt T αs τs, .cons _ n _ ηs =>
      ∀ T_d, D.HasTypeDecl T T_d →
      ∀ i (hi : i < ηs.length) (hi' : i < (T_d.fieldTypes n (αs.map LftVar.toFree?) τs).length),
        ResStable D Γ (T_d.fieldTypes n (αs.map LftVar.toFree?) τs)[i] ηs[i]
  | .resLoan _ _ _ none f, .resLoan _ _ _ none f' => ResStable D Γ f f'
  | .resBorrow α p (some _) _, .resBorrow _ p' (some _) _ =>
      (LftDead Γ (LftVar.toFree? α) ∨ p' = p) ∧ ResStable D Γ p p'
  | .variants _ _ V, .cons _ n _ ηs =>
      ∀ σs, Variants.lookup V n = some σs →
      ∀ i (hi : i < ηs.length) (hi' : i < σs.length), ResStable D Γ σs[i] ηs[i]
  | _, _ => True
termination_by sizeOf new
decreasing_by
  all_goals
    simp_wf <;> first
    | omega
    | have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi)
      omega

end BorrowCheck.BC

end
