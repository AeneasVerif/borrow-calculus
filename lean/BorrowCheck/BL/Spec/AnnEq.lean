module

public import BorrowCheck.BL.Spec.TyCode
public import BorrowCheck.BC.Proofs.AnnotationEquivalenceCore
public import BorrowCheck.BC.Proofs.LayoutEquivalentSubtyping
public import BorrowCheck.BC.Proofs.WellFormed

@[expose] public section

/-! Types equal up to the free lifetimes inside their layout annotations, and BC's invariance under it. -/

namespace BorrowCheck.BC

/-- Erase the free lifetimes inside the layout annotations (the type of a bottom, the type arguments of a
    constructor application); the bound ones are kept. -/
def Ty.eraseAnn : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .symbolic s l => .symbolic s l
  | .mutBorrow α τ_p τ_c => .mutBorrow α τ_p.eraseAnn τ_c.eraseAnn
  | .mutLoan α τ => .mutLoan α τ.eraseAnn
  | .shrBorrow α τ => .shrBorrow α τ.eraseAnn
  | .shrLoan α τ => .shrLoan α τ.eraseAnn
  | .resBorrow α τ_p β τ_f => .resBorrow α τ_p.eraseAnn β τ_f.eraseAnn
  | .resLoan α τ_p τ_c β τ_f => .resLoan α τ_p.eraseAnn τ_c.eraseAnn β τ_f.eraseAnn
  | .box τ => .box τ.eraseAnn
  | .bot τ => .bot τ.skel
  | .tuple τs => .tuple (τs.map Ty.eraseAnn)
  | .adt T αs τs => .adt T αs (τs.map Ty.eraseAnn)
  | .cons T n τs υs => .cons T n (τs.map Ty.skel) (υs.map Ty.eraseAnn)
  | .fnPtr n C τs τ => .fnPtr n C (τs.map Ty.eraseAnn) τ.eraseAnn
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.eraseAnn τ₁.eraseAnn
  | .variants T τs V => .variants T (τs.map Ty.skel) (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map Ty.eraseAnn))

theorem Ty.eraseAnn_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    (Ty.variants T τs V).eraseAnn =
      .variants T (τs.map Ty.skel) (V.map (Option.map (List.map Ty.eraseAnn))) := by
  simp only [Ty.eraseAnn, Ty.variants.injEq, true_and]
  congr 1; funext υs?; cases υs? <;> rfl

/-- Equal up to the free lifetimes inside layout annotations. -/
def Ty.AnnEq (τ τ' : Ty) : Prop := τ.eraseAnn = τ'.eraseAnn

end BorrowCheck.BC
