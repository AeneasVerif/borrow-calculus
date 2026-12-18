module

public import BorrowCheck.BL.Sem.OwnRefinePureLoc
public import BorrowCheck.BL.Spec.PayEdit
public import BorrowCheck.BL.Spec.PaySpine
public import BorrowCheck.BL.Spec.Congr
public import BorrowCheck.BL.Spec.InvertLe
public import BorrowCheck.BL.Spec.PayGuard
public import BorrowCheck.BL.Spec.PlainBelow

@[expose] public noncomputable section

/-! The walk through references, keys and owner nodes: the steps `ref`, `key`, `own` (`GetAtP`, `SetAtP`, `ReachP`)
    and the hypothesis on its stacks (`STK`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Decl

variable [Adts] {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

theorem adt_pinOf {k : Nat} :
    (shareIn ι (ctorTy T_d T αs τs k)).pinOf = (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).pinOf := by
  simp [shareIn_cons, Share.con, shareIn_adt', Share.pinOf]

theorem adt_silent {k : Nat} (d : CAtom → Bool) :
    (shareIn ι (ctorTy T_d T αs τs k)).silent d = (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).silent d := by
  simp [shareIn_cons, Share.con, shareIn_adt', Share.silent]

theorem adt_hollow {k : Nat} (d : CAtom → Bool) :
    (shareIn ι (ctorTy T_d T αs τs k)).hollow d = (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).hollow d := by
  simp [shareIn_cons, Share.con, shareIn_adt', Share.hollow]

theorem adt_hd_closed (d : CAtom → Bool) :
    (∀ L, (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).hd d ≠ .none L) ∧
      ∀ T' L, (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).hd d ≠ .show T' L := by
  rw [shareIn_adt']
  simp only [Share.hd]
  cases Leaf.unfoldEx (Shape.adt T (τs.map ι.shapeOf)) (BCLeaf.args (ι.argSks τs))
      (ι.lft none :: αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) with
  | nil => simp [Head.ofNomAlts]
  | cons _ _ => simp only [Head.ofNomAlts]; split_ifs <;> simp

end Decl

end BorrowCheck.BL
