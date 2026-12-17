module

public import BorrowCheck.BL.Sem.OwnShowNarrowZPureLoc
public import BorrowCheck.BL.Spec.PlainCode
public import BorrowCheck.BL.Spec.SoundLoans
public import BorrowCheck.BL.Sem.ShowEvLoc

@[expose] public noncomputable section

/-! The pure part of the owner's narrowing from the evidence: paths through ended loans (`GetAtL`, `SetAtL`,
    `ReachC`) and the narrowing of an evidence derivation along a path (`Nar`). -/

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL

open BorrowCheck.BC FromBC
open Worlds (dead dead_mono)

section Order

variable {W : Type} {A K B : Type} [Worlds W A] [Leaf K B] [LeafLe W K] {w : W}

theorem leR_loan_transfer {x u u' : Share A K B} {m : A} (hl : u'.layout = u.layout)
    (hd : ∀ v, w ≤ v → dead v m → v ⊩ x ≤ʳ u → v ⊩ x ≤ʳ u')
    (h : w ⊩ x ≤ʳ .life .none m u) : w ⊩ x ≤ʳ .life .none m u' :=
  leR_loan_right (fun v hv hm => hd v hv hm (leR_trans (leR_mono h hv) (life_dead_leR hm)))
    (by rw [layout_eq_of_leR h, hl]; rfl)

end Order

section Decl

variable [Adts] {D : DeclCtx} [AdtsDecls D] {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty}
  {ι : Interp CAtom} {W : Type} [Worlds W CAtom]

theorem layout_ctor_adt {n : Nat} :
    (shareIn ι (ctorTy T_d T αs τs n)).layout = (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)).layout := by
  simp [shareIn_cons, shareIn_adt', Share.con, Share.layout]

end Decl

end BorrowCheck.BL

