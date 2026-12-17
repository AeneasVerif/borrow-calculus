module

public import BorrowCheck.BL.Typing.InvShape
public import BorrowCheck.BL.Typing.RuleMatchShrI
public import BorrowCheck.BL.Typing.RuleShrLoanI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: `match` on the owner's own place inside its own shared loan: the place up to the first shared loan focused
    at `mut`, then fields, constructor fields, boxes and ended mutable loans (`MatchOwnOk`, contained in case 3 of the
    split). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

/-- A projection inside a lent content through tuple fields, constructor fields, boxes and ended mutable loans, with
    its path in BC and its steps. -/
inductive LoanPath (Γ : LftCtx) : Ty → List Proj → PathElems → Ty → List SStep → Prop
  | base {τ : Ty} : LoanPath Γ τ [] [] τ []
  | field {τs : List Ty} {i : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStep}
      (hi : i < τs.length) : LoanPath Γ τs[i] P Pi τ' ss →
      LoanPath Γ (.tuple τs) (.tupleField i :: P) (.field i :: Pi) τ' (.tup i :: ss)
  | cons {Tn : String} {n : Nat} {τs υs : List Ty} {f : Nat} {P : List Proj} {Pi : PathElems} {τ' : Ty}
      {ss : List SStep} (hf : f < υs.length) : LoanPath Γ υs[f] P Pi τ' ss →
      LoanPath Γ (.cons Tn n τs υs) (.consField Tn n f :: P) (.field f :: Pi) τ' (.con n f :: ss)
  | box {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStep} :
      LoanPath Γ τ P Pi τ' ss → LoanPath Γ (.box τ) (.deref :: P) (.deref :: Pi) τ' (.box :: ss)
  | mutLoan {α : Option Lifetime} {τ : Ty} {P : List Proj} {Pi : PathElems} {τ' : Ty} {ss : List SStep} :
      LftDead Γ α → LoanPath Γ τ P Pi τ' ss →
      LoanPath Γ (.mutLoan (LftVar.ofOpt α) τ) P (.loan :: Pi) τ' (.loan :: ss)

/-- The path elements after the first shared loan `Pi` enters in `τ` (before it: what `mut` crosses). -/
def afterShr : Ty → PathElems → Option PathElems
  | .shrLoan _ _, .loan :: Pi => some Pi
  | .box τ, .deref :: Pi => afterShr τ Pi
  | .mutLoan _ τ, .loan :: Pi => afterShr τ Pi
  | .mutBorrow _ _ τ_c, .deref :: Pi => afterShr τ_c Pi
  | .resLoan _ _ τ_c _ _, .loan :: Pi => afterShr τ_c Pi
  | .tuple τs, .field i :: Pi => if h : i < τs.length then afterShr τs[i] Pi else none
  | .cons _ _ _ υs, .field f :: Pi => if h : f < υs.length then afterShr υs[f] Pi else none
  | _, _ => none

/-- The path elements of `π` after its first shared loan. -/
def Env.shrTail (Ω : Env) (π : Path) : PathElems := ((Ω.lookup π.pos).bind (afterShr · π.projs)).getD []

/-- The number of projections of `Pi`. -/
def projCount (Pi : PathElems) : Nat := (Pi.filter (· != PathElem.loan)).length

/-- A path focused at `mut` to a shared loan: what follows the loan is what `afterShr` returns. -/
theorem afterShr_of_mut {Γ : LftCtx} {τ₀ τ_l : Ty} {a : Option LftVar} {P : List Proj} {Pi₁ Q : PathElems}
    (h : Ty.PlaceProj Γ τ₀ P .mut (.shrLoan a τ_l) Pi₁) : afterShr τ₀ (Pi₁ ++ .loan :: Q) = some Q := by
  refine Ty.PlaceProj.rec (motive := fun τ _ k τ' Pi _ => k = .mut → τ' = .shrLoan a τ_l →
    afterShr τ (Pi ++ .loan :: Q) = some Q) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h rfl rfl
  · intro _ _ _ _ _ h₂ _ ht; subst h₂ ht; simp [afterShr]
  · intro _ _ _ _ _ _ _ _ h₁ _ h₃ _ ih hk ht; subst h₁ h₃; simp [afterShr, ih hk ht]
  · intro _ _ _ _ _ _ _ _ _ _ h₁ _ h₃ _ _ ih hk ht; subst h₁ h₃; simp [afterShr, ih hk ht]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hk' _ hk _; subst hk; simp at hk'
  · intro _ _ _ _ _ _ _ _ h₁ h₂ _ _ ih hk ht; subst h₁ h₂; simp [afterShr, ih hk ht]
  · intro _ _ _ _ _ _ _ _ _ _ hk' _ _ hk _; exact absurd hk hk'
  · intro _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ _ _ _ ih hk ht; subst h₁ h₂; simp [afterShr, ih hk ht]
  · intro _ _ _ _ _ _ _ _ _ h₁ _ h₃ hi _ ih hk ht; subst h₁ h₃; simp [afterShr, hi, ih hk ht]
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h₁ _ h₃ hf _ ih hk ht; subst h₁ h₃; simp [afterShr, hf, ih hk ht]

/-- The proved condition of `match` on the owner's place inside its own shared loan: the place up to the first
    shared loan of its path is focused at `mut`; after the loan, fields, constructor fields, boxes and ended mutable
    loans lead to the scrutinee. -/
def MatchOwnOk (ok : LftCtx → Env → Place → Capa → Ty → Path → Prop) (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (Ω : Env) (p : Place) (π : Path) (T_d : TypeDecl) (τ : Ty) : Prop :=
  ∃ (π₁ : Path) (a : Option LftVar) (τ_l : Ty) (ss : List SStep),
    π = ⟨π₁.pos, π₁.projs ++ PathElem.loan :: Env.shrTail Ω π⟩ ∧
    ok Γ Ω ⟨p.var, p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))⟩ .mut (.shrLoan a τ_l) π₁ ∧
    LoanPath Γ τ_l (p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π))) (Env.shrTail Ω π) τ ss

end BorrowCheck.BL.RulesI
