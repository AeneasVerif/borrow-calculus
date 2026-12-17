module

public import BorrowCheck.BL.Typing.RuleOpI
public import BorrowCheck.BL.Typing.RuleConsI
public import BorrowCheck.BL.Typing.RuleEntryI
public import BorrowCheck.BL.Typing.RuleAssignI
public import BorrowCheck.BL.Typing.RuleReorgI
public import BorrowCheck.BL.Typing.CallStep

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: Eval-Call, what its pieces share: the callee's naming and what a callee returns. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

theorem callAct_mem {f_d : FunDecl} {αs : List Lifetime} (hα : αs.length = f_d.lifetimes.length) {α : Lifetime}
    (h : α ∈ f_d.lifetimes) : ∃ i, ∃ hi : i < αs.length, callAct f_d αs α = αs[i] := by
  obtain ⟨j, hj⟩ : ∃ j, f_d.lifetimes.findIdx? (fun β => decide (β = α)) = some j :=
    Option.isSome_iff_exists.1 (by rw [List.findIdx?_isSome]; exact List.any_eq_true.2 ⟨α, h, by simp⟩)
  have hjl : j < αs.length := hα ▸ (List.findIdx?_eq_some_iff_getElem.1 hj).1
  exact ⟨j, hjl, by simp [callAct, hj, List.getElem?_eq_getElem hjl]⟩

/-- The callee's naming is the clock's naming of a call. -/
theorem subst_call_lft_eq {ι : Interp CAtom} {f_d : FunDecl} (hc : LftOk f_d) {αs : List Lifetime} {τs : List Ty}
    (hα : αs.length = f_d.lifetimes.length) :
    (ι.subst (f_d.substParams (αs.map some) τs)).lft = callLft ι (callAct f_d αs) (f_d.lftCtx hc).live := by
  funext a
  rcases a with _ | γ
  · rfl
  · rw [subst_call_lft hα]
    simp [callLft, callNaming, FunDecl.lftCtx]

variable (GF : BundledGFunctors) [PLHeapGS GF] [WpGS GF] (D : DeclCtx) [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]

/-- What a callee entered through the bracket returns: the interfaces of the bracket, and its postcondition, whose
    frame carries the caller's rest. -/
def callRetAt (E : PL.Env) (ι : Interp CAtom) (F : Iface) (Γ Γf : LftCtx) (ιf : Interp CAtom) (Ωm : Env)
    (J : tProp GF CI) (f_d : FunDecl) (hc : LftOk f_d) (E_f : PL.Env) : IProp GF :=
  iprop(∃ (F' F'' : Iface) (σf : Subst), ⌜ReturnsAt ι Γ F Γf ιf F' F'' ∧ AgreeI D f_d.tyVarCtx ιf σf F'⌝ ∗
    postI GF D σf E_f F' ιf (frameI F'' iprop(envOwnI GF D (envLoc E) ι Ωm ∗ J)) (retOutB D f_d hc) .return)

end BorrowCheck.BL.RulesI
