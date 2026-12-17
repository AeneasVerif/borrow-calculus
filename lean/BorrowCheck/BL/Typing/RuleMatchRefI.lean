module

public import BorrowCheck.BL.Typing.RuleMatchOwnPathI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: case 4 of `Eval-Match-Adt` (`readnode-r10.md` §5.1, §5.2): `MatchRefOk⁺`, its completeness against the SPLIT,
    and the type-level facts of the rule — the reference cell read through `shareIn` (`GetAtG`), BC's write at the
    place split at the owner's loan and at the cell (`SetAtG` of the narrowed reference). -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC

/-- `MatchRefOk⁺`: the place up to its first shared loan focused at `mut`; after the loan, BC's place rules at
    `immut` without Deref-SharedBorrow (`LoanPathP`) to a shared reference, its `deref`, and an inner projection. -/
def MatchRefOkP (ok : LftCtx → Env → Place → Capa → Ty → Path → Prop) (Γ : LftCtx) (Ω : Env) (p : Place)
    (π : Path) (τ : Ty) : Prop :=
  ∃ (π₁ : Path) (a : Option LftVar) (τ_l : Ty) (α : Lifetime) (τ_r : Ty) (P₁ P₂ : List Proj) (Pi₁ Pi₂ : PathElems)
    (ss : List SStepG) (ns : List NStep),
    π = ⟨π₁.pos, π₁.projs ++ PathElem.loan :: Env.shrTail Ω π⟩ ∧ Env.shrTail Ω π = Pi₁ ++ PathElem.deref :: Pi₂ ∧
    ok Γ Ω ⟨p.var, p.projs.take (p.projs.length - projCount (Env.shrTail Ω π))⟩ .mut (.shrLoan a τ_l) π₁ ∧
    p.projs.drop (p.projs.length - projCount (Env.shrTail Ω π)) = P₁ ++ Proj.deref :: P₂ ∧
    LoanPathP Γ τ_l P₁ Pi₁ (.shrBorrow (some (LftVar.free α)) τ_r) ss ∧ InnerPath Γ τ_r P₂ Pi₂ τ ns

theorem InnerPath.length_eq {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems} {ns : List NStep}
    (h : InnerPath Γ τ P Pi τ' ns) : P.length = projCount Pi := by
  induction h <;> simp_all [projCount]

theorem projCount_append (Pi Q : PathElems) : projCount (Pi ++ Q) = projCount Pi + projCount Q := by
  simp [projCount]

/-- §5.2: case 4 of the SPLIT is `MatchRefOk⁺`. -/
theorem matchRefOkP_of_loanRef {Γ : LftCtx} {Ω : Env} {p : Place} {π : Path} {τ : Ty}
    (h : MatchLoanRefOk Env.PlaceProj Γ Ω p π τ) : MatchRefOkP Env.PlaceProj Γ Ω p π τ := by
  obtain ⟨P₁, P₂, P₃, π₁, Pi₂, Pi₃, a, τ_l, α, τ_r, ss, ns, hpP, rfl, hp₁, h₂, h₃⟩ := h
  have hp₁' := hp₁
  obtain ⟨e₁, e₂, hx, hl, h₁⟩ := hp₁'
  have ht : Env.shrTail Ω ⟨π₁.pos, π₁.projs ++ PathElem.loan :: (Pi₂ ++ PathElem.deref :: Pi₃)⟩ =
      Pi₂ ++ PathElem.deref :: Pi₃ := by
    subst e₂; exact shrTail_of_mut hl h₁
  have hc : projCount (Pi₂ ++ PathElem.deref :: Pi₃) = (P₂ ++ Proj.deref :: P₃).length := by
    rw [projCount_append, ← h₂.length_eq]
    simp [projCount, h₃.length_eq]
  have hk : p.projs.length - (P₂ ++ Proj.deref :: P₃).length = P₁.length := by simp [hpP]
  refine ⟨π₁, a, τ_l, α, τ_r, P₂, P₃, Pi₂, Pi₃, ss, ns, by rw [ht], ht, ?_, ?_, h₂, h₃⟩
  · rw [ht, hc, hk, hpP, List.append_assoc, List.take_left' rfl]; exact hp₁
  · rw [ht, hc, hk, hpP, List.append_assoc, List.drop_left' rfl]

end BorrowCheck.BL.RulesI
