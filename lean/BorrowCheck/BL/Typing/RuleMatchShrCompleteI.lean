module

public import BorrowCheck.BL.Typing.RuleMatchShrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6: below the first shared reference, the inner projection of `match` is exactly BC's place rule at `immut`. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC

private theorem ofOpt_eq_bind (α : Option Lifetime) : (do let a ← α; pure (LftVar.free a)) = LftVar.ofOpt α := by
  cases α <;> rfl

/-- Every projection BC's place rule accepts at `immut` is an inner projection, with some narrowing path. -/
theorem innerPath_of_placeProj {Γ : LftCtx} {τ τ' : Ty} {P : List Proj} {Pi : PathElems}
    (h : Ty.PlaceProj Γ τ P .immut τ' Pi) : ∃ ns, InnerPath Γ τ P Pi τ' ns := by
  generalize hk : Capa.immut = k at h
  induction h with
  | base hp he hp' => subst hp he hp'; exact ⟨[], .base⟩
  | derefBox he hp hp' _ ih => subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .box h⟩
  | derefMutBorrow he hp hp' _ _ ih => subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .«mut» h⟩
  | derefShrBorrow he hp hp' _ _ ih => subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .shr h⟩
  | enterMutLoan he hd hp hp' _ ih => rw [ofOpt_eq_bind] at he; subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .mutLoan hd h⟩
  | enterShrLoan he _ hp hp' _ ih => rw [ofOpt_eq_bind] at he; subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .shrLoan h⟩
  | enterResLoan he hα _ hp hp' _ ih => simp only [ofOpt_eq_bind] at he; subst he hp hp'; obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .resLoan hα h⟩
  | fieldTuple he hl hp hp' _ ih =>
    subst he hp hp'
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .field hi h⟩
  | fieldCons he hl hp hp' _ ih =>
    subst he hp hp'
    obtain ⟨hf, rfl⟩ := List.getElem?_eq_some_iff.mp hl
    obtain ⟨ns, h⟩ := ih hk; exact ⟨_, .cons hf h⟩

/-- `MatchShrOk` from a prefix at `mut` ending at a shared reference and any suffix BC's place rule accepts at
    `immut`. -/
theorem matchShrOk_of_placeProj {D : DeclCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {π π₁ : Path} {τ τ_r : Ty}
    {P₁ P₂ : List Proj} {Pi₂ : PathElems} {α : Lifetime}
    (hp : p.projs = P₁ ++ Proj.deref :: P₂) (hπ : π = ⟨π₁.pos, π₁.projs ++ PathElem.deref :: Pi₂⟩)
    (h₁ : Env.PlaceProj Γ Ω ⟨p.var, P₁⟩ .mut (.shrBorrow (some (LftVar.free α)) τ_r) π₁)
    (h₂ : Ty.PlaceProj Γ τ_r P₂ .immut τ Pi₂) : MatchShrOk Env.PlaceProj D Γ Ω p π τ :=
  let ⟨ns, h⟩ := innerPath_of_placeProj h₂
  ⟨P₁, P₂, π₁, Pi₂, α, τ_r, ns, hp, hπ, h₁, h⟩

end BorrowCheck.BL.RulesI
