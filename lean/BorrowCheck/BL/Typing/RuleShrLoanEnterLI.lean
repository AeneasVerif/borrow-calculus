module

public import BorrowCheck.BL.Typing.RuleShrFreshLI
public import BorrowCheck.BL.Typing.RuleShrLoanEnterI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6 (`ldloan3`): `Rv-SharedBorrow-Loan` with BC's premises and no condition: the fresh line's walk (`shrWalkS`)
    at the loan's type `shrLoan α τ_l`, the loan relent at its own lifetime. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]
  [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]
  [IslandsIdxA GF CI interpI] [IslandsIdxLA GF CI interpI] [IslandsIdxUA GF CI interpI]

/-- THE RULE `Rv-SharedBorrow-Loan`: the wiring's statement, no further hypothesis. -/
theorem semRvV_shrBorrowLoanEnter
    (_hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ_l τ : Ty} {π : Path}
    {π' : PathElems} {P : List Proj} {α β : Lifetime}
    (hp : Env.PlaceProj Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π) (_hs : ¬ Env.NoShrAt Ω π)
    (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β)) (hτ : SemPlaceRefI GF D β Γ τ_l P τ π')
    (_hvl : Ty.ValidLifetimes Γ τ) :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow (some (LftVar.free β)) τ) Ω := by
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  obtain ⟨Ω', hw⟩ := envWrite_exists hp (.shrLoan (some (LftVar.free α)) (.shrLoan (some (LftVar.free α)) τ_l))
  exact semRvV_shrBorrowLoanEnter_ofWalk hp hβ hl hτ hw (shrWalkS hα hp hw)

/-- At the judgement, BC's derivation with the place walked semantically. -/
theorem rv_shrBorrowLoanEnter (hD : D.WellFormed) (ts : TypeSound D)
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : Place} {τ_l τ : Ty} {π : Path} {π' : PathElems} {P : List Proj}
    {α β : Lifetime}
    (hp : Env.PlaceProj Γ Ω p .noDerefShr (.shrLoan (some (LftVar.free α)) τ_l) π) (hs : ¬ Env.NoShrAt Ω π)
    (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β)) (hτ : Ty.PlaceProj Γ τ_l P (.deref β) τ π')
    (hvl : Ty.ValidLifetimes Γ τ) (hτs : SemPlaceRefI GF D β Γ τ_l P τ π') :
    SemRvI GF D hD Δ Γ Ω (.shrBorrow (p ++ P)) (.shrBorrow (some (LftVar.free β)) τ) Ω :=
  assign_tailF hD clExists ts (.shrBorrowLoan rfl hp hβ hl hτ hvl rfl)
    (semRvV_shrBorrowLoanEnter hD hp hs hβ hl hτs hvl)

section Inputs

variable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat}
  {l : Literal.Ty} {τ₀ τ₁ : Ty} {α₁ α₂ α β : Lifetime}

/-- BC's derivation and the rule at `bc_shrBorrowLoan_in_shr` (`x : shrLoan α₁ (shrLoan α τ₀, τ₁)`, `&x.0`). -/
theorem rv_shrBorrowLoan_in_shr (hD : D.WellFormed) (ts : TypeSound D) (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.tuple [.shrLoan (some α) τ₀, τ₁])))
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ τ₀) :
    EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) τ₀) Ω ∧
      SemRvI GF D hD Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some (LftVar.free β)) τ₀) Ω :=
  ⟨bc_shrBorrowLoan_in_shr hx hl hβ hαβ hv,
    rv_shrBorrowLoanEnter (P := []) hD ts (bc_placeProj_loan_in_shr hx hl) (not_noShrAt_in_shr hl) hβ hαβ
      (.base rfl rfl) hv placeRef_base⟩

/-- `τ₀ := mutLoan γ τ`, a class the old condition refused. -/
theorem rv_shrBorrowLoan_in_shr_mutLoan {γ : Option LftVar} {τ : Ty} (hD : D.WellFormed) (ts : TypeSound D)
    (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.tuple [.shrLoan (some α) (.mutLoan γ τ), τ₁])))
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ (.mutLoan γ τ)) :
    EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) (.mutLoan γ τ)) Ω ∧
      SemRvI GF D hD Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some (LftVar.free β)) (.mutLoan γ τ)) Ω :=
  rv_shrBorrowLoan_in_shr hD ts hx hl hβ hαβ hv

/-- `τ₀ := var t`, the other class the old condition refused. -/
theorem rv_shrBorrowLoan_in_shr_var {t : String} (hD : D.WellFormed) (ts : TypeSound D) (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.tuple [.shrLoan (some α) (.var t), τ₁])))
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) :
    EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) (.var t)) Ω ∧
      SemRvI GF D hD Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some (LftVar.free β)) (.var t)) Ω :=
  rv_shrBorrowLoan_in_shr hD ts hx hl hβ hαβ (by simp [Ty.ValidLifetimes, Ty.allLifetimes])

theorem bc_placeProj_loan_in_shr_shr (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.shrLoan (some α₂) (.tuple [.shrLoan (some α) τ₀, τ₁])))) :
    Env.PlaceProj Γ Ω ⟨x, [.tupleField 0]⟩ .noDerefShr (.shrLoan (some α) τ₀) ⟨i, [.loan, .loan, .field 0]⟩ :=
  .base rfl rfl hx hl (.enterShrLoan (α := some α₁) rfl rfl (by decide) (.enterShrLoan (α := some α₂) rfl rfl
    (by decide) (.fieldTuple (τs := [.shrLoan (some α) τ₀, τ₁]) rfl rfl rfl (by simp) (.base rfl rfl))))

theorem not_noShrAt_in_shr_shr
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.shrLoan (some α₂) (.tuple [.shrLoan (some α) τ₀, τ₁])))) :
    ¬ Env.NoShrAt Ω ⟨i, [.loan, .loan, .field 0]⟩ := fun h => by
  have := h _ hl
  simp [NoShrAlong] at this

/-- The rule at that input. -/
theorem rv_shrBorrowLoan_in_shr_shr (hD : D.WellFormed) (ts : TypeSound D) (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.shrLoan (some α₂) (.tuple [.shrLoan (some α) τ₀, τ₁]))))
    (hβ : LftLive Γ β) (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ τ₀) :
    SemRvI GF D hD Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some (LftVar.free β)) τ₀) Ω :=
  rv_shrBorrowLoanEnter (P := []) hD ts (bc_placeProj_loan_in_shr_shr hx hl) (not_noShrAt_in_shr_shr hl) hβ hαβ
    (.base rfl rfl) hv placeRef_base

end Inputs

end BorrowCheck.BL.RulesI
