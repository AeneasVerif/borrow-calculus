module

public import BorrowCheck.BL.Typing.RuleMatchOwnRefI
public import BorrowCheck.BL.Typing.RuleMatchShrI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! L6: case 4, AGREEMENT at the place (piece (4) of `MatchRefCoreI` in backward form, as case 3's
    `place_shr_agree`): PL's evaluation of `P₁ ++ deref :: P₂` from the owner's cell ends at the constructor the
    narrowing read found below the shared reference. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS stateInterp)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]

theorem matchRef_tag_agree {ι : Interp CAtom} {S : PL.State} {Γ : LftCtx} {τ_l τa : Ty} {P₁ P₂ : List Proj}
    {Pi₁ : PathElems} {ss : List SStepG} {ns : List NStep} (hLP : LoanPathP Γ τ_l P₁ Pi₁ τa ss) (hF : τ_l.Formed D)
    (hI : InnerProj P₂ ns) {ℓc ℓ_y ℓk : PLoc} {u v vk : PL.Value} {b bk : BC.Shape} {Ly : Layout BC.Shape} {k : Nat}
    {vs : List PL.Value}
    (hR : RawI.ReadsPLG (GF := GF) S ℓc (shareIn ι τ_l) ss v) (hu : PL.Logic.StateReadC S ℓc.path ℓc.kind.tags u)
    (hp : Mem.IsPtr (GF := GF) v b ℓ_y Ly)
    (hRch : RawI.Reach (GF := GF) (Loc := PLoc) (Val := PL.Value) (B := BC.Shape) S ℓ_y ns ℓk)
    (hrk : Mem.reads (GF := GF) S ℓk vk) (hc : Mem.IsCon (GF := GF) (Loc := PLoc) vk bk k vs)
    {w : PL.Value} {π' : PL.Path} (he : PL.PlaceEval D S ℓc.path u (P₁ ++ Proj.deref :: P₂) w π') :
    ∃ T' τs' vs', w = .adt T' k τs' vs' := by
  obtain ⟨π₁, h₁⟩ := readsPLG_placeEval hLP hF hR hu
  obtain ⟨v₁, π₁', e₁, e₂⟩ := placeEval_split he
  obtain ⟨rfl, -⟩ := PL.PlaceEval.deterministic h₁ _ _ e₁
  obtain ⟨τ₀, τ₁, rfl, -⟩ := hp
  cases e₂ with
  | base e => cases e
  | fieldTuple _ _ e => cases e
  | fieldAdt _ _ e => cases e
  | deref ev e hrb _ _ h₃ =>
    cases e
    cases ev
    have hπ := reach_placeEval hRch hI hrb h₃
    subst hπ
    have hw := PL.StateRead.deterministic (placeEval_read h₃ hrb) hrk.read
    obtain ⟨T', τs', rfl, -⟩ := hc
    exact ⟨T', τs', vs, hw⟩

end BorrowCheck.BL.RulesI
