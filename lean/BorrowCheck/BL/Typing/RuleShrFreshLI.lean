module

public import BorrowCheck.BL.Typing.RuleShrFreshWI
public import BorrowCheck.BL.Sem.LdFreshEnvLLoc
public import BorrowCheck.BL.Spec.LdFreshWalk

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L6 (`ld7`, Route S): `Rv-SharedBorrow-Fresh` with BC's premises, no debt and no condition on the type. The root
    is normalised through live lenders and walked by the bracketed walk. -/

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [LeafI GF BCK] [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI]
  [IslandsO GF CI interpI] [IslandsIdx GF CI interpI] [IslandsIdxW GF CI interpI] [IslandsIdxHead GF CI interpI]
  [IslandsFin GF CI interpI]
  [IslandsIdxA GF CI interpI] [IslandsIdxLA GF CI interpI] [IslandsIdxUA GF CI interpI]

/-- `cl_walkS` through the judgements' clock. -/
theorem shrWalkS {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α : Lifetime}
    (hα : LftLive Γ α) (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π)
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω') : ShrWalk (GF := GF) (D := D) Δ Γ Ω Ω' p τ α := by
  intro ι σ F hA hf hv η S J
  rw [envOwnI_eq, envOwnI_eq]
  unfold ClG ClGo
  iintro ⟨HS, %w, %hi, %hvw, Hc⟩
  obtain ⟨hM, hl⟩ := view_live hvw
  imod (cl_walkS (Val := PL.Value) hM (by rintro (_ | a) ha; exacts [ha.elim, hl a ha]) (hl α hα) hp hw hf hv
    (shareIn_solid ι hA.solid τ) η (St := (S : Mem.St GF)) (J := J)) $$ [Hc HS] with ⟨%ℓb, %hm, HS, Hc⟩
  · isplitl [Hc]
    · iexact Hc
    · iexact HS
  imodintro
  iexists ℓb
  isplitr
  · ipureintro; exact hm
  isplitl [HS]
  · iexact HS
  iexists w, hi
  isplitr
  · ipureintro; exact hvw
  iexact Hc

/-- THE RULE `Rv-SharedBorrow-Fresh` (Route S): BC's premises, no debt, no condition on the type. -/
theorem semRvV_shrBorrowFreshS
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {τ : Ty} {π : Path} {α β : Lifetime}
    (hp : Env.PlaceProj Γ Ω p .noDerefShr τ π) (hβ : LftLive Γ β) (hl : LftGe Γ (some α) (some β))
    (hw : Env.Write Ω π (.shrLoan (some (LftVar.free α)) τ) Ω') :
    SemRvVFI GF D Δ Γ Ω (.shrBorrow p) (.shrBorrow (some (LftVar.free β)) τ) Ω' := by
  obtain ⟨α', hα'e, hα⟩ := hl.live_right β rfl hβ
  cases hα'e
  exact semRvV_shrBorrowFresh_ofWalk hp hβ hl (shrWalkS hα hp hw)

section Inputs

variable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {x : String} {i : Nat}
  {l : Literal.Ty} {τ₁ : Ty} {α₁ α₂ α β : Lifetime}

/-- BC enters a shared loan at a field of any type: `x : shr α₁ (τ₀, τ₁)`, `&x.0`. -/
theorem bc_shrFresh_in_shr {τ₀ : Ty} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.tuple [τ₀, τ₁]))) (hβ : LftLive Γ β)
    (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ τ₀) :
    EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) τ₀)
      (Ω.update i (.shrLoan (some α₁) (.tuple [.shrLoan (some α) τ₀, τ₁]))) :=
  .shrBorrowFresh rfl (.base rfl rfl hx hl (.enterShrLoan (α := some α₁) rfl rfl (by decide)
      (.fieldTuple (τs := [τ₀, τ₁]) rfl rfl rfl (by simp) (.base rfl rfl)))) hβ hαβ hv
    (.base rfl rfl hl (.shrLoan (α := some α₁) rfl rfl (by rfl) (.fieldTuple (τs := [τ₀, τ₁]) rfl rfl rfl (by simp)
      (.empty rfl)))) rfl

/-- BC's derivation and the rule at one input: `x : shr α₁ (τ₀, τ₁)`, `&x.0`. -/
def ShrFreshIn (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (x : String) (i : Nat) (α₁ α β : Lifetime) (τ₀ τ₁ : Ty) : Prop :=
  EvalRv D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some β) τ₀)
      (Ω.update i (.shrLoan (some α₁) (.tuple [.shrLoan (some α) τ₀, τ₁]))) ∧
    SemRvVFI GF D Δ Γ Ω (.shrBorrow ⟨x, [.tupleField 0]⟩) (.shrBorrow (some (LftVar.free β)) τ₀)
      (Ω.update i (.shrLoan (some α₁) (.tuple [.shrLoan (some α) τ₀, τ₁])))

/-- The rule is used at every BC derivation entering a shared loan, whatever the field's type. -/
theorem shrFresh_in_shr {τ₀ : Ty} (hx : Ω.pos x = some i)
    (hl : Ω.lookup i = some (.shrLoan (some α₁) (.tuple [τ₀, τ₁]))) (hβ : LftLive Γ β)
    (hαβ : LftGe Γ (some α) (some β)) (hv : Ty.ValidLifetimes Γ τ₀) :
    ShrFreshIn (GF := GF) (D := D) Δ Γ Ω x i α₁ α β τ₀ τ₁ :=
  ⟨bc_shrFresh_in_shr hx hl hβ hαβ hv,
    semRvV_shrBorrowFreshS (.base rfl rfl hx hl (.enterShrLoan (α := some α₁) rfl rfl (by decide)
      (.fieldTuple (τs := [τ₀, τ₁]) rfl rfl rfl (by simp) (.base rfl rfl)))) hβ hαβ
    (.base rfl rfl hl (.shrLoan (α := some α₁) rfl rfl (by rfl) (.fieldTuple (τs := [τ₀, τ₁]) rfl rfl rfl (by simp)
      (.empty rfl))))⟩

end Inputs

end BorrowCheck.BL.RulesI
