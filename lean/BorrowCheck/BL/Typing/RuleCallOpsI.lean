module

public import BorrowCheck.BL.Typing.RuleCallDefI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace BorrowCheck.BL.RulesI

variable [Adts]

open BorrowCheck.BC FromBC BorrowCheck.BL.Clock BorrowCheck.BL.RawI BorrowCheck.BL.IslandsI
open BorrowCheck.PL.Logic (PLHeapGS WpGS wp wpB curEnv stateInterp pointsTo)
open Iris Iris.BI

variable {GF : BundledGFunctors} [PLHeapGS GF] [WpGS GF] {D : DeclCtx} [AdtsDecls D] [PLDecls D]
  [IslandsTok GF CI] [IslandsIdxTok0 GF CI] [IslandsExTok GF] [IslandsTokBind GF CI] [LeafI GF BCK]
  [IslandsG GF CI interpI] [IslandsIdxTok GF CI interpI] [IslandsO GF CI interpI]
  [IslandsOpenTriv GF CI interpI] [IslandsEx GF CI interpI]

variable [LeafLitI GF D]

/-! L6: Eval-Call, the operands: PL's values of the arguments, fitting the layouts the callee declares. -/

theorem call_ops {Δ : TyVarCtx} {Γ : LftCtx} {ops : List Operand} {υs : List Ty} {Ωs : List Env}
    {Ls : List (Layout BC.Shape)} (hυs : υs.length = ops.length) (hΩs : Ωs.length = ops.length + 1)
    (hLs : Ls.length = ops.length)
    (hev : ∀ k (hk : k < ops.length),
      EvalOp D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    (hsem : ∀ k (hk : k < ops.length),
      SemOpI GF D Δ Γ (Ωs[k]'(by omega)) ops[k] (υs[k]'(by omega)) (Ωs[k + 1]'(by omega)))
    {E : PL.Env} {σ : Subst} {ι : Interp CAtom} {F : Iface} {J : tProp GF CI}
    (hlay : ∀ k (h₁ : k < υs.length) (h₂ : k < Ls.length), ι.layoutOf υs[k] = Ls[k])
    (hA : AgreeI D Δ ι σ F) (hok : EnvInv D Δ Γ (Ωs[0]'(by omega)))
    (hn : ∀ x τ, (x, τ) ∈ (Ωs[0]'(by omega)).bindings → (E.lookup x).isSome) (S : PL.State) :
    stateInterp D S ∗ curEnv E ∗ ClG ι F Γ iprop(envOwnI GF D (envLoc E) ι (Ωs[0]'(by omega)) ∗ J) ⊢
      |==> ∃ vs : List PL.Value, ⌜List.Forall₂ (PL.EvalOp D S) (ops.map (Operand.subst σ)) vs ∧
        vs.length = Ls.length ∧ ∀ k (h₁ : k < vs.length) (h₂ : k < Ls.length), Fits D vs[k] Ls[k]⌝ ∗
        stateInterp D S ∗ curEnv E ∗
        ClG ι F Γ iprop(ownVsI (GF := GF) (υs.map (shareIn ι)) vs ∗
          envOwnI GF D (envLoc E) ι (Ωs[ops.length]'(by omega)) ∗ J) := by
  iintro H
  imod (opsI_chain (GF := GF) hυs hΩs hev hsem E σ ι F J hA hok hn S) $$ H with ⟨%vs, %hvs, HS, Hc, HCl⟩
  icases clG_pure ((sep_mono_left (ownVsI_fits (GF := GF) (D := D))).trans sep_elim_left) $$ HCl with ⟨%hfit, HCl⟩
  have hlv := hvs.length_eq
  have hlf := hfit.length_eq
  simp only [List.length_map] at hlv hlf
  imodintro
  iexists vs
  isplitr
  · ipureintro
    refine ⟨hvs, by omega, fun k h₁ h₂ => ?_⟩
    have hF := (List.forall₂_iff_get.1 hfit).2 k h₁ (by simp; omega)
    simp only [List.get_eq_getElem, List.getElem_map, layout_shareIn] at hF
    rwa [hlay k (by omega) h₂] at hF
  iframe HS Hc
  iexact HCl

end BorrowCheck.BL.RulesI
