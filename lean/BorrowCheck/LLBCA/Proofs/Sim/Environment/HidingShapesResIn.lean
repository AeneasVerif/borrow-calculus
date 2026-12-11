module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRows76

@[expose] public section

/-! # The reservation fields against the official composite row (round m82A, task 1)

`reports/bc3-wA-m82.md`. Round m78A proved the reservation fields `resHold` / `resNode` of the
hidden phase up to two sub-cases (`Env.ResOpenIn_m78A`: `congIn`, `act`) with a local composite
row (`Env.NeutralStep_m78A`, `Env.RowAtC_m78A`); round m76D introduced the official composite
(`Env.NeutralStep_m76D`, `Env.RowAt_m76D`) and the hidden phase `Env.hiddenPhase_of_openR_m76D`
from `Env.DropOpenAllR_m76D` (fields `fold`, `resHold`, `resNode`) and
`Env.RealStepKeeps_m76D`. This file

* connects the two composites (they are the same proposition: the neutral steps have the same
  definition) — `Env.NeutralStep_m78A.toM76D_m82A`, `Env.RowAtC_m78A.toM76D_m82A` and back;
* restates m78A's assembly against `Env.DropOpenAllR_m76D`: `Env.dropOpenAllR76_of_resIn_m82A`;
* gives the hidden phase **`Env.hiddenPhase_m82A`**, depending only on the field `fold`
  (`Env.FoldOpenAll_m82A`), the two open reservation sub-cases (`Env.ResOpenInAll_m78A` with the
  official composite as goal) and `Env.RealStepKeeps_m76D`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The two composites coincide -/

/-- Round m78A's neutral step is round m76D's (same definition). -/
theorem Env.NeutralStep_m78A.toM76D_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.NeutralStep_m78A D Δ Γ Ω Ω') : Env.NeutralStep_m76D D Δ Γ Ω Ω' := h

/-- Round m76D's neutral step is round m78A's (same definition). -/
theorem Env.NeutralStep_m76D.toM78A_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.NeutralStep_m76D D Δ Γ Ω Ω') : Env.NeutralStep_m78A D Δ Γ Ω Ω' := h

/-- **The local composite row of round m78A is the official one of round m76D.** -/
theorem Env.RowAtC_m78A.toM76D_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAtC_m78A D Δ Γ Ω) : Env.RowAt_m76D D Δ Γ Ω := h

/-- The official composite row is round m78A's local one. -/
theorem Env.RowAt_m76D.toC_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAt_m76D D Δ Γ Ω) : Env.RowAtC_m78A D Δ Γ Ω := h

/-- The narrowed open cases with a local composite goal give those with the official one. -/
theorem Env.ResOpenInAll_m78A.toM76D_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAtC_m78A D Δ Γ Ω)) :
    Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAt_m76D D Δ Γ Ω) := by
  intro i F P a u ha hla hun
  have hO := h i F P a u ha hla hun
  exact ⟨fun R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst hsp
      ht hge hle hp hc hf hwp =>
      (hO.congIn R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst
        hsp ht hge hle hp hc hf hwp).toM76D_m82A,
    fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hsub hc hf hsubt hne =>
      (hO.act R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hsub hc hf hsubt
        hne).toM76D_m82A⟩

/-! ## The assembly against `Env.DropOpenAllR_m76D` -/

/-- Proof-only (round m82A): **the open field `fold` in the form of round m76D** at a state: at
    every fold site and hidden, unlanded subject whose field has no drop below, every descent
    state at a nested folded ADT has a composite row (the field `fold` of `Env.DropOpenR_m76D`).
    Verdict: UNKNOWN (TRUE-argued for Subtype-Adt; "hide, then unfold" for the round trip /
    Adt-Struct, `reports/bc3-wD-m76.md`, `bc3-wD-m81.md`). -/
def Env.FoldOpenAll_m82A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Γk : BC.LftCtx) (Rf : PathElems),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    P = F.Q₀ ++ .field F.k :: Rf → Value.NoDropBelow_m76D D Γk F.fld Rf u a →
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
      Env.RowAt_m76D D Δ Γ Ω

/-- **Round m76D's open cases from the field `fold` and the two reservation sub-cases** (round
    m82A; m78A's `Env.dropOpenAllR_of_resIn_m78A` against the official composite): `resHold` and
    `resNode` are the reservation mode of round m78A with the goal `Env.RowAt_m76D`. -/
theorem Env.dropOpenAllR76_of_resIn_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hfold : Env.FoldOpenAll_m82A D Δ Γ Ω)
    (hres : Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAt_m76D D Δ Γ Ω)) :
    Env.DropOpenAllR_m76D D Δ Γ Ω := fun i F P a u Γk Rf ha hla hun hP hnb =>
  ⟨hfold i F P a u Γk Rf ha hla hun hP hnb,
    fun R R' N Rrest π t Αn Γw hst hh _ =>
      Env.resOfDesc_m78A hs F Env.RowAt_m73D.toM76D ((hres i F P a u ha hla hun).toResOpen hs hun)
        hla hun R R' N Rrest π t Αn Γw hst hh,
    fun R R' N Rrest π t Αn Γw hst hl _ =>
      Env.resOfDesc_m78A hs F Env.RowAt_m73D.toM76D ((hres i F P a u ha hla hun).toResOpen hs hun)
        hla hun R R' N Rrest π t Αn Γw hst hl.holds⟩

/-- **The hidden phase of REAL from `fold`, the two reservation sub-cases and the restricted
    keep obligation** (round m82A, task 1): round m76D's `Env.hiddenPhase_of_openR_m76D` with
    `resHold` / `resNode` discharged by round m78A's reservation mode. The open parts are
    `Env.FoldOpenAll_m82A` and `Env.ResOpenInAll_m78A … (Env.RowAt_m76D …)` (fields `congIn`,
    `act`) at every unrealized EC state of the run, and `Env.RealStepKeeps_m76D`. -/
theorem Env.hiddenPhase_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hfold : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.FoldOpenAll_m82A D Δ Γ Ω)
    (hres : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAt_m76D D Δ Γ Ω))
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_openR_m76D
    (fun Ω hI hrel hn => Env.dropOpenAllR76_of_resIn_m82A hI.realState_m68D
      (hfold Ω hI hrel hn) (hres Ω hI hrel hn))
    hkeep h₀

end BorrowCheck.LLBCA

end
