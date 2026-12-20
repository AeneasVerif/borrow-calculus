module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx116Pass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesKeepAll

@[expose] public section

/-! # The realization pass without `hkeep`, the side invariant or `hvar` (round m119D)

Proof-only (`reports/bc3-wD-m119.md`). Since the EC field is F‴ₕ and the rewrite classes carry the
rider `Value.MbFoldBack_m119D` (`HidingShapesRider119.lean`), every step of the restricted classes
keeps the EC `sim_inv` with no residue:

* `Env.realStepKeeps_m76D_m119D`: **`Env.RealStepKeeps_m76D` is a theorem** (the pass hypothesis
  `hkeep` of rounds m102D–m116C);
* `Env.CallRealizeECI_m119D`: `Env.CallRealizeEC_m68D` that also returns a side invariant `I` at
  the realized state; `Env.callRealizeECI_of_order_m119D` (round m92C's
  `Env.callRealizeEC_of_order_m92C`, same proof, keeping `I`); `Env.callRealizeAtI_m119D` (round
  m113C's `Env.callRealizeAt_m113C`, same proof);
* `Env.callRealize_m119D`: **the pass with `hkeep` and the side invariant gone**, instantiated at
  `I := Env.VarBack_m119D Ω₀` (every step keeps the variable nodes,
  `Env.RealStepClass_m75D.varBack_m119D`), so the realized state's variable payloads are the
  start's: **`hvar` is a theorem** (`Env.VarBack_m119D.frozen`). Hypotheses left: the two pure-BC
  replay facts and `Env.FoldOpen_m116C`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **`Env.RealStepKeeps_m76D` holds** (round m119D, proved): every step of the restricted classes
    keeps the EC `sim_inv` and the relation (`Env.RealStepClass_m75D.keepsEC_m77B` with F‴ₕ of
    the target from `Env.RealStepClass_m75D.fksViewHid_m119D`). -/
theorem Env.realStepKeeps_m76D_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.RealStepKeeps_m76D D Δ Γ :=
  fun Ω Ω' hI h => Env.RealStepClass_m75D.keepsEC_m77B (Ω := Ω) (Ω' := Ω') hI h
    (h.fksViewHid_m119D hI)

/-- Proof-only (round m119D): **`Env.CallRealizeEC_m68D` returning a side invariant** at the
    realized state. -/
def Env.CallRealizeECI_m119D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (I : Env → Prop)
    (Ω : Env) : Prop :=
  Env.SimInvariantEC_m68D D Δ Γ [] Ω →
  ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
    Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
    Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
    Ω'.outFrames = Ω.outFrames ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.P3D D L Φ Ω → Env.P3D D L Φ Ω') ∧
    (∀ L Φ : Nat → Finset Lifetime, Env.TrackedUncrossableX D L Φ Ω →
      Env.TrackedUncrossableX D L Φ Ω') ∧
    I Ω'

/-- Forgetting the side invariant. -/
theorem Env.CallRealizeECI_m119D.toEC {Δ : TyVarCtx} {Γ : BC.LftCtx} {I : Env → Prop}
    {Ω : Env} (h : Env.CallRealizeECI_m119D D Δ Γ I Ω) : Env.CallRealizeEC_m68D D Δ Γ Ω := by
  intro hinv
  obtain ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout, hP3, hX, -⟩ := h hinv
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout, hP3, hX⟩

/-- **REAL from the cover obligation over the single order, keeping the side invariant**
    (round m92C's `Env.callRealizeEC_of_order_m92C`, same proof; the side invariant `I` is
    returned at the realized state). -/
theorem Env.callRealizeECI_of_order_m119D {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ : Env} (I : Env → Prop) (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hcov : Env.JointCover_m92C μ₅ μ₆ D Δ Γ I Ω₀) (h₀ : I Ω₀) :
    Env.CallRealizeECI_m119D D Δ Γ I Ω₀ := by
  intro hinv
  have key : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω₀ Ω' ∧ Env.JointRealized_m92C D Ω' ∧ I Ω' := by
    intro Ω
    induction Ω using (Env.realLtJ_m92C.wf μ₅ μ₆).induction with
    | _ Ω ih =>
        intro hinvΩ hi hrel
        by_cases hg : Env.JointRealized_m92C D Ω
        · exact ⟨Ω, .refl, hinvΩ, hrel, hg, hi⟩
        · obtain ⟨Ω₁, hst, hor⟩ := hcov Ω hinvΩ hi hrel hg
          obtain ⟨hr, hinv₁, hrel₁, hi₁⟩ := hkeep.transGenI_m92C hI hst hinvΩ hi
          rcases hor with hlt | hj
          · obtain ⟨Ω₂, hr₂, hinv₂, hrel₂, hg₂, hi₂⟩ := ih Ω₁ hlt hinv₁ hi₁ (hrel.trans hrel₁)
            exact ⟨Ω₂, hr.trans hr₂, hinv₂, hrel₂, hg₂, hi₂⟩
          · exact ⟨Ω₁, hr, hinv₁, hrel.trans hrel₁, hj, hi₁⟩
  obtain ⟨Ω', hr, hinv', hrel, ⟨hh, hp⟩, hi'⟩ := key Ω₀ hinv h₀ (Env.RealRel_m68D.refl Ω₀)
  obtain ⟨hto, hhid, hanc, hout, -⟩ := hrel
  exact ⟨Ω', hr, hinv', hh, hp, hto, hhid, hanc, hout,
    fun _ _ hP3 => hP3.of_outFrames_eq hout
      (Env.ChainSubTuD.of_perm (fun a => by rw [hhid]) fun q => by rw [hanc]),
    fun _ _ hX => hX.of_outFrames_eq hout, hi'⟩

/-- **The realization pass over the open parts in the consumers' form, keeping the side
    invariant** (round m113C's `Env.callRealizeAt_m113C`, same proof). -/
theorem Env.callRealizeAtI_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω) :
    Env.CallRealizeECI_m119D D Δ Γ I Ω₀ := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpenAt_m113C D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  refine Env.callRealizeECI_of_order_m119D (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D) I
    hkeep hI ?_ h₀
  refine Env.jointCover_of_halves_m92C ?_ ?_
  · intro Ω hinv hi hrel hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.hiddenCoverL_m102D Env.lt6_m97D.rowLt hinv.realState_m68D
        (Env.openCongL_m111C J hJs hJst hJO hJ) hn)
  · intro Ω hinv hi hrel _ hn
    have hJ : J Ω := ⟨hinv, hi, hrel⟩
    have hs := hinv.realState_m68D
    exact Env.StepLtJ_m92C.toStepJ (μ₅ := Env.foldedCnt_m81D) (μ₆ := Env.visShr_m81D)
      (Env.promiseSelect_m111C Env.lt6_m97D.rowLt hs hn
        (fun i F P a u ha hspP harl hun =>
          ⟨fun R R' N Rrest π t Αn Γw hst hN =>
            Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
              Rrest π t Αn Γw le_rfl hst (.inl hN),
           fun R R' N Rrest π t Αn Γw hst hh =>
            Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
              Rrest π t Αn Γw le_rfl hst (.inr ⟨rfl, hh⟩),
           (hJO Ω hJ).botRow hs false F ha hspP harl hun⟩))

/-- **The realization pass before a call, round m119D** (proved, from the named open parts below).
    Round m116C's `Env.callRealize_m116C` without its hypothesis `hkeep` (now the theorem
    `Env.realStepKeeps_m76D_m119D`) and without the abstract side invariant: it is instantiated at
    `I := Env.VarBack_m119D Ω₀` (kept by every step, `Env.RealStepClass_m75D.varBack_m119D`) and
    returned at the realized state, which discharges the row's former hypothesis `hvar`.

    Hypotheses, asked at the EC states of the run related to the start:
    * `hA` — `BC.ForgetReplayStruct_m101C` (pure BC; TRUE-argued, rounds m101C / m116C);
    * `hS` — `BC.CoreReplayWF_m91D` (pure BC; TRUE-argued, rounds m87D / m91D);
    * `hO` — `Env.FoldOpen_m116C` (verdicts in its docstring): `hideNt` (`Env.HideNtUnc_m116C`),
      `botStruct` (`Env.BotStructUnc_m116C`, both kinds), `act` (`Env.ActRes_m116C`, both kinds);
      all TRUE-argued. -/
theorem Env.callRealize_m119D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m116C D Δ Γ Ω) :
    Env.CallRealizeECI_m119D D Δ Γ (Env.VarBack_m119D Ω₀) Ω₀ :=
  Env.callRealizeAtI_m119D (Env.VarBack_m119D Ω₀) Env.realStepKeeps_m76D_m119D
    (fun _ _ _ hi hst => hi.trans hst.varBack_m119D) (Env.VarBack_m119D.refl Ω₀)
    (fun Ω hinv _ hrel =>
      ((hO Ω hinv hrel).toM113C_m116C hinv.realState_m68D hA hS).toAt_m113C hinv.realState_m68D)

end BorrowCheck.LLBCA

end
