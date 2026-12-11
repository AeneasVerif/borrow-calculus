module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropAct382
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Row

@[expose] public section

/-! # V1-R5: the call-time pass with V1's target, the fold half of the cover split (round m382B)

Proof-only. Round m379B's `Env.callRealizeAtIA_m379B` asks one cover `hA`: every fold drop
(`Value.FoldDropA_m363I`, a `SpineToA` path below the fold) or activated drop of a hidden
current-frame subject gives a strict step of V1's order. Here:

* `SpineToA_m363I.toSpine_m382B`, `Value.FoldDropA_m363I.toFoldDrop_m382B`: a fold drop whose path
  lies out of activated content is round m70D's fold drop;
* **`Env.callRealizeAtIA_m382B`**: the pass with `hA` replaced by (1) the fold drops whose path
  enters activated content (`hAF`, the open fold half: G1a / G1b at a fold site), and (2) the
  activated half of the cover (`hAC`); `Env.callRealizeA_m382B`: every other hypothesis of the
  pass discharged, and `hAC` from the narrowed activated shapes of `Env.actDropStep_m382B`
  (`hAS`). The fold drops out of activated
  content are round m349I's cover (`Env.hidDropStep_m349I`, from the promise descent's open parts
  that the pass already builds from `Env.FoldOpenAt_m113C`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **A `SpineToA` path out of activated content is a `SpineTo` path**. -/
theorem SpineToA_m363I.toSpine_m382B {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I v R π u) (harl : ¬ v.InArlArbContent R) : SpineTo_m62D v R π u := by
  induction h with
  | nil => exact .nil
  | box _ ih =>
      exact .box (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | mutBorrow _ ih =>
      exact .mutBorrow (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | tuple hget _ ih =>
      exact .tuple hget (ih fun h => harl (Value.InArlArbContent.cons_m62D
        (by simp [Value.childAt, hget]) h))
  | adt hget _ ih =>
      exact .adt hget (ih fun h => harl (Value.InArlArbContent.cons_m62D
        (by simp [Value.childAt, hget]) h))
  | variants hget _ ih =>
      exact .variants hget (ih fun h => harl (Value.InArlArbContent.cons_m62D
        (by simp [Value.childAt, hget]) h))
  | fakeMutLoan _ ih =>
      exact .fakeMutLoan (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | shrLoan _ ih =>
      exact .shrLoan (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | resLoan _ ih =>
      exact .resLoan (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | ite _ ih =>
      exact .ite (ih fun h => harl (Value.InArlArbContent.cons_m62D rfl h))
  | @arl α τp τc β τf w u R π _ _ =>
      exact (harl ⟨[], R, _, rfl, .base rfl rfl, .inr ⟨α, τp, τc, β, τf, w, rfl⟩⟩).elim
  | @arb α τp β τf w u R π _ _ =>
      exact (harl ⟨[], R, _, rfl, .base rfl rfl, .inl ⟨α, τp, β, τf, w, rfl⟩⟩).elim

/-- **A fold drop out of activated content is round m70D's fold drop**. -/
theorem Value.FoldDropA_m363I.toFoldDrop_m382B {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (h : Value.FoldDropA_m363I D Δ Γ Γw v R u a)
    (harl : ¬ v.InArlArbContent R) : Value.FoldDrop_m70D D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  refine ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr,
    hsp.toSpine_m382B fun hin => harl ?_, hT, hΓ, hΓw, hty, hs, hns, hh⟩
  obtain ⟨Q₁, R₁, u', hR', hr', hu'⟩ := hin
  refine ⟨Q₀ ++ .field k :: Q₁, R₁, u', by rw [hR, hR']; simp, ?_, hu'⟩
  exact hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr')

/-- **The call-time pass with V1's target, the cover split** (proved from `hAF` and `hAC`):
    `Env.callRealizeAtIA_m379B` with its cover `hA` discharged for the fold drops out of
    activated content (round m349I's `Env.hidDropStep_m349I`); the activated drops are the
    activated half `hAC`. Left: `hAF` — a fold drop of a hidden current-frame subject whose
    path enters activated content (the fold inside an activated node's content, G1a, or the
    rest below the fold field passing an activated node, G1b) — and `hAC` — the activated half
    of the cover (`Env.ActDropCover_m379B`). -/
theorem Env.callRealizeAtIA_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpenAt_m113C D Δ Γ Ω)
    (hAF : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hAC : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.ActDropCover_m379B D Δ Γ Ω)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧ I Ω' := by
  let J : Env → Prop := fun Ω =>
    Env.SimInvariantEC_m68D D Δ Γ [] Ω ∧ I Ω ∧ Env.RealRel_m68D Ω₀ Ω
  have hJs : ∀ Ω, J Ω → Env.RealState_m68D D Δ Γ Ω := fun Ω hJ => hJ.1.realState_m68D
  have hJst : ∀ Ω Ω', J Ω → Env.RealStepClass_m75D D Δ Γ Ω Ω' → J Ω' := by
    intro Ω Ω' hJ hst
    obtain ⟨-, hinv', hrel'⟩ := hkeep Ω Ω' hJ.1 hst
    exact ⟨hinv', hI Ω Ω' hJ.1 hJ.2.1 hst, hJ.2.2.trans hrel'⟩
  have hJO : ∀ Ω, J Ω → Env.FoldOpenAt_m113C D Δ Γ Ω := fun Ω hJ => hO Ω hJ.1 hJ.2.1 hJ.2.2
  have hPO : ∀ Ω, J Ω → ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
      (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
      u.LandNode_m62D a → Env.PromOpenR_m111C D Δ Γ Env.lt6_m97D Ω i F P a u :=
    fun Ω hJ i F P a u ha hspP harl hun =>
      ⟨fun R R' N Rrest π t Αn Γw hst hN =>
        Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
          Rrest π t Αn Γw le_rfl hst (.inl hN),
       fun R R' N Rrest π t Αn Γw hst hh =>
        Env.foldResAll_m111C J hJs hJst hJO _ Ω i F P a u hJ ha hun hspP harl false R R' N
          Rrest π t Αn Γw le_rfl hst (.inr ⟨rfl, hh⟩),
       (hJO Ω hJ).botRow (hJs Ω hJ) false F ha hspP harl hun⟩
  refine Env.callRealizeAtIA_m379B I hkeep hI h₀ hO ?_ hinv
  intro Ω hinvΩ hi hrel i x root P a u hi' hb ha hsp hun hdr
  have hJ : J Ω := ⟨hinvΩ, hi, hrel⟩
  have hs := hinvΩ.realState_m68D
  rcases hdr with hdr | hdr
  · by_cases harl : root.InArlArbContent P
    · exact hAF Ω hinvΩ hi hrel i x root P a u hi' hb ha hsp harl hun hdr
    · exact Env.StepLtJ_m92C.toA_m375B
        (Env.hidDropStep_m349I Env.lt6_m97D.rowLt hs (hPO Ω hJ) hi' hb ha hsp harl hun
          (hdr.toFoldDrop_m382B harl))
  · exact hAC Ω hinvΩ hi hrel i x root P a u hi' hb ha hsp hun hdr

/-- **The side invariant of the call-time pass across a class step** (round m493B, R10.3 round
    I-b): round m119D's `Env.VarBack_m119D` (`Env.RealStepClass_m75D.varBack_m119D`) and R10.3
    carried from the start (`Env.RealStepClass_m75D.ff_m490B`: every class step carries its R10.3
    data under R10.3). -/
theorem Env.passSide_step_m493B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} :
    ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω →
      (Env.VarBack_m119D Ω₀ Ω ∧
        (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)) →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' →
      Env.VarBack_m119D Ω₀ Ω' ∧
        (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω') :=
  fun _ _ hinv hi hst =>
    ⟨hi.1.trans hst.varBack_m119D, fun h₀ => hst.ff_m490B hinv.realState_m68D (hi.2 h₀)⟩

/-- **The call-time pass with V1's target, every hypothesis of round m119D's pass discharged**
    (proved from `hAF` and `hAS` only): `Env.callRealizeAtIA_m382B` at round m119D's side
    invariant `Env.VarBack_m119D` (`hkeep` and `hI` as in `Env.callRealizeN_m352A`), with the
    open parts `Env.FoldOpenAt_m113C` at every real state (round m126D's
    `Env.FoldOpenNA_m121D.of_realState_m126D`, ACT-LIFT's `Value.actLiftContentKept_m126D`, round
    m117C's two BC replay theorems). Round m493B: the side invariant also carries R10.3 from the
    start (`Env.passSide_step_m493B`). -/
theorem Env.callRealizeA_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hAF : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hAS : ∀ Ω (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω), Env.RealRel_m68D Ω₀ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (hb : Ω.bindings[i]? = some (.named x, root))
        (hi : i < Ω.curFrame.bindings.length) (P : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
        ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapes_m382B D Δ Γ Ω i (Env.actDSite_m379B hinv.realState_m68D hi hb hQ₀ hrN hN)
            P a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) :=
  Env.callRealizeAtIA_m382B
    (fun Ω => Env.VarBack_m119D Ω₀ Ω ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω))
    Env.realStepKeeps_m76D_m119D Env.passSide_step_m493B ⟨Env.VarBack_m119D.refl Ω₀, id⟩
    (fun _ hinvΩ _ _ =>
      (((Env.FoldOpenNA_m121D.of_realState_m126D hinvΩ.realState_m68D).toM116C
        Value.actLiftContentKept_m126D hinvΩ.realState_m68D).toM113C_m116C hinvΩ.realState_m68D
        (BC.forgetReplayStruct_m117C hinvΩ.realState_m68D.1.declsWf)
        (BC.coreReplayWF_m117C hinvΩ.realState_m68D.1.declsWf)).toAt_m113C hinvΩ.realState_m68D)
    (fun Ω hinvΩ _ hrel => hAF Ω hinvΩ hrel)
    (fun Ω hinvΩ _ hrel => Env.actDropCover_m382B hinvΩ.realState_m68D (hAS Ω hinvΩ hrel)) hinv

end BorrowCheck.LLBCA

end
