module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bIntAct382
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.G1bShrKit389

@[expose] public section

/-! # V1-R4: G1b-INT's five BC residues, proved (round m389B)

Proof-only. Round m382B's `Env.callRealizeA5_m382B` (the call-time pass with V1's target) took the
five BC-level statements of G1b-INT (`Env.G1bResidues_m382B`) as a hypothesis. They are proved
here from the target-side shared-loan wrap of `G1bShrKit389.lean` (the statements as restated in
round m389B: the content view and the target well formed and valid where the descent state
carries them; the forgettability outcome kept at its own index; the focused activations at their
congruence roots, every other root rerouted to the node by `Env.actNodeG_m382B`).

* `Env.g1bResidues_m389B`: `Env.G1bResidues_m382B` from `D.WellFormed`;
* `Env.callRealizeA6_m389B`: `Env.callRealizeA5_m382B` without `hres5`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **G1b-INT's five BC residues** (proved; round m382B's `Env.G1bResidues_m382B`). -/
theorem Env.g1bResidues_m389B (hD : D.WellFormed) {Δ : BC.TyVarCtx} :
    Env.G1bResidues_m382B D Δ :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hσw hfw h'fw h'fv hle hty hf hβ hse hns =>
      BC.g1bFuture_m389B hD hσw hfw h'fw h'fv hle hty hf hβ hse hns,
    fun _ _ _ _ _ _ _ hfw ha hβ hfg => BC.g1bForget_m389B hfw ha hβ hfg,
    fun _ _ _ _ _ _ _ _ _ hσw hfw htw htv hty hroot hse hns =>
      BC.g1bLeftL_m389B hD hσw hfw htw htv hty hroot hse hns,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ hσw hpw h'pw h'pv hty hp hse hns =>
      BC.g1bFutureB_m389B hD hσw hpw h'pw h'pv hty hp hse hns,
    fun _ _ _ _ _ _ _ _ _ _ hσw hpw htw htv hty hroot hse hns =>
      BC.g1bLeftB_m389B hD hσw hpw htw htv hty hroot hse hns⟩

/-- **The call-time pass with V1's target, G1b-INT discharged** (proved): round m382B's
    `Env.callRealizeA5_m382B` with its BC residues `hres5` proved (`Env.g1bResidues_m389B`).
    Remaining hypotheses: `hAF` (a fold drop whose path enters activated content) and `hR`
    (`Env.ActShapesR4_m382B`: the `⊥` row's folded-ADT / live-reservation stops, a nested fold, a
    live reservation in content, given the cover of shorter drops). -/
theorem Env.callRealizeA6_m389B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hAF : ∀ (Ω : Env), Env.RealState_m68D D Δ Γ Ω →
      ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
        i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
        a ∈ Ω.hidden → root.FoldedSpineAlong P → root.InArlArbContent P → u.LandNode_m62D a →
        Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a →
        Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω)
    (hR : ∀ (m : Nat), Env.ActDropIH_m382B D Δ Γ m →
      ∀ (Ω : Env) (hs : Env.RealState_m68D D Δ Γ Ω) (i : Nat) (x : String) (root : Value)
        (hb : Ω.bindings[i]? = some (.named x, root)) (hi : i < Ω.curFrame.bindings.length)
        (Q₀ R' : PathElems) (a : Lifetime) (u : Value),
        a ∈ Ω.hidden → root.FoldedSpineAlong (Q₀ ++ .loan :: R') → u.LandNode_m62D a →
        R'.length ≤ m →
        ∀ (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
          (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
          Env.ActShapesR4_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN)
            (Q₀ ++ .loan :: R') a u)
    (hinv : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω₀ Ω' ∧
      (Env.HiddenRealized_m65D D Ω' ∧ Env.PromiseRealized_m65D D Ω' ∧
        Env.NoHidDropCurA_m363I D Δ Γ Ω') ∧
        (Env.VarBack_m119D Ω₀ Ω' ∧
          (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω₀ → Env.FoldedFieldsAtEmpty D Δ Γ [] Ω')) :=
  Env.callRealizeA5_m382B (Env.g1bResidues_m389B hinv.realState_m68D.1.declsWf) hAF hR hinv

end BorrowCheck.LLBCA

end

