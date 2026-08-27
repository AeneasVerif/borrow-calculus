import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block1ThirdNonInvariantResidue
import BorrowCheck.BC.Proofs.Transitivity.Scratch.AdmittedWitness
import BorrowCheck.BC.Proofs.Transitivity.Scratch.Block3Serve

namespace BorrowCheck.BC
namespace PairReadableProbe

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

def Tm : TypeDecl where
  lifetimes := [⟨⟨"w"⟩, .covariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

def σm : Value := .mutBorrow (some ⟨"w"⟩) (.lit .i32) (.lit .i32)

def am : Value := .mutBorrow none (.lit .i32) (.lit .i32)

theorem substDecl_σm : σm.substDecl Tm [] [] = am := by
  simp [σm, am, Value.substDecl, TypeDecl.lftArg, Tm]

noncomputable def blockM (hD : D.WellFormed) :
    Gen D Δ Γ .covariant (σm.substDecl Tm [] []) (σm.substDecl Tm [] []) :=
  Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .covariant) Tm σm [] [] [] []
    (WfVariance.mutBorrow (i := 0) (by simp [Tm]) rfl rfl rfl
      (fun _ => WfVariance.lit rfl) (WfVariance.lit rfl))
    (by simp [σm, Compat.refl]) (by simp [σm, Value.ArityOk])
    (by
      intro l hl
      have hl0 : l = 0 := by
        simp only [Tm, List.length_cons, List.length_nil] at hl
        omega
      subst hl0
      exact LftLe.refl rfl)
    (by intro j hj; simp [Tm] at hj)
    ⟨hD, rfl, rfl, by simp, by simp, rfl⟩
    (by intro i hi; simp [Tm] at hi)

noncomputable def gateM :
    Gen D Δ Γ .covariant (σm.substDecl Tm [] []) (σm.substDecl Tm [] []) :=
  Gen.base (.covariant
    (SubtypeT.mutBorrowDeadRight (v₀ := σm.substDecl Tm [] [])
      (v₁ := σm.substDecl Tm [] []) (α := none)
      (τ_p := .lit .i32) (τ_c := .lit .i32)
      substDecl_σm LftDead.empty
      (ForgettableT.mutBorrowEndable substDecl_σm (SubtypeT.refl rfl))
      (Compat.refl rfl)
      (by rw [substDecl_σm]; exact Compat.refl' am)))

noncomputable def introM :
    Gen D Δ Γ .covariant (σm.substDecl Tm [] [])
      (.mutLoan none (σm.substDecl Tm [] [])) :=
  Gen.base (.covariant
    (SubtypeT.mutLoanRight rfl rfl (SubtypeT.refl rfl)
      (ForgettableT.mutBorrowEndable substDecl_σm (SubtypeT.refl rfl))))

noncomputable def chainM (hD : D.WellFormed) :
    GenChain D Δ Γ .covariant (σm.substDecl Tm [] [])
      (.mutLoan none (σm.substDecl Tm [] [])) :=
  .cons (blockM hD) (.cons gateM (.single introM))

theorem chainM_normal (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).Normal := by
  exact ⟨rfl, rfl, rfl⟩

theorem chainM_noRefl (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).NoRefl := by
  exact ⟨rfl, rfl, rfl⟩

theorem chainM_flipFree (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).FlipFree := by
  exact ⟨rfl, rfl, rfl⟩

theorem chainM_fresh (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).Fresh := by
  simp [GenChain.Fresh, GenChain.stamps, GenChain.nodes, Gen.nodes,
    SubtypeVT.nodes, DerivSkel.stamps, SubtypeVT.skel, SubtypeT.skel,
    DerivSkel.nodes, SubTag.isUnfold, ForgettableT.skel,
    chainM, blockM, gateM, introM, Tm, flatMapUpTo]

theorem chainM_endpoints_wellFormed :
    (σm.substDecl Tm [] []).WellFormed D Δ ∧
      (Value.mutLoan none (σm.substDecl Tm [] [])).WellFormed D Δ := by
  rw [substDecl_σm]
  simp [am, Compat.refl]

theorem chainM_anyGate (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).AnyGate := by
  exact Or.inr (Or.inl rfl)

theorem chainM_not_endsInGate (hD : D.WellFormed) :
    ¬ (chainM (Δ := Δ) (Γ := Γ) hD).EndsInGate := by
  simp [chainM, GenChain.EndsInGate, introM, Gen.asForgetGate?,
    SubtypeVT.asForgetGate?]

theorem chainM_not_allElemViewQ (hD : D.WellFormed) :
    ¬ (chainM (Δ := Δ) (Γ := Γ) hD).AllElemViewQ
      (chainM_noRefl (Δ := Δ) (Γ := Γ) hD) := by
  intro h
  exact Block3Serve.substMutBorrow_not_hasElemViewQ Tm (some ⟨"w"⟩)
    (.lit .i32) (.lit .i32) [] [] [] []
    _ _ _ _ _ _ _ rfl h.1

theorem chainM_not_allElemBlkFlip (hD : D.WellFormed) :
    ¬ (chainM (Δ := Δ) (Γ := Γ) hD).AllElemBlkFlip := by
  intro h
  exact Bool.noConfusion h.2.1

theorem block_gate_pairStep_none (hD : D.WellFormed) :
    (blockM (Δ := Δ) (Γ := Γ) hD).pairStep?
      (gateM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  rfl

theorem block_gate_pairContract_none (hD : D.WellFormed) :
    (blockM (Δ := Δ) (Γ := Γ) hD).pairContract?
      (gateM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  unfold Gen.pairContract?
  split
  · rfl
  · rfl

theorem block_gate_pairContractBlk_none (hD : D.WellFormed) :
    (blockM (Δ := Δ) (Γ := Γ) hD).pairContractBlk?
      (gateM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  simp only [Gen.pairContractBlk?, block_gate_pairContract_none hD]
  split
  · simp [Gen.contractShrBlk?, Gen.contractMutBlk?, Gen.contractShrBlkContra?,
      Gen.contractMutBlkContra?, blockM, gateM]
  · rfl

theorem gate_intro_pairStep_none :
    (gateM (D := D) (Δ := Δ) (Γ := Γ)).pairStep?
      (introM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  rfl

theorem gate_intro_pairContract_none :
    (gateM (D := D) (Δ := Δ) (Γ := Γ)).pairContract?
      (introM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  unfold Gen.pairContract?
  split
  · rfl
  · rfl

theorem gate_intro_pairContractBlk_none :
    (gateM (D := D) (Δ := Δ) (Γ := Γ)).pairContractBlk?
      (introM (D := D) (Δ := Δ) (Γ := Γ)) = none := by
  simp only [Gen.pairContractBlk?, gate_intro_pairContract_none]
  split
  · simp [Gen.contractShrBlk?, Gen.contractMutBlk?, Gen.contractShrBlkContra?,
      Gen.contractMutBlkContra?, gateM, introM]
  · rfl

theorem chainM_scan_none (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).asLoanCancelBlk? = none := by
  simp only [chainM, GenChain.asLoanCancelBlk?,
    block_gate_pairStep_none hD, block_gate_pairContractBlk_none hD,
    gate_intro_pairStep_none, gate_intro_pairContractBlk_none]

theorem chainM_asMutLoanRight_isSome (hD : D.WellFormed) :
    (chainM (Δ := Δ) (Γ := Γ) hD).asMutLoanRight?.isSome = true := by
  rfl

theorem chainM_not_hasContractiblePair (hD : D.WellFormed) :
    ¬ (chainM (Δ := Δ) (Γ := Γ) hD).HasContractiblePair := by
  intro hpair
  have hscan :=
    GenChain.asLoanCancelBlk?_isSome_of_hasContractiblePair
      (chainM (Δ := Δ) (Γ := Γ) hD) hpair
  have hnone := chainM_scan_none (Δ := Δ) (Γ := Γ) hD
  have his := congrArg Option.isSome hnone
  exact Bool.noConfusion (hscan.symm.trans his)

noncomputable def stateM (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    AdmittedState D Δ :=
  AdmittedState.ofSelfNormal hD chainM_endpoints_wellFormed.1
    chainM_endpoints_wellFormed.2
    (blockM hD) (.cons gateM (.single introM)) hr (chainM_fresh hD)
    (chainM_normal hD) (chainM_noRefl hD) (chainM_flipFree hD) rec

theorem stateM_w1 (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    (stateM hD hr rec).w.1 = chainM hD :=
  AdmittedWitness.admittedState_ofSelfNormal_w1 hD
    chainM_endpoints_wellFormed.1 chainM_endpoints_wellFormed.2
    (blockM hD) (.cons gateM (.single introM)) hr (chainM_fresh hD)
    (chainM_normal hD) (chainM_noRefl hD) (chainM_flipFree hD) rec

theorem stateM_third (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    Block1Split3.Third (stateM hD hr rec) := by
  rw [Block1Third.third_iff]
  unfold stateM
  simp only [AdmittedWitness.admittedState_ofSelfNormal_w1]
  refine ⟨Or.inl ?_, Or.inr (Or.inl rfl)⟩
  exact Block3Serve.substMutBorrow_not_hasElemViewQ Tm (some ⟨"w"⟩)
    (.lit .i32) (.lit .i32) [] [] [] []
    _ _ _ _ _ _ _ rfl

theorem stateM_anyGate (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    (stateM hD hr rec).w.1.AnyGate := by
  rw [stateM_w1]
  exact chainM_anyGate hD

theorem stateM_not_endsInGate (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    ¬ (stateM hD hr rec).w.1.EndsInGate := by
  rw [stateM_w1]
  exact chainM_not_endsInGate hD

theorem stateM_asMutLoanRight_isSome (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    (GenChain.asMutLoanRight? (stateM hD hr rec).w.1).isSome = true := by
  have heq := congrArg
    (fun c => (GenChain.asMutLoanRight? c).isSome)
    (stateM_w1 hD hr rec)
  exact heq.trans (chainM_asMutLoanRight_isSome hD)

theorem stateM_pairReadableW_conclusion_of_demandCore
    (Hcore : Block1HgfClose.MutLoanRightDemandCore)
    (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    (GenChain.asLoanCancelBlk? (stateM hD hr rec).w.1).isSome = true ∨
      Block1ThirdNonInvariantResidue.MutLoanRightArm13GuardFires
        (stateM hD hr rec) rfl := by
  exact Or.inr
    (Block1ThirdNonInvariantResidue.mutLoanRightArm13GuardFires_of_demandCore
      Hcore (stateM hD hr rec) rfl
      (stateM_asMutLoanRight_isSome hD hr rec))

theorem not_pairReadable_of_chainM_reachable (hD : D.WellFormed)
    (hr : (chainM (Δ := Δ) (Γ := Γ) hD).Reachable)
    (rec : ComposeRec D Δ
      ((chainM (Δ := Δ) (Γ := Γ) hD).comp₁,
       (chainM (Δ := Δ) (Γ := Γ) hD).decl,
       (chainM (Δ := Δ) (Γ := Γ) hD).mass)) :
    ¬ Block1ThirdNonInvariantResidue.CovariantInteriorGateThirdPairReadable := by
  intro H
  have hscan := H (stateM hD hr rec) (stateM_third hD hr rec) rfl
    (stateM_anyGate hD hr rec) (stateM_not_endsInGate hD hr rec)
  have heq := congrArg
    (fun c => (GenChain.asLoanCancelBlk? c).isSome)
    (stateM_w1 hD hr rec)
  have hscan' := heq.symm.trans hscan
  have hn := chainM_scan_none (Δ := Δ) (Γ := Γ) hD
  have his := congrArg Option.isSome hn
  exact Bool.noConfusion (hscan'.symm.trans his)

end PairReadableProbe
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.PairReadableProbe.Tm
#print axioms BorrowCheck.BC.PairReadableProbe.σm
#print axioms BorrowCheck.BC.PairReadableProbe.am
#print axioms BorrowCheck.BC.PairReadableProbe.substDecl_σm
#print axioms BorrowCheck.BC.PairReadableProbe.blockM
#print axioms BorrowCheck.BC.PairReadableProbe.gateM
#print axioms BorrowCheck.BC.PairReadableProbe.introM
#print axioms BorrowCheck.BC.PairReadableProbe.chainM
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_normal
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_noRefl
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_flipFree
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_fresh
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_endpoints_wellFormed
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_scan_none
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_not_allElemViewQ
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_not_allElemBlkFlip
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_anyGate
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_not_endsInGate
#print axioms BorrowCheck.BC.PairReadableProbe.block_gate_pairStep_none
#print axioms BorrowCheck.BC.PairReadableProbe.block_gate_pairContract_none
#print axioms BorrowCheck.BC.PairReadableProbe.block_gate_pairContractBlk_none
#print axioms BorrowCheck.BC.PairReadableProbe.gate_intro_pairStep_none
#print axioms BorrowCheck.BC.PairReadableProbe.gate_intro_pairContract_none
#print axioms BorrowCheck.BC.PairReadableProbe.gate_intro_pairContractBlk_none
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_asMutLoanRight_isSome
#print axioms BorrowCheck.BC.PairReadableProbe.chainM_not_hasContractiblePair
#print axioms BorrowCheck.BC.PairReadableProbe.stateM
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_w1
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_third
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_anyGate
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_not_endsInGate
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_asMutLoanRight_isSome
#print axioms BorrowCheck.BC.PairReadableProbe.stateM_pairReadableW_conclusion_of_demandCore
#print axioms BorrowCheck.BC.PairReadableProbe.not_pairReadable_of_chainM_reachable
end Audit
