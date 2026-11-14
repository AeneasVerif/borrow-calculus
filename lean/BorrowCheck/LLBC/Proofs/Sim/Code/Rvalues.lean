module

public import BorrowCheck.LLBC.Proofs.Env
public import BorrowCheck.LLBC.Proofs.Sim.Code.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blockers
@[expose] public section

namespace BorrowCheck.LLBCA

theorem EvalRv.code_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {rv rv_l : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω')
    (hcode : Program.eraseRv (rv.subst Δ.layoutSubst) = Program.eraseRv rv_l)
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ w Ω'_l, LLBC.EvalRv D Ω_l rv_l w Ω'_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω' Ω'_l := by
  have hold := h
  cases h with
  | op hrv hop =>
      subst hrv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hv, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      exact ⟨w, Ω'_l, .op rfl hop_l, hv, hrel⟩
  | fnPtr hrv hf hlα hlτ _ _ _ _ _ _ _ _ _ _ _ _ hv hΩ =>
      subst hrv; subst hv; subst hΩ
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨βs, ts', rfl, hlen, hts⟩ := Program.rvalue_erasure_inv hcode
      have hlenτ := congrArg List.length hts
      simp only [List.length_map] at hlen hlenτ
      refine ⟨_, Ω_l, .fnPtr rfl hf (hlen.symm.trans hlα) (hlenτ.symm.trans hlτ) rfl rfl,
        .fnPtr rfl ?_ rfl, hEnv⟩
      simpa only [List.map_map, Function.comp_def] using hts.symm
  | mutBorrow hrv | resBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv | shrBorrowLoan hrv =>
      subst hrv
      rw [BC.Rvalue.subst] at hcode
      have he := Program.rvalue_erasure_inv hcode
      dsimp at he
      clear hcode
      subst rv_l
      simpa only [BC.Rvalue.subst] using hold.context_toLLBC hs hEnv
  | boolNot hrv hop hscalar hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .boolNot rfl hop_l rfl, .lit rfl rfl, hrel⟩
  | binOpArith hrv hop₀ hscalar₀ hop₁ hscalar₁ hab hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpArith rfl hop₀_l hop₁_l hab rfl, .lit rfl rfl, hrel₂⟩
  | binOpCmp hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpCmp rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | binOpBoolCmp hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpBoolCmp rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | intNot hrv hop hscalar hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .intNot rfl hop_l rfl, .lit rfl rfl, hrel⟩
  | intNeg hrv hop hscalar hsigned hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .intNeg rfl hop_l hsigned rfl, .lit rfl rfl, hrel⟩
  | binOpBit hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpBit rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | binOpBoolBit hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpBoolBit rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | binOpShift hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact ⟨.lit _, Ω₂_l, .binOpShift rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | intCast hrv hop hscalar hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .intCast rfl hop_l rfl, .lit rfl rfl, hrel⟩
  | boolCast hrv hop hscalar hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .boolCast rfl hop_l rfl, .lit rfl rfl, hrel⟩
  | new hrv hop hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      obtain ⟨id_box, hfresh⟩ := LLBC.BoxId.exists_fresh (Ω'_l.boxSet ∪ w.boxSet)
      exact ⟨.box id_box w, Ω'_l, .new rfl hop_l hfresh rfl, .box rfl hval rfl, hrel⟩

theorem EvalRvAbort.code_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {rv rv_l : BC.Rvalue}
    (h : EvalRvAbort D Δ Γ Ω rv)
    (hcode : Program.eraseRv (rv.subst Δ.layoutSubst) = Program.eraseRv rv_l)
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    LLBC.EvalRvAbort D Ω_l rv_l := by
  cases h with
  | binOpAbort hrv hop₀ hscalar₀ hop₁ hscalar₁ hab =>
      subst hrv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op₀_l, op₁_l, rfl, hcode₀, hcode₁⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w₀, Ω₁_l, hop₀_l, hval₀, hrel₁, hevol₀⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₀ op₀_l hcode₀ hs hEnv
      rw [ToLLBC.cases_iff] at hval₀
      subst w₀
      have hs₁ := WeakOperands.tail_lit (hop₀.weak_preserves hs).1
      obtain ⟨w₁, Ω₂_l, hop₁_l, hval₁, hrel₂, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop₁ op₁_l hcode₁ hs₁ hrel₁
      rw [ToLLBC.cases_iff] at hval₁
      subst w₁
      exact .binOpAbort rfl hop₀_l hop₁_l hab

end BorrowCheck.LLBCA

end
