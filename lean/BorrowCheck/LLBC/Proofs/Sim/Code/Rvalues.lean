module

public import BorrowCheck.LLBC.Proofs.Env
public import BorrowCheck.LLBC.Proofs.Sim.Code.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blockers
@[expose] public section

namespace BorrowCheck.LLBCA

/-- Erasing all lifetimes forgets the code-erasure renaming of lifetimes. -/
private theorem eraseLifetimes_subst_code (τ : BC.Value) :
    (τ.subst Program.eraseLifetimes).eraseLifetimes = τ.eraseLifetimes := by
  unfold BC.Value.eraseLifetimes
  induction τ using BC.Value.induct with
  | lit | symbolic => simp only [BC.Value.subst]
  | var a => simp only [BC.Value.subst, Program.eraseLifetimes]
  | tuple τs ih =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def]
      exact congrArg BC.Value.tuple (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih | bot τ ih =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, ih]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihf]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, ihp, ihc, ihf]
  | adt T αs τs ih =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def,
        List.map_congr_left ih]
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def,
        List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr τs τ ihs ih =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def,
        List.map_congr_left ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.subst, BC.Value.mapOptLifetimes, ih₀, ih₁]

theorem EvalRv.code_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {rv rv_l : BC.Rvalue} {v : Value}
    (h : EvalRv D Δ Γ Ω rv v Ω')
    (hcode : (rv.subst Δ.layoutSubst).subst Program.eraseLifetimes =
      rv_l.subst Program.eraseLifetimes)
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
  | fnPtr hrv hf hlα hlτ hwτ hτ hv hΩ =>
      subst hrv; subst hv; subst hΩ
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨βs, ts', rfl, hlen, hts⟩ := Program.rvalue_erasure_inv hcode
      have hlenτ := congrArg List.length hts
      simp only [List.length_map] at hlen hlenτ
      refine ⟨_, Ω_l, .fnPtr rfl hf (hlen.symm.trans hlα) (hlenτ.symm.trans hlτ) rfl rfl,
        .fnPtr rfl ?_ rfl, hEnv⟩
      have he := congrArg (List.map BC.Value.eraseLifetimes) hts
      simp only [List.map_map, Function.comp_def, eraseLifetimes_subst_code] at he
      exact he.symm
  | mutBorrow hrv | resBorrow hrv | shrBorrowFresh hrv | shrBorrowBorrow hrv | shrBorrowLoan hrv =>
      subst hrv
      rw [BC.Rvalue.subst] at hcode
      have he := Program.rvalue_erasure_inv hcode
      dsimp at he
      clear hcode
      subst rv_l
      simpa only [BC.Rvalue.subst] using hold.context_toLLBC hs hEnv
  | boolNeg hrv hop hscalar hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      rw [ToLLBC.cases_iff] at hval
      subst w
      exact ⟨.lit _, Ω'_l, .boolNeg rfl hop_l rfl, .lit rfl rfl, hrel⟩
  | u32Add hrv hop₀ hscalar₀ hop₁ hscalar₁ hv =>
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
      exact ⟨.lit _, Ω₂_l, .u32Add rfl hop₀_l hop₁_l rfl, .lit rfl rfl, hrel₂⟩
  | new hrv hop hv =>
      subst hrv; subst hv
      rw [BC.Rvalue.subst] at hcode
      obtain ⟨op_l, rfl, hopCode⟩ := Program.rvalue_erasure_inv hcode
      obtain ⟨w, Ω'_l, hop_l, hval, hrel, hevol⟩ :=
        OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hs hEnv
      obtain ⟨id_box, hfresh⟩ := LLBC.BoxId.exists_fresh (Ω'_l.boxSet ∪ w.boxSet)
      exact ⟨.box id_box w, Ω'_l, .new rfl hop_l hfresh rfl, .box rfl hval rfl, hrel⟩

end BorrowCheck.LLBCA

end
