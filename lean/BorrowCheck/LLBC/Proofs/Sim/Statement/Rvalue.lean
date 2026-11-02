module

public import BorrowCheck.LLBC.Proofs.Env
public import BorrowCheck.LLBC.Proofs.Lemmas.StatePreservation
public import BorrowCheck.LLBC.Proofs.Sim.Operand.Operands
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Values
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Reorganization

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem fresh_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {ℓ : LoanId}
    (hEnv : EnvToLLBC D Δ Ω_r Ω_l) (hf : Ω_r.FreshLoan ℓ) : Ω_l.FreshLoan ℓ := by
  simpa only [Env.FreshLoan, LLBC.Env.FreshLoan, hEnv.loans_eq] using hf

private theorem shared_compatible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π : Path} {v : Value} {w : LLBC.Value} {τ : BC.Value}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hr : EnvRead Ω π v)
    (hs : SharedSubtypeVT D Δ Γ v τ) (he : ToLLBC D Δ v w) :
    w.Compatible D (τ.subst Δ.layoutSubst) := by
  exact hs.compatible_from_weak hinv.1.declsWf hinv.1.tyVarsWf (hinv.1.read hr)
    (hr.strongAdt hinv.1.strongAdt) he

private theorem shared_project {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {π π' : Path} {π_l : LLBC.Path}
    {v_l v_a : Value} {w_l : LLBC.Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {β : Lifetime} {P : Projs} {τ_c : BC.Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hr : EnvRead Ω_r π (.shrLoan vis ℓ α v_l))
    (hl : LLBC.EnvRead Ω_l π_l (.shrLoan ℓ w_l))
    (hπ : Ω_r.pathToLLBC π = some π_l) (hrel : ToLLBC D Δ v_l w_l)
    (hp : PlaceEval Γ Ω_r (π ++ [PathElem.loan]) v_l P (.deref β) v_a π')
    (hs : SharedSubtypeVT D Δ Γ v_a τ_c) :
    ∃ π'_l w_a, Ω_r.pathToLLBC π' = some π'_l ∧ ToLLBC D Δ v_a w_a ∧
      LLBC.PlaceEval Ω_l (π_l ++ [LLBC.PathElem.loan]) w_l P .deref w_a π'_l ∧
      w_a.Compatible D (τ_c.subst Δ.layoutSubst) := by
  obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.loan]) hl hπ
    (.shrLoan rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl))
    (by simp [Value.pathToLLBC])
  obtain ⟨π'_l, w_a, hπ', he, hp_l, hr_l⟩ := hp.toLLBC hEnv hr₀ hl₀ hπ₀ hrel
  refine ⟨π'_l, w_a, hπ', he, ?_, shared_compatible hinv (hp.read_at_output hr₀) hs he⟩
  simpa only [Capa.toLLBC] using hp_l


/-- Every source rvalue transfers from an arbitrary related initial target. -/
theorem EvalRv.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {rv : BC.Rvalue} {v : Value}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalRv D Δ Γ Ω_r rv v Ω'_r) :
    ∃ w Ω'_l, LLBC.EvalRv D Ω_l (rv.subst Δ.layoutSubst) w Ω'_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  cases he with
  | fnPtr hrv hf hlα hlτ _ _ _ _ _ _ _ _ _ _ _ hv hΩ =>
      subst hrv; subst hv; subst hΩ
      refine ⟨_, _, .fnPtr rfl hf (by simpa using hlα) (by simpa using hlτ) rfl rfl,
        .fnPtr rfl ?_ rfl, hEnv⟩
      simp only [List.map_map, Function.comp_def]
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      rename_i p vc tp tf π ℓ α β
      subst hrv; subst hv
      obtain ⟨π_l, wc, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hwc := hinv.1.read hp.read_at_output
      have htpc : tp.Closed := (hpc.closed_iff hinv.1.declsWf).mpr hwc.toBC_closed
      have htp := (hpc.wellFormedL_iff hinv.1.declsWf htpc).mpr hwc.toBC
      have hft := Call.compat_layout (Δ := Δ) hinv.1.declsWf htp.arityOk hpf hinv.1.tyVarsWf.typesClosed
      have hcompat := CompatType.toLLBC_weak hinv.1.declsWf hinv.1.tyVarsWf hwc hpc.symm hrel
      have hnew : ToLLBC D Δ (.resLoan true ℓ α (some α) tp vc true β β tf [])
          (.resLoan ℓ wc (tp.subst Δ.layoutSubst)) := .resLoan rfl hrel hft.symm rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hnew
      have heπ := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨.resBorrow ℓ (tp.subst Δ.layoutSubst), Ω'_l,
        .resBorrow (p := p) (π := π_l) ?_ ?_ (fresh_toLLBC hEnv hfresh) hcompat hw_l rfl,
        .resBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | op hrv hop =>
      subst hrv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      exact ⟨w, Ω'_l, .op (by simp [BC.Rvalue.subst]) hop_l, hrel, hfinal⟩
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      rename_i p v_c τ_p π ℓ α β
      subst hrv; subst hv
      obtain ⟨π_l, w_c, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hwf := hinv.1.read hp.read_at_output
      have hcompat := CompatType.toLLBC_weak hinv.1.declsWf hinv.1.tyVarsWf hwf
        hc.symm hrel
      have hnew : ToLLBC D Δ (.mutLoan true ℓ α α τ_p []) (.mutLoan ℓ (τ_p.subst Δ.layoutSubst)) :=
        .mutLoan rfl (.refl rfl) rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hnew
      have heπ := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨.mutBorrow ℓ w_c, Ω'_l,
        .mutBorrow (p := p) (π := π_l) ?_ ?_ (fresh_toLLBC hEnv hfresh) hcompat hw_l rfl,
        .mutBorrow rfl hrel rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowFresh hrv hp hβ hα hs hvalid hfresh hw hv =>
      rename_i p v_a τ_c π ℓ α β
      subst hrv; subst hv
      obtain ⟨π_l, w_a, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hcompat := shared_compatible hinv hp.read_at_output hs hrel
      have hnew : ToLLBC D Δ (.shrLoan true ℓ (some α) v_a) (.shrLoan ℓ w_a) :=
        .shrLoan rfl hrel rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hnew
      have heπ := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨.shrBorrow ℓ (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowFresh (p := p) (π := π_l) ?_ ?_ (fresh_toLLBC hEnv hfresh) hcompat hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowBorrow hrv hc hp hr hβ hle hpe hs hvalid hfresh hw hv =>
      rename_i p τ₀ τ v_l v_a τ_c π_b π_r π' ℓ ℓ' P vis_l α₀ β α α_l
      subst hrv; subst hv
      have hEnv := ReorganizationSimulation.enlarge_erase_identity hc hEnv
      have hinv := Env.ClosedCycles.enlargeCyclicSets hc hinv
      obtain ⟨π_bl, w_b, hπb, hp_l, hrelb⟩ := hp.toLLBC hEnv
      obtain ⟨τ', hwb⟩ : ∃ τ', w_b = .shrBorrow ℓ τ' := by
        cases hrelb with
        | shrBorrow hv' hc hw' =>
            cases hv'
            exact ⟨_, hw'⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwb
      obtain ⟨π_ll, w_l0, hπl, hrl, hrell⟩ := hr.toLLBC hEnv
      obtain ⟨w_l, hwl, hrelv⟩ : ∃ w_l, w_l0 = .shrLoan ℓ w_l ∧ ToLLBC D Δ v_l w_l := by
        cases hrell with
        | shrLoan hv' h hw' =>
            cases hv'
            exact ⟨_, hw', h⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwl
      obtain ⟨π'_l, w_a, hπ', hrela, hpe_l, hcompat⟩ :=
        shared_project hinv hEnv hr hrl hπl hrelv hpe hs
      obtain ⟨π''_l, Ω'_l, hπ'', hw_l, hfinal⟩ := hw.toLLBC hEnv (.shrLoan rfl hrela rfl)
      have heπ := Option.some.inj (hπ''.symm.trans hπ')
      subst π''_l
      refine ⟨.shrBorrow ℓ' (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowBorrow (p := p) (P := P) (τ_b := τ') (π_b := π_bl) ?_ ?_ hrl hpe_l hcompat
          (fresh_toLLBC hEnv hfresh) hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowLoan hrv hc hp hβ hle hpe hs hvalid hfresh hw hv =>
      rename_i p v_l v_a τ_c π π' α β ℓ ℓ' P
      subst hrv; subst hv
      have hEnv := ReorganizationSimulation.enlarge_erase_identity hc hEnv
      have hinv := Env.ClosedCycles.enlargeCyclicSets hc hinv
      obtain ⟨π_ll, w_l0, hπl, hp_l, hrell⟩ := hp.toLLBC hEnv
      obtain ⟨w_l, hwl, hrelv⟩ : ∃ w_l, w_l0 = .shrLoan ℓ w_l ∧ ToLLBC D Δ v_l w_l := by
        cases hrell with
        | shrLoan hv' h hw' =>
            cases hv'
            exact ⟨_, hw', h⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwl
      have hr := hp.read_at_output
      obtain ⟨π_l2, w_l2, hπl2, hrl, hrell2⟩ := hr.toLLBC hEnv
      have heπl := Option.some.inj (hπl2.symm.trans hπl)
      subst π_l2
      obtain ⟨π'_l, w_a, hπ', hrela, hpe_l, hcompat⟩ :=
        shared_project hinv hEnv hr (w_l := w_l)
          (LLBC.Place.read_at_output hp_l)
          hπl hrelv hpe hs
      obtain ⟨π''_l, Ω'_l, hπ'', hw_l, hfinal⟩ := hw.toLLBC hEnv (.shrLoan rfl hrela rfl)
      have heπ := Option.some.inj (hπ''.symm.trans hπ')
      subst π''_l
      refine ⟨.shrBorrow ℓ' (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowLoan (p := p) (P := P) (ℓ := ℓ) (π_l := π_ll) ?_ ?_ hpe_l hcompat
          (fresh_toLLBC hEnv hfresh) hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | boolNot hrv hop hguard hv =>
      rename_i o b q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (.bool (!b)), Ω'_l, .boolNot (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpArith hrv hop₁ hguard₁ hop₂ hguard₂ hab hv =>
      rename_i o₁ o₂ Ω₁ «⊙_arith» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.arith «⊙_arith» τ_int n m), Ω'_l,
        .binOpArith (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l hab rfl,
        .lit rfl rfl, hfinal⟩
  | binOpCmp hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i o₁ o₂ Ω₁ «⊙_cmp» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.cmp «⊙_cmp» τ_int n m), Ω'_l,
        .binOpCmp (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBoolCmp hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i o₁ o₂ Ω₁ «⊙_cmp» n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.cmpBool «⊙_cmp» n m), Ω'_l,
        .binOpBoolCmp (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | intNot hrv hop hguard hv =>
      rename_i o τ_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.intNot τ_int n), Ω'_l, .intNot (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | intNeg hrv hop hguard hsigned hv =>
      rename_i o τ_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.neg τ_int n), Ω'_l, .intNeg (by simp [BC.Rvalue.subst]) hop_l hsigned rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBit hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i o₁ o₂ Ω₁ «⊙_bit» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.bit «⊙_bit» τ_int n m), Ω'_l,
        .binOpBit (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBoolBit hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i o₁ o₂ Ω₁ «⊙_bit» n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.bitBool «⊙_bit» n m), Ω'_l,
        .binOpBoolBit (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpShift hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i o₁ o₂ Ω₁ «⊙_shift» τ_int τ'_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁⟩ := EvalOp.toLLBC hinv hEnv hop₁
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hinv).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.shift «⊙_shift» τ_int n τ'_int m), Ω'_l,
        .binOpShift (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | intCast hrv hop hguard hv =>
      rename_i o τ_int τ'_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.cast τ_int τ'_int n), Ω'_l, .intCast (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | boolCast hrv hop hguard hv =>
      rename_i o τ_int b q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.castBool τ_int b), Ω'_l, .boolCast (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | new hrv hop hv =>
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal⟩ := EvalOp.toLLBC hinv hEnv hop
      obtain ⟨id_box, hfresh⟩ := LLBC.BoxId.exists_fresh (Ω'_l.boxSet ∪ w.boxSet)
      exact ⟨.box id_box w, Ω'_l, .new (by simp [BC.Rvalue.subst]) hop_l hfresh rfl,
        .box rfl hrel rfl, hfinal⟩

theorem EvalRv.context_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {rv : BC.Rvalue} {v : Value}
    (hctx : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalRv D Δ Γ Ω_r rv v Ω'_r) :
    ∃ w Ω'_l, LLBC.EvalRv D Ω_l (rv.subst Δ.layoutSubst) w Ω'_l ∧
      ToLLBC D Δ v w ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  cases he with
  | fnPtr hrv hf hlα hlτ _ _ _ _ _ _ _ _ _ _ _ hv hΩ =>
      subst hrv; subst hv; subst hΩ
      refine ⟨_, _, .fnPtr rfl hf (by simpa using hlα) (by simpa using hlτ) rfl rfl,
        .fnPtr rfl ?_ rfl, hEnv⟩
      simp only [List.map_map, Function.comp_def]
  | resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv =>
      exact EvalRv.toLLBC hctx hEnv
        (.resBorrow hrv hp hfresh hα hβ hle hpc hpf hpLive hfLive hw hv)
  | op hrv hop =>
      subst hrv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      exact ⟨w, Ω'_l, .op (by simp [BC.Rvalue.subst]) hop_l, hrel, hfinal⟩
  | mutBorrow hrv hp hc hvalid hβ hα hfresh hw hv =>
      rename_i p v_c τ_p π ℓ α β
      subst hrv; subst hv
      obtain ⟨π_l, w_c, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hcompat := CompatType.toLLBC_weak hctx.1.declsWf hctx.1.tyVarsWf
        (hctx.1.read hp.read_at_output) hc.symm hrel
      have hnew : ToLLBC D Δ (.mutLoan true ℓ α α τ_p []) (.mutLoan ℓ (τ_p.subst Δ.layoutSubst)) :=
        .mutLoan rfl (.refl rfl) rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hnew
      have heπ := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨.mutBorrow ℓ w_c, Ω'_l,
        .mutBorrow (p := p) (π := π_l) ?_ ?_ (fresh_toLLBC hEnv hfresh) hcompat hw_l rfl,
        .mutBorrow rfl hrel rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowFresh hrv hp hβ hα hs hvalid hfresh hw hv =>
      rename_i p v_a τ_c π ℓ α β
      subst hrv; subst hv
      obtain ⟨π_l, w_a, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      have hcompat := hs.compatible_from_weak hctx.1.declsWf hctx.1.tyVarsWf
        (hctx.1.read hp.read_at_output) (hp.read_at_output.strongAdt hctx.1.strongAdt) hrel
      have hnew : ToLLBC D Δ (.shrLoan true ℓ (some α) v_a) (.shrLoan ℓ w_a) :=
        .shrLoan rfl hrel rfl
      obtain ⟨π'_l, Ω'_l, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hnew
      have heπ := Option.some.inj (hπ'.symm.trans hπ)
      subst π'_l
      refine ⟨.shrBorrow ℓ (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowFresh (p := p) (π := π_l) ?_ ?_ (fresh_toLLBC hEnv hfresh) hcompat hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowBorrow hrv hc hp hr hβ hle hpe hs hvalid hfresh hw hv =>
      rename_i p τ₀ τ v_l v_a τ_c π_b π_r π' ℓ ℓ' P vis_l α₀ β α α_l
      subst hrv; subst hv
      have hEnv := ReorganizationSimulation.enlarge_erase_identity hc hEnv
      have hctx := Env.ClosedCycles.enlargeCyclicSets hc hctx
      obtain ⟨π_bl, w_b, hπb, hp_l, hrelb⟩ := hp.toLLBC hEnv
      obtain ⟨τ', hwb⟩ : ∃ τ', w_b = .shrBorrow ℓ τ' := by
        cases hrelb with
        | shrBorrow hv' hc hw' =>
            cases hv'
            exact ⟨_, hw'⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwb
      obtain ⟨π_ll, w_l0, hπl, hrl, hrell⟩ := hr.toLLBC hEnv
      obtain ⟨w_l, hwl, hrelv⟩ : ∃ w_l, w_l0 = .shrLoan ℓ w_l ∧ ToLLBC D Δ v_l w_l := by
        cases hrell with
        | shrLoan hv' h hw' =>
            cases hv'
            exact ⟨_, hw', h⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwl
      obtain ⟨π'_l, w_a, hπ', hrela, hpe_l, hcompat⟩ :=
        shared_project hctx hEnv hr hrl hπl hrelv hpe hs
      obtain ⟨π''_l, Ω'_l, hπ'', hw_l, hfinal⟩ := hw.toLLBC hEnv (.shrLoan rfl hrela rfl)
      have heπ := Option.some.inj (hπ''.symm.trans hπ')
      subst π''_l
      refine ⟨.shrBorrow ℓ' (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowBorrow (p := p) (P := P) (τ_b := τ') (π_b := π_bl) ?_ ?_ hrl hpe_l hcompat
          (fresh_toLLBC hEnv hfresh) hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | shrBorrowLoan hrv hc hp hβ hle hpe hs hvalid hfresh hw hv =>
      rename_i p v_l v_a τ_c π π' α β ℓ ℓ' P
      subst hrv; subst hv
      have hEnv := ReorganizationSimulation.enlarge_erase_identity hc hEnv
      have hctx := Env.ClosedCycles.enlargeCyclicSets hc hctx
      obtain ⟨π_ll, w_l0, hπl, hp_l, hrell⟩ := hp.toLLBC hEnv
      obtain ⟨w_l, hwl, hrelv⟩ : ∃ w_l, w_l0 = .shrLoan ℓ w_l ∧ ToLLBC D Δ v_l w_l := by
        cases hrell with
        | shrLoan hv' h hw' =>
            cases hv'
            exact ⟨_, hw', h⟩
        | _ => simp_all only [reduceCtorEq]
      subst hwl
      have hr := hp.read_at_output
      obtain ⟨π_l2, w_l2, hπl2, hrl, hrell2⟩ := hr.toLLBC hEnv
      have heπl := Option.some.inj (hπl2.symm.trans hπl)
      subst π_l2
      obtain ⟨π'_l, w_a, hπ', hrela, hpe_l, hcompat⟩ :=
        shared_project hctx hEnv hr (w_l := w_l)
          (LLBC.Place.read_at_output hp_l)
          hπl hrelv hpe hs
      obtain ⟨π''_l, Ω'_l, hπ'', hw_l, hfinal⟩ := hw.toLLBC hEnv (.shrLoan rfl hrela rfl)
      have heπ := Option.some.inj (hπ''.symm.trans hπ')
      subst π''_l
      refine ⟨.shrBorrow ℓ' (τ_c.subst Δ.layoutSubst), Ω'_l,
        .shrBorrowLoan (p := p) (P := P) (ℓ := ℓ) (π_l := π_ll) ?_ ?_ hpe_l hcompat
          (fresh_toLLBC hEnv hfresh) hw_l rfl,
        .shrBorrow rfl (.refl rfl) rfl, hfinal⟩
      · simp [BC.Rvalue.subst]
      · simpa only [Capa.toLLBC] using hp_l
  | boolNot hrv hop hguard hv =>
      rename_i op b q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (.bool (!b)), Ω'_l, .boolNot (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpArith hrv hop₁ hguard₁ hop₂ hguard₂ hab hv =>
      rename_i op₁ op₂ Ω₁ «⊙_arith» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.arith «⊙_arith» τ_int n m), Ω'_l,
        .binOpArith (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l hab rfl,
        .lit rfl rfl, hfinal⟩
  | binOpCmp hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i op₁ op₂ Ω₁ «⊙_cmp» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.cmp «⊙_cmp» τ_int n m), Ω'_l,
        .binOpCmp (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBoolCmp hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i op₁ op₂ Ω₁ «⊙_cmp» n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.cmpBool «⊙_cmp» n m), Ω'_l,
        .binOpBoolCmp (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | intNot hrv hop hguard hv =>
      rename_i op τ_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.intNot τ_int n), Ω'_l, .intNot (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | intNeg hrv hop hguard hsigned hv =>
      rename_i op τ_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.neg τ_int n), Ω'_l, .intNeg (by simp [BC.Rvalue.subst]) hop_l hsigned rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBit hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i op₁ op₂ Ω₁ «⊙_bit» τ_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.bit «⊙_bit» τ_int n m), Ω'_l,
        .binOpBit (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpBoolBit hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i op₁ op₂ Ω₁ «⊙_bit» n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.bitBool «⊙_bit» n m), Ω'_l,
        .binOpBoolBit (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | binOpShift hrv hop₁ hguard₁ hop₂ hguard₂ hv =>
      rename_i op₁ op₂ Ω₁ «⊙_shift» τ_int τ'_int n m q₁ q₂
      subst hrv; subst hv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact ⟨.lit (BC.Literal.shift «⊙_shift» τ_int n τ'_int m), Ω'_l,
        .binOpShift (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l rfl,
        .lit rfl rfl, hfinal⟩
  | intCast hrv hop hguard hv =>
      rename_i op τ_int τ'_int n q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.cast τ_int τ'_int n), Ω'_l, .intCast (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | boolCast hrv hop hguard hv =>
      rename_i op τ_int b q
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      exact ⟨.lit (BC.Literal.castBool τ_int b), Ω'_l, .boolCast (by simp [BC.Rvalue.subst]) hop_l rfl,
        .lit rfl rfl, hfinal⟩
  | new hrv hop hv =>
      subst hrv; subst hv
      obtain ⟨w, Ω'_l, hop_l, hrel, hfinal, hevol⟩ :=
        OperandSimulation.weak_evalOp_transfer hop hctx hEnv
      obtain ⟨id_box, hfresh⟩ := LLBC.BoxId.exists_fresh (Ω'_l.boxSet ∪ w.boxSet)
      exact ⟨.box id_box w, Ω'_l, .new (by simp [BC.Rvalue.subst]) hop_l hfresh rfl,
        .box rfl hrel rfl, hfinal⟩

/-- An aborting rvalue evaluation is simulated by an aborting one: the operands
    evaluate to the same literals, so the abort condition is the same. -/
theorem EvalRvAbort.context_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {rv : BC.Rvalue}
    (hctx : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalRvAbort D Δ Γ Ω_r rv) :
    LLBC.EvalRvAbort D Ω_l (rv.subst Δ.layoutSubst) := by
  cases he with
  | binOpAbort hrv hop₁ hguard₁ hop₂ hguard₂ hab =>
      subst hrv
      obtain ⟨w₁, Ω₁_l, hop₁_l, hrel₁, hEnv₁, hevol₁⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₁ hctx hEnv
      rw [ToLLBC.cases_iff] at hrel₁
      subst w₁
      have hctx₁ := WeakOperands.tail_lit (hop₁.weak_preserves hctx).1
      obtain ⟨w₂, Ω'_l, hop₂_l, hrel₂, hfinal, hevol₂⟩ :=
        OperandSimulation.weak_evalOp_transfer hop₂ hctx₁ hEnv₁
      rw [ToLLBC.cases_iff] at hrel₂
      subst w₂
      exact .binOpAbort (by simp [BC.Rvalue.subst]) hop₁_l hop₂_l hab

end BorrowCheck.LLBCA

end
