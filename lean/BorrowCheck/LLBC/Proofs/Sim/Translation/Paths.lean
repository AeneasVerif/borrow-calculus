module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Projection translation depends on structure, never on chosen target annotations. -/
def Value.pathToLLBC : Value → PathElems → Option LLBC.PathElems
  | _, [] => some []
  | .var _ v, .var :: P => v.pathToLLBC P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.pathToLLBC P
  | .box v, .deref :: P => (v.pathToLLBC P).map (.deref :: ·)
  | .mutBorrow _ _ _ _ _ v, .deref :: P => (v.pathToLLBC P).map (.deref :: ·)
  | .pinnedMutBorrow _ _ _ _ _ _ v, .deref :: P => (v.pathToLLBC P).map (.deref :: ·)
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle :: P => (v.pathToLLBC P).map (.cycle :: ·)
  | .virtualMutLoan _ _ v _ _, .loan :: P => v.pathToLLBC P
  | .fakeMutLoan _ v, .loan :: P => v.pathToLLBC P
  | .activatedResBorrow _ _ _ _ v, .loan :: P
  | .activatedResLoan _ _ _ _ _ v, .loan :: P => v.pathToLLBC P
  | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan :: P
  | .cyclicResLoan _ _ _ _ _ _ _ v, .loan :: P => (v.pathToLLBC P).map (.loan :: ·)
  | .bot (some v) _, .bot :: P => v.pathToLLBC P
  | .deadMutBorrow _ _ _ _ _ (some v), .bot :: P => v.pathToLLBC P
  | .deadShrBorrow _ _ _ (some v), .bot :: P => v.pathToLLBC P
  | .shrLoan _ _ _ v, .loan :: P => (v.pathToLLBC P).map (.loan :: ·)
  | .tuple vs, .field i :: P =>
      (vs[i]?).bind (fun v => (v.pathToLLBC P).map (.field i :: ·))
  | .adt _ _ _ _ _ vs _ _ _, .field i :: P =>
      (vs[i]?).bind (fun v => (v.pathToLLBC P).map (.field i :: ·))
  | .variants _ _ _ vs _, .field i :: P =>
      (vs[i]?).bind (fun v => (v.pathToLLBC P).map (.field i :: ·))
  | _, _ => none
termination_by _ P => P.length

theorem Read.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v r : Value} {P : PathElems}
    (h : Read v P r) :
    ∀ {w}, ToLLBC D Δ v w →
      ∃ Pi wr, v.pathToLLBC P = some Pi ∧ LLBC.Read w Pi wr ∧ ToLLBC D Δ r wr := by
  induction h with
  | base hP hr =>
      intro w ht
      subst hP; subst hr
      exact ⟨[], w, by simp [Value.pathToLLBC], .base rfl rfl, ht⟩
  | var hv hP h ih | ifThenElse hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | derefBox hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨id_box, w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.deref :: Pi, wr, by simp [Value.pathToLLBC, hPi], .derefBox rfl rfl hr, hrel⟩
  | derefMutBorrow hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.deref :: Pi, wr, by simp [Value.pathToLLBC, hPi], .mutBorrow rfl rfl hr, hrel⟩
  | pinnedMutBorrow hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.deref :: Pi, wr, by simp [Value.pathToLLBC, hPi], .mutBorrow rfl rfl hr, hrel⟩
  | cyclicMutBorrow hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τ, w₀, rfl, hc, ht⟩ := ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.cycle :: Pi, wr, by simp [Value.pathToLLBC, hPi], .cyclicMutBorrow rfl rfl hr, hrel⟩
  | virtualMutLoan hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | fakeMutLoan hv hP h ih | activatedResBorrow hv hP h ih | activatedResLoan hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | bot hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | deadMutBorrow hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | deadShrBorrow hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      simpa only [Value.pathToLLBC] using ih ht
  | shrLoan hv hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.loan :: Pi, wr, by simp [Value.pathToLLBC, hPi], .shrLoan rfl rfl hr, hrel⟩
  | resLoan hv hP h ih =>
      intro w ht
      subst hv; subst hP
      obtain ⟨τ, w₀, rfl, ht, hc⟩ := ToLLBC.cases_iff.mp ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.loan :: Pi, wr, by simp [Value.pathToLLBC, hPi], .resLoan rfl rfl hr, hrel⟩
  | cyclicResLoan hv hP h ih =>
      intro w ht
      subst hv; subst hP
      obtain ⟨τ, w₀, rfl, ht, hc⟩ := ToLLBC.cases_iff.mp ht
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih ht
      exact ⟨.loan :: Pi, wr, by simp [Value.pathToLLBC, hPi], .cyclicResLoan rfl rfl hr, hrel⟩
  | @fieldTuple v r v_i vs i projs P hv hget hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨ws, rfl, ht⟩ := ht
      obtain ⟨w_i, hw_i, hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih hrel_i
      exact ⟨.field i :: Pi, wr, by simp [Value.pathToLLBC, hget, hPi],
        .fieldTuple rfl hw_i rfl hr, hrel⟩
  | @fieldAdt v r v_i T n cons αs τs vs _ _ _ i projs P hv hget hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τs', ws, rfl, htypes, ht⟩ := ht
      obtain ⟨w_i, hw_i, hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih hrel_i
      exact ⟨.field i :: Pi, wr, by simp [Value.pathToLLBC, hget, hPi],
        .fieldAdt rfl hw_i rfl hr, hrel⟩
  | @fieldVariants v r v_i T n τs vs V i projs P hv hget hP h ih =>
      intro w ht
      subst hv; subst hP
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τs', ws, rfl, htypes, ht⟩ := ht
      obtain ⟨w_i, hw_i, hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wr, hPi, hr, hrel⟩ := ih hrel_i
      exact ⟨.field i :: Pi, wr, by simp [Value.pathToLLBC, hget, hPi],
        .fieldAdt rfl hw_i rfl hr, hrel⟩

theorem Write.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {v v_n out : Value} {P : PathElems}
    (h : Write v P v_n out) :
    ∀ {w w_n}, ToLLBC D Δ v w → ToLLBC D Δ v_n w_n →
      ∃ Pi wout, v.pathToLLBC P = some Pi ∧ LLBC.Write w Pi w_n wout ∧
        ToLLBC D Δ out wout := by
  induction h with
  | base hP ho =>
      intro w w_n ht hn
      subst hP; subst ho
      exact ⟨[], w_n, by simp [Value.pathToLLBC], .base rfl rfl, hn⟩
  | ifThenElse hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .ifThenElse rfl hrel⟩
  | var hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .var rfl hrel⟩
  | derefBox hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨id_box, w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.deref :: Pi, .box id_box wout, by simp [Value.pathToLLBC, hPi],
        .derefBox rfl rfl rfl hw, .box rfl hrel rfl⟩
  | derefMutBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.deref :: Pi, .mutBorrow _ wout, by simp [Value.pathToLLBC, hPi],
        .mutBorrow rfl rfl rfl hw, .mutBorrow rfl hrel rfl⟩
  | pinnedMutBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.deref :: Pi, .mutBorrow _ wout, by simp [Value.pathToLLBC, hPi],
        .mutBorrow rfl rfl rfl hw, .pinnedMutBorrow rfl hrel rfl⟩
  | cyclicMutBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τ, w₀, rfl, hc, ht⟩ := ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.cycle :: Pi, .cyclicMutBorrow _ τ wout, by simp [Value.pathToLLBC, hPi],
        .cyclicMutBorrow rfl rfl rfl hw, .cyclicMutBorrow rfl hc hrel rfl⟩
  | virtualMutLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .virtualMutLoan rfl hrel⟩
  | fakeMutLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .fakeMutLoan rfl hrel⟩
  | activatedResBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih (ToLLBC.cases_iff.mp ht) hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi,
        hw, .activatedResBorrow rfl hrel⟩
  | activatedResLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih (ToLLBC.cases_iff.mp ht) hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi,
        hw, .activatedResLoan rfl hrel⟩
  | resLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      obtain ⟨τ, w₀, rfl, ht, hc⟩ := ToLLBC.cases_iff.mp ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.loan :: Pi, .resLoan _ wout τ, by simp [Value.pathToLLBC, hPi],
        .resLoan rfl rfl rfl hw, .resLoan rfl hrel hc rfl⟩
  | cyclicResLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      obtain ⟨τ, w₀, rfl, ht, hc⟩ := ToLLBC.cases_iff.mp ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.loan :: Pi, .cyclicResLoan _ τ wout, by simp [Value.pathToLLBC, hPi],
        .cyclicResLoan rfl rfl rfl hw, .cyclicResLoan rfl hrel hc rfl⟩
  | bot hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .botSome rfl hrel⟩
  | deadMutBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .deadMutBorrowSome rfl hrel⟩
  | deadShrBorrow hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨Pi, wout, by simpa only [Value.pathToLLBC] using hPi, hw, .deadShrBorrowSome rfl hrel⟩
  | shrLoan hv hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨w₀, rfl, ht⟩ := ht
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih ht hn
      exact ⟨.loan :: Pi, .shrLoan _ wout, by simp [Value.pathToLLBC, hPi],
        .shrLoan rfl rfl rfl hw, .shrLoan rfl hrel rfl⟩
  | @fieldTuple v v_n out v_i v_i' vs i projs P hv hget hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨ws, rfl, ht⟩ := ht
      obtain ⟨w_i, hget', hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih hrel_i hn
      refine ⟨.field i :: Pi, .tuple (ws.set i wout), by simp [Value.pathToLLBC, hget, hPi],
        .fieldTuple rfl hget' rfl rfl hw, ?_⟩
      rw [ToLLBC.cases_iff]
      exact ⟨_, rfl, ToLLBC.list_set ht hrel i⟩
  | @fieldAdt v v_n out v_i v_i' T n cons αs τs vs _ _ _ i projs P hv hget hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τs', ws, rfl, htypes, ht⟩ := ht
      obtain ⟨w_i, hget', hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih hrel_i hn
      refine ⟨.field i :: Pi, .adt T n τs' (ws.set i wout), by simp [Value.pathToLLBC, hget, hPi],
        .fieldAdt rfl hget' rfl rfl hw, ?_⟩
      rw [ToLLBC.cases_iff]
      exact ⟨_, _, rfl, htypes, ToLLBC.list_set ht hrel i⟩
  | @fieldVariants v v_n out v_i v_i' T n τs vs V i projs P hv hget hP ho h ih =>
      intro w w_n ht hn
      subst hv; subst hP; subst ho
      rw [ToLLBC.cases_iff] at ht
      obtain ⟨τs', ws, rfl, htypes, ht⟩ := ht
      obtain ⟨w_i, hget', hrel_i⟩ := ToLLBC.list_lookup ht hget
      obtain ⟨Pi, wout, hPi, hw, hrel⟩ := ih hrel_i hn
      refine ⟨.field i :: Pi, .adt T n τs' (ws.set i wout), by simp [Value.pathToLLBC, hget, hPi],
        .fieldAdt rfl hget' rfl rfl hw, ?_⟩
      rw [ToLLBC.cases_iff]
      exact ⟨_, _, rfl, htypes, ToLLBC.list_set ht hrel i⟩

theorem Read.toLLBC_write {D : BC.DeclCtx} {Δ : TyVarCtx} {v r v_n out : Value}
    {P : PathElems} {w w_n : LLBC.Value} (hr : Read v P r) (hw : Write v P v_n out)
    (ht : ToLLBC D Δ v w) (hn : ToLLBC D Δ v_n w_n) :
    ∃ Pi wr wout, v.pathToLLBC P = some Pi ∧ LLBC.Read w Pi wr ∧
      ToLLBC D Δ r wr ∧ LLBC.Write w Pi w_n wout ∧ ToLLBC D Δ out wout := by
  obtain ⟨Pi, wr, hPi, hr', hrr⟩ := hr.toLLBC ht
  obtain ⟨Q, wout, hQ, hw', hwr⟩ := hw.toLLBC ht hn
  have he : Pi = Q := Option.some.inj (hPi.symm.trans hQ)
  subst Q
  exact ⟨Pi, wr, wout, hPi, hr', hrr, hw', hwr⟩

def Env.pathToLLBC (Ω : Env) (π : Path) : Option LLBC.Path :=
  (Ω.lookup π.pos).bind fun v =>
    (v.pathToLLBC π.projs).map fun Pi => ⟨Ω.toLLBCPos π.pos, Pi⟩

theorem EnvRead.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    {π : Path} {v : Value} (hr : EnvRead Ω_r π v) (h : EnvToLLBC D Δ Ω_r Ω_l) :
    ∃ π_l w, Ω_r.pathToLLBC π = some π_l ∧ LLBC.EnvRead Ω_l π_l w ∧ ToLLBC D Δ v w := by
  cases hr with
  | base hl hr =>
      obtain ⟨w₀, hl', hroot⟩ := h.lookup hl
      obtain ⟨Pi, w, hPi, hr', hrel⟩ := hr.toLLBC hroot
      exact ⟨⟨Ω_r.toLLBCPos π.pos, Pi⟩, w, by simp [Env.pathToLLBC, hl, hPi],
        .base hl' hr', hrel⟩

theorem EnvWrite.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env}
    {π : Path} {v : Value} {w : LLBC.Value}
    (hw : EnvWrite Ω_r π v Ω'_r) (h : EnvToLLBC D Δ Ω_r Ω_l) (hv : ToLLBC D Δ v w) :
    ∃ π_l Ω'_l, Ω_r.pathToLLBC π = some π_l ∧ LLBC.EnvWrite Ω_l π_l w Ω'_l ∧
      EnvToLLBC D Δ Ω'_r Ω'_l := by
  cases hw with
  | base hl hw he =>
      obtain ⟨w₀, hl', hroot⟩ := h.lookup hl
      obtain ⟨Pi, wout, hPi, hw', hrel⟩ := hw.toLLBC hroot hv
      refine ⟨⟨Ω_r.toLLBCPos π.pos, Pi⟩, Ω_l.update (Ω_r.toLLBCPos π.pos) wout,
        by simp [Env.pathToLLBC, hl, hPi], .base hl' hw' rfl, ?_⟩
      rw [he]
      exact h.update hrel π.pos

theorem EnvRead.toLLBC_write {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env} {π : Path} {r v : Value} {w : LLBC.Value}
    (hr : EnvRead Ω_r π r) (hw : EnvWrite Ω_r π v Ω'_r)
    (h : EnvToLLBC D Δ Ω_r Ω_l) (hv : ToLLBC D Δ v w) :
    ∃ π_l wr Ω'_l, Ω_r.pathToLLBC π = some π_l ∧ LLBC.EnvRead Ω_l π_l wr ∧
      ToLLBC D Δ r wr ∧ LLBC.EnvWrite Ω_l π_l w Ω'_l ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  obtain ⟨π_l, wr, hπ, hr', hrr⟩ := hr.toLLBC h
  obtain ⟨π'_l, Ω'_l, hπ', hw', hwr⟩ := hw.toLLBC h hv
  have he : π_l = π'_l := Option.some.inj (hπ.symm.trans hπ')
  subst π'_l
  exact ⟨π_l, wr, Ω'_l, hπ, hr', hrr, hw', hwr⟩

theorem _root_.BorrowCheck.LLBC.Read.append {v w u : LLBC.Value} {P Q : LLBC.PathElems}
    (h : LLBC.Read v P w) (h' : LLBC.Read w Q u) : LLBC.Read v (P ++ Q) u := by
  induction h with
  | base hP hw => subst hP; subst hw; exact h'
  | derefBox hv hP h ih => subst hv; subst hP; exact .derefBox rfl rfl (ih h')
  | mutBorrow hv hP h ih => subst hv; subst hP; exact .mutBorrow rfl rfl (ih h')
  | shrLoan hv hP h ih => subst hv; subst hP; exact .shrLoan rfl rfl (ih h')
  | resLoan hv hP h ih => subst hv; subst hP; exact .resLoan rfl rfl (ih h')
  | cyclicResLoan hv hP h ih => subst hv; subst hP; exact .cyclicResLoan rfl rfl (ih h')
  | cyclicMutBorrow hv hP h ih => subst hv; subst hP; exact .cyclicMutBorrow rfl rfl (ih h')
  | fieldTuple hv hget hP h ih => subst hv; subst hP; exact .fieldTuple rfl hget rfl (ih h')
  | fieldAdt hv hget hP h ih => subst hv; subst hP; exact .fieldAdt rfl hget rfl (ih h')

theorem _root_.BorrowCheck.LLBC.EnvRead.append {Ω : LLBC.Env} {π : LLBC.Path}
    {v w : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.EnvRead Ω π v) (h' : LLBC.Read v P w) : LLBC.EnvRead Ω (π ++ P) w := by
  cases h with
  | base hl hr => exact .base hl (hr.append h')

def targetBranches (P : LLBC.PathElems) : List Nat :=
  P.filterMap (fun e => match e with | .field i => some i | _ => none)

theorem targetBranches_prefix {P Q : LLBC.PathElems} (h : P <+: Q) :
    targetBranches P <+: targetBranches Q := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨targetBranches R, by simp [targetBranches]⟩

theorem Read.pathToLLBC_branches {v u : Value} {P : PathElems} (hr : Read v P u) :
    ∀ {Pi}, v.pathToLLBC P = some Pi → P.branches = targetBranches Pi := by
  induction hr with
  | base hp hv =>
      intro Pi he
      subst hp
      simp only [Value.pathToLLBC, Option.some.injEq] at he
      subst Pi
      rfl
  | var hv hp hr ih | ifThenElse hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa only [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | derefBox hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simpa [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons] using ih hq
  | derefMutBorrow hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simpa [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons] using ih hq
  | pinnedMutBorrow hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simpa [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons] using ih hq
  | cyclicMutBorrow hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simpa [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons] using ih hq
  | virtualMutLoan hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | fakeMutLoan hv hp hr ih | activatedResBorrow hv hp hr ih | activatedResLoan hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | bot hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | deadMutBorrow hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | deadShrBorrow hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simpa [PathElems.branches, PathElem.branch?, List.filterMap_cons] using
        ih (by simpa only [Value.pathToLLBC] using he)
  | shrLoan hv hp hr ih | resLoan hv hp hr ih | cyclicResLoan hv hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simpa [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons] using ih hq
  | fieldTuple hv hg hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC, hg, Option.bind_some] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons]
      exact congrArg (List.cons _) (ih hq)
  | fieldAdt hv hg hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC, hg, Option.bind_some] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons]
      exact congrArg (List.cons _) (ih hq)
  | fieldVariants hv hg hp hr ih =>
      intro Pi he
      subst hv; subst hp
      simp only [Value.pathToLLBC, hg, Option.bind_some] at he
      obtain ⟨Q, hq, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [PathElems.branches, PathElem.branch?, targetBranches, List.filterMap_cons]
      exact congrArg (List.cons _) (ih hq)

theorem Env.bindingPos_strictMono (es : List EnvElem) : StrictMono (Env.bindingPos es) := by
  induction es with
  | nil => exact fun _ _ h => h
  | cons e es ih =>
      cases e with
      | frame =>
          intro i j hij
          exact Nat.add_lt_add_right (ih hij) 1
      | binding b v =>
          intro i j hij
          cases i with
          | zero =>
              cases j with
              | zero => omega
              | succ j => simp [Env.bindingPos]
          | succ i =>
              cases j with
              | zero => omega
              | succ j => exact Nat.add_lt_add_right (ih (by omega)) 1

theorem Env.pathToLLBC_pos {Ω : Env} {π : Path} {π_l : LLBC.Path}
    (h : Ω.pathToLLBC π = some π_l) : π_l.pos = Ω.toLLBCPos π.pos := by
  cases hl : Ω.lookup π.pos with
  | none => simp [Env.pathToLLBC, hl] at h
  | some v =>
      simp only [Env.pathToLLBC, hl, Option.bind_some] at h
      obtain ⟨P, hp, he⟩ := Option.map_eq_some_iff.mp h
      exact (congrArg LLBC.Path.pos he).symm

/-- Erasure preserves disjointness of actual physical reads, despite deleting unary steps. -/
theorem EnvRead.toLLBC_disjoint {Ω : Env} {π ρ : Path} {v u : Value}
    {π_l ρ_l : LLBC.Path} (hp : EnvRead Ω π v) (hq : EnvRead Ω ρ u)
    (hπ : Ω.pathToLLBC π = some π_l) (hρ : Ω.pathToLLBC ρ = some ρ_l)
    (hd : Path.Disjoint π ρ) : LLBC.Path.Disjoint π_l ρ_l := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, Q⟩ := ρ
  by_cases hij : i = j
  · subst j
    cases hp with
    | @base root hl hp =>
        cases hq with
        | @base root' hl' hq =>
            have he := Option.some.inj (hl'.symm.trans hl)
            subst root'
            simp only [Env.pathToLLBC, hl, Option.bind_some] at hπ hρ
            obtain ⟨Pi, hPi, rfl⟩ := Option.map_eq_some_iff.mp hπ
            obtain ⟨Qi, hQi, rfl⟩ := Option.map_eq_some_iff.mp hρ
            have hbP := hp.pathToLLBC_branches hPi
            have hbQ := hq.pathToLLBC_branches hQi
            constructor
            · intro ht
              have hb := targetBranches_prefix ht.2
              rw [← hbP, ← hbQ] at hb
              rcases hp.comparable_of_branches_comparable hq (Or.inl hb) with h | h
              · exact hd.1 ⟨rfl, h⟩
              · exact hd.2 ⟨rfl, h⟩
            · intro ht
              have hb := targetBranches_prefix ht.2
              rw [← hbQ, ← hbP] at hb
              rcases hp.comparable_of_branches_comparable hq (Or.inr hb) with h | h
              · exact hd.1 ⟨rfl, h⟩
              · exact hd.2 ⟨rfl, h⟩
  · have hpos : π_l.pos ≠ ρ_l.pos := by
      intro he
      apply hij
      apply (Env.bindingPos_strictMono Ω.elems).injective
      exact (Env.pathToLLBC_pos hπ).symm.trans (he.trans (Env.pathToLLBC_pos hρ))
    exact ⟨fun h => hpos h.1, fun h => hpos h.1.symm⟩

theorem disjoint_cons_tail {α : Type} {e : α} {P Q : List α}
    (h : ¬ (e :: P <+: e :: Q) ∧ ¬ (e :: Q <+: e :: P)) :
    ¬ (P <+: Q) ∧ ¬ (Q <+: P) :=
  ⟨fun hp => h.1 (List.cons_prefix_cons.mpr ⟨rfl, hp⟩),
   fun hq => h.2 (List.cons_prefix_cons.mpr ⟨rfl, hq⟩)⟩

theorem Write.pathToLLBC_frame {v out new : Value} {P : PathElems}
    (h : Write v P new out) :
    ∀ Q, PathElems.Disjoint P Q → out.pathToLLBC Q = v.pathToLLBC Q := by
  induction h with
  | base hp hout => intro Q hd; subst hp; exact (hd.1 List.nil_prefix).elim
  | ifThenElse hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | ifThenElse => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | var | deref | loan | bot | cycle | field i => simp [Value.pathToLLBC]
  | var hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | var => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | derefBox hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp only [Value.pathToLLBC, ih Q (disjoint_cons_tail hd)]
          | var => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | derefMutBorrow hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp only [Value.pathToLLBC, ih Q (disjoint_cons_tail hd)]
          | var => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | pinnedMutBorrow hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp only [Value.pathToLLBC, ih Q (disjoint_cons_tail hd)]
          | var => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | cyclicMutBorrow hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | cycle => simp only [Value.pathToLLBC, ih Q (disjoint_cons_tail hd)]
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | virtualMutLoan hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | loan => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | fakeMutLoan hv hp hout h ih | activatedResBorrow hv hp hout h ih
  | activatedResLoan hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | loan => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | bot hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | bot => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | deadMutBorrow hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | bot => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | deadShrBorrow hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | bot => simpa only [Value.pathToLLBC] using ih Q (disjoint_cons_tail hd)
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | shrLoan hv hp hout h ih | resLoan hv hp hout h ih | cyclicResLoan hv hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | loan => simp only [Value.pathToLLBC, ih Q (disjoint_cons_tail hd)]
          | deref => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | field i | ifThenElse => simp [Value.pathToLLBC]
  | @fieldTuple v new out vi vi' vs i P R hv hg hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | ifThenElse => simp [Value.pathToLLBC]
          | field j =>
              by_cases hij : i = j
              · subst j
                have hi := (List.getElem?_eq_some_iff.mp hg).1
                simp only [Value.pathToLLBC, hg, List.getElem?_set_self hi, Option.bind_some,
                  ih Q (disjoint_cons_tail hd)]
              · simp only [Value.pathToLLBC, List.getElem?_set_ne hij]
  | @fieldAdt v new out vi vi' T tag cons αs ts vs _ _ _ i P R hv hg hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | ifThenElse => simp [Value.pathToLLBC]
          | field j =>
              by_cases hij : i = j
              · subst j
                have hi := (List.getElem?_eq_some_iff.mp hg).1
                simp only [Value.pathToLLBC, hg, List.getElem?_set_self hi, Option.bind_some,
                  ih Q (disjoint_cons_tail hd)]
              · simp only [Value.pathToLLBC, List.getElem?_set_ne hij]
  | @fieldVariants v new out vi vi' T tag ts vs V i P R hv hg hp hout h ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp [Value.pathToLLBC]
          | loan => simp [Value.pathToLLBC]
          | bot => simp [Value.pathToLLBC]
          | var => simp [Value.pathToLLBC]
          | cycle => simp [Value.pathToLLBC]
          | ifThenElse => simp [Value.pathToLLBC]
          | field j =>
              by_cases hij : i = j
              · subst j
                have hi := (List.getElem?_eq_some_iff.mp hg).1
                simp only [Value.pathToLLBC, hg, List.getElem?_set_self hi, Option.bind_some,
                  ih Q (disjoint_cons_tail hd)]
              · simp only [Value.pathToLLBC, List.getElem?_set_ne hij]

theorem Env.bindingPos_update (es : List EnvElem) (i j : Nat) (v : Value) :
    Env.bindingPos (Env.updateElems es i v) j = Env.bindingPos es j := by
  induction es generalizing i j with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa only [Env.updateElems, Env.bindingPos] using congrArg (· + 1) (ih i j)
      | binding b u =>
          cases i with
          | zero =>
              cases j with
              | zero => rfl
              | succ j => rfl
          | succ i =>
              cases j with
              | zero => rfl
              | succ j => simpa only [Env.updateElems, Env.bindingPos] using congrArg (· + 1) (ih i j)

theorem Env.toLLBCPos_update (Ω : Env) (i j : Nat) (v : Value) :
    (Ω.update i v).toLLBCPos j = Ω.toLLBCPos j :=
  Env.bindingPos_update Ω.elems i j v

theorem EnvWrite.pathToLLBC_frame {Ω Ω' : Env} {π ρ : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hd : Path.Disjoint π ρ) :
    Ω'.pathToLLBC ρ = Ω.pathToLLBC ρ := by
  cases hw with
  | @base root out hl hw hΩ =>
      subst Ω'
      by_cases he : π.pos = ρ.pos
      · have hd' : PathElems.Disjoint π.projs ρ.projs :=
          ⟨fun hp => hd.1 ⟨he, hp⟩, fun hp => hd.2 ⟨he.symm, hp⟩⟩
        simp only [Env.pathToLLBC, ← he, Env.lookup_update_self hl, hl, Option.bind_some,
          Env.toLLBCPos_update, hw.pathToLLBC_frame _ hd']
      · simp only [Env.pathToLLBC, Env.lookup_update_ne he, Env.toLLBCPos_update]

theorem EnvWrite.readback {Ω Ω' : Env} {π : Path} {v : Value}
    (h : EnvWrite Ω π v Ω') : EnvRead Ω' π v := by
  cases h with
  | base hl hw he =>
      subst Ω'
      exact .base (Env.lookup_update_self hl) hw.readback

namespace OperandSimulation

def targetRead (v : LLBC.Value) (P : LLBC.PathElems) : Option LLBC.Value :=
  match P with
  | [] => some v
  | e :: Q =>
      match v, e with
      | .box _ u, .deref | .mutBorrow _ u, .deref | .shrLoan _ u, .loan
      | .resLoan _ u _, .loan | .cyclicResLoan _ _ u, .loan
      | .cyclicMutBorrow _ _ u, .cycle => targetRead u Q
      | .tuple vs, .field i | .adt _ _ _ vs, .field i =>
          vs[i]?.bind (fun u => targetRead u Q)
      | _, _ => none
termination_by P.length

theorem target_read_computed {v u : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Read v P u) : targetRead v P = some u := by
  induction h with
  | base hp hv => subst hp; subst hv; simp [targetRead]
  | derefBox hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | mutBorrow hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | shrLoan hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | resLoan hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | cyclicResLoan hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | cyclicMutBorrow hv hp h ih => subst hv; subst hp; simpa only [targetRead] using ih
  | fieldTuple hv hg hp h ih => subst hv; subst hp; simpa only [targetRead, hg, Option.bind_some] using ih
  | fieldAdt hv hg hp h ih => subst hv; subst hp; simpa only [targetRead, hg, Option.bind_some] using ih

end OperandSimulation

end BorrowCheck.LLBCA

end
