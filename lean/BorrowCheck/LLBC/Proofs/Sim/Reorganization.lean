module

public import BorrowCheck.LLBC.Proofs.Sim.Paths
public import BorrowCheck.LLBC.Proofs.Sim.Subtyping
public import BorrowCheck.LLBC.Proofs.Sim.EndLifetimes
public import BorrowCheck.LLBC.Proofs.Sim.ReorgPreservation

@[expose] public section

namespace BorrowCheck.LLBCA.ReorganizationSimulation

open OperandSimulation (targetRead target_read_computed)
open SubtypingSimulation

theorem target_read_correct {v u : LLBC.Value} {P : LLBC.PathElems}
    (h : targetRead v P = some u) : LLBC.Read v P u := by
  induction P generalizing v with
  | nil =>
      simp only [targetRead, Option.some.injEq] at h
      exact .base rfl h.symm
  | cons e P ih =>
      cases v with
      | lit l => simp [targetRead] at h
      | mutLoan ℓ τ => simp [targetRead] at h
      | cyclicMutLoan ℓ τ => simp [targetRead] at h
      | bot τ => simp [targetRead] at h
      | box v =>
          cases e with
          | deref => exact .derefBox rfl rfl (ih (by simpa only [targetRead] using h))
          | loan => simp [targetRead] at h
          | cycle => simp [targetRead] at h
          | field i => simp [targetRead] at h
      | mutBorrow ℓ v =>
          cases e with
          | deref => exact .mutBorrow rfl rfl (ih (by simpa only [targetRead] using h))
          | loan => simp [targetRead] at h
          | cycle => simp [targetRead] at h
          | field i => simp [targetRead] at h
      | shrLoan ℓ v =>
          cases e with
          | loan => exact .shrLoan rfl rfl (ih (by simpa only [targetRead] using h))
          | deref => simp [targetRead] at h
          | cycle => simp [targetRead] at h
          | field i => simp [targetRead] at h
      | cyclicMutBorrow ℓ τ v =>
          cases e with
          | cycle => exact .cyclicMutBorrow rfl rfl (ih (by simpa only [targetRead] using h))
          | loan => simp [targetRead] at h
          | deref => simp [targetRead] at h
          | field i => simp [targetRead] at h
      | shrBorrow ℓ Q τ => simp [targetRead] at h
      | tuple vs =>
          cases e with
          | deref => simp [targetRead] at h
          | loan => simp [targetRead] at h
          | cycle => simp [targetRead] at h
          | field i =>
              simp only [targetRead] at h
              obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.mp h
              exact .fieldTuple rfl hv rfl (ih hr)
      | adt T tag ts vs =>
          cases e with
          | deref => simp [targetRead] at h
          | loan => simp [targetRead] at h
          | cycle => simp [targetRead] at h
          | field i =>
              simp only [targetRead] at h
              obtain ⟨v, hv, hr⟩ := Option.bind_eq_some_iff.mp h
              exact .fieldAdt rfl hv rfl (ih hr)

theorem target_write_frame {v out new : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write v P new out) :
    ∀ Q, (¬ (P <+: Q) ∧ ¬ (Q <+: P)) → targetRead out Q = targetRead v Q := by
  induction hw with
  | base hp hout => intro Q hd; subst hp; exact (hd.1 List.nil_prefix).elim
  | derefBox hv hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simpa only [targetRead] using ih Q (disjoint_cons_tail hd)
          | loan => simp [targetRead]
          | cycle => simp [targetRead]
          | field i => simp [targetRead]
  | mutBorrow hv hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simpa only [targetRead] using ih Q (disjoint_cons_tail hd)
          | loan => simp [targetRead]
          | cycle => simp [targetRead]
          | field i => simp [targetRead]
  | shrLoan hv hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | loan => simpa only [targetRead] using ih Q (disjoint_cons_tail hd)
          | deref => simp [targetRead]
          | cycle => simp [targetRead]
          | field i => simp [targetRead]
  | cyclicMutBorrow hv hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | cycle => simpa only [targetRead] using ih Q (disjoint_cons_tail hd)
          | loan => simp [targetRead]
          | deref => simp [targetRead]
          | field i => simp [targetRead]
  | @fieldTuple v new out vi vi' vs i P R hv hg hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp [targetRead]
          | loan => simp [targetRead]
          | cycle => simp [targetRead]
          | field j =>
              by_cases hij : i = j
              · subst j
                have hi := (List.getElem?_eq_some_iff.mp hg).1
                simp only [targetRead, hg, List.getElem?_set_self hi, Option.bind_some,
                  ih Q (disjoint_cons_tail hd)]
              · simp only [targetRead, List.getElem?_set_ne hij]
  | @fieldAdt v new out vi vi' T tag ts vs i P R hv hg hp hout hw ih =>
      intro Q hd; subst hv; subst hp; subst hout
      cases Q with
      | nil => exact (hd.2 List.nil_prefix).elim
      | cons e Q =>
          cases e with
          | deref => simp [targetRead]
          | loan => simp [targetRead]
          | cycle => simp [targetRead]
          | field j =>
              by_cases hij : i = j
              · subst j
                have hi := (List.getElem?_eq_some_iff.mp hg).1
                simp only [targetRead, hg, List.getElem?_set_self hi, Option.bind_some,
                  ih Q (disjoint_cons_tail hd)]
              · simp only [targetRead, List.getElem?_set_ne hij]

private theorem target_lookup_update_self {Ω : LLBC.Env} {i : Nat} {old new : LLBC.Value}
    (h : Ω.lookup i = some old) : (Ω.update i new).lookup i = some new := by
  cases hg : Ω.elems[i]? with
  | none => simp [LLBC.Env.lookup, hg] at h
  | some e =>
      cases e with
      | frame => simp [LLBC.Env.lookup, hg] at h
      | binding b v =>
          have hi := (List.getElem?_eq_some_iff.mp hg).1
          simp [LLBC.Env.update, LLBC.Env.lookup, hg, List.getElem?_set_self hi]

private theorem target_lookup_update_ne {Ω : LLBC.Env} {i j : Nat} {new : LLBC.Value}
    (hne : i ≠ j) : (Ω.update i new).lookup j = Ω.lookup j := by
  cases hg : Ω.elems[i]? with
  | none => simp [LLBC.Env.update, hg]
  | some e =>
      cases e with
      | frame => simp [LLBC.Env.update, hg]
      | binding b v =>
          simp [LLBC.Env.update, LLBC.Env.lookup, hg, List.getElem?_set_ne hne]

theorem target_env_read_frame {Ω Ω' : LLBC.Env} {π ρ : LLBC.Path} {new v : LLBC.Value}
    (hw : LLBC.EnvWrite Ω π new Ω') (hr : LLBC.EnvRead Ω ρ v) (hd : π.Disjoint ρ) :
    LLBC.EnvRead Ω' ρ v := by
  cases hw with
  | @base root out hl hw he =>
      subst Ω'
      cases hr with
      | @base root' hl' hr =>
          by_cases hp : π.pos = ρ.pos
          · have hroot : root' = root := by
              apply Option.some.inj
              exact hl'.symm.trans (hp ▸ hl)
            subst root'
            have hdp : ¬ (π.projs <+: ρ.projs) ∧ ¬ (ρ.projs <+: π.projs) :=
              ⟨fun h => hd.1 ⟨hp, h⟩, fun h => hd.2 ⟨hp.symm, h⟩⟩
            apply LLBC.EnvRead.base (v₀ := out)
            · simpa only [← hp] using target_lookup_update_self (new := out) hl
            · exact target_read_correct ((target_write_frame hw _ hdp).trans (target_read_computed hr))
          · exact .base (by rw [target_lookup_update_ne hp]; exact hl') hr

theorem target_env_write_same {Ω Ω' : LLBC.Env} {π : LLBC.Path} {v : LLBC.Value}
    (hr : LLBC.EnvRead Ω π v) (hw : LLBC.EnvWrite Ω π v Ω') : Ω' = Ω := by
  obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hr
  have hs : LLBC.EnvWrite Ω π v Ω := by
    simpa only [hC, hpath] using C.write v v
  exact target_env_write_det hw hs

theorem target_cover_after_bottom {Ω Ω' : LLBC.Env} {π : LLBC.Path} {v : LLBC.Value}
    {τ : BC.Value} {Λ : Finset LoanId} (hr : LLBC.EnvRead Ω π v)
    (hw : LLBC.EnvWrite Ω π (.bot τ) Ω') (hc : Covers Λ Ω) : Covers Λ Ω' := by
  obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hr
  have hwrite : LLBC.EnvWrite Ω π (.bot τ) (C.plug (.bot τ)) := by
    simpa only [hC, hpath] using C.write v (.bot τ)
  have he := target_env_write_det hw hwrite
  subst Ω'
  intro ℓ hℓ
  rcases (C.mem_loans (.bot τ) ℓ).mp hℓ with hCmem | hbot
  · apply hc ℓ
    rw [← hC]
    exact (C.mem_loans v ℓ).mpr (Or.inl hCmem)
  · simp [LLBC.Value.loans] at hbot

theorem covers_related {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {Ω_l : LLBC.Env}
    (h : EnvToLLBC D Δ Ω Ω_l) : Covers Ω.loanSet Ω_l := by
  intro ℓ hℓ
  simpa only [Env.loanSet, List.mem_toFinset, h.loans_eq] using hℓ

theorem value_write_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π : Path} {v v' : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v' Ω')
    (hshape : v.toBC.shape = v'.toBC.shape)
    (hvalue : ∀ {w}, ToLLBC D Δ v w → SubtypeResult D Δ Ω.loanSet v' w) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨π_l, w, hπ, hr_l, hv⟩ := hr.toLLBC hEnv
  obtain ⟨w', hv', hchange, hm'⟩ := hvalue hv
  obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hr_l
  have hallowed : C.Allowed Ω.loanSet := by
    apply EnvContext.allowed_of_cover (w := w)
    simpa only [hC] using covers_related hEnv
  have heval : LLBC.Reorg D Ω_l (C.plug w') := by
    simpa only [hC] using hchange.contextual C hallowed
  obtain ⟨π'_l, Λ, hπ', hw_l, hfinal⟩ := hw.toLLBC hEnv hv'
  have heπ := Option.some.inj (hπ'.symm.trans hπ)
  subst π'_l
  have hwrite : LLBC.EnvWrite Ω_l π_l w' (C.plug w') := by
    simpa only [hC, hpath] using C.write w w'
  have hΛ := target_env_write_det hw_l hwrite
  subst Λ
  have hcomp := BC.Compat.ofShape (hm.read hr).root.layout.bcWf hm'.root.layout.bcWf hshape
  exact ⟨C.plug w', heval, hfinal, hm.write hr hw hm' hcomp⟩

theorem retag_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    {π : Path} {v v' : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v' Ω')
    (hs : Subtype D Δ Γ Α Λ v v')
    (hkeep : ∀ {w}, ToLLBC D Δ v w → ToLLBC D Δ v' w) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  apply value_write_transfer hm hEnv hr hw hs.toBC_shape
  intro w hv
  obtain ⟨w', hv', hc, hm'⟩ := subtype_value hs hm.declsWf (hm.read hr) hv
  exact ⟨w, hkeep hv, ValueChange.refl D Ω.loanSet w, hm'⟩

private theorem sequence_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value} {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v (τ :: ts) v') :
    v'.toBC = latestFuture τ ts := by
  induction ts generalizing Λ v τ with
  | nil =>
      obtain ⟨vi, hs, ht, he⟩ := h
      change vi = v' at he
      subst vi
      exact ht
  | cons τ' ts ih =>
      obtain ⟨vi, hs, ht, hrest⟩ := h
      exact ih hrest

theorem giveback_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {π_b_l π_l_l : LLBC.Path}
    {v_b v'_b v_l v_c v_f : Value} {w_b w_l w_c : LLBC.Value}
    {τ_b τ_f : BC.Value} {ts : List BC.Value} {Α : BC.LftSet}
    {vis : Bool} {α : Option Lifetime}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b v_b) (hl : EnvRead Ω π_l v_l) (hd : Path.Disjoint π_b π_l)
    (hb_l : LLBC.EnvRead Ω_l π_b_l w_b) (hl_l : LLBC.EnvRead Ω_l π_l_l w_l)
    (hπ_b : Ω.pathToLLBC π_b = some π_b_l) (hπ_l : Ω.pathToLLBC π_l = some π_l_l)
    (hmc : v_c.MemoryWf D Δ) (hrc : ToLLBC D Δ v_c w_c)
    (hwb : EnvWrite Ω π_b v'_b Ω₁) (hmb : v'_b.MemoryWf D Δ)
    (hrb : ToLLBC D Δ v'_b (.bot τ_b)) (hshape_b : v_b.toBC.shape = v'_b.toBC.shape)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α v_f else v_f) Ω')
    (hshape_l : v_l.toBC.shape = (if vis then Value.fakeMutLoan α v_f else v_f).toBC.shape)
    (hnative : ∀ {Λ₁ Λ₂ : LLBC.Env}, π_b_l.Disjoint π_l_l →
      LLBC.EnvWrite Ω_l π_b_l (.bot τ_b) Λ₁ → LLBC.EnvWrite Λ₁ π_l_l w_c Λ₂ →
      LLBC.Reorg D Ω_l Λ₂) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  have hdt := hb.toLLBC_disjoint hl hπ_b hπ_l hd
  obtain ⟨π'_b_l, Λ₁, hπ'_b, hwb_l, hEnv₁⟩ := hwb.toLLBC hEnv hrb
  have hpb := Option.some.inj (hπ'_b.symm.trans hπ_b)
  subst π'_b_l
  have hcomp_b := BC.Compat.ofShape (hm.read hb).root.layout.bcWf hmb.root.layout.bcWf hshape_b
  have hm₁ := hm.write hb hwb hmb hcomp_b
  have hl₁ : EnvRead Ω₁ π_l v_l := (hwb.read_disjoint hd).mpr hl
  have hπ₁ : Ω₁.pathToLLBC π_l = some π_l_l := (hwb.pathToLLBC_frame hd).trans hπ_l
  have hl₁_l := target_env_read_frame hwb_l hl_l hdt
  obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hl₁_l
  have hw_current : LLBC.EnvWrite Λ₁ π_l_l w_c (C.plug w_c) := by
    simpa only [hC, hpath] using C.write w_l w_c
  have hfirst := hnative hdt hwb_l hw_current
  have hcover := target_cover_after_bottom hb_l hwb_l (covers_related hEnv)
  have hallowed : C.Allowed Ω.loanSet := by
    apply EnvContext.allowed_of_cover (w := w_l)
    simpa only [hC] using hcover
  obtain ⟨w_f, hrf, hchange, hmf⟩ := subtyped_sequence_value hm.declsWf hs hmc hrc
  have hfinalReorg := hfirst.trans (hchange.contextual C hallowed)
  have hmemReturn : (if vis then Value.fakeMutLoan α v_f else v_f).MemoryWf D Δ := by
    cases vis with
    | false => exact hmf
    | true => exact hmf.fakeMutLoan
  have hrelReturn : ToLLBC D Δ (if vis then Value.fakeMutLoan α v_f else v_f) w_f := by
    cases vis with
    | false => exact hrf
    | true => exact .fakeMutLoan rfl hrf
  obtain ⟨π'_l_l, Λfinal, hπfinal, hwfinal, hEnvFinal⟩ := hwl.toLLBC hEnv₁ hrelReturn
  have hpl := Option.some.inj (hπfinal.symm.trans hπ₁)
  subst π'_l_l
  have hw_ctx : LLBC.EnvWrite Λ₁ π_l_l w_f (C.plug w_f) := by
    simpa only [hC, hpath] using C.write w_l w_f
  have hfinalEq := target_env_write_det hwfinal hw_ctx
  subst Λfinal
  have hcomp_l := BC.Compat.ofShape (hm₁.read hl₁).root.layout.bcWf hmemReturn.root.layout.bcWf hshape_l
  exact ⟨C.plug w_f, hfinalReorg, hEnvFinal, hm₁.write hl₁ hwl hmemReturn hcomp_l⟩

private theorem cml_from_ml_memory {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f τ_w : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hm : (Value.mutLoan vis ℓ α₀ α τ_f ts).MemoryWf D Δ)
    (hr : ToLLBC D Δ (.mutLoan vis ℓ α₀ α τ_f ts) (.mutLoan ℓ τ_w)) :
    (Value.cyclicMutLoan vis ℓ β τ_f ts).MemoryWf D Δ := by
  have hshape : (Value.mutLoan vis ℓ α₀ α τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ β τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Value.shape]
  have hr' : ToLLBC D Δ (.cyclicMutLoan vis ℓ β τ_f ts) (.cyclicMutLoan ℓ τ_w) := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ, he, hc⟩ := hr
    cases he
    exact .cyclicMutLoan rfl hc rfl
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs he; cases he) hshape hm hr hr'
    (by simp [LLBC.Value.layout])
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true => simpa only [Value.toBC, BC.Value.WellFormed] using hm.root.layout.bcWf
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs he
    cases he
  · intro k P α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem cml_drop_memory {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Value} {ts : List BC.Value}
    {w : LLBC.Value} (hD : D.WellFormed)
    (hm : (Value.cyclicMutLoan vis ℓ α τ_f ts).MemoryWf D Δ)
    (hr : ToLLBC D Δ (.cyclicMutLoan vis ℓ α τ_f ts) w) :
    ToLLBC D Δ (.cyclicMutLoan vis ℓ none τ_f ts) w ∧
      (Value.cyclicMutLoan vis ℓ none τ_f ts).MemoryWf D Δ := by
  have hrel : ToLLBC D Δ (.cyclicMutLoan vis ℓ none τ_f ts) w := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ_w, rfl, hAnn⟩ := hr
    exact .cyclicMutLoan rfl hAnn rfl
  have hshape : (Value.cyclicMutLoan vis ℓ α τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ none τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Value.shape]
  refine ⟨hrel, ?_⟩
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs he; cases he) hshape hm hr hrel rfl
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true => simpa only [Value.toBC, BC.Value.WellFormed] using hm.root.layout.bcWf
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs he
    cases he
  · intro k P α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem mut_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ_p τ_c : BC.Value) :
    BC.Compat D ((BC.Value.mutBorrow α τ_p τ_c).subst Δ.layoutSubst)
      ((BC.Value.mutBorrow β τ_p τ_c).subst Δ.layoutSubst) := by
  simp only [BC.Value.subst]
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)

private theorem shr_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ : BC.Value) :
    BC.Compat D ((BC.Value.shrBorrow α τ).subst Δ.layoutSubst)
      ((BC.Value.shrBorrow β τ).subst Δ.layoutSubst) := by
  simp only [BC.Value.subst]
  exact .shrBorrow rfl rfl (.refl rfl)

theorem end_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {ts : List BC.Value} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hto : v_c.toBC = τ_c)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α'_l v_f else v_f) Ω') :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨π_b_l, wb, hπ_b, hb_l, hr_b⟩ := hb.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_b
  obtain ⟨w_c, rfl, hr_c⟩ := hr_b
  obtain ⟨π_l_l, wl, hπ_l, hl_l, hr_l⟩ := hl.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_l
  obtain ⟨τ_l, rfl, hAnn_l⟩ := hr_l
  have hmb := hm.read hb
  have hmc := hmb.read (.derefMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨τ_b, hLayout, hCompat⟩ :=
    OperandPreservation.LayoutTree.compatible hmb.layout (.mutBorrow rfl hr_c rfl)
  simp only [Value.toBC, hto] at hCompat
  have htype : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC, hto, BC.Value.WellFormed] using hmb.root.layout.bcWf
  have hmemB := Value.MemoryWf.deadMutBorrowNone htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p τ_c none) (.bot τ_b) :=
    .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hCompat.symm) rfl
  have hshapeB : (Value.mutBorrow ℓ α₀ α τ_p v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p τ_c none).toBC.shape := by
    simp [Value.toBC, hto, BC.Value.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α'_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Value.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL
  intro Λ₁ Λ₂ hd hB hL
  exact .mutBorrow hb_l hl_l hd hLayout hB hL

theorem end_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β α_l : Option Lifetime} {τ_p τ_c τ_f : BC.Value}
    {ts : List BC.Value} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p τ_c none) Ω₁)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α_l v_f else v_f) Ω') :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨π_b_l, wb, hπ_b, hb_l, hr_b⟩ := hb.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_b
  obtain ⟨τ_b, w_c, rfl, hAnn_b, hr_c⟩ := hr_b
  obtain ⟨π_l_l, wl, hπ_l, hl_l, hr_l⟩ := hl.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_l
  obtain ⟨τ_l, rfl, hAnn_l⟩ := hr_l
  have hmb := hm.read hb
  have hmc := hmb.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
  have htype : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC, BC.Value.WellFormed] using hmb.root.layout.bcWf
  have hmemB := Value.MemoryWf.deadMutBorrowNone htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p τ_c none) (.bot τ_b) :=
    .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn_b) rfl
  have hshapeB : (Value.cyclicMutBorrow ℓ β τ_p τ_c v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p τ_c none).toBC.shape := by
    simp [Value.toBC, BC.Value.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.cyclicMutLoan vis ℓ α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Value.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL
  intro Λ₁ Λ₂ hd hB hL
  exact .cyclicMutBorrow hb_l hl_l hd hB hL

theorem create_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π_b : Path} {Pi_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {ts : List BC.Value} {v_c v'_c : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p v_c))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: Pi_l)) (.mutLoan vis ℓ α₀ α_l τ_f ts))
    (hwc : Write v_c Pi_l (.cyclicMutLoan vis ℓ α'_l τ_f ts) v'_c)
    (hto : v'_c.toBC = τ_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ none τ_p τ_c v'_c) Ω') :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨root, hr₀, hr₁⟩ := hl.split
  have he := hr₀.det hb
  subst root
  have hri : Read v_c Pi_l (.mutLoan vis ℓ α₀ α_l τ_f ts) := hr₁.after_child rfl
  obtain ⟨π_b_l, wb, hπ_b, hb_l, hr_b⟩ := hb.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_b
  obtain ⟨w_c, rfl, hr_c⟩ := hr_b
  obtain ⟨Pi_l_l, wl, hPi_l, hl_l, hr_l⟩ := hri.toLLBC hr_c
  rw [ToLLBC.cases_iff] at hr_l
  obtain ⟨τ_l, rfl, hAnn_l⟩ := hr_l
  have hmc := (hm.read hb).read (.derefMutBorrow rfl rfl (.base rfl rfl))
  have hml := hmc.read hri
  have hmemLoan := cml_from_ml_memory (β := α'_l) hm.declsWf hml (.mutLoan rfl hAnn_l rfl)
  have hloanShape : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ α'_l τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Value.shape]
  have hloanCompat := BC.Compat.ofShape hml.root.layout.bcWf hmemLoan.root.layout.bcWf hloanShape
  have hmc' := Value.MemoryWf.write hm.declsWf hwc hri hmc hmemLoan hloanCompat
  have hcurrent := OperandPreservation.write_toBC_compat hwc hri hmc.layout hloanCompat
  have hheader : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p v_c).toBC
      (Value.cyclicMutBorrow ℓ none τ_p τ_c v'_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) (by simpa only [hto] using hcurrent)
  have hnewType := (BC.Compat.wellFormed_iff hm.declsWf hheader).mp (hm.read hb).root.layout.bcWf
  have hnewHeader : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hnewType
  have hnewMemory := Value.MemoryWf.cyclicMutBorrow (ℓ := ℓ) hnewHeader hmc'
  have hrelLoan : ToLLBC D Δ (.cyclicMutLoan vis ℓ α'_l τ_f ts) (.cyclicMutLoan ℓ τ_l) :=
    .cyclicMutLoan rfl hAnn_l rfl
  obtain ⟨Pi'_l_l, w'_c, hPi', hwc_l, hr'_c⟩ := hwc.toLLBC hr_c hrelLoan
  have hPiEq := Option.some.inj (hPi'.symm.trans hPi_l)
  subst Pi'_l_l
  obtain ⟨τ_b, hLayout, hCompat⟩ :=
    OperandPreservation.LayoutTree.compatible (hm.read hb).layout (.mutBorrow rfl hr_c rfl)
  have hσ := Call.compat_subst (σ := Δ.layoutSubst) hm.declsWf
    (hm.read hb).root.layout.bcWf.arityOk hheader
  have hrelNew : ToLLBC D Δ (.cyclicMutBorrow ℓ none τ_p τ_c v'_c)
      (.cyclicMutBorrow ℓ τ_b w'_c) := by
    refine .cyclicMutBorrow rfl ?_ hr'_c rfl
    simpa only [Value.toBC] using (hCompat.trans hσ).symm
  obtain ⟨π'_b_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hrelNew
  have hπEq := Option.some.inj (hπ'.symm.trans hπ_b)
  subst π'_b_l
  exact ⟨Ω'_l, .mutBorrowCyclic hb_l hl_l hwc_l hLayout hw_l,
    hEnv', hm.write hb hw hnewMemory hheader⟩

theorem directEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : DirectReorgEnd D Δ Γ Ω Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  cases he with
  | deadMutBorrow hr hw =>
      rename_i π α τ_p τ_c ov
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadMutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl))
      intro w hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at hv
          obtain ⟨τ_w, rfl, hAnn⟩ := hv
          exact .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hAnn) rfl
      | some v =>
          rw [ToLLBC.cases_iff] at hv
          exact .deadMutBorrowSome rfl hv
  | deadShrBorrow hr hw =>
      rename_i π α τ ov
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadShrBorrow rfl rfl (.deadLe .empty) (.refl rfl))
      intro w hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at hv
          obtain ⟨τ_w, rfl, hAnn⟩ := hv
          exact .deadShrBorrowNone rfl ((shr_lifetime_compat D Δ none α τ).trans hAnn) rfl
      | some v =>
          rw [ToLLBC.cases_iff] at hv
          exact .deadShrBorrowSome rfl hv
  | shrBorrowKeep hr hd hl hw =>
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrBorrow rfl rfl (.deadLe .empty) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      exact .shrBorrow rfl hAnn rfl
  | shrBorrowKill hr hd hw =>
      rename_i π ℓ P α₀ τ₀ α τ
      have hmem := hm.read hr
      have ha := hmem.root.annotations
      simp only [Value.AnnotationsWf] at ha
      have hshape : (Value.shrBorrow ℓ P α₀ τ₀ α τ).toBC.shape =
          (Value.deadShrBorrow none τ none).toBC.shape := by simp [Value.toBC, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      have hrel : ToLLBC D Δ (.deadShrBorrow none τ none) (.bot (.shrBorrow LLBC.erasedLifetime τ_w)) := by
        refine .deadShrBorrowNone rfl ?_ rfl
        simp only [BC.Value.subst]
        exact .shrBorrow rfl rfl hAnn
      refine ⟨.bot (.shrBorrow LLBC.erasedLifetime τ_w), hrel, ?_,
        Value.MemoryWf.deadShrBorrowNone ha.2⟩
      refine ⟨by simp [LLBC.Value.layout], ?_⟩
      intro C hc
      exact .shrBorrow (C.read _) (C.write _ _)
  | shrLoan hr hd hw =>
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrLoan rfl rfl (.deadLe hd) (fun _ => Or.inl .empty) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .shrLoan rfl hv rfl
  | mutBorrowKeep hr hd hl hw =>
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.mutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .mutBorrow rfl hv rfl
  | mutBorrowKill hb hl hd hdead hlife hwb hsrc houter hs hwl =>
      exact end_mutBorrow hm hEnv hb hl hd rfl hwb hs hwl
  | mutBorrowCyclic hb hl hdead hlife hwc hw =>
      exact create_cyclicMutBorrow hm hEnv hb hl hwc rfl hw
  | cyclicMutBorrow hb hl hd hwb hsrc houter hs hwl =>
      exact end_cyclicMutBorrow hm hEnv hb hl hd hwb hs hwl
  | cyclicMutBorrowKeep hr hw =>
      rename_i π ℓ β τ_p τ_c v_c
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.cyclicMutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, wi, rfl, hAnn, hi⟩ := hv
      exact .cyclicMutBorrow rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn) hi rfl
  | cyclicMutLoan hr hd hw =>
      rename_i π vis ℓ α τ_f ts
      have hshape : (Value.cyclicMutLoan vis ℓ α τ_f ts).toBC.shape =
          (Value.cyclicMutLoan vis ℓ none τ_f ts).toBC.shape := by
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw hshape
      intro w hv
      obtain ⟨hv', hm'⟩ := cml_drop_memory hm.declsWf (hm.read hr) hv
      exact ⟨w, hv', ValueChange.refl D Ω.loanSet w, hm'⟩
  | virtualMutLoan hr hd hlife hsrc houter hs hw =>
      rename_i π_l π_src α₀ α α' v v_f v_src τ_f ts Α_l P_src
      have hmc := (hm.read hr).read (.virtualMutLoan rfl rfl (.base rfl rfl))
      have hto := sequence_toBC hs
      have hshape : (Value.virtualMutLoan α₀ α v τ_f ts).toBC.shape =
          (Value.fakeMutLoan α' v_f).toBC.shape := by
        simp [Value.toBC, hto, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨w', hv', hc, hm'⟩ := subtyped_sequence_value hm.declsWf hs hmc hv
      exact ⟨w', .fakeMutLoan rfl hv', hc, hm'.fakeMutLoan⟩
  | fakeMutLoan hr hd hw =>
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.fakeMutLoan rfl rfl (.deadLe hd) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      exact .fakeMutLoan rfl hv

theorem reorgEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : ReorgEnd D Δ Γ Ω Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  induction he generalizing Ω_l with
  | refl => exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | tail hprefix hlast ih =>
      obtain ⟨Λ₁, h₁, hr₁, hm₁⟩ := ih hEnv
      obtain ⟨Λ₂, h₂, hr₂, hm₂⟩ := directEnd_transfer hlast hm₁ hr₁
      exact ⟨Λ₂, h₁.trans h₂, hr₂, hm₂⟩

theorem direct_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  cases he with
  | subtype hΓ hs hvalid => exact envSubtype_transfer hm hs hEnv
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ =>
      rename_i σ α β
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv.substLifetimes hm σ, hm.substLifetimes σ⟩
  | substLifetimes hinj hfixed hΓ hΩ =>
      rename_i σ
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv.substLifetimes hm σ, hm.substLifetimes σ⟩
  | endLifetimes hgroup hendable hΓ hcleanup hno hclosed hmetadata =>
      obtain ⟨Λ, htarget, hrel, hmem⟩ := reorgEnd_transfer hcleanup hm hEnv
      have ha : Env.AnnotationsWf D Δ.toBC _ := fun hr => (hmem.atRead hr).annotations
      exact ⟨Λ, htarget, Env.EndLifetimes.toLLBC hmem.declsWf ha hmetadata hrel,
        Env.EndLifetimes.memory hmetadata hmem hno⟩

theorem reorg_steps_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {s t : BC.LftCtx × Env}
    (he : Relation.ReflTransGen (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t) :
    ∀ {Ω_l : LLBC.Env}, ReorgMemory D Δ s.2 → EnvToLLBC D Δ s.2 Ω_l →
      ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ t.2 Ω'_l ∧ ReorgMemory D Δ t.2 := by
  induction he with
  | refl => intro Ω_l hm hEnv; exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | tail hprefix hlast ih =>
      intro Ω_l hm hEnv
      obtain ⟨Λ₁, h₁, hr₁, hm₁⟩ := ih hm hEnv
      obtain ⟨Λ₂, h₂, hr₂, hm₂⟩ := direct_transfer hlast hm₁ hr₁
      exact ⟨Λ₂, h₁.trans h₂, hr₂, hm₂⟩

end BorrowCheck.LLBCA.ReorganizationSimulation

namespace BorrowCheck.LLBCA

/-- Full source reorganization transfers from any initially related target environment. -/
theorem Reorg.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : Reorg D Δ Γ Ω_r Γ' Ω'_r) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  obtain ⟨Ω'_l, ht, hr, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer he (ReorgMemory.of_simInv hinv) hEnv
  exact ⟨Ω'_l, ht, hr⟩

end BorrowCheck.LLBCA

end
