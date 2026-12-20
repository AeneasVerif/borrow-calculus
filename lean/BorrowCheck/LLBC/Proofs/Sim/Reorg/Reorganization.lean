module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Paths
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Subtyping
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.SelfRefReorg
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.Cleanup
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.BC.Proofs.Basic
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
      | resBorrow | cyclicResBorrow | fnPtr => simp [targetRead] at h
      | resLoan ℓ v τ =>
          cases e with
          | loan => exact .resLoan rfl rfl (ih (by simpa only [targetRead] using h))
          | deref | cycle | field => simp [targetRead] at h
      | cyclicResLoan ℓ τ v =>
          cases e with
          | loan => exact .cyclicResLoan rfl rfl (ih (by simpa only [targetRead] using h))
          | deref | cycle | field => simp [targetRead] at h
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
      | shrBorrow ℓ τ => simp [targetRead] at h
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
  | shrLoan hv hp hout hw ih | resLoan hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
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
    {τ : BC.Ty} {Λ : Finset LoanId} (hr : LLBC.EnvRead Ω π v)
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
    (hcl : v.toBC.Closed) (hcl' : v'.toBC.Closed)
    (hshape : v.toBC.shape = v'.toBC.shape)
    (hvalue : ∀ {w}, ToLLBC D Δ v w → SubtypeResult D Δ Ω.loanSet v' w)
    (hΔc : Δ.TypesClosed := by types_closed) :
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
  have hcomp := BC.Compat.ofShapeRec (hm.read hr).root.layout.bcWf.toL hm'.root.layout.bcWf.toL
    hcl hcl' hshape
  exact ⟨C.plug w', heval, hfinal, hm.write hr hw hm' hcomp⟩

theorem retag_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω' : Env} {Ω_l : LLBC.Env}
    {π : Path} {v v' : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v' Ω')
    (hs : Subtype D Δ Γ Α Λ v v')
    (hkeep : ∀ {w}, ToLLBC D Δ v w → ToLLBC D Δ v' w)
    (hweak : v.WeakWellFormed D Δ := by assumption)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  apply value_write_transfer hm hEnv hr hw hweak.toBC_closed
    (hs.weak_compat hm.declsWf hweak).1.toBC_closed (hs.toBC_shape hm.declsWf hweak)
  intro w hv
  obtain ⟨w', hv', hc, hm'⟩ := subtype_value hs hm.declsWf (by types_closed) (hm.read hr) hv hweak
  exact ⟨w, hkeep hv, ValueChange.refl D Ω.loanSet w, hm'⟩

private theorem sequence_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Ty} {ts : List BC.Ty}
    (h : subtypedValSequence D Δ Γ Α Λ v (τ :: ts) v') :
    v'.toBC = latestFuture τ ts := by
  induction ts generalizing Λ v τ with
  | nil =>
      obtain ⟨vi, hs, ht, -, he⟩ := h
      change vi = v' at he
      subst vi
      exact ht
  | cons τ' ts ih =>
      obtain ⟨vi, hs, ht, -, hrest⟩ := h
      exact ih hrest

theorem giveback_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {π_b_l π_l_l : LLBC.Path}
    {v_b v'_b v_l v_c v_f : Value} {w_b w_l w_c : LLBC.Value}
    {τ_b τ_f : BC.Ty} {ts : List BC.Ty} {Α : BC.LftSet}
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
      LLBC.Reorg D Ω_l Λ₂)
    (hpre : Ω.WeakWellFormed D Δ Γ₀) (hpost : Ω'.WeakWellFormed D Δ Γ₁)
    (hweak : v_c.WeakWellFormed D Δ := by assumption)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  have hdt := hb.toLLBC_disjoint hl hπ_b hπ_l hd
  obtain ⟨π'_b_l, Λ₁, hπ'_b, hwb_l, hEnv₁⟩ := hwb.toLLBC hEnv hrb
  have hpb := Option.some.inj (hπ'_b.symm.trans hπ_b)
  subst π'_b_l
  have hcomp_b := BC.Compat.ofShapeRec (hm.read hb).root.layout.bcWf.toL hmb.root.layout.bcWf.toL
    (hpre.read hb).toBC_closed
    (hpost.read ((hwl.read_disjoint ⟨hd.2, hd.1⟩).mpr hwb.readback)).toBC_closed hshape_b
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
  obtain ⟨w_f, hrf, hchange, hmf⟩ := subtyped_sequence_value hm.declsWf hs hmc hrc hweak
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
  have hcomp_l := BC.Compat.ofShape (hm₁.read hl₁).root.layout.bcWf hmemReturn.root.layout.bcWf
    hshape_l
  exact ⟨C.plug w_f, hfinalReorg, hEnvFinal, hm₁.write hl₁ hwl hmemReturn hcomp_l⟩

private theorem cml_from_ml_memory {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {β : Option Lifetime}
    {τ_f τ_w : BC.Ty} {ts : List BC.Ty}
    (hD : D.WellFormed) (hm : (Value.mutLoan vis ℓ α₀ α τ_f ts).MemoryWf D Δ)
    (hr : ToLLBC D Δ (.mutLoan vis ℓ α₀ α τ_f ts) (.mutLoan ℓ τ_w))
    (hΔc : Δ.TypesClosed := by types_closed) :
    (Value.cyclicMutLoan vis ℓ Α_c β τ_f ts).MemoryWf D Δ := by
  have hshape : (Value.mutLoan vis ℓ α₀ α τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c β τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  have hr' : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c β τ_f ts) (.cyclicMutLoan ℓ τ_w) := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ, he, hc⟩ := hr
    cases he
    exact .cyclicMutLoan rfl hc rfl
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs _ _ _ he; cases he) hshape hm hr hr'
    (by simp [LLBC.Value.layout])
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true =>
        have h := hm.root.layout.bcWf
        simp only [Value.toBC] at h ⊢
        exact BC.Ty.WellFormed.mutLoan_iff.mpr
          ⟨(BC.Ty.WellFormed.mutLoan_iff.mp h).1, by
            cases β with
            | none => trivial
            | some b => trivial⟩
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs _ _ _ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem cml_drop_memory {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Ty} {ts : List BC.Ty}
    {w : LLBC.Value} (hD : D.WellFormed)
    (hm : (Value.cyclicMutLoan vis ℓ Α_c α τ_f ts).MemoryWf D Δ)
    (hr : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c α τ_f ts) w)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c none τ_f ts) w ∧
      (Value.cyclicMutLoan vis ℓ Α_c none τ_f ts).MemoryWf D Δ := by
  have hrel : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c none τ_f ts) w := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ_w, rfl, hAnn⟩ := hr
    exact .cyclicMutLoan rfl hAnn rfl
  have hshape : (Value.cyclicMutLoan vis ℓ Α_c α τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c none τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  refine ⟨hrel, ?_⟩
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs _ _ _ he; cases he) hshape hm hr hrel rfl
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true =>
        have h := hm.root.layout.bcWf
        simp only [Value.toBC] at h ⊢
        exact BC.Ty.WellFormed.mutLoan_iff.mpr
          ⟨(BC.Ty.WellFormed.mutLoan_iff.mp h).1, by simp [BC.LftVar.ClosedIn]⟩
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs _ _ _ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem mut_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ_p τ_c : BC.Ty) :
    BC.Compat D ((BC.Ty.mutBorrow α τ_p τ_c).subst Δ.layoutSubst)
      ((BC.Ty.mutBorrow β τ_p τ_c).subst Δ.layoutSubst) := by
  simp only [BC.Ty.subst, layout_lftVar_subst, id]
  exact .mutBorrow rfl rfl (.refl) (.refl)

private theorem shr_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ : BC.Ty) :
    BC.Compat D ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst)
      ((BC.Ty.shrBorrow β τ).subst Δ.layoutSubst) := by
  simp only [BC.Ty.subst, layout_lftVar_subst, id]
  exact .shrBorrow rfl rfl (.refl)

private theorem mutBorrow_wf_relft {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {α β : Option BC.LftVar} {p c : BC.Ty}
    (h : (BC.Ty.mutBorrow α p c).WellFormed D δ) (hβ : BC.LftVar.ClosedIn [] β) :
    (BC.Ty.mutBorrow β p c).WellFormed D δ := by
  obtain ⟨h₁, h₂, h₃, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp h
  exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨h₁, h₂, h₃, hβ⟩

theorem end_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {ts : List BC.Ty} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hto : v_c.toBC = τ_c)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hweak : v_c.WeakWellFormed D Δ)
    (hpre : Ω.WeakWellFormed D Δ Γ₀) (hpost : Ω'.WeakWellFormed D Δ Γ₁) :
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
    OperandPreservation.LayoutTree.compatible hm.declsWf hmb.layout (.mutBorrow rfl hr_c rfl)
  simp only [Value.toBC, hto] at hCompat
  have htype : (BC.Ty.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC :=
    mutBorrow_wf_relft (by simpa only [Value.toBC, hto] using hmb.root.layout.bcWf)
      (by simp [BC.LftVar.ClosedIn])
  have hmemB := Value.MemoryWf.deadMutBorrow (α := none) (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) (.bot τ_b) :=
    .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hCompat.symm) rfl
  have hshapeB : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC.shape := by
    simp [Value.toBC, hto, BC.Ty.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α'_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Ty.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL ?_ hpre hpost
  intro Λ₁ Λ₂ hd hB hL
  exact .mutBorrow hb_l hl_l hd hLayout hB hL

theorem end_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β α_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {ts : List BC.Ty} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α_l v_f else v_f) Ω')
    (hweak : v_c.WeakWellFormed D Δ)
    (hpre : Ω.WeakWellFormed D Δ Γ₀) (hpost : Ω'.WeakWellFormed D Δ Γ₁) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨π_b_l, wb, hπ_b, hb_l, hr_b⟩ := hb.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_b
  obtain ⟨τ_b, w_c, rfl, hAnn_b, hr_c⟩ := hr_b
  obtain ⟨π_l_l, wl, hπ_l, hl_l, hr_l⟩ := hl.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_l
  obtain ⟨τ_l, rfl, hAnn_l⟩ := hr_l
  have hmb := hm.read hb
  have hmc := hmb.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
  have htype : (BC.Ty.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC :=
    mutBorrow_wf_relft (by simpa only [Value.toBC] using hmb.root.layout.bcWf)
      (by simp [BC.LftVar.ClosedIn])
  have hmemB := Value.MemoryWf.deadMutBorrow (α := none) (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) (.bot τ_b) :=
    .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn_b) rfl
  have hshapeB : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC.shape := by
    simp [Value.toBC, BC.Ty.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Ty.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL ?_ hpre hpost
  intro Λ₁ Λ₂ hd hB hL
  exact .cyclicMutBorrowEnd hb_l hl_l hd hB hL

theorem create_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π_b : Path} {Pi_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {ts : List BC.Ty} {v_c v'_c : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: Pi_l)) (.mutLoan vis ℓ α₀ α_l τ_f ts))
    (hwc : Write v_c Pi_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts) v'_c)
    (hto : v'_c.toBC = τ_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω')
    (hΔc : Δ.TypesClosed := by types_closed) :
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
  have hmemLoan := cml_from_ml_memory (Α_c := Α_c) (β := α'_l) hm.declsWf hml (.mutLoan rfl hAnn_l rfl)
  have hloanShape : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  have hloanCompat := BC.Compat.ofShape hml.root.layout.bcWf hmemLoan.root.layout.bcWf hloanShape
  have hmc' := Value.MemoryWf.write hm.declsWf hwc hri hmc hmemLoan hloanCompat
  have hcurrent := OperandPreservation.write_toBC_compat hwc hri hmc.layout hloanCompat
  have hheader : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl) (by simpa only [hto] using hcurrent)
  have hnewType := hheader.wf_fwd hm.declsWf (hm.read hb).root.layout.bcWf
  have hnewHeader : (BC.Ty.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC, Option.bind_eq_bind, Option.bind_none] using hnewType
  have hnewMemory := Value.MemoryWf.cyclicMutBorrow (β := none) (ℓ := ℓ) (Α_c := Α_c) (τ_p_0 := τ_p_0)
    (τ_c_0 := τ_c_0) hnewHeader hmc'
  have hrelLoan : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts) (.cyclicMutLoan ℓ τ_l) :=
    .cyclicMutLoan rfl hAnn_l rfl
  obtain ⟨Pi'_l_l, w'_c, hPi', hwc_l, hr'_c⟩ := hwc.toLLBC hr_c hrelLoan
  have hPiEq := Option.some.inj (hPi'.symm.trans hPi_l)
  subst Pi'_l_l
  obtain ⟨τ_b, hLayout, hCompat⟩ :=
    OperandPreservation.LayoutTree.compatible hm.declsWf (hm.read hb).layout (.mutBorrow rfl hr_c rfl)
  have hσ := Call.compat_layout (Δ := Δ) hm.declsWf
    (hm.read hb).root.layout.bcWf.toL.arityOk hheader
  have hrelNew : ToLLBC D Δ (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)
      (.cyclicMutBorrow ℓ τ_b w'_c) := by
    refine .cyclicMutBorrow rfl ?_ hr'_c rfl
    simpa only [Value.toBC] using (hCompat.trans hσ).symm
  obtain ⟨π'_b_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hrelNew
  have hπEq := Option.some.inj (hπ'.symm.trans hπ_b)
  subst π'_b_l
  exact ⟨Ω'_l, .mutBorrowCyclic hb_l hl_l hwc_l hLayout hw_l,
    hEnv', hm.write hb hw hnewMemory hheader⟩

/-- The LLBC image of `ReorgEnd-PinnedMutableBorrow-Kill`: a pinned borrow converts to the same
    LLBC mutable borrow as an ordinary one, so `end_mutBorrow` applies with the pinned header. -/
theorem end_pinnedMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β_c : Option Lifetime} {α'_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {ts : List BC.Ty} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁)
    (hs : subtypedValSequence D Δ Γ Α Ω.loanSet v_c (τ_f :: ts) v_f)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α'_l v_f else v_f) Ω')
    (hweak : v_c.WeakWellFormed D Δ)
    (hpre : Ω.WeakWellFormed D Δ Γ₀) (hpost : Ω'.WeakWellFormed D Δ Γ₁) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  obtain ⟨π_b_l, wb, hπ_b, hb_l, hr_b⟩ := hb.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_b
  obtain ⟨w_c, rfl, hr_c⟩ := hr_b
  obtain ⟨π_l_l, wl, hπ_l, hl_l, hr_l⟩ := hl.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hr_l
  obtain ⟨τ_l, rfl, hAnn_l⟩ := hr_l
  have hmb := hm.read hb
  have hmc := hmb.read (.pinnedMutBorrow rfl rfl (.base rfl rfl))
  obtain ⟨τ_b, hLayout, hCompat⟩ :=
    OperandPreservation.LayoutTree.compatible hm.declsWf hmb.layout
      (.pinnedMutBorrow rfl hr_c rfl)
  simp only [Value.toBC] at hCompat
  have htype : (BC.Ty.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    have h := BC.Ty.WellFormed.mutBorrow_iff.mp
      (by simpa only [Value.toBC] using hmb.root.layout.bcWf :
        (BC.Ty.mutBorrow β_c τ_p τ_c).WellFormed D Δ.toBC)
    exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  have hmemB := Value.MemoryWf.deadMutBorrow (α := none) (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) (.bot τ_b) :=
    .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none β_c τ_p τ_c).trans hCompat.symm) rfl
  have hshapeB : (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC.shape := by
    simp [Value.toBC, BC.Ty.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α'_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Ty.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL ?_ hpre hpost
  intro Λ₁ Λ₂ hd hB hL
  exact .mutBorrow hb_l hl_l hd hLayout hB hL

/-- The LLBC image of `ReorgEnd-PinnedMutableBorrow-Cyclic`: LLBC's `Reorg-MutableBorrow-Cyclic`
    on the mutable borrow the pinned one converts to. -/
theorem create_cyclicPinnedMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π_b : Path} {Pi_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {β_c : Option Lifetime} {α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty} {ts : List BC.Ty} {v_c v'_c : Value}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: Pi_l)) (.mutLoan vis ℓ α₀ α_l τ_f ts))
    (hwc : Write v_c Pi_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω')
    (hΔc : Δ.TypesClosed := by types_closed) :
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
  have hmc := (hm.read hb).read (.pinnedMutBorrow rfl rfl (.base rfl rfl))
  have hml := hmc.read hri
  have hmemLoan := cml_from_ml_memory (Α_c := Α_c) (β := α'_l) hm.declsWf hml (.mutLoan rfl hAnn_l rfl)
  have hloanShape : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Ty.shape]
  have hloanCompat := BC.Compat.ofShape hml.root.layout.bcWf hmemLoan.root.layout.bcWf hloanShape
  have hmc' := Value.MemoryWf.write hm.declsWf hwc hri hmc hmemLoan hloanCompat
  have hheader : BC.Compat D (Value.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
  have hnewHeader : (BC.Ty.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
    have h := BC.Ty.WellFormed.mutBorrow_iff.mp
      (by simpa only [Value.toBC] using (hm.read hb).root.layout.bcWf :
        (BC.Ty.mutBorrow β_c τ_p τ_c).WellFormed D Δ.toBC)
    exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨h.1, h.2.1, h.2.2.1, trivial⟩
  have hnewMemory := Value.MemoryWf.cyclicMutBorrow (β := none) (ℓ := ℓ) (Α_c := Α_c)
    (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) hnewHeader hmc'
  have hrelLoan : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c α'_l τ_f ts) (.cyclicMutLoan ℓ τ_l) :=
    .cyclicMutLoan rfl hAnn_l rfl
  obtain ⟨Pi'_l_l, w'_c, hPi', hwc_l, hr'_c⟩ := hwc.toLLBC hr_c hrelLoan
  have hPiEq := Option.some.inj (hPi'.symm.trans hPi_l)
  subst Pi'_l_l
  obtain ⟨τ_b, hLayout, hCompat⟩ :=
    OperandPreservation.LayoutTree.compatible hm.declsWf (hm.read hb).layout
      (.pinnedMutBorrow rfl hr_c rfl)
  have hrelNew : ToLLBC D Δ (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)
      (.cyclicMutBorrow ℓ τ_b w'_c) := by
    refine .cyclicMutBorrow rfl ?_ hr'_c rfl
    simp only [Value.toBC] at hCompat
    simpa only [Value.toBC, Option.bind_eq_bind, Option.bind_none] using
      (mut_lifetime_compat D Δ none β_c τ_p τ_c).trans hCompat.symm
  obtain ⟨π'_b_l, Ω'_l, hπ', hw_l, hEnv'⟩ := hw.toLLBC hEnv hrelNew
  have hπEq := Option.some.inj (hπ'.symm.trans hπ_b)
  subst π'_b_l
  exact ⟨Ω'_l, .mutBorrowCyclic hb_l hl_l hwc_l hLayout hw_l,
    hEnv', hm.write hb hw hnewMemory hheader⟩

private theorem reserved_disjoint_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_l π_b : Path} {π_l_l π_b_l : LLBC.Path}
    {vl vb newLoan newBorrow current returned : Value} {wc wl wb : LLBC.Value}
    {ℓ : LoanId} {τ_l : BC.Ty} {p : BC.Ty} {ts : List BC.Ty}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hl : EnvRead Ω π_l vl) (hb : EnvRead Ω π_b vb) (hd : π_l.Disjoint π_b)
    (hll : LLBC.EnvRead Ω_l π_l_l wl) (hbl : LLBC.EnvRead Ω_l π_b_l wb)
    (hπl : Ω.pathToLLBC π_l = some π_l_l) (hπb : Ω.pathToLLBC π_b = some π_b_l)
    (hmc : current.MemoryWf D Δ) (hwc : current.WeakWellFormed D Δ)
    (hrc : ToLLBC D Δ current wc)
    {Αs : BC.LftSet}
    (hseq : subtypedValSequence D Δ Γ Αs Ω.loanSet current (p :: ts) returned)
    (hwl : EnvWrite Ω π_l newLoan Ω₁) (hwb : EnvWrite Ω₁ π_b newBorrow Ω')
    (hrl : ToLLBC D Δ newLoan (.mutLoan ℓ τ_l))
    (hrb : ∀ {wr}, ToLLBC D Δ returned wr → ToLLBC D Δ newBorrow (.mutBorrow ℓ wr))
    (hown : ℓ ∈ Ω.loanSet)
    (hnative : ∀ {Λ₁ Λ₂}, LLBC.EnvWrite Ω_l π_l_l (.mutLoan ℓ τ_l) Λ₁ →
      LLBC.EnvWrite Λ₁ π_b_l (.mutBorrow ℓ wc) Λ₂ → LLBC.Reorg D Ω_l Λ₂)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l := by
  obtain ⟨wr, hrr, hchange, hmret⟩ := subtyped_sequence_value hm.declsWf hseq hmc hrc hwc
  obtain ⟨π_l', Λ₁, hπ_l', hw_l, hEnv₁⟩ := hwl.toLLBC hEnv hrl
  have heπ := Option.some.inj (hπ_l'.symm.trans hπl)
  subst π_l'
  have hdt := hl.toLLBC_disjoint hb hπl hπb hd
  have hborrow₁ := target_env_read_frame hw_l hbl hdt
  obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hborrow₁
  have hwbCurrent : LLBC.EnvWrite Λ₁ π_b_l (.mutBorrow ℓ wc) (C.plug (.mutBorrow ℓ wc)) := by
    simpa only [hC, hpath] using C.write wb (.mutBorrow ℓ wc)
  have hstep := hnative hw_l hwbCurrent
  have hcover : Covers Ω.loanSet Λ₁ := by
    obtain ⟨L, hL, hpathL⟩ := EnvContext.of_read hll
    have hwL : LLBC.EnvWrite Ω_l π_l_l (.mutLoan ℓ τ_l) (L.plug (.mutLoan ℓ τ_l)) := by
      simpa only [hL, hpathL] using L.write wl (.mutLoan ℓ τ_l)
    have heL := target_env_write_det hw_l hwL
    intro k hk
    rw [heL] at hk
    rcases (L.mem_loans (.mutLoan ℓ τ_l) k).mp hk with hcontext | hu
    · apply covers_related hEnv k
      rw [← hL]
      exact (L.mem_loans wl k).mpr (.inl hcontext)
    · have he : k = ℓ := by simpa only [LLBC.Value.loans, List.mem_singleton] using hu
      exact he ▸ hown
  have hallowed : C.Allowed Ω.loanSet := by
    apply EnvContext.allowed_of_cover (w := wb)
    simpa only [hC] using hcover
  have hsubBorrow : ValueChange D Ω.loanSet (.mutBorrow ℓ wc) (.mutBorrow ℓ wr) :=
    hchange.under (.mutBorrow ℓ .hole) (by simp [ValueContext.loans, hown])
  have hlast := hsubBorrow.contextual C hallowed
  have hπb₁ := (hwl.pathToLLBC_frame hd).trans hπb
  obtain ⟨π_b', Ω'_l, hπ_b', hwrite, hEnv'⟩ := hwb.toLLBC hEnv₁ (hrb hrr)
  have heπ := Option.some.inj (hπ_b'.symm.trans hπb₁)
  subst π_b'
  have hwCtx : LLBC.EnvWrite Λ₁ π_b_l (.mutBorrow ℓ wr) (C.plug (.mutBorrow ℓ wr)) := by
    simpa only [hC, hpath] using C.write wb (.mutBorrow ℓ wr)
  have he := target_env_write_det hwrite hwCtx
  subst Ω'_l
  exact ⟨_, hstep.trans hlast, hEnv'⟩

private theorem write_erase_identity {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π : Path} {v v' : Value}
    (hEnv : EnvToLLBC D Δ Ω Ω_l) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π v' Ω')
    (hkeep : ∀ {w}, ToLLBC D Δ v w → ToLLBC D Δ v' w) :
    EnvToLLBC D Δ Ω' Ω_l := by
  obtain ⟨π_l, w, hπ, hread, hrel⟩ := hr.toLLBC hEnv
  obtain ⟨π_l', Ω_l', hπ', hwrite, hEnv'⟩ := hw.toLLBC hEnv (hkeep hrel)
  have heπ := Option.some.inj (hπ'.symm.trans hπ)
  subst π_l'
  have he := target_env_write_same hread hwrite
  subst Ω_l'
  exact hEnv'

/-- Enlarging cyclic sets is invisible in LLBC: the stored sets are erased. -/
theorem enlarge_erase_identity {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : EnlargeCyclicSets Γ Ω Ω')
    (hEnv : EnvToLLBC D Δ Ω Ω_l) : EnvToLLBC D Δ Ω' Ω_l := by
  refine EnlargeCyclicSets.preserve (P := fun Ω => EnvToLLBC D Δ Ω Ω_l) ?_ he hEnv
  intro Ω Ω' hd hEnv
  cases hd with
  | mutable hb hl _ _ hwb hwl =>
      have h₁ := write_erase_identity hEnv hb hwb
        fun he => ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he)
      exact write_erase_identity h₁ (hwb.enlargeMut_loan_read hb hl) hwl
        fun he => ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he)
  | reserved hl hb _ _ hwl hwb =>
      have h₁ := write_erase_identity hEnv hl hwl
        fun he => ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he)
      exact write_erase_identity h₁ (hwl.enlargeRes_borrow_read hl hb) hwb
        fun he => ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp he)

/-- Ending a shared borrow: `&α₀ τ` becomes the bottom of its layout, an LLBC
    Reorg-SharedBorrow step. -/
theorem shrBorrow_kill_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hweakEnv : Ω.WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω')
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  have htargetWeak := hw.weak_shrBorrow_kill hweakEnv hr
  have hmem := hm.read hr
  have ha := hmem.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hshape : (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC.shape =
      (Value.deadShrBorrow none τ₀ τ none).toBC.shape := by simp [Value.toBC, BC.Ty.shape]
  apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
    (htargetWeak.read hw.readback).toBC_closed hshape
  intro w hv
  rw [ToLLBC.cases_iff] at hv
  obtain ⟨τ_w, rfl, hAnn⟩ := hv
  have hrel : ToLLBC D Δ (.deadShrBorrow none τ₀ τ none) (.bot (.shrBorrow LLBC.erasedLifetime τ_w)) := by
    refine .deadShrBorrowNone rfl ?_ rfl
    simp only [BC.Ty.subst]
    exact .shrBorrow (α := none) (β := LLBC.erasedLifetime) rfl rfl hAnn
  refine ⟨.bot (.shrBorrow LLBC.erasedLifetime τ_w), hrel, ?_,
    Value.MemoryWf.deadShrBorrow ha.2⟩
  refine ⟨by simp [LLBC.Value.layout], ?_⟩
  intro C hc
  exact .shrBorrow (C.read _) (C.write _ _)

/-- Reorg-PinDeadMutableBorrow keeps the weak well-formedness: the pinned borrow keeps the
    loan, the promise and the content of the dead borrow it replaces. -/
theorem _root_.BorrowCheck.LLBCA.Env.WeakWellFormed.pinDeadMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hold := hs.read hr
  have hnew : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).WeakWellFormed D Δ :=
    ⟨BC.Compat.symm hold.1, BC.Compat.reflOld rfl, hold.2.1, hold.2.2.1, hold.2.1.toBCWF,
      hold.2.2.2.1, hold.2.2.2.2⟩
  have hc : BC.Compat D (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC
      (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC :=
    BC.Compat.reflOld (by simp [Value.toBC])
  have hchildren : ∀ e, (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e =
      (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).childAt e := by
    intro e
    cases e <;> rfl
  have hheads : WeakHeads.PinRel (WeakHeads.borrow (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
      (WeakHeads.borrow (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)) :=
    Or.inr ⟨ℓ, τ_p.shape, rfl, rfl⟩
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnew hr hc
  apply hs.heads_transport_pin hb
  · intro π' v hread
    obtain ⟨u, hu, hl, hm⟩ := (hw.reverse hr).read_heads_rel
      (R := fun a b => WeakHeads.PinRel b a) (fun b => Or.inl rfl) hs.declsWf hs.tyVarsWf hb
      hw.readback (BC.Compat.symm hc) (fun e => (hchildren e).symm) ⟨rfl, hheads⟩ hread
    exact ⟨u, hu, hl.symm, hm⟩
  · intro π' v hread
    exact hw.read_heads_rel (R := WeakHeads.PinRel) (fun b => Or.inl rfl) hs.declsWf
      hs.tyVarsWf hs.bindingsWf hr hc hchildren ⟨rfl, hheads⟩ hread

theorem directEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : DirectReorgEnd D Δ Γ Ω Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hweakEnv : Ω.WeakWellFormed D Δ Γ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  have htargetWeak := he.weak_preservation hweakEnv
  have htargetMemory := ReorgMemory.of_weak htargetWeak
  cases he with
  | resBorrowKeep hr hd hl hw =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_, htargetMemory⟩
      intro w he
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      exact .resBorrow rfl hAnn rfl
  | cyclicResBorrowKeep hr hd hl hw =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_, htargetMemory⟩
      intro w he
      obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp he
      exact .cyclicResBorrow rfl hAnn rfl
  | resLoanKeep hr hd hl hw =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_, htargetMemory⟩
      intro w he
      obtain ⟨τ, wc, rfl, hc, hAnn⟩ := ToLLBC.cases_iff.mp he
      exact .resLoan rfl hc hAnn rfl
  | activatedResBorrow hr hα hβ hw =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_, htargetMemory⟩
      intro w he
      exact .activatedResBorrow rfl (ToLLBC.cases_iff.mp he)
  | activatedResLoan hr hα hβ hw =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_, htargetMemory⟩
      intro w he
      exact .activatedResLoan rfl (ToLLBC.cases_iff.mp he)
  | resBorrowActivate hl hb hd hdisj hsrc houter hseq hbareEq hbEq hβEq hVisEq hlEq hfutureEq
      hwEq hwl hwb =>
      rename_i π_l π_b π_src res res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l p_l f_l p_b f_b_0 f_b
        ts_l ts_b current returned bare vb loan viewed wrapped v_src Ω₁ P_src Α_b
      subst hbareEq; subst hbEq; subst hβEq; subst hVisEq; subst hlEq; subst hfutureEq; subst hwEq
      obtain ⟨π_l_l, wl, hπl, hll, hrl⟩ := hl.toLLBC hEnv
      obtain ⟨τ_l, wc, rfl, hrc, hAnnL⟩ := ToLLBC.cases_iff.mp hrl
      obtain ⟨π_b_l, wb, hπb, hbl, hrb⟩ := hb.toLLBC hEnv
      obtain ⟨τ_b, rfl, hAnnB⟩ := ToLLBC.cases_iff.mp hrb
      have hnewLoan : ToLLBC D Δ
          (if res then .activatedResLoan α_l p_l current.toBC β_l (latestFuture f_l ts_l)
            (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) else .activationMutLoan vis ℓ β₀ β_l f_l ts_l)
          (.mutLoan ℓ τ_l) := by
        have hview : ToLLBC D Δ (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) (.mutLoan ℓ τ_l) :=
          (ToLLBC.mutLoan rfl hAnnL rfl).reservedFutureView
        cases res with
        | false => exact hview
        | true => exact .activatedResLoan rfl hview
      have hown := hl.loanSet_subset (Value.loanId_mem_loanSet rfl)
      obtain ⟨Ω'_l, ht, hrel⟩ := reserved_disjoint_transfer hm hEnv hl hb hdisj hll hbl hπl hπb
        ((hm.read hl).read (.resLoan rfl rfl (.base rfl rfl))) (hweakEnv.read hl).1 hrc
        hseq hwl hwb hnewLoan (fun h => by
          cases res_b with
          | false => exact .mutBorrow rfl h rfl
          | true => exact .activatedResBorrow rfl (.mutBorrow rfl h rfl)) hown
        (fun hwl hwb => .resBorrow hll hbl (hl.toLLBC_disjoint hb hπl hπb hdisj) hwl hwb)
      exact ⟨Ω'_l, ht, hrel, htargetMemory⟩
  | cyclicResBorrow hl hb hdisj hsrc houter hseq hwl hwb =>
      rename_i π_l π_b π_src vis ℓ Α_c β₀ β β_b f b₀ b p ts ps current returned v_src Ω₁ P_src
        Α_b
      obtain ⟨π_l_l, wl, hπl, hll, hrl⟩ := hl.toLLBC hEnv
      obtain ⟨τ_l, wc, rfl, hrc, hAnnL⟩ := ToLLBC.cases_iff.mp hrl
      obtain ⟨π_b_l, wb, hπb, hbl, hrb⟩ := hb.toLLBC hEnv
      obtain ⟨τ_b, rfl, hAnnB⟩ := ToLLBC.cases_iff.mp hrb
      have hown := hl.loanSet_subset (Value.loanId_mem_loanSet rfl)
      obtain ⟨Ω'_l, ht, hrel⟩ := reserved_disjoint_transfer hm hEnv hl hb hdisj hll hbl hπl hπb
        ((hm.read hl).read (.cyclicResLoan rfl rfl (.base rfl rfl))) (hweakEnv.read hl).1 hrc
        hseq hwl hwb (.mutLoan rfl hAnnL rfl) (fun h => .mutBorrow rfl h rfl) hown
        (fun hwl hwb => .cyclicResBorrowBreakCycle hll hbl (hl.toLLBC_disjoint hb hπl hπb hdisj) hwl hwb)
      exact ⟨Ω'_l, ht, hrel, htargetMemory⟩
  | resBorrowCyclic hl hb hd hbareEq hbEq hcut hβEq hVisEq hlEq hfutureEq hwEq hwrite =>
      rename_i π_l P res res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l p_l f_l p_b f_b_0 f_b ts_l
        ts_b current cut bare vb loan viewed wrapped
      subst hbareEq; subst hbEq; subst hβEq; subst hVisEq; subst hlEq; subst hfutureEq; subst hwEq
      obtain ⟨π_l_l, wl, hπl, hll, hrl⟩ := hl.toLLBC hEnv
      obtain ⟨τ_l, wc, rfl, hrc, hAnnL⟩ := ToLLBC.cases_iff.mp hrl
      obtain ⟨Q, wb, hQ, hrb, hrelB⟩ := hb.toLLBC hrc
      obtain ⟨τ_b, rfl, hAnnB⟩ := ToLLBC.cases_iff.mp hrelB
      have hnewBorrow : ToLLBC D Δ
          (if res_b then
            .activatedResBorrow (some α_b) (latestFuture p_b ts_b) β_b f_b
              (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b)
          else .cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p_b ts_b) (.cyclicResBorrow ℓ τ_b) := by
        cases res_b with
        | false => exact .cyclicResBorrow rfl hAnnB rfl
        | true => exact .activatedResBorrow rfl (.cyclicResBorrow rfl hAnnB rfl)
      obtain ⟨Q', wcut, hQ', hwriteCut, hcutRel⟩ := hcut.toLLBC hrc hnewBorrow
      have heQ := Option.some.inj (hQ'.symm.trans hQ)
      subst Q'
      have hnewLoan : ToLLBC D Δ
          (if res then .activatedResLoan α_l p_l cut.toBC β_l (latestFuture f_l ts_l)
            (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
          else .activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) (.cyclicResLoan ℓ τ_l wcut) := by
        have hview : ToLLBC D Δ (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut)
            (.cyclicResLoan ℓ τ_l wcut) :=
          (ToLLBC.cyclicResLoan rfl hcutRel hAnnL rfl).reservedFutureView
        cases res with
        | false => exact hview
        | true => exact .activatedResLoan rfl hview
      obtain ⟨π', Ω'_l, hπ', hw, hrel⟩ := hwrite.toLLBC hEnv hnewLoan
      have heπ := Option.some.inj (hπ'.symm.trans hπl)
      subst π'
      exact ⟨Ω'_l, .resBorrowCyclic hll hrb hwriteCut hw, hrel, htargetMemory⟩
  | cyclicResBorrowMutReturn hl hb hd hcut hsp hsrc houter hsf hβ hv hwrite =>
      rename_i π_l π_src P vis ℓ Α_c β₀ β_l β_b β' f b₀ b p ts ps current cut vp vf result source
        Psrc Α
      subst hv
      obtain ⟨π_l_l, wl, hπl, hll, hrl⟩ := hl.toLLBC hEnv
      obtain ⟨τ_l, wc, rfl, hrc, hAnnL⟩ := ToLLBC.cases_iff.mp hrl
      obtain ⟨Q, wb, hQ, hrb, hrelB⟩ := hb.toLLBC hrc
      obtain ⟨τ_b, rfl, hAnnB⟩ := ToLLBC.cases_iff.mp hrelB
      have hwc := (hweakEnv.read hl).1
      have hwb := hwc.read hb
      have hlatest := weak_latestFutureWF hwb.2.2.2.2.1 hwb.2.2.2.2.2
      have hbot : (Value.deadMutBorrow none b₀ b p (latestFuture p ps) none).WeakWellFormed D Δ :=
        ⟨hwb.1.trans hlatest.2, hwb.2.1, hlatest.1, hwb.2.2.1, hwb.2.2.2.1, hlatest.2,
          hwb.2.2.2.2.1⟩
      have hcutCompat : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β_b b₀ b p ps).toBC
          (Value.deadMutBorrow none b₀ b p (latestFuture p ps) none).toBC := by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl) (.refl)
      have hwcut := hcut.weakWellFormed hm.declsWf hweakEnv.tyVarsWf hwc hbot hb hcutCompat
      have hbf := Call.compat_layout (Δ := Δ) hm.declsWf hwb.2.1.arityOk hwb.1
      have hbp := Call.compat_layout (Δ := Δ) hm.declsWf hwb.2.2.2.2.1.arityOk
        hlatest.2
      have hcutRel : ToLLBC D Δ (.deadMutBorrow none b₀ b p (latestFuture p ps) none)
          (.bot (.mutBorrow none τ_b τ_b)) := by
        refine .deadMutBorrowNone rfl ?_ rfl
        simp only [BC.Ty.subst]
        exact .mutBorrow (α := none) (β := none) rfl rfl (hbf.trans hAnnB) (hbp.symm.trans hAnnB)
      obtain ⟨Q', wcut, hQ', hcut_l, hrCut⟩ := hcut.toLLBC hrc hcutRel
      have heQ := Option.some.inj (hQ'.symm.trans hQ)
      subst Q'
      have hmcut := Value.MemoryWf.of_weak hm.declsWf hweakEnv.tyVarsWf hwcut
      obtain ⟨wp, hrP, hcP, hmP⟩ := subtyped_sequence_value hm.declsWf hsp hmcut hrCut hwcut
      have hwp := hsp.weak_value hm.declsWf hwcut
      obtain ⟨wf, hrF, hcF, hmF⟩ := subtyped_sequence_value hm.declsWf hsf hmP hrP hwp
      obtain ⟨C, hC, hpath⟩ := EnvContext.of_read hll
      have hcutWrite : LLBC.EnvWrite Ω_l π_l_l wcut (C.plug wcut) := by
        simpa only [hC, hpath] using C.write (.cyclicResLoan ℓ τ_l wc) wcut
      have hnative : LLBC.Reorg D Ω_l (C.plug wcut) :=
        .cyclicResBorrowEnd hll hrb
          (by simp [LLBC.Value.HasLayout, LLBC.Value.layout, LLBC.erasedLifetime])
          hcut_l hcutWrite
      have hallowed : C.Allowed Ω.loanSet := by
        apply EnvContext.allowed_of_cover (w := .cyclicResLoan ℓ τ_l wc)
        simpa only [hC] using covers_related hEnv
      have hfinalRel : ToLLBC D Δ (if vis then .fakeMutLoan β' vf else vf) wf := by
        cases vis with
        | false => exact hrF
        | true => exact .fakeMutLoan rfl hrF
      obtain ⟨π', Ω'_l, hπ', hw, hrel⟩ := hwrite.toLLBC hEnv hfinalRel
      have heπ := Option.some.inj (hπ'.symm.trans hπl)
      subst π'
      have hwCtx : LLBC.EnvWrite Ω_l π_l_l wf (C.plug wf) := by
        simpa only [hC, hpath] using C.write (.cyclicResLoan ℓ τ_l wc) wf
      have he := target_env_write_det hw hwCtx
      subst Ω'_l
      exact ⟨_, hnative.trans ((hcP.trans hcF (Finset.Subset.refl _)).contextual C hallowed),
        hrel, htargetMemory⟩
  | deadMutBorrow hr hw =>
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c ov
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadMutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      cases ov with
      | none =>
          obtain ⟨τ_w, rfl, hAnn⟩ := hv
          exact .deadMutBorrowNone rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hAnn) rfl
      | some v₀ => exact .deadMutBorrowSome rfl hv
  | deadShrBorrow hr hw =>
      rename_i π α τ₀ τ ov
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadShrBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      cases ov with
      | none =>
          obtain ⟨τ_w, rfl, hAnn⟩ := hv
          exact .deadShrBorrowNone rfl ((shr_lifetime_compat D Δ none α τ).trans hAnn) rfl
      | some v₀ => exact .deadShrBorrowSome rfl hv
  | shrBorrowKeep hr hd hl hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      exact .shrBorrow rfl hAnn rfl
  | shrBorrowKill hr hd hw =>
      rename_i π ℓ α₀ τ₀ α τ
      have hmem := hm.read hr
      have ha := hmem.root.annotations
      simp only [Value.AnnotationsWf] at ha
      have hshape : (Value.shrBorrow ℓ α₀ τ₀ α τ).toBC.shape =
          (Value.deadShrBorrow none τ₀ τ none).toBC.shape := by simp [Value.toBC, BC.Ty.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      have hrel : ToLLBC D Δ (.deadShrBorrow none τ₀ τ none) (.bot (.shrBorrow LLBC.erasedLifetime τ_w)) := by
        refine .deadShrBorrowNone rfl ?_ rfl
        simp only [BC.Ty.subst]
        exact .shrBorrow (α := none) (β := LLBC.erasedLifetime) rfl rfl hAnn
      refine ⟨.bot (.shrBorrow LLBC.erasedLifetime τ_w), hrel, ?_,
        Value.MemoryWf.deadShrBorrow ha.2⟩
      refine ⟨by simp [LLBC.Value.layout], ?_⟩
      intro C hc
      exact .shrBorrow (C.read _) (C.write _ _)
  | shrLoan hr hd hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrLoan rfl rfl (.deadLe hd) (fun _ => Or.inl (.emptyDead rfl)) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .shrLoan rfl hv rfl
  | mutBorrowKeep hr hd hl hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.mutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .mutBorrow rfl hv rfl
  | mutBorrowKill hb hl hd hdead hlife hwb hsrc houter hs hwl =>
      exact end_mutBorrow hm hEnv hb hl hd rfl hwb hs hwl (hweakEnv.read hb).2.1 hweakEnv
        htargetWeak
  | mutBorrowCyclic hb hl hdead hlife hwc hw =>
      exact create_cyclicMutBorrow hm hEnv hb hl hwc rfl hw
  | pinnedMutBorrowKill hb hl hd hdead hlife hwb hsrc houter hs hwl =>
      exact end_pinnedMutBorrow hm hEnv hb hl hd hwb hs hwl (hweakEnv.read hb).2.2.1 hweakEnv
        htargetWeak
  | pinnedMutBorrowCyclic hb hl hdead hlife hwc hw =>
      exact create_cyclicPinnedMutBorrow hm hEnv hb hl hwc hw
  | cyclicMutBorrow hb hl hd hwb hsrc houter hs hwl =>
      exact end_cyclicMutBorrow hm hEnv hb hl hd hwb hs hwl (hweakEnv.read hb).2.2.1 hweakEnv
        htargetWeak
  | cyclicMutBorrowKeep hr hw =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.cyclicMutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.refl) (.refl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, wi, rfl, hAnn, hi⟩ := hv
      exact .cyclicMutBorrow rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn) hi rfl
  | pinnedMutBorrowReset hr hd hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.pinnedMutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .pinnedMutBorrow rfl hv rfl
  | cyclicMutLoan hr hd hw =>
      rename_i π vis ℓ Α_c α τ_f ts
      have hshape : (Value.cyclicMutLoan vis ℓ Α_c α τ_f ts).toBC.shape =
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f ts).toBC.shape := by
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Ty.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      obtain ⟨hv', hm'⟩ := cml_drop_memory hm.declsWf (hm.read hr) hv
      exact ⟨w, hv', ValueChange.refl D Ω.loanSet w, hm'⟩
  | virtualMutLoan hr hd hlife hsrc houter hs hw =>
      rename_i π_l π_src α₀ α α' v v_f v_src τ_f ts Α_l P_src
      have hmc := (hm.read hr).read (.virtualMutLoan rfl rfl (.base rfl rfl))
      have hto := sequence_toBC hs
      have hshape : (Value.virtualMutLoan α₀ α v τ_f ts).toBC.shape =
          (Value.fakeMutLoan α' v_f).toBC.shape := by
        simp [Value.toBC, hto, BC.Ty.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨w', hv', hc, hm'⟩ := subtyped_sequence_value hm.declsWf hs hmc hv (hweakEnv.read hr).1
      exact ⟨w', .fakeMutLoan rfl hv', hc, hm'.fakeMutLoan⟩
  | fakeMutLoan hr hd hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.fakeMutLoan rfl rfl (.deadLe hd) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      exact .fakeMutLoan rfl hv
  | enlargeCyclicSets he =>
      exact ⟨Ω_l, .refl rfl, enlarge_erase_identity he hEnv, htargetMemory⟩

/-- Weak well-formedness does not see added live lifetimes. -/
private theorem weak_hctx {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Ω.WeakWellFormed D Δ Γ) : Ω.WeakWellFormed D Δ (Env.hctx Γ Ω) :=
  h.recontextualize (TyVarCtx.WellFormed.hctx_of_any h.declsWf h.tyVarsWf)

theorem reorgEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : ReorgEnd D Δ Γ Ω Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hweak : Ω.WeakWellFormed D Δ Γ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  induction he generalizing Ω_l with
  | refl => exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | tail hprefix hlast ih =>
      obtain ⟨Λ₁, h₁, hr₁, hm₁⟩ := ih hEnv
      obtain ⟨Λ₂, h₂, hr₂, hm₂⟩ := directEnd_transfer hlast hm₁ hr₁
        (ReorgEnd.weak_preservation hprefix hweak)
      exact ⟨Λ₂, h₁.trans h₂, hr₂, hm₂⟩

/-- Reorg-Unfold's renaming `{η⃗ ↦ γ⃗}` agrees, on `lifetimes_nl(Ω)`, with a permutation. -/
private theorem unfold_perm {Γ : BC.LftCtx} {Ω : Env} {ηs γs : List Lifetime}
    (hfresh : BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset))) :
    ∃ e : Equiv.Perm Lifetime, ∀ x ∈ Ω.lifetimesNl, e x = renameMap ηs γs x :=
  exists_perm_eqOn (renameMap_injOn hfresh.1.symm hfresh.2.1 (fun x hx hxη hxγ =>
    hfresh.not_mem hxγ (Finset.mem_union_right _
      (Finset.mem_sdiff.mpr ⟨hx, by simpa using hxη⟩))))

private theorem envWrite_of_elems_eq {Ω₁ Ω₁' Ω₂ : Env} {π : Path} {v : Value}
    (he : Ω₁.elems = Ω₁'.elems) (hw : EnvWrite Ω₁ π v Ω₂) :
    EnvWrite Ω₁' π v (Ω₂.withUp Ω₁'.upConstraints) := by
  cases hw with
  | @base root out hl hwr hΩ₂ =>
      subst hΩ₂
      have hl' : Ω₁'.lookup π.pos = some root := by
        simpa only [Env.lookup, Env.bindings, he] using hl
      refine .base hl' hwr ?_
      simp only [Env.withUp, Env.update, he]

/-- The data of a reveal at constructor `n` (Reorg-Unfold, Eval-Match), read in `Ω.rename e`
    for the permutation `e` of `unfold_perm`. -/
private theorem unfold_renamed {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π : Path}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {υs : List Value}
    {ηs γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {e : Equiv.Perm Lifetime}
    (hD : D.WellFormed) (hbind : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ))
    (he : ∀ x ∈ Ω.lifetimesNl, e x = renameMap ηs γs x) :
    (Ω.rename (renameMap ηs γs)).elems = (Ω.rename e).elems ∧
      υs.map (Value.rename (renameMap ηs γs)) = υs.map (Value.rename e) ∧
      EnvRead (Ω.rename e) π
        (.adt T n false (some (αs.map (fun α => α.map e), renameBC e θ₀)) (τs.map (renameBC e))
          (υs.map (Value.rename e)) (ηs.map e) (ζ.map e) φ) ∧
      (Value.adt T n false (some (αs.map (fun α => α.map e), renameBC e θ₀)) (τs.map (renameBC e))
          (υs.map (Value.rename e)) (ηs.map e) (ζ.map e) φ).WeakWellFormed D Δ ∧
      (Value.adt T n true none τs (υs.map (Value.rename e)) [] none false).WeakWellFormed D Δ ∧
      (τs.length = (τs.map (renameBC e)).length) ∧
      ∀ j (hj : j < τs.length),
        BC.Compat D τs[j] ((τs.map (renameBC e))[j]'(by simpa using hj)) := by
  have hΩ : (Ω.rename (renameMap ηs γs)).elems = (Ω.rename e).elems :=
    Env.rename_congr_elems hbind (fun x hx => (he x hx).symm)
  have hwv : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).WeakWellFormed D Δ := by
    cases hr with
    | base hlook hread =>
        obtain ⟨⟨b, r⟩, hb, hbr⟩ := Option.map_eq_some_iff.mp hlook
        have hmem : (b, r) ∈ Ω.bindings := List.mem_of_getElem? hb
        subst hbr
        exact (hbind _ hmem).read hread
  have hrρ : EnvRead (Ω.rename e) π _ :=
    (EnvRead.rename (renameMap ηs γs) hr).same_lookups (fun i => by
      simp only [Env.lookup, Env.bindings, hΩ])
  have hre := EnvRead.rename e hr
  have hυ : υs.map (Value.rename (renameMap ηs γs)) = υs.map (Value.rename e) := by
    obtain ⟨pos, P⟩ := π
    have := EnvRead.det hrρ hre
    simp only [Value.rename, Value.adt.injEq] at this
    exact this.2.2.2.2.2.1
  have hwv' := Value.WeakWellFormed.rename hD e.injective hwv
  simp only [Value.rename, Option.map_some] at hre hwv'
  have hargs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
    simp only [Value.WeakWellFormed] at hwv
    exact hwv.2.2
  have hc : ∀ j (hj : j < τs.length),
      BC.Compat D τs[j] ((τs.map (renameBC e))[j]'(by simpa using hj)) := by
    intro j hj
    simpa only [List.getElem_map] using compat_renameBC hD e (hargs _ (List.getElem_mem hj))
  have hlen : τs.length = (τs.map (renameBC e)).length := by simp
  exact ⟨hΩ, hυ, hre, hwv', unfold_weak hD hwv' hargs hlen hc, hlen, hc⟩

/-- A write that keeps the cycle head and the children of the written position keeps the
    cycles closed. -/
private theorem Env.ClosedCycles.write_sameShape {Ω Ω' : Env} {π : Path} {old new : Value}
    (hc : Ω.ClosedCycles) (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hhead : old.cycleHead = new.cycleHead) (hch : ∀ e, old.childAt e = new.childAt e) :
    Ω'.ClosedCycles := by
  cases hw with
  | @base root out hlook hwrite he =>
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          rw [hlook] at hlook'
          cases hlook'
          apply Env.ClosedCycles.of_roots
          intro i v hl
          by_cases hi : i = π.pos
          · subst hi
            rw [Env.lookup_update_self hlook] at hl
            cases hl
            exact (hc.root hlook).write_sameShape hread hwrite hhead hch
          · rw [Env.lookup_update_ne (Ne.symm hi)] at hl
            exact hc.root hl

/-! ### Reorg-Forget-MutableBorrow -/

/-- A second write at the same path overrides the first one. -/
private theorem envWrite_override {Ω Ω₁ Ω₂ : Env} {π : Path} {a b : Value}
    (h₁ : EnvWrite Ω π a Ω₁) (h₂ : EnvWrite Ω π b Ω₂) : EnvWrite Ω₁ π b Ω₂ := by
  cases h₁ with
  | @base root out hl hw he =>
      subst Ω₁
      cases h₂ with
      | @base root' out' hl' hw' he' =>
          rw [hl] at hl'
          cases hl'
          exact .base (Env.lookup_update_self hl) (hw.replace hw')
            (he'.trans Env.update_override.symm)

/-- Writing back the value read at a path leaves the environment unchanged. -/
private theorem envWrite_self {Ω : Env} {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    EnvWrite Ω π v Ω := by
  cases hr with
  | base hl hread => exact .base hl hread.write_self (Env.update_self hl).symm

/-- Fold-Value keeps the cycle head, the children and the weak heads of the folded value. -/
private theorem foldValue_sameChildren {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} {v v' : Value}
    (hf : FoldValue D Δ Γ ζ γs v v') :
    v.cycleHead = v'.cycleHead ∧ (∀ e, v.childAt e = v'.childAt e) ∧
      (WeakHeads.loan v = WeakHeads.loan v' ∧ WeakHeads.borrow v = WeakHeads.borrow v') := by
  cases hf with
  | value hv hv' =>
      subst hv; subst hv'
      refine ⟨rfl, ?_, rfl, rfl⟩
      intro e
      cases e with
      | var | deref | loan | bot | cycle | ifThenElse | field => rfl

/-- A Fold-Value write keeps the weak invariant. -/
private theorem foldValue_write_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx}
    {ζ : Option Lifetime} {γs : List Lifetime} {Ω Ω' : Env} {π : Path} {u u' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ₀) (hr : EnvRead Ω π u) (hf : FoldValue D Δ Γ ζ γs u u')
    (hw : EnvWrite Ω π u' Ω') : Ω'.WeakWellFormed D Δ Γ₀ := by
  have hwu := hs.read hr
  obtain ⟨-, hch, hheads⟩ := foldValue_sameChildren hf
  exact hw.weak_runtime_metadata hr hs (hf.weak hs.declsWf hwu)
    (hf.compat_toBC hs.declsWf hwu) hch hheads

/-- The folds of Reorg-Forget-MutableBorrow inside the borrowed value, seen as successive
    writes of the borrow at `π`: a property `P` of the environment and of the current value
    of the borrow that each fold preserves holds after the `k`-th fold. -/
private theorem forget_folds {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {ℓ : LoanId} {β₀ β : Lifetime} {τ_p_0 τ_p : BC.Ty} {v₀ : Value} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    (P : Env → Value → Prop) (h₀ : P Ω v₀)
    (hstep : ∀ {Ω₁ Ω₂ : Env} {v v' u u' : Value} {Q : PathElems} {γs : List Lifetime},
      P Ω₁ v → EnvRead Ω₁ π (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v) →
      Read v Q u → FoldValue D Δ Γ (some β) γs u u' → Write v Q u' v' →
      EnvRead Ω₁ (π ++ (PathElem.deref :: Q)) u →
      EnvWrite Ω₁ (π ++ (PathElem.deref :: Q)) u' Ω₂ → P Ω₂ v')
    (hr : EnvRead Ω π (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀))
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n)
    (hlenv : vs.length = n + 1) (hlenu : us.length = n) (hlenu' : us'.length = n)
    (hv₀ : vs[0] = v₀)
    (hsteps : ∀ k (hk : k < n),
      Read vs[k] Pis[k] us[k] ∧
      FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
      Write vs[k] Pis[k] us'[k] vs[k + 1]) :
    ∀ k (hk : k ≤ n), ∃ Ω_k, EnvWrite Ω π (.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[k]) Ω_k ∧
      P Ω_k vs[k] := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨Ω, ?_, ?_⟩
      · rw [hv₀]
        exact envWrite_self hr
      · rw [hv₀]
        exact h₀
  | succ k ih =>
      intro hk
      obtain ⟨Ω_k, hw_k, hP⟩ := ih (by omega)
      obtain ⟨hread, hfold, hwrite⟩ := hsteps k (by omega)
      have hr_k := hw_k.readback
      obtain ⟨Ω₂, hw₂⟩ := hr.write_exists
        (new := .mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[k + 1])
      have hinner : EnvWrite Ω_k (π ++ (PathElem.deref :: Pis[k])) us'[k] Ω₂ :=
        EnvWrite.append hr_k (.derefMutBorrow rfl rfl rfl hwrite) (envWrite_override hw_k hw₂)
      exact ⟨Ω₂, hw₂, hstep hP hr_k hread hfold hwrite
        (hr_k.append (.derefMutBorrow rfl rfl hread)) hinner⟩

theorem direct_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hweak : Ω.WeakWellFormed D Δ Γ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω' Ω'_l ∧ ReorgMemory D Δ Ω' := by
  cases he with
  | freshSymbolic hf hp hq hw hΓ =>
      apply value_write_transfer hm hEnv hp.read_at_output hw
        (hweak.read hp.read_at_output).toBC_closed
        (Value.WeakWellFormed.toBC_closed (D := D) (Δ := Δ) (by trivial))
      · rcases hq with rfl | ⟨s₀, rfl⟩
        · simp [Value.toBC, BC.Ty.shape]
        · simp [Value.toBC, BC.Ty.shape]
      · intro w hv
        rw [ToLLBC.cases_iff] at hv
        subst w
        exact ⟨_, .lit rfl rfl, ValueChange.refl D Ω.loanSet _,
          Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf (by trivial)⟩
  | addIfThenElseTrue hf hp hc hl ht hw hΓ =>
      apply value_write_transfer hm hEnv hp.read_at_output hw
        (hweak.read hp.read_at_output).toBC_closed
        (Value.WeakWellFormed.toBC_closed (D := D) (Δ := Δ)
          ⟨hweak.read hp.read_at_output, ht, hc, .refl, ht⟩)
        (by simp [Value.toBC, BC.Ty.shape])
      intro w hv
      exact ⟨w, .ifThenElse rfl hv, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf
          ⟨hweak.read hp.read_at_output, ht, hc, .refl, ht⟩⟩
  | addIfThenElseFalse hf hp hc hl ht hw hΓ =>
      apply value_write_transfer hm hEnv hp.read_at_output hw
        (hweak.read hp.read_at_output).toBC_closed
        (Value.WeakWellFormed.toBC_closed (D := D) (Δ := Δ)
          ⟨hweak.read hp.read_at_output, ht, hc, .refl, ht⟩)
        (by simpa [Value.toBC, BC.Ty.shape] using hc.toShape)
      intro w hv
      exact ⟨w, .ifThenElse rfl hv, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf
          ⟨hweak.read hp.read_at_output, ht, hc, .refl, ht⟩⟩
  | subtype hΓ hs hvalid => exact envSubtype_transfer hm hs hEnv hweak.bindingsWf
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | freshLifetime hf hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | collapseLifetimes hmap heq hnot hfixed _ _ hΓ hΩ =>
      rename_i σ α β _ _
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv.substLifetimes hm σ, hm.substLifetimes σ⟩
  | substLifetimes hinj hfixed hΓ hΩ =>
      rename_i σ
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv.substLifetimes hm σ, hm.substLifetimes σ⟩
  | endLifetimes hgroup hendable hΓ hcleanup hno hclosed hmetadata =>
      obtain ⟨Λ, htarget, hrel, hmem⟩ :=
        reorgEnd_transfer hcleanup hm hEnv (weak_hctx (hweak.killSet hgroup))
      have ha : Env.AnnotationsWf D Δ.toBC _ := fun hr => (hmem.atRead hr).annotations
      exact ⟨Λ, htarget, Env.EndLifetimes.toLLBC hmem.declsWf ha hmetadata hrel,
        Env.EndLifetimes.memory hmetadata hmem hno⟩
  | enlargeCyclicSets he hΓ =>
      exact directEnd_transfer (.enlargeCyclicSets he) hm hEnv hweak
  | renameHidden hinj hfix _ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv.rename hm hweak.bindingsWf hinj,
        ReorgMemory.rename hm.declsWf hweak.tyVarsWf hweak.bindingsWf hinj⟩
  | fold hp hf _ _ _ _ hw _ hΩ _ =>
      subst hΩ
      have hr := hp.read_at_output
      have hwv := hweak.read hr
      have hwv' := hf.weak hm.declsWf hwv
      obtain ⟨Ω'_l, hreorg, hEnv', hm'⟩ := value_write_transfer hm hEnv hr hw hwv.toBC_closed
        hwv'.toBC_closed (BC.Compat.toShape (hf.compat_toBC hm.declsWf hwv))
        (fun hv => ⟨_, hf.toLLBC hm.declsWf hwv hv, ValueChange.refl D Ω.loanSet _,
          Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf hwv'⟩)
      exact ⟨Ω'_l, hreorg, hEnv'.withUp _, hm'.withUp _⟩
  | @unfold _ π T _ αs θ₀ τs υs ηs γs ζ φ ρ Ω_w U hp _ _ _ hfresh hρ _ _ hw hΩ =>
      subst hρ hΩ
      have hD := hm.declsWf
      obtain ⟨e, he⟩ := unfold_perm hfresh
      obtain ⟨hΩ, hυ, hr₁, hwv₁, hnew, hlen, hc⟩ :=
        unfold_renamed hD hweak.bindingsWf hp.read_at_output he
      have hw' := envWrite_of_elems_eq hΩ (hυ ▸ hw)
      have hEnv₁ := hEnv.rename hm hweak.bindingsWf e.injective
      have hm₁ := ReorgMemory.rename hD hweak.tyVarsWf hweak.bindingsWf e.injective
      obtain ⟨Ω'_l, hreorg, hEnv', hm'⟩ := value_write_transfer hm₁ hEnv₁ hr₁ hw' hwv₁.toBC_closed
        hnew.toBC_closed (BC.Compat.toShape (unfold_compat_toBC hwv₁ hnew hlen hc))
        (fun hv => ⟨_, unfold_toLLBC hD hwv₁ hlen hc hv, ValueChange.refl D _ _,
          Value.MemoryWf.of_weak hD hweak.tyVarsWf hnew⟩)
      exact ⟨Ω'_l, hreorg, hEnv'.withUp _, hm'.withUp _⟩
  | @forgetMutBorrow _ π ℓ β₀ β τ_p_0 τ_p v₀ n Pis γss vs us us' H Ω_w U hp hlenPi hlenγ _ hlenv
      hlenu hlenu' hv₀ hsteps _ _ _ _ _ _ _ hw _ hΩ _ =>
      subst hΩ
      have hD := hm.declsWf
      have hΔ := hweak.tyVarsWf
      have hr := hp.read_at_output
      have hw₀ := hweak.read hr
      /- The folds, as successive writes of the borrow, translate by Fold-Value's identity
         under `toLLBC`; the borrowed value keeps a compatible BC view. -/
      obtain ⟨Ω_n, hw_n, Ω_n_l, hreorg, hEnv_n, hm_n, hweak_n, hc_n⟩ :=
        forget_folds (fun Ω₁ v => ∃ Ω₁_l, LLBC.Reorg D Ω_l Ω₁_l ∧ EnvToLLBC D Δ Ω₁ Ω₁_l ∧
            ReorgMemory D Δ Ω₁ ∧ Ω₁.WeakWellFormed D Δ Γ ∧ BC.Compat D v₀.toBC v.toBC)
          ⟨Ω_l, .refl rfl, hEnv, hm, hweak, BC.Compat.reflOld rfl⟩
          (by
            intro Ω₁ Ω₂ v v' u u' Q γs hP hrb hread hfold hwrite hru hwu
            obtain ⟨Ω₁_l, hreorg₁, hEnv₁, hm₁, hweak₁, hc₁⟩ := hP
            have hwv := (hweak₁.read hrb).2.1
            have hwu' := hfold.weak hD (hweak₁.read hru)
            obtain ⟨Ω₂_l, hreorg₂, hEnv₂, hm₂⟩ := value_write_transfer hm₁ hEnv₁ hru hwu
              (hweak₁.read hru).toBC_closed hwu'.toBC_closed
              (hfold.compat_toBC hD (hweak₁.read hru)).toShape
              (fun hv => ⟨_, hfold.toLLBC hD (hweak₁.read hru) hv, ValueChange.refl D _ _,
                Value.MemoryWf.of_weak hD hΔ hwu'⟩)
            exact ⟨Ω₂_l, hreorg₁.trans hreorg₂, hEnv₂, hm₂,
              foldValue_write_weak hweak₁ hru hfold hwu,
              hc₁.trans (OperandPreservation.write_toBC_compat hwrite hread
                (OperandPreservation.LayoutTree.of_weak hD hΔ hwv)
                (hfold.compat_toBC hD (hweak₁.read hru)))⟩)
          hr hlenPi hlenγ hlenv hlenu hlenu' hv₀ (fun k hk => (hsteps k hk).2) n le_rfl
      -- The bottom is transparent under `toLLBC`.
      have hr_n := hw_n.readback
      have hwm := hweak_n.read hr_n
      have hτ : (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀).toBC =
          BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC := by
        simp [Value.toBC]
      have hcτ : BC.Compat D (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]).toBC
          (BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC) :=
        hτ ▸ hwm.compat_of_shape hw₀ (by simp [Value.toBC, BC.Ty.shape, hc_n.toShape])
      have hnew : (Value.bot (some (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]))
          (BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC)).WeakWellFormed D Δ :=
        ⟨hcτ, hwm, hτ ▸ hw₀.toBCWF⟩
      obtain ⟨Ω'_l, hreorg', hEnv', hm'⟩ := value_write_transfer hm_n hEnv_n hr_n
        (envWrite_override hw_n hw) hwm.toBC_closed hnew.toBC_closed
        (by simpa only [Value.toBC, BC.Ty.shape] using hcτ.toShape)
        (fun hv => ⟨_, .botSome rfl hv, ValueChange.refl D _ _,
          Value.MemoryWf.of_weak hD hΔ hnew⟩)
      exact ⟨Ω'_l, hreorg.trans hreorg', hEnv'.withUp _, hm'.withUp _⟩
  | pinDeadMutBorrow hr hsub hw hΓ =>
      refine ⟨Ω_l, .refl rfl, write_erase_identity hEnv hr hw ?_,
        ReorgMemory.of_weak (hweak.pinDeadMutBorrow hr hw)⟩
      intro w he
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wi, rfl, hv⟩ := he
      exact .pinnedMutBorrow rfl hv rfl
  | endDeadShrBorrow hr hw hΓ =>
      exact shrBorrow_kill_transfer hm hEnv hweak hr hw

theorem symbolic_write_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {s : SymbolicId}
    {q : Option (SymbolicId × Bool)} {lv : Literal}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.lit q lv))
    (hw : EnvWrite Ω π (.lit (some (s, true)) lv) Ω') : Ω'.WeakWellFormed D Δ Γ := by
  have hnew : (Value.lit (some (s, true)) lv).WeakWellFormed D Δ := by trivial
  have hshape : (Value.lit q lv).toBC.shape =
      (Value.lit (some (s, true)) lv).toBC.shape := by
    cases q with
    | none => simp [Value.toBC, BC.Ty.shape]
    | some tag =>
        obtain ⟨s₀, visible⟩ := tag
        cases visible with
        | false => simp [Value.toBC, BC.Ty.shape]
        | true => simp [Value.toBC, BC.Ty.shape]
  have hc := BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC
    (hs.read hr).toBC_closed hnew.toBC_closed hshape
  apply hw.weak_runtime_metadata hr hs hnew hc
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | ifThenElse | field => rfl
  · exact ⟨rfl, rfl⟩

/-- The path shift of a value wrapped at `cut` by a wrapper entered with `e`. -/
private def ConditionalPath (e : PathElem) (cut source target : Path) : Prop :=
  (¬ cut.IsPrefix source ∧ target = source) ∨
    ∃ Q : PathElems, source = cut ++ Q ∧ target = cut ++ (e :: Q)

private theorem ConditionalPath.functional {e : PathElem} {cut source target target' : Path}
    (h : ConditionalPath e cut source target) (h' : ConditionalPath e cut source target') :
    target = target' := by
  rcases h with ⟨hn, he⟩ | ⟨Q, hs, ht⟩
  · rcases h' with ⟨hn', he'⟩ | ⟨Q, hs, ht⟩
    · exact he.trans he'.symm
    · exact (hn (hs ▸ ⟨rfl, List.prefix_append _ _⟩)).elim
  · rcases h' with ⟨hn, he⟩ | ⟨Q', hs', ht'⟩
    · exact (hn (hs ▸ ⟨rfl, List.prefix_append _ _⟩)).elim
    · have he := congrArg Path.projs (hs.symm.trans hs')
      have hQ : Q = Q' := List.append_cancel_left he
      subst Q'
      exact ht.trans ht'.symm

theorem conditional_write_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {cut : Path} {s : SymbolicId}
    {b : Bool} {v : Value} {τ : BC.Ty}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω cut v)
    (hw : EnvWrite Ω cut (.ifThenElse s b v τ τ) Ω')
    (ht : τ.WellFormed D Δ.toBC) (hc : BC.Compat D v.toBC τ) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hnew : (Value.ifThenElse s b v τ τ).WeakWellFormed D Δ :=
    ⟨hs.read hr, ht, hc, .refl, ht⟩
  have hshape : v.toBC.shape = (Value.ifThenElse s b v τ τ).toBC.shape := by
    cases b with
    | false => simpa [Value.toBC, BC.Ty.shape] using hc.toShape
    | true => simp [Value.toBC, BC.Ty.shape]
  have hcompat := BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC
    (hs.read hr).toBC_closed hnew.toBC_closed hshape
  have hbindings := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnew hr hcompat
  apply hs.relocate_heads hbindings (ConditionalPath .ifThenElse cut)
  · intro π u hu hhead
    by_cases hunder : cut.IsPrefix π
    · obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hunder.2
      have hπ : π = cut ++ Q := congrArg₂ Path.mk hunder.1.symm hQ
      subst π
      obtain ⟨mid, hmid, hchild⟩ := hu.split
      have he := hmid.det hr
      subst mid
      exact ⟨cut ++ (.ifThenElse :: Q), u,
        hw.readback.append (.ifThenElse rfl rfl hchild),
        .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨u', hu', hloan, hborrow⟩ :=
        hw.weak_heads_outside hs.declsWf hs.tyVarsWf hbindings hr hcompat hu hunder
      exact ⟨π, u', hu', .inl ⟨hunder, rfl⟩, hloan, hborrow⟩
  · intro ρ u hu hhead
    rcases hw.read_cases hu with ⟨hd, hold⟩ | ⟨Q, he, hread⟩ |
      ⟨Q, he, hn, old, hold, hwrite⟩
    · exact ⟨ρ, u, hold, .inl ⟨hd.1, rfl⟩, rfl, rfl⟩
    · subst ρ
      cases Q with
      | nil =>
          have he := hread.det (.base rfl rfl)
          subst u
          simp [Value.loanId, Value.mutBorrowId] at hhead
      | cons e Q =>
          obtain ⟨child, hchild, hrest⟩ := Read.cons_iff.mp hread
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact ⟨cut ++ Q, u, hr.append hrest, .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
          | var | deref | loan | bot | cycle | field =>
              simp [Value.childAt] at hchild
    · have hinner := EnvRead.inside_from_prefix hold hr he
      have hheads := hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf
        hinner hn (hs.read hold) hcompat
      have houtside : ¬ cut.IsPrefix ρ := by
        intro hp
        have hlen := List.IsPrefix.length_le hp.2
        have heq := congrArg (fun p : Path => p.projs.length) he
        change cut.projs.length = (ρ.projs ++ Q).length at heq
        simp only [List.length_append] at heq
        have hnon := List.length_pos_iff.mpr hn
        omega
      exact ⟨ρ, old, hold, .inl ⟨houtside, rfl⟩, hheads⟩
  · intro π ρ ρ' u u' hR hR' hu hu' hbot hbot'
    exact (ConditionalPath.functional hR hR').symm

/-- Wrapping the value at `cut` in a bottom keeps the weak invariant: the paths below `cut`
    are shifted by the bottom's projection. -/
private theorem bot_wrap_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {cut : Path} {v : Value} {τ : BC.Ty}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω cut v)
    (hw : EnvWrite Ω cut (.bot (some v) τ) Ω')
    (ht : τ.WellFormed D Δ.toBC) (hc : BC.Compat D v.toBC τ) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hnew : (Value.bot (some v) τ).WeakWellFormed D Δ := ⟨hc, hs.read hr, ht⟩
  have hcompat := BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC
    (hs.read hr).toBC_closed hnew.toBC_closed
    (by simpa only [Value.toBC, BC.Ty.shape] using hc.toShape)
  have hbindings := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnew hr hcompat
  apply hs.relocate_heads hbindings (ConditionalPath .bot cut)
  · intro π u hu hhead
    by_cases hunder : cut.IsPrefix π
    · obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hunder.2
      have hπ : π = cut ++ Q := congrArg₂ Path.mk hunder.1.symm hQ
      subst π
      obtain ⟨mid, hmid, hchild⟩ := hu.split
      have he := hmid.det hr
      subst mid
      exact ⟨cut ++ (.bot :: Q), u, hw.readback.append (.bot rfl rfl hchild),
        .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
    · obtain ⟨u', hu', hloan, hborrow⟩ :=
        hw.weak_heads_outside hs.declsWf hs.tyVarsWf hbindings hr hcompat hu hunder
      exact ⟨π, u', hu', .inl ⟨hunder, rfl⟩, hloan, hborrow⟩
  · intro ρ u hu hhead
    rcases hw.read_cases hu with ⟨hd, hold⟩ | ⟨Q, he, hread⟩ |
      ⟨Q, he, hn, old, hold, hwrite⟩
    · exact ⟨ρ, u, hold, .inl ⟨hd.1, rfl⟩, rfl, rfl⟩
    · subst ρ
      cases Q with
      | nil =>
          have he := hread.det (.base rfl rfl)
          subst u
          simp [Value.loanId, Value.mutBorrowId] at hhead
      | cons e Q =>
          obtain ⟨child, hchild, hrest⟩ := Read.cons_iff.mp hread
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hchild
              subst child
              exact ⟨cut ++ Q, u, hr.append hrest, .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
          | var | deref | loan | ifThenElse | cycle | field =>
              simp [Value.childAt] at hchild
    · have hinner := EnvRead.inside_from_prefix hold hr he
      have hheads := hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf
        hinner hn (hs.read hold) hcompat
      have houtside : ¬ cut.IsPrefix ρ := by
        intro hp
        have hlen := List.IsPrefix.length_le hp.2
        have heq := congrArg (fun p : Path => p.projs.length) he
        change cut.projs.length = (ρ.projs ++ Q).length at heq
        simp only [List.length_append] at heq
        have hnon := List.length_pos_iff.mpr hn
        omega
      exact ⟨ρ, old, hold, .inl ⟨houtside, rfl⟩, hheads⟩
  · intro π ρ ρ' u u' hR hR' hu hu' hbot hbot'
    exact (ConditionalPath.functional hR hR').symm

/-- Reorg-EndDeadSharedBorrow replaces a leaf by a leaf, so it keeps the cycles closed. -/
theorem Env.ClosedCycles.endDeadShrBorrow {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ τ : BC.Ty}
    (hc : Ω.ClosedCycles) (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ none τ))
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') :
    Ω'.ClosedCycles := by
  cases hw with
  | @base root out hlook hwrite he =>
      subst Ω'
      cases hr with
      | @base r hlook' hread =>
          rw [hlook] at hlook'
          cases hlook'
          apply Env.ClosedCycles.of_roots
          intro i v hl
          by_cases hi : i = π.pos
          · subst hi
            rw [Env.lookup_update_self hlook] at hl
            cases hl
            exact (hc.root hlook).write_sameShape hread hwrite rfl (fun _ => rfl)
          · rw [Env.lookup_update_ne (Ne.symm hi)] at hl
            exact hc.root hl

theorem direct_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) : LLBC.SimInv D Δ Γ' Ω' := by
  have hkf := Call.DirectReorg.keepsFrozen he
  cases he with
  | freshSymbolic hf hp hq hw hΓ =>
      subst hΓ
      have hsafe := hp.cycleSafe hs.2
        ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      exact ⟨symbolic_write_weak_preservation hs.1 hp.read_at_output hw,
        hs.2.envWrite hw .lit hsafe.1⟩
  | addIfThenElseTrue hf hp hc hl ht hw hΓ
  | addIfThenElseFalse hf hp hc hl ht hw hΓ =>
      subst hΓ
      have hsafe := hp.cycleSafe hs.2
        ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      exact ⟨conditional_write_weak_preservation hs.1 hp.read_at_output hw ht hc,
        hs.2.envWrite hw hsafe.2.ifThenElse hsafe.1⟩
  | subtype hΓ hsub hvalid =>
      subst hΓ
      exact ⟨hsub.weak_preservation hs.1, hsub.closedCycles hs.2⟩
  | equiv hle hge hΩ => subst hΩ; exact ⟨hs.1.mono hle, hs.2⟩
  | freshLifetime hfresh hΓ hΩ =>
      subst hΓ; subst hΩ
      exact ⟨hs.1.recontextualize (hs.1.tyVarsWf.addLive hfresh), hs.2⟩
  | addConstraint hα hβ hΓ hΩ =>
      rename_i α β
      subst hΓ; subst hΩ
      have hctx := BC.Ctx.Le.addConstraint ⟨α, β⟩ hα hβ
      have hle : Γ.Le (Γ.addConstraint ⟨α, β⟩ hα hβ) :=
        ⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx.lftLe h⟩
      exact ⟨hs.1.mono hle, hs.2⟩
  | collapseLifetimes hmap heq hnot hfixed _ _ hΓ hΩ =>
      rename_i σ α β _ _
      subst hΓ; subst hΩ
      have hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ := by
        intro γ hγ
        exact hfixed γ (fun he => hnot (he ▸ hγ))
      exact ⟨hs.1.renameLifetimes σ (LftSubstCompat.of_collapse hmap heq hfixed) hfixes
        hs.2, Env.ClosedCycles.renameLifetimes σ hs.2⟩
  | substLifetimes hinj hfixes hΓ hΩ =>
      rename_i σ
      subst hΓ; subst hΩ
      exact ⟨hs.1.renameLifetimes σ (LftSubstCompat.of_injective hinj) hfixes hs.2,
        Env.ClosedCycles.renameLifetimes σ hs.2⟩
  | endLifetimes hgroup hendable hΓ hcleanup hno hclosed hmetadata =>
      subst hΓ
      have hend := hcleanup.weak_preservation (weak_hctx (hs.1.killSet hgroup))
      exact ⟨hmetadata.weak_preservation (hend.recontextualize (hs.1.killSet hgroup).tyVarsWf)
        hno hclosed,
        hmetadata.closedCycles hclosed⟩
  | enlargeCyclicSets he hΓ =>
      subst hΓ
      exact Env.ClosedCycles.enlargeCyclicSets he hs
  | renameHidden hinj hfix _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact ⟨hs.1.rename hinj hfix hs.2, hs.2.rename hinj⟩
  | @fold _ _ v v' _ Ω_w U hp hf _ hfr hc _ hw _ hΩ hΓ =>
      subst hΩ hΓ
      have hr := hp.read_at_output
      have hD := hs.1.declsWf
      have hwv := hs.1.read hr
      have hwv' := hf.weak hD hwv
      have hsafe := hp.cycleSafe hs.2 ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      have hchildren : ∀ e, v.childAt e = v'.childAt e := by
        cases hf with
        | value hv hv' =>
            subst hv; subst hv'
            intro e
            cases e with
            | var | deref | loan | bot | cycle | ifThenElse | field => rfl
      have hhead : v.cycleHead = v'.cycleHead := by
        cases hf with
        | value hv hv' =>
            subst hv; subst hv'
            rfl
      have hweak' := hw.weak_runtime_metadata hr hs.1 hwv' (hf.compat_toBC hD hwv) hchildren
        (by
          cases hf with
          | value hv hv' =>
              subst hv; subst hv'
              exact ⟨rfl, rfl⟩)
      exact ⟨(hweak'.killSet (noOutliveFrozen_of_unconstrained hfr hc)).withUp _,
        (hs.2.envWrite hw (hsafe.2.write_sameShape (.base rfl rfl) (.base rfl rfl) hhead hchildren)
          hsafe.1).withUp _⟩
  | @unfold _ π T _ αs θ₀ τs υs ηs γs ζ φ ρ Ω_w U hp _ _ _ hfresh hρ hU hΓ hw hΩ =>
      subst hρ hU hΓ hΩ
      have hD := hs.1.declsWf
      obtain ⟨e, he⟩ := unfold_perm hfresh
      obtain ⟨hΩ, hυ, hr₁, hwv₁, hnew, hlen, hc⟩ :=
        unfold_renamed hD hs.1.bindingsWf hp.read_at_output he
      have hw' := envWrite_of_elems_eq hΩ (hυ ▸ hw)
      have hfrz : (extendUp Γ γs _).frozen = Γ.frozen :=
        Finset.Subset.antisymm (extendUp_frozen_subset _ _ _) hkf.1
      have hΔ : TyVarCtx.WellFormed D Δ (extendUp Γ γs _) :=
        hs.1.tyVarsWf.of_keepsFrozen hkf hfrz
      have hweak₁ := hs.1.rename_to e.injective hΔ hs.2
      have hcc₁ := hs.2.rename e.injective
      have hchildren : ∀ el,
          (Value.adt T 0 false (some (αs.map (fun α => α.map e), renameBC e θ₀)) (τs.map (renameBC e))
            (υs.map (Value.rename e)) (ηs.map e) (ζ.map e) φ).childAt el =
          (Value.adt T 0 true none τs (υs.map (Value.rename e)) [] none false).childAt el := by
        intro el
        cases el with
        | var | deref | loan | bot | cycle | ifThenElse | field => rfl
      exact ⟨(hw'.weak_runtime_metadata hr₁ hweak₁ hnew (unfold_compat_toBC hwv₁ hnew hlen hc)
          hchildren ⟨rfl, rfl⟩).withUp _,
        (Env.ClosedCycles.write_sameShape hcc₁ hr₁ hw' rfl hchildren).withUp _⟩
  | @forgetMutBorrow _ π ℓ β₀ β τ_p_0 τ_p v₀ n Pis γss vs us us' H Ω_w U hp hlenPi hlenγ hH hlenv
      hlenu hlenu' hv₀ hsteps _ _ _ hfr _ hc _ hw hU hΩ hΓ =>
      subst hH hU hΩ hΓ
      have hD := hs.1.declsWf
      have hΔ := hs.1.tyVarsWf
      have hr := hp.read_at_output
      have hw₀ := hs.1.read hr
      have hsafe := hp.cycleSafe hs.2 ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      -- The folds keep the weak invariant, the compatibility of the view and closed cycles.
      obtain ⟨Ω_n, hw_n, hweak_n, hc_n, hcc_n⟩ :=
        forget_folds (fun Ω₁ v => Ω₁.WeakWellFormed D Δ Γ ∧ BC.Compat D v₀.toBC v.toBC ∧
            (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v).ClosedCycles)
          ⟨hs.1, BC.Compat.reflOld rfl, hsafe.2⟩
          (by
            intro Ω₁ Ω₂ v v' u u' Q γs hP hrb hread hfold hwrite hru hwu
            obtain ⟨hweak₁, hc₁, hcc₁⟩ := hP
            have hwv := (hweak₁.read hrb).2.1
            obtain ⟨hhead, hch, -⟩ := foldValue_sameChildren hfold
            exact ⟨foldValue_write_weak hweak₁ hru hfold hwu,
              hc₁.trans (OperandPreservation.write_toBC_compat hwrite hread
                (OperandPreservation.LayoutTree.of_weak hD hΔ hwv)
                (hfold.compat_toBC hD (hweak₁.read hru))),
              hcc₁.write_sameShape (.derefMutBorrow rfl rfl hread)
                (.derefMutBorrow rfl rfl rfl hwrite) hhead hch⟩)
          hr hlenPi hlenγ hlenv hlenu hlenu' hv₀ (fun k hk => (hsteps k hk).2) n le_rfl
      -- Then the borrow is wrapped in the bottom.
      have hr_n := hw_n.readback
      have hwm := hweak_n.read hr_n
      have hτ : (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p v₀).toBC =
          BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC := by
        simp [Value.toBC]
      have hcτ : BC.Compat D (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]).toBC
          (BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC) :=
        hτ ▸ hwm.compat_of_shape hw₀ (by simp [Value.toBC, BC.Ty.shape, hc_n.toShape])
      have hweak' := bot_wrap_weak_preservation hweak_n hr_n (envWrite_override hw_n hw)
        (hτ ▸ hw₀.toBCWF) hcτ
      have hnv : (Value.bot (some (Value.mutBorrow ℓ β₀ (some β) τ_p_0 τ_p vs[n]))
          (BC.Ty.mutBorrow (some (BC.LftVar.free β)) τ_p v₀.toBC)).ClosedCycles := by
        apply Value.ClosedCycles.of_children (by simp)
        intro e c hce
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hce
            subst c
            exact hcc_n
        | var | deref | loan | ifThenElse | cycle | field => simp [Value.childAt] at hce
      have hfrz : ((Γ.kill _).extendConstraints _).frozen = Γ.frozen :=
        Finset.Subset.antisymm
          ((extendConstraints_frozen_subset _ _).trans (kill_frozen_subset _ _))
          hkf.1
      have hΔ' : TyVarCtx.WellFormed D Δ ((Γ.kill _).extendConstraints _) :=
        hs.1.tyVarsWf.of_keepsFrozen hkf hfrz
      exact ⟨(hweak'.recontextualize hΔ').withUp _,
        (hs.2.envWrite hw hnv hsafe.1).withUp _⟩
  | pinDeadMutBorrow hr hsub hw hΓ =>
      subst hΓ
      exact ⟨hs.1.pinDeadMutBorrow hr hw,
        Env.ClosedCycles.write_sameShape hs.2 hr hw rfl (fun e => by cases e <;> rfl)⟩
  | endDeadShrBorrow hr hw hΓ =>
      subst hΓ
      exact ⟨hw.weak_shrBorrow_kill hs.1 hr, Env.ClosedCycles.endDeadShrBorrow hs.2 hr hw⟩

/-- A reveal at any constructor `n` (the renaming `{η⃗ ↦ γ⃗}` of all of `Ω` and the write of
    the constructor application, as in Reorg-Unfold and Eval-Match) is an LLBC
    reorganization under `toLLBC` and keeps the simulation invariant in `extendUp Γ γs U`. -/
theorem reveal_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω_w : Env}
    {Ω_l : LLBC.Env} {π : Path} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty}
    {τs : List BC.Ty} {υs : List Value} {ηs γs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {U : Finset BC.LftConstraint}
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hfresh : BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset)))
    (hU : U = (Ω.rename (renameMap ηs γs)).upConstraints.filter (fun c => c.shorter ∈ γs.toFinset))
    (hw : EnvWrite (Ω.rename (renameMap ηs γs)) π
      (.adt T n true none τs (υs.map (Value.rename (renameMap ηs γs))) [] none false) Ω_w) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧
      EnvToLLBC D Δ (Ω_w.withUp ((Ω.rename (renameMap ηs γs)).upConstraints \ U)) Ω'_l ∧
      LLBC.SimInv D Δ (extendUp Γ γs U)
        (Ω_w.withUp ((Ω.rename (renameMap ηs γs)).upConstraints \ U)) := by
  have hD := hs.1.declsWf
  have hm := ReorgMemory.of_simInv hs
  obtain ⟨e, he⟩ := unfold_perm hfresh
  obtain ⟨hΩ, hυ, hr₁, hwv₁, hnew, hlen, hc⟩ := unfold_renamed hD hs.1.bindingsWf hr he
  have hw' := envWrite_of_elems_eq hΩ (hυ ▸ hw)
  have hEnv₁ := hEnv.rename hm hs.1.bindingsWf e.injective
  have hm₁ := ReorgMemory.rename hD hs.1.tyVarsWf hs.1.bindingsWf e.injective
  obtain ⟨Ω'_l, hreorg, hEnv', -⟩ := value_write_transfer hm₁ hEnv₁ hr₁ hw' hwv₁.toBC_closed
    hnew.toBC_closed (BC.Compat.toShape (unfold_compat_toBC hwv₁ hnew hlen hc))
    (fun hv => ⟨_, unfold_toLLBC hD hwv₁ hlen hc hv, ValueChange.refl D _ _,
      Value.MemoryWf.of_weak hD hs.1.tyVarsWf hnew⟩)
  have hfr_live : ∀ γ ∈ γs, γ ∉ Γ.live := fun γ hγ hlive =>
    hfresh.not_mem hγ (Finset.mem_union_left _ (Finset.mem_union_left _ hlive))
  have hU_sh : ∀ c ∈ U, c.shorter ∈ γs.toFinset := fun c hc => by
    rw [hU] at hc
    exact (Finset.mem_filter.mp hc).2
  have hk : Call.KeepsFrozen Γ (extendUp Γ γs U) := Call.KeepsFrozen.extendUp hfr_live hU_sh
  have hfrz : (extendUp Γ γs U).frozen = Γ.frozen :=
    Finset.Subset.antisymm (extendUp_frozen_subset _ _ _) hk.1
  have hΔ : TyVarCtx.WellFormed D Δ (extendUp Γ γs U) :=
    hs.1.tyVarsWf.of_keepsFrozen hk hfrz
  have hweak₁ := hs.1.rename_to e.injective hΔ hs.2
  have hcc₁ := hs.2.rename e.injective
  have hchildren : ∀ el,
      (Value.adt T n false (some (αs.map (fun α => α.map e), renameBC e θ₀)) (τs.map (renameBC e))
        (υs.map (Value.rename e)) (ηs.map e) (ζ.map e) φ).childAt el =
      (Value.adt T n true none τs (υs.map (Value.rename e)) [] none false).childAt el := by
    intro el
    cases el with
    | var | deref | loan | bot | cycle | ifThenElse | field => rfl
  exact ⟨Ω'_l, hreorg, hEnv'.withUp _,
    (hw'.weak_runtime_metadata hr₁ hweak₁ hnew (unfold_compat_toBC hwv₁ hnew hlen hc)
      hchildren ⟨rfl, rfl⟩).withUp _,
    (Env.ClosedCycles.write_sameShape hcc₁ hr₁ hw' rfl hchildren).withUp _⟩

private theorem reorg_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {s t : BC.LftCtx × Env}
    (he : Relation.ReflTransGen (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t)
    (hw : LLBC.SimInv D Δ s.1 s.2) : LLBC.SimInv D Δ t.1 t.2 := by
  induction he with
  | refl => exact hw
  | tail hprefix hlast ih => exact direct_weak_preservation hlast ih

theorem reorg_steps_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {s t : BC.LftCtx × Env}
    (he : Relation.ReflTransGen (fun s t : BC.LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t) :
    ∀ {Ω_l : LLBC.Env}, ReorgMemory D Δ s.2 → EnvToLLBC D Δ s.2 Ω_l →
      LLBC.SimInv D Δ s.1 s.2 →
      ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ t.2 Ω'_l ∧ ReorgMemory D Δ t.2 := by
  induction he with
  | refl => intro Ω_l hm hEnv hweak; exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | tail hprefix hlast ih =>
      intro Ω_l hm hEnv hweak
      obtain ⟨Λ₁, h₁, hr₁, hm₁⟩ := ih hm hEnv hweak
      have hweak₁ := reorg_weak_preservation hprefix hweak
      obtain ⟨Λ₂, h₂, hr₂, hm₂⟩ := direct_transfer hlast hm₁ hr₁ hweak₁.1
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
    ReorganizationSimulation.reorg_steps_transfer he.toRTG (ReorgMemory.of_simInv hinv) hEnv hinv
  exact ⟨Ω'_l, ht, hr⟩

end BorrowCheck.LLBCA

end
