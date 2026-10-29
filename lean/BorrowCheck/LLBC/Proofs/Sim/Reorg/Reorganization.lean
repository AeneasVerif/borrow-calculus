module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Paths
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Subtyping
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.EndLifetimes
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.Cleanup
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.RuntimeMetadata
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Rehide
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

private theorem extSubtype_refl_seal {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} (τ : BC.Value) :
    BC.ExtSubtype D Δ (BC.ExtLftCtx.ext Γ₀).seal Α m τ τ :=
  .refl rfl rfl (by
    simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden,
      BC.ExtLftCtx.ext])

theorem retag_subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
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

private theorem sequence_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {τ : BC.Value} {ts : List BC.Value}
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

theorem giveback_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ Γ₁ : BC.LftCtx}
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
    {τ_f τ_w : BC.Value} {ts : List BC.Value}
    (hD : D.WellFormed) (hm : (Value.mutLoan vis ℓ α₀ α τ_f ts).MemoryWf D Δ)
    (hr : ToLLBC D Δ (.mutLoan vis ℓ α₀ α τ_f ts) (.mutLoan ℓ τ_w))
    (hΔc : Δ.TypesClosed := by types_closed) :
    (Value.cyclicMutLoan vis ℓ Α_c β τ_f ts).MemoryWf D Δ := by
  have hshape : (Value.mutLoan vis ℓ α₀ α τ_f ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c β τ_f ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Value.shape]
  have hr' : ToLLBC D Δ (.cyclicMutLoan vis ℓ Α_c β τ_f ts) (.cyclicMutLoan ℓ τ_w) := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ, he, hc⟩ := hr
    cases he
    exact .cyclicMutLoan rfl hc rfl
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs ηs he; cases he) hshape hm hr hr'
    (by simp [LLBC.Value.layout])
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true =>
        have h := hm.root.layout.bcWf
        simp only [Value.toBC] at h ⊢
        exact BC.Value.WellFormed.mutLoan_iff.mpr
          ⟨(BC.Value.WellFormed.mutLoan_iff.mp h).1, by simp [BC.LftVar.ClosedIn]⟩
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs ηs he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem cml_drop_memory {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Value} {ts : List BC.Value}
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
    | true => simp [Value.toBC, BC.Value.shape]
  refine ⟨hrel, ?_⟩
  apply Value.MemoryWf.of_shape_layout hD (by intro T tag cons αs ts vs ηs he; cases he) hshape hm hr hrel rfl
  · cases vis with
    | false => simpa only [Value.toBC] using hm.root.layout.bcWf
    | true =>
        have h := hm.root.layout.bcWf
        simp only [Value.toBC] at h ⊢
        exact BC.Value.WellFormed.mutLoan_iff.mpr
          ⟨(BC.Value.WellFormed.mutLoan_iff.mp h).1, by simp [BC.LftVar.ClosedIn]⟩
  · simpa only [Value.AnnotationsWf] using hm.root.annotations
  · intro T tag cons αs ts vs ηs he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u he
    simp [Value.childAt] at he

private theorem mut_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ_p τ_c : BC.Value) :
    BC.Compat D ((BC.Value.mutBorrow α τ_p τ_c).subst Δ.layoutSubst)
      ((BC.Value.mutBorrow β τ_p τ_c).subst Δ.layoutSubst) := by
  simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
  exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)

private theorem shr_lifetime_compat (D : BC.DeclCtx) (Δ : TyVarCtx)
    (α β : Option Lifetime) (τ : BC.Value) :
    BC.Compat D ((BC.Value.shrBorrow α τ).subst Δ.layoutSubst)
      ((BC.Value.shrBorrow β τ).subst Δ.layoutSubst) := by
  simp only [BC.Value.subst, BC.LftVar.map_rename_bind]
  exact .shrBorrow rfl rfl (.refl rfl)

private theorem mutBorrow_wf_relft {D : BC.DeclCtx} {δ : BC.TyVarCtx}
    {α β : Option BC.LftVar} {p c : BC.Value}
    (h : (BC.Value.mutBorrow α p c).WellFormed D δ) (hβ : BC.LftVar.ClosedIn [] β) :
    (BC.Value.mutBorrow β p c).WellFormed D δ := by
  obtain ⟨h₁, h₂, h₃, -⟩ := BC.Value.WellFormed.mutBorrow_iff.mp h
  exact BC.Value.WellFormed.mutBorrow_iff.mpr ⟨h₁, h₂, h₃, hβ⟩

theorem end_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value}
    {ts : List BC.Value} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hto : v_c.toBC = τ_c)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) Ω₁)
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
  have htype : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC :=
    mutBorrow_wf_relft (by simpa only [Value.toBC, hto] using hmb.root.layout.bcWf)
      (by simp [BC.LftVar.ClosedIn])
  have hmemB := Value.MemoryWf.deadMutBorrow (α := none) (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) (ηr₁ := ηr₁) htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁) (.bot τ_b) :=
    .deadMutBorrow rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hCompat.symm) rfl
  have hshapeB : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₁).toBC.shape := by
    simp [Value.toBC, hto, BC.Value.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.mutLoan vis ℓ α₀ α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α'_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Value.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL ?_ hpre hpost
  intro Λ₁ Λ₂ hd hB hL
  exact .mutBorrow hb_l hl_l hd hLayout hB hL

theorem end_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_b π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β α_l : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value}
    {ts : List BC.Value} {v_c v_f : Value} {Α : BC.LftSet}
    (hm : ReorgMemory D Δ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α_l τ_f ts)) (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) Ω₁)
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
  have htype : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC :=
    mutBorrow_wf_relft (by simpa only [Value.toBC] using hmb.root.layout.bcWf)
      (by simp [BC.LftVar.ClosedIn])
  have hmemB := Value.MemoryWf.deadMutBorrow (α := none) (τ_p_0 := τ_p_0) (τ_c_0 := τ_c_0) (ηr₁ := ηr₂) htype
  have hrelB : ToLLBC D Δ (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂) (.bot τ_b) :=
    .deadMutBorrow rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn_b) rfl
  have hshapeB : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC.shape =
      (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c ηr₂).toBC.shape := by
    simp [Value.toBC, BC.Value.shape]
  have htoF := sequence_toBC hs
  have hshapeL : (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f ts).toBC.shape =
      (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC, htoF]
    | true => simp [Value.toBC, htoF, BC.Value.shape]
  apply giveback_transfer hm hEnv hb hl hd hb_l hl_l hπ_b hπ_l hmc hr_c hwb hmemB hrelB
    hshapeB hs hwl hshapeL ?_ hpre hpost
  intro Λ₁ Λ₂ hd hB hL
  exact .cyclicMutBorrowEnd hb_l hl_l hd hB hL

theorem create_cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {π_b : Path} {Pi_l : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {ts : List BC.Value} {v_c v'_c : Value}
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
    | true => simp [Value.toBC, BC.Value.shape]
  have hloanCompat := BC.Compat.ofShape hml.root.layout.bcWf hmemLoan.root.layout.bcWf hloanShape
  have hmc' := Value.MemoryWf.write hm.declsWf hwc hri hmc hmemLoan hloanCompat
  have hcurrent := OperandPreservation.write_toBC_compat hwc hri hmc.layout hloanCompat
  have hheader : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl rfl) (by simpa only [hto] using hcurrent)
  have hnewType := hheader.wf_fwd hm.declsWf (hm.read hb).root.layout.bcWf
  have hnewHeader : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC := by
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

private theorem reserved_disjoint_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Ω Ω₁ Ω' : Env} {Ω_l : LLBC.Env} {π_l π_b : Path} {π_l_l π_b_l : LLBC.Path}
    {vl vb newLoan newBorrow current returned : Value} {wc wl wb : LLBC.Value}
    {ℓ : LoanId} {τ_l : BC.Value} {p : BC.Value} {ts : List BC.Value}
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
theorem enlarge_erase_identity {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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

theorem directEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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
            (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList else .ghost (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList)
          (.mutLoan ℓ τ_l) := by
        have hview : ToLLBC D Δ (.activationMutLoan vis ℓ β₀ β_l f_l ts_l) (.mutLoan ℓ τ_l) :=
          (ToLLBC.mutLoan rfl hAnnL rfl).reservedFutureView
        cases res with
        | false => exact .ghost rfl hview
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
        hseq hwl hwb (.ghost rfl (.mutLoan rfl hAnnL rfl)) (fun h => .mutBorrow rfl h rfl) hown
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
            (.activationCyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l cut) current.hiddenOf.toList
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
      have hbot : (Value.deadMutBorrow none b₀ b p (latestFuture p ps) []).WeakWellFormed D Δ :=
        ⟨hwb.1.trans hlatest.2, hwb.2.1, hlatest.1, hwb.2.2.1, hwb.2.2.2.1, hlatest.2,
          hwb.2.2.2.2.1⟩
      have hcutCompat : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β_b b₀ b p ps).toBC
          (Value.deadMutBorrow none b₀ b p (latestFuture p ps) []).toBC := by
        simp only [Value.toBC]
        exact .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
      have hwcut := hcut.weakWellFormed hm.declsWf hwc hbot hb hcutCompat
      have hbf := Call.compat_layout (Δ := Δ) hm.declsWf hwb.2.1.arityOk hwb.1
      have hbp := Call.compat_layout (Δ := Δ) hm.declsWf hwb.2.2.2.2.1.arityOk
        hlatest.2
      have hcutRel : ToLLBC D Δ (.deadMutBorrow none b₀ b p (latestFuture p ps) [])
          (.bot (.mutBorrow none τ_b τ_b)) := by
        refine .deadMutBorrow rfl ?_ rfl
        simp only [BC.Value.subst]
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
      rename_i π α τ_p_0 τ_p τ_c_0 τ_c _
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadMutBorrow rfl rfl (.deadLe .empty) (extSubtype_refl_seal _) (Chain.refl _))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      exact .deadMutBorrow rfl ((mut_lifetime_compat D Δ none α τ_p τ_c).trans hAnn) rfl
  | deadShrBorrow hr hw =>
      rename_i π α τ₀ τ
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.deadShrBorrow rfl rfl (.deadLe .empty) (extSubtype_refl_seal _))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      exact .deadShrBorrow rfl ((shr_lifetime_compat D Δ none α τ).trans hAnn) rfl
  | shrBorrowKeep hr hd hl hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrBorrow rfl rfl (.deadLe .empty) (extSubtype_refl_seal _))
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
          (Value.deadShrBorrow none τ₀ τ).toBC.shape := by simp [Value.toBC, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, rfl, hAnn⟩ := hv
      have hrel : ToLLBC D Δ (.deadShrBorrow none τ₀ τ) (.bot (.shrBorrow LLBC.erasedLifetime τ_w)) := by
        refine .deadShrBorrow rfl ?_ rfl
        simp only [BC.Value.subst]
        exact .shrBorrow (α := none) (β := LLBC.erasedLifetime) rfl rfl hAnn
      refine ⟨.bot (.shrBorrow LLBC.erasedLifetime τ_w), hrel, ?_,
        Value.MemoryWf.deadShrBorrow ha.2⟩
      refine ⟨by simp [LLBC.Value.layout], ?_⟩
      intro C hc
      exact .shrBorrow (C.read _) (C.write _ _)
  | shrLoan hr hd hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.shrLoan rfl rfl (.deadLe hd) (fun _ => Or.inr (fun _ h => nomatch h))
          (fun _ => Or.inr (Or.inl .empty)) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .shrLoan rfl hv rfl
  | mutBorrowKeep hr hd hl hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.mutBorrow rfl rfl (.deadLe .empty) (extSubtype_refl_seal _) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨wi, rfl, hv⟩ := hv
      exact .mutBorrow rfl hv rfl
  | mutBorrowKill hb hl hd hdead hlife hwb hsrc houter hs hwl =>
      exact end_mutBorrow hm hEnv hb hl hd rfl hwb hs hwl (hweakEnv.read hb).2.1 hweakEnv
        htargetWeak
  | mutBorrowCyclic hb hl hdead hlife hwc hw =>
      exact create_cyclicMutBorrow hm hEnv hb hl hwc rfl hw
  | cyclicMutBorrow hb hl hd hwb hsrc houter hs hwl =>
      exact end_cyclicMutBorrow hm hEnv hb hl hd hwb hs hwl (hweakEnv.read hb).2.2.1 hweakEnv
        htargetWeak
  | cyclicMutBorrowKeep hr hw =>
      rename_i π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c
      -- only the lifetime of the borrow changes: the shape, the LLBC image and the memory
      -- facts of the content are kept
      have hmv := hm.read hr
      have hbc : (BC.Value.mutBorrow β τ_p τ_c).WellFormed D Δ.toBC := by
        simpa only [Value.toBC] using hmv.root.layout.bcWf
      have hparts := BC.Value.WellFormed.mutBorrow_iff.mp hbc
      have hbc' : (BC.Value.mutBorrow none τ_p τ_c).WellFormed D Δ.toBC :=
        BC.Value.WellFormed.mutBorrow_iff.mpr
          ⟨hparts.1, hparts.2.1, hparts.2.2.1, by simp [BC.LftVar.ClosedIn]⟩
      have hshape : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC.shape =
          (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v_c).toBC.shape := by
        simp [Value.toBC, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      refine ⟨w, ?_, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.cyclicMutBorrow hbc' (hmv.read (.cyclicMutBorrow rfl rfl (.base rfl rfl)))⟩
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨τ_w, wi, rfl, hAnn, hi⟩ := hv
      exact .cyclicMutBorrow rfl ((mut_lifetime_compat D Δ none β τ_p τ_c).trans hAnn) hi rfl
  | cyclicMutLoan hr hd hw =>
      rename_i π vis ℓ Α_c α τ_f ts
      have hshape : (Value.cyclicMutLoan vis ℓ Α_c α τ_f ts).toBC.shape =
          (Value.cyclicMutLoan vis ℓ Α_c none τ_f ts).toBC.shape := by
        cases vis with
        | false => simp [Value.toBC]
        | true => simp [Value.toBC, BC.Value.shape]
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
        simp [Value.toBC, hto, BC.Value.shape]
      apply value_write_transfer hm hEnv hr hw (hweakEnv.read hr).toBC_closed
        (htargetWeak.read hw.readback).toBC_closed hshape
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      obtain ⟨w', hv', hc, hm'⟩ := subtyped_sequence_value hm.declsWf hs hmc hv (hweakEnv.read hr).1
      exact ⟨w', .fakeMutLoan rfl hv', hc, hm'.fakeMutLoan⟩
  | fakeMutLoan hr hd hw =>
      have hweak := hweakEnv.read hr
      apply retag_subtype (Γ := .ext Γ) (Α := ∅) (Λ := Ω.loanSet) hm hEnv hr hw
        (.fakeMutLoan rfl rfl (.deadLe hd) (.refl rfl))
      intro w hv
      rw [ToLLBC.cases_iff] at hv
      exact .fakeMutLoan rfl hv
  | enlargeCyclicSets he =>
      exact ⟨Ω_l, .refl rfl, enlarge_erase_identity he hEnv, htargetMemory⟩

theorem reorgEnd_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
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

theorem direct_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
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
        · simp [Value.toBC, BC.Value.shape]
        · simp [Value.toBC, BC.Value.shape]
      · intro w hv
        rw [ToLLBC.cases_iff] at hv
        subst w
        exact ⟨_, .lit rfl rfl, ValueChange.refl D Ω.loanSet _,
          Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf (by trivial)⟩
  | addIfThenElseTrue hf hun hp hc hl ht hw hΓ =>
      apply value_write_transfer hm hEnv hp.read_at_output hw
        (hweak.read hp.read_at_output).toBC_closed
        (Value.WeakWellFormed.toBC_closed (D := D) (Δ := Δ)
          ⟨hweak.read hp.read_at_output, ht, hc, .refl rfl, ht⟩)
        (by simp [Value.toBC, BC.Value.shape])
      intro w hv
      exact ⟨w, .ifThenElse rfl hv, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf
          ⟨hweak.read hp.read_at_output, ht, hc, .refl rfl, ht⟩⟩
  | addIfThenElseFalse hf hun hp hc hl ht hw hΓ =>
      apply value_write_transfer hm hEnv hp.read_at_output hw
        (hweak.read hp.read_at_output).toBC_closed
        (Value.WeakWellFormed.toBC_closed (D := D) (Δ := Δ)
          ⟨hweak.read hp.read_at_output, ht, hc, .refl rfl, ht⟩)
        (by simpa [Value.toBC, BC.Value.shape] using hc.toShape)
      intro w hv
      exact ⟨w, .ifThenElse rfl hv, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf
          ⟨hweak.read hp.read_at_output, ht, hc, .refl rfl, ht⟩⟩
  | subtype hΓ hs hvalid => exact envSubtype_transfer hm hs hEnv hweak.bindingsWf
  | equiv hle hge hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | freshLifetime hf _ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | addConstraint hα hβ hΓ hΩ =>
      subst Ω'
      exact ⟨Ω_l, .refl rfl, hEnv, hm⟩
  | addHiddenConstraint hlive hη hΓ hhcv hΩ =>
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
  | endLifetimes hgroup hhid hendable hΓ hcleanup hno hclosed hmetadata =>
      obtain ⟨Λ, htarget, hrel, hmem⟩ := reorgEnd_transfer hcleanup hm hEnv (hweak.killSet hgroup)
      have ha : Env.AnnotationsWf D Δ.toBC _ := fun hr => (hmem.atRead hr).annotations
      exact ⟨Λ, htarget, Env.EndLifetimes.toLLBC hmem.declsWf ha hmetadata hrel,
        Env.EndLifetimes.memory hmetadata hmem hno⟩
  | enlargeCyclicSets he hΓ =>
      exact directEnd_transfer (.enlargeCyclicSets he) hm hEnv hweak
  | unwrapGhost hΓ hr hdisj hw _ =>
      apply value_write_transfer hm hEnv hr hw (hweak.read hr).toBC_closed
        (by simpa only [Value.toBC] using (hweak.read hr).toBC_closed)
        (by simp only [Value.toBC])
      intro w hv
      have hcw : _ := hweak.read hr
      exact ⟨w, ToLLBC.cases_iff.mp hv, ValueChange.refl D Ω.loanSet w,
        Value.MemoryWf.of_weak hm.declsWf hweak.tyVarsWf (by simpa only [Value.WeakWellFormed] using hcw)⟩
  | renameHidden hη hη' hσ hΓ hΩ =>
      -- TODO(exadt-w3): Reorg-RenameHidden is invisible in LLBC: `σ_nl(Ω)` relates to
      -- the same LLBC environment `Ω_l` (`EnvToLLBC` and `ReorgMemory` are stable under
      -- the non-lifetime-erasing renaming `Env.substLifetimesNL σ`, as under
      -- `Env.substLifetimes σ` for Reorg-SubstLifetimes).
      sorry
  | subtypeExists _ _ _ _ _ _ hrehide _ hsub _ _ _ _ _ =>
      exact envSubtype_transfer (hrehide.reorgMemory hweak) hsub (hrehide.toLLBC hEnv)
        (hrehide.weak_bindings hweak.declsWf hweak.bindingsWf)

theorem symbolic_write_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {s : SymbolId}
    {q : Option (SymbolId × Bool)} {lv : Literal}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π (.lit q lv))
    (hw : EnvWrite Ω π (.lit (some (s, true)) lv) Ω') : Ω'.WeakWellFormed D Δ Γ := by
  have hD := hs.declsWf
  have hnew : (Value.lit (some (s, true)) lv).WeakWellFormed D Δ := by trivial
  have hshape : (Value.lit q lv).toBC.shape =
      (Value.lit (some (s, true)) lv).toBC.shape := by
    cases q with
    | none => simp [Value.toBC, BC.Value.shape]
    | some tag =>
        obtain ⟨s₀, visible⟩ := tag
        cases visible with
        | false => simp [Value.toBC, BC.Value.shape]
        | true => simp [Value.toBC, BC.Value.shape]
  have hc := BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC
    (hs.read hr).toBC_closed hnew.toBC_closed hshape
  apply hw.weak_runtime_metadata hr hs hnew hc
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | ifThenElse | field => rfl
  · exact ⟨rfl, rfl⟩

private def ConditionalPath (cut source target : Path) : Prop :=
  (¬ cut.IsPrefix source ∧ target = source) ∨
    ∃ Q : PathElems, source = cut ++ Q ∧ target = cut ++ (.ifThenElse :: Q)

private theorem ConditionalPath.functional {cut source target target' : Path}
    (h : ConditionalPath cut source target) (h' : ConditionalPath cut source target') :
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
    {Γ : BC.LftCtx} {Ω Ω' : Env} {cut : Path} {s : SymbolId}
    {b : Bool} {v : Value} {τ : BC.Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω cut v)
    (hw : EnvWrite Ω cut (.ifThenElse s b v τ τ) Ω')
    (ht : τ.WellFormed D Δ.toBC) (hc : BC.Compat D v.toBC τ) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hD := hs.declsWf
  have hnew : (Value.ifThenElse s b v τ τ).WeakWellFormed D Δ :=
    ⟨hs.read hr, ht, hc, .refl rfl, ht⟩
  have hshape : v.toBC.shape = (Value.ifThenElse s b v τ τ).toBC.shape := by
    cases b with
    | false => simpa [Value.toBC, BC.Value.shape] using hc.toShape
    | true => simp [Value.toBC, BC.Value.shape]
  have hcompat := BC.Compat.ofShapeRec (hs.read hr).toBC hnew.toBC
    (hs.read hr).toBC_closed hnew.toBC_closed hshape
  have hbindings := hw.weak_bindings hs.declsWf hs.bindingsWf hnew hr hcompat
  apply hs.relocate_heads hbindings (ConditionalPath cut)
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

private def GhostPath (cut source target : Path) : Prop :=
  (¬ cut.IsPrefix source ∧ target = source) ∨
    ∃ Q : PathElems, source = cut ++ (.loan :: Q) ∧ target = cut ++ Q

private theorem GhostPath.functional {cut source target target' : Path}
    (h : GhostPath cut source target) (h' : GhostPath cut source target') :
    target = target' := by
  rcases h with ⟨hn, he⟩ | ⟨Q, hs, ht⟩
  · rcases h' with ⟨hn', he'⟩ | ⟨Q, hs, ht⟩
    · exact he.trans he'.symm
    · exact (hn (hs ▸ ⟨rfl, List.prefix_append _ _⟩)).elim
  · rcases h' with ⟨hn, he⟩ | ⟨Q', hs', ht'⟩
    · exact (hn (hs ▸ ⟨rfl, List.prefix_append _ _⟩)).elim
    · have he := congrArg Path.projs (hs.symm.trans hs')
      have hQ : Q = Q' := List.cons_injective (List.append_cancel_left he)
      subst Q'
      exact ht.trans ht'.symm

/-- Reorg-UnwrapGhost keeps weak well-formedness: the content of the ghost holder replaces it,
    every loan or borrow head moves from `cut ++ (loan :: Q)` to `cut ++ Q`. -/
theorem ghost_unwrap_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {cut : Path} {v : Value} {ηs : List Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω cut (.ghost v ηs))
    (hw : EnvWrite Ω cut v Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hg : (Value.ghost v ηs).WeakWellFormed D Δ := hs.read hr
  have hnew : v.WeakWellFormed D Δ := hg
  have hcompat : BC.Compat D (Value.ghost v ηs).toBC v.toBC := by
    simp only [Value.toBC]
    exact .refl rfl
  have hbindings := hw.weak_bindings hs.declsWf hs.bindingsWf hnew hr hcompat
  apply hs.relocate_heads hbindings (GhostPath cut)
  · intro π u hu hhead
    by_cases hunder : cut.IsPrefix π
    · obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hunder.2
      have hπ : π = cut ++ Q := congrArg₂ Path.mk hunder.1.symm hQ
      subst π
      obtain ⟨mid, hmid, hchild⟩ := hu.split
      have he := hmid.det hr
      subst mid
      cases Q with
      | nil =>
          have he := hchild.det (.base rfl rfl)
          subst u
          simp [Value.loanId, Value.mutBorrowId] at hhead
      | cons e Q =>
          obtain ⟨child, hc, hrest⟩ := Read.cons_iff.mp hchild
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst child
              exact ⟨cut ++ Q, u, hw.readback.append hrest, .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
          | var | deref | ifThenElse | bot | cycle | field =>
              simp [Value.childAt] at hc
    · obtain ⟨u', hu', hloan, hborrow⟩ :=
        hw.weak_heads_outside hs.declsWf hs.tyVarsWf hbindings hr hcompat hu hunder
      exact ⟨π, u', hu', .inl ⟨hunder, rfl⟩, hloan, hborrow⟩
  · intro ρ u hu hhead
    rcases hw.read_cases hu with ⟨hd, hold⟩ | ⟨Q, he, hread⟩ |
      ⟨Q, he, hn, old, hold, hwrite⟩
    · exact ⟨ρ, u, hold, .inl ⟨hd.1, rfl⟩, rfl, rfl⟩
    · subst ρ
      exact ⟨cut ++ (.loan :: Q), u, hr.append (Read.cons_iff.mpr ⟨v, rfl, hread⟩),
        .inr ⟨Q, rfl, rfl⟩, rfl, rfl⟩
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
    exact (GhostPath.functional hR hR').symm

/-- Closed cycles transport along a relation of paths which maps every cyclic head to one
    with the same identity and preserves the `cycle`/`loan` prefix relations of the pairs. -/
private theorem Env.ClosedCycles.relocate {Ω Ω' : Env} (hc : Ω.ClosedCycles)
    (R : Path → Path → Prop)
    (hfwd : ∀ {π v}, EnvRead Ω π v → v.cycleHead ≠ none →
      ∃ ρ w, EnvRead Ω' ρ w ∧ R π ρ ∧ w.cycleHead = v.cycleHead)
    (hback : ∀ {ρ w}, EnvRead Ω' ρ w → w.cycleHead ≠ none →
      ∃ π v, EnvRead Ω π v ∧ R π ρ ∧ w.cycleHead = v.cycleHead)
    (hpre : ∀ {π π' ρ ρ' : Path} {e : PathElem}, R π ρ → R π' ρ' →
      Path.IsPrefix (π ++ [e]) π' → Path.IsPrefix (ρ ++ [e]) ρ') :
    Ω'.ClosedCycles := by
  constructor
  · intro π_l vis ℓ A α τ_f τs hx
    obtain ⟨π₀, y, hy, hR, hhy⟩ := hback hx (by simp [Value.cycleHead])
    obtain ⟨vis', α', f', ts', rfl⟩ := Value.cycleHead_cml (by rw [← hhy]; rfl)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hpb⟩ := hc.1 hy
    obtain ⟨ρ_b, z, hz, hRb, hhz⟩ := hfwd hb (by simp [Value.cycleHead])
    obtain ⟨β', p'₀, p', c'₀, c', v', rfl⟩ := Value.cycleHead_cmb (by rw [hhz]; rfl)
    exact ⟨ρ_b, β', p'₀, p', c'₀, c', v', hz, hpre hRb hR hpb⟩
  · intro π_b ℓ A β₀ β_b τ_b_0 τ_b τ_p τs hx
    obtain ⟨π₀, y, hy, hR, hhy⟩ := hback hx (by simp [Value.cycleHead])
    obtain ⟨β, f₀, f, p, ts, rfl⟩ := Value.cycleHead_crb (by rw [← hhy]; rfl)
    obtain ⟨π_l, vis, β', τ_f, τs', v_c, hl, hpl⟩ := hc.2 hy
    obtain ⟨ρ_l, z, hz, hRl, hhz⟩ := hfwd hl (by simp [Value.cycleHead])
    obtain ⟨vis'', β'', f'', ts'', v'', rfl⟩ := Value.cycleHead_crl (by rw [hhz]; rfl)
    exact ⟨ρ_l, vis'', β'', f'', ts'', v'', hz, hpre hRl hR hpl⟩

private theorem GhostPath.isPrefix {cut π π' ρ ρ' : Path} {e : PathElem}
    (hR : GhostPath cut π ρ) (hR' : GhostPath cut π' ρ')
    (hp : Path.IsPrefix (π ++ [e]) π') : Path.IsPrefix (ρ ++ [e]) ρ' := by
  obtain ⟨hpos, hproj⟩ := hp
  change π.pos = π'.pos at hpos
  change π.projs ++ [e] <+: π'.projs at hproj
  rcases hR with ⟨hn, hρ⟩ | ⟨Q, hπ, hρ⟩
  · subst ρ
    rcases hR' with ⟨_, hρ'⟩ | ⟨Q', hπ', hρ'⟩
    · subst ρ'
      exact ⟨hpos, hproj⟩
    · subst π' ρ'
      refine ⟨hpos, ?_⟩
      change π.projs ++ [e] <+: cut.projs ++ Q'
      change π.projs ++ [e] <+: cut.projs ++ (PathElem.loan :: Q') at hproj
      change π.pos = cut.pos at hpos
      rcases List.prefix_or_prefix_of_prefix hproj (List.prefix_append _ _) with h | h
      · exact h.trans (List.prefix_append _ _)
      · by_cases hc : cut.projs <+: π.projs
        · exact (hn ⟨hpos.symm, hc⟩).elim
        · have hlen : cut.projs.length = π.projs.length + 1 := by
            have h₁ := h.length_le
            have h₂ : ¬ cut.projs.length ≤ π.projs.length := by
              intro hle
              exact hc (List.prefix_of_prefix_length_le h (List.prefix_append _ _) hle)
            simp only [List.length_append, List.length_singleton] at h₁
            omega
          have heq : cut.projs = π.projs ++ [e] :=
            h.eq_of_length (by simp [hlen])
          rw [heq]
          exact List.prefix_append _ _
  · subst π ρ
    rcases hR' with ⟨hn', hρ'⟩ | ⟨Q', hπ', hρ'⟩
    · subst ρ'
      refine (hn' ⟨hpos, ?_⟩).elim
      change cut.projs ++ (PathElem.loan :: Q) ++ [e] <+: π'.projs at hproj
      exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans hproj)
    · subst π' ρ'
      refine ⟨hpos, ?_⟩
      change cut.projs ++ Q ++ [e] <+: cut.projs ++ Q'
      change cut.projs ++ (PathElem.loan :: Q) ++ [e] <+: cut.projs ++ (PathElem.loan :: Q')
        at hproj
      simp only [List.append_assoc, List.cons_append, List.prefix_append_right_inj,
        List.cons_prefix_cons, true_and] at hproj ⊢
      exact hproj

/-- Reorg-UnwrapGhost keeps closed cycles: the cyclic heads under the holder move from
    `cut ++ (loan :: Q)` to `cut ++ Q`, the others keep their path. -/
private theorem ghost_unwrap_closedCycles {Ω Ω' : Env} {cut : Path} {v : Value}
    {ηs : List Lifetime} (hc : Ω.ClosedCycles) (hr : EnvRead Ω cut (.ghost v ηs))
    (hw : EnvWrite Ω cut v Ω') : Ω'.ClosedCycles := by
  apply Env.ClosedCycles.relocate hc (GhostPath cut)
  · intro π u hu hhead
    by_cases hunder : cut.IsPrefix π
    · obtain ⟨Q, hQ⟩ := PathElems.isPrefix_exists_append hunder.2
      have hπ : π = cut ++ Q := congrArg₂ Path.mk hunder.1.symm hQ
      subst π
      obtain ⟨mid, hmid, hchild⟩ := hu.split
      have he := hmid.det hr
      subst mid
      cases Q with
      | nil =>
          have he := hchild.det (.base rfl rfl)
          subst u
          simp [Value.cycleHead] at hhead
      | cons e Q =>
          obtain ⟨child, hch, hrest⟩ := Read.cons_iff.mp hchild
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hch
              subst child
              exact ⟨cut ++ Q, u, hw.readback.append hrest, .inr ⟨Q, rfl, rfl⟩, rfl⟩
          | var | deref | ifThenElse | bot | cycle | field =>
              simp [Value.childAt] at hch
    · rcases (hw.reverse hr).read_cases hu with ⟨_, hold⟩ | ⟨S, he, _⟩ |
        ⟨S, _, hS, old, hold, hwrite⟩
      · exact ⟨π, u, hold, .inl ⟨hunder, rfl⟩, rfl⟩
      · exact (hunder ⟨by rw [he]; rfl, by rw [he]; exact List.prefix_append _ _⟩).elim
      · exact ⟨π, old, hold, .inl ⟨hunder, rfl⟩, hwrite.cycleHead_eq hS⟩
  · intro ρ u hu hhead
    rcases hw.read_cases hu with ⟨hd, hold⟩ | ⟨Q, he, hread⟩ |
      ⟨Q, he, hn, old, hold, hwrite⟩
    · exact ⟨ρ, u, hold, .inl ⟨hd.1, rfl⟩, rfl⟩
    · subst ρ
      exact ⟨cut ++ (.loan :: Q), u, hr.append (Read.cons_iff.mpr ⟨v, rfl, hread⟩),
        .inr ⟨Q, rfl, rfl⟩, rfl⟩
    · have houtside : ¬ cut.IsPrefix ρ := by
        intro hp
        have hlen := List.IsPrefix.length_le hp.2
        have heq := congrArg (fun p : Path => p.projs.length) he
        change cut.projs.length = (ρ.projs ++ Q).length at heq
        simp only [List.length_append] at heq
        have hnon := List.length_pos_iff.mpr hn
        omega
      exact ⟨ρ, old, hold, .inl ⟨houtside, rfl⟩, (hwrite.cycleHead_eq hn).symm⟩
  · intro π π' ρ ρ' e hR hR' hp
    exact GhostPath.isPrefix hR hR' hp

/-- An ordering transports along a context which entails every stored constraint and keeps
    the dead lifetimes dead. -/
private theorem lftLe_of_constraints_dead {Γ Γ' : BC.LftCtx}
    (hc : ∀ c ∈ Γ.constraints, BC.LftLe Γ' (some c.shorter) (some c.longer))
    (hd : ∀ α, α ∉ Γ.live → α ∉ Γ'.live) {a b : Option Lifetime} (h : BC.LftLe Γ a b) :
    BC.LftLe Γ' a b := by
  induction h with
  | refl he => exact .refl he
  | assum hc' => exact hc _ hc'
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd' =>
      cases hd' with
      | mem hn => exact .deadLe (.mem (hd _ hn))
      | empty => exact .deadLe .empty

/-- Reorg-Subtype-Exists keeps every constraint of `Γ` derivable in the record context. -/
private theorem subtypeExists_kept_constraint {Γ Γ'' : LftCtx} {Α Β : Finset Lifetime}
    {C C_H : Finset BC.LftConstraint}
    (hrec : Γ''.IsRecord Γ.live Γ.frozen
      (Γ.constraints.filter (fun c => c.longer ∉ Β ∧ (c.shorter = c.longer → c.shorter ∉ Α))
        ∪ C ∪ C_H)
      ((Γ.hidden \ Β) ∪ Α))
    (hle : ∀ c ∈ Γ.constraints, c.longer ∈ Β → BC.LftLe Γ'' (some c.shorter) (some c.longer))
    {c : BC.LftConstraint} (hc : c ∈ Γ.toLftCtx.constraints) :
    BC.LftLe Γ''.toLftCtx (some c.shorter) (some c.longer) := by
  by_cases hβ : c.longer ∈ Β
  · exact hle c hc hβ
  · by_cases hrefl : c.shorter = c.longer
    · exact .refl (congrArg some hrefl)
    · apply BC.LftLe.assum
      rw [hrec.2.2.1]
      simp only [Finset.mem_union, Finset.mem_filter]
      exact .inl (.inl ⟨hc, hβ, fun h => (hrefl h).elim⟩)

theorem direct_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω Ω' : Env} (he : DirectReorg D Δ Γ Ω Γ' Ω')
    (hs : LLBC.SimInv D Δ Γ Ω) : LLBC.SimInv D Δ Γ' Ω' := by
  cases he with
  | freshSymbolic hf hp hq hw hΓ =>
      subst hΓ
      have hsafe := hp.cycleSafe hs.2
        ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      exact ⟨symbolic_write_weak_preservation hs.1 hp.read_at_output hw,
        hs.2.envWrite hw .lit hsafe.1⟩
  | addIfThenElseTrue hf hun hp hc hl ht hw hΓ
  | addIfThenElseFalse hf hun hp hc hl ht hw hΓ =>
      subst hΓ
      have hsafe := hp.cycleSafe hs.2
        ⟨(by intro h; cases h), (by intro α h; cases h)⟩
      exact ⟨conditional_write_weak_preservation hs.1 hp.read_at_output hw ht hc,
        hs.2.envWrite hw hsafe.2.ifThenElse hsafe.1⟩
  | subtype hΓ hsub hvalid =>
      subst hΓ
      exact ⟨hsub.weak_preservation hs.1, hsub.closedCycles hs.2⟩
  | equiv hle hge hΩ => subst hΩ; exact ⟨hs.1.mono hle.1, hs.2⟩
  | freshLifetime hfresh _ hΓ hΩ =>
      subst hΓ; subst hΩ
      exact ⟨hs.1.recontextualize (hs.1.tyVarsWf.addLive hfresh), hs.2⟩
  | addConstraint hα hβ hΓ hΩ =>
      rename_i α β
      subst hΓ; subst hΩ
      have hα' := (Finset.mem_sdiff.mp hα).1
      have hβ' := (Finset.mem_sdiff.mp hβ).1
      have hctx := BC.Ctx.Le.addConstraint ⟨α, β⟩ hα' hβ'
      have hle : Γ.toLftCtx.Le (Γ.toLftCtx.addConstraint ⟨α, β⟩ hα' hβ') :=
        ⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx.lftLe h⟩
      exact ⟨hs.1.mono hle, hs.2⟩
  | addHiddenConstraint hlive hη hΓ hhcv hΩ =>
      rename_i «λ» η
      subst hΓ; subst hΩ
      have hlv := (Finset.mem_sdiff.mp hlive).1
      have hη' := Γ.hiddenLive hη
      have hctx := BC.Ctx.Le.addConstraint ⟨«λ», η⟩ hlv hη'
      have hle : Γ.toLftCtx.Le (Γ.toLftCtx.addConstraint ⟨«λ», η⟩ hlv hη') :=
        ⟨fun _ h => h, fun _ h => h, fun _ _ h => hctx.lftLe h⟩
      exact ⟨hs.1.mono hle, hs.2⟩
  | collapseLifetimes hmap heq hnot hfixed hΓ hΩ =>
      rename_i σ α β
      rw [hΓ.1]; subst hΩ
      have hfixes : ∀ γ ∈ Γ.frozen, σ γ = γ := by
        intro γ hγ
        exact hfixed γ (fun he => hnot (he ▸ hγ))
      exact ⟨hs.1.renameLifetimes σ (LftSubstCompat.of_collapse hmap heq hfixed) hfixes
        hs.2, Env.ClosedCycles.renameLifetimes σ hs.2⟩
  | substLifetimes hinj hfixes hΓ hΩ =>
      rename_i σ
      rw [hΓ.1]; subst hΩ
      exact ⟨hs.1.renameLifetimes σ (LftSubstCompat.of_injective hinj) hfixes hs.2,
        Env.ClosedCycles.renameLifetimes σ hs.2⟩
  | endLifetimes hgroup hhid hendable hΓ hcleanup hno hclosed hmetadata =>
      subst hΓ
      exact ⟨hmetadata.weak_preservation (hcleanup.weak_preservation (hs.1.killSet hgroup))
        hno hclosed, hmetadata.closedCycles hclosed⟩
  | enlargeCyclicSets he hΓ =>
      subst hΓ
      exact Env.ClosedCycles.enlargeCyclicSets he hs
  | unwrapGhost hΓ hr hdisj hw _ =>
      subst hΓ
      exact ⟨ghost_unwrap_weak_preservation hs.1 hr hw, ghost_unwrap_closedCycles hs.2 hr hw⟩
  | renameHidden hη hη' hσ hΓ hΩ =>
      -- TODO(exadt-w3): Reorg-RenameHidden preserves the LLBC simulation invariant:
      -- weak well-formedness and closed cycles of `σ_nl(Ω)` in the renamed context
      -- `Γ'` (`σ` swaps the hidden or dead `η` with a fresh `η'`, `LftCtx.IsSubst σ Γ Γ'`).
      sorry
  | subtypeExists hΑ hΑf hΑc hΒ hC hCH hrehide hΓ₁ hsub hrec hle hvalid hhw hΓ' =>
      subst hΓ'
      have hweak := hsub.weak_preservation (hrehide.weakWellFormed hs.1)
      have hctx : Γ.toLftCtx.Le Γ'.toLftCtx := by
        refine ⟨fun α hα => by rw [BC.LftLive, hrec.1]; exact hα,
          fun α hα => by rw [hrec.2.1]; exact hα, ?_⟩
        intro a b hab
        exact lftLe_of_constraints_dead (fun c hc => subtypeExists_kept_constraint hrec hle hc)
          (fun α hα hα' => hα (hrec.1 ▸ hα')) hab
      exact ⟨hweak.mono hctx, hsub.closedCycles (hrehide.closedCycles hs.2)⟩

private theorem reorg_weak_preservation {D : BC.DeclCtx} {Δ : TyVarCtx}
    {s t : LftCtx × Env}
    (he : Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t)
    (hw : LLBC.SimInv D Δ s.1 s.2) : LLBC.SimInv D Δ t.1 t.2 := by
  induction he with
  | refl => exact hw
  | tail hprefix hlast ih => exact direct_weak_preservation hlast ih

theorem reorg_steps_transfer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {s t : LftCtx × Env}
    (he : Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t) :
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
theorem Reorg.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : Reorg D Δ Γ Ω_r Γ' Ω'_r) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω'_r Ω'_l := by
  obtain ⟨Ω'_l, ht, hr, hm⟩ :=
    ReorganizationSimulation.reorg_steps_transfer he (ReorgMemory.of_simInv hinv) hEnv hinv
  exact ⟨Ω'_l, ht, hr⟩

end BorrowCheck.LLBCA

end
