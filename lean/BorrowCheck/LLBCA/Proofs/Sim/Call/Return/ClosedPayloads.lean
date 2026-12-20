module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteSame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargeBack
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EnvRead.var_payload_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) (hclosed : Ω.ClosedCycles)
    {π : Path} {name : String} {payload : Value}
    (hvar : EnvRead Ω π (.var name payload)) : payload.ClosedCycles := by
  obtain ⟨Α, hlocal⟩ := hwf.wellFormed_read_hctx hvar
  obtain ⟨τ, hlookup, hpw, htype, hpf, htw, hforget⟩ := hlocal
  constructor
  · intro Q vis ℓ A α f ts hr
    exact (hpf.read hr).elim
  · intro Q ℓ A β₀ β_b f_b₀ f_b p ts_b hb
    have hbr := hvar.append (.var rfl rfl hb)
    obtain ⟨π_l, vis, β_l, f_l, ts_l, current, hl, hpre⟩ := hclosed.2 hbr
    have hparity : Ω.CyclicResPairsUnderVar := hwf.cyclicResPairsUnderVar_of_closed hclosed
    have hvl : PathElem.var ∈ π_l.projs :=
      (hparity hl hbr).mpr (List.mem_append_right _ (List.mem_cons_self ..))
    have hrootPre : π.IsPrefix π_l := by
      have hbpre : π.IsPrefix (π ++ (.var :: Q)) :=
        ⟨rfl, ⟨.var :: Q, rfl⟩⟩
      have hlpre : π_l.IsPrefix (π ++ (.var :: Q)) :=
        ⟨hpre.1, (List.prefix_append _ _).trans hpre.2⟩
      have hpos := hbpre.1.trans hlpre.1.symm
      refine ⟨hpos, ?_⟩
      rcases List.prefix_or_prefix_of_prefix hbpre.2 hlpre.2 with hp | hp
      · exact hp
      · exact (hwf.no_nested_var hvar (hp.subset hvl)).elim
    obtain ⟨R, hR, hread⟩ := hvar.read_of_prefix hl hrootPre
    cases hread with
    | base hp he => cases he
    | var hv hp hi =>
        cases hv
        refine ⟨_, vis, β_l, f_l, ts_l, current, hi, ?_⟩
        have hpre' := hpre.2
        change π_l.projs ++ [PathElem.loan] <+: π.projs ++ (.var :: Q) at hpre'
        rw [hR, hp, List.append_assoc] at hpre'
        have hcancel := (List.prefix_append_right_inj π.projs).mp hpre'
        simpa only [List.cons_append, List.cons_prefix_cons, true_and] using hcancel
    | derefBox hv | derefMutBorrow hv
    | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
    | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv
    | bot hv | deadShrBorrow hv | deadMutBorrow hv
    | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

theorem EnvRead.cyclicResBorrow_no_var_of_disjoint_closed_payloads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b_0 f_b p : BC.Ty} {ts_l ts_b : List BC.Ty}
    {current : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
    (hd : π_l.Disjoint π_b) : PathElem.var ∉ π_b.projs := by
  intro hm
  cases hb with
  | base hlook hi =>
      obtain ⟨Q, R, name, payload, hroot, hinside, he⟩ := hi.var_ancestor hm
      have hvar : EnvRead Ω ⟨π_b.pos, Q⟩ (.var name payload) := .base hlook hroot
      obtain ⟨P, vis', β', f', ts', current', hloan, hp⟩ := (hclosed hvar).2 hinside
      have hlo := hvar.append (.var rfl rfl hloan)
      have heq := hwf.loanUnique hl hlo rfl rfl
      apply hd.1
      rw [← heq]
      refine ⟨rfl, ?_⟩
      change Q ++ (.var :: P) <+: π_b.projs
      rw [he, List.prefix_append_right_inj]
      apply List.cons_prefix_cons.mpr
      exact ⟨rfl, (List.prefix_append _ _).trans hp⟩

theorem Write.var_payload_property {v w new : Value} {Q : PathElems}
    {P : Value → Prop}
    (hprop : ∀ payload ∈ Call.varPayloads v, P payload)
    (hw : Write v Q new w)
    (hn : PathElem.var ∉ Q)
    (hnew : ∀ payload ∈ Call.varPayloads new, P payload) :
    ∀ payload ∈ Call.varPayloads w, P payload := by
  have henv : ∀ {ρ name payload},
      EnvRead (Env.consAnon v ⟨[], ∅⟩) ρ (.var name payload) → P payload := by
    intro ρ name payload hv
    cases hv with
    | base hl hi =>
        cases he : ρ.pos with
        | zero =>
            simp only [Env.lookup, Env.bindings_consAnon, he,
              List.getElem?_cons_zero, Option.map_some] at hl
            cases hl
            exact hprop _ (Call.read_var_mem_payloads hi)
        | succ i => simp [Env.lookup, he, Env.consAnon, Env.bindings] at hl
  have hwenv : EnvWrite (Env.consAnon v ⟨[], ∅⟩) ⟨0, Q⟩ new (Env.consAnon w ⟨[], ∅⟩) :=
    .base rfl hw rfl
  intro payload hp
  obtain ⟨name, R, hi⟩ := Call.mem_payloads_read w hp
  exact hwenv.var_payload_property henv hn hnew (EnvRead.base (π := ⟨0, R⟩) rfl hi)

/-- Ending the lifetime of a hidden shared loan preserves frozenness. -/
theorem Value.Frozen.hiddenShrLoanEnd {Γ : BC.LftCtx} {v v' : Value} {Q : PathElems}
    {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (hf : v.Frozen Γ) (hr : Read v Q (.shrLoan false ℓ α w))
    (hw : Write v Q (.shrLoan false ℓ none w) v') : v'.Frozen Γ :=
  hf.write hr hw (fun h => ⟨Or.inl rfl, h.2⟩)

/-- Ending the lifetime of a hidden shared loan preserves closed cycles. -/
theorem Value.ClosedCycles.hiddenShrLoanEnd {v v' : Value} {Q : PathElems}
    {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (hc : v.ClosedCycles) (hr : Read v Q (.shrLoan false ℓ α w))
    (hw : Write v Q (.shrLoan false ℓ none w) v') : v'.ClosedCycles :=
  hc.write_sameShape hr hw shrLoan_sameShape.1 shrLoan_sameShape.2

private theorem frozenOpt_hctx {Γ : BC.LftCtx} {Ω : Env}
    {α : Option Lifetime} (h : BC.LftFrozenOpt Γ α) : BC.LftFrozenOpt (Env.hctx Γ Ω) α := by
  cases α with
  | none => exact h
  | some a => exact Env.frozen_subset_hctx Γ Ω h

private theorem frozen_not_dead {Γ : BC.LftCtx} {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (hf : BC.LftFrozenOpt Γ α) : False := by
  match α, hf with
  | some α, hf => exact hd.not_live (Γ.frozenLive hf)

private theorem Write.var_cons_inv' {name : String} {payload n out : Value} {R : PathElems}
    (h : Write (.var name payload) (.var :: R) n out) :
    ∃ payload', out = .var name payload' ∧ Write payload R n payload' := by
  cases h with
  | base hP => cases hP
  | var hv hp ho hi =>
      cases hv
      cases hp
      exact ⟨_, ho, hi⟩
  | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv | cyclicMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv
  | activatedResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv

theorem DirectReorgEnd.var_payload_property_of_closed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {P : Value → Prop}
    (hwf : Env.WellFormed D Δ Γ Ω true) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hparity : Ω.CyclicResPairsUnderVar)
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hstableErase : ∀ {v v' : Value}, P v → v'.eraseCyclicSets = v.eraseCyclicSets →
      v'.ClosedCycles → P v')
    (h : DirectReorgEnd D Δ Γ Ω Ω') :
    ∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload := by
  have step : ∀ {π old new}, EnvRead Ω π old → EnvWrite Ω π new Ω' →
      (¬ old.Frozen Γ) → (∀ payload ∈ Call.varPayloads new, P payload) →
      ∀ {ρ name payload}, EnvRead Ω' ρ (.var name payload) → P payload := by
    intro π old new hr hw hn hnew
    exact hw.var_payload_property hp (hvf.envRead_no_var hr hn) hnew
  intro ρ name payload
  cases h with
  | deadMutBorrow hr hw =>
      rename_i inner
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      cases inner with
      | none =>
          exact step hr hw (fun hf => frozen_not_dead hlocal.2.1 (frozenOpt_hctx hf.1)) (by simp [Call.varPayloads])
      | some _ =>
          exact step hr hw (fun hf => frozen_not_dead hlocal.2.1 (frozenOpt_hctx hf.1))
            (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | deadShrBorrow hr hw =>
      rename_i inner
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      cases inner with
      | none =>
          exact step hr hw (fun hf => frozen_not_dead hlocal.1 (frozenOpt_hctx hf.1)) (by simp [Call.varPayloads])
      | some _ =>
          exact step hr hw (fun hf => frozen_not_dead hlocal.1 (frozenOpt_hctx hf.1))
            (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | shrBorrowKeep hr hd hl hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.2.2.1) (by simp [Call.varPayloads])
  | shrBorrowKill hr hd hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.1) (by simp [Call.varPayloads])
  | shrLoan hr hd hw =>
      exact hw.var_payload_property_shrLoanEnd_of_varFrozen hwf hvf hp hstable (frozen_not_dead hd) hr
  | mutBorrowKeep hr hd hl hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.2.1)
        (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | pinnedMutBorrowReset hr hd hw =>
      exact step hr hw (fun hf => hf.1.elim)
        (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | mutBorrowKill hb hl hd hdead hstatus hwb hs hos hseq hwl =>
      have hbno := hvf.envRead_no_var hb (fun hf => frozen_not_dead hdead hf.1)
      have hlno := hvf.envRead_no_var hl (fun hf => frozen_not_dead hdead hf.1)
      have hp₁ : ∀ {ρ name payload}, EnvRead _ ρ (.var name payload) → P payload :=
        hwb.var_payload_property hp hbno (by simp [Call.varPayloads])
      apply hwl.var_payload_property hp₁ hlno
      intro payload hm
      split at hm
      case isTrue =>
        simp only [Call.varPayloads] at hm
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
      case isFalse =>
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | @mutBorrowCyclic π Q vis ℓ A α₀ α_l α α'_l p₀ p f ts current current' hb hl hd hstatus hw hwb =>
      have hbno := hvf.envRead_no_var hb (fun hf => frozen_not_dead hd hf.1)
      have hi : Read current Q (.mutLoan vis ℓ α₀ α_l f ts) := by
        obtain ⟨root, hroot, hinner⟩ := hl.split
        have he := hb.det hroot
        subst root
        exact hinner.after_child rfl
      have hqno := hvf.read_no_var
        (hb.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hi
        (fun hf => frozen_not_dead hd hf.1)
      have hprop := hw.var_payload_property (by simpa only [Call.varPayloads] using hb.var_payload_property hp)
        hqno (by simp [Call.varPayloads])
      exact hwb.var_payload_property hp hbno (by simpa only [Call.varPayloads] using hprop)
  | pinnedMutBorrowKill hb hl hd hdead hstatus hwb hs hos hseq hwl =>
      have hbno := hvf.envRead_no_var hb (fun hf => hf.1)
      have hlno := hvf.envRead_no_var hl (fun hf => frozen_not_dead hdead hf.1)
      have hp₁ : ∀ {ρ name payload}, EnvRead _ ρ (.var name payload) → P payload :=
        hwb.var_payload_property hp hbno (by simp [Call.varPayloads])
      apply hwl.var_payload_property hp₁ hlno
      intro payload hm
      split at hm
      case isTrue =>
        simp only [Call.varPayloads] at hm
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
      case isFalse =>
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | @pinnedMutBorrowCyclic π Q vis ℓ A α₀ α_l β_c α'_l p₀ p c f ts current current' hb hl hd hstatus
      hw hwb =>
      have hbno := hvf.envRead_no_var hb (fun hf => hf.1)
      have hi : Read current Q (.mutLoan vis ℓ α₀ α_l f ts) := by
        obtain ⟨root, hroot, hinner⟩ := hl.split
        have he := hb.det hroot
        subst root
        exact hinner.after_child rfl
      have hqno := hvf.read_no_var
        (hb.append (.pinnedMutBorrow rfl rfl (.base rfl rfl))) hi
        (fun hf => frozen_not_dead hd hf.1)
      have hprop := hw.var_payload_property (by simpa only [Call.varPayloads] using hb.var_payload_property hp)
        hqno (by simp [Call.varPayloads])
      exact hwb.var_payload_property hp hbno (by simpa only [Call.varPayloads] using hprop)
  | cyclicMutBorrow hb hl hd hwb hs hos hseq hwl =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
      have hbno := hvf.envRead_no_var hb (fun hf => frozen_not_dead hlocal.2.1 (frozenOpt_hctx hf.1))
      have hlno := hvf.envRead_no_var hl (fun hf => hf)
      have hp₁ : ∀ {ρ name payload}, EnvRead _ ρ (.var name payload) → P payload :=
        hwb.var_payload_property hp hbno (by simp [Call.varPayloads])
      apply hwl.var_payload_property hp₁ hlno
      intro payload hm
      split at hm
      case isTrue =>
        simp only [Call.varPayloads] at hm
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
      case isFalse =>
        rw [Call.sequence_varPayloads hseq] at hm
        exact hb.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | cyclicMutBorrowKeep hr hw =>
      have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
      exact step hr hw (fun hf => frozen_not_dead hlocal.2.1 (frozenOpt_hctx hf.1))
        (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | cyclicMutLoan hr hd hw =>
      exact step hr hw (fun hf => hf) (by simp [Call.varPayloads])
  | virtualMutLoan hr hd hstatus hs hos hseq hw =>
      apply step hr hw (fun hf => frozen_not_dead hd hf.1)
      intro payload hm
      simp only [Call.varPayloads] at hm
      rw [Call.sequence_varPayloads hseq] at hm
      exact hr.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | fakeMutLoan hr hd hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.1)
        (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | resLoanKeep hr hd hl hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.2.1)
        (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | resBorrowKeep hr hd hl hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.2.2.2.1) (by simp [Call.varPayloads])
  | cyclicResBorrowKeep hr hd hl hw =>
      exact step hr hw (fun hf => frozen_not_dead hd hf.2.1) (by simp [Call.varPayloads])
  | activatedResLoan hr heα heβ hw =>
      subst_vars
      apply step hr hw
      · intro hf
        have hlocal := Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf
        exact frozen_not_dead hlocal.1 (frozenOpt_hctx hf.1)
      · simpa only [Call.varPayloads] using hr.var_payload_property hp
  | @activatedResBorrow π α α' β β' p f current hr heα heβ hw =>
      subst_vars
      by_cases hvar : PathElem.var ∈ π.projs
      · have hf := hvf.envRead_frozen_of_underVar hr hvar
        have ha : ¬ BC.LftDead Γ α := fun hd => frozen_not_dead hd hf.1
        have hb : ¬ BC.LftDead Γ β := fun hd => frozen_not_dead hd hf.2.1
        simp only [BC.LftCtx.endLft, if_neg ha, if_neg hb] at hw
        have he := Call.write_same hr hw
        subst Ω'
        exact hp
      · exact hw.var_payload_property hp hvar
          (by simpa only [Call.varPayloads] using hr.var_payload_property hp)
  | resBorrowActivate hl hb hdead hd _ _ hseq he_base he₀ hβ hvis he₁ he_future he₂ hwl hwb =>
      subst_vars
      have hlno := hvf.envRead_no_var hl (fun hf => frozen_not_dead hdead hf.1)
      have hbno := hvf.envRead_no_var hb (fun hf => frozen_not_dead hdead hf.1)
      have hp₁ : ∀ {ρ name payload}, EnvRead _ ρ (.var name payload) → P payload :=
        hwl.var_payload_property hp hlno (by
        simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self]
        intro w h
        cases h)
      apply hwb.var_payload_property hp₁ hbno
      intro payload hm
      simp only [apply_ite Call.varPayloads, Call.varPayloads, ite_self] at hm
      rw [Call.sequence_varPayloads hseq] at hm
      exact hl.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | resBorrowCyclic hl hb hd he_base he₀ hw hβ hvis he₁ he_future he₂ hwl =>
      subst_vars
      have hlno := hvf.envRead_no_var hl (fun hf => frozen_not_dead hd hf.1)
      have hqno := hvf.read_no_var
        (hl.append (.resLoan rfl rfl (.base rfl rfl))) hb (fun hf => frozen_not_dead hd hf.1)
      have hprop := hw.var_payload_property (by simpa only [Call.varPayloads] using hl.var_payload_property hp)
        hqno (by simp [apply_ite Call.varPayloads, Call.varPayloads])
      apply hwl.var_payload_property hp hlno
      simpa only [apply_ite Call.varPayloads, Call.varPayloads, ite_self] using hprop
  | cyclicResBorrowMutReturn hl hb hd hw hseq hr hos hseqf heβ hev hwl =>
      subst_vars
      have hlno := hvf.envRead_no_var hl (fun hf => frozen_not_dead hd hf.1)
      have hqno := hvf.read_no_var
        (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hb (fun hf => frozen_not_dead hd hf.1)
      have hprop := hw.var_payload_property (by simpa only [Call.varPayloads] using hl.var_payload_property hp)
        hqno (by simp [Call.varPayloads])
      apply hwl.var_payload_property hp hlno
      intro payload hm
      have he := (Call.sequence_varPayloads hseqf).trans (Call.sequence_varPayloads hseq)
      split at hm
      case isTrue =>
        simp only [Call.varPayloads] at hm
        rw [he] at hm
        exact hprop payload hm
      case isFalse =>
        rw [he] at hm
        exact hprop payload hm
  | @cyclicResBorrow π_l π_b _ vis ℓ A β₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b current out _ Ω₁ _ _ hl
      hb hd _ _ hseq hwl hwb =>
      have hbno := EnvRead.cyclicResBorrow_no_var_of_disjoint_closed_payloads hwf hclosed hl hb hd
      have hlno : PathElem.var ∉ π_l.projs := fun hm => hbno ((hparity hl hb).mp hm)
      have hp₁ : ∀ {ρ name payload}, EnvRead _ ρ (.var name payload) → P payload :=
        hwl.var_payload_property hp hlno (by simp [Call.varPayloads])
      apply hwb.var_payload_property hp₁ hbno
      intro payload hm
      simp only [Call.varPayloads] at hm
      rw [Call.sequence_varPayloads hseq] at hm
      exact hl.var_payload_property hp payload (by simpa only [Call.varPayloads] using hm)
  | enlargeCyclicSets he =>
      intro hv
      obtain ⟨payload₀, hv₀, hpe, hc⟩ := he.var_payload_back hwf hclosed hv
      exact hstableErase (hp hv₀) hpe hc

theorem ReorgEnd.Checked.var_payload_property
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {P : Value → Prop}
    (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hclosed : ∀ {π name payload}, EnvRead Ω π (.var name payload) → payload.ClosedCycles)
    (hp : ∀ {π name payload}, EnvRead Ω π (.var name payload) → P payload)
    (hstable : ∀ {v v' : Value} {Q : PathElems} {ℓ : LoanId} {α : Option Lifetime}
      {w : Value}, P v → Read v Q (.shrLoan false ℓ α w) →
      Write v Q (.shrLoan false ℓ none w) v' → P v')
    (hstableErase : ∀ {v v' : Value}, P v → v'.eraseCyclicSets = v.eraseCyclicSets →
      v'.ClosedCycles → P v') :
    (∀ {π name payload}, EnvRead Ω' π (.var name payload) → payload.ClosedCycles) ∧
      (∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload) := by
  /- `var_frozen` in the trace's context is carried along with the property. -/
  have key : (∀ {π name payload}, EnvRead Ω' π (.var name payload) → payload.ClosedCycles) ∧
      (∀ {π name payload}, EnvRead Ω' π (.var name payload) → payload.Frozen Γ) ∧
      (∀ {π name payload}, EnvRead Ω' π (.var name payload) → P payload) := by
    induction h with
    | refl => exact ⟨hclosed, hvf.envRead, hp⟩
    | tail hprefix hlast ih =>
        have hvfi := Env.VarPayloadsFrozen.of_envRead ih.2.1
        exact ⟨hlast.2.2.1.var_payload_property_of_closed hlast.1 hvfi hlast.2.1 ih.1 ih.1
            Value.ClosedCycles.hiddenShrLoanEnd (fun _ _ hc => hc),
          hlast.2.2.1.var_payload_property_of_closed hlast.1 hvfi hlast.2.1 ih.1 ih.2.1
            Value.Frozen.hiddenShrLoanEnd Value.Frozen.stableErase,
          hlast.2.2.1.var_payload_property_of_closed hlast.1 hvfi hlast.2.1 ih.1 ih.2.2 hstable
            hstableErase⟩
  exact ⟨key.1, key.2.2⟩

end BorrowCheck.LLBCA

end
