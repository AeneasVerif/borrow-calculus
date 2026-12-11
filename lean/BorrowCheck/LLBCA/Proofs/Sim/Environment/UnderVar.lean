module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.BCFieldTypesExists
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarPayloads
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem emptyWf_of_hasType {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed) (hw : v.toBC.WellFormedL D Δ.toBC)
    (ht : HasType D Δ Γ Α v τ) (hτ : τ.WellFormedL D BC.TyVarCtx.empty)
    (hc : v.toBC.Closed := by lcv_close) :
    v.toBC.WellFormedL D BC.TyVarCtx.empty :=
  ((ht.toCompatRec hD hw).wellFormedL_iff hD).mpr hτ

theorem Env.WellFormed.crl_current_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime}
    {τ_f : BC.Ty} {τ_s : List BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τ_s v_c)) :
    CompatType D v_c τ_f := by
  obtain ⟨π_b, β_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrbH hr
  obtain ⟨Α_l, hw_l⟩ := h.wellFormed_read_hctx hr
  obtain ⟨Α_b, hw_b⟩ := h.wellFormed_read_hctx hb
  have hp := hw_b.2.2.2.2.1.baseToLatest
  exact (ht.toCompatRec h.declsWf hw_l.2.2.2.1.toBC).trans
    ((hp.toCompatRec h.declsWf hw_b.2.2.2.2.2.2.1.toL).trans
      (hw_b.2.2.1.symm.trans (hf.toCompatRec h.declsWf hw_b.2.2.2.2.2.1.toL)))

theorem Env.WellFormed.read_emptyWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v w : Value} {P : PathElems}
    (henv : EnvRead Ω π v) (hw : v.toBC.WellFormedL D BC.TyVarCtx.empty)
    (hr : Read v P w) : w.toBC.WellFormedL D BC.TyVarCtx.empty := by
  induction hr generalizing π with
  | base hp he => subst_vars; exact hw
  | @ifThenElse source inner out s b τ_i_0 τ Q P hv hp hi ih =>
      subst_vars
      have hchild := henv.append (.ifThenElse rfl rfl (.base rfl rfl))
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte,
            BC.Ty.WellFormedL.ifThenElse_iff] at hw
          exact ih hchild hw.2.2
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.WellFormedL.ifThenElse_iff] at hw
          exact ih hchild hw.2.1
  | var hv hp hi ih =>
      subst_vars
      simp [Value.toBC, BC.TyVarCtx.empty] at hw
  | derefBox hv hp hi ih =>
      subst_vars
      exact ih (henv.append (.derefBox rfl rfl (.base rfl rfl)))
        (by simpa only [Value.toBC, BC.Ty.WellFormedL.box_iff] using hw)
  | derefMutBorrow hv hp hi ih =>
      subst_vars
      simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at hw
      exact ih (henv.append (.derefMutBorrow rfl rfl (.base rfl rfl))) hw.2.2
  | pinnedMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at hw
      exact ih (henv.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
        (emptyWf_of_hasType h.declsWf hlocal.2.2.2.1.toBC hlocal.2.2.1 hw.2.2)
  | cyclicMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at hw
      exact ih (henv.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        (emptyWf_of_hasType h.declsWf hlocal.2.2.2.1.toBC hlocal.2.2.1 hw.2.2)
  | virtualMutLoan hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      have hs := hlocal.2.2.2.1.baseToLatest
      have hf := ((hs.toCompatRec h.declsWf hlocal.2.2.2.2.2.1.toL).wellFormedL_iff h.declsWf).mpr
        (by simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hw)
      exact ih (henv.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (emptyWf_of_hasType h.declsWf hlocal.1.toBC hlocal.2.2.1 hf)
  | fakeMutLoan hv hp hi ih =>
      subst_vars
      exact ih (henv.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (by simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hw)
  | bot hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      exact ih (henv.append (.bot rfl rfl (.base rfl rfl)))
        ((hlocal.2.1.wellFormedL_iff h.declsWf).mpr
          (by simpa only [Value.toBC, BC.Ty.WellFormedL.bot_iff] using hw))
  | deadMutBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      exact ih (henv.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        ((hlocal.2.2.2.2.2.2.2.2.1.wellFormedL_iff h.declsWf).mpr
          (by simpa only [Value.toBC] using hw))
  | deadShrBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      exact ih (henv.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        ((hlocal.2.2.2.2.2.1.wellFormedL_iff h.declsWf).mpr
          (by simpa only [Value.toBC] using hw))
  | @shrLoan v w inner vis ℓ α Q P hv hp hi ih =>
      subst_vars
      have hchild := henv.append (.shrLoan rfl rfl (.base rfl rfl))
      cases vis with
      | false => exact ih hchild (by simpa only [Value.toBC] using hw)
      | true =>
          exact ih hchild (by simpa only [Value.toBC, BC.Ty.WellFormedL.shrLoan_iff] using hw)
  | @resLoan v w inner res vis ℓ α₀ β₀ α β τ_p τ_f τ_s Q P hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      have hchild := henv.append (.resLoan rfl rfl (.base rfl rfl))
      cases res with
      | true =>
          simp only [Value.toBC, BC.Ty.WellFormedL.resLoan_iff] at hw
          exact ih hchild hw.2.2.2.1
      | false =>
          have hs := hlocal.2.2.2.2.2.2.1.baseToLatest
          have hc := hlocal.2.2.2.2.1.trans (hlocal.2.2.2.2.2.1.trans
            (hs.toCompatRec h.declsWf hlocal.2.2.2.2.2.2.2.2.2.2.1.toL))
          have hlatest : (latestFuture τ_f τ_s).WellFormedL D BC.TyVarCtx.empty := by
            cases vis with
            | false => simpa only [Value.toBC] using hw
            | true => simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hw
          exact ih hchild ((hc.wellFormedL_iff h.declsWf).mpr hlatest)
  | @cyclicResLoan v w inner vis ℓ Α_c β₀ β τ_f τ_s Q P hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      have hs := hlocal.2.2.1.baseToLatest
      have hc := (h.crl_current_compat henv).trans (hs.toCompatRec h.declsWf hlocal.2.2.2.2.2.1.toL)
      have hlatest : (latestFuture τ_f τ_s).WellFormedL D BC.TyVarCtx.empty := by
        cases vis with
        | false => simpa only [Value.toBC] using hw
        | true => simpa only [Value.toBC, BC.Ty.WellFormedL.mutLoan_iff] using hw
      exact ih (henv.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        ((hc.wellFormedL_iff h.declsWf).mpr hlatest)
  | activatedResLoan hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      simp only [Value.toBC, BC.Ty.WellFormedL.resLoan_iff] at hw
      exact ih (henv.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (emptyWf_of_hasType h.declsWf hlocal.2.2.1.toBC hlocal.2.2.2
          (BC.Ty.WellFormedL.mutLoan_iff.mpr hw.2.2.2.2))
  | activatedResBorrow hv hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      simp only [Value.toBC, BC.Ty.WellFormedL.resBorrow_iff] at hw
      exact ih (henv.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (emptyWf_of_hasType h.declsWf hlocal.2.1.toBC hlocal.2.2
          (by simp only [BC.Ty.WellFormedL.mutBorrow_iff]; exact ⟨hw.1.symm, hw.2.2, hw.2.1⟩))
  | fieldTuple hv hget hp hi ih =>
      subst_vars
      obtain ⟨i, he⟩ := List.getElem?_eq_some_iff.mp hget
      subst he
      simp only [Value.toBC, BC.Ty.WellFormedL.tuple_iff] at hw
      exact ih (henv.append (.fieldTuple rfl hget rfl (.base rfl rfl)))
        (hw _ (List.mem_map.mpr ⟨_, List.getElem_mem i, rfl⟩))
  | @fieldAdt v w field T n cons αs τs vs ηs ζ φ i Q P hv hget hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hget
      subst field
      have hchild := henv.append (.fieldAdt rfl hget rfl (.base rfl rfl))
      cases cons with
      | true =>
          simp only [Value.toBC] at hw
          exact ih hchild ((BC.Ty.WellFormedL.cons_iff.mp hw).2.2 _
            (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩))
      | false =>
          obtain ⟨T_d, hd, hcons, hα, hτ, hn, -, -, hlen, hcomp, -, hvs, hargs⟩ := hlocal
          cases αs with
          | none => simp at hcons
          | some hdr =>
            obtain ⟨αs, θ₀⟩ := hdr
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
              at hlen hcomp
            have hdecl : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL
                D BC.TyVarCtx.empty := by
              simpa only [Value.toBC, coeLft_eq_map] using hw
            have hf := BC.TypeDecl.fieldTypesExists_wellFormedL h.declsWf (n := n)
              (γs := ηs.map some) hd hdecl i (by omega)
            exact ih hchild ((hcomp i hk (by omega)).wellFormedL_iff h.declsWf |>.mpr hf)
  | @fieldVariants v w field T n τs vs V i Q P hv hget hp hi ih =>
      subst_vars
      obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx henv
      obtain ⟨hk, he⟩ := List.getElem?_eq_some_iff.mp hget
      subst field
      have hchild := henv.append (.fieldVariants rfl hget rfl (.base rfl rfl))
      obtain ⟨-, ⟨T_d, hd, hn, hV, -⟩, -⟩ := hlocal
      obtain ⟨-, ⟨T_d', hd', -, hVlen, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hV.toL
      obtain rfl := hd.unique hd'
      rw [List.length_set] at hVlen
      have hnV : n < V.length := hVlen ▸ hn
      simp only [Value.toBC] at hw
      have hmem := BC.Variants.lookup_mem
        (BC.Variants.lookup_set_self (x := some (vs.map Value.toBC)) hnV)
      exact ih hchild ((BC.Ty.WellFormedL.variants_iff.mp hw).2.2 _ hmem _
        (List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩))

theorem Read.var_ancestor {v w : Value} {P : PathElems}
    (hr : Read v P w) (hm : PathElem.var ∈ P) :
    ∃ Q R name payload,
      Read v Q (.var name payload) ∧ Read payload R w ∧
        P = Q ++ (.var :: R) := by
  obtain ⟨Q, R, rfl⟩ := List.mem_iff_append.mp hm
  obtain ⟨mid, hp, hs⟩ := hr.split
  obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hs
  cases mid with
  | var name payload =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst child
      exact ⟨Q, R, name, payload, hp, hi, rfl⟩
  | lit | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | box | adt | bot
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResLoan | activatedResBorrow
  | ifThenElse | fnPtr | variants =>
      simp [Value.childAt] at hc

theorem EnvRead.var_ancestor {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hm : PathElem.var ∈ π.projs) :
    ∃ ρ name payload P, EnvRead Ω ρ (.var name payload) ∧ Read payload P v := by
  cases hr with
  | base hl hi =>
      obtain ⟨Q, R, name, payload, hp, hs, _⟩ := hi.var_ancestor hm
      exact ⟨⟨π.pos, Q⟩, name, payload, R, .base hl hp, hs⟩

theorem EnvRead.read_of_prefix {Ω : Env} {π ρ : Path} {v w : Value}
    (hv : EnvRead Ω π v) (hw : EnvRead Ω ρ w) (hp : π.IsPrefix ρ) :
    ∃ P, ρ.projs = π.projs ++ P ∧ Read v P w := by
  obtain ⟨i, Q⟩ := π
  obtain ⟨j, R⟩ := ρ
  obtain ⟨he, P, hp⟩ := hp
  change i = j at he
  subst j
  change Q ++ P = R at hp
  subst R
  obtain ⟨mid, hpre, hrest⟩ := hw.split
  have heq := hv.det hpre
  subst mid
  exact ⟨P, rfl, hrest⟩

theorem Env.WellFormed.read_no_var_of_emptyWf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v w : Value} {P : PathElems}
    (henv : EnvRead Ω π v) (hw : v.toBC.WellFormedL D BC.TyVarCtx.empty)
    (hr : Read v P w) : PathElem.var ∉ P := by
  intro hm
  obtain ⟨Q, R, name, payload, hp, _, _⟩ := hr.var_ancestor hm
  have he := h.read_emptyWf henv hw hp
  simp [Value.toBC, BC.TyVarCtx.empty] at he

theorem Env.WellFormed.read_emptyWf_of_underVar {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hm : PathElem.var ∈ π.projs) :
    v.toBC.WellFormedL D BC.TyVarCtx.empty := by
  obtain ⟨ρ, name, payload, P, hvar, hi⟩ := hr.var_ancestor hm
  obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx hvar
  obtain ⟨τ, ht, hw, htype, hf, hτ, hforget⟩ := hlocal
  have he := emptyWf_of_hasType h.declsWf hw.toBC htype (h.tyVarsWf.typesWf ht).toL
  exact h.read_emptyWf (hvar.append (.var rfl rfl (.base rfl rfl))) he hi

theorem Env.WellFormed.cyclicResPairsUnderVar_of_closed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead) (hc : Ω.ClosedCycles) :
    Ω.CyclicResPairsUnderVar := by
  intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
  obtain ⟨ρ_l, visible, β, f, ts, current, hloan, hpre⟩ := hc.2 hb
  have hpath := h.loanUnique hl hloan rfl rfl
  subst ρ_l
  have hchild := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
  obtain ⟨P, hp, hi⟩ := hchild.read_of_prefix hb hpre
  constructor
  · intro hm
    rw [hp]
    exact List.mem_append_left _ (List.mem_append_left _ hm)
  · intro hm
    obtain ⟨ρ_b, β', f'₀, f', p, ts', hborrow, ht, hf⟩ := h.crlToCrbH hl
    have hpath := h.borrowUnique hb hborrow rfl rfl
    subst ρ_b
    have heq := hb.det hborrow
    cases heq
    obtain ⟨Α_l, hw_l⟩ := h.wellFormed_read_hctx hl
    obtain ⟨Α_b, hw_b⟩ := h.wellFormed_read_hctx hb
    have he := h.read_emptyWf_of_underVar hb hm
    simp only [Value.toBC, BC.Ty.WellFormedL.mutBorrow_iff] at he
    have hs := hw_b.2.2.2.2.1.baseToLatest
    have hpEmpty :=
      ((hs.toCompatRec h.declsWf hw_b.2.2.2.2.2.2.1.toL).wellFormedL_iff h.declsWf).mpr he.2.2
    have hcurrent := emptyWf_of_hasType h.declsWf hw_l.2.2.2.1.toBC ht hpEmpty
    have hn := h.read_no_var_of_emptyWf hchild hcurrent hi
    rw [hp] at hm
    change PathElem.var ∈ (π_l.projs ++ [PathElem.loan]) ++ P at hm
    simpa only [List.mem_append, List.mem_singleton, reduceCtorEq,
      or_false, or_iff_left hn] using hm

theorem Env.WellFormed.no_nested_var {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {name : String} {payload : Value}
    (hr : EnvRead Ω π (.var name payload)) : PathElem.var ∉ π.projs := by
  intro hm
  have he := h.read_emptyWf_of_underVar hr hm
  simp [Value.toBC, BC.TyVarCtx.empty] at he

theorem Env.WellFormed.no_varPayloads_of_underVar
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hm : PathElem.var ∈ π.projs) :
    Call.varPayloads v = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro payload hp
  obtain ⟨name, P, hi⟩ := Call.mem_payloads_read v hp
  exact h.no_nested_var (hr.append hi) (List.mem_append_left _ hm)

theorem Read.underVar_ancestor_of_append
    {π : Path} {v w : Value} {P : PathElems}
    (hi : Read v P w)
    (hv : PathElem.var ∈ (π.projs ++ P)) :
    PathElem.var ∈ π.projs ∨ ∃ Q R name payload,
      Read v Q (.var name payload) ∧ Read payload R w := by
  rcases List.mem_append.mp hv with hm | hm
  · exact Or.inl hm
  · obtain ⟨Q, R, name, payload, hq, ht, he⟩ := hi.var_ancestor hm
    exact Or.inr ⟨Q, R, name, payload, hq, ht⟩

theorem Read.no_var_source {v w : Value} {P : PathElems}
    (hno : ∀ Q name payload, ¬ Read v Q (.var name payload))
    (hr : Read v P w) : PathElem.var ∉ P := by
  intro hm
  obtain ⟨Q, R, name, payload, hp, _, _⟩ := hr.var_ancestor hm
  exact hno Q name payload hp

theorem Env.CyclicResPairsUnderVar.of_underVar_reads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (hback : ∀ {π : Path} {v : Value}, EnvRead Ω' π v → PathElem.var ∈ π.projs →
      ∃ ρ, EnvRead Ω ρ v ∧ PathElem.var ∈ ρ.projs)
    (hforward : ∀ {π : Path} {v : Value}, EnvRead Ω π v → PathElem.var ∈ π.projs →
      ∃ ρ, EnvRead Ω' ρ v ∧ PathElem.var ∈ ρ.projs)
    (hwf : Env.WellFormed D Δ Γ Ω' allowDead') :
    Ω'.CyclicResPairsUnderVar := by
  intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b τ_f_l τ_f_b₀ τ_f_b τ_p τ_s_l τ_s_b v_c hl hb
  constructor
  · intro hm
    obtain ⟨ρ_l, hls, hvl⟩ := hback hl hm
    obtain ⟨ρ_b, β', f'₀, f', p', ts', hbs, _, _⟩ := hsource.crlToCrbH hls
    have hvb := (h hls hbs).mp hvl
    obtain ⟨π', hb', hvar⟩ := hforward hbs hvb
    have he := hwf.borrowUnique hb hb' rfl rfl
    subst π'
    exact hvar
  · intro hm
    obtain ⟨ρ_b, hbs, hvb⟩ := hback hb hm
    obtain ⟨ρ_l, vis', β', f', ts', c', hls, _, _⟩ := hsource.crbToCrlH hbs
    have hvl := (h hls hbs).mpr hvb
    obtain ⟨π', hl', hvar⟩ := hforward hls hvl
    have he := hwf.loanUnique hl hl' rfl rfl
    subst π'
    exact hvar

theorem Env.CyclicResPairsUnderVar.of_var_payloads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead')
    (hback : ∀ {π name payload}, EnvRead Ω' π (.var name payload) →
      ∃ ρ a, EnvRead Ω ρ (.var a payload))
    (hforward : ∀ {π name payload}, EnvRead Ω π (.var name payload) →
      ∃ ρ a, EnvRead Ω' ρ (.var a payload)) :
    Ω'.CyclicResPairsUnderVar := by
  apply h.of_underVar_reads hsource
  · intro π v hr hm
    obtain ⟨ρ, name, payload, P, hvar, hi⟩ := hr.var_ancestor hm
    obtain ⟨ρ', a, hvar'⟩ := hback hvar
    exact ⟨ρ' ++ (.var :: P), hvar'.append (.var rfl rfl hi),
      List.mem_append_right _ (List.mem_cons_self ..)⟩
  · intro π v hr hm
    obtain ⟨ρ, name, payload, P, hvar, hi⟩ := hr.var_ancestor hm
    obtain ⟨ρ', a, hvar'⟩ := hforward hvar
    exact ⟨ρ' ++ (.var :: P), hvar'.append (.var rfl rfl hi),
      List.mem_append_right _ (List.mem_cons_self ..)⟩
  · exact htarget

theorem Env.CyclicResPairsUnderVar.envSubtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hs : EnvSubtype D Δ Γ Ω Ω')
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead') :
    Ω'.CyclicResPairsUnderVar := by
  have hback : ∀ {π name payload}, EnvRead Ω' π (.var name payload) →
      ∃ ρ a, EnvRead Ω ρ (.var a payload) := by
    intro π name payload hr
    cases hr with
    | base hlook hi =>
        obtain ⟨entry, he, hv⟩ := Option.map_eq_some_iff.mp hlook
        obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp he
        have hk₀ : π.pos < Ω.bindings.length := by rw [hs.forall₂_hctx.length_eq]; exact hk
        have hg := hs.forall₂_hctx.get hk₀ hk
        simp only [List.get_eq_getElem] at hg
        rw [heq] at hg
        have hm : payload ∈ Call.varPayloads entry.2 :=
          Call.read_var_mem_payloads (hv ▸ hi)
        rw [Call.subtype_varPayloads hg.2] at hm
        obtain ⟨a, Q, hread⟩ := Call.mem_payloads_read _ hm
        exact ⟨⟨π.pos, Q⟩, a, .base
          (by simp only [Env.lookup, List.getElem?_eq_getElem hk₀, Option.map_some]) hread⟩
  apply h.of_var_payloads hsource htarget hback
  intro π name payload hr
  cases hr with
  | base hlook hi =>
      obtain ⟨entry, he, hv⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp he
      have hk₁ : π.pos < Ω'.bindings.length := by rw [← hs.forall₂_hctx.length_eq]; exact hk
      have hg := hs.forall₂_hctx.get hk hk₁
      simp only [List.get_eq_getElem] at hg
      rw [heq] at hg
      have hm : payload ∈ Call.varPayloads entry.2 :=
        Call.read_var_mem_payloads (hv ▸ hi)
      rw [← Call.subtype_varPayloads hg.2] at hm
      obtain ⟨a, Q, hread⟩ := Call.mem_payloads_read _ hm
      exact ⟨⟨π.pos, Q⟩, a, .base
        (by simp only [Env.lookup, List.getElem?_eq_getElem hk₁, Option.map_some]) hread⟩

theorem Env.CyclicResPairsUnderVar.envWrite_no_var
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead')
    {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hπ : PathElem.var ∉ π.projs)
    (hpayload : Call.varPayloads new = Call.varPayloads old) :
    Ω'.CyclicResPairsUnderVar := by
  have source_transfer : ∀ {ρ : Path} {name : String} {payload : Value},
      EnvRead Ω ρ (.var name payload) →
      ∃ σ a, EnvRead Ω' σ (.var a payload) := by
    intro ρ name payload hv
    by_cases hp : π.IsPrefix ρ
    · obtain ⟨Q, he, hi⟩ := hr.read_of_prefix hv hp
      have hm := Call.read_var_mem_payloads hi
      rw [← hpayload] at hm
      obtain ⟨a, R, hn⟩ := Call.mem_payloads_read new hm
      exact ⟨π ++ R, a, hw.read_append.mpr hn⟩
    · have hd : π.Disjoint ρ := by
        refine ⟨hp, ?_⟩
        intro hp'
        obtain ⟨Q, he, hi⟩ := hv.read_of_prefix hr hp'
        cases hi with
        | base hQ hv' =>
            have hpπ : π.IsPrefix ρ := by
              refine ⟨hp'.1.symm, ?_⟩
              rw [he, hQ, List.append_nil]
            exact hp hpπ
        | var hs hQ hi =>
            apply hπ
            rw [he, hQ]
            exact List.mem_append_right _ (List.mem_cons_self ..)
        | derefBox hs | derefMutBorrow hs | pinnedMutBorrow hs
        | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | shrLoan hs
        | resLoan hs | cyclicResLoan hs | activatedResLoan hs | activatedResBorrow hs
        | bot hs | deadMutBorrow hs | deadShrBorrow hs | fieldTuple hs | fieldAdt hs
            | fieldVariants hs
        | ifThenElse hs => cases hs
      exact ⟨ρ, name, (hw.read_disjoint hd).mpr hv⟩
  apply h.of_var_payloads hsource htarget
  · intro ρ name payload hv
    rcases hw.read_cases hv with ⟨hd, hs⟩ | ⟨Q, he, hi⟩ |
      ⟨Q, he, hn, source, hs, hwrite⟩
    · exact ⟨ρ, name, hs⟩
    · have hm := Call.read_var_mem_payloads hi
      rw [hpayload] at hm
      obtain ⟨a, R, hread⟩ := Call.mem_payloads_read old hm
      exact ⟨π ++ R, a, hr.append hread⟩
    · cases hwrite with
      | base hQ hv' => exact (hn hQ).elim
      | var hs' hQ ht hi =>
          apply False.elim
          apply hπ
          rw [he, hQ]
          exact List.mem_append_right _ (List.mem_cons_self ..)
      | derefBox hs hp ht | derefMutBorrow hs hp ht | pinnedMutBorrow hs hp ht
      | cyclicMutBorrow hs hp ht | virtualMutLoan hs hp ht
      | fakeMutLoan hs hp ht | shrLoan hs hp ht | resLoan hs hp ht | cyclicResLoan hs hp ht
      | activatedResLoan hs hp ht | activatedResBorrow hs hp ht | bot hs hp ht
      | deadMutBorrow hs hp ht | deadShrBorrow hs hp ht
      | fieldTuple hs hg hp ht | fieldAdt hs hg hp ht | fieldVariants hs hg hp ht
      | ifThenElse hs hp ht => cases ht
  · exact source_transfer

/-- A value under a variable wrapper is frozen in `Env.hctx Γ Ω`. -/
theorem Env.WellFormed.envRead_frozen_hctx_of_underVar {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hm : PathElem.var ∈ π.projs) :
    v.Frozen (Env.hctx Γ Ω) := by
  obtain ⟨ρ, name, payload, P, hp, hi⟩ := hr.var_ancestor hm
  obtain ⟨Α, hlocal⟩ := h.wellFormed_read_hctx hp
  obtain ⟨τ, ht, hw, htype, hf, hτ, hforget⟩ := hlocal
  exact hf.read hi

/-- A value not frozen in `Env.hctx Γ Ω` is not under a variable wrapper. -/
theorem Env.WellFormed.envRead_no_var_of_not_frozen_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) (hn : ¬ v.Frozen (Env.hctx Γ Ω)) :
    PathElem.var ∉ π.projs :=
  fun hm => hn (h.envRead_frozen_hctx_of_underVar hr hm)

/-- A value under a variable wrapper is frozen in `Γ`, by `var_frozen(Γ, Ω)`. -/
theorem Env.VarPayloadsFrozen.envRead_frozen_of_underVar {Γ : BC.LftCtx} {Ω : Env}
    (hvf : Env.VarPayloadsFrozen Γ Ω) {π : Path} {v : Value} (hr : EnvRead Ω π v)
    (hm : PathElem.var ∈ π.projs) : v.Frozen Γ := by
  obtain ⟨ρ, name, payload, P, hp, hi⟩ := hr.var_ancestor hm
  cases hp with
  | base hl hrd =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (hvf _ hb hrd).read hi

/-- A value not frozen in `Γ` is not under a variable wrapper, by `var_frozen(Γ, Ω)`. -/
theorem Env.VarPayloadsFrozen.envRead_no_var {Γ : BC.LftCtx} {Ω : Env}
    (hvf : Env.VarPayloadsFrozen Γ Ω) {π : Path} {v : Value} (hr : EnvRead Ω π v)
    (hn : ¬ v.Frozen Γ) : PathElem.var ∉ π.projs :=
  fun hm => hn (hvf.envRead_frozen_of_underVar hr hm)

/-- `Env.VarPayloadsFrozen.envRead_no_var` below a read value. -/
theorem Env.VarPayloadsFrozen.read_no_var {Γ : BC.LftCtx} {Ω : Env}
    (hvf : Env.VarPayloadsFrozen Γ Ω) {π : Path} {v w : Value} {P : PathElems}
    (henv : EnvRead Ω π v) (hr : Read v P w) (hn : ¬ w.Frozen Γ) : PathElem.var ∉ P :=
  fun hm => hn (hvf.envRead_frozen_of_underVar (henv.append hr) (List.mem_append_right _ hm))

theorem Env.CyclicResPairsUnderVar.envWrite_subtype
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead')
    {π : Path} {old new : Value} {Α : BC.LftSet} {Λ : Finset LoanId}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hvar : PathElem.var ∉ π.projs)
    (hs : Subtype D Δ Γ Α Λ old new) :
    Ω'.CyclicResPairsUnderVar := by
  exact h.envWrite_no_var hsource htarget hr hw hvar (Call.subtype_varPayloads hs)

theorem Write.varPayloads_eq_of_no_var {v w old new : Value} {P : PathElems}
    (hr : Read v P old) (hw : Write v P new w)
    (hn : PathElem.var ∉ P)
    (he : Call.varPayloads new = Call.varPayloads old) :
    Call.varPayloads w = Call.varPayloads v := by
  induction hw with
  | base hp hv =>
      subst_vars
      have ho := hr.det (.base rfl rfl)
      subst old
      exact he
  | var hv hp ht hi ih =>
      subst_vars
      exact (hn (List.mem_cons_self ..)).elim
  | derefBox hv hp ht hi ih | derefMutBorrow hv hp ht hi ih | pinnedMutBorrow hv hp ht hi ih
  | cyclicMutBorrow hv hp ht hi ih | virtualMutLoan hv hp ht hi ih
  | fakeMutLoan hv hp ht hi ih | shrLoan hv hp ht hi ih
  | resLoan hv hp ht hi ih | cyclicResLoan hv hp ht hi ih
  | activatedResLoan hv hp ht hi ih | activatedResBorrow hv hp ht hi ih
  | bot hv hp ht hi ih | deadMutBorrow hv hp ht hi ih | deadShrBorrow hv hp ht hi ih
  | ifThenElse hv hp ht hi ih =>
      subst_vars
      simp only [Call.varPayloads]
      exact ih (hr.after_child rfl) (fun hm => hn (List.mem_cons_of_mem _ hm)) he
  | @fieldTuple source new target current out vs i Q P hv hg hp ht hi ih =>
      subst_vars
      have hc := ih (hr.after_child (by simpa only [Value.childAt] using hg))
        (fun hm => hn (List.mem_cons_of_mem _ hm)) he
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp hg
      subst current
      simp only [Call.varPayloads]
      apply congrArg List.flatten
      rw [List.map_set]
      rw [hc]
      rw [← List.getElem_map (f := Call.varPayloads)]
      exact List.set_getElem_self (by simpa using hk)
  | @fieldAdt source new target current out T n cons αs τs vs _ _ _ i Q P hv hg hp ht hi ih =>
      subst_vars
      have hc := ih (hr.after_child (by simpa only [Value.childAt] using hg))
        (fun hm => hn (List.mem_cons_of_mem _ hm)) he
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp hg
      subst current
      simp only [Call.varPayloads]
      apply congrArg List.flatten
      rw [List.map_set]
      rw [hc]
      rw [← List.getElem_map (f := Call.varPayloads)]
      exact List.set_getElem_self (by simpa using hk)
  | @fieldVariants source new target current out T n τs vs V i Q P hv hg hp ht hi ih =>
      subst_vars
      have hc := ih (hr.after_child (by simpa only [Value.childAt] using hg))
        (fun hm => hn (List.mem_cons_of_mem _ hm)) he
      obtain ⟨hk, heq⟩ := List.getElem?_eq_some_iff.mp hg
      subst current
      simp only [Call.varPayloads]
      apply congrArg List.flatten
      rw [List.map_set]
      rw [hc]
      rw [← List.getElem_map (f := Call.varPayloads)]
      exact List.set_getElem_self (by simpa using hk)

theorem Call.env_varPayloads_eq_of_write {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hπ : PathElem.var ∉ π.projs)
    (he : varPayloads new = varPayloads old) :
    ∀ i, Option.Rel (fun v w => varPayloads v = varPayloads w)
      (Ω.lookup i) (Ω'.lookup i) := by
  intro i
  cases hw with
  | base hl hwrite hout =>
      subst Ω'
      by_cases hi : i = π.pos
      · subst i
        rw [hl, Env.lookup_update_self hl]
        cases hr with
        | base hl' hread =>
            have hval := Option.some.inj (hl.symm.trans hl')
            subst hval
            exact .some (hwrite.varPayloads_eq_of_no_var hread hπ he).symm
      · rw [Env.lookup_update_ne (Ne.symm hi)]
        cases Ω.lookup i with
        | none => exact .none
        | some v => exact .some rfl

theorem Env.CyclicResPairsUnderVar.of_lookup_varPayloads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead')
    (he : ∀ i, Option.Rel (fun v w => Call.varPayloads v = Call.varPayloads w)
      (Ω.lookup i) (Ω'.lookup i)) :
    Ω'.CyclicResPairsUnderVar := by
  apply h.of_var_payloads hsource htarget
  · intro π name payload hr
    cases hr with
    | base hl hi =>
        have hh := he π.pos
        rw [hl] at hh
        cases hget : Ω.lookup π.pos with
        | none => rw [hget] at hh; cases hh
        | some v =>
            rw [hget] at hh
            cases hh with
            | some hp =>
                have hm := Call.read_var_mem_payloads hi
                rw [← hp] at hm
                obtain ⟨a, P, hr⟩ := Call.mem_payloads_read v hm
                exact ⟨⟨π.pos, P⟩, a, .base hget hr⟩
  · intro π name payload hr
    cases hr with
    | base hl hi =>
        have hh := he π.pos
        rw [hl] at hh
        cases hget : Ω'.lookup π.pos with
        | none => rw [hget] at hh; cases hh
        | some v =>
            rw [hget] at hh
            cases hh with
            | some hp =>
                have hm := Call.read_var_mem_payloads hi
                rw [hp] at hm
                obtain ⟨a, P, hr⟩ := Call.mem_payloads_read v hm
                exact ⟨⟨π.pos, P⟩, a, .base hget hr⟩

theorem Env.CyclicResPairsUnderVar.of_moved_varPayloads
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω' allowDead')
    (hback : ∀ payload, (∃ p ∈ Ω'.bindings, payload ∈ Call.varPayloads p.2) →
      ∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2)
    (hforward : ∀ payload, (∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2) →
      ∃ p ∈ Ω'.bindings, payload ∈ Call.varPayloads p.2) :
    Ω'.CyclicResPairsUnderVar := by
  apply h.of_var_payloads hsource htarget
  · intro π name payload hr
    cases hr with
    | base hl hi =>
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        obtain ⟨p, hp, hm⟩ := hback payload ⟨(b, _), hb, Call.read_var_mem_payloads hi⟩
        obtain ⟨a, P, hread⟩ := Call.mem_payloads_read p.2 hm
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨i, P⟩, a, .base (by simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]) hread⟩
  · intro π name payload hr
    cases hr with
    | base hl hi =>
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        obtain ⟨p, hp, hm⟩ := hforward payload ⟨(b, _), hb, Call.read_var_mem_payloads hi⟩
        obtain ⟨a, P, hread⟩ := Call.mem_payloads_read p.2 hm
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
        exact ⟨⟨i, P⟩, a, .base (by simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]) hread⟩

theorem Read.frozen_var_ancestor {Γ : BC.LftCtx} {v w : Value} {P : PathElems}
    (hr : Read v P w)
    (hf : ∀ Q name payload, Read v Q (.var name payload) → payload.Frozen Γ)
    (hn : ¬ w.Frozen Γ) : PathElem.var ∉ P := by
  intro hm
  obtain ⟨Q, R, name, payload, hp, hi, _⟩ := hr.var_ancestor hm
  exact hn ((hf Q name payload hp).read hi)

/-- A value not frozen in `Env.hctx Γ Ω` is not read through a variable wrapper. -/
theorem Env.WellFormed.read_no_var_of_not_frozen_hctx {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (h : Env.WellFormed D Δ Γ Ω allowDead)
    {π : Path} {v w : Value} {P : PathElems}
    (henv : EnvRead Ω π v) (hr : Read v P w) (hn : ¬ w.Frozen (Env.hctx Γ Ω)) :
    PathElem.var ∉ P := by
  intro hm
  exact hn (h.envRead_frozen_hctx_of_underVar (henv.append hr) (List.mem_append_right _ hm))

theorem EnvWrite.varPayload_mem_cases {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hn : PathElem.var ∉ π.projs)
    {payload : Value} (hm : ∃ p ∈ Ω'.bindings, payload ∈ Call.varPayloads p.2) :
    (∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2) ∨
      payload ∈ Call.varPayloads new := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨name, P, hread⟩ := Call.mem_payloads_read p.2 hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
  have henv : EnvRead Ω' ⟨i, P⟩ (.var name payload) :=
    .base (by simp only [Env.lookup, List.getElem?_eq_getElem hi, he, Option.map_some]) hread
  rcases hw.read_cases henv with ⟨hd, hs⟩ | ⟨Q, he, hi⟩ |
    ⟨Q, he, hne, source, hs, hwrite⟩
  · cases hs with
    | base hl hs =>
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        exact .inl ⟨(b, _), hb, Call.read_var_mem_payloads hs⟩
  · exact .inr (Call.read_var_mem_payloads hi)
  · cases hwrite with
    | base hQ ht => exact (hne hQ).elim
    | var hs' hQ ht hi =>
        exact (hn (by rw [he, hQ]; exact List.mem_append_right _ (List.mem_cons_self ..))).elim
    | derefBox hs hp ht | derefMutBorrow hs hp ht | pinnedMutBorrow hs hp ht
    | cyclicMutBorrow hs hp ht | virtualMutLoan hs hp ht
    | fakeMutLoan hs hp ht | shrLoan hs hp ht | resLoan hs hp ht | cyclicResLoan hs hp ht
    | activatedResLoan hs hp ht | activatedResBorrow hs hp ht | bot hs hp ht
      | deadMutBorrow hs hp ht | deadShrBorrow hs hp ht
    | fieldTuple hs hg hp ht | fieldAdt hs hg hp ht | fieldVariants hs hg hp ht
      | ifThenElse hs hp ht => cases ht

theorem EnvRead.varPayloads_mem {Ω : Env} {π : Path} {v payload : Value}
    (hr : EnvRead Ω π v) (hm : payload ∈ Call.varPayloads v) :
    ∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2 := by
  cases hr with
  | base hl hi =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact ⟨(b, _), hb, Call.read_varPayloads_subset hi hm⟩

theorem EnvWrite.varPayloads_preserved_or_removed {Ω Ω' : Env} {π : Path}
    {old new payload : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hn : PathElem.var ∉ π.projs)
    (hm : ∃ p ∈ Ω.bindings, payload ∈ Call.varPayloads p.2) :
    (∃ p ∈ Ω'.bindings, payload ∈ Call.varPayloads p.2) ∨
      payload ∈ Call.varPayloads old := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨name, P, hi⟩ := Call.mem_payloads_read p.2 hm
  obtain ⟨i, hk, he⟩ := List.mem_iff_getElem.mp hp
  have hv : EnvRead Ω ⟨i, P⟩ (.var name payload) :=
    .base (by simp only [Env.lookup, List.getElem?_eq_getElem hk, he, Option.map_some]) hi
  by_cases hpre : π.IsPrefix ⟨i, P⟩
  · obtain ⟨Q, he, hi⟩ := hr.read_of_prefix hv hpre
    exact .inr (Call.read_var_mem_payloads hi)
  · have hd : π.Disjoint ⟨i, P⟩ := by
      refine ⟨hpre, ?_⟩
      intro hp
      obtain ⟨Q, he, hi⟩ := hv.read_of_prefix hr hp
      cases hi with
      | base hQ ho =>
          apply hpre
          refine ⟨hp.1.symm, ?_⟩
          rw [he, hQ, List.append_nil]
      | var hs hQ hi =>
          apply hn
          rw [he, hQ]
          exact List.mem_append_right _ (List.mem_cons_self ..)
      | derefBox hs | derefMutBorrow hs | pinnedMutBorrow hs
      | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | shrLoan hs
      | resLoan hs | cyclicResLoan hs | activatedResLoan hs | activatedResBorrow hs
      | bot hs | deadMutBorrow hs | deadShrBorrow hs | fieldTuple hs | fieldAdt hs
          | fieldVariants hs
      | ifThenElse hs => cases hs
    exact .inl (((hw.read_disjoint hd).mpr hv).varPayloads_mem
      (by simp only [Call.varPayloads]; exact List.mem_cons_self ..))

theorem Env.CyclicResPairsUnderVar.transfer_two_writes
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ : Env} {allowDead allowDead' : Bool}
    (h : Ω.CyclicResPairsUnderVar)
    (hsource : Env.WellFormed D Δ Γ Ω allowDead)
    (htarget : Env.WellFormed D Δ Γ Ω₂ allowDead')
    {π₀ π₁ : Path} {old₀ new₀ old₁ new₁ : Value}
    (hr₀ : EnvRead Ω π₀ old₀) (hw₀ : EnvWrite Ω π₀ new₀ Ω₁)
    (hr₁ : EnvRead Ω₁ π₁ old₁) (hw₁ : EnvWrite Ω₁ π₁ new₁ Ω₂)
    (hn₀ : PathElem.var ∉ π₀.projs) (hn₁ : PathElem.var ∉ π₁.projs)
    (hnew₀ : Call.varPayloads new₀ = [])
    (hold₁ : Call.varPayloads old₁ = [])
    (hmove : Call.varPayloads new₁ = Call.varPayloads old₀) :
    Ω₂.CyclicResPairsUnderVar := by
  apply h.of_moved_varPayloads hsource htarget
  · intro payload hm
    rcases hw₁.varPayload_mem_cases hn₁ hm with hm | hm
    · rcases hw₀.varPayload_mem_cases hn₀ hm with hm | hm
      · exact hm
      · rw [hnew₀] at hm; cases hm
    · rw [hmove] at hm
      exact hr₀.varPayloads_mem hm
  · intro payload hm
    rcases hw₀.varPayloads_preserved_or_removed hr₀ hn₀ hm with hm | hm
    · rcases hw₁.varPayloads_preserved_or_removed hr₁ hn₁ hm with hm | hm
      · exact hm
      · rw [hold₁] at hm; cases hm
    · rw [← hmove] at hm
      have ht : EnvRead Ω₂ π₁ new₁ := by
        simpa only [List.append_nil] using
          (hw₁.read_append (π' := [])).mpr (.base rfl rfl)
      exact ht.varPayloads_mem hm

theorem Env.CyclicResPairsUnderVar.of_origin_status
    {Ω Ω' : Env}
    (h : Ω.CyclicResPairsUnderVar)
    (hloan : ∀ {π vis ℓ Α_c β₀ β f ts current},
      EnvRead Ω' π (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
      ∃ ρ Α₀ vis₀ β' f₀ ts₀ c₀,
        EnvRead Ω ρ (.cyclicResLoan vis₀ ℓ Α₀ β₀ β' f₀ ts₀ c₀) ∧
        (PathElem.var ∈ ρ.projs ↔ PathElem.var ∈ π.projs))
    (hborrow : ∀ {π ℓ Α_c β₀ β f₀ f p ts},
      EnvRead Ω' π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) →
      ∃ ρ Α₀ β' f₀' f' p₀ ts₀,
        EnvRead Ω ρ (.cyclicResBorrow ℓ Α₀ β₀ β' f₀' f' p₀ ts₀) ∧
        (PathElem.var ∈ ρ.projs ↔ PathElem.var ∈ π.projs)) :
    Ω'.CyclicResPairsUnderVar := by
  intro π_l π_b vis ℓ Α_l Α_b β₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b current hl hb
  obtain ⟨ρ_l, _, vis₀, β', f₀, ts₀, c₀, hls, hs_l⟩ := hloan hl
  obtain ⟨ρ_b, _, β'', f₁₀, f₁, p₀, ts₁, hbs, hs_b⟩ := hborrow hb
  exact hs_l.symm.trans ((h hls hbs).trans hs_b)

theorem EnvRead.frozen_of_var_provenance
    {Γ₀ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hr : EnvRead Ω π v) (hm : PathElem.var ∈ π.projs) : v.Frozen Γ₀ := by
  obtain ⟨ρ, name, payload, P, hp, hi⟩ := hr.var_ancestor hm
  cases hp with
  | base hl hp =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact (hvars (b, _) hb hp).read hi

theorem Env.CyclicResPairsUnderVar.current_frozen_of_borrow_underVar
    {Γ₀ : BC.LftCtx} {Ω : Env} {π_l π_b : Path}
    {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Ty} {ts_l ts_b : List BC.Ty} {current : Value}
    (h : Ω.CyclicResPairsUnderVar)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name payload},
      Read b.2 P (.var name payload) → payload.Frozen Γ₀)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hvar : PathElem.var ∈ π_b.projs) :
    current.Frozen Γ₀ := by
  have hf := hl.frozen_of_var_provenance hvars ((h hl hb).mpr hvar)
  exact hf.2.2.1

end BorrowCheck.LLBCA

end
