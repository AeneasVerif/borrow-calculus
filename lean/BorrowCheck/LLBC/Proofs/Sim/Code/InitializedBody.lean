module

public import BorrowCheck.LLBC.Proofs.Sim.Code.CallAgreement
public import BorrowCheck.LLBC.Proofs.Sim.Code.CallArguments
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- The evaluated arguments, held as anonymous bindings, keep the ADT hidden lifetimes of the
    caller environment within `H`. -/
private theorem arguments_hiddenAdt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : Nat}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value} {H : Finset Lifetime}
    (hm : m = ops.length)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (h0 : (Ωs 0).hiddenAdt ⊆ H) :
    ∀ k ≤ m, (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).hiddenAdt ⊆ H := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa [Env.consAnonList] using h0
  | succ k ih =>
      intro hk
      have hop := hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
      have hstep := hop.hiddenAdt_subset (ih (by omega))
      have hlist : ((List.range (k + 1)).map υs).reverse =
          υs k :: ((List.range k).map υs).reverse := by
        simp [List.range_succ]
      rw [hlist]
      exact hstep

/-- The callee frame holds the arguments and bottoms: its ADT hidden lifetimes are those of the
    held arguments. -/
private theorem callee_entry_hiddenAdt {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value}
    {Ω : Env} {H : Finset Lifetime}
    (hs : (Env.consAnonList ((List.range f_d.inputs.length).map υs).reverse Ω).hiddenAdt ⊆ H) :
    ((FunDecl.envCall f_d σ υs).pushCallFrame Ω).hiddenAdt ⊆ H := by
  have htarget := callee_entry_values f_d σ υs Ω
  rw [Env.hiddenAdt_consAnonList_subset] at hs
  refine Env.hiddenAdt_subset_iff.mpr fun bv hbv => ?_
  have hmem : bv.2 ∈ ((FunDecl.envCall f_d σ υs).pushCallFrame Ω).bindings.map Prod.snd :=
    List.mem_map_of_mem hbv
  rw [htarget] at hmem
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hl | ha | ho | hΩ
  case inl =>
    obtain ⟨p, -, he⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
    rw [← he]
    simp [Value.hiddenAdt]
  case inr.inl => exact hs.1 _ ha
  case inr.inr.inl =>
    rw [ho]
    simp [Value.hiddenAdt]
  case inr.inr.inr =>
    obtain ⟨bv', hbv', he⟩ := List.mem_map.mp hΩ
    rw [← he]
    exact Env.hiddenAdt_subset_iff.mp hs.2 bv' hbv'

/-- The evaluated arguments, held as anonymous bindings, keep at most the ADT hidden lists of
    the caller environment. -/
private theorem arguments_hiddenAdtM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : Nat}
    {ops : List BC.Operand} {Ωs : Nat → Env} {υs : Nat → Value}
    (hm : m = ops.length)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))) :
    ∀ k ≤ m, (Env.consAnonList ((List.range k).map υs).reverse (Ωs k)).hiddenAdtM ≤
      (Ωs 0).hiddenAdtM := by
  intro k
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hk
      have hop := hops k (by omega) ops[k] (List.getElem?_eq_getElem (by omega))
      have hstep := hop.hiddenAdtM_le.trans (ih (by omega))
      have hlist : ((List.range (k + 1)).map υs).reverse =
          υs k :: ((List.range k).map υs).reverse := by
        simp [List.range_succ]
      rw [hlist]
      exact hstep

/-- The callee frame holds the arguments and bottoms: its ADT hidden lists are those of the
    held arguments. -/
private theorem callee_entry_hiddenAdtM {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value}
    {Ω : Env} :
    ((FunDecl.envCall f_d σ υs).pushCallFrame Ω).hiddenAdtM =
      (Env.consAnonList ((List.range f_d.inputs.length).map υs).reverse Ω).hiddenAdtM := by
  have htarget := callee_entry_values f_d σ υs Ω
  have h : ∀ Ω' : Env, Ω'.hiddenAdtM = ((Ω'.bindings.map Prod.snd).map Value.hiddenAdtM).sum := by
    intro Ω'
    unfold Env.hiddenAdtM
    rw [List.map_map]
    rfl
  rw [h, htarget, Env.hiddenAdtM_consAnonList, h Ω]
  simp [List.map_append, List.sum_append, Value.hiddenAdtM, List.map_reverse, List.sum_reverse,
    Function.comp_def]

/-- Initialize the actual callee frame, transport its entry subtype, and use
    the source body's code-parametric IH for the canonical target body. -/
theorem initialized_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : LftCtx}
    {Ω Ω_e : Env} {Ω_l : LLBC.Env} {n m : Nat}
    {f : String} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs_l : List BC.Lifetime} {τs τs_l : List BC.Value} {ops ops_l : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {o_b : Outcome}
    (hd : D.HasFunDecl f f_d) (hα : αs_l.length = f_d.lifetimes.length)
    (hτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hz : Ωs 0 = Ω)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (υs k) (τ.subst σ))
    (hΓ : Γ₁ = Γ.freeze)
    (hsub : EnvSubtype D Δ (.ext Γ₁)
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) Ω_e)
    (hbody : EvalBlock D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (ih : EvalBlock D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b →
      BlockCodeSimulation D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (htypesCode : (τs.map (BC.Value.subst Δ.layoutSubst)).map BC.Value.eraseLifetimes =
      τs_l.map BC.Value.eraseLifetimes)
    (hopsCode : (ops.map (BC.Operand.subst Δ.layoutSubst)).map Program.eraseOp =
      ops_l.map Program.eraseOp)
    (hs : ExecutionState D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ b_l Ω_e_l o_b_l,
      LLBC.CallInit D Ω_l f αs_l τs_l ops_l b_l Ω_e_l ∧
      LLBC.EvalBlock D Ω_e_l n b_l o_b_l ∧ OutcomeToLLBC D Δ o_b o_b_l ∧
      o_b.ExecutionState D Δ := by
  have hD := hs.declsWf
  have hwf := hs.declsWf.2 f f_d hd
  subst Γ₁
  obtain ⟨ws, Ω_m_l, hop_l, hvals, hEnv_m, hheld⟩ :=
    argument_code_transfer hm hz hops hopsCode hs.1 hEnv
  have hlength : ws.length = f_d.inputs.length := by
    have he := hvals.length_eq
    simpa only [List.length_map, List.length_range, hi] using he.symm
  have htypeRel := Program.erased_list_relation htypesCode
  have hτ_l : τs_l.length = f_d.typeVars.length :=
    htypeRel.length_eq.symm.trans (by simpa only [List.length_map] using hτ)
  have htypes := declared_types_subst_wellFormed hs.declsWf hwf hτ hst hwargs
  have hframeState : ExecutionState D Δ Γ.freeze
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) :=
    ⟨weak_callee_entry (by simpa only [← hi] using hheld) htypes,
      callee_entry_hiddenAdt (by
        rw [← hi]
        exact arguments_hiddenAdt hm hops (hz ▸ hs.2.1) m le_rfl),
      hs.2.2.of_le (by
        rw [callee_entry_hiddenAdtM, ← hi, ← hz]
        exact arguments_hiddenAdtM hm hops m le_rfl)⟩
  let ρ := LLBC.FunDecl.callSubst f_d αs_l τs_l
  let Ω_init_l := (LLBC.FunDecl.envCall f_d ρ ws).pushCallFrame Ω_m_l
  let b_l := BC.Block.subst ρ f_d.body
  have htypeCompat := Program.call_declared_types_compatible (αs_l := αs_l)
    hs.declsWf hs.1.1.tyVarsWf hwf hτ hst hwargs htypesCode
  have hframeRel : EnvToLLBC D Δ
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) Ω_init_l :=
    (envCall_toLLBC hlength (by simpa only [← hi] using hvals) htypeCompat).pushCallFrame hEnv_m
  have hinputCompat : ∀ k (hk : k < ws.length),
      ws[k].Compatible D (f_d.inputs[k].2.subst ρ) := by
    intro k hk
    have hki : k < f_d.inputs.length := by omega
    have hkm : k < m := by omega
    have htype := hinputs k hkm f_d.inputs[k].1 f_d.inputs[k].2 (List.getElem?_eq_getElem hki)
    have hvalue := hheld.1.held (List.mem_map.mpr ⟨k, List.mem_range.mpr hkm, rfl⟩)
    have hcompat : CompatType D (υs k) (f_d.inputs[k].2.subst σ) :=
      HasType.toCompatRec hs.declsWf htype hvalue.toBC
    have hv : ToLLBC D Δ (υs k) ws[k] := by
      have hkr : k < ((List.range m).map υs).length := by simpa using hkm
      simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using hvals.get hkr hk
    obtain ⟨μ, hμ, hc⟩ := CompatType.toLLBC_weak hs.declsWf hs.1.1.tyVarsWf hvalue hcompat hv
    refine ⟨μ, hμ, hc.trans (htypeCompat _ ?_)⟩
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨f_d.inputs[k], List.mem_append_left _ (List.getElem_mem hki), rfl⟩)
  have hinit : LLBC.CallInit D Ω_l f αs_l τs_l ops_l b_l Ω_init_l :=
    .init hd hα hτ_l hop_l (.refl rfl) hlength rfl hinputCompat rfl rfl
  obtain ⟨Ω_body_l, hreorg, hEnv_body, hmemory⟩ :=
    SubtypingSimulation.envSubtype_transfer hframeState.refinement.memory hsub hframeRel hframeState.1.1.bindingsWf
  have hbodyState : ExecutionState D Δ Γ.freeze Ω_e :=
    ⟨⟨hsub.weak_preservation hframeState.1.1, hsub.closedCycles hframeState.1.2⟩,
      hsub.hiddenAdt_subset.trans hframeState.2.1, hframeState.2.2.of_le hsub.hiddenAdtM_le⟩
  have hbodyCode := Program.call_body_code_agreement (Δ := Δ) (αs_l := αs_l) hwf hτ hst htypesCode
  obtain ⟨o_l, hbody_l, hrel, hstate⟩ := ih hbody b_l hbodyCode hbodyState Ω_body_l hEnv_body
  exact ⟨b_l, Ω_init_l, o_l, hinit, hbody_l.preReorg hreorg, hrel, hstate⟩

/-- `Call.initialized_body` for `Eval-CallPtr-Body-*`: the callee is instantiated
    with `σ(a_j) = replace_dead(Γ₀, γ, τ_j)` on the LLBCα side, and with the type arguments
    `τs_l` of the LLBC function pointer (related to `τs` up to lifetimes by
    `ToLLBC-FnPtr`) and erased lifetime arguments on the LLBC side. The code
    observation is up to lifetimes, so both instantiations agree. -/
theorem callPtr_initialized_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₁ : LftCtx}
    {Ω_e : Env} {Ω_l : LLBC.Env} {n m : Nat} {γ : Lifetime}
    {f : String} {f_d : BC.FunDecl} {σ : BC.Subst}
    {τs τs_l : List BC.Value} {ops ops_l : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {o_b : Outcome}
    (hd : D.HasFunDecl f f_d) (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hτ : τs.length = f_d.typeVars.length)
    (hσt : ∀ (j : Nat) a τ, f_d.typeVars[j]? = some a → τs[j]? = some τ →
      σ.applyTy a = BC.Value.replaceDead Γ₀ γ τ)
    (hops : ∀ k < m, ∀ op_k, ops[k]? = some op_k →
      EvalOp D Δ Γ₀
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1)))
        op_k (υs k)
        (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 2))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ₀ ∅ (υs k) (τ.subst σ))
    (hwfσ : ∀ a ∈ f_d.typeVars, BC.Value.WellFormed D Δ.toBC (σ.applyTy a))
    (hΓ : Γ₁ = Γ₀.freeze)
    (hsub : EnvSubtype D Δ (.ext Γ₁)
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs (m + 1))) Ω_e)
    (hbody : EvalBlock D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (ih : EvalBlock D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b →
      BlockCodeSimulation D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (hτs_l : τs_l.map BC.Value.eraseLifetimes =
      τs.map (fun τ => (τ.subst Δ.layoutSubst).eraseLifetimes))
    (hopsCode : (ops.map (BC.Operand.subst Δ.layoutSubst)).map Program.eraseOp =
      ops_l.map Program.eraseOp)
    (hs : ExecutionState D Δ Γ₀ (Ωs 1)) (hEnv : EnvToLLBC D Δ (Ωs 1) Ω_l) :
    ∃ b_l Ω_e_l o_b_l,
      LLBC.CallInit D Ω_l f (LLBC.FunDecl.erasedArgs f_d) τs_l ops_l b_l Ω_e_l ∧
      LLBC.EvalBlock D Ω_e_l n b_l o_b_l ∧ OutcomeToLLBC D Δ o_b o_b_l ∧
      o_b.ExecutionState D Δ := by
  have hlenσ : (f_d.typeVars.map σ.applyTy).length = f_d.typeVars.length := List.length_map _
  have hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a →
      (f_d.typeVars.map σ.applyTy)[j]? = some (σ.applyTy a) := by
    intro j a hj
    simp only [List.getElem?_map, hj, Option.map_some]
  have hwargs : ∀ τ ∈ f_d.typeVars.map σ.applyTy, BC.Value.WellFormed D Δ.toBC τ := by
    intro τ hτ'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hτ'
    exact hwfσ a ha
  have hlen_l : τs_l.length = τs.length := by
    simpa only [List.length_map] using congrArg List.length hτs_l
  have htypesCode : ((f_d.typeVars.map σ.applyTy).map (BC.Value.subst Δ.layoutSubst)).map
      BC.Value.eraseLifetimes = τs_l.map BC.Value.eraseLifetimes := by
    rw [hτs_l]
    apply List.ext_getElem
    · simp only [List.length_map]
      exact hτ.symm
    · intro j hj hj'
      simp only [List.length_map] at hj hj'
      simp only [List.getElem_map]
      have hσj := hσt j f_d.typeVars[j] τs[j] (List.getElem?_eq_getElem hj)
        (List.getElem?_eq_getElem hj')
      rw [← BC.Value.eraseLifetimes_subst_mapOpt (fun _ => none),
        show (σ.applyTy f_d.typeVars[j]).mapOptLifetimes (fun _ => none) =
          (σ.applyTy f_d.typeVars[j]).eraseLifetimes from rfl,
        hσj, BC.eraseLifetimes_mapOpt]
      exact BC.Value.eraseLifetimes_subst_mapOpt _ _ _
  exact initialized_body (Ωs := fun k => Ωs (k + 1)) (Ω := Ωs 1) hd
    (by simp only [LLBC.FunDecl.erasedArgs, List.length_replicate]) hlenσ hwargs hm hi
    hst rfl
    hops hinputs hΓ hsub hbody ih htypesCode hopsCode hs hEnv

end BorrowCheck.LLBCA.Call

end
