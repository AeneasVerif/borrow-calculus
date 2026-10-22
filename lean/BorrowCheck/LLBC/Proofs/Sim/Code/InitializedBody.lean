module

public import BorrowCheck.LLBC.Proofs.Sim.Code.CallAgreement
public import BorrowCheck.LLBC.Proofs.Sim.Code.CallArguments
public import BorrowCheck.BC.Proofs.ReplaceDeadLifetimes
@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Initialize the actual callee frame, transport its entry subtype, and use
    the source body's code-parametric IH for the canonical target body. -/
theorem initialized_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : BC.LftCtx}
    {Ω Ω_e : Env} {Ω_l : LLBC.Env} {n m : Nat}
    {f : String} {f_d : BC.FunDecl} {σ : BC.Subst}
    {αs_l : List BC.Lifetime} {τs τs_l : List BC.Value} {ops ops_l : List BC.Operand}
    {Ωs : Nat → Env} {υs : Nat → Value} {o_b : Outcome}
    (hd : D.HasFunDecl f f_d) (hα : αs_l.length = f_d.lifetimes.length)
    (hτ : τs.length = f_d.typeVars.length)
    (hwargs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hcallargs : ∀ j τ_j, τs[j]? = some τ_j → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC τ_j)
    (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hz : Ωs 0 = Ω)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (υs k) (τ.subst σ))
    (hΓ : Γ₁ = Γ.freeze)
    (hsub : EnvSubtype D Δ Γ₁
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
  have hwf := hs.declsWf.2 f f_d hd
  subst Γ₁
  obtain ⟨ws, Ω_m_l, hop_l, hvals, hEnv_m, hheld⟩ :=
    argument_code_transfer hm hz hops hopsCode hs hEnv
  have hlength : ws.length = f_d.inputs.length := by
    have he := hvals.length_eq
    simpa only [List.length_map, List.length_range, hi] using he.symm
  have htypeRel := Program.erased_list_relation htypesCode
  have hτ_l : τs_l.length = f_d.typeVars.length :=
    htypeRel.length_eq.symm.trans (by simpa only [List.length_map] using hτ)
  have htypes := declared_types_subst_wellFormed hs.declsWf hwf hτ hst hwargs hcallargs
  have hframeState : ExecutionState D Δ Γ.freeze
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) :=
    weak_callee_entry (by simpa only [← hi] using hheld) htypes
  let ρ := LLBC.FunDecl.callSubst f_d αs_l τs_l
  let Ω_init_l := (LLBC.FunDecl.envCall f_d ρ ws).pushCallFrame Ω_m_l
  let b_l := BC.Block.subst ρ f_d.body
  have htypeCompat := Program.call_declared_types_compatible (αs_l := αs_l)
    hs.declsWf hs.1.tyVarsWf hwf hτ hst hwargs htypesCode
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
      BC.Subtype.toCompatRec hs.declsWf htype hvalue.toBC
    have hv : ToLLBC D Δ (υs k) ws[k] := by
      have hkr : k < ((List.range m).map υs).length := by simpa using hkm
      simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using hvals.get hkr hk
    obtain ⟨μ, hμ, hc⟩ := CompatType.toLLBC_weak hs.declsWf hs.1.tyVarsWf hvalue hcompat hv
    refine ⟨μ, hμ, hc.trans (htypeCompat _ ?_)⟩
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨f_d.inputs[k], List.mem_append_left _ (List.getElem_mem hki), rfl⟩)
  have hinit : LLBC.CallInit D Ω_l f αs_l τs_l ops_l b_l Ω_init_l :=
    .init hd hα hτ_l hop_l (.refl rfl) hlength rfl hinputCompat rfl rfl
  obtain ⟨Ω_body_l, hreorg, hEnv_body, hmemory⟩ :=
    SubtypingSimulation.envSubtype_transfer hframeState.refinement.memory hsub hframeRel hframeState.1.bindingsWf
  have hbodyState : ExecutionState D Δ Γ.freeze Ω_e :=
    ⟨hsub.weak_preservation hframeState.1, hsub.closedCycles hframeState.2⟩
  have hbodyCode := Program.call_body_code_agreement (Δ := Δ) (αs_l := αs_l) hwf hτ hst htypesCode
  obtain ⟨o_l, hbody_l, hrel, hstate⟩ := ih hbody b_l hbodyCode hbodyState Ω_body_l hEnv_body
  exact ⟨b_l, Ω_init_l, o_l, hinit, hbody_l.preReorg hreorg, hrel, hstate⟩

/-- `Call.initialized_body` for `Eval-CallPtr-Body-*`: the callee is instantiated
    with `σ(a_j) = replace_dead(Γ₀, γ, τ_j)` on the LLBCα side, and with the type arguments
    `τs_l` of the LLBC function pointer (related to `τs` up to lifetimes by
    `ToLLBC-FnPtr`) and erased lifetime arguments on the LLBC side. The code
    observation is up to lifetimes, so both instantiations agree. -/
theorem callPtr_initialized_body {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx}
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
    (hcallσ : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → f_d.callableClause j = true →
      BC.Value.Callable D Δ.toBC (σ.applyTy a) ∧ BC.Value.AllLiveLifetimes Γ₀ (σ.applyTy a))
    (hΓ : Γ₁ = Γ₀.freeze)
    (hsub : EnvSubtype D Δ Γ₁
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
  have hcallargs : ∀ j τ_j, (f_d.typeVars.map σ.applyTy)[j]? = some τ_j →
      f_d.callableClause j = true → BC.Value.Callable D Δ.toBC τ_j := by
    intro j τ_j hj hcj
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    exact (hcallσ j a ha hcj).1
  exact initialized_body (Ωs := fun k => Ωs (k + 1)) (Ω := Ωs 1) hd
    (by simp only [LLBC.FunDecl.erasedArgs, List.length_replicate]) hlenσ hwargs hcallargs hm hi
    hst rfl
    hops hinputs hΓ hsub hbody ih htypesCode hopsCode hs hEnv

end BorrowCheck.LLBCA.Call

end
