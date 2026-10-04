module

public import BorrowCheck.LLBC.Proofs.Sim.CallCodeAgreement
public import BorrowCheck.LLBC.Proofs.Sim.CallArgumentsCode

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
    (hm : m = ops.length) (hi : m = f_d.inputs.length)
    (hst : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hz : Ωs 0 = Ω)
    (hops : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ S (Env.consAnonList ((List.range k).map υs).reverse (Ωs k))
        op (υs k) (Env.consAnonList ((List.range k).map υs).reverse (Ωs (k + 1))))
    (hinputs : ∀ k < m, ∀ x τ, f_d.inputs[k]? = some (x, τ) →
      HasType D Δ Γ ∅ (υs k) (τ.subst σ))
    (hΓ : Γ₁ = Γ.freeze)
    (hsub : EnvSubtype D Δ Γ₁ S
      ((FunDecl.envCall f_d σ υs).pushCallFrame (Ωs m)) Ω_e)
    (hbody : EvalBlock D Δ Γ₁ S Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (ih : EvalBlock D Δ Γ₁ S Ω_e n (BC.Block.subst σ f_d.body) o_b →
      BlockCodeSimulation D Δ Γ₁ Ω_e n (BC.Block.subst σ f_d.body) o_b)
    (htypesCode : (τs.map (BC.Value.subst Δ.layoutSubst)).map (BC.Value.subst Program.eraseLifetimes) =
      τs_l.map (BC.Value.subst Program.eraseLifetimes))
    (hopsCode : (ops.map (BC.Operand.subst Δ.layoutSubst)).map (BC.Operand.subst Program.eraseLifetimes) =
      ops_l.map (BC.Operand.subst Program.eraseLifetimes))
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
  have htypes := declared_types_subst_wellFormed hs.declsWf hwf hτ hst hwargs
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
      BC.Subtype.toCompat hs.declsWf htype hvalue.toBC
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

end BorrowCheck.LLBCA.Call

end
