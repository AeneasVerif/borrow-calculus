module

public import BorrowCheck.LLBC.Proofs.Sim.CodeOperands

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem argument_code_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {m : Nat} {ops ops_l : List BC.Operand}
    {Ωs : Nat → Env} {values : Nat → Value}
    (hm : m = ops.length) (hstart : Ωs 0 = Ω)
    (hsteps : ∀ k < m, ∀ op, ops[k]? = some op →
      EvalOp D Δ Γ S (Env.consAnonList ((List.range k).map values).reverse (Ωs k))
        op (values k) (Env.consAnonList ((List.range k).map values).reverse (Ωs (k + 1))))
    (hcode : (ops.map (BC.Operand.subst Δ.layoutSubst)).map (BC.Operand.subst Program.eraseLifetimes) =
      ops_l.map (BC.Operand.subst Program.eraseLifetimes))
    (hs : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ ws Ω'_l, LLBC.EvalOps D Ω_l ops_l ws Ω'_l ∧
      List.Forall₂ (ToLLBC D Δ) ((List.range m).map values) ws ∧
      EnvToLLBC D Δ (Ωs m) Ω'_l ∧
      LLBC.SimInv D Δ Γ (Env.consAnonList ((List.range m).map values).reverse (Ωs m)) := by
  let vs := (List.range m).map values
  let envs := (List.range (m + 1)).map Ωs
  have henvs : envs.length = ops.length + 1 := by simp [envs, hm]
  have hvalues : vs.length = ops.length := by simp [vs, hm]
  have hzero : envs[0] = Ω := by simpa [envs] using hstart
  have hlast : envs[ops.length] = Ωs m := by simp [envs, ← hm]
  have hrun : ∀ i (hi : i < ops.length),
      EvalOp D Δ Γ S (Env.consAnonList (vs.take i).reverse envs[i]) ops[i] vs[i]
        (Env.consAnonList (vs.take i).reverse envs[i + 1]) := by
    intro i hi
    have hik : i < m := by omega
    have hop := hsteps i hik ops[i] (List.getElem?_eq_getElem hi)
    simpa only [vs, envs, List.getElem_map, List.getElem_range, ← List.map_take,
      List.take_range, Nat.min_eq_left (Nat.le_of_lt hik)] using hop
  obtain ⟨ws, Ω'_l, heval, hvals, hfinal, hevol, hstate⟩ :=
    OperandSimulation.code_sequence henvs hvalues hcode
      (fun i hi hstate => ((hrun i hi).weak_preserves hstate).1)
      (fun i hi => OperandSimulation.weak_evalOp_code_transfer (hrun i hi))
      (hzero ▸ hs) (hzero ▸ hEnv)
  exact ⟨ws, Ω'_l, heval, hvals, hlast ▸ hfinal, hlast ▸ hstate⟩

end BorrowCheck.LLBCA.Call

end
