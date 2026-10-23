module

public import BorrowCheck.LLBCA.Proofs.Sim
public import BorrowCheck.LLBC.Proofs.Sim.Simulation
public import BorrowCheck.PL.Proofs.Simulation
public import BorrowCheck.Sim.WrapperDefs
public import BorrowCheck.Sim.Wrapper.LLBCA
public import BorrowCheck.Sim.Wrapper.PL
public import BorrowCheck.Sim.Wrapper.Eval

@[expose] public section

namespace BorrowCheck.Sim

/-- BC checks the wrapper call: it may abort or return with `x : u32`. -/
theorem wrapper_bc_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit .u32)]) (hout : f_d.output = .lit .u32)
    (v_u32 : UInt32) :
    ∃ Out, BC.EvalStmt D LLBCA.TyVarCtx.empty.toBC BC.LftCtx.empty wrapperBCEnv
        (wrapperStmt f v_u32) Out ∧
      ∀ o ∈ Out, o = .abort ∨
        ∃ Ω', o = .state .unit BC.LftCtx.empty Ω' ∧
          Ω'.lookupVar wrapperVar = some (.lit .u32) := by
  have hwf : f_d.WellFormed D := hD.2 f f_d hf
  have hcons : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe BC.LftCtx.empty (f_d.lftSubst [] c.shorter) (f_d.lftSubst [] c.longer) := by
    intro c hc
    have hmem := (hwf.validLftCtx c hc).1
    rw [hlft] at hmem
    cases hmem
  have hsub : BC.Value.substFunDecl f_d [] [] (.lit .u32) = (.lit .u32 : BC.Value) := by
    simp [BC.Value.substFunDecl, BC.Value.substDecl]
  refine ⟨{.abort, .state .unit BC.LftCtx.empty
      ⟨[(wrapperVar, .lit .u32)]⟩}, ?_, ?_⟩
  · refine BC.EvalStmt.call (f_d := f_d) (Ωs := fun _ => wrapperBCEnv)
      (υs := fun _ => .lit .u32) (τ_dest := .bot (.lit .u32)) (π_dest := ⟨0, []⟩)
      rfl hf (by simp [hlft]) (by simp [hty]) rfl (by simp [hin]) ?_ ?_ ?_ hcons ?_ ?_ ?_
      rfl ?_ ?_ (by rw [hout, hsub]) ?_ ?_ ?_ ?_ rfl
    · intro α hα
      cases hα
    · intro τ hτ
      cases hτ
    · intro τ hτ
      cases hτ
    · intro j τ_j hj
      simp at hj
    · intro j τ_j hj
      simp at hj
    · intro j τ_j hj
      simp at hj
    · intro k hk op_k hop
      simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hop
      exact .lit hop.symm rfl rfl
    · intro k hk x τ_k hτ
      simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simp only [hin, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hτ
      rw [← hτ.2, hsub]
      exact .refl rfl
    · exact .base rfl rfl (.base rfl rfl rfl) rfl
    · exact .bot rfl
    · exact .symm (.bot rfl (.refl rfl))
    · exact .base rfl (.base rfl rfl) rfl
  · intro o ho
    rcases ho with ho | ho
    · exact .inl ho
    · exact .inr ⟨_, ho, rfl⟩

/-- The LLBCα wrapper environment satisfies the BC → LLBCα simulation invariant. -/
theorem wrapper_llbca_inv {D : BC.DeclCtx} (hD : D.WellFormed) :
    LLBCA.Env.SimInvariant D LLBCA.TyVarCtx.empty BC.LftCtx.empty [] wrapperLLBCAEnv := by
  refine ⟨⟨wrapperLLBCAEnv_wellFormedAndLive hD, ?_, ?_⟩, wrapperLLBCAEnv_closedCycles,
    wrapperLLBCAEnv_borrowDepAcyclic⟩
  · intro b v hm hb
    subst hb
    simp [wrapperLLBCAEnv, LLBCA.Env.bindings] at hm
  · intro p hp
    simp [wrapperLLBCAEnv, LLBCA.Env.outFrames, LLBCA.Env.bindings] at hp

/-- The LLBCα wrapper environment satisfies the LLBCα → LLBC simulation
    invariant and converts to the LLBC wrapper environment. -/
theorem wrapper_llbc_inv {D : BC.DeclCtx} (hD : D.WellFormed) :
    LLBC.SimInv D LLBCA.TyVarCtx.empty BC.LftCtx.empty wrapperLLBCAEnv ∧
      LLBCA.EnvToLLBC D LLBCA.TyVarCtx.empty wrapperLLBCAEnv wrapperLLBCEnv := by
  refine ⟨⟨(wrapperLLBCAEnv_wellFormedAndLive hD).toWellFormed.weak,
    wrapperLLBCAEnv_closedCycles⟩, ?_⟩
  refine .binding (Ω'_r := ⟨[]⟩) (Ω'_l := LLBC.Env.empty) rfl rfl ?_ (.empty rfl rfl)
  exact .botNone rfl (.refl (by simp [BC.Value.subst])) rfl

/-- The PL wrapper state is related to the LLBC wrapper environment. -/
theorem wrapper_pl_inv {D : BC.DeclCtx} (hD : D.WellFormed) :
    PL.Sim.SimInv D wrapperState wrapperLLBCEnv :=
  ⟨hD, wrapperLLBCEnv_envInv, wrapperState_closed, wrapperIdSubst, wrapper_separated,
    wrapper_envRel⟩

/-- **Wrapper progress**: at every fuel, the PL wrapper call aborts, runs out of
    fuel, or returns after writing a `u32` literal into `x`. -/
theorem wrapper_pl_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : ∀ g g_d, D.HasFunDecl g g_d →
      ∀ hwf : g_d.WellFormed D, g_d.BorrowChecks D hwf)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit .u32)]) (hout : f_d.output = .lit .u32)
    (v_u32 : UInt32) (n : Nat) :
    ∃ o_l, PL.EvalStmt D wrapperState n (wrapperStmt f v_u32) o_l ∧
      (o_l = .abort ∨ o_l = .outOfFuel ∨
        ∃ S₃ k, o_l = .state .unit S₃ ∧
          PL.StateRead S₃ ⟨wrapperBlock, []⟩ (.lit (.u32 k))) := by
  obtain ⟨Out, hbc, hOut⟩ := wrapper_bc_eval hD hf hlft hty hin hout v_u32
  have hbc' : BC.EvalStmt D LLBCA.TyVarCtx.empty.toBC BC.LftCtx.empty
      (wrapperLLBCAEnv.toBCWithSymbols id)
      (LLBCA.statementWithSymbols id (wrapperStmt f v_u32)) Out := by
    rw [wrapperLLBCAEnv_toBCWithSymbols, wrapperStmt_withSymbols]
    exact hbc
  obtain ⟨out, hevalA, houtSim⟩ :=
    LLBCA.statement_sim (Δ := LLBCA.TyVarCtx.empty) (Γ := BC.LftCtx.empty) (n := n)
      hD hbchk (wrapperStmt_symbols f v_u32) id Function.injective_id
      (wrapper_llbca_inv hD) Out hbc'
  obtain ⟨hinvL, henvL⟩ := wrapper_llbc_inv hD
  obtain ⟨o_r, hevalL, hto⟩ := LLBCA.EvalStmt.toLLBC hinvL henvL hevalA
  rw [wrapperStmt_subst] at hevalL
  obtain ⟨o_l, hevalP, hrel⟩ := PL.Sim.EvalStmt.simulation (wrapper_pl_inv hD) hevalL
  refine ⟨o_l, hevalP, ?_⟩
  cases hto with
  | abort hr hl =>
      subst hr hl
      exact .inl hrel
  | outOfFuel hr hl =>
      subst hr hl
      exact .inr (.inl hrel)
  | @state r Γ' Ω' Ω_l' hr hl henv' =>
      subst hr hl
      obtain ⟨S', hS', hinvS'⟩ := hrel
      obtain ⟨hinvA', σ', hσ', hmem⟩ := houtSim
      rcases hOut _ hmem with habort | ⟨Ω_bc, heq, hlook⟩
      · cases habort
      · simp only [BC.Outcome.state.injEq] at heq
        obtain ⟨rfl, rfl, rfl⟩ := heq
        have henvP : S'.env = [.binding wrapperVar wrapperBlock] :=
          PL.Sim.EvalStmt.env_eq hevalP .unit S' hS'
        obtain ⟨-, -, -, σ, -, hrelEnv⟩ := hinvS'
        obtain ⟨pre, post, w, v_l, k, he, hpre, hpost, hread, hrelv⟩ :=
          envRel_single_inv (hrelEnv 1) henvP Nat.one_pos
        obtain ⟨pre', post', v, he', hpre', hpost', hv⟩ :=
          envToLLBC_single_inv henv' he hpre hpost
        obtain ⟨es⟩ := Ω'
        simp only at he'
        subst he'
        have hto : v.toBC = .lit .u32 := by
          apply LLBCA.Value.toBC_lit_of_toBCWithSymbols hσ'
          simpa [LLBCA.Env.toBCWithSymbols, LLBCA.Env.toBC,
            single_curFrame_bindings hpre' hpost', BC.Env.substSymbols, BC.Env.lookupVar,
            LLBCA.Value.toBCWithSymbols] using hlook
        have hwfv := hinvA'.core.wellFormedAndLive.bindingsWf _ single_mem_bindings
        have halv := hinvA'.core.wellFormedAndLive.allLive _ single_mem_bindings
        have hreadv : LLBCA.EnvRead ⟨pre' ++ .binding (.named wrapperVar) v :: post'⟩
            ⟨pre'.length, []⟩ v :=
          .base (single_lookup hpre') (.base rfl rfl)
        obtain ⟨tag, ⟨t, lit⟩, rfl, hlv⟩ :=
          literal_of_image hwfv halv hinvA'.closedCycles (by simp) hreadv hto
        have hw := toLLBC_lit_inv hv
        subst hw
        have hvl := rel_lit_inv hrelv
        subst hvl
        cases t with
        | true => simp [LLBCA.Literal.toBC] at hlv
        | false =>
            cases lit with
            | u32 k' => exact .inr (.inr ⟨S', k', hS', hread⟩)
            | bool b => simp [LLBCA.Literal.toBC, BC.Literal.Val.ty] at hlv
            | i32 i => simp [LLBCA.Literal.toBC, BC.Literal.Val.ty] at hlv

end BorrowCheck.Sim

end
