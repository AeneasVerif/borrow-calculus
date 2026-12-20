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

/-- BC checks the wrapper call: it returns with `x : u32`. -/
theorem wrapper_bc_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v_u32 : UInt32) :
    ∃ Out, BC.EvalStmt D LLBCA.TyVarCtx.empty.toBC BC.LftCtx.empty wrapperBCEnv
        (wrapperStmt f v_u32) Out ∧
      ∀ o ∈ Out, ∃ Ω', o = .state .unit BC.LftCtx.empty Ω' ∧
        Ω'.lookupVar wrapperVar = some (.lit (.int .u32)) := by
  have hwf : f_d.WellFormed D := hD.funDecl hf
  have hcons : ∀ c ∈ f_d.lifetimeConstraints,
      BC.LftLe BC.LftCtx.empty (f_d.lftSubst [] c.shorter) (f_d.lftSubst [] c.longer) := by
    intro c hc
    have hmem := (hwf.validLftCtx c hc).1
    rw [hlft] at hmem
    cases hmem
  have hsub :
      BC.Ty.substFunDecl f_d [] [] (.lit (.int .u32)) = (.lit (.int .u32) : BC.Ty) := by
    simp [BC.Ty.substFunDecl, BC.Ty.substDecl]
  refine ⟨{.state .unit BC.LftCtx.empty
      ⟨[(wrapperVar, .lit (.int .u32))]⟩}, ?_, ?_⟩
  · refine BC.EvalStmt.call (f_d := f_d) (m := 1) (Ωs := [wrapperBCEnv, wrapperBCEnv])
      (υs := [.lit (.int .u32)]) (τ_dest := .bot (.lit (.int .u32))) (π_dest := ⟨0, []⟩)
      rfl hf (by simp [hlft]) (by simp [hty]) rfl (by simp [hin]) rfl ?_ ?_ ?_
      (fun c hc => by
        rw [BC.FunDecl.substParams_lft, BC.FunDecl.substParams_lft]
        exact hcons c hc) ?_ ?_ ?_
      rfl rfl rfl ?_ ?_ (by rw [hout, BC.Ty.subst_funSubstParams, hsub]) ?_ ?_ ?_ ?_ rfl
    · intro i hi
      simp at hi
    · intro j hj
      simp at hj
    · intro j hj
      simp at hj
    · intro j hj
      simp at hj
    · intro j hj
      simp at hj
    · intro j hj
      simp at hj
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact .literal rfl rfl
    · intro k hk
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      rw [BC.Ty.subst_funSubstParams]
      simp only [hin, List.getElem_cons_zero, hsub]
      exact .refl
    · exact .baseOld rfl rfl (.baseOld rfl rfl rfl) rfl
    · exact .bot rfl
    · exact .symm (.bot rfl .refl)
    · exact .baseOld rfl (.emptyOld rfl rfl) rfl
  · intro o ho
    exact ⟨_, ho, rfl⟩

/-- The LLBCα wrapper environment satisfies the BC → LLBCα simulation invariant. -/
theorem wrapper_llbca_inv {D : BC.DeclCtx} (hD : D.WellFormed) :
    LLBCA.Env.SimInvariant D LLBCA.TyVarCtx.empty BC.LftCtx.empty [] wrapperLLBCAEnv := by
  have hh : wrapperLLBCAEnv.hidden = [] := by
    simp [wrapperLLBCAEnv, LLBCA.Env.hidden, LLBCA.Env.bindings, LLBCA.Value.hidden]
  suffices hpre : LLBCA.Env.SimInvariant.PreFlip D LLBCA.TyVarCtx.empty BC.LftCtx.empty []
      wrapperLLBCAEnv by
    refine LLBCA.Env.SimInvariant.Base.toSimB ⟨hpre.core, hpre.closedCycles, hpre.borrowDepAcyclic, hpre.hiddenWf, hpre.hiddenPinned,
      hpre.pinnedLinks, hpre.frozenKillSteps, hpre.outerRevealedCovered, hpre.anchorsContained, ?_,
      hpre.hiddenPinned2, hpre.anchorsAcyclic,
      LLBCA.Env.FrozenKillSteps2W.ofReal (.of_noMutBorrow fun hr => by
        rw [LLBCA.Env.consAnonList_nil] at hr
        cases wrapperLLBCAEnv_read hr),
      hpre.upWf⟩
      ⟨(fun _ _ _ _ _ _ _ _ hr => by
        rw [LLBCA.Env.consAnonList_nil] at hr
        cases wrapperLLBCAEnv_read hr),
      (fun hr => by
        rw [LLBCA.Env.consAnonList_nil] at hr
        cases wrapperLLBCAEnv_read hr)⟩
      (hplo := (LLBCA.Env.SimKitPL.of_noMutBorrow
        (fun _ _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr)).promiseLanded.toOuter)
      (hlo := (LLBCA.Env.SimKitP3.of_noMutBorrowLoan
        (fun _ _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr)
        (fun _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr)
        (fun _ _ _ _ _ _ _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr)
        (fun _ _ _ _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr)).loansLanded.toOuter)
      (hks := LLBCA.Env.SimKitKS.of_noMutBorrow
        (fun _ _ _ _ _ _ _ hr => by cases wrapperLLBCAEnv_read hr))
      (hfva := LLBCA.Env.FksViewHidUnprot_m112D.of_noMutBorrow_m114D
        (fun _ _ _ _ _ _ _ hr => by
          rw [LLBCA.Env.consAnonList_nil] at hr
          cases wrapperLLBCAEnv_read hr))
      (hou := LLBCA.Env.MembersUnexposed_m210C.of_live_frozen_m238I (by simp [BC.LftCtx.empty]))
      (hkh := LLBCA.Env.SimKitH.of_noReads
        (fun hr => by
          rw [LLBCA.Env.consAnonList_nil] at hr
          cases wrapperLLBCAEnv_read hr)
        (fun hr => by
          rw [LLBCA.Env.consAnonList_nil] at hr
          cases wrapperLLBCAEnv_read hr)
        (fun hr => by
          rw [LLBCA.Env.consAnonList_nil] at hr
          cases wrapperLLBCAEnv_read hr))
    -- `var_frozen`: the wrapper environment holds no `.var` node.
    intro b hb P name w hr
    simp only [LLBCA.Env.consAnonList_nil, wrapperLLBCAEnv, LLBCA.Env.bindings,
      List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hb
    subst hb
    cases P with
    | nil => cases LLBCA.Read.det hr (.base rfl rfl)
    | cons e P =>
        obtain ⟨c, hc, -⟩ := LLBCA.Read.cons_iff.mp hr
        cases e <;> simp [LLBCA.Value.childAt] at hc
  refine ⟨⟨wrapperLLBCAEnv_wellFormedAndLive hD, ?_, ?_, fun x root hp => by
      simp [wrapperLLBCAEnv, LLBCA.Env.consAnonList, LLBCA.Env.outFrames, LLBCA.Env.bindings]
        at hp⟩, wrapperLLBCAEnv_closedCycles,
    wrapperLLBCAEnv_borrowDepAcyclic, ?_, ?_, ?_, ?_,
    fun x v Q₀ e R y c u hp => by
      simp [wrapperLLBCAEnv, LLBCA.Env.consAnonList, LLBCA.Env.outFrames, LLBCA.Env.bindings]
        at hp,
    fun b v hm => by
      simp only [LLBCA.Env.consAnonList_nil, wrapperLLBCAEnv, LLBCA.Env.bindings,
        List.filterMap_cons, List.filterMap_nil, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, rfl⟩ := hm
      trivial, LLBCA.Env.HiddenPinned2W.of_hidden_nil (by simpa [LLBCA.Env.consAnonList] using hh),
      LLBCA.Env.AnchorsAcyclicW.of_hidden_nil (by simpa [LLBCA.Env.consAnonList] using hh),
      LLBCA.Env.FrozenKillSteps2W.ofReal (.of_noMutBorrow fun hr => by
        rw [LLBCA.Env.consAnonList_nil] at hr
        cases wrapperLLBCAEnv_read hr),
      LLBCA.Env.UpWf.empty rfl⟩
  · intro b v hm hb
    subst hb
    simp [wrapperLLBCAEnv, LLBCA.Env.bindings] at hm
  · intro b v hp
    simp [wrapperLLBCAEnv, LLBCA.Env.outFrames, LLBCA.Env.bindings] at hp
  rotate_right 3
  · rw [LLBCA.Env.consAnonList_nil]
    intro x v hm
    simp [hh]
  · rw [LLBCA.Env.consAnonList_nil]
    intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c h
    cases wrapperLLBCAEnv_read h
  · rw [LLBCA.Env.consAnonList_nil]
    refine ⟨fun π_b ℓ α₀ α τ_p_0 τ_p w h => ?_, fun π_b ℓ α₀ α τ_p_0 τ_p w h _ _ _ => ?_⟩
    · cases wrapperLLBCAEnv_read h.1
    · cases wrapperLLBCAEnv_read h
  · rw [LLBCA.Env.consAnonList_nil]
    refine ⟨by rw [hh]; exact List.nodup_nil, by simp [hh], fun _ _ _ => by simp [hh], ?_⟩
    intro b v hm
    simp only [wrapperLLBCAEnv, LLBCA.Env.bindings, List.filterMap_cons, List.filterMap_nil,
      List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨-, rfl⟩ := hm
    trivial

/-- The LLBCα wrapper environment satisfies the LLBCα → LLBC simulation
    invariant and converts to the LLBC wrapper environment. -/
theorem wrapper_llbc_inv {D : BC.DeclCtx} (hD : D.WellFormed) :
    LLBC.SimInv D LLBCA.TyVarCtx.empty BC.LftCtx.empty wrapperLLBCAEnv ∧
      LLBCA.EnvToLLBC D LLBCA.TyVarCtx.empty wrapperLLBCAEnv wrapperLLBCEnv := by
  refine ⟨⟨(wrapperLLBCAEnv_wellFormedAndLive hD).toWellFormed.weak,
    wrapperLLBCAEnv_closedCycles⟩, ?_⟩
  refine .binding (Ω'_r := ⟨[], ∅⟩) (Ω'_l := LLBC.Env.empty) rfl rfl ?_ (.empty rfl rfl)
  exact .botNone rfl (.reflOld (by simp [BC.Ty.subst])) rfl

/-- The PL wrapper state is related to the LLBC wrapper environment. -/
theorem wrapper_pl_inv {D : BC.DeclCtx} :
    PL.Sim.SimInv D wrapperState wrapperLLBCEnv :=
  ⟨wrapperLLBCEnv_envInv, wrapperState_closed, wrapperIdSubst, wrapper_separated,
    wrapper_envRel⟩

/-- The wrapper's `⊥` holds no landing subject. -/
theorem wrapper_bot_not_landSubject {τ : BC.Ty} :
    ∀ P a, ¬ (LLBCA.Value.bot none τ).LandSubjectAt P a := by
  intro P a h
  cases P with
  | nil =>
      rcases (LLBCA.Value.LandSubjectAt.nil_cases h) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [LLBCA.Value.SoftNode] at h
  | cons e P =>
      obtain ⟨c, hc, -⟩ := (LLBCA.Value.LandSubjectAt.cons_exists h)
      cases e with
      | _ => simp [LLBCA.Value.childAt] at hc

/-- **The caller's old landing clauses hold at the wrapper environment** (round m106I): its only
    binding is a `⊥`, with no landing subject and no mutable borrow, so the wrapper call needs no
    realization pass. -/
theorem wrapperLLBCAEnv_oldClauses {D : BC.DeclCtx} :
    LLBCA.Env.LoansLanded D BC.LftCtx.empty wrapperLLBCAEnv ∧
      LLBCA.Env.PromiseLandedInv D BC.LftCtx.empty wrapperLLBCAEnv := by
  have hb : ∀ (i : Nat) (b : LLBCA.Binder) (root : LLBCA.Value),
      wrapperLLBCAEnv.bindings[i]? = some (b, root) →
      root = LLBCA.Value.bot none (.lit (.int .u32)) := by
    intro i b root h
    cases i with
    | zero =>
        simp only [wrapperLLBCAEnv, LLBCA.Env.bindings, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2.symm
    | succ i =>
        simp [wrapperLLBCAEnv, LLBCA.Env.bindings] at h
  refine ⟨fun i x root P α₀ hget hl _ => ?_,
    fun i x root S ℓ α₀ α τ_p_0 τ_p w X a hget hr _ _ _ _ => ?_⟩
  · obtain rfl := hb i _ root hget
    exact absurd hl (wrapper_bot_not_landSubject P α₀)
  · obtain rfl := hb i _ root hget
    exact absurd hr (LLBCA.Read.no_mutBorrow_of_leaf
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) S ℓ α₀ α τ_p_0 τ_p w)

/-- **The wrapper environment is ready for the callee's entry** (owner decision 2026-11-30): its
    only binding is a `⊥`, with no landing subject. -/
theorem wrapperLLBCAEnv_callReady {D : BC.DeclCtx} :
    LLBCA.Env.CallReady D BC.LftCtx.empty wrapperLLBCAEnv := by
  intro i x root P α₀ _ hget hl _ _ _
  cases i with
  | zero =>
      simp only [wrapperLLBCAEnv, LLBCA.Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨-, rfl⟩ := hget
      exact absurd hl (wrapper_bot_not_landSubject P α₀)
  | succ i =>
      simp [wrapperLLBCAEnv, LLBCA.Env.bindings] at hget

/-- The wrapper environment holds no hidden lifetimes, so `RbCallReady` holds vacuously. -/
theorem wrapperLLBCAEnv_rbCallReady :
    LLBCA.Env.RbCallReady wrapperLLBCAEnv := by
  intro _ _ _ _ a _ _ _ ha
  simp [wrapperLLBCAEnv, LLBCA.Env.hidden, LLBCA.Env.bindings, LLBCA.Value.hidden] at ha

/-- **The LLBCα wrapper call**: at every fuel, the LLBCα wrapper call has an
    evaluation, and when it returns, `x` holds a `u32` literal in an environment
    whose other bindings are anonymous. -/
theorem wrapper_llbca_eval {D : BC.DeclCtx} {f : String} {f_d : BC.FunDecl}
    {x_input : String} (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hf : D.HasFunDecl f f_d) (hlft : f_d.lifetimes = []) (hty : f_d.typeVars = [])
    (hin : f_d.inputs = [(x_input, .lit (.int .u32))]) (hout : f_d.output = .lit (.int .u32))
    (v_u32 : UInt32) (n : Nat) :
    ∃ out, LLBCA.EvalStmt D LLBCA.TyVarCtx.empty BC.LftCtx.empty wrapperLLBCAEnv n
        (wrapperStmt f v_u32) out ∧
      ∀ Γ' Ω', out = .state .unit Γ' Ω' →
        ∃ pre' post' tag k, Ω'.elems = pre' ++ .binding (.named wrapperVar)
            (.lit tag ⟨false, .int .u32 k⟩) :: post' ∧ AllAnonA pre' ∧ AllAnonA post' := by
  obtain ⟨Out, hbc, hOut⟩ := wrapper_bc_eval hD hf hlft hty hin hout v_u32
  have hbc' : BC.EvalStmt D LLBCA.TyVarCtx.empty.toBC BC.LftCtx.empty
      (wrapperLLBCAEnv.toBCWithSymbolicIds id)
      (LLBCA.statementWithSymbolicIds id (wrapperStmt f v_u32)) Out := by
    rw [wrapperLLBCAEnv_toBCWithSymbolicIds, wrapperStmt_withSymbolicIds]
    exact hbc
  have hval_bc : BC.Env.ValidLifetimes BC.LftCtx.empty (wrapperLLBCAEnv.toBCWithSymbolicIds id) := by
    rw [wrapperLLBCAEnv_toBCWithSymbolicIds]
    intro x τ hmem
    simp only [wrapperBCEnv, List.mem_singleton, Prod.mk.injEq] at hmem
    obtain ⟨-, rfl⟩ := hmem
    simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes]
  obtain ⟨out, hevalA, houtSim⟩ :=
    LLBCA.statement_sim (Δ := LLBCA.TyVarCtx.empty) (Γ_bc := BC.LftCtx.empty)
      (Γ_l := BC.LftCtx.empty) (n := n)
      hD hbchk (wrapperStmt_symbolicIds f v_u32)
      ⟨fun _ _ h => (by cases h), fun _ => ⟨wrapperLLBCAEnv_oldClauses.1,
        wrapperLLBCAEnv_oldClauses.2, wrapperLLBCAEnv_callReady, wrapperLLBCAEnv_rbCallReady⟩⟩
      (.inl rfl)
      id Function.injective_id (BC.LftCtx.ConservativeExt.refl BC.LftCtx.empty) rfl
      (LLBCA.Env.UpIsolated.of_empty rfl) hval_bc (wrapper_llbca_inv hD) Out hbc'
  refine ⟨out, hevalA, fun Γ'' Ω'' hout'' => ?_⟩
  obtain ⟨hinvL, henvL⟩ := wrapper_llbc_inv hD
  obtain ⟨o_r, hevalL, hto⟩ := LLBCA.EvalStmt.toLLBC hinvL henvL hevalA
  rw [wrapperStmt_subst] at hevalL
  obtain ⟨o_l, hevalP, hrel⟩ := PL.Sim.EvalStmt.simulation wrapper_pl_inv hevalL
  cases hto with
  | abort hr hl =>
      rw [hout''] at hr
      cases hr
  | outOfFuel hr hl =>
      rw [hout''] at hr
      cases hr
  | @state r Γ' Ω' Ω_l' hr hl henv' =>
      rw [hout''] at hr
      simp only [LLBCA.Outcome.state.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      subst hout'' hl
      obtain ⟨S', hS', hinvS'⟩ := hrel
      obtain ⟨hinvA', Γ'_bc, σ', -, -, -, -, hσ', hmem⟩ := houtSim
      obtain ⟨Ω_bc, heq, hlook⟩ := hOut _ hmem
      simp only [BC.Outcome.state.injEq] at heq
      obtain ⟨-, -, rfl⟩ := heq
      have henvP : S'.env = [.binding wrapperVar wrapperBlock] :=
        PL.Sim.EvalStmt.env_eq hevalP .unit S' hS'
      obtain ⟨-, -, σ, -, hrelEnv⟩ := hinvS'
      obtain ⟨pre, post, w, v_l, k, he, hpre, hpost, hread, hrelv⟩ :=
        envRel_single_inv (hrelEnv 1) henvP Nat.one_pos
      obtain ⟨pre', post', v, he', hpre', hpost', hv⟩ :=
        envToLLBC_single_inv henv' he hpre hpost
      obtain ⟨es, U⟩ := Ω''
      simp only at he'
      subst he'
      have hto : v.toBC = .lit (.int .u32) := by
        apply LLBCA.Value.toBC_lit_of_toBCWithSymbolicIds hσ'
        simpa [LLBCA.Env.toBCWithSymbolicIds, LLBCA.Env.toBC,
          single_curFrame_bindings hpre' hpost', BC.Env.substSymbolicIds, BC.Env.lookupVar,
          LLBCA.Value.toBCWithSymbolicIds] using hlook
      have hwfv := hinvA'.core.wellFormedAndLive.bindingsWf _ single_mem_bindings
      have halv := LLBCA.Value.AllValidLifetimes.hctx_iff.mpr <|
        LLBCA.Value.AllValidLifetimes.hctx_iff.mp <|
        hinvA'.core.wellFormedAndLive.allLive _ single_mem_bindings
      have hreadv : LLBCA.EnvRead ⟨pre' ++ .binding (.named wrapperVar) v :: post', U⟩
          ⟨pre'.length, []⟩ v :=
        .base (single_lookup hpre') (.base rfl rfl)
      obtain ⟨tag, ⟨t, lit⟩, rfl, hlv⟩ :=
        literal_of_image hwfv halv hinvA'.closedCycles (by simp) hreadv hto
      cases t with
      | true => simp [LLBCA.Literal.toBC] at hlv
      | false =>
          cases lit with
          | int τ_int k' =>
              simp only [LLBCA.Literal.toBC, BC.Literal.Val.ty, BC.Literal.Ty.int.injEq] at hlv
              subst hlv
              exact ⟨pre', post', tag, k', rfl, hpre', hpost'⟩
          | bool b => simp [LLBCA.Literal.toBC, BC.Literal.Val.ty] at hlv

end BorrowCheck.Sim

end
