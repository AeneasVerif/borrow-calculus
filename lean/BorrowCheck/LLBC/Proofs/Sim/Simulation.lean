module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.StatementCases
public import BorrowCheck.LLBC.Proofs.Sim.Code.InitializedBody
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.Mutable
public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Suffix
public import BorrowCheck.LLBC.Proofs.Sim.Code.StatementCases
public import BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansion
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
@[expose] public section

namespace BorrowCheck.LLBCA

/-- Type-variable well-formedness survives the return to `with_hidden(Γ, Γ')`: the frozen
    lifetimes are those of `Γ`, and an ordering of `Γ` between frozen lifetimes (which are not
    hidden) only uses constraints of `toBC(Γ)`, which `with_hidden(Γ, Γ')` keeps. -/
private theorem tyVarsWf_withHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_r : LftCtx}
    (hty : TyVarCtx.WellFormed D Δ Γ) (hr : Γ_r.IsWithHidden Γ Γ') :
    TyVarCtx.WellFormed D Δ Γ_r := by
  obtain ⟨-, hfr, hcon, -⟩ := hr
  have key : ∀ {x z : Option BC.Lifetime}, BC.LftLe Γ.toBC x z → ¬ BC.LftDead Γ.toBC x →
      BC.LftLe Γ_r x z := by
    intro x z h hx
    induction h with
    | refl he => exact .refl he
    | assum hc =>
        refine .assum ?_
        rw [hcon]
        exact Finset.mem_union_left _ hc
    | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hx) (ih₂ (fun hd => hx (hd.leDead h₁)))
    | deadLe hd => exact absurd hd hx
  have hnh : ∀ {α}, α ∈ Γ.frozen → α ∉ Γ.hidden := fun hα hh => by
    have hm := Finset.mem_inter.mpr ⟨hh, hα⟩
    rw [Γ.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ_r.frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, hle⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      have hsl : c.shorter ∈ Γ.live := Γ.frozenLive hs
      have hbc := LftLe.toBC_of_not_hidden hle hsl (hnh hs)
        (fun z hz => by cases hz; exact hnh hl)
      refine BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨by rw [hfr]; exact hs, by rw [hfr]; exact hl, key hbc ?_⟩)
      intro hd
      cases hd with
      | mem hn => exact hn (Finset.mem_sdiff.mpr ⟨hsl, hnh hs⟩)
    · intro γ hnot
      refine BC.LftDead.mem (fun h => hnot ?_)
      change γ ∈ Γ_r.frozen at h
      change γ ∈ Γ.frozen
      rwa [hfr] at h
  exact hty.withLifetimes
    (fun h => BC.Value.AllFrozen.mono (Γ := Γ.toLftCtx) (Γ' := Γ_r.toLftCtx)
      (fun _ hγ => by rw [hfr]; exact hγ) (hty.frozen h))
    (fun hc => by
      obtain ⟨τ, hl, hf⟩ := hty.forget hc
      exact ⟨τ, hl, hf.mono hfrozenCtx⟩)

/-- The mutual source recursor supports canonical target code while retaining
    exactly the existing weak execution-state invariant. -/
theorem EvalStmt.simulation_with_code {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) : StatementCodeSimulation D Δ Γ Ω n s o := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ Ω n s o _ => StatementCodeSimulation D Δ Γ Ω n s o)
    (motive_2 := fun Γ Ω n b o _ => BlockCodeSimulation D Δ Γ Ω n b o)
  case abort =>
    intros
    rename_i hs ho
    exact CodeStatementCases.abort_case hs ho
  case nop =>
    intros
    rename_i hs ho
    exact CodeStatementCases.nop_case hs ho
  case «return» =>
    intros
    rename_i hs ho
    exact CodeStatementCases.return_case hs ho
  case «break» =>
    intros
    rename_i hs ho
    exact CodeStatementCases.break_case hs ho
  case «continue» =>
    intros
    rename_i hs ho
    exact CodeStatementCases.continue_case hs ho
  case assign =>
    intros
    rename_i hs hrv hp hf hover hc hw he ho
    exact CodeStatementCases.assign_case hs hrv hp hover hc hw he ho
  case assignAbort =>
    intros
    rename_i hs hrv ho
    exact CodeStatementCases.assignAbort_case hs hrv ho
  case free =>
    intros
    rename_i hs hp hf hc hover hw he ho
    exact CodeStatementCases.free_case hs hp rfl hf hover hc hw he ho
  case switchBranch =>
    intros
    rename_i hs hop hun hb hbody ih
    obtain ⟨π', hop'⟩ := Place.unghost hop
    rw [hun] at hop'
    exact CodeStatementCases.switchBranch_case hs hop' hb ih
  case switchFallback =>
    intros
    rename_i hs hop hun hn hbody ih
    obtain ⟨π', hop'⟩ := Place.unghost hop
    rw [hun] at hop'
    exact CodeStatementCases.switchFallback_case hs hop' hn ih
  case switchSymbolic =>
    intros
    rename_i hs hdom htrue hfalse hbc hp hun hexp hbody ih
    rw [Env.Expand.eq_expandFn hexp] at ih
    obtain ⟨π', hp'⟩ := Place.unghost hp
    rw [hun] at hp'
    exact CodeStatementCases.switchSymbolic_case hs htrue hfalse hp' ih
  case «match» =>
    intros
    rename_i hs hp hb hinst hr hbody ih
    -- TODO(exadt-w3): Eval-Match now instantiates the existential lifetimes of the
    -- matched constructor first (`InstExists Γ Ω π Γ_l Ω₁`, -Reveal or -View) and
    -- refines in `Γ_l`: needs that `InstExists` preserves `ExecutionState` (from `Γ`
    -- to `Γ_l`) and is invisible in LLBC (`EnvToLLBC D Δ Ω₁ Ω_l` from
    -- `EnvToLLBC D Δ Ω Ω_l`), then `CodeStatementCases.match_case` restated with the
    -- refinement and the branch evaluated in `Γ_l` from `Ω₁`.
    -- Obstacle (InstExists-Reveal): `ExecutionState` records `hidden_adt(Ω) ⊆ Γ.hidden` but
    -- not that the hidden lists are pairwise distinct. Another ADT value of `Ω` sharing a
    -- lifetime `η_l` of the revealed list keeps `σ(η_l) = γ_l` in its hidden list, and
    -- `γ_l ∉ Γ_l.hidden`, so `ExecutionState Γ_l Ω₁` fails. Needs `Env.HiddenListsDistinct`
    -- in `ExecutionState` (a Lean-only invariant: owner decision), preserved by every case.
    sorry
  case loopOutOfFuel =>
    intros
    rename_i hs hn ho
    exact CodeStatementCases.loopOutOfFuel_case hs hn ho
  case loopContinue =>
    intros
    rename_i hs hn hle hsub hlive hb ht ihb ihs
    exact CodeStatementCases.loopContinue_case hs hn hle hsub hlive ihb ihs
  case loopExit =>
    intros
    rename_i hs hn hle hsub hlive hb hl ih
    exact CodeStatementCases.loopExit_case hs hn hle hsub hlive ih hl
  case callOutOfFuel =>
    intros
    rename_i hs hn ho
    exact CodeStatementCases.callOutOfFuel_case hs hn ho
  case callBodyReturn =>
    intros
    rename_i hs hn hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ hsub hframe
      hbody hle hp hsubout hwout hoverFrame hmove hdrop hpop hwh hpDest hcDest hfDest
      hOverwriteDest hwDest hfinal ho ih
    rename_i Γ_r _ _ _ _ _ _ _ _ _ _ _ _ _ _
    intro sl hcode hstate Ω_l hEnv
    rw [hs, BC.Statement.subst] at hcode
    obtain ⟨αs_l, τs_l, ops_l, rfl, hαCode, htypesCode, hopsCode⟩ :=
      Program.statement_erasure_inv hcode
    simp only [List.length_map] at hαCode
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.initialized_body hd (hαCode.symm.trans hα) hτ hwargs
        hm hi hst hz hops hinputs hΓ
        hsub hbody (fun _ => ih) htypesCode hopsCode hstate hEnv
    obtain ⟨Ω_b_l, rfl, hEnv_b⟩ := hbody_rel.state_inv
    simp only [Outcome.ExecutionState] at hbody_state
    obtain ⟨Ω_p_l, hprepare, hEnv_p, hstate_p⟩ :=
      hsubout.mutable_write_transfer hp hwout hbody_state.1 hEnv_b
    have hhid_p := hwout.hiddenAdt_subset hbody_state.2
      (by rw [hsubout.hiddenAdt_eq]; exact hp.read_at_output.hiddenAdt_subset_of hbody_state.2)
    have hbody_p := hbody_l.reorg_suffix .return Ω_b_l Ω_p_l rfl hprepare
    obtain ⟨w_out, Ω_m_l, hmove_l, hOut, hEnv_m⟩ :=
      EvalOp.toLLBC hstate_p hEnv_p hmove
    simp only [BC.Operand.subst] at hmove_l
    have hframe_l : ∀ bv ∈ Ω_p_l.curFrame.bindings, LLBC.Overwritable Ω_p_l bv.2 := by
      intro bv hbv
      have hrel := hEnv_p.curFrame.bindings
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hbv
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
      exact (hoverFrame _ (List.getElem_mem (hlen ▸ hk))).toLLBC hEnv_p
        (hget k (hlen ▸ hk) hk).2
    have hheld := (hmove.weak_preserves hstate_p).1
    subst hpop
    have hEnv_pop := hEnv_m.popFrame
    have htyR : TyVarCtx.WellFormed D Δ Γ_r := tyVarsWf_withHidden hstate.1.1.tyVarsWf hwh
    have hsDest : ExecutionState D Δ Γ_r _ :=
      ⟨⟨hheld.1.popFrame.recontextualize htyR, Env.ClosedCycles.popFrame hheld.2⟩,
        (Env.hiddenAdt_popFrame_subset _).trans (by
          rw [hwh.2.2.2]
          exact hmove.hiddenAdt_subset hhid_p)⟩
    obtain ⟨π_l, w_dest, hπ, hp_l, hDest⟩ := hpDest.toLLBC hEnv_pop
    simp only [Capa.toLLBC] at hp_l
    have hover_l := hOverwriteDest.toLLBC (.binding rfl rfl hOut hEnv_pop) hDest
    have hleft : OperandPreservation.LayoutTree D Δ _ := OperandPreservation.EnvLayout.read hsDest.layout
      (EnvRead.base (π := ⟨0, []⟩) rfl (.base rfl rfl))
    have hright : OperandPreservation.LayoutTree D Δ _ := OperandPreservation.EnvLayout.read
      (OperandPreservation.EnvLayout.tail hsDest.layout) hpDest.read_at_output
    have hcompat := hcDest.toLLBC_layout hsDest.declsWf hleft hright hOut hDest
    obtain ⟨π'_l, Ω_f_l, hπ', hw_l, hEnv_f⟩ := hwDest.toLLBC hEnv_pop hOut
    have heπ := Option.some.inj (hπ'.symm.trans hπ)
    subst π'_l
    subst hfinal
    subst ho
    refine ⟨.state .unit (Ω_f_l.pushAnon w_dest), ?_,
      .state rfl rfl (hEnv_f.pushAnon hDest), hsDest.store hpDest hcDest hwDest⟩
    exact .callBodyReturn rfl hn hinit_l hbody_p hframe_l hmove_l rfl hp_l
      hover_l hcompat hw_l rfl rfl
  case callBodyStop =>
    intros
    rename_i hs hn hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ hsub hframe
      hbody hstop ih
    intro sl hcode hstate Ω_l hEnv
    rw [hs, BC.Statement.subst] at hcode
    obtain ⟨αs_l, τs_l, ops_l, rfl, hαCode, htypesCode, hopsCode⟩ :=
      Program.statement_erasure_inv hcode
    simp only [List.length_map] at hαCode
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.initialized_body hd (hαCode.symm.trans hα) hτ hwargs
        hm hi hst hz hops hinputs hΓ
        hsub hbody (fun _ => ih) htypesCode hopsCode hstate hEnv
    exact ⟨o_b_l, .callBodyStop rfl hn hinit_l hbody_l
      (hbody_rel.stop hstop), hbody_rel, hbody_state⟩
  case callPtrOutOfFuel =>
    intros
    rename_i hs hn ho
    exact CodeStatementCases.callPtrOutOfFuel_case hs hn ho
  case callPtrBodyReturn =>
    intros
    rename_i hs hn hr hop hγ hd hm hi hτ hσl hσt hops hinputs hwfσ hcons hfresh hΓ hsub
      hframe hbody hle hp hsubout hwout hoverFrame hmove hdrop hpop hwh hpDest hcDest hfDest
      hOverwriteDest hwDest hfinal hr' hΓ'' ho ih
    rename_i Γ_r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    intro sl hcode hstate Ω_l hEnv
    rw [hs, BC.Statement.subst] at hcode
    obtain ⟨op_l, βs_l, ops_l, rfl, hβ, hopCode, hopsCode⟩ := Program.statement_erasure_inv hcode
    obtain ⟨Ω'₀_l, hr_l, hEnv₀, hstate₀⟩ := hr.execution_transfer hstate hEnv
    obtain ⟨w_fn, Ω₀_l, hop_l, hfn, hEnv₁, -⟩ :=
      OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hstate₀.1 hEnv₀
    have hstate₁ : ExecutionState D Δ _ _ :=
      ⟨WeakOperands.tail_fnPtr (hop.weak_preserves hstate₀.1).1, hop.hiddenAdt_tail hstate₀.2⟩
    rw [ToLLBC.cases_iff] at hfn
    obtain ⟨τs_l, hτs_l, rfl⟩ := hfn
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.callPtr_initialized_body hd hm hi hτ hσt hops hinputs hwfσ hΓ hsub hbody
        (fun _ => ih) hτs_l hopsCode hstate₁ hEnv₁
    obtain ⟨Ω_b_l, rfl, hEnv_b⟩ := hbody_rel.state_inv
    simp only [Outcome.ExecutionState] at hbody_state
    obtain ⟨Ω_p_l, hprepare, hEnv_p, hstate_p⟩ :=
      hsubout.mutable_write_transfer hp hwout hbody_state.1 hEnv_b
    have hhid_p := hwout.hiddenAdt_subset hbody_state.2
      (by rw [hsubout.hiddenAdt_eq]; exact hp.read_at_output.hiddenAdt_subset_of hbody_state.2)
    have hbody_p := hbody_l.reorg_suffix .return Ω_b_l Ω_p_l rfl hprepare
    obtain ⟨w_out, Ω_m_l, hmove_l, hOut, hEnv_m⟩ :=
      EvalOp.toLLBC hstate_p hEnv_p hmove
    simp only [BC.Operand.subst] at hmove_l
    have hframe_l : ∀ bv ∈ Ω_p_l.curFrame.bindings, LLBC.Overwritable Ω_p_l bv.2 := by
      intro bv hbv
      have hrel := hEnv_p.curFrame.bindings
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hbv
      obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.mp hrel
      exact (hoverFrame _ (List.getElem_mem (hlen ▸ hk))).toLLBC hEnv_p
        (hget k (hlen ▸ hk) hk).2
    have hheld := (hmove.weak_preserves hstate_p).1
    subst hpop
    have hEnv_pop := hEnv_m.popFrame
    have htyR : TyVarCtx.WellFormed D Δ Γ_r := tyVarsWf_withHidden hstate₁.1.1.tyVarsWf hwh
    have hsDest : ExecutionState D Δ Γ_r _ :=
      ⟨⟨hheld.1.popFrame.recontextualize htyR, Env.ClosedCycles.popFrame hheld.2⟩,
        (Env.hiddenAdt_popFrame_subset _).trans (by
          rw [hwh.2.2.2]
          exact hmove.hiddenAdt_subset hhid_p)⟩
    obtain ⟨π_l, w_dest, hπ, hp_l, hDest⟩ := hpDest.toLLBC hEnv_pop
    simp only [Capa.toLLBC] at hp_l
    have hover_l := hOverwriteDest.toLLBC (.binding rfl rfl hOut hEnv_pop) hDest
    have hleft : OperandPreservation.LayoutTree D Δ _ := OperandPreservation.EnvLayout.read hsDest.layout
      (EnvRead.base (π := ⟨0, []⟩) rfl (.base rfl rfl))
    have hright : OperandPreservation.LayoutTree D Δ _ := OperandPreservation.EnvLayout.read
      (OperandPreservation.EnvLayout.tail hsDest.layout) hpDest.read_at_output
    have hcompat := hcDest.toLLBC_layout hsDest.declsWf hleft hright hOut hDest
    obtain ⟨π'_l, Ω_f_l, hπ', hw_l, hEnv_f⟩ := hwDest.toLLBC hEnv_pop hOut
    have heπ := Option.some.inj (hπ'.symm.trans hπ)
    subst π'_l
    subst hfinal
    subst ho
    obtain ⟨Ω''_l, hr'_l, hEnv'', hstate''⟩ :=
      hr'.execution_transfer (hsDest.store hpDest hcDest hwDest) (hEnv_f.pushAnon hDest)
    refine ⟨.state .unit Ω''_l, ?_, .state rfl rfl hEnv'', hstate''⟩
    exact .callPtrBodyReturn rfl hn hr_l hop_l hd hinit_l hbody_p hframe_l hmove_l rfl hp_l
      hover_l hcompat hw_l rfl hr'_l rfl
  case callPtrBodyStop =>
    intros
    rename_i hs hn hr hop hγ hd hm hi hτ hσl hσt hops hinputs hwfσ hcons hfresh hΓ hsub
      hframe hbody hstop ih
    intro sl hcode hstate Ω_l hEnv
    rw [hs, BC.Statement.subst] at hcode
    obtain ⟨op_l, βs_l, ops_l, rfl, hβ, hopCode, hopsCode⟩ := Program.statement_erasure_inv hcode
    obtain ⟨Ω'₀_l, hr_l, hEnv₀, hstate₀⟩ := hr.execution_transfer hstate hEnv
    obtain ⟨w_fn, Ω₀_l, hop_l, hfn, hEnv₁, -⟩ :=
      OperandSimulation.weak_evalOp_code_transfer hop op_l hopCode hstate₀.1 hEnv₀
    have hstate₁ : ExecutionState D Δ _ _ :=
      ⟨WeakOperands.tail_fnPtr (hop.weak_preserves hstate₀.1).1, hop.hiddenAdt_tail hstate₀.2⟩
    rw [ToLLBC.cases_iff] at hfn
    obtain ⟨τs_l, hτs_l, rfl⟩ := hfn
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.callPtr_initialized_body hd hm hi hτ hσt hops hinputs hwfσ hΓ hsub hbody
        (fun _ => ih) hτs_l hopsCode hstate₁ hEnv₁
    exact ⟨o_b_l, .callPtrBodyStop rfl hn hr_l hop_l hd hinit_l hbody_l
      (hbody_rel.stop hstop), hbody_rel, hbody_state⟩
  case empty =>
    intros
    rename_i hb hr ho
    exact CodeBlockCases.empty_case hb hr ho
  case seqContinue =>
    intros
    rename_i hb hr hs ht ihs ihb
    exact CodeBlockCases.seqContinue_case hb hr ihs ihb
  case seqExit =>
    intros
    rename_i hb hr hs hn ih
    exact CodeBlockCases.seqExit_case hb hr ih hn

theorem EvalBlock.simulation_with_code {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) : BlockCodeSimulation D Δ Γ Ω n b o := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Ω n b o _ => BlockCodeSimulation D Δ Γ Ω n b o)
  case abort => intros; trivial
  case nop => intros; trivial
  case «return» => intros; trivial
  case «break» => intros; trivial
  case «continue» => intros; trivial
  case assign => intros; trivial
  case assignAbort => intros; trivial
  case free => intros; trivial
  case switchBranch => intros; trivial
  case switchFallback => intros; trivial
  case switchSymbolic => intros; trivial
  case «match» => intros; trivial
  case loopOutOfFuel => intros; trivial
  case loopContinue => intros; trivial
  case loopExit => intros; trivial
  case callOutOfFuel => intros; trivial
  case callBodyReturn => intros; trivial
  case callBodyStop => intros; trivial
  case callPtrOutOfFuel => intros; trivial
  case callPtrBodyReturn => intros; trivial
  case callPtrBodyStop => intros; trivial
  case empty =>
    intros
    rename_i hb hr ho
    exact CodeBlockCases.empty_case hb hr ho
  case seqContinue =>
    intros
    rename_i hb hr hs ht htrivial ihb
    exact CodeBlockCases.seqContinue_case hb hr hs.simulation_with_code ihb
  case seqExit =>
    intros
    rename_i hb hr hs hn htrivial
    exact CodeBlockCases.seqExit_case hb hr hs.simulation_with_code hn

theorem EvalStmt.simulation_with_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) : StatementSimulation D Δ Γ Ω n s o :=
  h.simulation_with_code.fixed

theorem EvalBlock.simulation_with_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) : BlockSimulation D Δ Γ Ω n b o :=
  h.simulation_with_code.fixed

/-- Fixed public statement contract, specialized from code-parametric simulation. -/
theorem EvalStmt.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {n : Nat} {s : BC.Statement} {o_r : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hhid : Ω_r.hiddenAdt ⊆ Γ.hidden)
    (hEnv : EnvToLLBC D Δ Ω_r Ω_l) (he : EvalStmt D Δ Γ Ω_r n s o_r) :
    ∃ o_l, LLBC.EvalStmt D Ω_l n (BC.Statement.subst Δ.layoutSubst s) o_l ∧
      OutcomeToLLBC D Δ o_r o_l := by
  obtain ⟨o_l, ht, ho, hs⟩ := he.simulation_with_state (ExecutionState.of_simInv hinv hhid) Ω_l hEnv
  exact ⟨o_l, ht, ho⟩

/-- Fixed public block contract, specialized from code-parametric simulation. -/
theorem EvalBlock.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {n : Nat} {b : BC.Block} {o_r : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hhid : Ω_r.hiddenAdt ⊆ Γ.hidden)
    (hEnv : EnvToLLBC D Δ Ω_r Ω_l) (he : EvalBlock D Δ Γ Ω_r n b o_r) :
    ∃ o_l, LLBC.EvalBlock D Ω_l n (BC.Block.subst Δ.layoutSubst b) o_l ∧
      OutcomeToLLBC D Δ o_r o_l := by
  obtain ⟨o_l, ht, ho, hs⟩ := he.simulation_with_state (ExecutionState.of_simInv hinv hhid) Ω_l hEnv
  exact ⟨o_l, ht, ho⟩

end BorrowCheck.LLBCA

end
