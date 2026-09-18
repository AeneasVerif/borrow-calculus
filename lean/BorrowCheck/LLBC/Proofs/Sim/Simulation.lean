module

public import BorrowCheck.LLBC.Proofs.Sim.StatementCases
public import BorrowCheck.LLBC.Proofs.Sim.Statement

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The actual mutual source recursor, with explicit weak-state preservation.
    This sweep scaffold is admission-dependent; it is not a completed proof. -/
theorem EvalStmt.simulation_with_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    (h : EvalStmt D Δ Γ Ω n s o) : StatementSimulation D Δ Γ Ω n s o := by
  apply EvalStmt.rec (t := h)
    (motive_1 := fun Γ Ω n s o _ => StatementSimulation D Δ Γ Ω n s o)
    (motive_2 := fun Γ Ω n b o _ => BlockSimulation D Δ Γ Ω n b o)
  case abort =>
    intros
    rename_i hs ho
    exact StatementCases.abort_case hs ho
  case nop =>
    intros
    rename_i hs ho
    exact StatementCases.nop_case hs ho
  case «return» =>
    intros
    rename_i hs ho
    exact StatementCases.return_case hs ho
  case «break» =>
    intros
    rename_i hs ho
    exact StatementCases.break_case hs ho
  case «continue» =>
    intros
    rename_i hs ho
    exact StatementCases.continue_case hs ho
  case assign =>
    intros
    rename_i hs hrv hp hf hc hw he ho
    exact StatementCases.assign_case hs hrv hp hf hc hw he ho
  case free =>
    intros
    rename_i hs hp hf hc hw he ho
    exact StatementCases.free_case hs hp rfl hf hc hw he ho
  case switchBranch =>
    intros
    rename_i hs hop hb hbody ih
    exact StatementCases.switchBranch_case hs hop hb ih
  case switchFallback =>
    intros
    rename_i hs hop hn hbody ih
    exact StatementCases.switchFallback_case hs hop hn ih
  case matchCons =>
    intros
    rename_i hs hp hb hbody ih
    /- TODO(match-constructor-realization): Eval-Match-Cons selects a constructor
       through Ω.toBC, not a concrete LLBCα place. The weak invariant permits a dangling SB whose
       stored view is that constructor. BC can then access *p, but LLBC's
       PlaceProj-Deref-SharedBorrow requires the missing loan. The missing
       obligation is realization of this BC access by a concrete LLBC place;
       neither the rule nor the simulation invariant supplies it. -/
    sorry
  case matchAdt =>
    intros
    rename_i hs ha hp hd hb hshared hw hr hto hbody ih
    exact StatementCases.matchAdt_case hs hp hb hr ih
  case loopOutOfFuel =>
    intros
    rename_i hs hn ho
    exact StatementCases.loopOutOfFuel_case hs hn ho
  case loopContinue =>
    intros
    rename_i hs hn hle hsub hlive hb ht ihb ihs
    exact StatementCases.loopContinue_case hs hn hle hsub hlive ihb ihs
  case loopExit =>
    intros
    rename_i hs hn hle hsub hlive hb hl ih
    exact StatementCases.loopExit_case hs hn hle hsub hlive ih hl
  case callOutOfFuel =>
    intros
    rename_i hs hn ho
    exact StatementCases.callOutOfFuel_case hs hn ho
  case callBodyReturn =>
    intros
    rename_i hs hn hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ hsub hframe
      hbody hle hp hsubout hwout hmove hdrop hpop hpDest hcDest hfDest
      hwDest hfinal ho ih
    intro hstate Ω_l hEnv
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.initialized_body hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ
        hsub hframe ih hstate hEnv
    obtain ⟨Ω_b_l, rfl, hEnv_b⟩ := hbody_rel.state_inv
    /- Certified current auxiliary output-state failure: a real body moves
       Box(SL none) into outVar and returns with a genuinely weak state.
       Output subtyping removes the SL; move/pop/store leave its caller SB
       unlinked. Pop retains callee values anonymously and does not itself
       remove the SL. WeakCallReturn.all_return_hypotheses, provided_body,
       source_call, positive_target and a14_failure in the current report
       certify the non-vacuous arbitrary-target body IH and the complete
       source/target chains. The target removes the SL legally before return;
       the public related target outcome exists, only the final weak state fails. -/
    sorry
  case callBodyStop =>
    intros
    rename_i hs hn hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ hsub hframe
      hbody hstop ih
    intro hstate Ω_l hEnv
    obtain ⟨b_l, Ω_e_l, o_b_l, hinit_l, hbody_l, hbody_rel, hbody_state⟩ :=
      Call.initialized_body hd hα hτ hwargs hm hi hsl hst hz hops hinputs hf hΓ
        hsub hframe ih hstate hEnv
    exact ⟨o_b_l, .callBodyStop (by rw [hs]; rfl) hn hinit_l hbody_l
      (hbody_rel.stop hstop), hbody_rel, hbody_state⟩
  case empty =>
    intros
    rename_i hb hr ho
    exact BlockCases.empty_case hb hr ho
  case seqContinue =>
    intros
    rename_i hb hr hs ht ihs ihb
    exact BlockCases.seqContinue_case hb hr ihs ihb
  case seqExit =>
    intros
    rename_i hb hr hs hn ih
    exact BlockCases.seqExit_case hb hr ih hn

theorem EvalBlock.simulation_with_state {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (h : EvalBlock D Δ Γ Ω n b o) : BlockSimulation D Δ Γ Ω n b o := by
  apply EvalBlock.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Ω n b o _ => BlockSimulation D Δ Γ Ω n b o)
  case abort => intros; trivial
  case nop => intros; trivial
  case «return» => intros; trivial
  case «break» => intros; trivial
  case «continue» => intros; trivial
  case assign => intros; trivial
  case free => intros; trivial
  case switchBranch => intros; trivial
  case switchFallback => intros; trivial
  case matchCons => intros; trivial
  case matchAdt => intros; trivial
  case loopOutOfFuel => intros; trivial
  case loopContinue => intros; trivial
  case loopExit => intros; trivial
  case callOutOfFuel => intros; trivial
  case callBodyReturn => intros; trivial
  case callBodyStop => intros; trivial
  case empty =>
    intros
    rename_i hb hr ho
    exact BlockCases.empty_case hb hr ho
  case seqContinue =>
    intros
    rename_i hb hr hs ht htrivial ihb
    exact BlockCases.seqContinue_case hb hr hs.simulation_with_state ihb
  case seqExit =>
    intros
    rename_i hb hr hs hn htrivial
    exact BlockCases.seqExit_case hb hr hs.simulation_with_state hn

/-- Fixed public statement contract. Admission-dependent during the frozen-rule sweep. -/
theorem EvalStmt.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {n : Nat} {s : BC.Statement} {o_r : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalStmt D Δ Γ Ω_r n s o_r) :
    ∃ o_l, LLBC.EvalStmt D Ω_l n (BC.Statement.subst Δ.layoutSubst s) o_l ∧
      OutcomeToLLBC D Δ o_r o_l := by
  obtain ⟨o_l, ht, ho, hs⟩ := he.simulation_with_state (ExecutionState.of_simInv hinv) Ω_l hEnv
  exact ⟨o_l, ht, ho⟩

/-- Fixed public block contract. Admission-dependent during the frozen-rule sweep. -/
theorem EvalBlock.toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} {n : Nat} {b : BC.Block} {o_r : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (he : EvalBlock D Δ Γ Ω_r n b o_r) :
    ∃ o_l, LLBC.EvalBlock D Ω_l n (BC.Block.subst Δ.layoutSubst b) o_l ∧
      OutcomeToLLBC D Δ o_r o_l := by
  obtain ⟨o_l, ht, ho, hs⟩ := he.simulation_with_state (ExecutionState.of_simInv hinv) Ω_l hEnv
  exact ⟨o_l, ht, ho⟩

end BorrowCheck.LLBCA

end
