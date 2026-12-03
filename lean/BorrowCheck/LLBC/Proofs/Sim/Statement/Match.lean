module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Refinement
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blocks
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyOutcome

@[expose] public section

namespace BorrowCheck.LLBC

theorem EvalStmt.return_inv {D : BC.DeclCtx} {Ω : Env} {n : Nat} {o : Outcome}
    (he : EvalStmt D Ω n .return o) : o = .state .return Ω := by
  cases he with
  | abort hs ho => cases hs
  | nop hs ho => cases hs
  | «return» hs ho => exact ho
  | «break» hs ho => cases hs
  | «continue» hs ho => cases hs
  | assign hs hv hp hm hc hw he ho => cases hs
  | assignAbort hs hrv ho => cases hs
  | free hs hp hm hc hw he ho => cases hs
  | switchBranch hs he hb hbody => cases hs
  | switchFallback hs he hb hbody => cases hs
  | «match» hs hr hp hb hbody => cases hs
  | loopOutOfFuel hs hn ho => cases hs
  | loopContinue hs hn hb he => cases hs
  | loopExit hs hn hb ho => cases hs
  | callOutOfFuel hs hn ho => cases hs
  | callBodyReturn hs hn hi hb hm he hp hd hc hw he' ho => cases hs
  | callBodyStop hs hn hi hb ho => cases hs
  | callPtrOutOfFuel hs => cases hs
  | callPtrBodyReturn hs => cases hs
  | callPtrBodyStop hs => cases hs

theorem EvalBlock.return_reorg {D : BC.DeclCtx} {Ω : Env} {n : Nat} {o : Outcome}
    (he : EvalBlock D Ω n [.return] o) :
    ∃ Ω', Reorg D Ω Ω' ∧ o = .state .return Ω' := by
  cases he with
  | empty hb hr ho => cases hb
  | seqContinue hb hr hs htail =>
      cases hb
      have ho := hs.return_inv
      cases ho
  | seqExit hb hr hs hunit =>
      cases hb
      exact ⟨_, hr, hs.return_inv⟩

theorem EvalStmt.match_return_reorg {D : BC.DeclCtx} {Ω : Env} {n c : Nat}
    {p : BC.Place} {o : Outcome}
    (he : EvalStmt D Ω n (.match p (BC.PartialMap.ofList [(c, [.return])])) o) :
    ∃ Ω', Reorg D Ω Ω' ∧ o = .state .return Ω' := by
  cases he with
  | abort hs ho => cases hs
  | nop hs ho => cases hs
  | «return» hs ho => cases hs
  | «break» hs ho => cases hs
  | «continue» hs ho => cases hs
  | assign hs hv hp hm hc hw he ho => cases hs
  | assignAbort hs hrv ho => cases hs
  | free hs hp hm hc hw he ho => cases hs
  | switchBranch hs he hb hbody => cases hs
  | switchFallback hs he hb hbody => cases hs
  | @«match» _ _ _ c' _ _ _ _ _ _ _ b_l _ hs hr hp hb hbody =>
      cases hs
      rw [BC.PartialMap.getElem?_ofList] at hb
      have hb' : b_l = [.return] := by
        simp only [List.lookup] at hb
        cases hcb : (c' == c) with
        | true =>
            rw [hcb] at hb
            exact (Option.some.inj hb).symm
        | false =>
            rw [hcb] at hb
            cases hb
      subst hb'
      obtain ⟨Ω', hr', ho⟩ := hbody.return_reorg
      exact ⟨Ω', hr.trans hr', ho⟩
  | loopOutOfFuel hs hn ho => cases hs
  | loopContinue hs hn hb he => cases hs
  | loopExit hs hn hb ho => cases hs
  | callOutOfFuel hs hn ho => cases hs
  | callBodyReturn hs hn hi hb hm he hp hd hc hw he' ho => cases hs
  | callBodyStop hs hn hi hb ho => cases hs
  | callPtrOutOfFuel hs => cases hs
  | callPtrBodyReturn hs => cases hs
  | callPtrBodyStop hs => cases hs

end BorrowCheck.LLBC

namespace BorrowCheck.LLBCA

theorem Place.match_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {T : String} {c : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Ty} {vs : List Value}
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs) π)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ (π_l : LLBC.Path) (τs_l : List BC.Ty) (ws : List LLBC.Value),
      LLBC.Place Ω_l p .immut (.adt T c τs_l ws) π_l := by
  obtain ⟨π_l, w, hπ, hp_l, hv⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hv
  obtain ⟨τs_l, ws, rfl, htypes, hvalues⟩ := hv
  exact ⟨π_l, τs_l, ws, hp_l⟩

/-- A set of variants matched in LLBCα is an ordinary ADT value of its actual
    constructor in LLBC (`ToLLBC-Variants`). -/
theorem Place.matchVariants_toLLBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {T : String} {c : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (hp : Place Γ Ω p .immut (.variants T c τs vs V) π)
    (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ∃ (π_l : LLBC.Path) (τs_l : List BC.Ty) (ws : List LLBC.Value),
      LLBC.Place Ω_l p .immut (.adt T c τs_l ws) π_l := by
  obtain ⟨π_l, w, hπ, hp_l, hv⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hv
  obtain ⟨τs_l, ws, rfl, -⟩ := hv
  exact ⟨π_l, τs_l, ws, hp_l⟩

/-- A conditional match case: the branch simulation is supplied separately,
    not asserted as a general recursive statement theorem. -/
theorem matchCons_toLLBC_of_branch {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {T : String} {c n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Ty} {vs : List Value} {branches : BC.PartialMap Nat BC.Block}
    {b : BC.Block} {o : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs) π)
    (hget : branches[c]? = some b) (hbody : EvalBlock D Δ Γ Ω n b o)
    (ih : ∀ {Ω_b : LLBC.Env}, RefinementSimulation.State D Δ Ω →
      EnvToLLBC D Δ Ω Ω_b → EvalBlock D Δ Γ Ω n b o →
      ∃ o_b, LLBC.EvalBlock D Ω_b n (BC.Block.subst Δ.layoutSubst b) o_b ∧
        OutcomeToLLBC D Δ o o_b) :
    ∃ o_l, LLBC.EvalStmt D Ω_l n
      (BC.Statement.subst Δ.layoutSubst (.match p branches)) o_l ∧
      OutcomeToLLBC D Δ o o_l := by
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
  obtain ⟨o_l, he, ho⟩ := ih (RefinementSimulation.State.of_simInv hinv) hEnv hbody
  refine ⟨o_l, ?_, ho⟩
  simp only [BC.Statement.subst]
  refine .match rfl (.refl rfl) hp_l ?_ he
  rw [Call.substCtorBranches_eq_map]
  exact BC.PartialMap.getElem?_map_of_getElem? hget

/-- Match the initial constructor, then execute transported refinement as the
    branch block's leading reorganization. No refined constructor is required. -/
theorem matchAdt_toLLBC_of_branch {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {Ω_l : LLBC.Env} {p : BC.Place} {π : Path}
    {T : String} {c n : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Ty} {vs : List Value} {branches : BC.PartialMap Nat BC.Block}
    {b : BC.Block} {o : Outcome}
    (hinv : LLBC.SimInv D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs) π)
    (hget : branches[c]? = some b) (href : RawRefine D Δ Γ Ω Ω')
    (hbody : EvalBlock D Δ Γ Ω' n b o)
    (ih : ∀ {Ω_b : LLBC.Env}, RefinementSimulation.State D Δ Ω' →
      EnvToLLBC D Δ Ω' Ω_b → EvalBlock D Δ Γ Ω' n b o →
      ∃ o_b, LLBC.EvalBlock D Ω_b n (BC.Block.subst Δ.layoutSubst b) o_b ∧
        OutcomeToLLBC D Δ o o_b) :
    ∃ o_l, LLBC.EvalStmt D Ω_l n
      (BC.Statement.subst Δ.layoutSubst (.match p branches)) o_l ∧
      OutcomeToLLBC D Δ o o_l := by
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
  obtain ⟨Ω_b, hr, hEnv', hs⟩ := RawRefine.toLLBC hinv hEnv href
  obtain ⟨o_l, he, ho⟩ := ih hs hEnv' hbody
  refine ⟨o_l, ?_, ho⟩
  simp only [BC.Statement.subst]
  refine .match rfl (.refl rfl) hp_l ?_ (LLBC.EvalBlock.preReorg hr he)
  rw [Call.substCtorBranches_eq_map]
  exact BC.PartialMap.getElem?_map_of_getElem? hget

end BorrowCheck.LLBCA

end
