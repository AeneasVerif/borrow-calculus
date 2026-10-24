module

public import BorrowCheck.PL.Proofs.Simulation.Relation
public import BorrowCheck.PL.Proofs.Renaming
public import BorrowCheck.LLBC.EvalStatement
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Place
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Reorg
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Assign
public import BorrowCheck.PL.Proofs.Simulation.Proofs.Call
public import BorrowCheck.PL.Proofs.Simulation.Proofs.CallReturn

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Simulation invariant and theorem

See `doc/Proofs/PL_sim.typ`, section *Simulation invariant and theorem*. -/

/-- `SimInv_𝒟((H, Ω_l), Ω_r)`. `wf_decls(𝒟)` is `BC.DeclCtx.WellFormed`; `closed` is PL's closed-state predicate
    `State.Closed`. The same `σ` works at every depth; a subsequent execution
    may use a different substitution. -/
def SimInv (D : BC.DeclCtx) (S : State) (Ω_r : LLBC.Env) : Prop :=
  D.WellFormed ∧ EnvInv D Ω_r ∧ S.Closed ∧
    ∃ σ : IdSubst, Separated S.env Ω_r σ ∧
      ∀ n, EnvRel D S.heap Ω_r σ n S.env Ω_r

/-- `out_rel_𝒟(o_l, o_r)`, by cases on the LLBC outcome `o_r`. -/
def OutRel (D : BC.DeclCtx) (o_l : Outcome) : LLBC.Outcome → Prop
  | .abort => o_l = .abort
  | .outOfFuel => o_l = .outOfFuel
  | .state r Ω'_r => ∃ S', o_l = .state r S' ∧ SimInv D S' Ω'_r

/-! ## Outcome lemmas -/

theorem OutRel.isUnit {D : BC.DeclCtx} {o_l : Outcome} {o_r : LLBC.Outcome}
    (h : OutRel D o_l o_r) (hu : o_l.isUnit) : o_r.isUnit := by
  obtain ⟨S, hS⟩ := hu
  subst hS
  cases o_r with
  | abort => cases h
  | outOfFuel => cases h
  | state r Ω =>
      obtain ⟨S', he, _⟩ := h
      cases he
      exact ⟨Ω, rfl⟩

theorem OutRel.lift {D : BC.DeclCtx} {o_l : Outcome} {o_r o'_r : LLBC.Outcome}
    (h : OutRel D o_l o_r) (hlift : o_r.lift = some o'_r) :
    ∃ o'_l, o_l.lift = some o'_l ∧ OutRel D o'_l o'_r := by
  cases o_r with
  | abort =>
      cases h
      cases hlift
      exact ⟨.abort, rfl, rfl⟩
  | outOfFuel =>
      cases h
      cases hlift
      exact ⟨.outOfFuel, rfl, rfl⟩
  | state r Ω =>
      obtain ⟨S', he, hinv⟩ := h
      subst he
      cases r with
      | unit => cases hlift
      | «return» =>
          cases hlift
          exact ⟨.state .return S', rfl, S', rfl, hinv⟩
      | «break» m =>
          cases m with
          | zero =>
              cases hlift
              exact ⟨.state .unit S', rfl, S', rfl, hinv⟩
          | succ m =>
              cases hlift
              exact ⟨.state (.break m) S', rfl, S', rfl, hinv⟩
      | «continue» m =>
          cases m with
          | zero => cases hlift
          | succ m =>
              cases hlift
              exact ⟨.state (.continue m) S', rfl, S', rfl, hinv⟩

theorem OutRel.stop {D : BC.DeclCtx} {o_l : Outcome} {o_r : LLBC.Outcome}
    (h : OutRel D o_l o_r) (hstop : o_r = .abort ∨ o_r = .outOfFuel) :
    o_l = .abort ∨ o_l = .outOfFuel := by
  rcases hstop with hstop | hstop
  · subst hstop
    exact Or.inl h
  · subst hstop
    exact Or.inr h

/-- The statement simulation in the form consumed by the mutual induction. -/
def StmtSim (D : BC.DeclCtx) (Ω : LLBC.Env) (k : Nat) (s : BC.Statement)
    (o_r : LLBC.Outcome) : Prop :=
  ∀ S, SimInv D S Ω → ∃ o_l, PL.EvalStmt D S k s o_l ∧ OutRel D o_l o_r

/-- Block counterpart of `StmtSim`. -/
def BlockSim (D : BC.DeclCtx) (Ω : LLBC.Env) (k : Nat) (b : BC.Block)
    (o_r : LLBC.Outcome) : Prop :=
  ∀ S, SimInv D S Ω → ∃ o_l, PL.EvalBlock D S k b o_l ∧ OutRel D o_l o_r

/-! ## Block rules, shared by both inductions -/

theorem BlockSim.empty {D : BC.DeclCtx} {Ω Ω' : LLBC.Env} {k : Nat}
    (hreorg : LLBC.Reorg D Ω Ω') : BlockSim D Ω k [] (.state .unit Ω') := by
  intro S hinv
  exact ⟨.state .unit S, PL.EvalBlock.empty rfl rfl, S, rfl, hinv.1, Reorg.sim hreorg hinv.2⟩

theorem BlockSim.seqContinue {D : BC.DeclCtx} {Ω Ω₁ Ω₂ : LLBC.Env} {k : Nat}
    {s : BC.Statement} {b' : BC.Block} {o_r : LLBC.Outcome}
    (hreorg : LLBC.Reorg D Ω Ω₁) (hs : StmtSim D Ω₁ k s (.state .unit Ω₂))
    (hb : BlockSim D Ω₂ k b' o_r) : BlockSim D Ω k (s :: b') o_r := by
  intro S hinv
  have hinv₁ : SimInv D S Ω₁ := ⟨hinv.1, Reorg.sim hreorg hinv.2⟩
  obtain ⟨o_s, hstmt, hout⟩ := hs S hinv₁
  obtain ⟨S₁, ho_s, hinv₂⟩ := hout
  subst ho_s
  obtain ⟨o_l, hblock, hout'⟩ := hb S₁ hinv₂
  exact ⟨o_l, PL.EvalBlock.seqContinue rfl hstmt hblock, hout'⟩

theorem BlockSim.seqExit {D : BC.DeclCtx} {Ω Ω₁ : LLBC.Env} {k : Nat}
    {s : BC.Statement} {b' : BC.Block} {o_r : LLBC.Outcome}
    (hreorg : LLBC.Reorg D Ω Ω₁) (hs : StmtSim D Ω₁ k s o_r) (hnot : ¬ o_r.isUnit) :
    BlockSim D Ω k (s :: b') o_r := by
  intro S hinv
  have hinv₁ : SimInv D S Ω₁ := ⟨hinv.1, Reorg.sim hreorg hinv.2⟩
  obtain ⟨o_l, hstmt, hout⟩ := hs S hinv₁
  exact ⟨o_l, PL.EvalBlock.seqExit rfl hstmt (fun hu => hnot (hout.isUnit hu)), hout⟩

/-- The operand giving a function pointer is matched by the PL operand, which
    yields the same function pointer, and the state stays related to the LLBC
    state after the operand evaluation. -/
theorem EvalOp.sim_fnPtr {D : BC.DeclCtx} {S : State} {Ω Ω₀ : LLBC.Env} {op : BC.Operand}
    {f : String} {τs : List BC.Value} (hD : D.WellFormed)
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hop : LLBC.EvalOp D Ω op (.fnPtr f τs) Ω₀) :
    PL.EvalOp D S op (.fnPtr f τs) ∧
      (EnvInv D Ω₀ ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω₀ σ ∧
        ∀ n, EnvRel D S.heap Ω₀ σ n S.env Ω₀) := by
  obtain ⟨tmp, htmp⟩ := fresh_string (opVars op)
  obtain ⟨v_l, φ, hev, _, hvi⟩ := EvalOp.simV hD hop (m := 0) (VInv.init (tmp := tmp) hinv) htmp
  have hvl := hvi.rootFnPtr
  subst hvl
  exact ⟨hev, hvi.popFnPtr⟩

theorem EvalStmt.simulation_aux {D : BC.DeclCtx} {Ω : LLBC.Env} {k : Nat}
    {s : BC.Statement} {o_r : LLBC.Outcome} (heval : LLBC.EvalStmt D Ω k s o_r) :
    StmtSim D Ω k s o_r := by
  induction heval using LLBC.EvalStmt.rec
    (motive_2 := fun Ω k b o_r (_ : LLBC.EvalBlock D Ω k b o_r) => BlockSim D Ω k b o_r) with
  | abort hs ho =>
      intro S _
      subst hs ho
      exact ⟨.abort, PL.EvalStmt.abort rfl rfl, rfl⟩
  | nop hs ho =>
      intro S hinv
      subst hs ho
      exact ⟨.state .unit S, PL.EvalStmt.nop rfl rfl, S, rfl, hinv⟩
  | «return» hs ho =>
      intro S hinv
      subst hs ho
      exact ⟨.state .return S, PL.EvalStmt.return rfl rfl, S, rfl, hinv⟩
  | «break» hs ho =>
      intro S hinv
      subst hs ho
      exact ⟨.state (.break _) S, PL.EvalStmt.break rfl rfl, S, rfl, hinv⟩
  | «continue» hs ho =>
      intro S hinv
      subst hs ho
      exact ⟨.state (.continue _) S, PL.EvalStmt.continue rfl rfl, S, rfl, hinv⟩
  | assign hs hrv hplace hover hcompat hwrite hΩ' ho =>
      intro S hinv
      subst hs hΩ' ho
      obtain ⟨S', heval', hinv'⟩ := Assign.sim hinv.1 hinv.2 hrv hplace hover hcompat hwrite
      exact ⟨.state .unit S', heval', S', rfl, hinv.1, hinv'⟩
  | assignAbort hs hrv ho =>
      intro S hinv
      subst hs ho
      obtain ⟨tmp, htmp⟩ := fresh_string (rvVars _)
      exact ⟨.abort, PL.EvalStmt.assignAbort rfl (EvalRvAbort.simV hinv.1 hinv.2 hrv htmp) rfl,
        rfl⟩
  | free hs hplace hover hcompat hwrite hΩ' ho =>
      intro S hinv
      subst hs hΩ' ho
      obtain ⟨S', heval', hinv'⟩ := Free.sim hinv.2 hplace hover hcompat hwrite
      exact ⟨.state .unit S', heval', S', rfl, hinv.1, hinv'⟩
  | switchBranch hs hplace hbranch _ ih =>
      intro S hinv
      subst hs
      obtain ⟨_, henv, _, σ, _, hrel⟩ := id hinv
      obtain ⟨w_l, π, hpl, hw⟩ := Place.sim (σ := σ) henv hrel hplace
      have hlit := (hw 1).lit_inv
      subst hlit
      obtain ⟨o_l, hblock, hout⟩ := ih S hinv
      exact ⟨o_l, PL.EvalStmt.switchBranch rfl hpl hbranch hblock, hout⟩
  | switchFallback hs hplace hnot _ ih =>
      intro S hinv
      subst hs
      obtain ⟨_, henv, _, σ, _, hrel⟩ := id hinv
      obtain ⟨w_l, π, hpl, hw⟩ := Place.sim (σ := σ) henv hrel hplace
      have hlit := (hw 1).lit_inv
      subst hlit
      obtain ⟨o_l, hblock, hout⟩ := ih S hinv
      exact ⟨o_l, PL.EvalStmt.switchFallback rfl hpl hnot hblock, hout⟩
  | «match» hs hreorg hplace hbranch _ ih =>
      intro S hinv
      subst hs
      have hinv₁ : SimInv D S _ := ⟨hinv.1, Reorg.sim hreorg hinv.2⟩
      obtain ⟨_, henv, _, σ, _, hrel⟩ := id hinv₁
      obtain ⟨w_l, π, hpl, hw⟩ := Place.sim (σ := σ) henv hrel hplace
      obtain ⟨vs_l, hadt, _⟩ := (hw 1).adt_inv
      subst hadt
      obtain ⟨o_l, hblock, hout⟩ := ih S hinv₁
      exact ⟨o_l, PL.EvalStmt.match rfl hpl hbranch hblock, hout⟩
  | loopOutOfFuel hs hn ho =>
      intro S _
      subst hs hn ho
      exact ⟨.outOfFuel, PL.EvalStmt.loopOutOfFuel rfl rfl rfl, rfl⟩
  | loopContinue hs hn _ _ ihb ihs =>
      intro S hinv
      subst hs hn
      obtain ⟨o_b, hblock, hout⟩ := ihb S hinv
      obtain ⟨S', ho_b, hinv'⟩ := hout
      subst ho_b
      obtain ⟨o_l, hstmt, hout'⟩ := ihs S' hinv'
      exact ⟨o_l, PL.EvalStmt.loopContinue rfl rfl hblock hstmt, hout'⟩
  | loopExit hs hn _ hlift ih =>
      intro S hinv
      subst hs hn
      obtain ⟨o_b, hblock, hout⟩ := ih S hinv
      obtain ⟨o_l, hlift', hout'⟩ := hout.lift hlift
      exact ⟨o_l, PL.EvalStmt.loopExit rfl rfl hblock hlift', hout'⟩
  | callOutOfFuel hs hn ho =>
      intro S _
      subst hs hn ho
      exact ⟨.outOfFuel, PL.EvalStmt.callOutOfFuel rfl rfl rfl, rfl⟩
  | callBodyReturn hs hn hinit _ hover₁ hmove hΩ₃ hplace hover hcompat hwrite hΩ' ho ih =>
      intro S hinv
      subst hs hn hΩ₃ hΩ' ho
      obtain ⟨S_e, hinit', hinv_e⟩ := CallInit.sim hinv.1 hinv.2 hinit
      obtain ⟨o_b, hblock, hout⟩ := ih S_e ⟨hinv.1, hinv_e⟩
      obtain ⟨S₁, ho_b, hinv₁⟩ := hout
      subst ho_b
      obtain ⟨bs, hbs, hSe⟩ : ∃ bs : Env, (∀ e ∈ bs, e ≠ .frame) ∧
          S_e.env = bs ++ .frame :: S.env := by
        cases hinit' with
        | init _ _ _ _ _ _ _ _ _ _ _ halloc _ => exact AllocFrame.env halloc
      have hS₁ : S₁.env = bs ++ .frame :: S.env := by
        rw [EvalBlock.env_eq hblock _ _ rfl, hSe]
      obtain ⟨v_l, H₃, x_d, π, hev, hpop, hpl, hvc, hW, henv', hcl', σ', hsep', hrel'⟩ :=
        CallReturn.sim hinv.1 hinv₁.2 hS₁ hbs hover₁ hmove hplace hover hcompat hwrite
      exact ⟨_, PL.EvalStmt.callBodyReturn rfl rfl hinit' hblock hev hpop hpl hvc hW rfl,
        _, rfl, hinv.1, henv', hcl', σ', hsep', hrel'⟩
  | callBodyStop hs hn hinit _ hstop ih =>
      intro S hinv
      subst hs hn
      obtain ⟨S_e, hinit', hinv_e⟩ := CallInit.sim hinv.1 hinv.2 hinit
      obtain ⟨o_l, hblock, hout⟩ := ih S_e ⟨hinv.1, hinv_e⟩
      exact ⟨o_l, PL.EvalStmt.callBodyStop rfl rfl hinit' hblock (hout.stop hstop), hout⟩
  | callPtrOutOfFuel hs hn ho =>
      intro S _
      subst hs hn ho
      exact ⟨.outOfFuel, PL.EvalStmt.callPtrOutOfFuel rfl rfl rfl, rfl⟩
  | callPtrBodyReturn hs hn hreorg₀ hop hfd hinit _ hover₁ hmove hΩ₃ hplace hover hcompat
      hwrite hΩ₅ hreorg₁ ho ih =>
      intro S hinv₀
      subst hs hn hΩ₃ hΩ₅ ho
      have hinv : SimInv D S _ := ⟨hinv₀.1, Reorg.sim hreorg₀ hinv₀.2⟩
      obtain ⟨hevop, hinv₀'⟩ := EvalOp.sim_fnPtr hinv.1 hinv.2 hop
      obtain ⟨S_e, hinit', hinv_e⟩ := CallInit.sim hinv.1 hinv₀' hinit
      obtain ⟨o_b, hblock, hout⟩ := ih S_e ⟨hinv.1, hinv_e⟩
      obtain ⟨S₁, ho_b, hinv₁⟩ := hout
      subst ho_b
      obtain ⟨bs, hbs, hSe⟩ : ∃ bs : Env, (∀ e ∈ bs, e ≠ .frame) ∧
          S_e.env = bs ++ .frame :: S.env := by
        cases hinit' with
        | init _ _ _ _ _ _ _ _ _ _ _ halloc _ => exact AllocFrame.env halloc
      have hS₁ : S₁.env = bs ++ .frame :: S.env := by
        rw [EvalBlock.env_eq hblock _ _ rfl, hSe]
      obtain ⟨v_l, H₃, x_d, π, hev, hpop, hpl, hvc, hW, henv', hcl', σ', hsep', hrel'⟩ :=
        CallReturn.sim hinv.1 hinv₁.2 hS₁ hbs hover₁ hmove hplace hover hcompat hwrite
      exact ⟨_, PL.EvalStmt.callPtrBodyReturn rfl rfl hevop hfd hinit' hblock hev hpop hpl hvc
        hW rfl, _, rfl, hinv.1, Reorg.sim hreorg₁ ⟨henv', hcl', σ', hsep', hrel'⟩⟩
  | callPtrBodyStop hs hn hreorg₀ hop hfd hinit _ hstop ih =>
      intro S hinv₀
      subst hs hn
      have hinv : SimInv D S _ := ⟨hinv₀.1, Reorg.sim hreorg₀ hinv₀.2⟩
      obtain ⟨hevop, hinv₀'⟩ := EvalOp.sim_fnPtr hinv.1 hinv.2 hop
      obtain ⟨S_e, hinit', hinv_e⟩ := CallInit.sim hinv.1 hinv₀' hinit
      obtain ⟨o_l, hblock, hout⟩ := ih S_e ⟨hinv.1, hinv_e⟩
      exact ⟨o_l, PL.EvalStmt.callPtrBodyStop rfl rfl hevop hfd hinit' hblock (hout.stop hstop),
        hout⟩
  | empty hb hreorg ho =>
      subst hb ho
      exact BlockSim.empty hreorg
  | seqContinue hb hreorg _ _ ihs ihb =>
      subst hb
      exact BlockSim.seqContinue hreorg ihs ihb
  | seqExit hb hreorg _ hnot ih =>
      subst hb
      exact BlockSim.seqExit hreorg ih hnot

theorem EvalBlock.simulation_aux {D : BC.DeclCtx} {Ω : LLBC.Env} {k : Nat}
    {b : BC.Block} {o_r : LLBC.Outcome} (heval : LLBC.EvalBlock D Ω k b o_r) :
    BlockSim D Ω k b o_r := by
  induction b generalizing Ω o_r with
  | nil =>
      cases heval with
      | empty _ hreorg ho =>
          subst ho
          exact BlockSim.empty hreorg
      | seqContinue hb => cases hb
      | seqExit hb => cases hb
  | cons s b' ih =>
      cases heval with
      | empty hb => cases hb
      | seqContinue hb hreorg hstmt hrest =>
          injection hb with hs hb'
          subst hs hb'
          exact BlockSim.seqContinue hreorg (EvalStmt.simulation_aux hstmt) (ih hrest)
      | seqExit hb hreorg hstmt hnot =>
          injection hb with hs hb'
          subst hs hb'
          exact BlockSim.seqExit hreorg (EvalStmt.simulation_aux hstmt) hnot

/-- Statement simulation: every LLBC statement evaluation from an environment
    related to a PL state is matched by a PL evaluation with a related
    outcome. -/
theorem EvalStmt.simulation {D : BC.DeclCtx} {S : State} {Ω : LLBC.Env} {k : Nat}
    {s : BC.Statement} {o_r : LLBC.Outcome}
    (hinv : SimInv D S Ω) (heval : LLBC.EvalStmt D Ω k s o_r) :
    ∃ o_l, PL.EvalStmt D S k s o_l ∧ OutRel D o_l o_r :=
  EvalStmt.simulation_aux heval S hinv

/-- Block simulation: the block counterpart of `EvalStmt.simulation`. -/
theorem EvalBlock.simulation {D : BC.DeclCtx} {S : State} {Ω : LLBC.Env} {k : Nat}
    {b : BC.Block} {o_r : LLBC.Outcome}
    (hinv : SimInv D S Ω) (heval : LLBC.EvalBlock D Ω k b o_r) :
    ∃ o_l, PL.EvalBlock D S k b o_l ∧ OutRel D o_l o_r :=
  EvalBlock.simulation_aux heval S hinv

end BorrowCheck.PL.Sim

end
