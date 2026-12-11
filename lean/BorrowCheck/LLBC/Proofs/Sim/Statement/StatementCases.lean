module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.CaseContracts
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Match
public import BorrowCheck.LLBC.Proofs.Sim.Statement.Blockers
@[expose] public section

namespace BorrowCheck.LLBCA.StatementCases

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}

theorem abort_case (he : s = .abort) (ho : o = .abort) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro hs Ω_l hEnv
  exact ⟨.abort, .abort rfl rfl, .abort rfl rfl, trivial⟩

theorem nop_case (he : s = .nop) (ho : o = .state .unit Γ Ω) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro hs Ω_l hEnv
  exact ⟨.state .unit Ω_l, .nop rfl rfl, .state rfl rfl hEnv, hs⟩

theorem return_case (he : s = .return) (ho : o = .state .return Γ Ω) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro hs Ω_l hEnv
  exact ⟨.state .return Ω_l, .return rfl rfl, .state rfl rfl hEnv, hs⟩

theorem break_case {m : Nat} (he : s = .break m) (ho : o = .state (.break m) Γ Ω) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro hs Ω_l hEnv
  exact ⟨.state (.break m) Ω_l, .break rfl rfl, .state rfl rfl hEnv, hs⟩

theorem continue_case {m : Nat} (he : s = .continue m) (ho : o = .state (.continue m) Γ Ω) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro hs Ω_l hEnv
  exact ⟨.state (.continue m) Ω_l, .continue rfl rfl, .state rfl rfl hEnv, hs⟩

theorem loopOutOfFuel_case {b : BC.Block}
    (he : s = .loop b) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro hs Ω_l hEnv
  refine ⟨.outOfFuel, ?_, .outOfFuel rfl rfl, trivial⟩
  simp only [BC.Statement.subst]
  exact .loopOutOfFuel rfl rfl rfl

theorem callOutOfFuel_case {p : BC.Place} {f : String} {αs : List BC.Lifetime}
    {τs : List BC.Ty} {ops : List BC.Operand}
    (he : s = .call p f αs τs ops) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro hs Ω_l hEnv
  refine ⟨.outOfFuel, ?_, .outOfFuel rfl rfl, trivial⟩
  simp only [BC.Statement.subst]
  exact .callOutOfFuel rfl rfl rfl

theorem switchBranch_case {p : BC.Place} {π : Path} {lv : Literal}
    {q : Option (SymbolicId × Bool)}
    {b : BC.Block} {branches : BC.PartialMap BC.Literal.Val BC.Block}
    {fallback : Option BC.Block} (he : s = .switch p branches fallback)
    (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hb : branches[lv.lit]? = some b)
    (ih : BlockSimulation D Δ Γ Ω n b o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s
  intro hs Ω_l hEnv
  obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hrel
  subst w
  obtain ⟨o_l, hbody, ho, hout⟩ := ih hs Ω_l hEnv
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst]
  refine .switchBranch (π := π_l) (lv := lv.lit) rfl ?_ ?_ hbody
  · simpa only [Capa.toLLBC] using hp_l
  · rw [Call.substLitBranches_eq_map]
    exact BC.PartialMap.getElem?_map_of_getElem? hb

theorem switchFallback_case {p : BC.Place} {π : Path} {lv : Literal}
    {q : Option (SymbolicId × Bool)}
    {b : BC.Block} {branches : BC.PartialMap BC.Literal.Val BC.Block}
    (he : s = .switch p branches (some b))
    (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hn : lv.lit ∉ branches)
    (ih : BlockSimulation D Δ Γ Ω n b o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s
  intro hs Ω_l hEnv
  obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hrel
  subst w
  obtain ⟨o_l, hbody, ho, hout⟩ := ih hs Ω_l hEnv
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst, BC.Statement.substFallback]
  refine .switchFallback (π := π_l) (lv := lv.lit) rfl ?_ ?_ hbody
  · simpa only [Capa.toLLBC] using hp_l
  · rw [Call.substLitBranches_eq_map, BC.PartialMap.mem_map]
    exact hn

theorem match_case {p : BC.Place} {T : String} {c : Nat} {cons : Bool}
    {αs : Option LLBCA.AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs ηs ζ φ) π)
    (hb : branches[c]? = some b) (hr : RawRefine D Δ Γ Ω Ω')
    (ih : BlockSimulation D Δ Γ Ω' n b o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s
  intro hs Ω_l hEnv
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_l, hbody, ho, hout⟩ := ih hs' Ω'_l hEnv'
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst]
  refine .match rfl (.refl rfl) hp_l ?_ (hbody.preReorg hr_l)
  rw [Call.substCtorBranches_eq_map]
  exact BC.PartialMap.getElem?_map_of_getElem? hb

theorem matchVariants_case {p : BC.Place} {T : String} {c : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.variants T c τs vs V) π)
    (hb : branches[c]? = some b) (hr : RawRefine D Δ Γ Ω Ω')
    (ih : BlockSimulation D Δ Γ Ω' n b o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s
  intro hs Ω_l hEnv
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.matchVariants_toLLBC hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_l, hbody, ho, hout⟩ := ih hs' Ω'_l hEnv'
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst]
  refine .match rfl (.refl rfl) hp_l ?_ (hbody.preReorg hr_l)
  rw [Call.substCtorBranches_eq_map]
  exact BC.PartialMap.getElem?_map_of_getElem? hb

theorem loopContinue_case {b : BC.Block} {n' : Nat} {Γ₁ Γ' : BC.LftCtx}
    {Ω₁ Ω' : Env} (he : s = .loop b) (hn : n = n' + 1)
    (hle : Γ.Le Γ₁) (hsub : EnvSubtype D Δ Γ Ω Ω₁)
    (hlive : Env.AllValidLifetimes Γ₁ Ω₁)
    (ihb : BlockSimulation D Δ Γ₁ Ω₁ n' b (.state (.continue 0) Γ' Ω'))
    (ihs : StatementSimulation D Δ Γ' Ω' n' s o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst n
  intro hs Ω_l hEnv
  obtain ⟨Ω₁_l, hr, hEnv₁, hs₁⟩ := hsub.loop_execution_transfer hle hlive hs hEnv
  obtain ⟨o_b, hb, ho_b, hs_b⟩ := ihb hs₁ Ω₁_l hEnv₁
  obtain ⟨Ω_b, rfl, hEnv_b⟩ := ho_b.state_inv
  obtain ⟨o_l, ht, ho, hout⟩ := ihs hs_b Ω_b hEnv_b
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst] at ht ⊢
  exact .loopContinue rfl rfl (hb.preReorg hr) ht

theorem loopExit_case {b : BC.Block} {n' : Nat} {Γ₁ : BC.LftCtx}
    {Ω₁ : Env} {o_b : Outcome} (he : s = .loop b) (hn : n = n' + 1)
    (hle : Γ.Le Γ₁) (hsub : EnvSubtype D Δ Γ Ω Ω₁)
    (hlive : Env.AllValidLifetimes Γ₁ Ω₁)
    (ih : BlockSimulation D Δ Γ₁ Ω₁ n' b o_b) (hl : o_b.lift = some o) :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst n
  intro hs Ω_l hEnv
  obtain ⟨Ω₁_l, hr, hEnv₁, hs₁⟩ := hsub.loop_execution_transfer hle hlive hs hEnv
  obtain ⟨o_b_l, hb, ho_b, hs_b⟩ := ih hs₁ Ω₁_l hEnv₁
  obtain ⟨o_l, hl_l, ho, hout⟩ := ho_b.lift_with_state hs_b hl
  refine ⟨o_l, ?_, ho, hout⟩
  simp only [BC.Statement.subst]
  exact .loopExit rfl rfl (hb.preReorg hr) hl_l

end BorrowCheck.LLBCA.StatementCases

namespace BorrowCheck.LLBCA.StatementCases

theorem assign_case {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω₂ Ω' : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    {p : BC.Place} {rv : BC.Rvalue} {v_rv v_dest : Value} {π : Path}
    (he : s = .assign p rv) (hrv : EvalRv D Δ Γ Ω rv v_rv Ω₁)
    (hp : Place Γ Ω₁ p .mut v_dest π)
    (hover : Overwritable (Env.consAnon v_rv Ω₁) v_dest)
    (hc : Compat D v_rv v_dest) (hw : EnvWrite Ω₁ π v_rv Ω₂)
    (hΩ : Ω' = Ω₂.pushAnon v_dest) (ho : o = .state .unit Γ Ω') :
    StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o; subst Ω'
  intro hs Ω_l hEnv
  obtain ⟨w_rv, Ω₁_l, hrv_l, hRv, hEnv₁⟩ := hrv.context_toLLBC hs hEnv
  have hs₁ := hrv.held_executionState hs
  obtain ⟨π_l, w_dest, hπ, hp_l, hDest⟩ := hp.toLLBC hEnv₁
  have hp_l' : LLBC.Place Ω₁_l p .mut w_dest π_l := by
    simpa only [Capa.toLLBC] using hp_l
  have hover_l := hover.toLLBC (.binding rfl rfl hRv hEnv₁) hDest
  have hread : EnvRead (Env.consAnon v_rv Ω₁) ⟨0, []⟩ v_rv :=
    .base rfl (.base rfl rfl)
  have hleft : OperandPreservation.LayoutTree D Δ v_rv :=
    OperandPreservation.EnvLayout.read hs₁.layout hread
  have hright : OperandPreservation.LayoutTree D Δ v_dest := OperandPreservation.EnvLayout.read
    (OperandPreservation.EnvLayout.tail hs₁.layout) hp.read_at_output
  have hcompat := hc.toLLBC_layout hs₁.declsWf hleft hright hRv hDest
  obtain ⟨π'_l, Ω₂_l, hπ', hw_l, hEnv₂⟩ := hw.toLLBC hEnv₁ hRv
  have heπ := Option.some.inj (hπ'.symm.trans hπ)
  subst π'_l
  refine ⟨.state .unit (Ω₂_l.pushAnon w_dest), ?_,
    .state rfl rfl (hEnv₂.pushAnon hDest), hs₁.store hp hc hw⟩
  simp only [BC.Statement.subst]
  exact .assign rfl hrv_l hp_l' hover_l hcompat hw_l rfl rfl

theorem free_case {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ Ω' : Env} {n : Nat} {s : BC.Statement} {o : Outcome}
    {p : BC.Place} {v : Value} {π : Path} {τ τ_b : BC.Ty}
    (he : s = .free p) (hp : Place Γ Ω p .mut (.box v) π) (ht : v.toBC = τ)
    (hf : Forgettable D Δ (Env.hctx Γ Ω) ∅ false v) (hover : Overwritable Ω v)
    (hc : BC.Compat D τ_b (.box τ))
    (hw : EnvWrite Ω π (.bot none τ_b) Ω₁) (hΩ : Ω' = Ω₁.pushAnon v)
    (ho : o = .state .unit Γ Ω') : StatementSimulation D Δ Γ Ω n s o := by
  subst s; subst o; subst Ω'
  intro hs Ω_l hEnv
  obtain ⟨π_l, w_box, hπ, hp_l, hbox⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hbox
  obtain ⟨id_box, w, rfl, hv⟩ := hbox
  have hover_l := hover.toLLBC hEnv hv
  have hbox : ToLLBC D Δ (.box v) (.box id_box w) := .box rfl hv rfl
  have hcompat := OperandSimulation.field_compatible (τ := τ_b) hs.declsWf
    (OperandPreservation.EnvLayout.read hs.layout hp.read_at_output)
    (by simpa only [CompatType, Value.toBC, ht] using hc.symm) hbox
  have hbot : ToLLBC D Δ (.bot none τ_b) (.bot (τ_b.subst Δ.layoutSubst)) :=
    .botNone rfl (.refl) rfl
  obtain ⟨π'_l, Ω₁_l, hπ', hw_l, hEnv₁⟩ := hw.toLLBC hEnv hbot
  have heπ := Option.some.inj (hπ'.symm.trans hπ)
  subst π'_l
  refine ⟨.state .unit (Ω₁_l.pushAnon w), ?_,
    .state rfl rfl (hEnv₁.pushAnon hv), hs.free hp ht hf hover hc hw⟩
  simp only [BC.Statement.subst]
  exact .free rfl (by simpa only [Capa.toLLBC] using hp_l) hover_l hcompat hw_l rfl rfl

end BorrowCheck.LLBCA.StatementCases

namespace BorrowCheck.LLBCA.BlockCases

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω : Env} {n : Nat} {b : BC.Block} {o : Outcome}

theorem empty_case {Γ' : BC.LftCtx} {Ω' : Env} (he : b = [])
    (hr : Reorg D Δ Γ Ω Γ' Ω') (ho : o = .state .unit Γ' Ω') :
    BlockSimulation D Δ Γ Ω n b o := by
  subst b; subst o
  intro hs Ω_l hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  exact ⟨.state .unit Ω'_l, .empty rfl hr_l rfl, .state rfl rfl hEnv', hs'⟩

theorem seqContinue_case {s : BC.Statement} {tail : BC.Block}
    {Γ' Γ'' : BC.LftCtx} {Ω' Ω'' : Env} (he : b = s :: tail)
    (hr : Reorg D Δ Γ Ω Γ' Ω')
    (ihs : StatementSimulation D Δ Γ' Ω' n s (.state .unit Γ'' Ω''))
    (ihb : BlockSimulation D Δ Γ'' Ω'' n tail o) :
    BlockSimulation D Δ Γ Ω n b o := by
  subst b
  intro hs Ω_l hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_s, he_s, ho_s, hs_s⟩ := ihs hs' Ω'_l hEnv'
  obtain ⟨Ω_s, rfl, hEnv_s⟩ := ho_s.state_inv
  obtain ⟨o_l, he_b, ho_b, hs_b⟩ := ihb hs_s Ω_s hEnv_s
  exact ⟨o_l, .seqContinue rfl hr_l he_s he_b, ho_b, hs_b⟩

theorem seqExit_case {s : BC.Statement} {tail : BC.Block}
    {Γ' : BC.LftCtx} {Ω' : Env} (he : b = s :: tail)
    (hr : Reorg D Δ Γ Ω Γ' Ω') (ih : StatementSimulation D Δ Γ' Ω' n s o)
    (hn : ¬ o.isUnit) : BlockSimulation D Δ Γ Ω n b o := by
  subst b
  intro hs Ω_l hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_l, he_s, ho_s, hs_s⟩ := ih hs' Ω'_l hEnv'
  exact ⟨o_l, .seqExit rfl hr_l he_s (fun h => hn (ho_s.isUnit_iff.mp h)), ho_s, hs_s⟩

end BorrowCheck.LLBCA.BlockCases

end
