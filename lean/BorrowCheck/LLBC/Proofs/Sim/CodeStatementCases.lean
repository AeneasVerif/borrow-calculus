module

public import BorrowCheck.LLBC.Proofs.Sim.StatementCases
public import BorrowCheck.LLBC.Proofs.Sim.CodeRvalues
public import BorrowCheck.LLBC.Proofs.Sim.Program
public import BorrowCheck.LLBC.Proofs.Sim.SymbolicExpansion

@[expose] public section

namespace BorrowCheck.LLBCA.CodeStatementCases

private theorem branch_get {α : Type} {δ : BC.Subst}
    {bs bs' : List (α × BC.Block)} {i : Nat} {a : α} {b : BC.Block}
    (he : bs.map (fun p => (p.1, BC.Block.subst Program.eraseLifetimes (BC.Block.subst δ p.2))) =
      bs'.map (fun p => (p.1, BC.Block.subst Program.eraseLifetimes p.2)))
    (hb : bs[i]? = some (a, b)) :
    ∃ b', bs'[i]? = some (a, b') ∧
      BC.Block.subst Program.eraseLifetimes (BC.Block.subst δ b) =
        BC.Block.subst Program.eraseLifetimes b' := by
  have hget := congrArg (fun xs : List (α × BC.Block) => xs[i]?) he
  simp only [List.getElem?_map, hb, Option.map_some] at hget
  cases hx : bs'[i]? with
  | none => simp [hx] at hget
  | some p =>
      rcases p with ⟨a', b'⟩
      simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hget
      obtain ⟨rfl, hcode⟩ := hget
      exact ⟨b', rfl, hcode⟩

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω : Env} {n : Nat} {s : BC.Statement} {o : Outcome}

theorem abort_case (he : s = .abort) (ho : o = .abort) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  exact ⟨.abort, .abort rfl rfl, .abort rfl rfl, trivial⟩

theorem nop_case (he : s = .nop) (ho : o = .state .unit Γ Ω) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  exact ⟨.state .unit Ω_l, .nop rfl rfl, .state rfl rfl hEnv, hs⟩

theorem return_case (he : s = .return) (ho : o = .state .return Γ Ω) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  exact ⟨.state .return Ω_l, .return rfl rfl, .state rfl rfl hEnv, hs⟩

theorem break_case {m : Nat} (he : s = .break m) (ho : o = .state (.break m) Γ Ω) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  exact ⟨.state (.break m) Ω_l, .break rfl rfl, .state rfl rfl hEnv, hs⟩

theorem continue_case {m : Nat} (he : s = .continue m) (ho : o = .state (.continue m) Γ Ω) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  exact ⟨.state (.continue m) Ω_l, .continue rfl rfl, .state rfl rfl hEnv, hs⟩

theorem loopOutOfFuel_case {b : BC.Block}
    (he : s = .loop b) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨bl, rfl, hb⟩ := Program.statement_erasure_inv hcode
  exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, .outOfFuel rfl rfl, trivial⟩

theorem callOutOfFuel_case {p : BC.Place} {f : String} {αs : List Lifetime}
    {τs : List BC.Value} {ops : List BC.Operand}
    (he : s = .call p f αs τs ops) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨αs_l, τs_l, ops_l, rfl, hα, hτ, hops⟩ := Program.statement_erasure_inv hcode
  exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, .outOfFuel rfl rfl, trivial⟩

theorem assign_case {Ω₁ Ω₂ Ω' : Env} {p : BC.Place} {rv : BC.Rvalue}
    {v_rv v_dest : Value} {π : Path}
    (he : s = .assign p rv) (hrv : EvalRv D Δ Γ Ω rv v_rv Ω₁)
    (hp : Place Γ Ω₁ p .mut v_dest π)
    (hover : Overwritable (Env.consAnon v_rv Ω₁) v_dest)
    (hc : Compat D v_rv v_dest) (hw : EnvWrite Ω₁ π v_rv Ω₂)
    (hΩ : Ω' = Ω₂.pushAnon v_dest) (ho : o = .state .unit Γ Ω') :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o; subst Ω'
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨rv_l, rfl, hrvCode⟩ := Program.statement_erasure_inv hcode
  obtain ⟨w_rv, Ω₁_l, hrv_l, hRv, hEnv₁⟩ := hrv.code_toLLBC hrvCode hs hEnv
  have hs₁ := hrv.held_executionState hs
  obtain ⟨π_l, w_dest, hπ, hp_l, hDest⟩ := hp.toLLBC hEnv₁
  simp only [Capa.toLLBC] at hp_l
  have hover_l := hover.toLLBC (.binding rfl rfl hRv hEnv₁) hDest
  have hleft : OperandPreservation.LayoutTree D Δ v_rv :=
    OperandPreservation.EnvLayout.read hs₁.layout
      (EnvRead.base (π := ⟨0, []⟩) rfl (.base rfl rfl))
  have hright : OperandPreservation.LayoutTree D Δ v_dest :=
    OperandPreservation.EnvLayout.read (OperandPreservation.EnvLayout.tail hs₁.layout) hp.read_at_output
  have hcompat := hc.toLLBC_layout hs₁.declsWf hleft hright hRv hDest
  obtain ⟨π'_l, Ω₂_l, hπ', hw_l, hEnv₂⟩ := hw.toLLBC hEnv₁ hRv
  have heπ := Option.some.inj (hπ'.symm.trans hπ)
  subst π'_l
  exact ⟨.state .unit (Ω₂_l.pushAnon w_dest),
    .assign rfl hrv_l hp_l hover_l hcompat hw_l rfl rfl,
    .state rfl rfl (hEnv₂.pushAnon hDest), hs₁.store hp hc hw⟩

theorem free_case {Ω₁ Ω' : Env} {p : BC.Place} {v : Value} {π : Path} {τ τ_b : BC.Value}
    (he : s = .free p) (hp : Place Γ Ω p .mut (.box v) π) (ht : v.toBC = τ)
    (hf : Forgettable D Δ Γ ∅ false v) (hover : Overwritable Ω v)
    (hc : BC.Compat D τ_b (.box τ))
    (hw : EnvWrite Ω π (.bot none τ_b) Ω₁) (hΩ : Ω' = Ω₁.pushAnon v)
    (ho : o = .state .unit Γ Ω') : StatementCodeSimulation D Δ Γ Ω n s o := by
  have hfixed : StatementSimulation D Δ Γ Ω n s o :=
    StatementCases.free_case he hp ht hf hover hc hw hΩ ho
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  have hsl := Program.statement_erasure_inv hcode
  dsimp at hsl
  clear hcode
  subst sl
  simpa only [BC.Statement.subst] using hfixed hs Ω_l hEnv

theorem switchBranch_case {p : BC.Place} {π : Path} {lv : Literal}
    {q : Option (SymbolId × Bool)}
    {b : BC.Block} {i : Nat} {branches : List (BC.Literal.Val × BC.Block)} {fallback : Option BC.Block}
    (he : s = .switch p branches fallback) (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hb : branches[i]? = some (lv.lit, b)) (ih : BlockCodeSimulation D Δ Γ Ω n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨p_l, branches_l, fallback_l, rfl, hpCode, hbCode, hfCode⟩ :=
    Program.statement_erasure_inv hcode
  subst p_l
  obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
  rw [ToLLBC.cases_iff] at hrel
  subst w
  have hbMap : branches.map (fun p =>
      (p.1, BC.Block.subst Program.eraseLifetimes (BC.Block.subst Δ.layoutSubst p.2))) =
      branches_l.map (fun p => (p.1, BC.Block.subst Program.eraseLifetimes p.2)) := by
    simpa only [Call.substLitBranches_eq_map, List.map_map, Function.comp_def] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hs Ω_l hEnv
  exact ⟨o_l, .switchBranch rfl (by simpa only [Capa.toLLBC] using hp_l) hbl hbody, ho, hout⟩

theorem switchFallback_case {p : BC.Place} {π : Path} {lv : Literal} {b : BC.Block}
    {q : Option (SymbolId × Bool)}
    {branches : List (BC.Literal.Val × BC.Block)} (he : s = .switch p branches (some b))
    (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hn : ∀ br ∈ branches, br.1 ≠ lv.lit) (ih : BlockCodeSimulation D Δ Γ Ω n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨p_l, branches_l, fallback_l, rfl, hpCode, hbCode, hfCode⟩ :=
    Program.statement_erasure_inv hcode
  subst p_l
  cases fallback_l with
  | none => simp [BC.Statement.substFallback] at hfCode
  | some bl =>
      simp only [BC.Statement.substFallback, Option.some.injEq] at hfCode
      obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hfCode hs Ω_l hEnv
      have hlabels : branches.map Prod.fst = branches_l.map Prod.fst := by
        have he := congrArg (List.map Prod.fst) hbCode
        simpa only [Call.substLitBranches_eq_map, List.map_map, Function.comp_def] using he
      refine ⟨o_l, .switchFallback rfl (by simpa only [Capa.toLLBC] using hp_l) ?_ hbody, ho, hout⟩
      intro br hm
      have hmem : br.1 ∈ branches.map Prod.fst := by
        rw [hlabels]
        exact List.mem_map.mpr ⟨br, hm, rfl⟩
      obtain ⟨br₀, hbr₀, he⟩ := List.mem_map.mp hmem
      exact he ▸ hn br₀ hbr₀

/-- **Symbolic expansion preserves the LLBC execution state and conversion.**

    TODO(symbolic-switch-expand-llbc): not proved (missing proof work, no
    counterexample known). Since expansion only replaces Boolean symbolic values
    by Boolean singletons and hides tags, it keeps every layout, so every
    `Compat`/`CompatType` obligation of `Env.WeakWellFormed` and of `ToLLBC`
    should transfer through `Compat ((v.expand s c).toBC) v.toBC`, every
    path-based field through `EnvRead.of_expand`/`EnvRead.expand`, and
    `ClosedCycles` through `Env.ClosedCycles.expand`; the LLBC image of a value
    does not depend on symbolic tags. What is missing is the per-constructor
    transport of `Value.WeakWellFormed` and `ToLLBC` (layout-substituted
    annotations included). -/
theorem expand_transfer {p : BC.Place} {π : Path} {π_BC : BC.Path} {symbol : SymbolId}
    {q : Option (SymbolId × Bool)} {transparent c : Bool} {Ω_l : LLBC.Env}
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic symbol .bool) π_BC)
    (hp : Place Γ Ω p .immut (.lit q ⟨transparent, .bool c⟩) π)
    (hs : ExecutionState D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l) :
    ExecutionState D Δ Γ (Ω.expand symbol c) ∧ EnvToLLBC D Δ (Ω.expand symbol c) Ω_l := by
  sorry

/-- The ordinary target switch observes the original store: expansion and the
    simplification of the conditionals do not change the LLBC image. -/
theorem switchSymbolic_case {p : BC.Place} {π : Path} {π_BC : BC.Path} {symbol : SymbolId}
    {q : Option (SymbolId × Bool)} {transparent c : Bool}
    {b_true b_false : BC.Block}
    (he : s = .switch p [(.bool true, b_true), (.bool false, b_false)] none)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut (.symbolic symbol .bool) π_BC)
    (hp : Place Γ Ω p .immut (.lit q ⟨transparent, .bool c⟩) π)
    (ih : BlockCodeSimulation D Δ Γ ((Ω.expand symbol c).simpIfs symbol c) n
      (if c then b_true else b_false) o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨p_l, branches_l, fallback_l, rfl, hpCode, hbCode, hfCode⟩ :=
    Program.statement_erasure_inv hcode
  subst p_l
  obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
  have hw : w = .lit (.bool c) := ToLLBC.cases_iff.mp hrel
  subst w
  let i : Nat := if c then 0 else 1
  have hb : [(BC.Literal.Val.bool true, b_true), (.bool false, b_false)][i]? =
      some (.bool c, if c then b_true else b_false) := by
    cases c with
    | false => rfl
    | true => rfl
  have hbMap : [(BC.Literal.Val.bool true, b_true), (.bool false, b_false)].map (fun p =>
      (p.1, BC.Block.subst Program.eraseLifetimes (BC.Block.subst Δ.layoutSubst p.2))) =
      branches_l.map (fun p => (p.1, BC.Block.subst Program.eraseLifetimes p.2)) := by
    simpa only [Call.substLitBranches_eq_map, List.map_map, Function.comp_def] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨hs', hEnv'⟩ := expand_transfer hacc hp hs hEnv
  have hExpanded := SymbolicExpansion.envToLLBC hs'.declsWf hs'.1.bindingsWf
    hEnv' symbol c
  have hstate : ExecutionState D Δ Γ ((Ω.expand symbol c).simpIfs symbol c) :=
    ⟨SymbolicExpansion.env_weakWellFormed hs'.1 _ _,
      SymbolicExpansion.env_closedCycles hs'.2 _ _⟩
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hstate Ω_l hExpanded
  have hp_lit : LLBC.Place Ω_l p .immut (.lit (.bool c)) π_l := by
    simpa only [Capa.toLLBC] using hp_l
  exact ⟨o_l, .switchBranch rfl hp_lit hbl hbody, ho, hout⟩

theorem match_case {p : BC.Place} {T : String} {c l : Nat} {cons : Bool}
    {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : List (Nat × BC.Block)}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs) π)
    (hb : branches[l]? = some (c, b)) (hr : RawRefine D Δ Γ Ω Ω')
    (ih : BlockCodeSimulation D Δ Γ Ω' n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨branches_l, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
  have hbMap : branches.map (fun p =>
      (p.1, BC.Block.subst Program.eraseLifetimes (BC.Block.subst Δ.layoutSubst p.2))) =
      branches_l.map (fun p => (p.1, BC.Block.subst Program.eraseLifetimes p.2)) := by
    simpa only [Call.substCtorBranches_eq_map, List.map_map, Function.comp_def] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hs' Ω'_l hEnv'
  exact ⟨o_l, .match rfl (.refl rfl) hp_l hbl (hbody.preReorg hr_l), ho, hout⟩

theorem loopContinue_case {b : BC.Block} {n' : Nat} {Γ₁ Γ' : BC.LftCtx}
    {Ω₁ Ω' : Env} (he : s = .loop b) (hn : n = n' + 1)
    (hle : Γ.Le Γ₁) (hsub : EnvSubtype D Δ Γ Ω Ω₁)
    (hlive : Env.AllValidLifetimes Γ₁ Ω₁)
    (ihb : BlockCodeSimulation D Δ Γ₁ Ω₁ n' b (.state (.continue 0) Γ' Ω'))
    (ihs : StatementCodeSimulation D Δ Γ' Ω' n' s o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨bl, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
  obtain ⟨Ω₁_l, hr, hEnv₁, hs₁⟩ := hsub.loop_execution_transfer hle hlive hs hEnv
  obtain ⟨o_b, hb, ho_b, hs_b⟩ := ihb bl hbCode hs₁ Ω₁_l hEnv₁
  obtain ⟨Ω_b, rfl, hEnv_b⟩ := ho_b.state_inv
  have hCodeS : (BC.Statement.subst Δ.layoutSubst (.loop b)).subst Program.eraseLifetimes =
      (BC.Statement.loop bl).subst Program.eraseLifetimes := by
    simpa only [BC.Statement.subst] using congrArg BC.Statement.loop hbCode
  obtain ⟨o_l, ht, ho, hout⟩ := ihs (.loop bl) hCodeS hs_b Ω_b hEnv_b
  exact ⟨o_l, .loopContinue rfl rfl (hb.preReorg hr) ht, ho, hout⟩

theorem loopExit_case {b : BC.Block} {n' : Nat} {Γ₁ : BC.LftCtx}
    {Ω₁ : Env} {o_b : Outcome} (he : s = .loop b) (hn : n = n' + 1)
    (hle : Γ.Le Γ₁) (hsub : EnvSubtype D Δ Γ Ω Ω₁)
    (hlive : Env.AllValidLifetimes Γ₁ Ω₁)
    (ih : BlockCodeSimulation D Δ Γ₁ Ω₁ n' b o_b) (hl : o_b.lift = some o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨bl, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
  obtain ⟨Ω₁_l, hr, hEnv₁, hs₁⟩ := hsub.loop_execution_transfer hle hlive hs hEnv
  obtain ⟨o_b_l, hb, ho_b, hs_b⟩ := ih bl hbCode hs₁ Ω₁_l hEnv₁
  obtain ⟨o_l, hl_l, ho, hout⟩ := ho_b.lift_with_state hs_b hl
  exact ⟨o_l, .loopExit rfl rfl (hb.preReorg hr) hl_l, ho, hout⟩

end BorrowCheck.LLBCA.CodeStatementCases

namespace BorrowCheck.LLBCA.CodeBlockCases

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
  {n : Nat} {b : BC.Block} {o : Outcome}

theorem empty_case {Γ' : BC.LftCtx} {Ω' : Env} (he : b = [])
    (hr : Reorg D Δ Γ Ω Γ' Ω') (ho : o = .state .unit Γ' Ω') :
    BlockCodeSimulation D Δ Γ Ω n b o := by
  subst b; subst o
  intro bl hcode hs Ω_l hEnv
  cases bl with
  | nil =>
      obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
      exact ⟨.state .unit Ω'_l, .empty rfl hr_l rfl, .state rfl rfl hEnv', hs'⟩
  | cons sl bl => simp [BC.Block.subst] at hcode

theorem seqContinue_case {s : BC.Statement} {tail : BC.Block}
    {Γ' Γ'' : BC.LftCtx} {Ω' Ω'' : Env} (he : b = s :: tail)
    (hr : Reorg D Δ Γ Ω Γ' Ω')
    (ihs : StatementCodeSimulation D Δ Γ' Ω' n s (.state .unit Γ'' Ω''))
    (ihb : BlockCodeSimulation D Δ Γ'' Ω'' n tail o) :
    BlockCodeSimulation D Δ Γ Ω n b o := by
  subst b
  intro bl hcode hs Ω_l hEnv
  cases bl with
  | nil => simp [BC.Block.subst] at hcode
  | cons sl bl =>
      simp only [BC.Block.subst, List.cons.injEq] at hcode
      obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
      obtain ⟨o_s, he_s, ho_s, hs_s⟩ := ihs sl hcode.1 hs' Ω'_l hEnv'
      obtain ⟨Ω_s, rfl, hEnv_s⟩ := ho_s.state_inv
      obtain ⟨o_l, he_b, ho_b, hs_b⟩ := ihb bl hcode.2 hs_s Ω_s hEnv_s
      exact ⟨o_l, .seqContinue rfl hr_l he_s he_b, ho_b, hs_b⟩

theorem seqExit_case {s : BC.Statement} {tail : BC.Block}
    {Γ' : BC.LftCtx} {Ω' : Env} (he : b = s :: tail)
    (hr : Reorg D Δ Γ Ω Γ' Ω') (ih : StatementCodeSimulation D Δ Γ' Ω' n s o)
    (hn : ¬ o.isUnit) : BlockCodeSimulation D Δ Γ Ω n b o := by
  subst b
  intro bl hcode hs Ω_l hEnv
  cases bl with
  | nil => simp [BC.Block.subst] at hcode
  | cons sl bl =>
      simp only [BC.Block.subst, List.cons.injEq] at hcode
      obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
      obtain ⟨o_l, he_s, ho_s, hs_s⟩ := ih sl hcode.1 hs' Ω'_l hEnv'
      exact ⟨o_l, .seqExit rfl hr_l he_s (fun h => hn (ho_s.isUnit_iff.mp h)), ho_s, hs_s⟩

end BorrowCheck.LLBCA.CodeBlockCases

end
