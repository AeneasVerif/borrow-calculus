module

public import BorrowCheck.LLBC.Proofs.Sim.Statement.StatementCases
public import BorrowCheck.LLBC.Proofs.Sim.Code.Rvalues
public import BorrowCheck.LLBC.Proofs.Sim.Code.Program
public import BorrowCheck.LLBC.Proofs.Sim.Statement.SymbolicExpansionRel
@[expose] public section

namespace BorrowCheck.LLBCA.CodeStatementCases

private theorem branch_get {α : Type} [DecidableEq α] {δ : BC.Subst}
    {bs bs' : BC.PartialMap α BC.Block} {a : α} {b : BC.Block}
    (he : bs.map (fun b => Program.eraseBlock (BC.Block.subst δ b)) =
      bs'.map (Program.eraseBlock))
    (hb : bs[a]? = some b) :
    ∃ b', bs'[a]? = some b' ∧
      Program.eraseBlock (BC.Block.subst δ b) =
        Program.eraseBlock b' := by
  have hget := BC.PartialMap.getElem?_map_of_getElem?
    (f := fun b => Program.eraseBlock (BC.Block.subst δ b)) hb
  rw [he] at hget
  obtain ⟨b', hb', hcode⟩ := BC.PartialMap.exists_of_getElem?_map hget
  exact ⟨b', hb', hcode.symm⟩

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
    {τs : List BC.Ty} {ops : List BC.Operand}
    (he : s = .call p f αs τs ops) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨αs_l, τs_l, ops_l, rfl, hα, hτ, hops⟩ := Program.statement_erasure_inv hcode
  exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, .outOfFuel rfl rfl, trivial⟩


theorem callPtrOutOfFuel_case {p : BC.Place} {op : BC.Operand} {αs : List Lifetime}
    {ops : List BC.Operand}
    (he : s = .callPtr p op αs ops) (hn : n = 0) (ho : o = .outOfFuel) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst n; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨op_l, βs_l, ops_l, rfl, hβ, hop, hops⟩ := Program.statement_erasure_inv hcode
  exact ⟨.outOfFuel, .callPtrOutOfFuel rfl rfl rfl, .outOfFuel rfl rfl, trivial⟩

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

theorem assignAbort_case {p : BC.Place} {rv : BC.Rvalue}
    (he : s = .assign p rv) (hrv : EvalRvAbort D Δ Γ Ω rv) (ho : o = .abort) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s; subst o
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨rv_l, rfl, hrvCode⟩ := Program.statement_erasure_inv hcode
  exact ⟨.abort, .assignAbort rfl (hrv.code_toLLBC hrvCode hs hEnv) rfl, .abort rfl rfl,
    trivial⟩

theorem free_case {Ω₁ Ω' : Env} {p : BC.Place} {v : Value} {π : Path} {τ τ_b : BC.Ty}
    (he : s = .free p) (hp : Place Γ Ω p .mut (.box v) π) (ht : v.toBC = τ)
    (hf : Forgettable D Δ (Env.hctx Γ Ω) ∅ false v) (hover : Overwritable Ω v)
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
    {q : Option (SymbolicId × Bool)}
    {b : BC.Block} {branches : BC.PartialMap BC.Literal.Val BC.Block}
    {fallback : Option BC.Block}
    (he : s = .switch p branches fallback) (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hb : branches[lv.lit]? = some b) (ih : BlockCodeSimulation D Δ Γ Ω n b o) :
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
  have hbMap : branches.map (fun b =>
      Program.eraseBlock (BC.Block.subst Δ.layoutSubst b)) =
      branches_l.map (Program.eraseBlock) := by
    simpa only [Call.substLitBranches_eq_map, Program.eraseLitBranches_eq_map, BC.PartialMap.map_map] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hs Ω_l hEnv
  exact ⟨o_l, .switchBranch rfl (by simpa only [Capa.toLLBC] using hp_l) hbl hbody, ho, hout⟩

theorem switchFallback_case {p : BC.Place} {π : Path} {lv : Literal} {b : BC.Block}
    {q : Option (SymbolicId × Bool)}
    {branches : BC.PartialMap BC.Literal.Val BC.Block} (he : s = .switch p branches (some b))
    (hp : Place Γ Ω p .immut (.lit q lv) π)
    (hn : lv.lit ∉ branches) (ih : BlockCodeSimulation D Δ Γ Ω n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨p_l, branches_l, fallback_l, rfl, hpCode, hbCode, hfCode⟩ :=
    Program.statement_erasure_inv hcode
  subst p_l
  cases fallback_l with
  | none => simp [BC.Statement.substFallback, Program.eraseFallback] at hfCode
  | some bl =>
      simp only [BC.Statement.substFallback, Program.eraseFallback, Option.some.injEq] at hfCode
      obtain ⟨π_l, w, hπ, hp_l, hrel⟩ := hp.toLLBC hEnv
      rw [ToLLBC.cases_iff] at hrel
      subst w
      obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hfCode hs Ω_l hEnv
      have hdom : branches.dom = branches_l.dom := by
        have he := congrArg BC.PartialMap.dom hbCode
        simpa only [Call.substLitBranches_eq_map, Program.eraseLitBranches_eq_map,
          BC.PartialMap.map_dom] using he
      refine ⟨o_l, .switchFallback rfl (by simpa only [Capa.toLLBC] using hp_l) ?_ hbody, ho, hout⟩
      rw [BC.PartialMap.mem_def, ← hdom]
      exact hn

/-- The ordinary target switch observes the original store: the simplification
    of the conditionals (by any expansion) does not change the LLBC image. -/
theorem switchSymbolic_case {p : BC.Place} {π : Path} {symbol : SymbolicId}
    {q : Option (SymbolicId × Bool)} {transparent c : Bool}
    {branches : BC.PartialMap BC.Literal.Val BC.Block} {b_true b_false : BC.Block}
    {Ω_c : Env}
    (he : s = .switch p branches none)
    (htrue : branches[BC.Literal.Val.bool true]? = some b_true)
    (hfalse : branches[BC.Literal.Val.bool false]? = some b_false)
    (hp : Place Γ Ω p .immut (.lit q ⟨transparent, .bool c⟩) π)
    (hexp : Env.Expand symbol c Ω Ω_c)
    (ih : BlockCodeSimulation D Δ Γ Ω_c n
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
  have hb : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
    cases c with
    | false => exact hfalse
    | true => exact htrue
  have hbMap : branches.map (fun b =>
      Program.eraseBlock (BC.Block.subst Δ.layoutSubst b)) =
      branches_l.map (Program.eraseBlock) := by
    simpa only [Call.substLitBranches_eq_map, Program.eraseLitBranches_eq_map, BC.PartialMap.map_map] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  have hExpanded := SymbolicExpansion.envToLLBC_rel hs.declsWf hs.1.bindingsWf hexp hEnv
  have hstate : ExecutionState D Δ Γ Ω_c :=
    ⟨SymbolicExpansion.env_weakWellFormed_rel hs.1 hexp,
      SymbolicExpansion.env_closedCycles_rel hs.2 hexp⟩
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hstate Ω_l hExpanded
  have hp_lit : LLBC.Place Ω_l p .immut (.lit (.bool c)) π_l := by
    simpa only [Capa.toLLBC] using hp_l
  exact ⟨o_l, .switchBranch rfl hp_lit hbl hbody, ho, hout⟩

theorem match_case_unhidden {p : BC.Place} {T : String} {c : Nat} {cons : Bool}
    {αs : Option LLBCA.AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs [] ζ φ) π)
    (hb : branches[c]? = some b) (hr : RawRefine D Δ Γ Ω Ω')
    (ih : BlockCodeSimulation D Δ Γ Ω' n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨branches_l, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
  have hbMap : branches.map (fun b =>
      Program.eraseBlock (BC.Block.subst Δ.layoutSubst b)) =
      branches_l.map (Program.eraseBlock) := by
    simpa only [Call.substCtorBranches_eq_map, Program.eraseCtorBranches_eq_map, BC.PartialMap.map_map] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
  obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
  obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hs' Ω'_l hEnv'
  exact ⟨o_l, .match rfl (.refl rfl) hp_l hbl (hbody.preReorg hr_l), ho, hout⟩

theorem match_case {p : BC.Place} {T : String} {c : Nat} {cons : Bool}
    {αs : Option LLBCA.AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    {γs : List Lifetime} {ρ : Lifetime → Lifetime} {U : Finset BC.LftConstraint}
    {Γ_l : BC.LftCtx} {Ω_r : Env}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.adt T c cons αs τs vs ηs ζ φ) π)
    (hb : branches[c]? = some b)
    (hfresh : BC.Fresh ηs.length γs (Γ.lifetimes ∪ (Ω.lifetimesNl \ ηs.toFinset)))
    (hρ : ρ = renameMap ηs γs)
    (hU : U = (Ω.rename ρ).upConstraints.filter (fun c => c.shorter ∈ γs.toFinset))
    (hΓ_l : Γ_l = extendUp Γ γs U)
    (hnil : ηs = [] → Ω_r = Ω)
    (hreveal : ηs ≠ [] → ∃ Ω_w, EnvWrite (Ω.rename ρ) π
      (.adt T c true none τs (vs.map (Value.rename ρ)) [] none false) Ω_w ∧
      Ω_r = Ω_w.withUp ((Ω.rename ρ).upConstraints \ U))
    (hr : RawRefine D Δ Γ_l Ω_r Ω')
    (ih : BlockCodeSimulation D Δ Γ_l Ω' n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  by_cases hη : ηs = []
  · subst hη
    have hγ : γs = [] := List.eq_nil_of_length_eq_zero hfresh.1
    subst hγ
    have hU₀ : U = ∅ := by
      rw [hU]
      simp
    subst hU₀
    have hΓ : Γ_l = Γ := by
      rw [hΓ_l, extendUp, Finset.toList_empty, List.map_nil]
      exact BC.LftCtx.extend_nil_of_live (by simp)
    subst hΓ
    have hΩ := hnil rfl
    subst hΩ
    exact match_case_unhidden he hp hb hr ih
  · subst hρ; subst hΓ_l
    subst s
    intro sl hcode hs Ω_l hEnv
    rw [BC.Statement.subst] at hcode
    obtain ⟨branches_l, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
    have hbMap : branches.map (fun b =>
        Program.eraseBlock (BC.Block.subst Δ.layoutSubst b)) =
        branches_l.map (Program.eraseBlock) := by
      simpa only [Call.substCtorBranches_eq_map, Program.eraseCtorBranches_eq_map,
        BC.PartialMap.map_map] using hbCode
    obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
    obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.match_toLLBC hEnv
    -- A value with hidden lifetimes is a folded value: not a constructor application.
    have hrd := hp.read_at_output
    have hwv := hs.1.read hrd
    obtain ⟨⟨Td, -, hcons, -, -, -, hcη, -⟩, -, -⟩ := hwv
    have hcf : cons = false := by
      cases cons with
      | false => rfl
      | true => exact absurd (hcη rfl).1 hη
    subst hcf
    obtain ⟨αs', rfl⟩ := Option.ne_none_iff_exists'.mp (fun h => absurd (hcons.mpr h) (by simp))
    obtain ⟨Ω_w, hwrite, hΩ_r⟩ := hreveal hη
    subst hΩ_r
    obtain ⟨Ω_r_l, hreorg, hEnv_r, hs_r⟩ :=
      ReorganizationSimulation.reveal_transfer hs hEnv hrd hfresh hU hwrite
    obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs_r hEnv_r
    obtain ⟨o_l, hbody, ho, hout⟩ := ih bl hbodyCode hs' Ω'_l hEnv'
    exact ⟨o_l, .match rfl (.refl rfl) hp_l hbl (hbody.preReorg (hreorg.trans hr_l)), ho, hout⟩

theorem matchVariants_case {p : BC.Place} {T : String} {c : Nat}
    {τs : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))}
    {π : Path} {Ω' : Env} {b : BC.Block} {branches : BC.PartialMap Nat BC.Block}
    (he : s = .match p branches)
    (hp : Place Γ Ω p .immut (.variants T c τs vs V) π)
    (hb : branches[c]? = some b) (hr : RawRefine D Δ Γ Ω Ω')
    (ih : BlockCodeSimulation D Δ Γ Ω' n b o) :
    StatementCodeSimulation D Δ Γ Ω n s o := by
  subst s
  intro sl hcode hs Ω_l hEnv
  rw [BC.Statement.subst] at hcode
  obtain ⟨branches_l, rfl, hbCode⟩ := Program.statement_erasure_inv hcode
  have hbMap : branches.map (fun b =>
      Program.eraseBlock (BC.Block.subst Δ.layoutSubst b)) =
      branches_l.map (Program.eraseBlock) := by
    simpa only [Call.substCtorBranches_eq_map, Program.eraseCtorBranches_eq_map,
      BC.PartialMap.map_map] using hbCode
  obtain ⟨bl, hbl, hbodyCode⟩ := branch_get hbMap hb
  obtain ⟨π_l, τs_l, ws, hp_l⟩ := hp.matchVariants_toLLBC hEnv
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
  have hCodeS : Program.eraseStmt (BC.Statement.subst Δ.layoutSubst (.loop b)) =
      Program.eraseStmt (BC.Statement.loop bl) := by
    simpa only [BC.Statement.subst, Program.eraseStmt] using congrArg BC.Statement.loop hbCode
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
  | cons sl bl => simp [BC.Block.subst, Program.eraseBlock] at hcode

theorem seqContinue_case {s : BC.Statement} {tail : BC.Block}
    {Γ' Γ'' : BC.LftCtx} {Ω' Ω'' : Env} (he : b = s :: tail)
    (hr : Reorg D Δ Γ Ω Γ' Ω')
    (ihs : StatementCodeSimulation D Δ Γ' Ω' n s (.state .unit Γ'' Ω''))
    (ihb : BlockCodeSimulation D Δ Γ'' Ω'' n tail o) :
    BlockCodeSimulation D Δ Γ Ω n b o := by
  subst b
  intro bl hcode hs Ω_l hEnv
  cases bl with
  | nil => simp [BC.Block.subst, Program.eraseBlock] at hcode
  | cons sl bl =>
      simp only [BC.Block.subst, Program.eraseBlock, List.cons.injEq] at hcode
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
  | nil => simp [BC.Block.subst, Program.eraseBlock] at hcode
  | cons sl bl =>
      simp only [BC.Block.subst, Program.eraseBlock, List.cons.injEq] at hcode
      obtain ⟨Ω'_l, hr_l, hEnv', hs'⟩ := hr.execution_transfer hs hEnv
      obtain ⟨o_l, he_s, ho_s, hs_s⟩ := ih sl hcode.1 hs' Ω'_l hEnv'
      exact ⟨o_l, .seqExit rfl hr_l he_s (fun h => hn (ho_s.isUnit_iff.mp h)), ho_s, hs_s⟩

end BorrowCheck.LLBCA.CodeBlockCases

end
