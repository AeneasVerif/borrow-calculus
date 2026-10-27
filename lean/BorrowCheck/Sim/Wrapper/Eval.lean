module

public import BorrowCheck.LLBCA.Proofs.Sim
public import BorrowCheck.LLBC.Proofs.Sim.Simulation
public import BorrowCheck.PL.Proofs.Simulation
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLEnv
public import BorrowCheck.Sim.WrapperDefs
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic

@[expose] public section

namespace BorrowCheck.Sim

open private BorrowCheck.LLBCA.literal_of_mutable_image
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.NamespaceFreshSymbolic

/-! ### The wrapper statement in the three simulations -/

theorem wrapperStmt_symbols (f : String) (v_u32 : UInt32) :
    LLBCA.statementSymbols (wrapperStmt f v_u32) = ∅ := by
  simp [wrapperStmt, LLBCA.statementSymbols, LLBCA.operandSymbols]

theorem wrapperStmt_withSymbols (f : String) (v_u32 : UInt32) :
    LLBCA.statementWithSymbols id (wrapperStmt f v_u32) = wrapperStmt f v_u32 := by
  simp [wrapperStmt, LLBCA.statementWithSymbols, LLBCA.operandWithSymbols]

theorem wrapperLLBCAEnv_toBCWithSymbols :
    wrapperLLBCAEnv.toBCWithSymbols id = wrapperBCEnv := by
  simp [wrapperLLBCAEnv, wrapperBCEnv, LLBCA.Env.toBCWithSymbols, LLBCA.Env.toBC,
    LLBCA.Env.curFrame, LLBCA.Env.bindings, LLBCA.bindingsToBC, BC.Env.substSymbols,
    LLBCA.Value.toBC]

theorem wrapperStmt_subst (f : String) (v_u32 : UInt32) :
    BC.Statement.subst LLBCA.TyVarCtx.empty.layoutSubst (wrapperStmt f v_u32) =
      wrapperStmt f v_u32 := by
  simp [wrapperStmt, BC.Statement.subst, BC.Operand.subst]

/-! ### Inverting the PL relation on the wrapper environment -/

/-- Every element is an anonymous LLBC binding. -/
def AllAnon (es : List LLBC.EnvElem) : Prop :=
  ∀ e ∈ es, ∃ u, e = .binding .anon u

/-- An LLBC environment related to the empty PL environment at a positive
    depth holds anonymous bindings only. -/
theorem envRel_nil_allAnon {D : BC.DeclCtx} {H : PL.Heap} {Ω : LLBC.Env}
    {σ : PL.Sim.IdSubst} {m : Nat} {Ω_l : PL.Env} {Ω_r : LLBC.Env}
    (h : PL.Sim.EnvRel D H Ω σ m Ω_l Ω_r) (hl : Ω_l = []) (hm : 0 < m) :
    AllAnon Ω_r.elems := by
  induction h with
  | envZero hz =>
      subst hz
      exact absurd hm (Nat.lt_irrefl 0)
  | empty _ _ hr =>
      subst hr
      intro e he
      cases he
  | frame _ hl' => simp [hl'] at hl
  | binder _ hl' => simp [hl'] at hl
  | anon _ hr _ ih =>
      subst hr
      intro e he
      simp only [LLBC.Env.cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨_, rfl⟩
      · exact ih hl (Nat.succ_pos _) e he

/-- An LLBC environment related to the PL environment `[x ↦ b]` at a positive
    depth is `x ↦ w` surrounded by anonymous bindings, with the content of `b`
    related to `w` at a positive depth. -/
theorem envRel_single_inv {D : BC.DeclCtx} {H : PL.Heap} {Ω : LLBC.Env}
    {σ : PL.Sim.IdSubst} {m : Nat} {Ω_l : PL.Env} {Ω_r : LLBC.Env}
    {x : String} {b : PL.BlockId}
    (h : PL.Sim.EnvRel D H Ω σ m Ω_l Ω_r) (hl : Ω_l = [.binding x b]) (hm : 0 < m) :
    ∃ pre post w v_l k, Ω_r.elems = pre ++ .binding (.named x) w :: post ∧
      AllAnon pre ∧ AllAnon post ∧ PL.HeapRead H ⟨b, []⟩ v_l ∧
      PL.Sim.Rel D H Ω σ (k + 1) ⟨b, []⟩ v_l w := by
  induction h with
  | envZero hz =>
      subst hz
      exact absurd hm (Nat.lt_irrefl 0)
  | empty _ hl' => simp [hl'] at hl
  | frame _ hl' => simp [hl'] at hl
  | binder _ hl' hr hread hrel hrest =>
      subst hr
      simp only [hl', List.cons.injEq, PL.EnvElem.binding.injEq] at hl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
      exact ⟨[], _, _, _, _, rfl, (fun e he => by cases he),
        envRel_nil_allAnon hrest rfl (Nat.succ_pos _), hread, hrel⟩
  | @anon _ _ _ _ _ v_r _ hr _ ih =>
      subst hr
      obtain ⟨pre, post, w, v_l, k, he, hpre, hpost, hread, hrel⟩ :=
        ih hl (Nat.succ_pos _)
      refine ⟨.binding .anon v_r :: pre, post, w, v_l, k, ?_, ?_, hpost, hread, hrel⟩
      · simp [LLBC.Env.cons, he]
      · intro e he'
        simp only [List.mem_cons] at he'
        rcases he' with rfl | he'
        · exact ⟨_, rfl⟩
        · exact hpre e he'

/-! ### Inverting the LLBCα → LLBC conversion -/

/-- Every element is an anonymous LLBCα binding. -/
def AllAnonA (es : List LLBCA.EnvElem) : Prop :=
  ∀ e ∈ es, ∃ u, e = .binding .anon u

/-- Converting to anonymous LLBC bindings only comes from anonymous LLBCα
    bindings. -/
theorem envToLLBC_allAnon {D : BC.DeclCtx} {Δ : LLBCA.TyVarCtx} {Ω_r : LLBCA.Env}
    {Ω_l : LLBC.Env} (h : LLBCA.EnvToLLBC D Δ Ω_r Ω_l) (hl : AllAnon Ω_l.elems) :
    AllAnonA Ω_r.elems := by
  induction h with
  | empty hr =>
      subst hr
      intro e he
      cases he
  | frame _ hl' =>
      subst hl'
      obtain ⟨u, hu⟩ := hl .frame (List.mem_cons_self ..)
      cases hu
  | binding hr hl' _ _ ih =>
      subst hr hl'
      obtain ⟨u, hu⟩ := hl _ (List.mem_cons_self ..)
      simp only [LLBC.EnvElem.binding.injEq] at hu
      obtain ⟨rfl, -⟩ := hu
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨_, rfl⟩
      · exact ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) e he

/-- The conversion maps `x ↦ w` surrounded by anonymous bindings back to
    `x ↦ v` surrounded by anonymous bindings, with `v` converting to `w`. -/
theorem envToLLBC_single_inv {D : BC.DeclCtx} {Δ : LLBCA.TyVarCtx} {Ω_r : LLBCA.Env}
    {Ω_l : LLBC.Env} (h : LLBCA.EnvToLLBC D Δ Ω_r Ω_l) :
    ∀ {pre post : List LLBC.EnvElem} {x : String} {w : LLBC.Value},
      Ω_l.elems = pre ++ .binding (.named x) w :: post → AllAnon pre → AllAnon post →
      ∃ pre' post' v, Ω_r.elems = pre' ++ .binding (.named x) v :: post' ∧
        AllAnonA pre' ∧ AllAnonA post' ∧ LLBCA.ToLLBC D Δ v w := by
  induction h with
  | empty _ hl =>
      intro pre post x w he
      subst hl
      simp [LLBC.Env.empty] at he
  | frame _ hl _ =>
      intro pre post x w he hpre
      subst hl
      cases pre with
      | nil => simp [LLBC.Env.pushFrame] at he
      | cons e pre =>
          simp only [LLBC.Env.pushFrame, List.cons_append, List.cons.injEq] at he
          obtain ⟨u, hu⟩ := hpre e (List.mem_cons_self ..)
          rw [← he.1] at hu
          cases hu
  | @binding Ω_r Ω'_r Ω_l Ω'_l b v w' hr hl hv hrest ih =>
      intro pre post x w he hpre hpost
      subst hr hl
      cases pre with
      | nil =>
          simp only [LLBC.Env.cons, List.nil_append, List.cons.injEq,
            LLBC.EnvElem.binding.injEq] at he
          obtain ⟨⟨rfl, rfl⟩, hpost'⟩ := he
          refine ⟨[], Ω'_r.elems, v, rfl, (fun e he => by cases he), ?_, hv⟩
          exact envToLLBC_allAnon hrest (hpost' ▸ hpost)
      | cons e pre =>
          simp only [LLBC.Env.cons, List.cons_append, List.cons.injEq] at he
          obtain ⟨u, hu⟩ := hpre e (List.mem_cons_self ..)
          rw [← he.1] at hu
          simp only [LLBC.EnvElem.binding.injEq] at hu
          obtain ⟨rfl, -⟩ := hu
          obtain ⟨pre', post', v', he', hpre', hpost', hv'⟩ :=
            ih he.2 (fun e' he' => hpre e' (List.mem_cons_of_mem _ he')) hpost
          refine ⟨.binding .anon v :: pre', post', v', by simp [he'], ?_, hpost', hv'⟩
          intro e' he''
          simp only [List.mem_cons] at he''
          rcases he'' with rfl | he''
          · exact ⟨_, rfl⟩
          · exact hpre' e' he''

/-! ### The LLBCα environment `x ↦ v` surrounded by anonymous bindings -/

theorem single_curFrame_bindings {pre post : List LLBCA.EnvElem} {x : String}
    {v : LLBCA.Value} (hpre : AllAnonA pre) (hpost : AllAnonA post) :
    LLBCA.bindingsToBC
        (LLBCA.Env.curFrame ⟨pre ++ .binding (.named x) v :: post⟩).bindings =
      [(x, v.toBC)] := by
  induction pre with
  | nil =>
      induction post with
      | nil =>
          simp [LLBCA.Env.curFrame, LLBCA.Env.bindings, LLBCA.bindingsToBC]
      | cons e post ih =>
          obtain ⟨u, rfl⟩ := hpost e (List.mem_cons_self ..)
          have ih' := ih (fun e' he' => hpost e' (List.mem_cons_of_mem _ he'))
          simp only [LLBCA.Env.curFrame, LLBCA.Env.bindings, LLBCA.bindingsToBC,
            List.nil_append, List.takeWhile_cons] at ih' ⊢
          simpa using ih'
  | cons e pre ih =>
      obtain ⟨u, rfl⟩ := hpre e (List.mem_cons_self ..)
      have ih' := ih (fun e' he' => hpre e' (List.mem_cons_of_mem _ he'))
      simp only [LLBCA.Env.curFrame, LLBCA.Env.bindings, LLBCA.bindingsToBC,
        List.cons_append, List.takeWhile_cons] at ih' ⊢
      simpa using ih'

theorem single_lookup {pre post : List LLBCA.EnvElem} {x : String}
    {v : LLBCA.Value} (hpre : AllAnonA pre) :
    LLBCA.Env.lookup ⟨pre ++ .binding (.named x) v :: post⟩ pre.length = some v := by
  induction pre with
  | nil => simp [LLBCA.Env.lookup, LLBCA.Env.bindings]
  | cons e pre ih =>
      obtain ⟨u, rfl⟩ := hpre e (List.mem_cons_self ..)
      have ih' := ih (fun e' he' => hpre e' (List.mem_cons_of_mem _ he'))
      simp only [LLBCA.Env.lookup, LLBCA.Env.bindings] at ih' ⊢
      simpa using ih'

theorem single_mem_bindings {pre post : List LLBCA.EnvElem} {x : String}
    {v : LLBCA.Value} :
    (.named x, v) ∈ (⟨pre ++ .binding (.named x) v :: post⟩ : LLBCA.Env).bindings := by
  simp only [LLBCA.Env.bindings, List.mem_filterMap]
  exact ⟨.binding (.named x) v, by simp, rfl⟩

/-! ### Literal inversions -/

/-- A literal converts to the LLBC literal it carries. -/
theorem toLLBC_lit_inv {D : BC.DeclCtx} {Δ : LLBCA.TyVarCtx} {tag : Option (LLBCA.SymbolId × Bool)}
    {lv : LLBCA.Literal} {w : LLBC.Value} (h : LLBCA.ToLLBC D Δ (.lit tag lv) w) :
    w = .lit lv.lit := by
  cases h with
  | lit hv hw =>
      cases hv
      exact hw
  | var hv => cases hv
  | tuple hv => cases hv
  | mutLoan hv => cases hv
  | mutBorrow hv => cases hv
  | deadMutBorrow hv => cases hv
  | cyclicMutLoan hv => cases hv
  | cyclicMutBorrow hv => cases hv
  | virtualMutLoan hv => cases hv
  | fakeMutLoan hv => cases hv
  | shrLoan hv => cases hv
  | shrBorrow hv => cases hv
  | deadShrBorrow hv => cases hv
  | resBorrow hv => cases hv
  | activatedResBorrow hv => cases hv
  | cyclicResBorrow hv => cases hv
  | resLoan hv => cases hv
  | activatedResLoan hv => cases hv
  | cyclicResLoan hv => cases hv
  | box hv => cases hv
  | adt hv => cases hv
  | botNone hv => cases hv
  | botSome hv => cases hv
  | ifThenElse hv => cases hv
  | fnPtr hv => cases hv
  | ghost hv => cases hv

/-- A value read at a `cycle`-free path, well formed and live, whose BC image is
    a plain literal type converts to an LLBC literal: below its ghost holders (transparent
    for both conversions), it is a literal. -/
theorem literal_of_image {D : BC.DeclCtx} {Δ : LLBCA.TyVarCtx} {Γ : LLBCA.LftCtx}
    {Ω : LLBCA.Env} {π : LLBCA.Path} {v : LLBCA.Value} {τ : BC.Literal.Ty} {w : LLBC.Value}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : LLBCA.PathElem.cycle ∉ π.projs)
    (hr : LLBCA.EnvRead Ω π v) (hto : v.toBC = .lit τ) (hw : LLBCA.ToLLBC D Δ v w) :
    ∃ lv : LLBCA.Literal, w = .lit lv.lit ∧ lv.toBC = τ := by
  induction hsz : sizeOf v using Nat.strong_induction_on generalizing v π with
  | _ n ih =>
    by_cases hg : ∃ u ηs, v = .ghost u ηs
    · obtain ⟨u, ηs, rfl⟩ := hg
      have hw' : LLBCA.ToLLBC D Δ u w := LLBCA.ToLLBC.cases_iff.mp hw
      exact ih (sizeOf u) (by subst hsz; simp; omega) (v := u) hwf hal
        (by simpa using hnc) (hr.append (.ghost rfl rfl (.base rfl rfl)))
        (by simpa only [LLBCA.Value.toBC] using hto) hw' rfl
    · obtain ⟨tag, lv, rfl, -, hlv⟩ := LLBCA.literal_of_mutable_image hwf hal hc hnc hr
        (fun u ηs he => hg ⟨u, ηs, he⟩) hto
      exact ⟨lv, toLLBC_lit_inv hw, hlv⟩

/-- At a positive depth, a PL value related to an LLBC literal is that literal. -/
theorem rel_lit_inv {D : BC.DeclCtx} {H : PL.Heap} {Ω : LLBC.Env} {σ : PL.Sim.IdSubst}
    {k : Nat} {π : PL.Path} {v_l : PL.Value} {lit : BC.Literal.Val}
    (h : PL.Sim.Rel D H Ω σ (k + 1) π v_l (.lit lit)) : v_l = .lit lit := by
  cases h with
  | zero hm => cases hm
  | literal _ hl hr =>
      cases hr
      exact hl
  | tuple _ _ hr => cases hr
  | adt _ _ hr => cases hr
  | fnPtr _ _ hr => cases hr
  | bottom _ hr => cases hr
  | shrLoan _ hr => cases hr
  | mutLoan _ hr => cases hr
  | mutBorrow _ _ hr => cases hr
  | shrBorrow _ _ hr => cases hr
  | resLoan _ hr => cases hr
  | resBorrow _ _ hr => cases hr
  | cyclicMutLoan _ hr => cases hr
  | cyclicMutBorrow _ hr => cases hr
  | cyclicResLoan _ hr => cases hr
  | cyclicResBorrow _ _ hr => cases hr
  | box _ _ hr => cases hr

end BorrowCheck.Sim

end
