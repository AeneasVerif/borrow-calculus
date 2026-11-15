/-
  Forward simulation of LLBCα statements and blocks against BC.
  See doc/Proofs/llbca.typ, Statement evaluation, and doc/BC/14-statements.typ.

  The reviewed StmtSim/BlockSim interfaces quantify an arbitrary injective
  input namespace, interpreting both state and syntax. State outcomes carry
  an existential injective output namespace. The proofs below retain those
  actual witnesses; unfinished namespace-sensitive realizations are identified
  at their individual obligations, not replaced by identity-image claims.
-/
module
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Switch.SymbolicBranch

public import BorrowCheck.BC.Proofs.EvalRvalue
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.LLBCA.Proofs.Sim.Assign
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinePlace
public import BorrowCheck.LLBCA.Proofs.Sim.Loop
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Contracts
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Outcomes.OutOfFuel
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Arguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Context
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Entry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.DeclaredEntry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Reorganization.BodyReorgTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Simulation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchReveal
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceExecution
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)
open private source_loop_entry from BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceExecution

mutual
private theorem statementWithSymbols_congr (s : Statement)
    {ν μ : SymbolId → SymbolId}
    (h : ∀ a ∈ statementSymbols s, ν a = μ a) :
    statementWithSymbols ν s = statementWithSymbols μ s := by
  cases s with
  | assign p rv => simp only [statementWithSymbols, Call.rvalueWithSymbols_eq_self]
  | abort | free p | «return» | «break» m | «continue» m | nop => rfl
  | call p f αs τs ops =>
      have hops (η : SymbolId → SymbolId) :
          ops.map (operandWithSymbols η) = ops := by
        have he : operandWithSymbols η = id :=
          funext (Call.operandWithSymbols_eq_self η)
        rw [he, List.map_id]
      simp only [statementWithSymbols, hops]
      congr 1
      apply List.map_congr_left
      intro τ hτ
      apply BC.Value.substSymbols_congr
      intro a ha
      apply h a
      exact Finset.mem_union_left _ ((mem_foldl_union
        (fun τ : BC.Value => τ.symbols) τs ∅ a).mpr (Or.inr ⟨τ, hτ, ha⟩))
  | callPtr p op ops =>
      have he (η : SymbolId → SymbolId) : operandWithSymbols η = id :=
        funext (Call.operandWithSymbols_eq_self η)
      simp only [statementWithSymbols, he, List.map_id, id_eq]
  | switch p bs fallback =>
      exact congrArg₂ (Statement.switch p)
        (literalBranchesWithSymbols_congr bs
          (fun a ha => h a (Finset.mem_union_left _ ha)))
        (fallbackWithSymbols_congr fallback
          (fun a ha => h a (Finset.mem_union_right _ ha)))
  | «match» p bs => exact congrArg (Statement.match p) (constructorBranchesWithSymbols_congr bs h)
  | loop b => exact congrArg Statement.loop (blockWithSymbols_congr b h)
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbols_congr (b : Block)
    {ν μ : SymbolId → SymbolId}
    (h : ∀ a ∈ blockSymbols b, ν a = μ a) :
    blockWithSymbols ν b = blockWithSymbols μ b := by
  cases b with
  | nil => rfl
  | cons s b =>
      exact congrArg₂ List.cons
        (statementWithSymbols_congr s (fun a ha => h a (Finset.mem_union_left _ ha)))
        (blockWithSymbols_congr b (fun a ha => h a (Finset.mem_union_right _ ha)))
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbols_congr (bs : BC.PartialMap BC.Literal.Val Block)
    {ν μ : SymbolId → SymbolId}
    (h : ∀ a ∈ literalBranchSymbols bs, ν a = μ a) :
    literalBranchesWithSymbols ν bs = literalBranchesWithSymbols μ bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbols] at h
      rw [literalBranchesWithSymbols, literalBranchesWithSymbols]
      congr
      funext k hk
      exact blockWithSymbols_congr (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbols_congr (bs : BC.PartialMap Nat Block)
    {ν μ : SymbolId → SymbolId}
    (h : ∀ a ∈ constructorBranchSymbols bs, ν a = μ a) :
    constructorBranchesWithSymbols ν bs = constructorBranchesWithSymbols μ bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbols] at h
      rw [constructorBranchesWithSymbols, constructorBranchesWithSymbols]
      congr
      funext k hk
      exact blockWithSymbols_congr (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbols_congr (b : Option Block)
    {ν μ : SymbolId → SymbolId}
    (h : ∀ a ∈ fallbackSymbols b, ν a = μ a) :
    fallbackWithSymbols ν b = fallbackWithSymbols μ b := by
  cases b with
  | none => rfl
  | some b => exact congrArg some (blockWithSymbols_congr b h)
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

private theorem constructorBranchesWithSymbols_eq_map (ν : SymbolId → SymbolId)
    (bs : BC.PartialMap Nat Block) :
    constructorBranchesWithSymbols ν bs = bs.map (blockWithSymbols ν) := by
  cases bs
  rfl

private theorem namespace_image_wellFormed_live
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolId → SymbolId) :
    ∀ p ∈ (Ω.toBCWithSymbols ν).bindings,
      p.2.WellFormedV D Δ.toBC ∧ p.2.AllValidLifetimes Γ := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := Env.mem_bindings_of_mem_curFrame hm
  have hw := hi.core.wellFormedAndLive.bindingsWf (b, v) hmem
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact ⟨hw.toBC_V.substSymbols ν,
        (allValidLifetimes_substSymbols ν Γ v.toBC).mpr
          (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)⟩

/- A layout-only mismatch at MATCH entry is absorbed by the branch's existing
   initial BC reorganization, keeping its checked outcomes exactly unchanged. -/
private theorem block_checking_of_layout
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {Ω_r : BC.Env} {b : Block} {Out : Set BC.Outcome}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hl : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν) Ω_r)
    (hwr : ∀ q ∈ Ω_r.bindings, q.2.WellFormedV D Δ.toBC)
    (hb : BC.EvalBlock D Δ.toBC Γ.toBC Ω_r b Out) :
    BC.EvalBlock D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) b Out := by
  have hw : ∀ p ∈ (Ω.toBCWithSymbols ν).bindings,
      p.2.WellFormedV D Δ.toBC ∧ p.2.AllValidLifetimes Γ.toBC := by
    intro p hp
    obtain ⟨hwp, hvp⟩ := namespace_image_wellFormed_live hi ν p hp
    exact ⟨hwp, hi.hiddenCtxWf.allValid_toBC hvp (hi.toBC_avoids ν p hp)⟩
  have hpair : BC.EnvSubtype D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) Ω_r ∧
      BC.Env.AllValidLifetimes Γ.toBC Ω_r := by
    unfold BC.Env.LayoutEquivalent at hl
    unfold BC.EnvSubtype BC.Env.AllValidLifetimes
    generalize (Ω.toBCWithSymbols ν).bindings = ps at *
    generalize Ω_r.bindings = qs at *
    induction hl with
    | nil => exact ⟨.nil, fun p hp => (List.not_mem_nil hp).elim⟩
    | @cons p q ps qs hp hs ih =>
        obtain ⟨hw₀, hv₀⟩ := hw p (List.mem_cons_self ..)
        have hw₁ := hwr q (List.mem_cons_self ..)
        obtain ⟨ht, hv⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun q hq => hwr q (List.mem_cons_of_mem _ hq))
        refine ⟨.cons ⟨hp.1, (hp.2.subtypeV hD Δ.toBC Γ.toBC ∅ hw₀ hw₁).1⟩ ht, ?_⟩
        intro p hm
        rcases List.mem_cons.mp hm with he | hm
        · subst p
          exact (hp.2.allValidLifetimes Γ.toBC).mp hv₀
        · exact hv p hm
  have hr : BC.Reorg D Δ.toBC Γ.toBC (Ω.toBCWithSymbols ν) Γ.toBC Ω_r :=
    Relation.ReflTransGen.single (.subtype rfl hpair.1 hpair.2)
  cases hb with
  | empty he hreorg ho => exact .empty he (hr.trans hreorg) ho
  | seq he hreorg hh ht hx ho => exact .seq he (hr.trans hreorg) hh ht hx ho

/-- Enlarging the checked outcome set preserves the actual result namespace. -/
private theorem Outcome.Sim.mono {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Out Out' : Set BC.Outcome} {out : Outcome}
    (h : Outcome.Sim D Δ Out out) (hsub : Out ⊆ Out') :
    Outcome.Sim D Δ Out' out := by
  cases out with
  | outOfFuel => trivial
  | abort => trivial
  | state r Γ' Ω' =>
      obtain ⟨hseal, hinv, ν, hinj, hmem⟩ := h
      exact ⟨hseal, hinv, ν, hinj, hsub hmem⟩

mutual
/-- **LLBC^α statement evaluation simulates BC statement evaluation.** -/
theorem statement_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hsymbols : statementSymbols s = ∅) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hseal hinv Out hbc
  have hctx := hinv.hiddenCtxWf
  have havoid := hinv.toBC_avoids ν
  have hwcΩ : ∀ q ∈ (Ω.toBCWithSymbols ν).bindings,
      q.2.WellFormedL D Δ.toBC ∧ q.2.Closed := by
    simpa only [Env.consAnonList_nil] using
      hinv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL ν
  cases s with
  | assign p rv =>
      exact assign_sim rfl (RvalueFnArgsSymbolFree.of_symbols (by simpa only [statementSymbols] using hsymbols))
        hD ν hinj hseal hinv Out hbc
  | call p f αs τs ops =>
      have hτsym : ∀ τ ∈ τs, τ.symbols = ∅ := by
        simp only [statementSymbols, Finset.union_eq_empty] at hsymbols
        exact ((BC.Values.foldl_symbols_eq_empty τs ∅).mp hsymbols.1).2
      exact Call.call_simulation rfl hτsym hD hbchk ν hinj hseal hinv Out hbc
  | callPtr p op ops =>
      exact Call.callPtr_simulation rfl hD hbchk ν hinj hseal hinv Out hbc
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hseal, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hseal, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hseal, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hseal, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | free p =>
      cases hbc with
      | free he hacc hdrop hcompat hwr hOut =>
          simp only [statementWithSymbols] at he
          injection he with hp
          subst hp
          subst Out
          have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.FrozenValue Γ := by
            intro b hb P name w hr
            exact Call.var_payload_frozen_of_wf
              (hinv.core.wellFormedAndLive.bindingsWf b hb) hr
          obtain ⟨hacc, hτ⟩ := hctx.envAccess hacc havoid (CapaAvoids.of_ne_deref (by simp))
          have hτwc := bcEnvAccess_wellFormedL_closed hwcΩ hacc
          have hdrop := hctx.forgettable hD hdrop (BC.Value.WellFormedL.box_iff.mp hτwc.1) hτwc.2
            (fun z hz hm => hτ z hz (by simpa only [BC.Value.lifetimes] using hm))
            BC.LftSet.lifetimes_empty
          obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
            Call.free_realization_of_namespace hinj hinv hvars hacc hdrop hcompat hwr
          refine ⟨_, heval, hseal, hinv', ν, hinj, ?_⟩
          simp only [Set.mem_singleton_iff, himage]
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | switch p branches fallback =>
      have hparts : literalBranchSymbols branches = ∅ ∧ fallbackSymbols fallback = ∅ := by
        simpa only [statementSymbols, Finset.union_eq_empty] using hsymbols
      have hfixed : statementWithSymbols ν (.switch p branches fallback) =
          .switch p branches fallback := by
        apply Call.checking_statement_fixed
        intro a ha
        rw [hsymbols] at ha
        exact (Finset.notMem_empty a ha).elim
      rw [hfixed] at hbc
      cases hbc with
      | switch he hacc hlit hcover hbodies houts hfbody hfout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π τ_lit outs out_other
          obtain ⟨ty, rfl⟩ := Call.literal_type_exists hlit
          obtain ⟨hacc, -⟩ := hctx.envAccess hacc havoid (CapaAvoids.of_ne_deref (by simp))
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            Call.source_literalPlace hinj hinv hacc
          by_cases hbranch : lv ∈ branches
          · obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hbranch
            have hbsy : blockSymbols b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using Call.literal_branch_symbols hget
            have hbfixed : blockWithSymbols ν b = b := by
              apply Call.checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbody := hbodies lv b hget
            rw [← hbfixed] at hbody
            obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hseal hinv _ hbody
            exact ⟨out, .switchBranch rfl hplace hget heval,
              hresult.mono (houts lv b hget)⟩
          · cases hfall : fallback with
            | none => exact (hbranch (hcover hfall lv htype)).elim
            | some b =>
                have hbsy : blockSymbols b = ∅ := by
                  simpa only [hfall, fallbackSymbols] using hparts.2
                have hbfixed : blockWithSymbols ν b = b := by
                  apply Call.checking_block_fixed
                  intro a ha
                  rw [hbsy] at ha
                  exact (Finset.notMem_empty a ha).elim
                have hbody := hfbody b hfall
                rw [← hbfixed] at hbody
                obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hseal hinv _ hbody
                exact ⟨out, .switchFallback rfl hplace hbranch heval,
                  hresult.mono (hfout b hfall)⟩
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          rw [BC.Env.Expand.eq_expandFn hexp_true] at htrue
          rw [BC.Env.Expand.eq_expandFn hexp_false] at hfalse
          obtain ⟨hacc, -⟩ := hctx.envAccess hacc havoid (CapaAvoids.of_ne_deref (by simp))
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            Call.source_symbolicPlace_tagged hinj hinv hacc
          subst hguard
          have hselect : ∃ Out_c,
              BC.EvalBlock D Δ.toBC Γ.toBC
                ((Ω.toBCWithSymbols ν).expandFn (ν s_r) c)
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Out_c, hbody, hsub⟩ := hselect
          have hget_c : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
            cases c with
            | true => exact hget_true
            | false => exact hget_false
          have hbsy : blockSymbols (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using Call.literal_branch_symbols hget_c
          have hbfixed : blockWithSymbols ν (if c then b_true else b_false) =
              (if c then b_true else b_false) := by
            apply Call.checking_block_fixed
            intro a ha
            rw [hbsy] at ha
            exact (Finset.notMem_empty a ha).elim
          obtain ⟨hi', himage, -⟩ := symbolic_switch_branch_state hinj hinv hplace
          rw [← himage, ← hbfixed] at hbody
          obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hseal hi' _ hbody
          exact ⟨out, .switchSymbolic rfl hdom hget_true hget_false hrawAccess hplace
            (Env.Expand.expandFn _ _ Ω (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
            heval, hresult.mono hsub⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | loop he | call he | callPtr he => cases he
  | «match» p branches =>
      simp only [statementWithSymbols, constructorBranchesWithSymbols_eq_map] at hbc
      cases hbc with
      | matchCons he hacc hget hbody hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T c τs υs b Out_b
          obtain ⟨b₀, hget₀, hb⟩ := BC.PartialMap.exists_of_getElem?_map hget
          obtain ⟨hacc, -⟩ := hctx.envAccess hacc havoid (CapaAvoids.of_ne_deref (by simp))
          obtain ⟨cons, αs, τs', vs, ηs, τ_h_0?, π_v, hplace⟩ :=
            Call.source_matchPlace_cons hinj hinv hacc (.refl rfl)
          rw [← hb] at hbody
          have hbsymbols : blockSymbols b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbols hget₀ ha
            rw [show constructorBranchSymbols branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols ν hinj hseal hinv Out_b hbody
          exact ⟨out, .match rfl .refl hplace hget₀ (.refl rfl) hebody, hresult.mono hout⟩
      | matchAdt he hacc hdecl hbounds hcover hfreshγ hΓs hnoShared hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d αs γs Γs Ωs outs
          obtain ⟨hacc, -⟩ := hctx.envAccess hacc havoid (CapaAvoids.of_ne_deref (by simp))
          have hv : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.FrozenValue Γ := by
            intro b hb P name w hr
            exact Call.var_payload_frozen_of_wf
              (hinv.core.wellFormedAndLive.bindingsWf b hb) hr
          obtain ⟨c, cons, αs', τs', vs, ηs, τ_h_0?, π_v, hc, hplace, hbranch⟩ :=
            Call.source_match_folded (constructorBranchSymbols branches) hD hinj hinv hv hacc hdecl
          have hcb : c ∈ branches := hcover c hc
          obtain ⟨b₀, hget₀⟩ := (BC.PartialMap.mem_dom_iff (m := branches)).mp hcb
          have hget : (branches.map (blockWithSymbols ν))[c]? = some (blockWithSymbols ν b₀) :=
            BC.PartialMap.getElem?_map_of_getElem? hget₀
          by_cases hex : T_d.ctorExists c = []
          swap
          · obtain ⟨E', η, hreorg, hplace₁, hrefine, hi', hη, hagree, hblock⟩ :=
              Call.source_match_reveal (constructorBranchSymbols branches) hD hinj hinv hacc
                hdecl hc hex hplace (hnoShared c _ hget hex) (hfreshγ c _ hget)
                (hwrites c _ hget)
            have hbody₀ := hbodies c _ hget
            rw [hΓs c _ hget] at hbody₀
            have hbody := hblock _ _ hbody₀
            have hsyntax : blockWithSymbols η b₀ = blockWithSymbols ν b₀ :=
              blockWithSymbols_congr b₀
                (fun s hs => hagree s (Call.constructor_branch_symbols hget₀ hs))
            rw [← hsyntax] at hbody
            have hbsymbols : blockSymbols b₀ = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro a ha
              have hm := Call.constructor_branch_symbols hget₀ ha
              rw [show constructorBranchSymbols branches = ∅ from hsymbols] at hm
              exact Finset.notMem_empty a hm
            obtain ⟨out, hebody, hresult⟩ :=
              block_sim hD hbchk hbsymbols η hη rfl hi' (outs c) hbody
            exact ⟨out, .match rfl hreorg hplace₁ hget₀ hrefine hebody,
              hresult.mono (hout c _ hget)⟩
          have hγc : γs c = [] := by
            have h := (hfreshγ c _ hget).1
            rw [hex] at h
            exact List.eq_nil_of_length_eq_zero h
          have hΓc : Γs c = Γ.toBC := by
            rw [hΓs c _ hget, hγc]
            obtain ⟨l, f, cs, h1, h2⟩ := Γ.toBC
            simp [BC.LftCtx.extend, BC.LftCtx.killSet]
          have hwrite := hwrites c _ hget
          rw [hγc, List.map_nil] at hwrite
          obtain ⟨Ω', η, href, hi', hη, hagree, hlayout, hv', hf'⟩ :=
            hbranch (Ωs c) hex hwrite
          have hsyntax : blockWithSymbols η b₀ = blockWithSymbols ν b₀ :=
            blockWithSymbols_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbols hget₀ hs))
          have hwΩ := fun p hp => (namespace_image_wellFormed_live hinv ν p hp).1
          have hwroot := Call.envAccess_wellFormed hwΩ hacc
          have hwr := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read hacc) hwΩ
            (Call.unfold_cons_compat hdecl hc hex hwroot)
          have hbody₀ := hbodies c _ hget
          rw [hΓc] at hbody₀
          have hbody := block_checking_of_layout hD hi' hlayout hwr hbody₀
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbols b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbols hget₀ ha
            rw [show constructorBranchSymbols branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hseal hi' (outs c) hbody
          exact ⟨out, .match rfl .refl hplace hget₀ (href.toRaw hD hinv) hebody,
            hresult.mono (hout c _ hget)⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
  | loop b =>
      cases n with
      | zero => exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, trivial⟩
      | succ n' =>
          simp only [statementWithSymbols] at hbc
          cases hbc with
          | loop he hle hsub hvalid hbody hnot hback hOut =>
              injection he with hb
              subst hb
              subst Out
              rename_i Γ_f Ω_f Out_b
              have hv : ∀ p ∈ Ω.bindings, ∀ {P name w},
                  Read p.2 P (.var name w) → w.FrozenValue Γ := by
                intro p hp P name w hr
                exact Call.var_payload_frozen_of_wf
                  (hinv.core.wellFormedAndLive.bindingsWf p hp) hr
              /- The LLBCα fixed point has the BC view `Γ_f` and the hidden lifetimes of
                 `Γ`: `Γ_f` has the live lifetimes of `toBC(Γ)`, none of them hidden. -/
              have hH : ∀ x ∈ Γ.hidden, x ∉ Γ_f.live := by
                intro x hx hl
                rw [LftCtxWellFormed.live_eq_of_le hle] at hl
                exact hctx.not_hidden hl hx
              let Γ₁ : LftCtx := LftCtx.ofBCHidden Γ_f Γ.hidden
              have hctx₁ : Γ₁.HiddenCtxWf := LftCtx.ofBCHidden_hiddenCtxWf hH
              have hto₁ : Γ₁.toBC = Γ_f := LftCtx.ofBCHidden_toBC hH
              have hle₁ : Γ.Le Γ₁ := LftCtx.le_of_toBC_le hctx hctx₁ rfl (hto₁ ▸ hle)
              have hvalid₁ : BC.Env.AllValidLifetimes Γ₁.toBC Ω_f := by
                rw [hto₁]
                exact hvalid
              have hsub' := hctx.envSubtype hD hsub hwcΩ havoid (hctx₁.envAvoids_of_allValid hvalid₁)
              obtain ⟨Ω₁, η, hentry, hi₁, hη, hagree, himage, hv₁, hf₁⟩ :=
                source_loop_entry (Γf := Γ₁.toLftCtx) (blockSymbols b) hinv hinj hv hle₁.1
                  hsub' (hctx₁.envAllValid hvalid₁) (hctx₁.envAvoids_of_allValid hvalid₁) hctx₁.2
              change Env.SimInvariant D Δ Γ₁ [] Ω₁ at hi₁
              have hsyntax : blockWithSymbols η b = blockWithSymbols ν b :=
                blockWithSymbols_congr b hagree
              have hbody₀ := hbody
              rw [← himage, ← hsyntax, ← hto₁] at hbody
              obtain ⟨out, hebody, hresult⟩ :=
                block_sim (n := n') hD hbchk hsymbols η hη rfl hi₁ _ hbody
              cases hlift : out.lift with
              | some out' =>
                  exact ⟨out', .loopExit rfl rfl hle₁ hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift,
                    hresult.lift hlift⟩
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Γ' Ω' =>
                      obtain ⟨hseal', hi', μ, hμ, hmem⟩ := hresult
                      cases r with
                      | unit => exact (hnot _ hmem _ _ _ rfl rfl).elim
                      | «return» => cases hlift
                      | «break» k =>
                          cases k with
                          | zero => cases hlift
                          | succ k => cases hlift
                      | «continue» k =>
                          cases k with
                          | succ k => cases hlift
                          | zero =>
                              cases n' with
                              | zero =>
                                  exact ⟨.outOfFuel, .loopContinue rfl rfl hle₁ hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody
                                    (.loopOutOfFuel rfl rfl rfl), trivial⟩
                              | succ m =>
                                  obtain ⟨hbackCtx, hbackEnv⟩ := hback _ hmem _ _ rfl
                                  have hsyntaxμ : blockWithSymbols μ b = blockWithSymbols ν b :=
                                    blockWithSymbols_congr b (fun a ha =>
                                      (Finset.notMem_empty a (hsymbols ▸ ha)).elim)
                                  have hbodyμ := hbody₀
                                  rw [← hsyntaxμ] at hbodyμ
                                  have hloop : BC.EvalStmt D Δ.toBC Γ'.toBC (Ω'.toBCWithSymbols μ)
                                      (statementWithSymbols μ (.loop b)) _ :=
                                    .loop rfl hbackCtx hbackEnv hvalid hbodyμ hnot hback rfl
                                  obtain ⟨next, hnext, hnextResult⟩ :=
                                    statement_sim (n := m + 1) hD hbchk hsymbols
                                      μ hμ hseal' hi' _ hloop
                                  exact ⟨next, .loopContinue rfl rfl hle₁ hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody hnext, hnextResult⟩
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | call he | callPtr he =>
              cases he
termination_by (n, BC.Statement.rank s)
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing

/-- **LLBC^α block evaluation simulates BC block evaluation.** -/
theorem block_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {b : Block}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hsymbols : blockSymbols b = ∅) :
    BlockSim D Δ Γ n Ω b := by
  intro ν hinj hseal hinv Out hbc
  cases b with
  | nil =>
      cases hbc with
      | empty hb hreorg hOut =>
          subst Out
          obtain ⟨Γ', Ω', ν', hΓ', hsl', hr, hi, hinj', he⟩ :=
            reorganization_steps_simWithSymbols hD hinj hinv hseal hreorg
          refine ⟨_, .empty rfl hr rfl, hsl', hi, ν', hinj', ?_⟩
          simp only [Set.mem_singleton_iff, he, hΓ']
      | seq hb => cases hb
  | cons s tail =>
      have hparts : statementSymbols s = ∅ ∧ blockSymbols tail = ∅ := by
        simpa only [blockSymbols, Finset.union_eq_empty] using hsymbols
      cases hbc with
      | empty hb => cases hb
      | seq hb hreorg hhead htail hexit hOut =>
          injection hb with hs hb'
          subst hs
          subst hb'
          subst Out
          obtain ⟨Γ₁, Ω₁, η, hΓ₁, hsl₁, hr, hi₁, hη, himage⟩ :=
            reorganization_steps_simWithSymbols hD hinj hinv hseal hreorg
          have hsyntax : statementWithSymbols η s = statementWithSymbols ν s :=
            statementWithSymbols_congr s (fun a ha =>
              (Finset.notMem_empty a (hparts.1 ▸ ha)).elim)
          rw [← himage, ← hsyntax, ← hΓ₁] at hhead
          obtain ⟨out, hehead, hresult⟩ :=
            statement_sim hD hbchk hparts.1 η hη hsl₁ hi₁ _ hhead
          cases out with
          | outOfFuel =>
              exact ⟨.outOfFuel, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | abort =>
              exact ⟨.abort, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | state r Γ₂ Ω₂ =>
              obtain ⟨hsl₂, hi₂, μ, hμ, hmem⟩ := hresult
              cases r with
              | unit =>
                  have hb := htail _ hmem _ _ rfl
                  have hsyntaxTail : blockWithSymbols μ tail = blockWithSymbols ν tail :=
                    blockWithSymbols_congr tail (fun a ha =>
                      (Finset.notMem_empty a (hparts.2 ▸ ha)).elim)
                  rw [← hsyntaxTail] at hb
                  obtain ⟨out, hetail, hout⟩ := block_sim hD hbchk hparts.2 μ hμ hsl₂ hi₂ _ hb
                  exact ⟨out, .seqContinue rfl hr hehead hetail,
                    hout.mono (fun o ho => ⟨_, hmem, ho⟩)⟩
              | «return» | «break» k | «continue» k =>
                  refine ⟨_, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), hsl₂, hi₂, μ, hμ, ?_⟩
                  refine ⟨_, hmem, ?_⟩
                  rw [hexit _ hmem (by intros; simp)]
                  exact Set.mem_singleton _
termination_by (n, BC.Statement.blockRank b)
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing
end

end BorrowCheck.LLBCA

end
