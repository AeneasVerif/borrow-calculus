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
public import BorrowCheck.BC.Proofs.ExpandAnnotations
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
import all BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceExecution
import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)
open private source_loop_entry from BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceExecution

mutual
private theorem statementWithSymbolicIds_congr (s : Statement)
    {ν μ : SymbolicId → SymbolicId}
    (h : ∀ a ∈ statementSymbolicIds s, ν a = μ a) :
    statementWithSymbolicIds ν s = statementWithSymbolicIds μ s := by
  cases s with
  | assign p rv => simp only [statementWithSymbolicIds, Call.rvalueWithSymbolicIds_eq_self]
  | abort | free p | «return» | «break» m | «continue» m | nop => rfl
  | call p f αs τs ops =>
      have hops (η : SymbolicId → SymbolicId) :
          ops.map (operandWithSymbolicIds η) = ops := by
        have he : operandWithSymbolicIds η = id :=
          funext (Call.operandWithSymbolicIds_eq_self η)
        rw [he, List.map_id]
      simp only [statementWithSymbolicIds, hops]
      congr 1
      apply List.map_congr_left
      intro τ hτ
      apply BC.Ty.substSymbolicIds_congr
      intro a ha
      apply h a
      exact Finset.mem_union_left _ ((mem_foldl_union
        (fun τ : BC.Ty => τ.symbolicIds) τs ∅ a).mpr (Or.inr ⟨τ, hτ, ha⟩))
  | callPtr p op ops =>
      have he (η : SymbolicId → SymbolicId) : operandWithSymbolicIds η = id :=
        funext (Call.operandWithSymbolicIds_eq_self η)
      simp only [statementWithSymbolicIds, he, List.map_id, id_eq]
  | switch p bs fallback =>
      exact congrArg₂ (Statement.switch p)
        (literalBranchesWithSymbolicIds_congr bs
          (fun a ha => h a (Finset.mem_union_left _ ha)))
        (fallbackWithSymbolicIds_congr fallback
          (fun a ha => h a (Finset.mem_union_right _ ha)))
  | «match» p bs => exact congrArg (Statement.match p) (constructorBranchesWithSymbolicIds_congr bs h)
  | loop b => exact congrArg Statement.loop (blockWithSymbolicIds_congr b h)
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbolicIds_congr (b : Block)
    {ν μ : SymbolicId → SymbolicId}
    (h : ∀ a ∈ blockSymbolicIds b, ν a = μ a) :
    blockWithSymbolicIds ν b = blockWithSymbolicIds μ b := by
  cases b with
  | nil => rfl
  | cons s b =>
      exact congrArg₂ List.cons
        (statementWithSymbolicIds_congr s (fun a ha => h a (Finset.mem_union_left _ ha)))
        (blockWithSymbolicIds_congr b (fun a ha => h a (Finset.mem_union_right _ ha)))
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbolicIds_congr (bs : BC.PartialMap BC.Literal.Val Block)
    {ν μ : SymbolicId → SymbolicId}
    (h : ∀ a ∈ literalBranchSymbolicIds bs, ν a = μ a) :
    literalBranchesWithSymbolicIds ν bs = literalBranchesWithSymbolicIds μ bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbolicIds] at h
      rw [literalBranchesWithSymbolicIds, literalBranchesWithSymbolicIds]
      congr
      funext k hk
      exact blockWithSymbolicIds_congr (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbolicIds_congr (bs : BC.PartialMap Nat Block)
    {ν μ : SymbolicId → SymbolicId}
    (h : ∀ a ∈ constructorBranchSymbolicIds bs, ν a = μ a) :
    constructorBranchesWithSymbolicIds ν bs = constructorBranchesWithSymbolicIds μ bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbolicIds] at h
      rw [constructorBranchesWithSymbolicIds, constructorBranchesWithSymbolicIds]
      congr
      funext k hk
      exact blockWithSymbolicIds_congr (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbolicIds_congr (b : Option Block)
    {ν μ : SymbolicId → SymbolicId}
    (h : ∀ a ∈ fallbackSymbolicIds b, ν a = μ a) :
    fallbackWithSymbolicIds ν b = fallbackWithSymbolicIds μ b := by
  cases b with
  | none => rfl
  | some b => exact congrArg some (blockWithSymbolicIds_congr b h)
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

private theorem constructorBranchesWithSymbolicIds_eq_map (ν : SymbolicId → SymbolicId)
    (bs : BC.PartialMap Nat Block) :
    constructorBranchesWithSymbolicIds ν bs = bs.map (blockWithSymbolicIds ν) := by
  cases bs
  rfl

private theorem namespace_image_wellFormed_live
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hi : Env.SimInvariant D Δ Γ [] Ω) (ν : SymbolicId → SymbolicId) :
    ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings,
      p.2.WellFormedV D Δ.toBC ∧ p.2.ValidLifetimes Γ := by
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
      have hσ := toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf)
        (Value.AllValidLifetimes.hctx_iff.mp hl) rfl
      have hnh : ∀ a ∈ v.toBC.lifetimes, a ∉ Ω.hidden := hi.hiddenWf.not_mem_named hmem
      exact ⟨hw.toBC_V.substSymbolicIds ν,
        (allValidLifetimes_substSymbolicIds ν Γ v.toBC).mpr
          (hσ.mono_on fun a ha hlive =>
            ((BC.LftCtx.extend_nil_live Γ Ω.hidden a).1 hlive).resolve_right (hnh a ha))⟩

/- A layout-only mismatch at MATCH entry is absorbed by the branch's existing
   initial BC reorganization, keeping its checked outcomes exactly unchanged. -/
private theorem block_checking_of_layout
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {Ω_r : BC.Env} {b : Block} {Out : Set BC.Outcome}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hl : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbolicIds ν) Ω_r)
    (hwr : ∀ q ∈ Ω_r.bindings, q.2.WellFormedV D Δ.toBC)
    (hb : BC.EvalBlock D Δ.toBC Γ Ω_r b Out) :
    BC.EvalBlock D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) b Out := by
  have hw := namespace_image_wellFormed_live hi ν
  have hpair : BC.Env.Subtype D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) Ω_r ∧
      BC.Env.ValidLifetimes Γ Ω_r := by
    unfold BC.Env.LayoutEquivalent at hl
    rw [BC.Env.Subtype.iff_forall₂]
    suffices h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ ∅ p.2 p'.2)
        (Ω.toBCWithSymbolicIds ν).bindings Ω_r.bindings ∧
        ∀ p ∈ Ω_r.bindings, BC.Ty.ValidLifetimes Γ p.2 from
      ⟨h.1, fun x τ hp => h.2 (x, τ) hp⟩
    generalize (Ω.toBCWithSymbolicIds ν).bindings = ps at *
    generalize Ω_r.bindings = qs at *
    induction hl with
    | nil => exact ⟨.nil, fun p hp => (List.not_mem_nil hp).elim⟩
    | @cons p q ps qs hp hs ih =>
        obtain ⟨hw₀, hv₀⟩ := hw p (List.mem_cons_self ..)
        have hw₁ := hwr q (List.mem_cons_self ..)
        obtain ⟨ht, hv⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun q hq => hwr q (List.mem_cons_of_mem _ hq))
        refine ⟨.cons ⟨hp.1, (hp.2.subtypeV hD Δ.toBC Γ ∅ hw₀ hw₁).1⟩ ht, ?_⟩
        intro p hm
        rcases List.mem_cons.mp hm with he | hm
        · subst p
          exact (hp.2.allValidLifetimes Γ).mp hv₀
        · exact hv p hm
  have hr : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbolicIds ν) Γ Ω_r := .subtype hpair.1 hpair.2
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
      obtain ⟨hinv, ν, hinj, hmem⟩ := h
      exact ⟨hinv, ν, hinj, hsub hmem⟩

set_option maxRecDepth 8000 in
mutual
/-- **LLBC^α statement evaluation simulates BC statement evaluation**, up to a reorganization
    prefix (`StmtSimPrefix`). Private: the public statement is `statement_sim` below, at a statement
    whose simulation needs no prefix. -/
private theorem statement_sim_prefix {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hsymbols : statementSymbolicIds s = ∅) :
    StmtSimPrefix D Δ Γ n Ω s := by
  intro ν hinj hinv Out hbc
  have noPrefix : (∃ out, EvalStmt D Δ Γ Ω n s out ∧ Outcome.Sim D Δ Out out) →
      ∃ (Ω₀ : Env) (out : Outcome), Reorg D Δ Γ Ω Γ Ω₀ ∧
        (StmtNoPrefixAt_m106I D Γ Ω s → Ω₀ = Ω) ∧
        EvalStmt D Δ Γ Ω₀ n s out ∧ Outcome.Sim D Δ Out out :=
    fun ⟨out, he, hs⟩ => ⟨Ω, out, .refl, fun _ => rfl, he, hs⟩
  cases s with
  | assign p rv =>
      apply noPrefix
      exact assign_sim rfl (RvalueFnArgsSymbolFree.of_symbolicIds (by simpa only [statementSymbolicIds] using hsymbols))
        hD ν hinj hinv Out hbc
  | call p f αs τs ops =>
      have hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅ := by
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hsymbols
        exact ((BC.Tys.foldl_symbolicIds_eq_empty τs ∅).mp hsymbols.1).2
      /- The realization pass before a call (round m106I): unless the caller's old landing
         clauses already hold, a leading reorganization to a state with them and the same BC
         view. -/
      by_cases hold : Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω ∧ Env.CallReady D Γ Ω
      · apply noPrefix
        exact Call.call_simulation rfl hτsym hD hbchk hold ν hinj hinv Out hbc
      · obtain ⟨Ω', hr, hinv', hL, hP, hto, -, -, -, -, hN⟩ := hinv.callRealize_m106I
        have himg : Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν := by
          simp only [Env.toBCWithSymbolicIds, hto]
        rw [← himg] at hbc
        obtain ⟨out, he, hs⟩ :=
          Call.call_simulation rfl hτsym hD hbchk ⟨hL, hP, Env.CallReady.ofPass_m407B hinv' hN⟩ ν
            hinj hinv' Out hbc
        exact ⟨Ω', out, hr, fun h => absurd (h.2 (.inl ⟨_, _, _, _, _, rfl⟩)) hold, he, hs⟩
  | callPtr p op ops =>
      /- The realization pass before a call (round m106I), as for `call`. -/
      by_cases hold : Env.LoansLanded D Γ Ω ∧ Env.PromiseLandedInv D Γ Ω ∧ Env.CallReady D Γ Ω
      · apply noPrefix
        exact Call.callPtr_simulation rfl hD hbchk hold ν hinj hinv Out hbc
      · obtain ⟨Ω', hr, hinv', hL, hP, hto, -, -, -, -, hN⟩ := hinv.callRealize_m106I
        have himg : Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν := by
          simp only [Env.toBCWithSymbolicIds, hto]
        rw [← himg] at hbc
        obtain ⟨out, he, hs⟩ :=
          Call.callPtr_simulation rfl hD hbchk ⟨hL, hP, Env.CallReady.ofPass_m407B hinv' hN⟩ ν
            hinj hinv' Out hbc
        exact ⟨Ω', out, hr, fun h => absurd (h.2 (.inr ⟨_, _, _, _, rfl⟩)) hold, he, hs⟩
  | abort =>
      apply noPrefix
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | nop =>
      apply noPrefix
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «return» =>
      apply noPrefix
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «break» m =>
      apply noPrefix
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «continue» m =>
      apply noPrefix
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | free p =>
      apply noPrefix
      cases hbc with
      | free he hacc hdrop hcompat hwr hOut =>
          simp only [statementWithSymbolicIds] at he
          injection he with hp
          subst hp
          subst Out
          have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ := by
            intro b hb P name w hr
            exact hinv.varFrozen b hb hr
          obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
            Call.free_realization_of_namespace hinj hinv hvars hacc hdrop hcompat hwr
          refine ⟨_, heval, hinv', ν, hinj, ?_⟩
          simp only [Set.mem_singleton_iff, himage]
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | switch p branches fallback =>
      apply noPrefix
      have hparts : literalBranchSymbolicIds branches = ∅ ∧ fallbackSymbolicIds fallback = ∅ := by
        simpa only [statementSymbolicIds, Finset.union_eq_empty] using hsymbols
      have hfixed : statementWithSymbolicIds ν (.switch p branches fallback) =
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
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            Call.source_literalPlace hinj hinv hacc
          by_cases hbranch : lv ∈ branches
          · obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hbranch
            have hbsy : blockSymbolicIds b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using Call.literal_branch_symbolicIds hget
            have hbfixed : blockWithSymbolicIds ν b = b := by
              apply Call.checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbeq : branches[lv]'hbranch = b := by
              obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
              exact he
            have hbody := hbodies lv hbranch
            rw [hbeq, ← hbfixed] at hbody
            obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hinv _ hbody
            exact ⟨out, .switchBranch rfl hplace hget heval,
              hresult.mono (houts lv hbranch)⟩
          · cases hfall : fallback with
            | none => exact (hbranch (hcover hfall lv htype)).elim
            | some b =>
                have hbsy : blockSymbolicIds b = ∅ := by
                  simpa only [hfall, fallbackSymbolicIds] using hparts.2
                have hbfixed : blockWithSymbolicIds ν b = b := by
                  apply Call.checking_block_fixed
                  intro a ha
                  rw [hbsy] at ha
                  exact (Finset.notMem_empty a ha).elim
                have hbody := hfbody b hfall
                rw [← hbfixed] at hbody
                obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hinv _ hbody
                exact ⟨out, .switchFallback rfl hplace hbranch heval,
                  hresult.mono (hfout b hfall)⟩
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          -- The expansions chosen by BC only differ from the structural ones in their
          -- layout annotations: `Reorg-Subtype` reaches them from the structural ones.
          have hwΩ : ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings, p.2.WellFormed D Δ.toBC :=
            fun p hp => (Call.actual_source_wellFormed hinv ν p hp).toWF
          have hvΩ := Call.Env.SimInvariant.image_allValid hinv ν
          replace htrue := BC.EvalBlock.reorg_prepend
            (BC.Env.Expand.reorg_expandFn hD hwΩ hvΩ hexp_true) htrue
          replace hfalse := BC.EvalBlock.reorg_prepend
            (BC.Env.Expand.reorg_expandFn hD hwΩ hvΩ hexp_false) hfalse
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            Call.source_symbolicPlace_tagged hinj hinv hacc
          subst hguard
          have hselect : ∃ Out_c,
              BC.EvalBlock D Δ.toBC Γ
                ((Ω.toBCWithSymbolicIds ν).expandFn (ν s_r) c)
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Out_c, hbody, hsub⟩ := hselect
          have hget_c : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
            cases c with
            | true => exact hget_true
            | false => exact hget_false
          have hbsy : blockSymbolicIds (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using Call.literal_branch_symbolicIds hget_c
          have hbfixed : blockWithSymbolicIds ν (if c then b_true else b_false) =
              (if c then b_true else b_false) := by
            apply Call.checking_block_fixed
            intro a ha
            rw [hbsy] at ha
            exact (Finset.notMem_empty a ha).elim
          obtain ⟨hi', himage, -⟩ := symbolic_switch_branch_state hinj hinv hplace
          rw [← himage, ← hbfixed] at hbody
          obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hi' _ hbody
          exact ⟨out, .switchSymbolic rfl hdom hget_true hget_false hrawAccess hplace
            (Env.Expand.expandFn _ _ Ω (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
            heval, hresult.mono hsub⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | matchVariants he | loop he | call he
      | callPtr he => cases he
  | «match» p branches =>
      simp only [statementWithSymbolicIds, constructorBranchesWithSymbolicIds_eq_map] at hbc
      cases hbc with
      | matchCons he hacc hn hgetn hbody hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T c τs υs b Out_b
          have hget := BC.PartialMap.getElem?_eq_some_iff.2 ⟨hn, hgetn⟩
          obtain ⟨b₀, hget₀, hb⟩ := BC.PartialMap.exists_of_getElem?_map hget
          have hplace := Call.source_matchPlace_cons hinj hinv hacc (.refl rfl)
          rw [← hb] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols ν hinj hinv Out_b hbody
          rcases hplace with ⟨cons, αs, τs', vs, π_v, ζ, φ, hplace⟩ | ⟨τs', vs, V, π_v, hplace⟩
          · exact noPrefix ⟨out, Call.evalStmt_match_unhidden rfl hplace hget₀ (.refl rfl) hebody
              (Call.simInvariant_variantsValid hinv), hresult.mono hout⟩
          · exact noPrefix ⟨out, .matchVariants rfl hplace hget₀ (.refl rfl) hebody
              (Call.simInvariant_variantsValid hinv), hresult.mono hout⟩
      | matchAdt he hacc hdecl hbounds hcover hfresh hΓs hnoshared hσs hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d αs γs Γs σs Ωs outs
          have hv : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ := by
            intro b hb P name w hr
            exact hinv.varFrozen b hb hr
          obtain ⟨c, v_m, π_v, hc, hplace, hshape, hbranch⟩ :=
            Call.source_match_folded (constructorBranchSymbolicIds branches) hD hinj hinv hv hacc
              hdecl
          have hcb : c ∈ branches := hcover c hc
          obtain ⟨b₀, hget₀⟩ := (BC.PartialMap.mem_dom_iff (m := branches)).mp hcb
          have hget : (branches.map (blockWithSymbolicIds ν))[c]? = some (blockWithSymbolicIds ν b₀) :=
            BC.PartialMap.getElem?_map_of_getElem? hget₀
          have hcbm : c ∈ branches.map (blockWithSymbolicIds ν) := BC.PartialMap.mem_map.mpr hcb
          have hbeq : (branches.map (blockWithSymbolicIds ν))[c]'hcbm = blockWithSymbolicIds ν b₀ := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          have hwritec := hwrites c hcbm
          rw [hσs c hcbm] at hwritec
          by_cases hexc : T_d.ctorExists c = []
          swap
          · /- A reveal: the place enters no shared loan, so BC reaches it with `mut`; the
               reveal is simulated by `reveal_sim` (a reorganization prefix, then the plain
               unfold), and the branch's BC evaluation is taken from the LLBCα view by its
               leading reorganization (Reorg-Subtype to BC's field types). -/
            have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
            have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
            have hns := hnoshared c hcbm hexc
            obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbolicIds
            have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
              Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
            have haccm := bcEnvAccess_mut_of_noShared hacc hns
            rw [← hinput] at haccm
            have hwrite := hwritec
            rw [← hinput] at hwrite
            have hbodyc := hbodies c hcbm
            rw [hΓs c hcbm, hbeq] at hbodyc
            obtain ⟨i_r, Pi⟩ := π
            obtain ⟨i_l, c', θ₀, υs, ηs', φ', hc', hpl, hm, hu, hbot, hnd, hlenη⟩ :=
              unfold_transfer η hinv haccm hdecl
            obtain ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, -⟩ | ⟨τs', vs, V, rfl⟩ := hshape
            swap
            · exact (Place.adt_variants_absurd hwfΩ.toWellFormed (Place.immut_of_mut hpl)
                hplace).elim
            obtain ⟨heqv, -⟩ := Place.adt_agree hwfΩ.toWellFormed (Place.immut_of_mut hpl) hplace
            injection heqv with _ hcc'
            subst hcc'
            have hfc := hfresh c' hcbm
            obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, hinv₀, hpl₀, hm₀, hu₀, hw₁, hinv₁, hsub, hall,
              -⟩ := reveal_sim hD hinv haccm hdecl hc' hpl hm hu hbot hnd (hlenη ▸ hfc) hwrite
            have hγΓ : ∀ γ ∈ γs c', γ ∉ Γ.lifetimes := by
              intro γ hγ hΓm
              have hm' : γ ∈ (γs c').toFinset ∩ Γ.lifetimes :=
                Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩
              rw [hfc.2.2] at hm'
              exact Finset.notMem_empty γ hm'
            have hγne : γs c' ≠ [] := by
              intro h
              apply hexc
              apply List.eq_nil_of_length_eq_zero
              rw [← hfc.1, h, List.length_nil]
            have hbsymbols : blockSymbolicIds b₀ = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro a ha
              have hm' := Call.constructor_branch_symbolicIds hget₀ ha
              rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm'
              exact Finset.notMem_empty a hm'
            have hsyntax : blockWithSymbolicIds η b₀ = blockWithSymbolicIds ν b₀ :=
              blockWithSymbolicIds_congr b₀ (fun a ha => (Finset.notMem_empty a (hbsymbols ▸ ha)).elim)
            rw [← hsyntax] at hbodyc
            have hbody : BC.EvalBlock D Δ.toBC (Γ.extend (γs c') []) (Ω₁.toBCWithSymbolicIds η)
                (blockWithSymbolicIds η b₀) (outs c' hcbm) := by
              have hr : BC.Reorg D Δ.toBC (Γ.extend (γs c') []) (Ω₁.toBCWithSymbolicIds η)
                  (Γ.extend (γs c') []) (Ωs c' hcbm) :=
                BC.Reorg.single (.subtype rfl hsub hall)
              cases hbodyc with
              | empty he hreorg ho => exact .empty he (hr.trans hreorg) ho
              | seq he hreorg hh ht hx ho => exact .seq he (hr.trans hreorg) hh ht hx ho
            obtain ⟨out, hebody, hresult⟩ :=
              block_sim hD hbchk hbsymbols η η.injective hinv₁ (outs c' hcbm) hbody
            obtain ⟨root, hl₀, -⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
                Read root (BC.PathElems.toLLBCA Pi)
                  (.adt T c' false (some (αs, θ₁)) τs₁ υs₀ (γs c') none φ₀) := by
              cases place_envRead hpl₀ with
              | base hl hrd => exact ⟨_, hl, hrd⟩
            have hw₁' : EnvWrite (Ω₀.rename (renameMap (γs c') (γs c')))
                ⟨i_l, BC.PathElems.toLLBCA Pi⟩
                (.adt T c' true none τs₁ (υs₀.map (Value.rename (renameMap (γs c') (γs c'))))
                  [] none false) Ω₁ := by
              rw [Env.rename_renameMap_self, Values.rename_renameMap_self]
              exact hw₁
            refine ⟨Ω₀, out, hr₀, fun h => (h.1 p branches rfl).elim, ?_,
              hresult.mono (hout c' hcbm)⟩
            exact .match rfl (Place.immut_of_mut hpl₀) hget₀
              (fun _ => ⟨hm₀.noShared hl₀, .emptyDead rfl⟩) (fresh_self hfc.2.1 hγΓ) rfl rfl
              (fun h => absurd h hγne) (fun _ => hw₁') (.refl rfl) hebody
              (Call.simInvariant_variantsValid hinv₁)
          have hγ : γs c = [] := List.eq_nil_of_length_eq_zero (by
            have h := (hfresh c hcbm).1
            rwa [hexc, List.length_nil] at h)
          have hΓc : Γs c = Γ := by
            rw [hΓs c hcbm, hγ]
            exact BC.LftCtx.extend_nil_nil Γ
          have hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds ν) π
              (.cons T c ts (T_d.fieldTypes c αs ts)) (Ωs c hcbm) := by
            have h := hwritec
            rw [hγ, List.map_nil] at h
            rw [← BC.TypeDecl.fieldTypesExists_replicate_none T_d c αs ts 0]
            exact h
          obtain ⟨Ω', η, href, hi', hη, hagree, hlayout, hv', hf', -⟩ :=
            hbranch (Ωs c hcbm) hexc hwrite
          have hsyntax : blockWithSymbolicIds η b₀ = blockWithSymbolicIds ν b₀ :=
            blockWithSymbolicIds_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbolicIds hget₀ hs))
          have hwΩ := fun p hp => (namespace_image_wellFormed_live hinv ν p hp).1
          have hwroot := Call.envAccess_wellFormed hwΩ hacc
          have hwr := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read hacc) hwΩ
            (Call.unfold_cons_compat hdecl hc hwroot)
          have hbodyc := hbodies c hcbm
          rw [hΓc, hbeq] at hbodyc
          have hbody := block_checking_of_layout hD hi' hlayout hwr hbodyc
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hi' (outs c hcbm) hbody
          rcases hshape with ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, hηs⟩ | ⟨τs', vs, V, rfl⟩
          · obtain rfl := hηs hexc
            exact noPrefix ⟨out, Call.evalStmt_match_unhidden rfl hplace hget₀
              (href.toRaw hD hinv) hebody (Call.simInvariant_variantsValid hi'),
              hresult.mono (hout c hcbm)⟩
          · exact noPrefix ⟨out, .matchVariants rfl hplace hget₀ (href.toRaw hD hinv) hebody
              (Call.simInvariant_variantsValid hi'), hresult.mono (hout c hcbm)⟩
      | matchVariants he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d V Ωs outs
          have hv : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ := by
            intro b hb P name w hr
            exact hinv.varFrozen b hb hr
          obtain ⟨c, υs, v_m, π_v, hυ, hplace, hshape, hbranch⟩ :=
            Call.source_match_variants (constructorBranchSymbolicIds branches) hD hinj hinv hv
              hacc hdecl
          have hcbm : c ∈ branches.map (blockWithSymbolicIds ν) := hcover c υs hυ
          have hcb : c ∈ branches := BC.PartialMap.mem_map.mp hcbm
          obtain ⟨b₀, hget₀⟩ := (BC.PartialMap.mem_dom_iff (m := branches)).mp hcb
          have hget : (branches.map (blockWithSymbolicIds ν))[c]? =
              some (blockWithSymbolicIds ν b₀) :=
            BC.PartialMap.getElem?_map_of_getElem? hget₀
          have hbeq : (branches.map (blockWithSymbolicIds ν))[c]'hcbm =
              blockWithSymbolicIds ν b₀ := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          have hwrite := hwrites c hcbm υs hυ
          obtain ⟨Ω', η, href, hi', hη, hagree, hlayout, -⟩ :=
            hbranch (Ωs c hcbm) hwrite
          have hsyntax : blockWithSymbolicIds η b₀ = blockWithSymbolicIds ν b₀ :=
            blockWithSymbolicIds_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbolicIds hget₀ hs))
          have hwΩ := fun p hp => (namespace_image_wellFormed_live hinv ν p hp).1
          have hwroot := Call.envAccess_wellFormed hwΩ hacc
          have hwr := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read hacc) hwΩ
            (Call.cons_variants_compat hdecl hwroot hυ)
          have hbc := hbodies c hcbm υs hυ
          rw [hbeq] at hbc
          have hbody := block_checking_of_layout hD hi' hlayout hwr hbc
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hi' (outs c hcbm) hbody
          rcases hshape with ⟨cons, αs', τs', vs, φ, rfl⟩ | ⟨τs', vs, V', rfl⟩
          · exact noPrefix ⟨out, Call.evalStmt_match_unhidden rfl hplace hget₀
              (href.toRaw hD hinv) hebody (Call.simInvariant_variantsValid hi'),
              hresult.mono (hout c hcbm υs hυ)⟩
          · exact noPrefix ⟨out, .matchVariants rfl hplace hget₀ (href.toRaw hD hinv) hebody
              (Call.simInvariant_variantsValid hi'), hresult.mono (hout c hcbm υs hυ)⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
  | loop b =>
      apply noPrefix
      cases n with
      | zero => exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, trivial⟩
      | succ n' =>
          simp only [statementWithSymbolicIds] at hbc
          cases hbc with
          | loop he hle hsub hvalid hbody hloop hOut =>
              injection he with hb
              subst hb
              subst Out
              have hv : ∀ p ∈ Ω.bindings, ∀ {P name w},
                  Read p.2 P (.var name w) → w.Frozen Γ := by
                intro p hp P name w hr
                exact hinv.varFrozen p hp hr
              obtain ⟨Ω₁, η, hentry, hi₁, hη, hagree, himage, hv₁, hf₁⟩ :=
                source_loop_entry (blockSymbolicIds b) hinv hinj hv hle hsub hvalid
              have hsyntax : blockWithSymbolicIds η b = blockWithSymbolicIds ν b :=
                blockWithSymbolicIds_congr b hagree
              have hbody₀ := hbody
              rw [← himage, ← hsyntax] at hbody
              obtain ⟨out, hebody, hresult⟩ :=
                block_sim (n := n') hD hbchk hsymbols η hη hi₁ _ hbody
              cases hlift : out.lift with
              | some out' =>
                  exact ⟨out', .loopExit rfl rfl hle hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift
                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1),
                    hresult.lift hlift⟩
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Γ' Ω' =>
                      obtain ⟨hi', μ, hμ, hmem⟩ := hresult
                      cases r with
                      | unit => exact ((hloop _ _ _ hmem).1 rfl).elim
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
                                  exact ⟨.outOfFuel, .loopContinue rfl rfl hle hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody
                                    (.loopOutOfFuel rfl rfl rfl)
                                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1), trivial⟩
                              | succ m =>
                                  obtain ⟨hbackCtx, hbackEnv⟩ := (hloop _ _ _ hmem).2 rfl
                                  have hsyntaxμ : blockWithSymbolicIds μ b = blockWithSymbolicIds ν b :=
                                    blockWithSymbolicIds_congr b (fun a ha =>
                                      (Finset.notMem_empty a (hsymbols ▸ ha)).elim)
                                  have hbodyμ := hbody₀
                                  rw [← hsyntaxμ] at hbodyμ
                                  have hloop : BC.EvalStmt D Δ.toBC Γ' (Ω'.toBCWithSymbolicIds μ)
                                      (statementWithSymbolicIds μ (.loop b)) _ :=
                                    .loop rfl hbackCtx hbackEnv hvalid hbodyμ hloop rfl
                                  obtain ⟨Ω₀, next, -, hΩ₀, hnext, hnextResult⟩ :=
                                    statement_sim_prefix (n := m + 1) hD hbchk hsymbols
                                      μ hμ hi' _ hloop
                                  obtain rfl := hΩ₀ ⟨fun _ _ h => (by cases h), fun h => h.elim
                                    (fun ⟨_, _, _, _, _, he⟩ => (nomatch he))
                                    fun ⟨_, _, _, _, he⟩ => (nomatch he)⟩
                                  exact ⟨next, .loopContinue rfl rfl hle hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody hnext
                                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1), hnextResult⟩
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
          | call he | callPtr he =>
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
    (hsymbols : blockSymbolicIds b = ∅) :
    BlockSim D Δ Γ n Ω b := by
  intro ν hinj hinv Out hbc
  cases b with
  | nil =>
      cases hbc with
      | empty hb hreorg hOut =>
          subst Out
          obtain ⟨Ω', ν', hr, hi, hinj', he⟩ :=
            reorganization_steps_simWithSymbolicIds hD hinj hinv hreorg
          refine ⟨_, .empty rfl hr rfl, hi, ν', hinj', ?_⟩
          simp only [Set.mem_singleton_iff, he]
      | seq hb => cases hb
  | cons s tail =>
      have hparts : statementSymbolicIds s = ∅ ∧ blockSymbolicIds tail = ∅ := by
        simpa only [blockSymbolicIds, Finset.union_eq_empty] using hsymbols
      cases hbc with
      | empty hb => cases hb
      | seq hb hreorg hhead htail hexit hOut =>
          injection hb with hs hb'
          subst hs
          subst hb'
          subst Out
          obtain ⟨Ω₁, η, hr, hi₁, hη, himage⟩ :=
            reorganization_steps_simWithSymbolicIds hD hinj hinv hreorg
          have hsyntax : statementWithSymbolicIds η s = statementWithSymbolicIds ν s :=
            statementWithSymbolicIds_congr s (fun a ha =>
              (Finset.notMem_empty a (hparts.1 ▸ ha)).elim)
          rw [← himage, ← hsyntax] at hhead
          obtain ⟨Ω₀, out, hr₀, -, hehead, hresult⟩ :=
            statement_sim_prefix hD hbchk hparts.1 η hη hi₁ _ hhead
          replace hr := hr.trans hr₀
          cases out with
          | outOfFuel =>
              exact ⟨.outOfFuel, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | abort =>
              exact ⟨.abort, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | state r Γ₂ Ω₂ =>
              obtain ⟨hi₂, μ, hμ, hmem⟩ := hresult
              cases r with
              | unit =>
                  have hb := htail _ hmem _ _ rfl
                  have hsyntaxTail : blockWithSymbolicIds μ tail = blockWithSymbolicIds ν tail :=
                    blockWithSymbolicIds_congr tail (fun a ha =>
                      (Finset.notMem_empty a (hparts.2 ▸ ha)).elim)
                  rw [← hsyntaxTail] at hb
                  obtain ⟨out, hetail, hout⟩ := block_sim hD hbchk hparts.2 μ hμ hi₂ _ hb
                  exact ⟨out, .seqContinue rfl hr hehead hetail,
                    hout.mono (fun o ho => Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem, ho⟩⟩)⟩
              | «return» | «break» k | «continue» k =>
                  refine ⟨_, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), hi₂, μ, hμ, ?_⟩
                  refine Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
                  rw [hexit _ hmem (by intros; simp)]
                  exact Set.mem_singleton _
termination_by (n, BC.Statement.blockRank b)
decreasing_by
  all_goals
    remove_invImage_assumptions
    statement_rank_decreasing
end

/-- **LLBC^α statement evaluation simulates BC statement evaluation**, without a reorganization
    prefix, at a statement whose simulation needs none (`StmtNoPrefixAt_m106I`). -/
theorem statement_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env} {s : Statement}
    (hD : D.WellFormed) (hbchk : D.BorrowChecks) (hsymbols : statementSymbolicIds s = ∅)
    (hno : StmtNoPrefixAt_m106I D Γ Ω s) : StmtSim D Δ Γ n Ω s := by
  intro ν hinj hinv Out hbc
  obtain ⟨Ω₀, out, -, hΩ₀, he, hs⟩ := statement_sim_prefix hD hbchk hsymbols ν hinj hinv Out hbc
  obtain rfl := hΩ₀ hno
  exact ⟨out, he, hs⟩

end BorrowCheck.LLBCA

end
