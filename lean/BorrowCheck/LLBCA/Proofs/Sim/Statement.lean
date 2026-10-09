/-
  Forward simulation of LLBCα statements and blocks against BC.
  See doc/Proofs/llbca.typ, Statement evaluation, and doc/BC/13-statements.typ.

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
      p.2.WellFormed D Δ.toBC ∧ p.2.AllValidLifetimes Γ := by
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
      exact ⟨hw.toBC.substSymbols ν,
        (allValidLifetimes_substSymbols ν Γ v.toBC).mpr
          (toBC_allLive (hw.weak hi.core.wellFormedAndLive.declsWf) hl rfl)⟩

/- A layout-only mismatch at MATCH entry is absorbed by the branch's existing
   initial BC reorganization, keeping its checked outcomes exactly unchanged. -/
private theorem block_checking_of_layout
    {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId}
    {Ω_r : BC.Env} {b : Block} {Out : Set BC.Outcome}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hl : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbols ν) Ω_r)
    (hb : BC.EvalBlock D Δ.toBC Γ Ω_r b Out) :
    BC.EvalBlock D Δ.toBC Γ (Ω.toBCWithSymbols ν) b Out := by
  have hw := namespace_image_wellFormed_live hi ν
  have hpair : BC.EnvSubtype D Δ.toBC Γ (Ω.toBCWithSymbols ν) Ω_r ∧
      BC.Env.AllValidLifetimes Γ Ω_r := by
    unfold BC.Env.LayoutEquivalent at hl
    unfold BC.EnvSubtype BC.Env.AllValidLifetimes
    generalize (Ω.toBCWithSymbols ν).bindings = ps at *
    generalize Ω_r.bindings = qs at *
    induction hl with
    | nil => exact ⟨.nil, fun p hp => (List.not_mem_nil hp).elim⟩
    | @cons p q ps qs hp hs ih =>
        obtain ⟨hw₀, hv₀⟩ := hw p (List.mem_cons_self ..)
        have hw₁ := Call.layout_wellFormed hD hp.2 hw₀
        obtain ⟨ht, hv⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
        refine ⟨.cons ⟨hp.1, (hp.2.subtype hD Δ.toBC Γ ∅ hw₀ hw₁).1⟩ ht, ?_⟩
        intro p hm
        rcases List.mem_cons.mp hm with he | hm
        · subst p
          exact (hp.2.allValidLifetimes Γ).mp hv₀
        · exact hv p hm
  have hr : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbols ν) Γ Ω_r :=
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
  | abort => exact hsub h
  | state r Γ' Ω' =>
      obtain ⟨hinv, ν, hinj, hmem⟩ := h
      exact ⟨hinv, ν, hinj, hsub hmem⟩

mutual
/-- **LLBC^α statement evaluation simulates BC statement evaluation.** -/
theorem statement_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hsymbols : statementSymbols s = ∅) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hinv Out hbc
  cases s with
  | assign p rv =>
      exact assign_sim rfl (RvalueFnArgsSymbolFree.of_symbols (by simpa only [statementSymbols] using hsymbols))
        hD ν hinj hinv Out hbc
  | call p f αs τs ops =>
      have hτsym : ∀ τ ∈ τs, τ.symbols = ∅ := by
        simp only [statementSymbols, Finset.union_eq_empty] at hsymbols
        exact ((BC.Values.foldl_symbols_eq_empty τs ∅).mp hsymbols.1).2
      exact Call.call_simulation rfl hτsym hD hbchk ν hinj hinv Out hbc
  | callPtr p op ops =>
      /- BLOCKED (`sorry`, blocker 23 in the function-pointer proof report,
         Round 6): the goal is FALSE with the current rules, a rule change is
         needed (owner decision).

         `Eval-CallPtr-Body-Return` must return to `Γ` through a reorganization
         `(Γ₀, Ω'₆) ⟹ (Γ, Ω'')`. When the stored instantiation contains `∅`
         and the arguments are borrows of incomparable live lifetimes (e.g.
         `f<'a>(x : &'a u32, y : &'a u32)` called through a pointer of visible
         type `fn(&ρ₃ u32, &ρ₄ u32)`, ρ₃ and ρ₄ unrelated), no live lifetime of
         `Γ` can instantiate `∅`, so `Γ₀` must contain a lifetime `γ` that is
         not live in `Γ`. The only reorganization that removes a live lifetime
         is `Reorg-EndLifetimes`, whose premise `Endable(Γ₀.killSet Α, Ω'₆)`
         ranges over the whole environment. Environment endability is not an
         invariant: `Reorg-Subtype` widens `mut_borrow ∅ (&β u32) (&β u32)` to
         `mut_borrow ∅ (&β u32) (&∅ u32)`, which is not endable while `β` is
         live (`Tests/CallPtrEndability.lean`: `widened_not_endable`,
         `no_end_with_widened`, `no_llbca_end_with_widened`); with `β` frozen
         nothing can ever be ended again. In such an environment BC
         `Eval-CallPtr` returns a state while LLBCα has no derivation at
         fuel `n + 1` once the callee returns (it has no `Body-Stop`
         alternative), so `StmtSim` fails.

         Proposed rule changes: (A) end `γ` in `Eval-CallPtr-Body-Return`
         without the whole-environment endability premise (endability only
         for the lifetimes killed by the step, i.e. borrows dying with `γ`);
         (B) make `Value.Endable` check only newly dead lifetimes; (C) require
         `Endable(Γ, Ω)` in BC `Eval-CallPtr`. The rest of the intended proof
         (fresh-below `γ`, BC `Eval-Call` derivation at `Γ₀` reusing
         `Call.call_frozen_induction_step`, argument typing against
         `sig[∅ ↦ γ]`) is unaffected; see the report. -/
      -- TODO(fnptr-step1): blocked, see the BLOCKED note of this declaration.
      sorry
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, Set.mem_singleton _⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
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
              Read b.2 P (.var name w) → w.Frozen Γ := by
            intro b hb P name w hr
            exact Call.var_payload_frozen_of_wf
              (hinv.core.wellFormedAndLive.bindingsWf b hb) hr
          obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
            Call.free_realization_of_namespace hinj hinv hvars hacc hdrop hcompat hwr
          refine ⟨_, heval, hinv', ν, hinj, ?_⟩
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
            obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hinv _ hbody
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
                obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hinv _ hbody
                exact ⟨out, .switchFallback rfl hplace hbranch heval,
                  hresult.mono (hfout b hfall)⟩
      | switchSymbolic he hdom hget_true hget_false hacc htrue hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Out_true Out_false
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            Call.source_symbolicPlace_tagged hinj hinv hacc
          subst hguard
          have hselect : ∃ Out_c,
              BC.EvalBlock D Δ.toBC Γ
                ((Ω.toBCWithSymbols ν).expand (ν s_r) c)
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
          obtain ⟨out, heval, hresult⟩ := block_sim hD hbchk hbsy ν hinj hi' _ hbody
          exact ⟨out, .switchSymbolic rfl hdom hget_true hget_false hrawAccess hplace heval,
            hresult.mono hsub⟩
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
          obtain ⟨cons, αs, τs', vs, π_v, hplace⟩ :=
            Call.source_matchPlace_cons hinj hinv hacc (.refl rfl)
          rw [← hb] at hbody
          have hbsymbols : blockSymbols b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbols hget₀ ha
            rw [show constructorBranchSymbols branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols ν hinj hinv Out_b hbody
          exact ⟨out, .match rfl hplace hget₀ (.refl rfl) hebody, hresult.mono hout⟩
      | matchAdt he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T αs ts T_d Ωs outs
          have hv : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ := by
            intro b hb P name w hr
            exact Call.var_payload_frozen_of_wf
              (hinv.core.wellFormedAndLive.bindingsWf b hb) hr
          obtain ⟨c, cons, αs', τs', vs, π_v, hc, hplace, hbranch⟩ :=
            Call.source_match_folded (constructorBranchSymbols branches) hD hinj hinv hv hacc hdecl
          have hcb : c ∈ branches := hcover c hc
          obtain ⟨b₀, hget₀⟩ := (BC.PartialMap.mem_dom_iff (m := branches)).mp hcb
          have hget : (branches.map (blockWithSymbols ν))[c]? = some (blockWithSymbols ν b₀) :=
            BC.PartialMap.getElem?_map_of_getElem? hget₀
          have hwrite := hwrites c _ hget
          obtain ⟨Ω', η, href, hi', hη, hagree, hlayout, hv', hf'⟩ :=
            hbranch (Ωs c) hwrite
          have hsyntax : blockWithSymbols η b₀ = blockWithSymbols ν b₀ :=
            blockWithSymbols_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbols hget₀ hs))
          have hbody := block_checking_of_layout hD hi' hlayout (hbodies c _ hget)
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbols b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbols hget₀ ha
            rw [show constructorBranchSymbols branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hi' (outs c) hbody
          exact ⟨out, .match rfl hplace hget₀ (href.toRaw hD hinv) hebody,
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
              have hv : ∀ p ∈ Ω.bindings, ∀ {P name w},
                  Read p.2 P (.var name w) → w.Frozen Γ := by
                intro p hp P name w hr
                exact Call.var_payload_frozen_of_wf
                  (hinv.core.wellFormedAndLive.bindingsWf p hp) hr
              obtain ⟨Ω₁, η, hentry, hi₁, hη, hagree, himage, hv₁, hf₁⟩ :=
                source_loop_entry (blockSymbols b) hinv hinj hv hle hsub hvalid
              have hsyntax : blockWithSymbols η b = blockWithSymbols ν b :=
                blockWithSymbols_congr b hagree
              have hbody₀ := hbody
              rw [← himage, ← hsyntax] at hbody
              obtain ⟨out, hebody, hresult⟩ :=
                block_sim (n := n') hD hbchk hsymbols η hη hi₁ _ hbody
              cases hlift : out.lift with
              | some out' =>
                  exact ⟨out', .loopExit rfl rfl hle hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift,
                    hresult.lift hlift⟩
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Γ' Ω' =>
                      obtain ⟨hi', μ, hμ, hmem⟩ := hresult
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
                                  exact ⟨.outOfFuel, .loopContinue rfl rfl hle hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody
                                    (.loopOutOfFuel rfl rfl rfl), trivial⟩
                              | succ m =>
                                  obtain ⟨hbackCtx, hbackEnv⟩ := hback _ hmem _ _ rfl
                                  have hsyntaxμ : blockWithSymbols μ b = blockWithSymbols ν b :=
                                    blockWithSymbols_congr b (fun a ha =>
                                      (Finset.notMem_empty a (hsymbols ▸ ha)).elim)
                                  have hbodyμ := hbody₀
                                  rw [← hsyntaxμ] at hbodyμ
                                  have hloop : BC.EvalStmt D Δ.toBC Γ' (Ω'.toBCWithSymbols μ)
                                      (statementWithSymbols μ (.loop b)) _ :=
                                    .loop rfl hbackCtx hbackEnv hvalid hbodyμ hnot hback rfl
                                  obtain ⟨next, hnext, hnextResult⟩ :=
                                    statement_sim (n := m + 1) hD hbchk hsymbols
                                      μ hμ hi' _ hloop
                                  exact ⟨next, .loopContinue rfl rfl hle hentry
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
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hsymbols : blockSymbols b = ∅) :
    BlockSim D Δ Γ n Ω b := by
  intro ν hinj hinv Out hbc
  cases b with
  | nil =>
      cases hbc with
      | empty hb hreorg hOut =>
          subst Out
          obtain ⟨Ω', ν', hr, hi, hinj', he⟩ :=
            reorganization_steps_simWithSymbols hD hinj hinv hreorg
          refine ⟨_, .empty rfl hr rfl, hi, ν', hinj', ?_⟩
          simp only [Set.mem_singleton_iff, he]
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
          obtain ⟨Ω₁, η, hr, hi₁, hη, himage⟩ :=
            reorganization_steps_simWithSymbols hD hinj hinv hreorg
          have hsyntax : statementWithSymbols η s = statementWithSymbols ν s :=
            statementWithSymbols_congr s (fun a ha =>
              (Finset.notMem_empty a (hparts.1 ▸ ha)).elim)
          rw [← himage, ← hsyntax] at hhead
          obtain ⟨out, hehead, hresult⟩ :=
            statement_sim hD hbchk hparts.1 η hη hi₁ _ hhead
          cases out with
          | outOfFuel =>
              exact ⟨.outOfFuel, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | abort =>
              refine ⟨.abort, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), ?_⟩
              refine ⟨.abort, hresult, ?_⟩
              rw [hexit _ hresult (by intros; simp)]
              exact Set.mem_singleton _
          | state r Γ₂ Ω₂ =>
              obtain ⟨hi₂, μ, hμ, hmem⟩ := hresult
              cases r with
              | unit =>
                  have hb := htail _ hmem _ _ rfl
                  have hsyntaxTail : blockWithSymbols μ tail = blockWithSymbols ν tail :=
                    blockWithSymbols_congr tail (fun a ha =>
                      (Finset.notMem_empty a (hparts.2 ▸ ha)).elim)
                  rw [← hsyntaxTail] at hb
                  obtain ⟨out, hetail, hout⟩ := block_sim hD hbchk hparts.2 μ hμ hi₂ _ hb
                  exact ⟨out, .seqContinue rfl hr hehead hetail,
                    hout.mono (fun o ho => ⟨_, hmem, ho⟩)⟩
              | «return» | «break» k | «continue» k =>
                  refine ⟨_, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), hi₂, μ, hμ, ?_⟩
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
