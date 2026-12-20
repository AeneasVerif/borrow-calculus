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

open scoped Classical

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
    {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {Ω : Env} {ν : SymbolicId → SymbolicId}
    {Ω_r : BC.Env} {b : Block} {Out : Set BC.Outcome}
    (hD : D.WellFormed) (hi : Env.SimInvariant D Δ Γ_l [] Ω)
    (hval_bc : BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν))
    (hl : BC.Env.LayoutEquivalent D (Ω.toBCWithSymbolicIds ν) Ω_r)
    (hwr : ∀ q ∈ Ω_r.bindings, q.2.WellFormedV D Δ.toBC)
    (hb : BC.EvalBlock D Δ.toBC Γ_bc Ω_r b Out) :
    BC.EvalBlock D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) b Out := by
  have hw := fun p hp => (namespace_image_wellFormed_live hi ν p hp).1
  have hpair : BC.Env.Subtype D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) Ω_r ∧
      BC.Env.ValidLifetimes Γ_bc Ω_r := by
    unfold BC.Env.LayoutEquivalent at hl
    rw [BC.Env.Subtype.iff_forall₂]
    suffices h : List.Forall₂ (fun p p' => p.1 = p'.1 ∧ BC.Subtype D Δ.toBC Γ_bc ∅ p.2 p'.2)
        (Ω.toBCWithSymbolicIds ν).bindings Ω_r.bindings ∧
        ∀ p ∈ Ω_r.bindings, BC.Ty.ValidLifetimes Γ_bc p.2 from
      ⟨h.1, fun x τ hp => h.2 (x, τ) hp⟩
    have hv : ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings, BC.Ty.ValidLifetimes Γ_bc p.2 :=
      fun p hp => hval_bc p.1 p.2 hp
    generalize (Ω.toBCWithSymbolicIds ν).bindings = ps at *
    generalize Ω_r.bindings = qs at *
    induction hl with
    | nil => exact ⟨.nil, fun p hp => (List.not_mem_nil hp).elim⟩
    | @cons p q ps qs hp hs ih =>
        have hw₀ := hw p (List.mem_cons_self ..)
        have hv₀ := hv p (List.mem_cons_self ..)
        have hw₁ := hwr q (List.mem_cons_self ..)
        obtain ⟨ht, hv'⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
          (fun p hp => hv p (List.mem_cons_of_mem _ hp))
          (fun q hq => hwr q (List.mem_cons_of_mem _ hq))
        refine ⟨.cons ⟨hp.1, (hp.2.subtypeV hD Δ.toBC Γ_bc ∅ hw₀ hw₁).1⟩ ht, ?_⟩
        intro p hm
        rcases List.mem_cons.mp hm with he | hm
        · subst p
          exact (hp.2.allValidLifetimes Γ_bc).mp hv₀
        · exact hv' p hm
  have hr : BC.Reorg D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) Γ_bc Ω_r := .subtype hpair.1 hpair.2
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
  | state r Γ'_l Ω' =>
      obtain ⟨hinv, Γ'_bc, ν, hcons, hfrz, hiso, hval, hinj, hmem⟩ := h
      exact ⟨hinv, Γ'_bc, ν, hcons, hfrz, hiso, hval, hinj, hsub hmem⟩

private theorem extend_live_constraints_stmt {Γ_bc Γ_l : LftCtx}
    (h : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    {βs : List Lifetime} (hβ : ∀ β ∈ βs, β ∉ Γ_l.live)
    {C_o : List BC.LftOptConstraint}
    (hC : ∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (Γ_bc.extend βs []).live ∧ y ∈ (Γ_bc.extend βs []).live) :
    BC.LftCtx.ConservativeExt (Γ_bc.extend βs C_o) (Γ_l.extend βs C_o) := by
  have h1 : BC.LftCtx.ConservativeExt (Γ_bc.extend βs []) (Γ_l.extend βs []) := h.addLives hβ
  have hlive_nil : ∀ (K : LftCtx) (a : Lifetime), a ∈ (K.extend βs []).live ↔
      a ∈ K.live ∪ βs.toFinset := fun K a => by
    rw [Finset.mem_union, List.mem_toFinset]
    exact BC.LftCtx.extend_nil_live K βs a
  have h_eq : ∀ K : LftCtx, (∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (K.extend βs []).live ∧ y ∈ (K.extend βs []).live) →
      K.extend βs C_o = C_o.foldl (fun Θ c =>
        match c with
        | ⟨some x, some y⟩ =>
            if hx : x ∈ Θ.live then
              if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
            else Θ
        | _ => Θ) (K.extend βs []) := by
    intro K hCK
    let step : LftCtx → BC.LftOptConstraint → LftCtx := fun Θ c =>
      match c with
      | ⟨some x, some y⟩ =>
          if hx : x ∈ Θ.live then
            if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
          else Θ
      | _ => Θ
    have hfl : ∀ (L : List BC.LftOptConstraint) (Θ : LftCtx), (L.foldl step Θ).live = Θ.live := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons c L ih =>
          intro Θ; simp only [List.foldl_cons, ih]; rcases c with ⟨_ | x, _ | y⟩
          · rfl
          · rfl
          · rfl
          · by_cases hx : x ∈ Θ.live
            · by_cases hy : y ∈ Θ.live
              · simp [step, BC.LftCtx.addConstraint, hx, hy]
              · simp [step, hx, hy]
            · simp [step, hx]
    have hff : ∀ (L : List BC.LftOptConstraint) (Θ : LftCtx),
        (L.foldl step Θ).frozen = Θ.frozen := by
      intro L; induction L with
      | nil => intro _; rfl
      | cons c L ih =>
          intro Θ; simp only [List.foldl_cons, ih]; rcases c with ⟨_ | x, _ | y⟩
          · rfl
          · rfl
          · rfl
          · by_cases hx : x ∈ Θ.live
            · by_cases hy : y ∈ Θ.live
              · simp [step, BC.LftCtx.addConstraint, hx, hy]
              · simp [step, hx, hy]
            · simp [step, hx]
    have hfc : ∀ (L : List BC.LftOptConstraint) (Θ : LftCtx),
        (∀ c ∈ L, ∃ x y, c = ⟨some x, some y⟩ ∧ x ∈ Θ.live ∧ y ∈ Θ.live) →
        ∀ d, d ∈ (L.foldl step Θ).constraints ↔
          d ∈ Θ.constraints ∨ ⟨some d.shorter, some d.longer⟩ ∈ L := by
      intro L; induction L with
      | nil => intro _ _ _; simp
      | cons c L ih =>
          intro Θ hCL d
          obtain ⟨x, y, rfl, hx, hy⟩ := hCL c (List.mem_cons_self ..)
          rw [List.foldl_cons]
          have hstep : step Θ ⟨some x, some y⟩ = Θ.addConstraint ⟨x, y⟩ hx hy := by
            simp only [step, dif_pos hx, dif_pos hy]
          rw [hstep, ih (Θ.addConstraint ⟨x, y⟩ hx hy)
            (fun c' hc' => hCL c' (List.mem_cons_of_mem _ hc')) d]
          simp only [BC.LftCtx.addConstraint, Finset.mem_insert, List.mem_cons]
          constructor
          · rintro ((rfl | h) | h)
            · exact .inr (.inl rfl)
            · exact .inl h
            · exact .inr (.inr h)
          · rintro (h | (h | h))
            · exact .inl (.inr h)
            · cases d; simp only [BC.LftOptConstraint.mk.injEq, Option.some.injEq] at h
              exact .inl (.inl (by rw [h.1, h.2]))
            · exact .inr h
    have hno_dead : ∀ γ, γ ∉ (K.live ∪ βs.toFinset).filter fun a =>
        ∃ c ∈ C_o, c.shorter = some a ∧ BC.LftDead (K.extendPre βs C_o) c.longer := by
      intro γ hm
      obtain ⟨-, c, hc, -, hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨_, y, rfl, -, hy⟩ := hCK c hc
      exact BC.LftDead.not_live hd ((hlive_nil K y).mp hy)
    apply BC.LftCtx.ext
    · ext a
      change a ∈ (K.extend βs C_o).live ↔ a ∈ (C_o.foldl step (K.extend βs [])).live
      rw [hfl, hlive_nil, BC.LftCtx.extend_eq_killSet]
      change a ∈ (K.live ∪ βs.toFinset).filter _ ↔ _
      rw [Finset.mem_filter]
      exact ⟨And.left, fun ha => ⟨ha, fun ⟨γ, hγ, _⟩ => hno_dead γ hγ⟩⟩
    · change (K.extend βs C_o).frozen = (C_o.foldl step (K.extend βs [])).frozen
      rw [hff, BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_eq_killSet]
      ext a
      change a ∈ K.frozen.filter _ ↔ _
      rw [Finset.mem_filter]
      exact ⟨And.left, fun ha => ⟨ha, fun ⟨γ, hγ, _⟩ => hno_dead γ hγ⟩⟩
    · ext d
      have hcon_nil : d ∈ (K.extend βs []).constraints ↔ d ∈ K.constraints := by
        rw [BC.LftCtx.extend_eq_killSet]
        simp [BC.LftCtx.kill, BC.LftCtx.extendPre, BC.LftCtx.extendKilled]
      change d ∈ (K.extend βs C_o).constraints ↔ d ∈ (C_o.foldl step (K.extend βs [])).constraints
      rw [hfc C_o _ hCK d, hcon_nil, BC.LftCtx.extend_eq_killSet]
      change d ∈ (K.constraints ∪ _).filter _ ↔ d ∈ K.constraints ∨ _
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h2, -⟩
        · exact .inl h1
        · exact .inr (by
            have hm := List.mem_toFinset.mp h2.1
            obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp hm
            rcases c with ⟨_ | x, _ | y⟩ <;> simp at hce
            cases hce; exact hc)
      · rintro (h | h)
        · exact ⟨.inl h, fun ⟨γ, hγ, _⟩ => hno_dead γ hγ⟩
        · obtain ⟨x, y, heq, hx, hy⟩ := hCK _ h
          simp only [BC.LftOptConstraint.mk.injEq, Option.some.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          refine ⟨.inr ⟨List.mem_toFinset.mpr (List.mem_filterMap.mpr
              ⟨⟨some d.shorter, some d.longer⟩, h, rfl⟩),
            Finset.mem_union.mp ((hlive_nil K d.shorter).mp hx),
            Finset.mem_union.mp ((hlive_nil K d.longer).mp hy)⟩,
            fun ⟨γ, hγ, _⟩ => hno_dead γ hγ⟩
  have hC_l : ∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (Γ_l.extend βs []).live ∧ y ∈ (Γ_l.extend βs []).live := fun c hc => by
    obtain ⟨x, y, rfl, hx, hy⟩ := hC c hc
    exact ⟨x, y, rfl, h1.live_sub hx, h1.live_sub hy⟩
  rw [h_eq Γ_bc hC, h_eq Γ_l hC_l]
  suffices key : ∀ (L : List BC.LftOptConstraint) (Θ_bc Θ_l : LftCtx),
      BC.LftCtx.ConservativeExt Θ_bc Θ_l →
      (∀ c ∈ L, ∃ x y, c = ⟨some x, some y⟩ ∧ x ∈ Θ_bc.live ∧ y ∈ Θ_bc.live) →
      BC.LftCtx.ConservativeExt
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ_bc)
        (L.foldl (fun Θ c =>
          match c with
          | ⟨some x, some y⟩ =>
              if hx : x ∈ Θ.live then
                if hy : y ∈ Θ.live then Θ.addConstraint ⟨x, y⟩ hx hy else Θ
              else Θ
          | _ => Θ) Θ_l) from
    key C_o (Γ_bc.extend βs []) (Γ_l.extend βs []) h1 hC
  intro L
  induction L with
  | nil => intro _ _ hΘ _; exact hΘ
  | cons c L ih =>
      intro Θ_bc Θ_l hΘ hCL
      obtain ⟨x, y, rfl, hx, hy⟩ := hCL c (List.mem_cons_self ..)
      simp only [List.foldl_cons, dif_pos hx, dif_pos hy, dif_pos (hΘ.live_sub hx),
        dif_pos (hΘ.live_sub hy)]
      exact ih (Θ_bc.addConstraint ⟨x, y⟩ hx hy)
        (Θ_l.addConstraint ⟨x, y⟩ (hΘ.live_sub hx) (hΘ.live_sub hy))
        (hΘ.addConstraint hx hy) (fun c' hc' => hCL c' (List.mem_cons_of_mem _ hc'))

private theorem evalRv_fnPtr_same {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ_bc Γ_l : LftCtx} (h : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    {Ω : BC.Env} {f : String} {n : Nat} {αs : List BC.LftVar} {τs : List BC.Ty}
    {βs : List Lifetime} {τ : BC.Ty} {C : List BC.LftVarConstraint} {C_o : List BC.LftOptConstraint}
    {τs' : List BC.Ty} {τ' : BC.Ty} {f_d : BC.FunDecl} {Γ' : LftCtx}
    (hf : D.HasFunDecl f f_d) (hlα : αs.length = f_d.lifetimes.length)
    (hlτ : τs.length = f_d.typeVars.length)
    (hfresh : BC.Fresh n βs (Γ_bc.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Tys.lifetimes τs))
    (hfresh_l : ∀ β ∈ βs, β ∉ Γ_l.lifetimes)
    (hsig : τ = D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) αs) τs)
    (hshape : D.fnSig f βs (BC.LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ')
    (hα_live : ∀ (i : Nat) (hi : i < αs.length),
      BC.LftLiveOpt (Γ_bc.addLives βs) (BC.LftVar.openFree (βs.map some) αs[i]))
    (hCopen : BC.LftVarConstraint.open (βs.map some) 0 C = C_o.map BC.LftOptConstraint.toVar)
    (hΓ' : Γ' = Γ_bc.extend βs C_o)
    (hτ_live : ∀ (j : Nat) (hj : j < τs.length), BC.Ty.LiveLifetimes Γ_bc τs[j])
    (hτ_wf : ∀ (j : Nat) (hj : j < τs.length), τs[j].WellFormed D Δ)
    (hmove : ∀ (j : Nat) (hj : j < τs.length), f_d.varIsMove j = true → τs[j].Moveable D Δ)
    (hcopy : ∀ (j : Nat) (hj : j < τs.length), f_d.varIsCopy j = true → BC.Copyable D Δ τs[j])
    (hforg : ∀ (j : Nat) (hj : j < τs.length), f_d.varIsForget j = true →
      BC.Forgettable D Δ Γ' ∅ false τs[j])
    (hsym : ∀ (j : Nat) (hj : j < τs.length), τs[j].symbolicIds = ∅) :
    BC.EvalRv D Δ Γ_l Ω (.fnPtr f n αs τs) τ Ω := by
  have hfdecl := hD.funDecl hf
  have hβ_l : ∀ x ∈ βs, x ∉ Γ_l.live := fun x hx hl =>
    hfresh_l x hx (BC.LftCtx.live_sub_lifetimes Γ_l x hl)
  have hfresh_rt : BC.Fresh n βs (Γ_l.lifetimes ∪ BC.LftVar.lifetimesOf αs ∪ BC.Tys.lifetimes τs) := by
    refine ⟨hfresh.1, hfresh.2.1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    have hxb := List.mem_toFinset.mp hx1
    rcases Finset.mem_union.mp hx2 with h1 | h2
    · rcases Finset.mem_union.mp h1 with h1a | h1b
      · exact hfresh_l x hxb h1a
      · exact hfresh.not_mem hxb (Finset.mem_union_left _ (Finset.mem_union_right _ h1b))
    · exact hfresh.not_mem hxb (Finset.mem_union_right _ h2)
  have hα_live_l : ∀ (i : Nat) (hi : i < αs.length),
      BC.LftLiveOpt (Γ_l.addLives βs) (BC.LftVar.openFree (βs.map some) αs[i]) := by
    intro i hi
    have hl := hα_live i hi
    cases ho : BC.LftVar.openFree (βs.map some) αs[i] with
    | none => rw [ho] at hl; exact hl.elim
    | some y =>
        rw [ho] at hl
        exact BC.LftLive.addLives_iff.mpr ((BC.LftLive.addLives_iff.mp hl).imp (fun hy => h.live_sub hy) id)
  have hC_o_eq : C_o = BC.LftVarConstraint.openFree (βs.map some) C := by
    have hmap_open := congrArg (List.map BC.LftVarConstraint.toFree) hCopen
    have h2 : (C_o.map BC.LftOptConstraint.toVar).map BC.LftVarConstraint.toFree = C_o := by
      rw [List.map_map]
      have hid : (BC.LftVarConstraint.toFree ∘ BC.LftOptConstraint.toVar) = id := by
        funext ⟨a, b⟩
        cases a <;> cases b <;> rfl
      simpa only [hid] using List.map_id C_o
    exact h2.symm.trans hmap_open.symm
  have hC_live : ∀ c ∈ C_o, ∃ x y, c = ⟨some x, some y⟩ ∧
      x ∈ (Γ_bc.extend βs []).live ∧ y ∈ (Γ_bc.extend βs []).live := by
    have hsh : f_d.sig βs (BC.LftVar.openFreeList (βs.map some) αs) τs = .fnPtr n C τs' τ' :=
      (hf.fnSig_eq _ _ _).symm.trans hshape
    rw [BC.FunDecl.sig_eq] at hsh
    injection hsh with _ hCeq
    intro c hc
    have hc' : c ∈ f_d.instConstraintsOld (BC.LftVar.openFreeList (βs.map some) αs) := by
      rw [hC_o_eq, ← hCeq, BC.LftOptConstraint.openFree_closeBody] at hc
      exact hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
    have hmem_arg : ∀ a ∈ f_d.lifetimes,
        ∃ x, f_d.binders.lftArg (BC.LftVar.openFreeList (βs.map some) αs) a = some x ∧
          x ∈ (Γ_bc.extend βs []).live := by
      intro a ha
      have hmem := BC.TypeDecl.lftArg_mem (T_d := f_d.binders)
        (αs := BC.LftVar.openFreeList (βs.map some) αs)
        (by simpa [BC.TypeDecl.boundLifetimes, BC.FunDecl.binders] using ha)
        (by simp [BC.FunDecl.binders, BC.LftVar.openFreeList, hlα])
      obtain ⟨α, hαm, hαeq⟩ := List.mem_map.mp hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hαm
      have hli := hα_live i hi
      cases ho : BC.LftVar.openFree (βs.map some) αs[i] with
      | none => rw [ho] at hli; exact hli.elim
      | some x =>
          rw [ho] at hli
          refine ⟨x, by rw [← hαeq, ho], (BC.LftCtx.extend_nil_live Γ_bc βs x).mpr ?_⟩
          exact BC.LftLive.addLives_iff.mp hli
    obtain ⟨x, hx, hxl⟩ := hmem_arg c₀.shorter (hfdecl.validLftCtx c₀ hc₀).1
    obtain ⟨y, hy, hyl⟩ := hmem_arg c₀.longer (hfdecl.validLftCtx c₀ hc₀).2
    exact ⟨x, y, by rw [hx, hy], hxl, hyl⟩
  have hcons_ext : BC.LftCtx.ConservativeExt (Γ_bc.extend βs C_o) (Γ_l.extend βs C_o) :=
    extend_live_constraints_stmt h hβ_l hC_live
  refine .fnPtr rfl hf hlα hlτ hfresh_rt hsig hshape hα_live_l hCopen rfl
    (fun j hj => BC.Ty.allLifetimes_mono (fun α hα => by
      cases α with
      | none => exact hα
      | some v =>
          cases v with
          | free a => exact h.live_sub hα
          | bound _ => exact hα) τs[j] (hτ_live j hj)) hτ_wf hmove hcopy ?_ hsym
  intro j hj hfg
  have hτj_live : ∀ a ∈ τs[j].lifetimes, a ∈ (Γ_bc.extend βs C_o).live := by
    intro a ha
    have ha_bc : a ∈ Γ_bc.live := BC.Ty.lifetimes_allLive (hτ_live j hj).allValid a ha
    rw [BC.LftCtx.extend_eq_killSet]
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha_bc, ?_⟩
    rintro ⟨γ, hγ, -⟩
    obtain ⟨-, c, hc, -, hd⟩ := Finset.mem_filter.mp hγ
    obtain ⟨_, y, rfl, -, hy⟩ := hC_live c hc
    exact BC.LftDead.not_live hd (by
      change y ∈ Γ_bc.live ∪ βs.toFinset
      rw [Finset.mem_union, List.mem_toFinset]
      exact (BC.LftCtx.extend_nil_live Γ_bc βs y).mp hy)
  exact hcons_ext.forgettable_forward hD (hτ_wf j hj).toL (hτ_wf j hj).closed (hΓ' ▸ hforg j hj hfg)
    (fun z hz hm => (Finset.mem_sdiff.mp hz).2 (hτj_live z hm))
    (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)

private theorem lftCtx_substLifetimes_eq_self_stmt {Γ : LftCtx} (f : Lifetime → Lifetime)
    (hfix : ∀ a ∈ Γ.lifetimes, f a = a) : Γ.substLifetimes f = Γ := by
  have hlive : ∀ a ∈ Γ.live, f a = a := fun a ha => hfix a (BC.LftCtx.live_sub_lifetimes Γ a ha)
  apply BC.LftCtx.ext
  · change Γ.live.image f = Γ.live
    rw [Finset.image_congr hlive, Finset.image_id']
  · change Γ.frozen.image f = Γ.frozen
    rw [Finset.image_congr (fun a ha => hlive a (Γ.frozenLive ha)), Finset.image_id']
  · change Γ.constraints.image (BC.LftConstraint.substLifetimes f) = Γ.constraints
    rw [Finset.image_congr (g := id) (fun c hc => by
      cases c with
      | mk s l =>
          have hcm : (⟨s, l⟩ : BC.LftConstraint) ∈ Γ.constraints := Finset.mem_coe.mp hc
          simp only [BC.LftConstraint.substLifetimes, id]
          rw [hlive s (Γ.liveValid _ hcm).1, hlive l (Γ.liveValid _ hcm).2]),
      Finset.image_id]

private theorem evalBlock_prepend_reorg {Δ : TyVarCtx} {Γ₁ Γ₂ : LftCtx} {Ω₁ Ω₂ : Env}
    {n : Nat} {b : Block} {out : Outcome}
    (hr : Reorg D Δ Γ₁ Ω₁ Γ₂ Ω₂) (hb : EvalBlock D Δ Γ₂ Ω₂ n b out) :
    EvalBlock D Δ Γ₁ Ω₁ n b out := by
  cases hb with
  | empty h1 hr' h2 => exact .empty h1 (hr.trans hr') h2
  | seqContinue h1 hr' h2 h3 => exact .seqContinue h1 (hr.trans hr') h2 h3
  | seqExit h1 hr' h2 h3 => exact .seqExit h1 (hr.trans hr') h2 h3

private theorem envLayout_validLifetimes_stmt {D : BC.DeclCtx} {Γ : LftCtx} {Ω₁ Ω₂ : BC.Env}
    (hle : BC.Env.LayoutEquivalent D Ω₁ Ω₂) (hv : BC.Env.ValidLifetimes Γ Ω₁) :
    BC.Env.ValidLifetimes Γ Ω₂ := by
  intro x τ hm
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hm
  obtain ⟨hlen, hrel⟩ := List.forall₂_iff_get.mp hle
  have hrel_i := hrel i (hlen ▸ hi) hi
  simp only [List.get_eq_getElem, hget] at hrel_i
  exact (hrel_i.2.allValidLifetimes Γ).mp (hv _ _ (List.getElem_mem (hlen ▸ hi)))

private theorem bcEnvSubtype_forward_stmt {Δ : BC.TyVarCtx} {Γ_bc Γ_l : LftCtx}
    {Ω Ω' : BC.Env} (hD : D.WellFormed) (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed)
    (hsub : BC.Env.Subtype D Δ Γ_bc Ω Ω')
    (hval : BC.Env.ValidLifetimes Γ_bc Ω) (hval' : BC.Env.ValidLifetimes Γ_bc Ω') :
    BC.Env.Subtype D Δ Γ_l Ω Ω' := by
  rw [BC.Env.Subtype.iff_forall₂] at hsub ⊢
  rw [List.forall₂_iff_get] at hsub ⊢
  obtain ⟨hlen, hget⟩ := hsub
  refine ⟨hlen, fun i hi₁ hi₂ => ?_⟩
  obtain ⟨hname, hty⟩ := hget i hi₁ hi₂
  have hm₁ : Ω.bindings[i] ∈ Ω.bindings := List.getElem_mem hi₁
  have hm₂ : Ω'.bindings[i] ∈ Ω'.bindings := List.getElem_mem hi₂
  have hw₀ := hw _ hm₁
  have hw₁L : Ω'.bindings[i].2.WellFormedL D Δ := (hty.wellFormedL_iff hD hw₀.2).mp hw₀.1
  have hw₁C : Ω'.bindings[i].2.Closed := (hty.closed_iff hD).mp hw₀.2
  refine ⟨hname, hcons.subtype_forward hD hw₀.1 hw₀.2 hw₁L hw₁C hty
    (fun z hz hzm => (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval _ _ hm₁) z hzm))
    (fun z hz hzm => (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval' _ _ hm₂) z hzm))
    (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)⟩

private theorem outer_validBC_of_frozen_eq_stmt {Δ : TyVarCtx}
    {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (hfrz : Γ_l.frozen = Γ_bc.frozen) (hi : Env.SimInvariant D Δ Γ_l [] Ω) :
    ∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
      ∀ a ∈ v.toBC.lifetimes, a ∈ Γ_bc.live := by
  intro x v hm a ha
  have hof := hi.core.outerFrozen x v (by simpa only [Env.consAnonList_nil] using hm)
    (Finset.mem_union_left _ ha)
  rw [Env.hctx_frozen] at hof
  rcases Finset.mem_union.mp hof with h1 | h2
  · exact Γ_bc.frozenLive (hfrz ▸ h1)
  · exfalso
    have hnh : a ∉ Ω.hidden :=
      hi.hiddenWf.not_mem_named (by simpa only [Env.consAnonList_nil] using
        Env.mem_bindings_of_mem_outFrames hm) a ha
    exact hnh (List.mem_toFinset.mp (Env.reach_subset_hidden Ω _ h2))

set_option maxRecDepth 8000 in
mutual
/-- **LLBC^α statement evaluation simulates BC statement evaluation**, up to a reorganization
    prefix (`StmtSimPrefix`, with `.assign p (.fnPtr ...)` allowed a prefix when `Γ_l ≠ Γ_bc`). -/
private theorem statement_sim_prefix {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hsymbols : statementSymbolicIds s = ∅) :
    ∀ ν : SymbolicId → SymbolicId,
      Function.Injective ν →
      BC.LftCtx.ConservativeExt Γ_bc Γ_l →
      Γ_l.frozen = Γ_bc.frozen →
      Env.UpIsolated Γ_bc Γ_l Ω →
      BC.Env.ValidLifetimes Γ_bc (Ω.toBCWithSymbolicIds ν) →
      Env.SimInvariant D Δ Γ_l [] Ω →
      ∀ Out : Set BC.Outcome,
        BC.EvalStmt D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν) (statementWithSymbolicIds ν s) Out →
        ∃ (Γ_l₀ : LftCtx) (Ω₀ : Env) (out : Outcome), Reorg D Δ Γ_l Ω Γ_l₀ Ω₀ ∧
          (StmtNoPrefixAt_m106I D Γ_l Ω s ∧
            (Γ_l = Γ_bc ∨ ∀ p f k αs τs, s ≠ .assign p (.fnPtr f k αs τs)) →
              Γ_l₀ = Γ_l ∧ Ω₀ = Ω) ∧
          EvalStmt D Δ Γ_l₀ Ω₀ n s out ∧ Outcome.Sim D Δ Out out := by
  intro ν hinj hcons hfrz hiso hval_bc hinv Out hbc
  have noPrefix : (∃ out, EvalStmt D Δ Γ_l Ω n s out ∧ Outcome.Sim D Δ Out out) →
      ∃ (Γ_l₀ : LftCtx) (Ω₀ : Env) (out : Outcome), Reorg D Δ Γ_l Ω Γ_l₀ Ω₀ ∧
        (StmtNoPrefixAt_m106I D Γ_l Ω s ∧
          (Γ_l = Γ_bc ∨ ∀ p f k αs τs, s ≠ .assign p (.fnPtr f k αs τs)) →
            Γ_l₀ = Γ_l ∧ Ω₀ = Ω) ∧
        EvalStmt D Δ Γ_l₀ Ω₀ n s out ∧ Outcome.Sim D Δ Out out :=
    fun ⟨out, he, hs⟩ => ⟨Γ_l, Ω, out, .refl, fun _ => ⟨rfl, rfl⟩, he, hs⟩
  have hΩ_av : ∀ z ∈ Γ_l.live \ Γ_bc.live, z ∉ (Ω.toBCWithSymbolicIds ν).lifetimes := by
    intro z hz hm
    obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
    exact (Finset.mem_sdiff.mp hz).2
      (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval_bc x τ' hmem) z hzτ)
  cases s with
  | assign p rv =>
      have hrvsym : RvalueFnArgsSymbolFree rv :=
        RvalueFnArgsSymbolFree.of_symbolicIds (by simpa only [statementSymbolicIds] using hsymbols)
      by_cases hfn : ∃ f k αs τs, rv = .fnPtr f k αs τs
      · obtain ⟨f, k, αs, τs, rfl⟩ := hfn
        have hs_bc : statementWithSymbolicIds ν (.assign p (.fnPtr f k αs τs)) =
            .assign p (.fnPtr f k αs τs) := by
          simp only [statementWithSymbolicIds, Call.rvalueWithSymbolicIds_eq_self]
        cases hbc with
        | assign hseq hrv_bc hacc_bc hdrop_bc hcompat_bc hwr_bc hOut =>
            have hpr := hs_bc.symm.trans hseq
            injection hpr with hp0 hrv0
            subst hp0
            rw [← hrv0] at hrv_bc
            subst hOut
            cases hrv_bc with
            | fnPtr hrv' hfd hlα hlτ hfresh hsig hshape hα_live hCopen hΓ' hτ_live hτ_wf
                hmove hcopy hforg hsym_fn =>
                rename_i Γ_fn f₀ f_d n₀ αs₀ τs₀ βs C C_o τs' τ'
                injection hrv' with hf1 hk1 hα1 hτ1
                subst hf1 hk1 hα1 hτ1
                have hrv_orig : BC.EvalRv D Δ.toBC Γ_bc (Ω.toBCWithSymbolicIds ν)
                    (.fnPtr f k αs τs) _ (Ω.toBCWithSymbolicIds ν) :=
                  .fnPtr rfl hfd hlα hlτ hfresh hsig hshape hα_live hCopen hΓ' hτ_live hτ_wf
                    hmove hcopy hforg hsym_fn
                by_cases hfr_l : ∀ β ∈ βs, β ∉ Γ_l.lifetimes
                · apply noPrefix
                  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω.symbolicIds
                  have hinput : Ω.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
                    Ω.toBCWithSymbolicIds_congr_of_symbolicIds hη
                  have hrv_bc_η := hinput.symm ▸ hrv_orig
                  have hrv_l_η := evalRv_fnPtr_same (Ω := Ω.toBCWithSymbolicIds η) hD hcons hfd hlα
                    hlτ hfresh hfr_l hsig hshape hα_live hCopen hΓ' hτ_live hτ_wf hmove hcopy hforg
                    hsym_fn
                  exact assign_sim_step_decoupled η rfl hrvsym hD hcons hfrz hiso
                    (hinput.symm ▸ hval_bc) hinv hrv_bc_η hrv_l_η
                    (hinput.symm ▸ hacc_bc) hdrop_bc hcompat_bc (hinput.symm ▸ hwr_bc)
                · have hβ_not_bc : ∀ β ∈ βs.toFinset, β ∉ Γ_bc.live := fun β hβ hl =>
                    hfresh.not_mem (List.mem_toFinset.mp hβ)
                      (Finset.mem_union_left _ (Finset.mem_union_left _
                        (BC.LftCtx.live_sub_lifetimes Γ_bc β hl)))
                  have hval_toBC : BC.Env.ValidLifetimes Γ_bc Ω.toBC := by
                    intro x τ hm
                    have hmem_ν : (x, τ.substSymbolicIds ν) ∈ (Ω.toBCWithSymbolicIds ν).bindings := by
                      simp only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds, List.mem_map]
                      exact ⟨(x, τ), hm, rfl⟩
                    exact (allValidLifetimes_substSymbolicIds ν Γ_bc τ).mp (hval_bc x _ hmem_ν)
                  obtain ⟨Γ'_l, Ω', hr_ren, hinv', hto', hcons', hfrz', hiso', hβ_not_l', -⟩ :=
                    reorganization_renameElimAway_sim βs.toFinset hβ_not_bc hcons hfrz hiso
                      hval_toBC hinv
                  have hto'_ν : Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν := by
                    simp only [Env.toBCWithSymbolicIds, hto']
                  obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω'.symbolicIds
                  have hinput : Ω'.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
                    (Ω'.toBCWithSymbolicIds_congr_of_symbolicIds hη).trans hto'_ν
                  have hrv_bc_η := hinput.symm ▸ hrv_orig
                  have hrv_l_η := evalRv_fnPtr_same (Ω := Ω'.toBCWithSymbolicIds η) hD hcons' hfd
                    hlα hlτ hfresh (fun β hβ => hβ_not_l' β (List.mem_toFinset.mpr hβ)) hsig hshape
                    hα_live hCopen hΓ' hτ_live hτ_wf hmove hcopy hforg hsym_fn
                  obtain ⟨out, he, hsim⟩ := assign_sim_step_decoupled η rfl hrvsym hD hcons'
                    hfrz' hiso' (hinput.symm ▸ hval_bc) hinv' hrv_bc_η hrv_l_η
                    (hinput.symm ▸ hacc_bc) hdrop_bc hcompat_bc (hinput.symm ▸ hwr_bc)
                  refine ⟨Γ'_l, Ω', out, hr_ren, fun ⟨_, hdisj⟩ => ?_, he, hsim⟩
                  exfalso
                  rcases hdisj with rfl | hne
                  · exact hfr_l fun β hβ hl =>
                      hfresh.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
                  · exact hne p f k αs τs rfl
            | op hrv' | mutBorrow hrv' | shrBorrowFresh hrv' | shrBorrowBorrow hrv'
            | shrBorrowLoan hrv' | resBorrow hrv' | boolNot hrv' | binOpArith hrv'
            | binOpCmp hrv' | binOpBoolCmp hrv' | intNot hrv' | intNeg hrv' | binOpBit hrv'
            | binOpBoolBit hrv' | binOpShift hrv' | intCast hrv' | boolCast hrv' | new hrv' =>
                cases hrv'
        | abort hs' | nop hs' | «return» hs' | «break» hs' | «continue» hs' | free hs'
        | switch hs' | switchSymbolic hs' | matchCons hs' | matchAdt hs' | matchVariants hs'
        | loop hs' | call hs' | callPtr hs' => exact absurd (hs_bc.symm.trans hs') (by simp)
      · apply noPrefix
        push Not at hfn
        exact assign_sim_nonFnPtr rfl hrvsym hD hfn ν hinj hcons hfrz hiso hval_bc hinv Out hbc
  | call p f αs τs ops =>
      have hτsym : ∀ τ ∈ τs, τ.symbolicIds = ∅ := by
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hsymbols
        exact ((BC.Tys.foldl_symbolicIds_eq_empty τs ∅).mp hsymbols.1).2
      by_cases hold : Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧
          Env.CallReady D Γ_l Ω ∧ Env.RbCallReady Ω
      · apply noPrefix
        exact Call.call_simulation rfl hτsym hD hbchk hold ν hinj hcons hfrz hiso hval_bc hinv Out hbc
      · obtain ⟨Ω', hr, hinv', hL, hP, hto, hhid, hanc, -, -, hN, hup', hR⟩ :=
          hinv.callRealize_m106I
        have himg : Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν := by
          simp only [Env.toBCWithSymbolicIds, hto]
        rw [← himg] at hbc hval_bc
        have hiso' : Env.UpIsolated Γ_bc Γ_l Ω' :=
          hiso.of_anchors_hidden hup' (fun _ h => hhid ▸ h) (fun _ h => hanc ▸ h)
        obtain ⟨out, he, hs⟩ :=
          Call.call_simulation rfl hτsym hD hbchk
            ⟨hL, hP, Env.CallReady.ofPass_m407B hinv' hN, hR⟩ ν hinj hcons hfrz hiso' hval_bc
            hinv' Out hbc
        exact ⟨Γ_l, Ω', out, hr, fun h => absurd (h.1.2 (.inl ⟨_, _, _, _, _, rfl⟩)) hold, he, hs⟩
  | callPtr p op αs ops =>
      by_cases hold : Env.LoansLanded D Γ_l Ω ∧ Env.PromiseLandedInv D Γ_l Ω ∧
          Env.CallReady D Γ_l Ω ∧ Env.RbCallReady Ω
      · apply noPrefix
        exact Call.callPtr_simulation rfl hD hbchk hold ν hinj hcons hfrz hiso hval_bc hinv Out hbc
      · obtain ⟨Ω', hr, hinv', hL, hP, hto, hhid, hanc, -, -, hN, hup', hR⟩ :=
          hinv.callRealize_m106I
        have himg : Ω'.toBCWithSymbolicIds ν = Ω.toBCWithSymbolicIds ν := by
          simp only [Env.toBCWithSymbolicIds, hto]
        rw [← himg] at hbc hval_bc
        have hiso' : Env.UpIsolated Γ_bc Γ_l Ω' :=
          hiso.of_anchors_hidden hup' (fun _ h => hhid ▸ h) (fun _ h => hanc ▸ h)
        obtain ⟨out, he, hs⟩ :=
          Call.callPtr_simulation rfl hD hbchk
            ⟨hL, hP, Env.CallReady.ofPass_m407B hinv' hN, hR⟩ ν hinj hcons hfrz hiso' hval_bc
            hinv' Out hbc
        exact ⟨Γ_l, Ω', out, hr, fun h => absurd (h.1.2 (.inr ⟨_, _, _, _, rfl⟩)) hold, he, hs⟩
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
          exact ⟨_, .nop rfl rfl, hinv, Γ_bc, ν, hcons, hfrz, hiso, hval_bc, hinj,
            Set.mem_singleton _⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «return» =>
      apply noPrefix
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hinv, Γ_bc, ν, hcons, hfrz, hiso, hval_bc, hinj,
            Set.mem_singleton _⟩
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
          exact ⟨_, .break rfl rfl, hinv, Γ_bc, ν, hcons, hfrz, hiso, hval_bc, hinj,
            Set.mem_singleton _⟩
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
          exact ⟨_, .continue rfl rfl, hinv, Γ_bc, ν, hcons, hfrz, hiso, hval_bc, hinj,
            Set.mem_singleton _⟩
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
              Read b.2 P (.var name w) → w.Frozen Γ_l := by
            intro b hb P name w hr
            exact hinv.varFrozen b hb hr
          obtain ⟨hacc_l, hbox_sub⟩ := hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)
          have hw_box := BC.Ty.WellFormedV.box_iff.mp
            (Call.envAccess_wellFormed (Call.actual_source_wellFormed hinv ν) hacc_l)
          have hdrop_l : BC.Forgettable D Δ.toBC Γ_l ∅ false _ :=
            hcons.forgettable_forward hD hw_box.2 hw_box.1 hdrop
              (fun z hz hm => hΩ_av z hz (hbox_sub (by simpa [BC.Ty.lifetimes] using hm)))
              (fun _ _ hm => by simp [BC.LftSet.lifetimes] at hm)
          obtain ⟨Ω', heval, hinv', himage, -, -⟩ :=
            Call.free_realization_of_namespace hinj hinv hvars hacc_l hdrop_l hcompat hwr
          have hup_free : Ω'.upConstraints = Ω.upConstraints := by
            cases heval with
            | free _ _ _ _ _ hw_e hE' ho =>
                injection ho with _ _ hE2
                subst hE2; subst hE'
                cases hw_e with
                | base _ _ hΩw =>
                    subst hΩw
                    rfl
            | assign h | assignAbort h | abort h | nop h | «return» h | «break» h | «continue» h
            | switchBranch h | switchFallback h | switchSymbolic h | «match» h | matchVariants h
            | loopOutOfFuel h | loopContinue h | loopExit h | callOutOfFuel h | callBodyReturn h
            | callBodyStop h | callPtrOutOfFuel h | callPtrBodyReturn h | callPtrBodyStop h =>
                cases h
          have hhid_free : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden := fun a ha => by
            rw [Env.hidden_eq_folds] at ha ⊢
            obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
            exact List.mem_flatMap.mpr ⟨f, (Call.EvalStmt.free_folds heval f).mp hf, haf⟩
          have hanc_free : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors := fun q hq =>
            (Env.anchors_iff_of_folds_m262B (Call.EvalStmt.free_folds heval) q).mp hq
          have hiso' : Env.UpIsolated Γ_bc Γ_l Ω' :=
            hiso.of_anchors_hidden hup_free hhid_free hanc_free
          have hval' : BC.Env.ValidLifetimes Γ_bc (Ω'.toBCWithSymbolicIds ν) := by
            rw [himage]
            exact hwr.allValid hval_bc (by simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes])
          refine ⟨_, heval, hinv', Γ_bc, ν, hcons, hfrz, hiso', hval', hinj, ?_⟩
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
          have hacc_l := (hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            Call.source_literalPlace hinj hinv hacc_l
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
            obtain ⟨out, heval, hresult⟩ :=
              block_sim hD hbchk hbsy ν hinj hcons hfrz hiso hval_bc hinv _ hbody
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
                obtain ⟨out, heval, hresult⟩ :=
                  block_sim hD hbchk hbsy ν hinj hcons hfrz hiso hval_bc hinv _ hbody
                exact ⟨out, .switchFallback rfl hplace hbranch heval,
                  hresult.mono (hfout b hfall)⟩
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          have hwΩ : ∀ p ∈ (Ω.toBCWithSymbolicIds ν).bindings, p.2.WellFormed D Δ.toBC :=
            fun p hp => (Call.actual_source_wellFormed hinv ν p hp).toWF
          replace htrue := BC.EvalBlock.reorg_prepend
            (BC.Env.Expand.reorg_expandFn hD hwΩ hval_bc hexp_true) htrue
          replace hfalse := BC.EvalBlock.reorg_prepend
            (BC.Env.Expand.reorg_expandFn hD hwΩ hval_bc hexp_false) hfalse
          have hacc_l := (hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            Call.source_symbolicPlace_tagged hinj hinv hacc_l
          subst hguard
          have hselect : ∃ Out_c,
              BC.EvalBlock D Δ.toBC Γ_bc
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
          have hval_exp : BC.Env.ValidLifetimes Γ_bc ((Ω.expandFn s_r c).toBCWithSymbolicIds ν) := by
            rw [himage]
            intro x τ hm
            obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqe
            exact BC.Ty.ValidLifetimes.expandFn (ν s_r) c q.2 (hval_bc q.1 q.2 hq)
          have hexp_l : Env.Expand s_r c Ω (Ω.expandFn s_r c) :=
            Env.Expand.expandFn _ _ Ω (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD)
          have hiso_exp : Env.UpIsolated Γ_bc Γ_l (Ω.expandFn s_r c) := hiso.expand hexp_l
          rw [← himage, ← hbfixed] at hbody
          obtain ⟨out, heval, hresult⟩ :=
            block_sim hD hbchk hbsy ν hinj hcons hfrz hiso_exp hval_exp hi' _ hbody
          exact ⟨out, .switchSymbolic rfl hdom hget_true hget_false hrawAccess hplace hexp_l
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
          have hacc_l := (hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)).1
          have hplace := Call.source_matchPlace_cons hinj hinv hacc_l (.refl rfl)
          rw [← hb] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols ν hinj hcons hfrz hiso hval_bc hinv Out_b hbody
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
          classical
          let X_all : Finset Lifetime :=
            (Finset.range T_d.constructors.length).biUnion fun k =>
              if hk : k ∈ branches.map (blockWithSymbolicIds ν) then (γs k).toFinset else ∅
          have hX_bc : ∀ x ∈ X_all, x ∉ Γ_bc.live := by
            intro x hx hl
            obtain ⟨k, hk_r, hxk⟩ := Finset.mem_biUnion.mp hx
            have hk_lt : k < T_d.constructors.length := Finset.mem_range.mp hk_r
            have hk_m : k ∈ branches.map (blockWithSymbolicIds ν) := hcover k hk_lt
            simp only [hk_m, ↓reduceDIte] at hxk
            have hm' : x ∈ (γs k).toFinset ∩ Γ_bc.lifetimes :=
              Finset.mem_inter.mpr ⟨hxk, Finset.mem_union_left _ hl⟩
            rw [(hfresh k hk_m).2.2] at hm'
            exact Finset.notMem_empty x hm'
          have hval_toBC : BC.Env.ValidLifetimes Γ_bc Ω.toBC := fun x τ hm =>
            (allValidLifetimes_substSymbolicIds ν Γ_bc τ).mp
              (hval_bc x _ (List.mem_map.mpr ⟨(x, τ), hm, rfl⟩))
          obtain ⟨Γ'_l, Ω_ren, hr_ren, hi_ren, hto_ren, hcons_ren, hfrz_ren, hiso_ren,
            hγ_not_l, -⟩ :=
            reorganization_renameElimAway_sim X_all hX_bc hcons hfrz hiso hval_toBC hinv
          have hto_ren_ν : ∀ μ : SymbolicId → SymbolicId,
              Ω_ren.toBCWithSymbolicIds μ = Ω.toBCWithSymbolicIds μ := fun μ => by
            simp only [Env.toBCWithSymbolicIds, hto_ren]
          have hval_ren : BC.Env.ValidLifetimes Γ_bc (Ω_ren.toBCWithSymbolicIds ν) := by
            rw [hto_ren_ν]; exact hval_bc
          have hΩ_ren_av : ∀ z ∈ Γ'_l.live \ Γ_bc.live,
              z ∉ (Ω_ren.toBCWithSymbolicIds ν).lifetimes := by
            intro z hz hm
            obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
            exact (Finset.mem_sdiff.mp hz).2
              (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval_ren x τ' hmem) z hzτ)
          have hacc_l := (hcons_ren.placeProj_env_forward (hto_ren_ν ν ▸ hacc) hΩ_ren_av
            (fun _ hc => by cases hc)).1
          have hv : ∀ b ∈ Ω_ren.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ'_l := fun b hb P name w hr =>
            hi_ren.varFrozen b hb hr
          obtain ⟨c, v_m, π_v, hc, hplace, hshape, hbranch⟩ :=
            Call.source_match_folded (constructorBranchSymbolicIds branches) hD hinj hi_ren hv
              hacc_l hdecl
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
          · /- A reveal on `Ω_ren` (after `hr_ren` moved colliding lifetimes away). -/
            have hcons_nil : Env.consAnonList [] Ω_ren = Ω_ren := by simp [Env.consAnonList]
            have hwfΩ : Env.WellFormedAndLive D Δ Γ'_l Ω_ren :=
              hcons_nil ▸ hi_ren.core.wellFormedAndLive
            have hns := hnoshared c hcbm hexc
            obtain ⟨η, hη⟩ := exists_namespace_permutation hinj Ω_ren.symbolicIds
            have hinput : Ω_ren.toBCWithSymbolicIds η = Ω.toBCWithSymbolicIds ν :=
              (Ω_ren.toBCWithSymbolicIds_congr_of_symbolicIds hη).trans (hto_ren_ν ν)
            have haccm := bcEnvAccess_mut_of_noShared hacc hns
            rw [← hinput] at haccm
            have hwrite := hwritec
            rw [← hinput] at hwrite
            have hval_ren_η : BC.Env.ValidLifetimes Γ_bc (Ω_ren.toBCWithSymbolicIds η) :=
              hinput.symm ▸ hval_bc
            have hΩ_ren_av_η : ∀ z ∈ Γ'_l.live \ Γ_bc.live,
                z ∉ (Ω_ren.toBCWithSymbolicIds η).lifetimes := by
              intro z hz hm
              obtain ⟨⟨x, τ'⟩, hmem, hzτ⟩ := BC.Env.mem_lifetimes_iff.mp hm
              exact (Finset.mem_sdiff.mp hz).2
                (BC.Ty.allValidLifetimes_iff_lifetimes.mp (hval_ren_η x τ' hmem) z hzτ)
            have haccm_l := (hcons_ren.placeProj_env_forward haccm hΩ_ren_av_η
              (fun _ hc => by cases hc)).1
            have hbodyc := hbodies c hcbm
            rw [hΓs c hcbm, hbeq] at hbodyc
            obtain ⟨i_r, Pi⟩ := π
            obtain ⟨i_l, c', θ₀, υs, ηs', φ', hc', hpl, hm, hu, hbot, hnd, hlenη⟩ :=
              unfold_transfer η hi_ren haccm_l hdecl
            obtain ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, -⟩ | ⟨τs', vs, V, rfl⟩ := hshape
            swap
            · exact (Place.adt_variants_absurd hwfΩ.toWellFormed (Place.immut_of_mut hpl)
                hplace).elim
            obtain ⟨heqv, -⟩ := Place.adt_agree hwfΩ.toWellFormed (Place.immut_of_mut hpl) hplace
            injection heqv with _ hcc'
            subst hcc'
            have hfc := hfresh c' hcbm
            have hγ_sub_X : ∀ x ∈ (γs c').toFinset, x ∈ X_all := fun x hx =>
              Finset.mem_biUnion.mpr ⟨c', Finset.mem_range.mpr hc', by simp [hcbm, hx]⟩
            have hfc_l : BC.Fresh ηs'.length (γs c') Γ'_l.lifetimes := by
              refine ⟨hlenη ▸ hfc.1, hfc.2.1, Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
              obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              exact hγ_not_l x (hγ_sub_X x hx1) hx2
            obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, hfit₀, hpl₀, hm₀, -, hw₁, hinv₁, hsub, hall_u,
              -, ⟨ρ_r, hρ_inj, hρ_fix, hup₀, hhid₀, hanc₀⟩⟩ :=
              reveal_sim hD hi_ren hiso_ren.hid_shortcut haccm_l hdecl hc' hpl hm hu hbot hnd
                hfc_l hwrite
            set U_rev := Ω₀.upConstraints.filter fun d => d.shorter ∈ (γs c').toFinset
            set Γ_u := extendUp Γ'_l (γs c') U_rev
            set Ω_u := Ω₁.withUp (Ω₀.upConstraints \ U_rev)
            have hγΓ : ∀ γ ∈ γs c', γ ∉ Γ'_l.lifetimes := fun γ hγ =>
              hγ_not_l γ (hγ_sub_X γ (List.mem_toFinset.mpr hγ))
            have hγ_live_l : ∀ γ ∈ γs c', γ ∉ Γ'_l.live := fun γ hγ hl =>
              hγΓ γ hγ (BC.LftCtx.live_sub_lifetimes _ γ hl)
            have hγne : γs c' ≠ [] := by
              intro h
              apply hexc
              apply List.eq_nil_of_length_eq_zero
              rw [← hfc.1, h, List.length_nil]
            have hΩ₀_iso : Env.UpIsolated Γ_bc Γ'_l Ω₀ := by
              have hΓ_eq : Γ'_l.substLifetimes ρ_r = Γ'_l :=
                lftCtx_substLifetimes_eq_self_stmt ρ_r hρ_fix
              have hbc_eq : Γ_bc.substLifetimes ρ_r = Γ_bc :=
                lftCtx_substLifetimes_eq_self_stmt ρ_r fun a ha =>
                  hρ_fix a (BC.LftCtx.live_sub_lifetimes _ a
                    (hcons_ren.live_sub ((BC.LftCtx.mem_lifetimes_iff_live _).mp ha)))
              have h := hiso_ren.substLifetimes_inj hρ_inj
              rw [hΓ_eq, hbc_eq] at h
              exact h.of_anchors_hidden hup₀ hhid₀ hanc₀
            have hU_sh : ∀ d ∈ U_rev, d.shorter ∈ γs c' := fun d hd =>
              List.mem_toFinset.mp (Finset.mem_filter.mp hd).2
            have hU_lg : ∀ d ∈ U_rev, d.longer ∈ Γ'_l.live ∧
                ∀ y ∈ Γ_bc.live, ¬ BC.LftLe Γ'_l (some d.longer) (some y) := fun d hd =>
              ⟨hΩ₀_iso.target_live d (Finset.mem_filter.mp hd).1,
               hΩ₀_iso.target_isolated d (Finset.mem_filter.mp hd).1⟩
            have hext := hcons_ren.extend_up hγ_live_l hU_sh hU_lg
            have hcons_u : BC.LftCtx.ConservativeExt (Γ_bc.extend (γs c') []) Γ_u := hext.2.2.1
            have hΓ_u_frz_eq : Γ_u.frozen = Γ'_l.frozen := hext.2.1
            have hfrz_u : Γ_u.frozen = (Γ_bc.extend (γs c') []).frozen := by
              rw [hΓ_u_frz_eq, BC.LftCtx.extend_nil_frozen, hfrz_ren]
            have hhr₀ := place_envRead hpl₀
            have hh_sub : ∀ x ∈ Ω₁.hidden, x ∈ Ω₀.hidden := fun x hx => by
              have hp := hw₁.hidden_perm hhr₀
              have hmem : x ∈ Ω₁.hidden ++
                  (Value.adt T c' false (some (αs, θ₁)) τs₁ υs₀ (γs c') none φ₀).hidden :=
                List.mem_append_left _ hx
              rw [hp.mem_iff, List.mem_append] at hmem
              rcases hmem with h1 | h2
              · exact h1
              · exact hhr₀.hidden_subset x (by simp only [Value.hidden] at h2 ⊢; exact List.mem_append_right _ h2)
            have hγ_nh : ∀ γ ∈ γs c', γ ∉ Ω₁.hidden := fun γ hγ hmem => by
              have hlive_u : γ ∈ Γ_u.live := by
                change γ ∈ (Γ'_l.extend (γs c') _).live
                rw [hext.1]
                exact Finset.mem_union_right _ (List.mem_toFinset.mpr hγ)
              have hhw_u : Env.HiddenWf Γ_u Ω_u := by
                simpa only [Env.consAnonList_nil] using hinv₁.hiddenWf
              exact hhw_u.not_live γ hmem hlive_u
            have ha_sub : ∀ q ∈ Ω₁.anchors, q ∈ Ω₀.anchors := fun q hq =>
              (hw₁.anchors_mem_iff hhr₀ (by simp [Value.anchorList, Value.folds, foldAnchors]) q).mp hq
            have hiso_u : Env.UpIsolated (Γ_bc.extend (γs c') []) Γ_u Ω_u :=
              hΩ₀_iso.unfold hcons_ren hγ_live_l hh_sub hγ_nh ha_sub
            have hval_bc_s : BC.Env.ValidLifetimes (Γ_bc.extend (γs c') []) (Ωs c' hcbm) := by
              have hΓγ : ∀ a, BC.LftLive Γ_bc a → BC.LftLive (Γ_bc.extend (γs c') []) a :=
                fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
              have hroot : BC.Env.ValidLifetimes (Γ_bc.extend (γs c') [])
                  (Ω_ren.toBCWithSymbolicIds η) := fun x τ hm =>
                BC.Ty.ValidLifetimes.monoLive hΓγ (hval_ren_η x τ hm)
              have hva := BC.Ty.ValidLifetimes_adt.mp
                (Call.envAccess_validLifetimes hval_ren_η haccm)
              have hnew : (BC.Ty.cons T c' ts
                  (T_d.fieldTypesExists c' αs ts ((γs c').map some))).ValidLifetimes
                  (Γ_bc.extend (γs c') []) :=
                BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
                  BC.TypeDecl.fieldTypesExists_allLive
                    (fun α hα => by
                      have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
                      cases α with
                      | none => exact Or.inl rfl
                      | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
                    (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) c'
                    (fun γ hγ => by
                      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
                      exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
              exact hwrite.allValid hroot hnew
            obtain ⟨Ω₂, hr_sub, hinv₂, hiso₂_fn, η₂, hη₂, hto₂⟩ :=
              reorganization_subtype_simWithSymbolicIds η.injective hinv₁ hsub hall_u hD
                (hiso_u.hup_r' hval_bc_s)
            have hbsymbols : blockSymbolicIds b₀ = ∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro a ha
              have hm' := Call.constructor_branch_symbolicIds hget₀ ha
              rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm'
              exact Finset.notMem_empty a hm'
            have hsyntax : blockWithSymbolicIds η₂ b₀ = blockWithSymbolicIds ν b₀ :=
              blockWithSymbolicIds_congr b₀ (fun a ha => (Finset.notMem_empty a (hbsymbols ▸ ha)).elim)
            rw [← hsyntax, ← hto₂] at hbodyc
            obtain ⟨out, hebody, hresult⟩ :=
              block_sim hD hbchk hbsymbols η₂ hη₂ hcons_u hfrz_u (hiso₂_fn _ hiso_u)
                (hto₂.symm ▸ hval_bc_s) hinv₂ (outs c' hcbm) hbodyc
            replace hebody := evalBlock_prepend_reorg hr_sub hebody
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
            refine ⟨Γ'_l, Ω₀, out, hr_ren.trans hr₀, fun h => (h.1.1 p branches rfl).elim, ?_,
              hresult.mono (hout c' hcbm)⟩
            exact .match (U := U_rev) rfl (Place.immut_of_mut hpl₀) hget₀
              (fun _ => ⟨hm₀.noShared hl₀, .emptyDead rfl⟩) (fresh_self hfc_l.2.1 hγΓ)
              rfl (by rw [Env.rename_renameMap_self]) rfl (fun h => absurd h hγne)
              (fun _ => ⟨Ω₁, hw₁', by rw [Env.rename_renameMap_self]⟩) (.refl rfl) hebody
              (Call.simInvariant_variantsValid hinv₁)
          have hγ : γs c = [] := List.eq_nil_of_length_eq_zero (by
            have h := (hfresh c hcbm).1
            rwa [hexc, List.length_nil] at h)
          have hΓc : Γs c = Γ_bc := by
            rw [hΓs c hcbm, hγ]
            exact BC.LftCtx.extend_nil_nil Γ_bc
          have hwrite : BC.Env.Write (Ω_ren.toBCWithSymbolicIds ν) π
              (.cons T c ts (T_d.fieldTypes c αs ts)) (Ωs c hcbm) := by
            have h := hwritec
            rw [hγ, List.map_nil, ← hto_ren_ν ν] at h
            rw [← BC.TypeDecl.fieldTypesExists_replicate_none T_d c αs ts 0]
            exact h
          obtain ⟨Ω', η, href, hi', hη, hagree, hlayout, hv', hf', -⟩ :=
            hbranch (Ωs c hcbm) hexc hwrite
          have hiso' : Env.UpIsolated Γ_bc Γ'_l Ω' :=
            hiso_ren.of_anchors_hidden (Refine.upConstraints_eq href)
              (fun _ h => (Refine.hidden_eq href).symm ▸ h)
              (fun q hq => (Refine.anchors_iff href hD q).mp hq)
          have hval_bc' : BC.Env.ValidLifetimes Γ_bc (Ω'.toBCWithSymbolicIds η) := by
            have hva := BC.Ty.ValidLifetimes_adt.mp
              (Call.envAccess_validLifetimes hval_ren (hto_ren_ν ν ▸ hacc))
            have hnew : (BC.Ty.cons T c ts (T_d.fieldTypes c αs ts)).ValidLifetimes Γ_bc := by
              rw [← BC.TypeDecl.fieldTypesExists_replicate_none T_d c αs ts 0]
              exact BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
                BC.TypeDecl.fieldTypesExists_allLive
                  (fun α hα => BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα)))
                  (fun τ hτ => hva.2 τ hτ) c (fun _ h => by cases h) hυ
            exact envLayout_validLifetimes_stmt hlayout.symm (hwrite.allValid hval_ren hnew)
          have hsyntax : blockWithSymbolicIds η b₀ = blockWithSymbolicIds ν b₀ :=
            blockWithSymbolicIds_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbolicIds hget₀ hs))
          have hwΩ := fun p hp => (namespace_image_wellFormed_live hi_ren ν p hp).1
          have hwroot := Call.envAccess_wellFormed hwΩ (hto_ren_ν ν ▸ hacc)
          have hwr := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read (hto_ren_ν ν ▸ hacc))
            hwΩ (Call.unfold_cons_compat hdecl hc hwroot)
          have hbodyc := hbodies c hcbm
          rw [hΓc, hbeq] at hbodyc
          have hbody := block_checking_of_layout hD hi' hval_bc' hlayout hwr hbodyc
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hcons_ren hfrz_ren hiso' hval_bc' hi'
              (outs c hcbm) hbody
          rcases hshape with ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, hηs⟩ | ⟨τs', vs, V, rfl⟩
          · obtain rfl := hηs hexc
            exact ⟨Γ'_l, Ω_ren, out, hr_ren, fun h => (h.1.1 p branches rfl).elim,
              Call.evalStmt_match_unhidden rfl hplace hget₀
                (href.toRaw hD hi_ren) hebody (Call.simInvariant_variantsValid hi'),
              hresult.mono (hout c hcbm)⟩
          · exact ⟨Γ'_l, Ω_ren, out, hr_ren, fun h => (h.1.1 p branches rfl).elim,
              .matchVariants rfl hplace hget₀ (href.toRaw hD hi_ren) hebody
                (Call.simInvariant_variantsValid hi'),
              hresult.mono (hout c hcbm)⟩
      | matchVariants he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d V Ωs outs
          have hv : ∀ b ∈ Ω.bindings, ∀ {P name w},
              Read b.2 P (.var name w) → w.Frozen Γ_l := by
            intro b hb P name w hr
            exact hinv.varFrozen b hb hr
          have hacc_l := (hcons.placeProj_env_forward hacc hΩ_av (fun _ hc => by cases hc)).1
          obtain ⟨c, υs, v_m, π_v, hυ, hplace, hshape, hbranch⟩ :=
            Call.source_match_variants (constructorBranchSymbolicIds branches) hD hinj hinv hv
              hacc_l hdecl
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
          have hiso' : Env.UpIsolated Γ_bc Γ_l Ω' :=
            hiso.of_anchors_hidden (Refine.upConstraints_eq href)
              (fun _ h => (Refine.hidden_eq href).symm ▸ h)
              (fun q hq => (Refine.anchors_iff href hD q).mp hq)
          have hval_bc' : BC.Env.ValidLifetimes Γ_bc (Ω'.toBCWithSymbolicIds η) := by
            have hvv := Call.envAccess_validLifetimes hval_bc hacc
            have hnew : (BC.Ty.cons T c ts υs).ValidLifetimes Γ_bc := by
              rw [BC.Ty.ValidLifetimes_cons]
              exact BC.Ty.ValidLifetimes_variants.mp hvv υs (BC.Variants.lookup_mem hυ)
            exact envLayout_validLifetimes_stmt hlayout.symm (hwrite.allValid hval_bc hnew)
          have hsyntax : blockWithSymbolicIds η b₀ = blockWithSymbolicIds ν b₀ :=
            blockWithSymbolicIds_congr b₀
              (fun s hs => hagree s (Call.constructor_branch_symbolicIds hget₀ hs))
          have hwΩ := fun p hp => (namespace_image_wellFormed_live hinv ν p hp).1
          have hwroot := Call.envAccess_wellFormed hwΩ hacc
          have hwr := Call.envWrite_wellFormed hD hwrite (Call.envAccess_read hacc) hwΩ
            (Call.cons_variants_compat hdecl hwroot hυ)
          have hbc := hbodies c hcbm υs hυ
          rw [hbeq] at hbc
          have hbody := block_checking_of_layout hD hi' hval_bc' hlayout hwr hbc
          rw [← hsyntax] at hbody
          have hbsymbols : blockSymbolicIds b₀ = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro a ha
            have hm := Call.constructor_branch_symbolicIds hget₀ ha
            rw [show constructorBranchSymbolicIds branches = ∅ from hsymbols] at hm
            exact Finset.notMem_empty a hm
          obtain ⟨out, hebody, hresult⟩ :=
            block_sim hD hbchk hbsymbols η hη hcons hfrz hiso' hval_bc' hi' (outs c hcbm) hbody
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
              rename_i Γ_bc_f Ω_f Out_b
              have hv : ∀ p ∈ Ω.bindings, ∀ {P name w},
                  Read p.2 P (.var name w) → w.Frozen Γ_l := by
                intro p hp P name w hr
                exact hinv.varFrozen p hp hr
              have hlive_f : Γ_bc_f.live ⊆ Γ_l.live :=
                (BC.LftCtx.ConservativeExt.le_live_eq hle) ▸ hcons.live_sub
              set Γ_l_f := Γ_l.loopWiden Γ_bc_f hlive_f
              have hwid := hcons.loop_widen hle
              have hle_l : Γ_l.Le Γ_l_f := hwid.1
              have hcons_f : BC.LftCtx.ConservativeExt Γ_bc_f Γ_l_f := hwid.2.1
              have hfrz_f : Γ_l_f.frozen = Γ_bc_f.frozen :=
                BC.LftCtx.loopWiden_frozen_eq_of_eq hfrz hle hlive_f
              have hiso_f : Env.UpIsolated Γ_bc_f Γ_l_f Ω := hiso.loop_widen hcons hle
              have hvalid_bc_src : BC.Env.ValidLifetimes Γ_bc Ω_f := fun x τ hm =>
                BC.Ty.ValidLifetimes.monoLive
                  (fun a ha => by simpa only [BC.LftLive,
                    BC.LftCtx.ConservativeExt.le_live_eq hle] using ha) (hvalid x τ hm)
              have hsub_l : BC.Env.Subtype D Δ.toBC Γ_l (Ω.toBCWithSymbolicIds ν) Ω_f :=
                bcEnvSubtype_forward_stmt hD hcons
                  (fun q hq => ⟨(namespace_image_wellFormed_live hinv ν q hq).1.toWF.toL,
                    (namespace_image_wellFormed_live hinv ν q hq).1.toWF.closed⟩)
                  hsub hval_bc hvalid_bc_src
              have hup_f : ∀ c ∈ Ω.upConstraints, ∀ β,
                  BC.LftLe Γ_l_f (some c.longer) (some β) →
                  (∀ x τ, (x, τ) ∈ Ω_f.bindings → β ∉ τ.lifetimes) ∧
                  (∀ x v, (BC.Binder.named x, v) ∈ Ω.outFrames.bindings →
                    β ∉ v.toBC.lifetimes) := fun c hc β hle' =>
                ⟨hiso_f.hup_r' hvalid c hc β hle', fun x v hm hβ =>
                  hiso_f.target_isolated c hc β
                    (hle.1 β (outer_validBC_of_frozen_eq_stmt hfrz hinv x v hm β hβ)) hle'⟩
              obtain ⟨Ω₁, η, hentry, hi₁, hη, hagree, himage, hv₁, hf₁, -⟩ :=
                source_loop_entry (blockSymbolicIds b) hinv hinj hv hle_l hsub_l
                  (hcons_f.validLifetimes_env hvalid) (hiso.hup_r' hvalid_bc_src) hup_f
              have hiso₁ : Env.UpIsolated Γ_bc_f Γ_l_f Ω₁ :=
                hiso_f.of_anchors_hidden hentry.2
                  (fun _ h => (Call.EnvSubtype.hidden_eq hentry).symm ▸ h)
                  (fun q hq => (Call.EnvSubtype.anchors_eq hentry) ▸ hq)
              have hval₁ : BC.Env.ValidLifetimes Γ_bc_f (Ω₁.toBCWithSymbolicIds η) :=
                himage.symm ▸ hvalid
              have hsyntax : blockWithSymbolicIds η b = blockWithSymbolicIds ν b :=
                blockWithSymbolicIds_congr b hagree
              have hbody₀ := hbody
              rw [← himage, ← hsyntax] at hbody
              obtain ⟨out, hebody, hresult⟩ :=
                block_sim (n := n') hD hbchk hsymbols η hη hcons_f hfrz_f hiso₁ hval₁ hi₁ _ hbody
              cases hlift : out.lift with
              | some out' =>
                  exact ⟨out', .loopExit rfl rfl hle_l hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift
                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1),
                    hresult.lift hlift⟩
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Γ'_l Ω' =>
                      obtain ⟨hi', Γ'_bc, μ, hcons', hfrz', hiso', hval', hμ, hmem⟩ := hresult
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
                                  exact ⟨.outOfFuel, .loopContinue rfl rfl hle_l hentry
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
                                  have hloop' : BC.EvalStmt D Δ.toBC Γ'_bc (Ω'.toBCWithSymbolicIds μ)
                                      (statementWithSymbolicIds μ (.loop b)) _ :=
                                    .loop rfl hbackCtx hbackEnv hvalid hbodyμ hloop rfl
                                  obtain ⟨Γ₀_l, Ω₀, next, -, hΩ₀, hnext, hnextResult⟩ :=
                                    statement_sim_prefix (n := m + 1) hD hbchk hsymbols
                                      μ hμ hcons' hfrz' hiso' hval' hi' _ hloop'
                                  obtain ⟨rfl, rfl⟩ := hΩ₀ ⟨⟨fun _ _ h => (by cases h),
                                    fun h => h.elim
                                      (fun ⟨_, _, _, _, _, he⟩ => (nomatch he))
                                      fun ⟨_, _, _, _, he⟩ => (nomatch he)⟩,
                                    .inr fun _ _ _ _ _ h => (by cases h)⟩
                                  exact ⟨next, .loopContinue rfl rfl hle_l hentry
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
theorem block_sim {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env}
    {b : Block}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks)
    (hsymbols : blockSymbolicIds b = ∅) :
    BlockSim D Δ Γ_bc Γ_l n Ω b := by
  intro ν hinj hcons hfrz hiso hval_bc hinv Out hbc
  cases b with
  | nil =>
      cases hbc with
      | empty hb hreorg hOut =>
          subst Out
          obtain ⟨Γ'_l, Ω', ν', hr, hi, hcons', hfrz', hiso', hval', hinj', he⟩ :=
            reorganization_steps_simWithSymbolicIds hD hinj hinv hcons hfrz hiso hval_bc hreorg
          refine ⟨_, .empty rfl hr rfl, hi, _, ν', hcons', hfrz', hiso', he ▸ hval', hinj', ?_⟩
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
          obtain ⟨Γ₁_l, Ω₁, η, hr, hi₁, hcons₁, hfrz₁, hiso₁, hval₁, hη, himage⟩ :=
            reorganization_steps_simWithSymbolicIds hD hinj hinv hcons hfrz hiso hval_bc hreorg
          have hsyntax : statementWithSymbolicIds η s = statementWithSymbolicIds ν s :=
            statementWithSymbolicIds_congr s (fun a ha =>
              (Finset.notMem_empty a (hparts.1 ▸ ha)).elim)
          rw [← himage, ← hsyntax] at hhead
          obtain ⟨Γ₀_l, Ω₀, out, hr₀, -, hehead, hresult⟩ :=
            statement_sim_prefix hD hbchk hparts.1 η hη hcons₁ hfrz₁ hiso₁
              (himage.symm ▸ hval₁) hi₁ _ hhead
          replace hr := hr.trans hr₀
          cases out with
          | outOfFuel =>
              exact ⟨.outOfFuel, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | abort =>
              exact ⟨.abort, .seqExit rfl hr hehead (by simp [Outcome.isUnit]), trivial⟩
          | state r Γ₂_l Ω₂ =>
              obtain ⟨hi₂, Γ₂_bc, μ, hcons₂, hfrz₂, hiso₂, hval₂, hμ, hmem⟩ := hresult
              cases r with
              | unit =>
                  have hb := htail _ hmem _ _ rfl
                  have hsyntaxTail : blockWithSymbolicIds μ tail = blockWithSymbolicIds ν tail :=
                    blockWithSymbolicIds_congr tail (fun a ha =>
                      (Finset.notMem_empty a (hparts.2 ▸ ha)).elim)
                  rw [← hsyntaxTail] at hb
                  obtain ⟨out, hetail, hout⟩ :=
                    block_sim hD hbchk hparts.2 μ hμ hcons₂ hfrz₂ hiso₂ hval₂ hi₂ _ hb
                  exact ⟨out, .seqContinue rfl hr hehead hetail,
                    hout.mono (fun o ho => Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem, ho⟩⟩)⟩
              | «return» | «break» k | «continue» k =>
                  refine ⟨_, .seqExit rfl hr hehead (by simp [Outcome.isUnit]),
                    hi₂, Γ₂_bc, μ, hcons₂, hfrz₂, hiso₂, hval₂, hμ, ?_⟩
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
theorem statement_sim {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {n : Nat} {Ω : Env} {s : Statement}
    (hD : D.WellFormed) (hbchk : D.BorrowChecks) (hsymbols : statementSymbolicIds s = ∅)
    (hno : StmtNoPrefixAt_m106I D Γ_l Ω s)
    (hfn : Γ_l = Γ_bc ∨ ∀ p f k αs τs, s ≠ .assign p (.fnPtr f k αs τs)) :
    StmtSim D Δ Γ_bc Γ_l n Ω s := by
  intro ν hinj hcons hfrz hiso hval_bc hinv Out hbc
  obtain ⟨Γ_l₀, Ω₀, out, -, hΩ₀, he, hs⟩ :=
    statement_sim_prefix hD hbchk hsymbols ν hinj hcons hfrz hiso hval_bc hinv Out hbc
  obtain ⟨rfl, rfl⟩ := hΩ₀ ⟨hno, hfn⟩
  exact ⟨out, he, hs⟩

end BorrowCheck.LLBCA

end
