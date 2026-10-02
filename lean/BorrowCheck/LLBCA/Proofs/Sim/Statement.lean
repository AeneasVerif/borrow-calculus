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

public import BorrowCheck.BC.Proofs.EvalRvalue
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
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Statement Block)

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

/-- Closure threads the selected namespace from each actual reorganization
step into the next; it does not require an identity output image. -/
private theorem reorganization_with_symbols {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ω : Env} {ν : SymbolId → SymbolId} {Ω_r' : BC.Env}
    (hD : D.WellFormed) (hinj : Function.Injective ν)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbc : BC.Reorg D Δ.toBC Γ (Ω.toBCWithSymbols ν) Γ' Ω_r') :
    ∃ Ω' ν', Reorg D Δ Γ Ω Γ' Ω' ∧ Env.SimInvariant D Δ Γ' [] Ω' ∧
      Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = Ω_r' := by
  have key : ∀ {a b : LftCtx × BC.Env},
      Relation.ReflTransGen
        (fun a b : LftCtx × BC.Env => BC.DirectReorg D Δ.toBC a.1 a.2 b.1 b.2) a b →
      ∀ {Ω : Env} {ν : SymbolId → SymbolId}, Function.Injective ν →
        Env.SimInvariant D Δ a.1 [] Ω → Ω.toBCWithSymbols ν = a.2 →
        ∃ Ω' ν', Reorg D Δ a.1 Ω b.1 Ω' ∧ Env.SimInvariant D Δ b.1 [] Ω' ∧
          Function.Injective ν' ∧ Ω'.toBCWithSymbols ν' = b.2 := by
    intro a b hr
    induction hr using Relation.ReflTransGen.trans_induction_on with
    | refl a =>
        intro Ω ν hi hs he
        exact ⟨Ω, ν, Reorg.refl, hs, hi, he⟩
    | single hr =>
        intro Ω ν hi hs he
        rw [← he] at hr
        obtain ⟨Ω', hr', hs', ν', hi', he'⟩ := reorganization_step_sim hi hs hr hD
        exact ⟨Ω', ν', hr', hs', hi', he'⟩
    | trans h₀ h₁ ih₀ ih₁ =>
        intro Ω ν hi hs he
        obtain ⟨Ω₁, ν₁, hr₁, hs₁, hi₁, he₁⟩ := ih₀ hi hs he
        obtain ⟨Ω₂, ν₂, hr₂, hs₂, hi₂, he₂⟩ := ih₁ hi₁ hs₁ he₁
        exact ⟨Ω₂, ν₂, Reorg.trans hr₁ hr₂, hs₂, hi₂, he₂⟩
  exact key hbc hinj hinv rfl

/-- **LLBC^α statement evaluation simulates BC statement evaluation.** -/
theorem statement_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {s : Statement}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    StmtSim D Δ Γ n Ω s := by
  intro ν hinj hinv Out hbc
  cases s with
  | assign p rv => exact assign_sim rfl hD ν hinj hinv Out hbc
  | call p f αs τs ops => exact Call.call_simulation rfl hD hbchk ν hinj hinv Out hbc
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, Set.mem_singleton _⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hinv, ν, hinj, Set.mem_singleton _⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | free p =>
      cases hbc with
      | free he hacc hdrop hcompat hwr hOut =>
          simp only [statementWithSymbols] at he
          injection he with hp
          subst hp
          subst Out
          rename_i τ π τ_b Ω_r'
          obtain ⟨ρ, hρ, hacc₀, hwr₀, hback⟩ :=
            Call.free_access_write_of_namespace hinj hacc hwr
          suffices hraw : BC.Forgettable D Δ.toBC Γ ∅ false (τ.substSymbols ρ) ∧
              BC.Compat D τ_b (.box (τ.substSymbols ρ)) by
            have hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
                Read b.2 P (.var name w) → w.Frozen Γ := by
              intro b hb P name w hr
              exact Call.var_payload_frozen_of_wf
                (hinv.core.wellFormedAndLive.bindingsWf b hb) hr
            obtain ⟨Ω', heval, hinv', himage, hframes, hvars'⟩ :=
              Call.free_realization hinv hvars hacc₀ hraw.1 hraw.2 hwr₀
            refine ⟨_, heval, hinv', ν, hinj, ?_⟩
            have hout : Ω'.toBCWithSymbols ν = Ω_r' := by
              unfold Env.toBCWithSymbols
              rw [himage, hback]
            simp only [Set.mem_singleton_iff, hout]
          /- The raw access and bottom write now have exact namespace transport.
             Still needed: Forgettable D Δ.toBC Γ ∅ false (τ.substSymbols ρ)
             and Compat D τ_b (.box (τ.substSymbols ρ)).
             Forgetting transport includes mutable-borrow subtyping and
             declared struct fields; the bottom layout τ_b stays unchanged. -/
          sorry
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | switch p branches fallback =>
      /- Eval-Switch requires actual immutable literal-place realization;
         the symbolic alternative additionally requires the selected payload's
         RawRefine/full-invariant evidence. Branch checking uses
         blockWithSymbols ν of the original branch, not the already-mapped
         branch as runtime syntax. These realizations remain unproved; the
         former literal-place and symbolic-switch gaps are not closed here. -/
      sorry
  | «match» p branches =>
      /- matchPlace_cons/matchPlace_adt and refinePlace_sim currently consume
         raw Ω.toBC access/write evidence. Realizing the arbitrary-namespace
         access/refinement and relating the selected result namespace to the
         original branch's mapped syntax remain unproved. The exact-image
         branch proof cannot supply these certificates by choosing id. -/
      sorry
  | loop b =>
      cases n with
      | zero => exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, trivial⟩
      | succ n' =>
          /- exists_loop_entry_source consumes a raw-image subtype witness.
             The input here is Ω.toBCWithSymbols ν. A namespace-aware loop
             entry and coherent smaller-fuel body/backedge checking are
             unproved: Outcome.Sim's existential result map alone does not
             identify the map used by the checked loop-body syntax. -/
          sorry

/-- **LLBC^α block evaluation simulates BC block evaluation.** -/
theorem block_sim {Δ : TyVarCtx} {Γ : LftCtx} {n : Nat} {Ω : Env}
    {b : Block}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    BlockSim D Δ Γ n Ω b := by
  intro ν hinj hinv Out hbc
  cases b with
  | nil =>
      cases hbc with
      | empty hb hreorg hOut =>
          subst Out
          obtain ⟨Ω', ν', hr, hi, hinj', he⟩ :=
            reorganization_with_symbols hD hinj hinv hreorg
          refine ⟨_, .empty rfl hr rfl, hi, ν', hinj', ?_⟩
          simp only [Set.mem_singleton_iff, he]
      | seq hb => cases hb
  | cons s tail =>
      /- Initial reorganization can be composed with reorganization_with_symbols,
         but its existential endpoint map need not agree with ν on the head
         or tail's symbolic syntax. Likewise the head's Outcome.Sim supplies
         an arbitrary result map, while BC's continuation is checked with the
         original mapped tail. A coherent source-support composition proof is
         required for both boundaries, not equality of arbitrary selected maps.
         No support-agreement premise is added to the reviewed BlockSim. -/
      sorry

end BorrowCheck.LLBCA

end
