module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementAt D Δ Γ₀ m ∧ SourceBlockAt D Δ Γ₀ m) :
    SourceStatementAt D Δ Γ₀ n := by
  intro Γ Ξ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s s Out
    hinj₀ hinj hagree himported hsymbols hprepared ht hty hf₀ hcs₀ hsig hw
    hinv hb hv hsaved hbc
  have hρ := prepareCheckingMap_prepared hprepared
  have hfixed := preparedCheckingMap_env hρ
    (Finset.subset_union_left : Ω_s.symbols ⊆ Ω_s.symbols ∪ protectedSymbols.image ν₀)
  have hstate (r : BC.Result) (hm : BC.Outcome.state r Ξ Ω_s ∈ Out) :
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols E Out
        (.state r (liftContext Γ Ξ σ.applyLft) E) := by
    apply source_state_result (Ω_s := Ω_s) hρ hinj hagree
    · simpa only [hfixed] using hprepared
    · exact hinv
    · simpa only [hfixed] using hb
    · exact hv
    · exact hm
    · exact hsig
    · exact hw
  cases s with
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          have ho : SourceOutcomeWithSymbols D f_d Γ σ ν₀
              (prepareCheckingMap (imported.image ν₀)
                (Ω_s.symbols ∪ protectedSymbols.image ν₀))
              (imported.image ν₀) (protectedSymbols.image ν₀) {BC.Outcome.abort}
              BC.Outcome.abort := by
            refine ⟨.abort, Set.mem_singleton _, rfl, ?_⟩
            intro r Ξ' Ω' he
            cases he
          exact ⟨.abort, .abort rfl rfl, _, hρ, ho, ho, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hstate .unit (Set.mem_singleton _)⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hstate .return (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hstate (.break m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hstate (.continue m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | assign p rv =>
      /- SourceTransport.statement supplies prepared checking evaluation and
         outcome inclusion, but assign_sim_framed consumes E.toBC, not
         E.toBCWithSymbols ν. The missing realization must execute the original
         substituted rvalue and produce a physical map agreeing on imported ∪
         protectedSymbols, together with its full invariant and frozen frame.
         Neither an arbitrary-map-to-identity specialization nor dropping the
         NamespaceResult field discharges this obligation. -/
      sorry
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (.free p) Out hinj₀ himported (by simp only [statementSymbols, Finset.empty_subset])
        hprepared hbc hsig hw
      have hinput := preparedCheckingMap_env hρ
        (Finset.subset_union_left : Ω_s.symbols ⊆ Ω_s.symbols ∪ protectedSymbols.image ν₀)
      simp only [statementWithSymbols, instantiateStatementWithSymbols, hinput] at htarget
      rw [← hb] at htarget
      suffices hrun : ∃ out,
          EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n (.free p) out ∧
          Outcome.Sim D Δ C out ∧
          Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out ∧
          OutcomeFrame Γ₀ E out by
        obtain ⟨out, he, hi, hn, hf⟩ := hrun
        exact ⟨out, he, SourceResult.of_sim hρ hi hC hn hf⟩
      cases htarget with
      | free he hacc hdrop hcompat hwr hOut =>
          injection he with hp
          subst hp
          subst C
          rename_i τ π τ_b Ω_r'
          obtain ⟨E', heval, hinv', himage, hframes, hv'⟩ :=
            free_realization_of_namespace hinj hinv hv hacc hdrop hcompat hwr
          have hmem : BC.Outcome.state .unit (liftContext Γ Ξ σ.applyLft)
              (E'.toBCWithSymbols ν) ∈
              ({BC.Outcome.state .unit (liftContext Γ Ξ σ.applyLft) Ω_r'} :
                Set BC.Outcome) := by
            simp only [Set.mem_singleton_iff, himage]
          refine ⟨_, heval, ⟨hinv', ν, hinj, hmem⟩,
            ⟨ν, hinj, hagree, hmem⟩, ?_, hv'⟩
          rw [hframes]
          exact FrameTransport.refl _
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he =>
          cases he
  | switch p branches fallback =>
      /- Literal and symbolic checking switches both require an immutable
         original-runtime Place, with the actual literal payload. The symbolic
         case also needs the selected RawRefine/full-invariant/frame witnesses.
         In either case the selected prepared branch must be composed back to
         the original Out under one checking map. SourceTransport.statement is
         a BC transport certificate, not those runtime witnesses. The reviewed
         arbitrary-namespace claim is not asserted false. -/
      sorry
  | «match» p branches =>
      /- matchPlace_cons/matchPlace_adt and refinePlace_frameTransport consume
         raw E.toBC access/write evidence. Prepared checking gives the image
         under ν instead. Missing: original-runtime place/refinement evidence,
         continuation support inclusion and composition of the recursive
         branch's checking map with the match's prepared output family, while
         retaining the fixed ν₀ and physical support agreement. -/
      sorry
  | loop b =>
      cases n with
      | zero =>
          exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, _, hρ,
            trivial, trivial, trivial⟩
      | succ n' =>
          /- SourceTransport.subtype supplies a prepared renamed loop entry,
             whereas loop_entry_realization consumes a raw canonical image.
             After realizing that entry, the smaller-fuel result's checking
             map must be composed through backedges and exits; its source
             support is the loop-entry support, not the original Ω_s support.
             The existing SourceResult.lift/prepend proofs preserve a map but
             do not supply this cross-entry composition. -/
          sorry
  | call p f αs τs ops =>
      /- CallFrozenInductionStep is available for the original CALL, with
         physical map ν. To apply it, transported context-sensitive checking
         syntax must be related to statementWithSymbols ν of that CALL after
         ordinary σ substitution, using support agreement and caller images.
         Its physical NamespaceResult must then compose with the selected
         SourceTransport.statement checking map and inclusion. No certificate
         of this syntax/agreement transport is assumed by the CALL interface. -/
      sorry

/-- The source block chooses a prepared reorganization before its head. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementAt D Δ Γ₀ m ∧ SourceBlockAt D Δ Γ₀ m) :
    SourceBlockAt D Δ Γ₀ n := by
  intro Γ Ξ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s b Out
    hinj₀ hinj hagree himported hsymbols hprepared ht hty hf₀ hcs₀ hsig hw
    hinv hb hv hsaved hbc
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨E', ν', hr, hi', hinj', hagree', hb', hv', hf'⟩, hs', hw', hp'⟩ :=
            ht.reorg ν₀ ν imported protectedSymbols _ _ _ _ E hinj₀ hinj hagree
              himported hprepared hsig hw hinv hb hv hsaved hreorg
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hi' hb' hv'
              (Set.mem_singleton _) hs' hw').prepend hf'⟩
      | seq he => cases he
  | cons s tail =>
      /- Reorganization produces a map ρ fixing original input/protected
         support and an endpoint Ω₁.substSymbols ρ. Executing the head and tail
         needs BC checking derivations renamed by that same ρ, then composition
         of their selected checking maps back to the original sequence's Out.
         SourceResult.mono/prepend preserve an existing checking map, but do
         not establish this source-family and fixed-support composition.
         Physical map agreement must remain on imported ∪ protectedSymbols;
         raw SourceOutcome.preimage/sequence_exit cannot replace it. -/
      sorry

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n ∧ SourceBlockAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      exact ⟨source_statement_step hD hcall ih, source_block_step hD hcall ih⟩

theorem source_statement_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n :=
  (source_at_with_calls hD hcall.frozen n).1

theorem source_block_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  (source_at_with_calls hD hcall.frozen n).2

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
