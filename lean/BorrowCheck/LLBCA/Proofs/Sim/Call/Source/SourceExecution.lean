module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem operandSymbols_empty (op : BC.Operand) : operandSymbols op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbols op = ∅)
    (motive_2 := fun ops => ∀ acc,
      ops.foldl (fun acc op => acc ∪ operandSymbols op) acc = acc)
  case move => intro p; simp only [operandSymbols]
  case copy => intro p; simp only [operandSymbols]
  case lit => intro lv; simp only [operandSymbols]
  case tuple => intro ops ih; simpa only [operandSymbols] using ih ∅
  case cons => intro T n αs τs ops ih; simpa only [operandSymbols] using ih ∅
  case nil => intro acc; rfl
  case cons =>
    intro op ops ih ihs acc
    simp only [List.foldl_cons, ih, Finset.union_empty, ihs]

private theorem rvalueSymbols_empty (rv : BC.Rvalue) : rvalueSymbols rv = ∅ := by
  cases rv with
  | op op => exact operandSymbols_empty op
  | mutBorrow p => rfl
  | resBorrow p => rfl
  | shrBorrow p => rfl
  | binOp op a b =>
      simp only [rvalueSymbols, operandSymbols_empty, Finset.union_empty]
  | unOp op a => exact operandSymbols_empty a
  | new a => exact operandSymbols_empty a

private theorem actual_source_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E : Env} (hi : Env.SimInvariant D Δ Γ [] E)
    (ν : SymbolId → SymbolId) :
    ∀ p ∈ (E.toBCWithSymbols ν).bindings, p.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hv := (hi.core.wellFormedAndLive.bindingsWf
    (b, v) (Env.mem_bindings_of_mem_curFrame hm)).toBC
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      exact hv.substSymbols ν

private theorem source_loop_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γf : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {Ωf : BC.Env}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γf)
    (hsub : BC.EnvSubtype D Δ.toBC Γ (E.toBCWithSymbols ν) Ωf)
    (hvalid : BC.Env.AllValidLifetimes Γf Ωf) :
    ∃ E' ν', EnvSubtype D Δ Γ E E' ∧ Env.SimInvariant D Δ Γf [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧ E'.toBCWithSymbols ν' = Ωf ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hsub
  have hs₀ := envSubtype_renameSymbols η.symm hi.core.wellFormedAndLive.declsWf
    (actual_source_wellFormed hi η) hsub
  rw [toBCWithSymbols_perm_pullback] at hs₀
  have hvalid₀ := env_allValid_substSymbols η.symm hvalid
  obtain ⟨E', hs, hi', hb, hout, hv'⟩ := loop_entry_realization hi hv hle hs₀ hvalid₀
  refine ⟨E', η, hs, hi', η.injective, hagree, ?_, hv', ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · rw [hout]
    exact .refl _

mutual
/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement) : SourceStatementLayoutFor D Δ Γ₀ n s := by
  intro Γ Ξ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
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
            refine ⟨.abort, Set.mem_singleton _, trivial, ?_⟩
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
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.assign p rv) Out hinj₀ himported
        (by simp only [statementSymbols, rvalueSymbols_empty, Finset.empty_subset])
        hprepared
        (by simpa only [statementWithSymbols, rvalueWithSymbols_eq_self] using hbc) hsig hw
        (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self,
        instantiateStatementWithSymbols, instantiateRvalueWithSymbols_eq_subst] at htarget
      have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
        fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : ∀ c ∈ Γ₀.constraints,
          BC.LftLe (liftContext Γ Ξ σ.applyLft) (some c.shorter) (some c.longer) :=
        fun c hc => liftContext_caller_constraint (hcs₀ hc)
      obtain ⟨η, E', hη, he, hi, hm, hout, hv'⟩ :=
        assign_sim_framed_extending_namespace hinj (imported ∪ protectedSymbols)
          hf hcs hty hinv hv
          (by simpa only [statementWithSymbols, rvalueWithSymbols_eq_self] using htarget)
      have hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C
          (.state .unit (liftContext Γ Ξ σ.applyLft) E') := by
        refine ⟨η, η.injective, ?_, hm⟩
        intro s hs
        exact (hη s hs).trans (hagree s hs)
      have hframe : OutcomeFrame Γ₀ E
          (.state .unit (liftContext Γ Ξ σ.applyLft) E') := by
        refine ⟨?_, hv'⟩
        rw [hout]
        exact FrameTransport.refl _
      exact ⟨_, he, SourceResult.of_sim hρ hi hC hn hframe⟩
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.free p) Out hinj₀ himported
        (by simp only [statementSymbols, Finset.empty_subset])
        hprepared hbc hsig hw (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, instantiateStatementWithSymbols] at htarget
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
      /- The same-interface symbolic branch worker has a verified obstruction:
         see Proofs/Tests/SourceExpansionObstruction.lean.
         SourceExpansionObstruction.no_symbolic_branch_entry rules out every
         refined/expanded branch image retaining X when Δ[X] has the selected
         conditional guard. Its source_interface_instance checks the current
         source premises. Expansion traverses the opaque payload but leaves Δ
         unchanged. An owner decision on the source carrier or the maintained
         typing/expansion contract is needed before adding a preservation
         assumption. This is not a claimed refutation of every possible
         non-compositional execution using the ordinary SWITCH rules. -/
      sorry
  | «match» p branches =>
      /- matchPlace_cons/matchPlace_adt and refinePlace_frameTransport consume
         raw E.toBC access/write evidence. Prepared checking gives the image
         under ν instead. The remaining obligation is the original-runtime
         place/refinement with its full invariant and frame evidence.
         SourceCheckingMaps now supplies the recursive checking-family
         composition/reconciliation used by sequence and LOOP. -/
      sorry
  | loop b =>
      cases n with
      | zero =>
          exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, _, hρ,
            trivial, trivial, trivial⟩
      | succ n' =>
          subst protectedSymbols
          have hbsy : blockSymbols b = ∅ := Finset.subset_empty.mp hsymbols
          have hbfixed (η : SymbolId → SymbolId) : blockWithSymbols η b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          simp only [statementWithSymbols, hbfixed] at hbc
          cases hbc with
          | loop he hle hsub hvalid hbody hnot hback hOut =>
              injection he with hb'
              subst hb'
              subst Out
              rename_i Ξf Ωf Out_b
              have hsigf : ∀ α ∈ f_d.lifetimes, α ∈ Ξf.frozen :=
                fun α ha => hle.2.1 α (hsig α ha)
              have hwf := envSubtype_wellFormed hD hsub hw
              obtain ⟨ρe, hρe, hsubSource, hsubActual, hp⟩ :=
                ht.subtype ν₀ imported ∅ Ξ Ω_s Ωf (E.toBCWithSymbols ν)
                  hinj₀ himported hprepared hsig hw hsub (actual_source_wellFormed hinv ν) hb
              have hleActual := ht.context Ξ Ξf hsig hle
              have hvalidActual := ht.valid ν₀ Ξf (Ωf.substSymbols ρe) hinj₀
                (env_allValid_substSymbols ρe hvalid)
              obtain ⟨E₁, ν₁, hentry, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁⟩ :=
                source_loop_entry (imported ∪ ∅) hinv hinj hv hleActual hsubActual hvalidActual
              have hagree₁ : NamespaceAgrees (imported ∪ ∅) ν₀ ν₁ :=
                fun s hs => (ha₁ s hs).trans (hagree s hs)
              have hwρe := env_wellFormed_substSymbols ρe hwf
              obtain ⟨C, hbodyρ, hC⟩ := (renamedCheckingBodyMap ρe hD hρe.1).block
                hD hbody hsigf hwf (Ωf.substSymbols ρe) hwρe (.refl _)
              simp only [id_eq, hbfixed] at hbodyρ
              rw [← hbfixed ν₀] at hbodyρ
              obtain ⟨hstmtLower, hblockLower⟩ := hLower n' (by omega)
              obtain ⟨out, hebody, hresult⟩ := hblockLower b hinj₀ hn₁ hagree₁ himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp ht hty hf₀ hcs₀
                hsigf hwρe hi₁ (hb₁ ▸ BC.Env.LayoutEquivalent.refl _) hv₁
                (hsaved.trans hf₁) hbodyρ
              have hresult₀ := SourceResult.of_checkingFamily saved hD hinj₀ hρe.1 hC hresult
              have hroot := prepareCheckingMap_prepared hprepared
              simp only [Finset.image_empty, Finset.union_empty] at hroot
              cases hlift : out.lift with
              | some out' =>
                  have hfinal := SourceResult.recheck himported hroot (hresult₀.lift hlift)
                  refine ⟨out', .loopExit ?_ rfl hleActual hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift, hfinal.prepend hf₁⟩
                  simp only [BC.Statement.subst]
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Ξo Eo =>
                      obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe⟩ :=
                        hresult₀
                      cases o with
                      | abort => cases hrel
                      | state rs Ξs Ωs =>
                          obtain ⟨hr', hΞ, hΩ⟩ := hrel
                          subst rs
                          subst Ξo
                          obtain ⟨hsig', hw', hp'⟩ := hgood r Ξs Ωs rfl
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
                                  obtain ⟨hleBack, hsubBack⟩ := hback _ hmem _ _ rfl
                                  have hloop : BC.EvalStmt D f_d.tyVarCtx Ξs Ωs (.loop b)
                                      {q | ∃ p ∈ Out_b, p.lift = some q} :=
                                    .loop rfl hleBack hsubBack hvalid hbody hnot hback rfl
                                  have hwρh := env_wellFormed_substSymbols ρh hw'
                                  obtain ⟨Cloop, hloopρ, hCloop⟩ :=
                                    (renamedCheckingBodyMap ρh hD hρh.1).statement hD
                                      hloop hsig' hw' (Ωs.substSymbols ρh) hwρh (.refl _)
                                  simp only [id_eq, statementWithSymbols, hbfixed] at hloopρ
                                  have hcheck : BC.EvalStmt D f_d.tyVarCtx Ξs
                                      (Ωs.substSymbols ρh) (statementWithSymbols ν₀ (.loop b)) Cloop := by
                                    simpa only [statementWithSymbols, hbfixed] using hloopρ
                                  obtain ⟨out', heloop, hloopResult⟩ :=
                                    hstmtLower (.loop b) hinj₀ hμ hag himported
                                      (by simpa only [statementSymbols, hbsy] using
                                        (Finset.empty_subset ∅ : (∅ : Finset SymbolId) ⊆ ∅))
                                      rfl hp' ht hty hf₀ hcs₀ hsig' hwρh hisim.1 hΩ hframe.2
                                      ((hsaved.trans hf₁).trans hframe.1) hcheck
                                  have hfinal := SourceResult.recheck himported hroot
                                    (SourceResult.of_checkingFamily saved hD hinj₀ hρh.1
                                      hCloop hloopResult)
                                  refine ⟨out', .loopContinue ?_ rfl hleActual hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody heloop,
                                    hfinal.prepend (hf₁.trans hframe.1)⟩
                                  simp only [BC.Statement.subst]
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | call he =>
              cases he
  | call p f αs τs ops =>
      have hsempty : statementSymbols (.call p f αs τs ops) = ∅ :=
        Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)
      have hsyntax (η : SymbolId → SymbolId) :
          statementWithSymbols η (.call p f αs τs ops) = .call p f αs τs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.call p f αs τs ops) Out hinj₀ himported
        (by rw [hsempty]; exact Finset.empty_subset _) hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      rw [hsyntax ρ, source_call_namespace
        (fun s hs => hagree s (Finset.mem_union_left _ hs)) himported
        (source_call_arguments_wellFormed hbc) hsempty] at htarget
      have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
        fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : Γ₀.constraints ⊆ (liftContext Γ Ξ σ.applyLft).constraints :=
        fun c hc => Finset.mem_union_left _ (hcs₀ hc)
      simp only [BC.Statement.subst] at htarget ⊢
      obtain ⟨out, he, hi, hn, hframe⟩ :=
        hcall (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hty hf hcs hinv hv htarget
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => exact hn
        | state r Ξ' E' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      exact ⟨out, he, SourceResult.of_sim hρ hi hC hn₀ hframe⟩

/-- The source block chooses a prepared reorganization before its head. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (b : BC.Block) : SourceBlockLayoutFor D Δ Γ₀ n b := by
  intro Γ Ξ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
    hinv hb hv hsaved hbc
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, E', ν', hr, hi', hinj', hagree', hb', hv', hf'⟩,
            hs', hw', hp'⟩ :=
            ht.reorg ν₀ ν imported protectedSymbols _ _ _ _ E hinj₀ hinj hagree
              himported hprepared hprotectedEmpty hsig hw hinv hb hv hsaved hreorg
          have hresult := hlayout
          rw [← hb'] at hresult
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hi' hresult hv'
              (Set.mem_singleton _) hs' hw').prepend hf'⟩
      | seq he => cases he
  | cons s tail =>
      subst protectedSymbols
      have hs : statementSymbols s = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_left hsymbols)
      have hbsy : blockSymbols tail = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_right hsymbols)
      have hsfixed (η : SymbolId → SymbolId) : statementWithSymbols η s = s := by
        apply checking_statement_fixed
        intro t ht
        rw [hs] at ht
        exact (Finset.notMem_empty t ht).elim
      have hbfixed (η : SymbolId → SymbolId) : blockWithSymbols η tail = tail := by
        apply checking_block_fixed
        intro t ht
        rw [hbsy] at ht
        exact (Finset.notMem_empty t ht).elim
      simp only [blockWithSymbols, hsfixed, hbfixed] at hbc
      cases hbc with
      | empty he => cases he
      | seq he hreorg hhead htail hexit hOut =>
          injection he with heS heT
          subst heS
          subst heT
          subst Out
          rename_i Ξ₁ Ω₁ Out_s cont
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, E₁, ν₁, hr, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁⟩,
            hs₁, hw₁, hp₁⟩ :=
            ht.reorg ν₀ ν imported ∅ _ _ _ _ E hinj₀ hinj hagree
              himported hprepared rfl hsig hw hinv hb hv hsaved hreorg
          rw [← hb₁] at hlayout
          have hwρ := env_wellFormed_substSymbols ρ hw₁
          obtain ⟨C, hheadρ, hC⟩ := (renamedCheckingBodyMap ρ hD hρ.1).statement
            hD hhead hs₁ hw₁ (Ω₁.substSymbols ρ) hwρ (.refl _)
          simp only [id_eq, hsfixed] at hheadρ
          rw [← hsfixed ν₀] at hheadρ
          obtain ⟨out, hehead, hresult⟩ :=
            source_statement_step hD hcall hLower s hinj₀ hn₁ ha₁ himported
              (by simp only [hs, Finset.empty_subset]) rfl hp₁ ht hty hf₀ hcs₀
              hs₁ hwρ hi₁ hlayout hv₁ (hsaved.trans hf₁) hheadρ
          have hresult₀ := hresult.of_checkingFamily saved hD hinj₀ hρ.1 hC
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          by_cases hunit : out.isUnit
          · obtain ⟨Ξo, Eo, rfl⟩ := hunit
            obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe⟩ := hresult₀
            cases o with
            | abort => cases hrel
            | state r Ξs Ωs =>
                obtain ⟨hr', hΞ, hΩ⟩ := hrel
                subst r
                subst Ξo
                obtain ⟨hsig', hw', hp'⟩ := hgood .unit Ξs Ωs rfl
                have htail₀ := htail _ hmem Ξs Ωs rfl
                have hwρh := env_wellFormed_substSymbols ρh hw'
                obtain ⟨Ctail, htailρ, hCtail⟩ :=
                  (renamedCheckingBodyMap ρh hD hρh.1).block hD htail₀ hsig' hw'
                    (Ωs.substSymbols ρh) hwρh (.refl _)
                simp only [id_eq, hbfixed] at htailρ
                rw [← hbfixed ν₀] at htailρ
                obtain ⟨out', hetail, htailResult⟩ :=
                  source_block_step hD hcall hLower tail hinj₀ hμ hag himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
                    hsig' hwρh hisim.1 hΩ hframe.2
                    ((hsaved.trans hf₁).trans hframe.1) htailρ
                have hfinal := SourceResult.mono
                  (Out' := {q | ∃ p ∈ Out_s, q ∈ cont p})
                  (SourceResult.of_checkingFamily saved hD hinj₀ hρh.1 hCtail htailResult)
                  (fun q hq => ⟨.state .unit Ξs Ωs, hmem, hq⟩)
                have hfixed := SourceResult.recheck himported hroot hfinal
                refine ⟨out', .seqContinue ?_ hr hehead hetail,
                  hfixed.prepend (hf₁.trans hframe.1)⟩
                simp only [BC.Block.subst]
          · have hfinal := SourceResult.recheck himported hroot
              (SourceResult.sequence_exit hresult₀ hunit hexit)
            refine ⟨out, .seqExit (b_tail := BC.Block.subst σ tail) ?_ hr hehead hunit,
              hfinal.prepend hf₁⟩
            simp only [BC.Block.subst]
termination_by sizeOf b
decreasing_by
  remove_invImage_assumptions
  all_goals simp_all; omega

end

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementLayoutAt D Δ Γ₀ n ∧ SourceBlockLayoutAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      exact ⟨source_statement_step hD hcall ih, source_block_step hD hcall ih⟩

theorem source_statement_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n :=
  SourceStatementLayoutAt.exact (source_at_with_calls hD hcall.frozen n).1

theorem source_block_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall.frozen n).2

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
