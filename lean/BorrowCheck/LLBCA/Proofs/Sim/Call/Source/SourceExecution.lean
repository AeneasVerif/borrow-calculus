module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSymbolicSwitch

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

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement)
    (hBlocks : ∀ b : BC.Block, sizeOf b < sizeOf s →
      SourceBlockLayoutFor D Δ Γ₀ n b) : SourceStatementLayoutFor D Δ Γ₀ n s := by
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
      subst protectedSymbols
      have hparts : literalBranchSymbols branches = ∅ ∧ fallbackSymbols fallback = ∅ := by
        exact Finset.union_eq_empty.mp (Finset.subset_empty.mp hsymbols)
      have hfixed : statementWithSymbols ν₀ (.switch p branches fallback) =
          .switch p branches fallback := by
        apply checking_statement_fixed
        intro a ha
        exact (Finset.notMem_empty a (hsymbols ha)).elim
      rw [hfixed] at hbc
      cases hbc with
      | switch he hacc hlit hcover hbodies houts hfbody hfout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π τ_lit outs out_other
          obtain ⟨ty, rfl⟩ := literal_type_exists hlit
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            source_literalPlace_layout hinj hinv hacc_a hlayout
          by_cases hbranch : ∃ b, (lv, b) ∈ branches
          · obtain ⟨b, hmem⟩ := hbranch
            obtain ⟨i, hi, hbr⟩ := List.mem_iff_getElem.mp hmem
            have hget : branches[i]? = some (lv, b) := by
              simpa only [List.getElem?_eq_getElem hi] using congrArg some hbr
            have hbsy : blockSymbols b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using literal_branch_symbols hmem
            have hbfixed : blockWithSymbols ν₀ b = b := by
              apply checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbody := hbodies i (lv, b) hget
            rw [← hbfixed] at hbody
            have hsmall : sizeOf b < sizeOf (BC.Statement.switch p branches fallback) := by
              have hm := List.sizeOf_lt_of_mem hmem
              simp only [BC.Statement.switch.sizeOf_spec, Prod.mk.sizeOf_spec] at hm ⊢
              omega
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall hinj₀ hinj hagree himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                hsig hw hinv hb hv hsaved hbody
            refine ⟨out, .switchBranch (i := i)
              (branches := branches.map (fun br => (br.1, BC.Block.subst σ br.2)))
              (fallback := BC.Statement.substFallback σ fallback)
              ?_ hplace ?_ hebody, hresult.mono (houts i (lv, b) hget)⟩
            · simp only [BC.Statement.subst, substLitBranches_eq_map]
            · simp only [List.getElem?_map, hget, Option.map_some]
          · cases hfall : fallback with
            | none =>
                obtain ⟨⟨lit, b⟩, hmem, he⟩ := hcover hfall lv htype
                dsimp at he
                subst lit
                exact (hbranch ⟨b, hmem⟩).elim
            | some b =>
                have hnone : ∀ br ∈ branches, br.1 ≠ lv := by
                  rintro ⟨lit, body⟩ hm he
                  dsimp at he
                  subst lit
                  exact hbranch ⟨body, hm⟩
                have hbsy : blockSymbols b = ∅ := by
                  simpa only [hfall, fallbackSymbols] using hparts.2
                have hbfixed : blockWithSymbols ν₀ b = b := by
                  apply checking_block_fixed
                  intro a ha
                  rw [hbsy] at ha
                  exact (Finset.notMem_empty a ha).elim
                have hbody := hfbody b hfall
                rw [← hbfixed] at hbody
                have hsmall : sizeOf b < sizeOf (BC.Statement.switch p branches fallback) := by
                  rw [hfall]
                  simp only [BC.Statement.switch.sizeOf_spec, Option.some.sizeOf_spec]
                  omega
                obtain ⟨out, hebody, hresult⟩ :=
                  hBlocks b hsmall hinj₀ hinj hagree himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                    hsig hw hinv hb hv hsaved hbody
                refine ⟨out, .switchFallback
                  (branches := branches.map (fun br => (br.1, BC.Block.subst σ br.2)))
                  ?_ hplace ?_ hebody, hresult.mono (hfout b hfall)⟩
                · simp only [BC.Statement.subst, substLitBranches_eq_map,
                    substFallback_eq_map, Option.map_some]
                · intro br hm
                  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hm
                  exact hnone old hold
      | switchSymbolic he hacc hwriteTrue hwriteFalse htrue hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s Ω_true Ω_false b_true b_false Out_true Out_false
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          have hτ : τ_a = .symbolic s .bool := by
            cases hlayout with
            | refl he => exact he
            | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
            | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
            | adt he he' | cons he he' | bot he he' | ifThenElse he he' => cases he'
          subst hτ
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            source_symbolicPlace_tagged hinj hinv hacc_a
          have hnotImported₀ : s ∉ imported.image ν₀ :=
            source_guard_not_imported hprepared hacc
          have hnotImported : s_r ∉ imported :=
            physical_guard_not_imported hguard hagree hnotImported₀
          have hnotSaved : s_r ∉ saved.symbols := by
            intro hm
            exact hnotImported (himported (Finset.mem_union_left _ hm))
          have hselect : ∃ Ω_c Out_c,
              BC.EnvWrite Ω_s π (.lit (.val (.bool c))) Ω_c ∧
              BC.EvalBlock D f_d.tyVarCtx Ξ (Ω_c.expandSymb s c)
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, _, hwriteTrue, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, _, hwriteFalse, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Ω_c, Out_c, hwr_s, hbody, hsub⟩ := hselect
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbols f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν₀ := by
            apply BC.Value.substSymbols_congr
            intro t ht
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ t).mpr
              (Or.inr ⟨a, ha, ht⟩)
          have havoid : ∀ a ∈ f_d.tyVarCtx.names,
              s ∉ ((σ.applyTy a).substSymbols ν₀).symbols := by
            intro a ha hm
            rw [BC.Value.symbols_substSymbols] at hm
            obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hm
            apply hnotImported₀
            refine Finset.mem_image.mpr ⟨t, himported (Finset.mem_union_right _ ?_), hts⟩
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ t).mpr
              (Or.inr ⟨a, ha, ht⟩)
          obtain ⟨Ω_a, hwr_a, hlayout_a, hw_c⟩ :=
            source_literal_write ν₀ σ η himages hD hw hacc hb hwr_s
          obtain ⟨E', href, hi', himage, hagreeE, hframes, hvars⟩ :=
            symbolic_switch_branch_state hD hinj hinv hrawAccess hplace hwr_a
          rw [hguard] at himage
          have hb' : BC.Env.LayoutEquivalent D ((E'.expandSymb s_r c).toBCWithSymbols ν)
              (instantiateEnvWithSymbols ν₀ σ (Ω_c.expandSymb s c)) := by
            rw [himage, instantiateEnvWithSymbols_expandSymb c havoid hw_c]
            exact hlayout_a.expandSymb s c
          have hw' := BC.Env.expandSymb_wellFormed hD s c hw_c
          have hsubset : (Ω_c.expandSymb s c).symbols ⊆ Ω_s.symbols :=
            (BC.Env.symbols_expandSymb_subset s c Ω_c).trans
              (envWrite_symbols_subset hwr_s
                (by simp only [BC.Value.symbols, Finset.empty_subset]))
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolId).image ν₀) (Ω_c.expandSymb s c) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hguardsOut : ∀ q ∈ E'.outFrames.bindings, q.2.GuardsAgree s_r c :=
            fun q hq => hagreeE.outFrames hq
          have hsaved' : FrameTransport saved (E'.expandSymb s_r c).outFrames := by
            rw [Env.expandSymb_outFrames]
            exact (hsaved.trans hframes).expandSymb
              (fun q hq hm => hnotSaved (Env.symbols_of_mem hq
                (Value.toBC_symbols_subset q.2 hm))) hguardsOut
          have hf' : FrameTransport E.outFrames (E'.expandSymb s_r c).outFrames := by
            rw [Env.expandSymb_outFrames]
            exact hframes.expandSymb (hsaved.toBC_symbols_not_mem hnotSaved) hguardsOut
          have hmem : (BC.Literal.Val.bool c, if c then b_true else b_false) ∈
              [(BC.Literal.Val.bool true, b_true), (.bool false, b_false)] := by
            cases c with
            | true => exact List.mem_cons_self ..
            | false => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          have hbsy : blockSymbols (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using literal_branch_symbols hmem
          have hbfixed : blockWithSymbols ν₀ (if c then b_true else b_false) =
              (if c then b_true else b_false) := by
            apply checking_block_fixed
            intro a ha
            rw [hbsy] at ha
            exact (Finset.notMem_empty a ha).elim
          rw [← hbfixed] at hbody
          have hsmall : sizeOf (if c then b_true else b_false) <
              sizeOf (BC.Statement.switch p
                [(.bool true, b_true), (.bool false, b_false)] none) := by
            have hm := List.sizeOf_lt_of_mem hmem
            simp only [BC.Statement.switch.sizeOf_spec, Prod.mk.sizeOf_spec] at hm ⊢
            omega
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks _ hsmall hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' hb' (hvars Γ₀ hv) hsaved' hbody
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot (hresult.mono hsub)
          have hsubst : BC.Block.subst σ (if c then b_true else b_false) =
              if c then BC.Block.subst σ b_true else BC.Block.subst σ b_false := by
            cases c with
            | true => rfl
            | false => rfl
          rw [hsubst] at hebody
          refine ⟨out, .switchSymbolic ?_ hrawAccess hplace href hebody, hfinal.prepend hf'⟩
          simp only [BC.Statement.subst, substLitBranches_eq_map, List.map_cons, List.map_nil,
            substFallback_eq_map, Option.map_none]
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | loop he | call he => cases he
  | «match» p branches =>
      subst protectedSymbols
      have hmatch : statementWithSymbols ν₀ (.match p branches) = .match p branches := by
        apply checking_statement_fixed
        intro t ht
        exact (Finset.notMem_empty t (hsymbols ht)).elim
      rw [hmatch] at hbc
      cases hbc with
      | matchCons he hacc hget hbody hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T c τs υs b l Out_b
          have hmem := List.mem_of_getElem? hget
          have hbsy : blockSymbols b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbols hmem).trans hsymbols)
          have hbfixed : blockWithSymbols ν₀ b = b := by
            apply checking_block_fixed
            intro t ht
            rw [hbsy] at ht
            exact (Finset.notMem_empty t ht).elim
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          obtain ⟨cons, αs, τs', vs, π_v, hplace⟩ :=
            source_matchPlace_cons hinj hinv hacc_a hlayout
          rw [← hbfixed] at hbody
          have hsmall : sizeOf b < sizeOf (BC.Statement.match p branches) := by
            have hm := List.sizeOf_lt_of_mem hmem
            simp only [BC.Statement.match.sizeOf_spec, Prod.mk.sizeOf_spec] at hm ⊢
            omega
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
              hsig hw hinv hb hv hsaved hbody
          refine ⟨out, .match (l := l)
            (branches := branches.map (fun br => (br.1, BC.Block.subst σ br.2)))
            ?_ hplace ?_ (.refl rfl) hebody,
            hresult.mono hout⟩
          · simp only [BC.Statement.subst, substCtorBranches_eq_map]
          · simp only [List.getElem?_map, hget, Option.map_some]
      | matchAdt he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T αs ts T_d Ωs outs
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          obtain ⟨ts_a, hlen, rfl, hargs⟩ := hlayout.adt_right
          obtain ⟨c, cons, αs', τs', vs, π_v, hc, hplace, hbranch⟩ :=
            source_match_folded (imported ∪ ∅) hD hinj hinv hv hacc_a hdecl
          obtain ⟨br, hmem, htag⟩ := hcover c hc
          obtain ⟨l, hl, hbr⟩ := List.mem_iff_getElem.mp hmem
          have hget : branches[l]? = some br := by
            simpa only [List.getElem?_eq_getElem hl] using congrArg some hbr
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbols f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν₀ := by
            apply BC.Value.substSymbols_congr
            intro s hs
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ s).mpr
              (Or.inr ⟨a, ha, hs⟩)
          have hwrite := hwrites l br hget
          rw [htag] at hwrite
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_folded_branch ν₀ σ η himages hD hdecl hc hw hacc
              (envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_a)
              hlen hargs hb hwrite
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf'⟩ := hbranch Ω_a' hwrite_a
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs l).symbols ⊆ Ω_s.symbols :=
            envWrite_symbols_subset hwrite
              ((source_unfold_symbols_subset hD hdecl hc (envAccess_wellFormed hw hacc)).trans
                (envRead_symbols_subset (envAccess_read hacc)))
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolId).image ν₀) (Ωs l) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbols br.2 = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbols hmem).trans hsymbols)
          have hbfixed : blockWithSymbols ν₀ br.2 = br.2 := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : sizeOf br.2 < sizeOf (BC.Statement.match p branches) := by
            have hsmallpair := List.sizeOf_lt_of_mem hmem
            cases br with
            | mk tag b =>
                simp only [BC.Statement.match.sizeOf_spec, Prod.mk.sizeOf_spec] at hsmallpair ⊢
                omega
          have hbody := hbodies l br hget
          rw [← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks br.2 hsmall hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (hb'.trans hlayout_a) hv' (hsaved.trans hf') hbody
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout l br hget))
          refine ⟨out, .match (l := l)
            (branches := branches.map (fun br => (br.1, BC.Block.subst σ br.2)))
            ?_ hplace ?_ (href.toRaw hD hinv) hebody, hfinal.prepend hf'⟩
          · simp only [BC.Statement.subst, substCtorBranches_eq_map]
          · simp only [List.getElem?_map, hget, Option.map_some, htag]
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he => cases he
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
    (hD : D.WellFormed)
    (b : BC.Block)
    (hStatements : ∀ s : BC.Statement, sizeOf s < sizeOf b →
      SourceStatementLayoutFor D Δ Γ₀ n s)
    (hBlocks : ∀ tail : BC.Block, sizeOf tail < sizeOf b →
      SourceBlockLayoutFor D Δ Γ₀ n tail) : SourceBlockLayoutFor D Δ Γ₀ n b := by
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
            hStatements s (by simp; omega) hinj₀ hn₁ ha₁ himported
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
                  hBlocks tail (by simp; omega) hinj₀ hμ hag himported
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

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementLayoutAt D Δ Γ₀ n ∧ SourceBlockLayoutAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hsyntax (k : Nat) :
          (∀ s : BC.Statement, sizeOf s = k → SourceStatementLayoutFor D Δ Γ₀ n s) ∧
          (∀ b : BC.Block, sizeOf b = k → SourceBlockLayoutFor D Δ Γ₀ n b) := by
        induction k using Nat.strong_induction_on with
        | h k ihsyntax =>
            constructor
            · intro s hs
              exact source_statement_step hD hcall ih s
                (fun b hb => (ihsyntax (sizeOf b) (hb.trans_eq hs)).2 b rfl)
            · intro b hb
              exact source_block_step hD b
                (fun s hs => (ihsyntax (sizeOf s) (hs.trans_eq hb)).1 s rfl)
                (fun tail ht => (ihsyntax (sizeOf tail) (ht.trans_eq hb)).2 tail rfl)
      exact ⟨fun s => (hsyntax (sizeOf s)).1 s rfl,
        fun b => (hsyntax (sizeOf b)).2 b rfl⟩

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
