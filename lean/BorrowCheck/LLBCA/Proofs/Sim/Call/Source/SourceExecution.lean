module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchRevealCallee
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSymbolicSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtr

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
  case cons => intro T n τs ops ih; simpa only [operandSymbols] using ih ∅
  case nil => intro acc; rfl
  case cons =>
    intro op ops ih ihs acc
    simp only [List.foldl_cons, ih, Finset.union_empty, ihs]

private theorem source_loop_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx} {Γf : BC.LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {Ωf : BC.Env}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (hle : BC.LftCtx.Le Γ Γf)
    (hsub : BC.EnvSubtype D Δ.toBC Γ (E.toBCWithSymbols ν) Ωf)
    (hvalid : BC.Env.AllValidLifetimes Γf Ωf)
    (havoid : ∀ p ∈ Ωf.bindings, ∀ z ∈ Γ.hidden, z ∉ p.2.lifetimes)
    (hΓfH : Γ.hidden ∩ Γf.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γf.constraints → α ∉ Γ.hidden ∧ β ∉ Γ.hidden) :
    ∃ E' ν', EnvSubtype D Δ Γ E E' ∧ Env.SimInvariant D Δ (Γ.loopCtx Γf) [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧ E'.toBCWithSymbols ν' = Ωf ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hsub
  have hs₀ := envSubtype_renameSymbols η.symm hi.core.wellFormedAndLive.declsWf
    (actual_source_wellFormed hi η) hsub
  rw [toBCWithSymbols_perm_pullback] at hs₀
  have hvalid₀ := env_allValid_substSymbols η.symm hvalid
  have havoid₀ : ∀ p ∈ (Ωf.substSymbols η.symm).bindings, ∀ z ∈ Γ.hidden,
      z ∉ p.2.lifetimes := by
    intro p hp z hz hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    rw [bcValue_lifetimes_substSymbols] at hm
    exact havoid q hq z hz hm
  obtain ⟨E', hs, hi', hb, hout, hv'⟩ :=
    loop_entry_realization hi hv hle hs₀ hvalid₀ havoid₀ hΓfH
  refine ⟨E', η, hs, hi', η.injective, hagree, ?_, hv', ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · rw [hout]
    exact .refl _

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement)
    (hBlocks : ∀ b : BC.Block, BC.Statement.blockRank b < BC.Statement.rank s →
      SourceBlockLayoutFor D Δ Γ₀ n b) : SourceStatementLayoutFor D Δ Γ₀ n s := by
  intro Γ Ξ f_d σ saved E ν₀ ν imported protectedSymbols Kt Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
    hinv hb hv hK hpool hsaved hbc
  have hΓh : Γ.hidden ⊆ Γ.live := ht.hiddenLive
  have hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden := ht.substHidden
  have hΓw : Γ.HiddenCtxWf := hinv.hiddenCtxWf.of_lift hΓh
  have hwL : ∀ Ξ₁ : BC.LftCtx, (Γ.lift Ξ₁ σ.applyLft).HiddenCtxWf :=
    fun Ξ₁ => LftCtx.lift_hiddenCtxWf hΓw hσhid Ξ₁
  have hliftBC : (Γ.lift Ξ σ.applyLft).toBC = liftContext Γ.toBC Ξ σ.applyLft :=
    LftCtx.lift_toBC hΓw hσhid Ξ
  have haccR : ∀ {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path},
      (∀ β, k ≠ .deref β) →
      BC.EnvAccess (liftContext Γ.toBC Ξ σ.applyLft) (E.toBCWithSymbols ν) p k τ π →
      BC.EnvAccess (Γ.lift Ξ σ.applyLft).toLftCtx (E.toBCWithSymbols ν) p k τ π := by
    intro p k τ π hk ha
    rw [← hliftBC] at ha
    exact ((hwL Ξ).envAccess ha (hinv.toBC_avoids ν) (CapaAvoids.of_ne_deref hk)).1
  have hρ := prepareCheckingMap_prepared hprepared
  have hfixed := preparedCheckingMap_env hρ
    (Finset.subset_union_left : Ω_s.symbols ⊆ Ω_s.symbols ∪ protectedSymbols.image ν₀)
  have hstate (r : BC.Result) (hm : BC.Outcome.state r Ξ Ω_s ∈ Out) :
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Kt saved Out
        (.state r (Γ.lift Ξ σ.applyLft) E) := by
    apply source_state_result (Ω_s := Ω_s) hρ hinj hagree
    · simpa only [hfixed] using hprepared
    · exact hinv
    · simpa only [hfixed] using hb
    · exact hv
    · exact hm
    · exact hsig
    · exact hw
    · exact hΓh
    · exact hσhid
    · exact hsaved
  cases s with
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, _, hρ, trivial, trivial, trivial, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact ⟨_, .nop rfl rfl, hstate .unit (Set.mem_singleton _)⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact ⟨_, .return rfl rfl, hstate .return (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .break rfl rfl, hstate (.break m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact ⟨_, .continue rfl rfl, hstate (.continue m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
          cases he
  | assign p rv =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.assign p rv) Out hinj₀ himported rfl
        (fun a ha => (Finset.notMem_empty a (hprotectedEmpty ▸ hsymbols ha)).elim)
        hprotectedEmpty hprepared
        (by simpa only [statementWithSymbols, rvalueWithSymbols_eq_self] using hbc) hsig hw
        (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self,
        instantiateStatementWithSymbols, instantiateRvalueWithSymbols_eq_subst] at htarget
      have hf : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen :=
        fun α ha => Finset.mem_union_left _ (Finset.mem_union_right _ (hf₀ ha))
      have hcs : ∀ c ∈ Γ₀.constraints,
          BC.LftLe (Γ.lift Ξ σ.applyLft).toLftCtx (some c.shorter) (some c.longer) :=
        fun c hc => .assum (LftCtx.lift_caller_constraint (hcs₀ hc))
      have hrvsym : RvalueFnArgsSymbolFree (rv.subst σ) :=
        rvalueFnArgsSymbolFree_subst ht.argsSymbolFree
          (RvalueFnArgsSymbolFree.of_symbols (Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)))
      rcases assign_sim_framed_extending_namespace hinj (imported ∪ protectedSymbols)
          hf hcs hty hrvsym rfl hinv hv
          (by
            rw [hliftBC]
            simpa only [statementWithSymbols, rvalueWithSymbols_eq_self] using htarget) with
        ⟨η, E', hη, he, hi, hm, hout, hv'⟩ | habort
      swap
      · exact ⟨.abort, habort, _, hρ, trivial, trivial, trivial, trivial⟩
      have hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C
          (.state .unit (Γ.lift Ξ σ.applyLft) E') := by
        refine ⟨η, η.injective, ?_, hm⟩
        intro s hs
        exact (hη s hs).trans (hagree s hs)
      have hframe : OutcomeFrame Γ₀ E
          (.state .unit (Γ.lift Ξ σ.applyLft) E') := by
        exact ⟨hout, hv'⟩
      exact ⟨_, he, SourceResult.of_sim hρ hi hC hn (hframe.toSource hsaved)
        OutcomeHidden.lift_self⟩
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.free p) Out hinj₀ himported rfl
        (by simp only [statementSymbols, Finset.empty_subset])
        hprotectedEmpty hprepared hbc hsig hw (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, instantiateStatementWithSymbols] at htarget
      suffices hrun : ∃ out,
          EvalStmt D Δ (Γ.lift Ξ σ.applyLft) E n (.free p) out ∧
          Outcome.Sim D Δ C out ∧
          Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out ∧
          OutcomeFrame Γ₀ E out ∧ OutcomeHidden Γ out by
        obtain ⟨out, he, hi, hn, hf, hh⟩ := hrun
        exact ⟨out, he, SourceResult.of_sim hρ hi hC hn (hf.toSource hsaved) hh⟩
      cases htarget with
      | free he hacc hdrop hcompat hwr hOut =>
          injection he with hp
          subst hp
          subst C
          rename_i τ π τ_b Ω_r'
          rw [← hliftBC] at hacc hdrop
          obtain ⟨haccR', hτ⟩ := (hwL Ξ).envAccess hacc (hinv.toBC_avoids ν)
            (CapaAvoids.of_ne_deref (by simp))
          have hτwc := bcEnvAccess_wellFormedL_closed
            (by simpa only [Env.consAnonList_nil] using
              hinv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL ν) haccR'
          have hdropR := (hwL Ξ).forgettable hD hdrop (BC.Value.WellFormedL.box_iff.mp hτwc.1)
            hτwc.2 (fun z hz hm => hτ z hz (by simpa only [BC.Value.lifetimes] using hm))
            BC.LftSet.lifetimes_empty
          obtain ⟨E', heval, hinv', himage, hframes, hv'⟩ :=
            free_realization_of_namespace hinj hinv hv haccR' hdropR hcompat hwr
          have hmem : BC.Outcome.state .unit (Γ.lift Ξ σ.applyLft).toBC
              (E'.toBCWithSymbols ν) ∈
              ({BC.Outcome.state .unit (liftContext Γ.toBC Ξ σ.applyLft) Ω_r'} :
                Set BC.Outcome) := by
            simp only [hliftBC, Set.mem_singleton_iff, himage]
          refine ⟨_, heval, ⟨rfl, hinv', ν, hinj, hmem⟩,
            ⟨ν, hinj, hagree, hmem⟩, ⟨?_, hv'⟩, OutcomeHidden.lift_self⟩
          rw [hframes]
          exact FrameTransport.refl _
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he | call he | callPtr he =>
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
            source_literalPlace_layout hinj hinv (haccR (fun _ h => by cases h) hacc_a) hlayout
          by_cases hbranch : lv ∈ branches
          · obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hbranch
            have hbsy : blockSymbols b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using literal_branch_symbols hget
            have hbfixed : blockWithSymbols ν₀ b = b := by
              apply checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbody := hbodies lv b hget
            rw [← hbfixed] at hbody
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.switch p branches fallback) :=
              BC.Statement.blockRank_lt_switch_branch hget
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall hinj₀ hinj hagree himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                hsig hw hinv (.inl hb) hv hK hpool hsaved hbody
            refine ⟨out, .switchBranch
              (branches := branches.map (BC.Block.subst σ))
              (fallback := BC.Statement.substFallback σ fallback)
              ?_ hplace ?_ hebody, hresult.mono (houts lv b hget)⟩
            · simp only [BC.Statement.subst, substLitBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          · cases hfall : fallback with
            | none => exact (hbranch (hcover hfall lv htype)).elim
            | some b =>
                have hbsy : blockSymbols b = ∅ := by
                  simpa only [hfall, fallbackSymbols] using hparts.2
                have hbfixed : blockWithSymbols ν₀ b = b := by
                  apply checking_block_fixed
                  intro a ha
                  rw [hbsy] at ha
                  exact (Finset.notMem_empty a ha).elim
                have hbody := hfbody b hfall
                rw [← hbfixed] at hbody
                have hsmall : BC.Statement.blockRank b <
                    BC.Statement.rank (BC.Statement.switch p branches fallback) := by
                  rw [hfall]
                  exact BC.Statement.blockRank_lt_switch_fallback p branches b
                obtain ⟨out, hebody, hresult⟩ :=
                  hBlocks b hsmall hinj₀ hinj hagree himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                    hsig hw hinv (.inl hb) hv hK hpool hsaved hbody
                refine ⟨out, .switchFallback
                  (branches := branches.map (BC.Block.subst σ))
                  ?_ hplace ?_ hebody, hresult.mono (hfout b hfall)⟩
                · simp only [BC.Statement.subst, substLitBranches_eq_map,
                    substFallback_eq_map, Option.map_some]
                · exact hbranch
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          rw [BC.Env.Expand.eq_expandFn hexp_true] at htrue
          rw [BC.Env.Expand.eq_expandFn hexp_false] at hfalse
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          have hτ : τ_a = .symbolic s .bool := by
            cases hlayout with
            | refl he => exact he
            | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
            | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
            | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he' => cases he'
          subst hτ
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            source_symbolicPlace_tagged hinj hinv (haccR (fun _ h => by cases h) hacc_a)
          have hnotImported₀ : s ∉ imported.image ν₀ :=
            source_guard_not_imported hprepared hacc
          have hnotImported : s_r ∉ imported :=
            physical_guard_not_imported hguard hagree hnotImported₀
          have hnotSaved : s_r ∉ saved.symbols := by
            intro hm
            exact hnotImported (himported (Finset.mem_union_left _ hm))
          have hselect : ∃ Out_c,
              BC.EvalBlock D f_d.tyVarCtx Ξ (Ω_s.expandFn s c)
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Out_c, hbody, hsub⟩ := hselect
          have havoid : ∀ a ∈ f_d.tyVarCtx.names,
              s ∉ ((σ.applyTy a).substSymbols ν₀).symbols := by
            intro a ha hm
            rw [BC.Value.symbols_substSymbols] at hm
            obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hm
            apply hnotImported₀
            refine Finset.mem_image.mpr ⟨t, himported (Finset.mem_union_right _ ?_), hts⟩
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbols) f_d.typeVars ∅ t).mpr
              (Or.inr ⟨a, ha, ht⟩)
          obtain ⟨hi', himage, hagreeE, hvars⟩ :=
            symbolic_switch_branch_state hinj hinv hplace
          rw [hguard] at himage
          have hb' : BC.Env.LayoutEquivalent D
              ((E.expandFn s_r c).toBCWithSymbols ν)
              (instantiateEnvWithSymbols ν₀ σ (Ω_s.expandFn s c)) := by
            rw [himage, instantiateEnvWithSymbols_expand c havoid hw]
            exact hb.expandFn s c
          have hw' := BC.Env.expand_wellFormed hD s c hw
          have hsubset : (Ω_s.expandFn s c).symbols ⊆ Ω_s.symbols :=
            BC.Env.symbols_expand_subset s c _
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolId).image ν₀) (Ω_s.expandFn s c) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hguardsOut : ∀ q ∈ E.outFrames.bindings, q.2.GuardsAgree s_r c :=
            fun q hq => hagreeE.outFrames hq
          have hnotOut := hsaved.toBC_symbols_not_mem hnotSaved
          have hf' : FrameTransport E.outFrames (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            exact (FrameTransport.refl _).expandFn hnotOut hguardsOut
          have hsaved' : SavedFrame Γ.toBC.live Kt saved (E.expandFn s_r c).outFrames :=
            hsaved.trans hf'
          have hget_c : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
            cases c with
            | true => exact hget_true
            | false => exact hget_false
          have hbsy : blockSymbols (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using literal_branch_symbols hget_c
          have hbfixed : blockWithSymbols ν₀ (if c then b_true else b_false) =
              (if c then b_true else b_false) := by
            apply checking_block_fixed
            intro a ha
            rw [hbsy] at ha
            exact (Finset.notMem_empty a ha).elim
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank (if c then b_true else b_false) <
              BC.Statement.rank (BC.Statement.switch p branches none) :=
            BC.Statement.blockRank_lt_switch_branch hget_c
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks _ hsmall hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (.inl hb') (hvars Γ₀ hv) hK hpool hsaved' hbody
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot (hresult.mono hsub)
          have hsubst : BC.Block.subst σ (if c then b_true else b_false) =
              if c then BC.Block.subst σ b_true else BC.Block.subst σ b_false := by
            cases c with
            | true => rfl
            | false => rfl
          rw [hsubst] at hebody
          refine ⟨out, .switchSymbolic (branches := branches.map (BC.Block.subst σ))
            (b_true := BC.Block.subst σ b_true) (b_false := BC.Block.subst σ b_false)
            ?_ ?_ ?_ ?_ hrawAccess hplace
            (Env.Expand.expandFn _ _ E (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
            hebody, hfinal⟩
          · simp only [BC.Statement.subst, substLitBranches_eq_map,
              substFallback_eq_map, Option.map_none]
          · rw [BC.PartialMap.map_dom]
            exact hdom
          · exact BC.PartialMap.getElem?_map_of_getElem? hget_true
          · exact BC.PartialMap.getElem?_map_of_getElem? hget_false
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | loop he | call he | callPtr he => cases he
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
          rename_i π T c τs υs b Out_b
          have hbsy : blockSymbols b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbols hget).trans hsymbols)
          have hbfixed : blockWithSymbols ν₀ b = b := by
            apply checking_block_fixed
            intro t ht
            rw [hbsy] at ht
            exact (Finset.notMem_empty t ht).elim
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          obtain ⟨cons, αs, τs', vs, ηs, τ_h_0?, π_v, hplace⟩ :=
            source_matchPlace_cons hinj hinv (haccR (fun _ h => by cases h) hacc_a) hlayout
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
              hsig hw hinv (.inl hb) hv hK hpool hsaved hbody
          refine ⟨out, .match
            (branches := branches.map (BC.Block.subst σ))
            ?_ .refl hplace ?_ (.refl rfl) hebody,
            hresult.mono hout⟩
          · simp only [BC.Statement.subst, substCtorBranches_eq_map]
          · exact BC.PartialMap.getElem?_map_of_getElem? hget
      | matchAdt he hacc hdecl hbounds hcover hfreshγ hΓs hnoShared hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d αs γs Γs Ωs outs
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbols] at hacc_a hlayout
          have hαs : (αs.map BC.LftVar.ofOpt).map (Option.map (BC.LftVar.rename σ.applyLft)) =
              (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro a _
            exact BC.LftVar.map_rename_ofOpt _ a
          rw [hαs] at hlayout
          obtain ⟨ts_a, hlen, rfl, hargs⟩ := hlayout.adt_right
          obtain ⟨c, cons, αs', τs', vs, ηs, τ_h_0?, π_v, hc, hplace, hbranch⟩ :=
            source_match_folded (imported ∪ ∅) hD hinj hinv hv (haccR (fun _ h => by cases h) hacc_a) hdecl
          obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp (hcover c hc)
          by_cases hex : T_d.ctorExists c = []
          swap
          · have hfreshc := hfreshγ c b hget
            have hγΞ : ∀ y ∈ γs c, y ∉ Ξ.lifetimes := fun y hy hm =>
              Finset.notMem_empty y (hfreshc.2.2 ▸
                Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy, hm⟩)
            have hγoff : ∀ y ∈ γs c, y ∉ f_d.lifetimes := fun y hy hs => hγΞ y hy (by
              simp only [BC.LftCtx.lifetimes, Finset.mem_union]
              exact Or.inl (Or.inr (hsig y hs)))
            have hθG : ∀ y ∈ γs c, σ.applyLft y ∉ (Γ.lift Ξ σ.applyLft).live := by
              intro y hy hl
              by_cases hh : σ.applyLft y ∈ Γ.hidden
              · exact hσhid y hh
              · have hv : σ.applyLft y ∈ (Γ.lift Ξ σ.applyLft).toBC.live :=
                  LftCtx.mem_toBC_live hl hh
                rw [hliftBC] at hv
                rcases (liftContext_live _ _ _ _).mp hv with hv | ⟨β, hβ, he⟩
                · exact (ht.substFresh y (hγoff y hy)).2.1 hv
                · have hβy := (ht.substFresh y (hγoff y hy)).1 β he
                  subst hβy
                  exact hγΞ β hy (by
                    simp only [BC.LftCtx.lifetimes, Finset.mem_union]
                    exact Or.inl (Or.inl hβ))
            have hθ : BC.Fresh (T_d.ctorExists c).length ((γs c).map σ.applyLft)
                (Γ.lift Ξ σ.applyLft).live := by
              refine ⟨by rw [List.length_map]; exact hfreshc.1, ?_, ?_⟩
              · exact hfreshc.2.1.map_on fun x _ y hy he =>
                  (ht.substFresh y (hγoff y hy)).1 x he
              · refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
                obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hz
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₁)
                exact hθG y hy h₂
            have hθsaved : ∀ x ∈ (γs c).map σ.applyLft, x ∉ saved.lifetimeSet := by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact (ht.substFresh y (hγoff y hy)).2.2
            have hns : BC.EnvNoShared (E.toBCWithSymbols ν) π :=
              bcEnvNoShared_layoutEquivalent hb
                (bcEnvNoShared_instantiate ν₀ σ (hnoShared c b hget hex))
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
            have hwrite := hwrites c b hget
            obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
              source_folded_branch ν₀ σ η himages hD (fun x _ => ht.closed x) hdecl hc hw hacc
                (envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_a)
                hlen hargs hb hwrite
            have hlist : ((γs c).map some).map (Option.map σ.applyLft) =
                ((γs c).map σ.applyLft).map some := by
              simp only [List.map_map, Function.comp_def, Option.map_some]
            rw [hlist] at hwrite_a
            have hf : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen :=
              fun α ha => Finset.mem_union_left _ (Finset.mem_union_right _ (hf₀ ha))
            obtain ⟨Γ₁, E₁, E', η', hreorg, ⟨cons₁, αs₁, τs₁, vs₁, τ₁, hplace₁⟩, hrefine, hi',
                hη', hagree', hlay, hv', hframe', hseal₁, hhid₁, hlive₁, hfrozen₁, hcons₁⟩ :=
              callee_match_reveal (imported ∪ ∅) hD hinj hinv rfl hv hf
                (fun x hx => by rw [hliftBC]; exact (liftContext_live _ _ _ _).mpr (Or.inl hx))
                hK hsaved (by rw [hliftBC]; exact hacc_a) hdecl hc hex hplace hns hθ hθsaved
                hwrite_a
            -- the revealed context is the callee context of a caller variant
            have hHΓ' : ∀ x ∈ Γ.hidden \ ηs.toFinset, x ∉ Γ.toBC.live := fun x hx =>
              hΓw.hidden_not_toBC_live x (Finset.mem_sdiff.mp hx).1
            have hσ' : ∀ α, σ.applyLft α ∉ Γ.hidden \ ηs.toFinset := fun α h =>
              hσhid α (Finset.mem_sdiff.mp h).1
            have hvar := CallerVariant.ofBCHidden (Γ₀ := Γ₀) hHΓ' hσ'
            obtain ⟨hlE, hfE, hcE⟩ := liftContext_extend_nil Γ.toBC Ξ σ.applyLft (γs c)
            have hΓ₁eq : Γ₁ = (LftCtx.ofBCHidden Γ.toBC (Γ.hidden \ ηs.toFinset)).lift
                (Ξ.extend (γs c) []) σ.applyLft := by
              refine LftCtx.eq_lift_of_toBC hvar.hiddenCtxWf hσ' hi'.hiddenCtxWf hseal₁ hhid₁ ?_
              rw [hvar.toBC]
              apply bcLftCtx_ext
              · rw [hlive₁, hliftBC, hlE]
                congr 1
                ext z
                simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
              · rw [hfrozen₁, hliftBC, hfE]
              · rw [hcons₁, hliftBC, hcE]
            have hf₀' : Γ₀.frozen ⊆ (LftCtx.ofBCHidden Γ.toBC (Γ.hidden \ ηs.toFinset)).frozen := by
              rw [hvar.frozen_eq hΓw]
              exact hf₀
            have hcs₀' : Γ₀.constraints ⊆
                (LftCtx.ofBCHidden Γ.toBC (Γ.hidden \ ηs.toFinset)).constraints := by
              rw [hvar.constraints_eq hΓw]
              exact hcs₀
            have hsig' : ∀ α ∈ f_d.lifetimes, α ∈ (Ξ.extend (γs c) []).frozen := by
              rw [(bcLftCtx_extend_nil_eq Ξ (γs c)).2.1]
              exact hsig
            rw [hΓ₁eq] at hi'
            have hagree'' : NamespaceAgrees (imported ∪ ∅) ν₀ η' :=
              fun s hs => (hagree' s hs).trans (hagree s hs)
            have hsubset : (Ωs c).symbols ⊆ Ω_s.symbols :=
              envWrite_symbols_subset hwrite
                ((source_unfold_symbols_subset hD hdecl hc).trans
                  (envRead_symbols_subset (envAccess_read hacc)))
            have hp' : PreparedSourceNamespace (imported.image ν₀)
                ((∅ : Finset SymbolId).image ν₀) (Ωs c) := by
              unfold PreparedSourceNamespace at hprepared ⊢
              exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
            have hbsy : blockSymbols b = ∅ :=
              Finset.subset_empty.mp ((constructor_branch_symbols hget).trans hsymbols)
            have hbfixed : blockWithSymbols ν₀ b = b := by
              apply checking_block_fixed
              intro s hs
              rw [hbsy] at hs
              exact (Finset.notMem_empty s hs).elim
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.match p branches) :=
              BC.Statement.blockRank_lt_match_branch hget
            have hbody := hbodies c b hget
            rw [hΓs c b hget] at hbody
            rw [← hbfixed] at hbody
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall hinj₀ hη' hagree'' himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp' (ht.variant hvar) hty hf₀'
                hcs₀' hsig' hw' hi' (.inl (hlay.trans hlayout_a)) hv'
                (fun x hx => hK x (Finset.mem_sdiff.mp hx).1) hpool
                (by rw [hvar.toBC]; exact hframe') hbody
            rw [← hΓ₁eq] at hebody
            have hroot := prepareCheckingMap_prepared hprepared
            simp only [Finset.image_empty, Finset.union_empty] at hroot
            have hfinal := SourceResult.recheck himported hroot
              ((hresult.mono (hout c b hget)).of_variant hvar.toBC
                (fun x hx => .inl (Finset.mem_sdiff.mp hx).1))
            refine ⟨out, .match
              (branches := branches.map (BC.Block.subst σ))
              ?_ hreorg hplace₁ ?_ hrefine hebody, hfinal⟩
            · simp only [BC.Statement.subst, substCtorBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          have hγc : γs c = [] := by
            have h := (hfreshγ c b hget).1
            rw [hex] at h
            exact List.eq_nil_of_length_eq_zero h
          have hΓc : Γs c = Ξ := by
            rw [hΓs c b hget, hγc]
            cases Ξ
            simp [BC.LftCtx.extend, BC.LftCtx.killSet]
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
          have hwrite := hwrites c b hget
          rw [hγc, List.map_nil] at hwrite
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_folded_branch ν₀ σ η himages hD (fun x _ => ht.closed x) hdecl hc hw hacc
              (envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_a)
              hlen hargs hb hwrite
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf'⟩ := hbranch Ω_a' hex hwrite_a
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs c).symbols ⊆ Ω_s.symbols :=
            envWrite_symbols_subset hwrite
              ((source_unfold_symbols_subset hD hdecl hc).trans
                (envRead_symbols_subset (envAccess_read hacc)))
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolId).image ν₀) (Ωs c) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbols b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbols hget).trans hsymbols)
          have hbfixed : blockWithSymbols ν₀ b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          have hbody := hbodies c b hget
          rw [hΓc] at hbody
          rw [← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (.inl (hb'.trans hlayout_a)) hv' hK hpool (hsaved.trans hf') hbody
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout c b hget))
          refine ⟨out, .match
            (branches := branches.map (BC.Block.subst σ))
            ?_ .refl hplace ?_ (href.toRaw hD hinv) hebody, hfinal⟩
          · simp only [BC.Statement.subst, substCtorBranches_eq_map]
          · exact BC.PartialMap.getElem?_map_of_getElem? hget
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
  | loop b =>
      cases n with
      | zero =>
          exact ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, _, hρ,
            trivial, trivial, trivial, trivial⟩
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
                  hinj₀ himported hprepared hsig hw hsub (fun p hp => (hwf p hp).1.toLCv)
                  (actual_source_wellFormed hinv ν) hb
              have hleActual := ht.context Ξ Ξf hsig hle
              have hleLoop : (Γ.lift Ξ σ.applyLft).Le
                  ((Γ.lift Ξ σ.applyLft).loopCtx (Γ.lift Ξf σ.applyLft).toLftCtx) := by
                refine LftCtx.le_of_toBC_le (hwL Ξ) (hwL Ξf) rfl ?_
                change BC.LftCtx.Le (Γ.lift Ξ σ.applyLft).toBC (Γ.lift Ξf σ.applyLft).toBC
                rw [hliftBC, LftCtx.lift_toBC hΓw hσhid Ξf]
                exact hleActual
              have hvalidActual := ht.valid ν₀ Ξf (Ωf.substSymbols ρe) hinj₀
                (env_allValid_substSymbols ρe hvalid)
              rw [← LftCtx.lift_toBC hΓw hσhid Ξf] at hvalidActual
              rw [← hliftBC] at hsubActual
              have hsubR := (hwL Ξ).envSubtype hD hsubActual
                (fun p hp => ⟨(actual_source_wellFormed hinv ν p hp).toL,
                  (actual_source_wellFormed hinv ν p hp).1⟩)
                (hinv.toBC_avoids ν) ((hwL Ξf).envAvoids_of_allValid hvalidActual)
              obtain ⟨E₁, ν₁, hentry, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁⟩ :=
                source_loop_entry (imported ∪ ∅) hinv hinj hv hleLoop.1 hsubR
                  ((hwL Ξf).envAllValid hvalidActual)
                  ((hwL Ξf).envAvoids_of_allValid hvalidActual) (hwL Ξf).2
              have hagree₁ : NamespaceAgrees (imported ∪ ∅) ν₀ ν₁ :=
                fun s hs => (ha₁ s hs).trans (hagree s hs)
              have hwρe := env_wellFormed_substSymbols ρe hwf
              obtain ⟨C, hbodyρ, hC⟩ := (renamedCheckingBodyMap ρe hD hρe.1).block
                hD hbody hbsy hsigf hwf (Ωf.substSymbols ρe) hwρe (.refl _)
              simp only [id_eq, hbfixed] at hbodyρ
              rw [← hbfixed ν₀] at hbodyρ
              obtain ⟨hstmtLower, hblockLower⟩ := hLower n' (by omega)
              obtain ⟨out, hebody, hresult⟩ := hblockLower b hinj₀ hn₁ hagree₁ himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp ht hty hf₀ hcs₀
                hsigf hwρe hi₁ (.inl (hb₁ ▸ BC.Env.LayoutEquivalent.refl _)) hv₁
                hK hpool (hsaved.trans hf₁) hbodyρ
              have hresult₀ := SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρe.1 hC hresult
              have hroot := prepareCheckingMap_prepared hprepared
              simp only [Finset.image_empty, Finset.union_empty] at hroot
              cases hlift : out.lift with
              | some out' =>
                  have hfinal := SourceResult.recheck himported hroot (hresult₀.lift hlift)
                  refine ⟨out', .loopExit ?_ rfl hleLoop hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift, hfinal⟩
                  simp only [BC.Statement.subst]
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Ξo Eo =>
                      obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe, hhid⟩ :=
                        hresult₀
                      cases o with
                      | state rs Ξs Ωs =>
                          obtain ⟨hr', hΞ, hΩ⟩ := hrel
                          subst rs
                          have hadm := OutcomeHidden.admissible hisim.2.1.hiddenCtxWf hΞ
                            (hgood r Ξs Ωs rfl).1 ht.substHidden ht.substPool hhid
                          obtain ⟨Γ', hvar, rfl⟩ :=
                            CallerVariant.of_outcome hisim.2.1.hiddenCtxWf hisim.1 hΞ hadm
                          have hf₀' : Γ₀.frozen ⊆ Γ'.frozen := by
                            rw [hvar.frozen_eq hΓw]
                            exact hf₀
                          have hcs₀' : Γ₀.constraints ⊆ Γ'.constraints := by
                            rw [hvar.constraints_eq hΓw]
                            exact hcs₀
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
                                      hloop (by simpa only [statementSymbols] using hbsy) hsig' hw'
                                      (Ωs.substSymbols ρh) hwρh (.refl _)
                                  simp only [id_eq, statementWithSymbols, hbfixed] at hloopρ
                                  have hcheck : BC.EvalStmt D f_d.tyVarCtx Ξs
                                      (Ωs.substSymbols ρh) (statementWithSymbols ν₀ (.loop b)) Cloop := by
                                    simpa only [statementWithSymbols, hbfixed] using hloopρ
                                  obtain ⟨out', heloop, hloopResult⟩ :=
                                    hstmtLower (.loop b) hinj₀ hμ hag himported
                                      (by simpa only [statementSymbols, hbsy] using
                                        (Finset.empty_subset ∅ : (∅ : Finset SymbolId) ⊆ ∅))
                                      rfl hp' (ht.variant hvar) hty hf₀' hcs₀' hsig' hwρh
                                      hisim.2.1
                                      (hΩ.resolve_right fun h => nomatch h.1) hframe.2
                                      (fun x hx => (hhid x hx).elim (hK x) (fun h => hpool h))
                                      hpool (by rw [hvar.toBC]; exact hframe.1) hcheck
                                  have hfinal := SourceResult.recheck himported hroot
                                    (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1
                                      hCloop (hloopResult.of_variant hvar.toBC hhid))
                                  refine ⟨out', .loopContinue ?_ rfl hleLoop hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody heloop,
                                    hfinal⟩
                                  simp only [BC.Statement.subst]
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | call he | callPtr he =>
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
        Ξ Ω_s (E.toBCWithSymbols ν) (.call p f αs τs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      rw [hsyntax ρ, source_call_namespace
        (fun s hs => hagree s (Finset.mem_union_left _ hs)) himported
        (source_call_arguments_wellFormed hbc) hsempty] at htarget
      have hf : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen :=
        fun α ha => Finset.mem_union_left _ (Finset.mem_union_right _ (hf₀ ha))
      have hcs : Γ₀.constraints ⊆ (Γ.lift Ξ σ.applyLft).constraints :=
        fun c hc => LftCtx.lift_caller_constraint (hcs₀ hc)
      simp only [BC.Statement.subst] at htarget ⊢
      have hτsym : ∀ τ ∈ τs.map (BC.Value.subst σ), τ.symbols = ∅ := by
        have hs₀ := hsempty
        simp only [statementSymbols, Finset.union_eq_empty] at hs₀
        intro τ hτ
        obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
        exact value_subst_symbols_empty ht.argsSymbolFree
          (((BC.Values.foldl_symbols_eq_empty τs ∅).mp hs₀.1).2 τ₀ h₀)
      obtain ⟨out, he, hi, hn, hframe, -, hhid⟩ :=
        hcall (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hτsym hty hf hcs rfl hinv hv (by rw [hliftBC]; exact htarget)
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      exact ⟨out, he, SourceResult.of_sim hρ hi hC hn₀ (hframe.toSource hsaved)
        hhid.of_lift⟩
  | callPtr p op αs ops =>
      have hsempty : statementSymbols (.callPtr p op αs ops) = ∅ := by
        simp [statementSymbols, operandSymbols_empty]
      have hsyntax (η : SymbolId → SymbolId) :
          statementWithSymbols η (.callPtr p op αs ops) = .callPtr p op αs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.callPtr p op αs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      have hoperand : instantiateOperandWithSymbols ν₀ σ = BC.Operand.subst σ :=
        funext (instantiateOperandWithSymbols_eq_subst ν₀ σ)
      rw [hsyntax ρ] at htarget
      simp only [instantiateStatementWithSymbols, hoperand] at htarget
      have hf : Γ₀.frozen ⊆ (Γ.lift Ξ σ.applyLft).frozen :=
        fun α ha => Finset.mem_union_left _ (Finset.mem_union_right _ (hf₀ ha))
      have hcs : Γ₀.constraints ⊆ (Γ.lift Ξ σ.applyLft).constraints :=
        fun c hc => LftCtx.lift_caller_constraint (hcs₀ hc)
      simp only [BC.Statement.subst]
      obtain ⟨out, he, hi, hn, hframe, hhid⟩ :=
        callPtr_frozen_induction_step hcall
          (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hty hf hcs rfl hinv hv (by rw [hliftBC]; exact htarget)
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      exact ⟨out, he, SourceResult.of_sim hρ hi hC hn₀ (hframe.toSource hsaved)
        hhid.of_lift⟩

/-- A pending subtyping of the actual environment is realized by a `Reorg-Subtype` step,
    after which the actual environment is layout equivalent to the target again. -/
private theorem source_pending_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {Ω_t : BC.Env}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E) (hseal : Γ.sealed = false)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀)
    (h : BC.Env.LayoutEquivalent D (E.toBCWithSymbols ν) Ω_t ∨
      EnvPendingLayout D Δ.toBC Γ.toBC (E.toBCWithSymbols ν) Ω_t) :
    ∃ E' ν', Reorg D Δ Γ E Γ E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧
      BC.Env.LayoutEquivalent D (E'.toBCWithSymbols ν') Ω_t ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames := by
  rcases h with h | ⟨Ω_m, hsub, hvalid, -, hl⟩
  · exact ⟨E, ν, .refl, hi, hν, fun _ _ => rfl, h, hv, .refl _⟩
  · have hctxEq : Γ.loopCtx Γ.toLftCtx = Γ := by
      obtain ⟨Γb, H, sl⟩ := Γ
      simp only at hseal
      subst hseal
      rfl
    have hw := hi.hiddenCtxWf
    have hEv : BC.Env.AllValidLifetimes Γ.toBC (E.toBCWithSymbols ν) := fun p hp =>
      hw.allValid_toBC (Env.SimInvariant.image_allValid hi ν p hp) (hi.toBC_avoids ν p hp)
    have hmv := hvalid hEv
    have hsubR := hw.envSubtype hi.core.wellFormedAndLive.declsWf hsub
      (fun p hp => ⟨(actual_source_wellFormed hi ν p hp).toL,
        (actual_source_wellFormed hi ν p hp).1⟩)
      (hi.toBC_avoids ν) (hw.envAvoids_of_allValid hmv)
    obtain ⟨E', ν', hs, hi', hν', ha, hb, hv', hf⟩ :=
      source_loop_entry S hi hν hv ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩ hsubR
        (hw.envAllValid hmv) (hw.envAvoids_of_allValid hmv) hw.2
    rw [hctxEq] at hi'
    refine ⟨E', ν', .single (.subtype rfl hs hi'.core.wellFormedAndLive.allLive), hi', hν',
      ha, ?_, hv', hf⟩
    rw [hb]
    exact hl

private theorem evalBlock_prepend_reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₁ : LftCtx} {E E₁ : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hr : Reorg D Δ Γ E Γ₁ E₁) (h : EvalBlock D Δ Γ₁ E₁ n b o) :
    EvalBlock D Δ Γ E n b o := by
  cases h with
  | empty hb hr' ho => exact .empty hb (hr.trans hr') ho
  | seqContinue hb hr' hs ht => exact .seqContinue hb (hr.trans hr') hs ht
  | seqExit hb hr' hs hn => exact .seqExit hb (hr.trans hr') hs hn

/-- The source block chooses a prepared reorganization before its head; a pending
    subtyping left by the previous statement is realized first. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx} {n : Nat}
    (hD : D.WellFormed)
    (b : BC.Block)
    (hStatements : ∀ s : BC.Statement, BC.Statement.rank s < BC.Statement.blockRank b →
      SourceStatementLayoutFor D Δ Γ₀ n s)
    (hBlocks : ∀ tail : BC.Block, BC.Statement.blockRank tail < BC.Statement.blockRank b →
      SourceBlockLayoutFor D Δ Γ₀ n tail) : SourceBlockLayoutFor D Δ Γ₀ n b := by
  intro Γ Ξ f_d σ saved E₀ ν₀ ν imported protectedSymbols Kt Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
    hinv₀ hb₀ hv₀ hK hpool hsaved₀ hbc
  have hvarΓ : CallerVariant Γ₀ Γ Γ σ :=
    .refl (hinv₀.hiddenCtxWf.of_lift ht.hiddenLive) ht.substHidden
  rw [← LftCtx.lift_toBC hvarΓ.hiddenCtxWf ht.substHidden Ξ] at hb₀
  obtain ⟨E, ν', hpre, hinv, hinj', hagree', hb, hv, hfpre⟩ :=
    source_pending_realization (imported ∪ protectedSymbols) hinv₀ rfl hinj hv₀ hb₀
  have hagreeE : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν' :=
    fun s hs => (hagree' s hs).trans (hagree s hs)
  have hsaved : SavedFrame Γ.toBC.live Kt saved E.outFrames := hsaved₀.trans hfpre
  suffices hcore : ∃ out,
      EvalBlock D Δ (Γ.lift Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Kt saved Out out by
    obtain ⟨out, he, hresult⟩ := hcore
    exact ⟨out, evalBlock_prepend_reorg hpre he, hresult⟩
  clear hinv₀ hb₀ hv₀ hsaved₀ hagree' hagree hinj
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Γ', hvar, hH, Ω_a', hactual, hlayout, E', ν', hr, hi', hinj', hagree', hb', hv',
              hf'⟩, hs', hw', hp'⟩ :=
            ht.reorg Γ ν₀ ν' imported protectedSymbols _ _ _ _ E hvarΓ hinj₀ hinj' hagreeE
              himported hprepared hprotectedEmpty hsig hw hinv hb hv hsaved.permuted hreorg
          have hresult := hlayout
          rw [← hb'] at hresult
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hi' hresult hv'
              (Set.mem_singleton _) hs' hw' hvar.hiddenCtxWf.1 hvar.substHidden
              (by rw [hvar.toBC]; exact hsaved.step hf')).of_variant hvar.toBC hH⟩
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
            ⟨Γ₁, hvar₁, hH₁, Ω_a', hactual, hlayout, E₁, ν₁, hr, hi₁, hn₁, ha₁, hb₁, hv₁,
              hf₁⟩, hs₁, hw₁, hp₁⟩ :=
            ht.reorg Γ ν₀ ν' imported ∅ _ _ _ _ E hvarΓ hinj₀ hinj' hagreeE
              himported hprepared rfl hsig hw hinv hb hv hsaved.permuted hreorg
          rw [← hb₁] at hlayout
          have hΓw₀ : Γ.HiddenCtxWf := hvarΓ.hiddenCtxWf
          have hf₀₁ : Γ₀.frozen ⊆ Γ₁.frozen := by
            rw [hvar₁.frozen_eq hΓw₀]
            exact hf₀
          have hcs₀₁ : Γ₀.constraints ⊆ Γ₁.constraints := by
            rw [hvar₁.constraints_eq hΓw₀]
            exact hcs₀
          have hwρ := env_wellFormed_substSymbols ρ hw₁
          obtain ⟨C, hheadρ, hC⟩ := (renamedCheckingBodyMap ρ hD hρ.1).statement
            hD hhead hs hs₁ hw₁ (Ω₁.substSymbols ρ) hwρ (.refl _)
          simp only [id_eq, hsfixed] at hheadρ
          rw [← hsfixed ν₀] at hheadρ
          obtain ⟨out, hehead, hresult⟩ :=
            hStatements s (BC.Statement.rank_lt_blockRank_cons s tail) hinj₀ hn₁ ha₁ himported
              (by simp only [hs, Finset.empty_subset]) rfl hp₁ (ht.variant hvar₁) hty hf₀₁ hcs₀₁
              hs₁ hwρ hi₁ hlayout hv₁ (fun x hx => (hH₁ x hx).elim (hK x) (fun h => hpool h))
              hpool (by rw [hvar₁.toBC]; exact hsaved.step hf₁) hheadρ
          have hresult₀ := (hresult.of_variant hvar₁.toBC hH₁).of_checkingFamily saved hD
            ht.closed hinj₀ hρ.1 hC
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          by_cases hunit : out.isUnit
          · obtain ⟨Ξo, Eo, rfl⟩ := hunit
            obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe, hhid⟩ :=
              hresult₀
            cases o with
            | state r Ξs Ωs =>
                obtain ⟨hr', hΞ, hΩ⟩ := hrel
                subst r
                have hΓw : Γ.HiddenCtxWf := hinv.hiddenCtxWf.of_lift ht.hiddenLive
                have hadm := OutcomeHidden.admissible hisim.2.1.hiddenCtxWf hΞ
                  (hgood .unit Ξs Ωs rfl).1 ht.substHidden ht.substPool hhid
                obtain ⟨Γ', hvar, rfl⟩ :=
                  CallerVariant.of_outcome hisim.2.1.hiddenCtxWf hisim.1 hΞ hadm
                have hf₀' : Γ₀.frozen ⊆ Γ'.frozen := by
                  rw [hvar.frozen_eq hΓw]
                  exact hf₀
                have hcs₀' : Γ₀.constraints ⊆ Γ'.constraints := by
                  rw [hvar.constraints_eq hΓw]
                  exact hcs₀
                obtain ⟨hsig', hw', hp'⟩ := hgood .unit Ξs Ωs rfl
                have htail₀ := htail _ hmem Ξs Ωs rfl
                have hwρh := env_wellFormed_substSymbols ρh hw'
                obtain ⟨Ctail, htailρ, hCtail⟩ :=
                  (renamedCheckingBodyMap ρh hD hρh.1).block hD htail₀ hbsy hsig' hw'
                    (Ωs.substSymbols ρh) hwρh (.refl _)
                simp only [id_eq, hbfixed] at htailρ
                rw [← hbfixed ν₀] at htailρ
                obtain ⟨out', hetail, htailResult⟩ :=
                  hBlocks tail (BC.Statement.blockRank_lt_blockRank_cons s tail)
                    hinj₀ hμ hag himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hp' (ht.variant hvar) hty
                    hf₀' hcs₀' hsig' hwρh hisim.2.1
                    (by
                      rw [LftCtx.lift_toBC hvar.hiddenCtxWf hadm] at hΩ
                      exact hΩ.imp_right And.right) hframe.2
                    (fun x hx => (hhid x hx).elim (hK x) (fun h => hpool h)) hpool
                    (by rw [hvar.toBC]; exact hframe.1) htailρ
                have hfinal := SourceResult.mono
                  (Out' := {q | ∃ p ∈ Out_s, q ∈ cont p})
                  (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1 hCtail
                    (htailResult.of_variant hvar.toBC hhid))
                  (fun q hq => ⟨.state .unit Ξs Ωs, hmem, hq⟩)
                have hfixed := SourceResult.recheck himported hroot hfinal
                refine ⟨out', .seqContinue ?_ hr hehead hetail,
                  hfixed⟩
                simp only [BC.Block.subst]
          · have hfinal := SourceResult.recheck himported hroot
              (SourceResult.sequence_exit hresult₀ hunit hexit)
            refine ⟨out, .seqExit (b_tail := BC.Block.subst σ tail) ?_ hr hehead hunit,
              hfinal⟩
            simp only [BC.Block.subst]

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementLayoutAt D Δ Γ₀ n ∧ SourceBlockLayoutAt D Δ Γ₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      have hsyntax (k : Nat) :
          (∀ s : BC.Statement, BC.Statement.rank s = k → SourceStatementLayoutFor D Δ Γ₀ n s) ∧
          (∀ b : BC.Block, BC.Statement.blockRank b = k → SourceBlockLayoutFor D Δ Γ₀ n b) := by
        induction k using Nat.strong_induction_on with
        | h k ihsyntax =>
            constructor
            · intro s hs
              exact source_statement_step hD hcall ih s
                (fun b hb => (ihsyntax (BC.Statement.blockRank b) (hb.trans_eq hs)).2 b rfl)
            · intro b hb
              exact source_block_step hD b
                (fun s hs => (ihsyntax (BC.Statement.rank s) (hs.trans_eq hb)).1 s rfl)
                (fun tail ht =>
                  (ihsyntax (BC.Statement.blockRank tail) (ht.trans_eq hb)).2 tail rfl)
      exact ⟨fun s => (hsyntax (BC.Statement.rank s)).1 s rfl,
        fun b => (hsyntax (BC.Statement.blockRank b)).2 b rfl⟩

theorem source_statement_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n :=
  SourceStatementLayoutAt.exact (source_at_with_calls hD hcall.frozen n).1

theorem source_block_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall.frozen n).2

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
