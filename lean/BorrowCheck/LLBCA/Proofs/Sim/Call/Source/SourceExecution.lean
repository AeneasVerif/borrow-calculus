module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.AssignFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.FreeFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.LoopFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.RefineFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCheckingMaps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceMatchVariants
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceLayout
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceSymbolicSwitch
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
public import BorrowCheck.BC.Proofs.ExpandAnnotations
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Call.OuterAvoids
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReveal
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableExpand
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CallRealizeA411
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeRefine315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryFresh342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynExpand372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynRefine372


@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem operandSymbolicIds_empty (op : BC.Operand) : operandSymbolicIds op = ∅ := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandSymbolicIds op = ∅)
    (motive_2 := fun ops => ∀ acc,
      ops.foldl (fun acc op => acc ∪ operandSymbolicIds op) acc = acc)
  case move => intro p; simp only [operandSymbolicIds]
  case copy => intro p; simp only [operandSymbolicIds]
  case lit => intro lv; simp only [operandSymbolicIds]
  case tuple => intro ops ih; simpa only [operandSymbolicIds] using ih ∅
  case cons => intro T n τs ops ih; simpa only [operandSymbolicIds] using ih ∅
  case nil => intro acc; rfl
  case cons =>
    intro op ops ih ihs acc
    simp only [List.foldl_cons, ih, Finset.union_empty, ihs]

private theorem source_loop_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ Γf : BC.LftCtx}
    {E : Env} {ν : SymbolicId → SymbolicId} {Ωf : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γf)
    (hsub : BC.Env.Subtype D Δ.toBC Γ (E.toBCWithSymbolicIds ν) Ωf)
    (hvalid : BC.Env.ValidLifetimes Γf Ωf) :
    ∃ E' ν', EnvSubtype D Δ Γ E E' ∧ Env.SimInvariant D Δ Γf [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧ E'.toBCWithSymbolicIds ν' = Ωf ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames ∧ (∀ L Φ, Env.KillCarry D Δ L Φ Γ E Γf E' ∧
        (Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E')) ∧
      (∀ F, Env.NCarryR_m262B D F E E') ∧
      (∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γf E') ∧
      ∀ F, Env.SynCarry_m372B F E E' := by
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hsub
  have hs₀ := envSubtype_renameSymbolicIds η.symm hi.core.wellFormedAndLive.declsWf
    (actual_source_wellFormed hi η) hsub
  rw [toBCWithSymbolicIds_perm_pullback] at hs₀
  have hvalid₀ := env_allValid_substSymbolicIds η.symm hvalid
  obtain ⟨E', hs, hi', hb, hout, hv'⟩ := loop_entry_realization hi hv hle hs₀ hvalid₀
  have hX' : ∀ x ∈ E.hidden, x ∉ Γf.live := fun x hx => by
    have h := hi'.hiddenWf.not_live
    simp only [Env.consAnonList_nil] at h
    exact h x (by rwa [EnvSubtype.hidden_eq hs])
  refine ⟨E', η, hs, hi', η.injective, hagree, ?_, hv', ?_,
    fun _ _ => ⟨(Env.KillCarry.of_lftCtxLe hi hle hX').trans
      (Env.KillCarry.of_outFrames_eq hout (fun a ha => by rwa [EnvSubtype.hidden_eq hs] at ha)
        fun q hq => by rwa [EnvSubtype.anchors_eq hs]), fun hP3 => hP3.of_outFrames_eq hout⟩,
    fun _ => Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
      (fun p => by rw [EnvSubtype.anchors_eq hs]),
    /- round m342B: the context extension (`of_lftCtxLe_m342`), then the retargeting -/
    fun _ => (Env.RCarryF_m297A.of_lftCtxLe_m342 hi hle hX').trans
      (Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [EnvSubtype.hidden_eq hs])
        fun p => by rw [EnvSubtype.anchors_eq hs]),
    /- round m372B: the subtyping keeps the frames below, the hidden lifetimes and anchor pairs -/
    fun _ => Env.SynCarry_m372B.of_outFramesIff_m372B hout
      (fun a => by rw [EnvSubtype.hidden_eq hs]) fun p => by rw [EnvSubtype.anchors_eq hs]⟩
  · exact (congrArg (BC.Env.substSymbolicIds η) hb).trans (env_substSymbolicIds_perm_symm ..)
  · rw [hout]
    exact .refl _

/-- A source statement execution without reorganization prefix. -/
private theorem sourceNoPrefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : Env}
    {n : Nat} {s s' : BC.Statement} {R : Outcome → Prop}
    (h : ∃ out, EvalStmt D Δ Γ E n s' out ∧ R out) :
    ∃ E₀ out, Reorg D Δ Γ E Γ E₀ ∧ (StmtPrefixFree_m106I s → E₀ = E) ∧
      EvalStmt D Δ Γ E₀ n s' out ∧ R out := by
  obtain ⟨out, he, hr⟩ := h
  exact ⟨E, out, .refl, fun _ => rfl, he, hr⟩

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement)
    (hBlocks : ∀ b : BC.Block, BC.Statement.blockRank b < BC.Statement.rank s →
      SourceBlockLayoutFor D Δ Γ₀ n b) : SourceStatementLayoutFor D Δ Γ₀ n s := by
  intro Γ Ξ Φ f_d σ saved E ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
    hinv hb hv hsaved hbc hΦ hP3
  have hLc : ∀ Ξc, Γ.live ⊆ (liftContext Γ Ξc σ.applyLft).frozen :=
    fun Ξc α ha => liftContext_caller_frozen Γ Ξc σ.applyLft ha
  have hL := hLc Ξ
  have hρ := prepareCheckingMap_prepared hprepared
  have hfixed := preparedCheckingMap_env hρ
    (Finset.subset_union_left : Ω_s.symbolicIds ⊆ Ω_s.symbolicIds ∪ protectedSymbols.image ν₀)
  have hstate (r : BC.Result) (hm : BC.Outcome.state r Ξ Ω_s ∈ Out) :
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out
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
          exact sourceNoPrefix ⟨.abort, .abort rfl rfl, _, hρ, trivial, trivial, trivial⟩
      | assign he | nop he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | nop =>
      cases hbc with
      | nop he hOut =>
          subst Out
          exact sourceNoPrefix ⟨_, .nop rfl rfl, hstate .unit (Set.mem_singleton _)⟩
      | assign he | abort he | «return» he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «return» =>
      cases hbc with
      | «return» he hOut =>
          subst Out
          exact sourceNoPrefix ⟨_, .return rfl rfl, hstate .return (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «break» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «break» m =>
      cases hbc with
      | «break» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact sourceNoPrefix ⟨_, .break rfl rfl, hstate (.break m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «continue» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | «continue» m =>
      cases hbc with
      | «continue» he hOut =>
          injection he with hm
          subst hm
          subst Out
          exact sourceNoPrefix ⟨_, .continue rfl rfl, hstate (.continue m) (Set.mem_singleton _)⟩
      | assign he | abort he | nop he | «return» he | «break» he | free he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | assign p rv =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.assign p rv) Out hinj₀ himported rfl
        (fun a ha => (Finset.notMem_empty a (hprotectedEmpty ▸ hsymbols ha)).elim)
        hprotectedEmpty hprepared
        (by simpa only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self] using hbc) hsig hw
        (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self,
        instantiateStatementWithSymbolicIds, instantiateRvalueWithSymbolicIds_eq_subst] at htarget
      have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
        fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : ∀ c ∈ Γ₀.constraints,
          BC.LftLe (liftContext Γ Ξ σ.applyLft) (some c.shorter) (some c.longer) :=
        fun c hc => liftContext_caller_constraint (hcs₀ hc)
      have hrvsym : RvalueFnArgsSymbolFree (rv.subst σ) :=
        rvalueFnArgsSymbolFree_subst ht.argsSymbolFree
          (RvalueFnArgsSymbolFree.of_symbolicIds (Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)))
      rcases assign_sim_framed_extending_namespace hinj (imported ∪ protectedSymbols)
          hf hcs hty hrvsym hinv hv
          (by simpa only [statementWithSymbolicIds, rvalueWithSymbolicIds_eq_self] using htarget) with
        ⟨η, E', hη, he, hi, hm, hout, hk, -, hNa, hRa, hSa, hAa, hv'⟩ | habort
      swap
      · exact sourceNoPrefix ⟨.abort, habort, _, hρ, trivial, trivial, trivial⟩
      have hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C
          (.state .unit (liftContext Γ Ξ σ.applyLft) E') := by
        refine ⟨η, η.injective, ?_, hm⟩
        intro s hs
        exact (hη s hs).trans (hagree s hs)
      have hframe : OutcomeFrame D Δ Γ.live Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E
          (.state .unit (liftContext Γ Ξ σ.applyLft) E') :=
        ⟨hout.toOn _, hv', .of_carry (fun _ => hk _ _ _) (fun hP => hNa _ _ hP)
          /- round m262B: the N half of the assignment (anchor pairs only shrink) -/
          (Env.NCarryR_m262B.of_anchorsSub_m262B hL
            (by simpa only [Env.consAnonList_nil] using hinv.outerUnexposed)
            (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hNa hAa)
          /- round m342B: the reach-tracked carry of the assignment (the rvalue's,
             `EvalRv.rCarryF_of_outFrames_m342` / `EvalRv.rCarryF_shrBorrow_m342`, then the write) -/
          (.ofF_m342 fun L => hRa L _)
          /- round m372B: the per-depth syntactic clauses (`EvalRv.synStep_*_m372B`, the write) -/
          (hSa.toCarry _)⟩
      exact sourceNoPrefix ⟨_, he, SourceResult.of_sim hρ hi hC hn hframe⟩
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.free p) Out hinj₀ himported rfl
        (by simp only [statementSymbolicIds, Finset.empty_subset])
        hprotectedEmpty hprepared hbc hsig hw (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbolicIds, instantiateStatementWithSymbolicIds] at htarget
      suffices hrun : ∃ out,
          EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n (.free p) out ∧
          Outcome.Sim D Δ C out ∧
          Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out ∧
          OutcomeFrame D Δ Γ.live Γ₀ Φ (liftContext Γ Ξ σ.applyLft) E out by
        obtain ⟨out, he, hi, hn, hf⟩ := hrun
        exact sourceNoPrefix ⟨out, he, SourceResult.of_sim hρ hi hC hn hf⟩
      cases htarget with
      | free he hacc hdrop hcompat hwr hOut =>
          injection he with hp
          subst hp
          subst C
          rename_i τ π τ_b Ω_r'
          obtain ⟨E', heval, hinv', himage, hframes, hv'⟩ :=
            free_realization_of_namespace hinj hinv hv hacc hdrop hcompat hwr
          have hmem : BC.Outcome.state .unit (liftContext Γ Ξ σ.applyLft)
              (E'.toBCWithSymbolicIds ν) ∈
              ({BC.Outcome.state .unit (liftContext Γ Ξ σ.applyLft) Ω_r'} :
                Set BC.Outcome) := by
            simp only [Set.mem_singleton_iff, himage]
          refine ⟨_, heval, ⟨hinv', ν, hinj, hmem⟩,
            ⟨ν, hinj, hagree, hmem⟩, ?_, hv',
            .of_outFrames (fun _ => Env.KillCarry.of_outFrames_folds hframes
              (EvalStmt.free_folds heval)) hframes
              (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hframes)
                (Env.anchors_iff_of_folds_m262B (EvalStmt.free_folds heval)))
              (.ofF_m342 fun _ => Env.RCarryF_m297A.of_folds_eq_m342 hframes
                (EvalStmt.free_folds heval))
              (Env.SynCarry_m372B.of_outFramesAnc_m372B hframes fun q hq =>
                (Env.anchors_iff_of_folds_m262B (EvalStmt.free_folds heval) q).mpr hq)⟩
          rw [hframes]
          exact .refl _
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he | loop he
      | call he | callPtr he =>
          cases he
  | switch p branches fallback =>
      subst protectedSymbols
      have hparts : literalBranchSymbolicIds branches = ∅ ∧ fallbackSymbolicIds fallback = ∅ := by
        exact Finset.union_eq_empty.mp (Finset.subset_empty.mp hsymbols)
      have hfixed : statementWithSymbolicIds ν₀ (.switch p branches fallback) =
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
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            source_literalPlace_layout hinj hinv hacc_a hlayout
          by_cases hbranch : lv ∈ branches
          · obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hbranch
            have hbsy : blockSymbolicIds b = ∅ := by
              apply Finset.subset_empty.mp
              simpa only [hparts.1] using literal_branch_symbolicIds hget
            have hbfixed : blockWithSymbolicIds ν₀ b = b := by
              apply checking_block_fixed
              intro a ha
              rw [hbsy] at ha
              exact (Finset.notMem_empty a ha).elim
            have hbeq : branches[lv]'hbranch = b := by
              obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
              exact he
            have hbody := hbodies lv hbranch
            rw [hbeq, ← hbfixed] at hbody
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.switch p branches fallback) :=
              BC.Statement.blockRank_lt_switch_branch hget
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                hsig hw hinv (.inl hb) hv hsaved hbody hΦ hP3
            refine sourceNoPrefix ⟨out, .switchBranch
              (branches := branches.map (BC.Block.subst σ))
              (fallback := BC.Statement.substFallback σ fallback)
              ?_ hplace ?_ hebody, hresult.mono (houts lv hbranch)⟩
            · simp only [BC.Statement.subst, substLitBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          · cases hfall : fallback with
            | none => exact (hbranch (hcover hfall lv htype)).elim
            | some b =>
                have hbsy : blockSymbolicIds b = ∅ := by
                  simpa only [hfall, fallbackSymbolicIds] using hparts.2
                have hbfixed : blockWithSymbolicIds ν₀ b = b := by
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
                  hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
                    hsig hw hinv (.inl hb) hv hsaved hbody hΦ hP3
                refine sourceNoPrefix ⟨out, .switchFallback
                  (branches := branches.map (BC.Block.subst σ))
                  ?_ hplace ?_ hebody, hresult.mono (hfout b hfall)⟩
                · simp only [BC.Statement.subst, substLitBranches_eq_map,
                    substFallback_eq_map, Option.map_some]
                · exact hbranch
      | switchSymbolic he hdom hget_true hget_false hacc hexp_true htrue hexp_false hfalse hout =>
          injection he with hp hbranches hfall
          subst hp; subst hbranches; subst hfall
          rename_i π s b_true b_false Ω_true Ω_false Out_true Out_false
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hτ : τ_a = .symbolic s .bool := by
            cases hlayout with
            | refl he => exact he
            | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
            | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
            | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he'
            | variants he he' => cases he'
          subst hτ
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            source_symbolicPlace_tagged hinj hinv hacc_a
          have hnotImported₀ : s ∉ imported.image ν₀ :=
            source_guard_not_imported hprepared hacc
          have hnotImported : s_r ∉ imported :=
            physical_guard_not_imported hguard hagree hnotImported₀
          have hnotSaved : s_r ∉ saved.symbolicIds := by
            intro hm
            exact hnotImported (himported (Finset.mem_union_left _ hm))
          have hselect : ∃ Ω_c Out_c, BC.Env.Expand s c Ω_s Ω_c ∧
              BC.EvalBlock D f_d.tyVarCtx Ξ Ω_c
                (if c then b_true else b_false) Out_c ∧ Out_c ⊆ Out := by
            cases c with
            | true => exact ⟨_, _, hexp_true, htrue, fun o ho => hout (Or.inl ho)⟩
            | false => exact ⟨_, _, hexp_false, hfalse, fun o ho => hout (Or.inr ho)⟩
          obtain ⟨Ω_c, Out_c, hexp_c, hbody, hsub⟩ := hselect
          have havoid : ∀ a ∈ f_d.tyVarCtx.names,
              s ∉ ((σ.applyTy a).substSymbolicIds ν₀).symbolicIds := by
            intro a ha hm
            rw [BC.Ty.symbolicIds_substSymbolicIds] at hm
            obtain ⟨t, ht, hts⟩ := Finset.mem_image.mp hm
            apply hnotImported₀
            refine Finset.mem_image.mpr ⟨t, himported (Finset.mem_union_right _ ?_), hts⟩
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ t).mpr
              (Or.inr ⟨a, ha, ht⟩)
          obtain ⟨hi', himage, hagreeE, hvars⟩ :=
            symbolic_switch_branch_state hinj hinv hplace
          rw [hguard] at himage
          have hb₀ : BC.Env.LayoutEquivalent D
              ((E.expandFn s_r c).toBCWithSymbolicIds ν)
              (instantiateEnvWithSymbolicIds ν₀ σ (Ω_s.expandFn s c)) := by
            rw [himage, instantiateEnvWithSymbolicIds_expand c havoid hw]
            exact hb.expandFn s c
          -- The expansion chosen by BC only differs from the structural one in its
          -- layout annotations.
          have hw' := hexp_c.wellFormedV hD hw
          have hlayout_c := hexp_c.layoutEquivalent_expandFn hD hw
          have hb' : BC.Env.LayoutEquivalent D
              ((E.expandFn s_r c).toBCWithSymbolicIds ν) (instantiateEnvWithSymbolicIds ν₀ σ Ω_c) :=
            hb₀.trans (source_env_layout_instantiate saved hinj₀ hD (fun x _ => ht.closed x)
              hlayout_c (BC.Env.expand_wellFormed hD s c hw) hw')
          have hsubset : Ω_c.symbolicIds ⊆ Ω_s.symbolicIds := by
            rw [← hlayout_c.symbolicIds]
            exact BC.Env.symbolicIds_expand_subset s c _
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) Ω_c := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hguardsOut : ∀ q ∈ E.outFrames.bindings, q.2.GuardsAgree s_r c :=
            fun q hq => hagreeE.outFrames hq
          have hnotOut := hsaved.toBC_symbols_not_mem hnotSaved
          have hsaved' : FrameTransportOn Γ.live saved (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            have hnot : ∀ q ∈ saved.bindings, s_r ∉ q.2.toBC.symbolicIds :=
              fun q hq hm => hnotSaved (Env.symbolicIds_of_mem hq
                (Value.toBC_symbolicIds_subset q.2 hm))
            exact hsaved.expandFn (fun q hq _ => hnot q hq) hguardsOut
          have hf' : FrameTransportOn Γ.live E.outFrames (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            exact (FrameTransportOn.refl _).expandFn hnotOut hguardsOut
          have hget_c : branches[BC.Literal.Val.bool c]? = some (if c then b_true else b_false) := by
            cases c with
            | true => exact hget_true
            | false => exact hget_false
          have hbsy : blockSymbolicIds (if c then b_true else b_false) = ∅ := by
            apply Finset.subset_empty.mp
            simpa only [hparts.1] using literal_branch_symbolicIds hget_c
          have hbfixed : blockWithSymbolicIds ν₀ (if c then b_true else b_false) =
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
            hBlocks _ hsmall (Φ := Φ) hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (.inl hb') (hvars Γ₀ hv) hsaved' hbody hΦ (Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE hP3)
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot (hresult.mono hsub)
          have hsubst : BC.Block.subst σ (if c then b_true else b_false) =
              if c then BC.Block.subst σ b_true else BC.Block.subst σ b_false := by
            cases c with
            | true => rfl
            | false => rfl
          rw [hsubst] at hebody
          have hst : EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n
              ((BC.Statement.switch p branches none).subst σ) out := by
            refine .switchSymbolic (branches := branches.map (BC.Block.subst σ))
              (b_true := BC.Block.subst σ b_true) (b_false := BC.Block.subst σ b_false)
              ?_ ?_ ?_ ?_ hrawAccess hplace
              (Env.Expand.expandFn _ _ E (fun q hq =>
                (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                  (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
              hebody
            · simp only [BC.Statement.subst, substLitBranches_eq_map,
                substFallback_eq_map, Option.map_none]
            · rw [BC.PartialMap.map_dom]
              exact hdom
            · exact BC.PartialMap.getElem?_map_of_getElem? hget_true
            · exact BC.PartialMap.getElem?_map_of_getElem? hget_false
          have hwalE : Env.WellFormedAndLive D Δ (liftContext Γ Ξ σ.applyLft) E := by
            simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
          have hkexp : Env.KillCarry D Δ (fun _ => Γ.live) Φ (liftContext Γ Ξ σ.applyLft) E
              (liftContext Γ Ξ σ.applyLft) (E.expandFn s_r c) :=
            Env.KillCarry.expandFn hD hagreeE fun hr => by
              obtain ⟨_, hwv⟩ := hwalE.toWellFormed.wellFormed_read_hctx hr
              exact hwv.weak hD
          exact sourceNoPrefix ⟨out, hst, hfinal.prependOn hf'
            (.of_carry (fun _ => hkexp) (fun hP =>
              Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.expandFn_m258B s_r c hD hagreeE h)
                fun p => by simp only [Env.anchors, Env.folds, Env.expand_bindings,
                  List.flatMap_map, Value.folds_expandFn])
              /- round m342B: the reach-tracked carry of the symbolic expansion -/
              (.ofF_m342 fun _ => Env.RCarryF_m297A.expandFn_m297A hD hagreeE fun hr => by
                obtain ⟨_, hwv⟩ := hwalE.toWellFormed.wellFormed_read_hctx hr
                exact hwv.weak hD)
              (Env.SynStep_m372B.expandFn_m372B E s_r c |>.toCarry _))⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | matchCons he | matchAdt he | matchVariants he | loop he | call he
      | callPtr he => cases he
  | «match» p branches =>
      subst protectedSymbols
      have hmatch : statementWithSymbolicIds ν₀ (.match p branches) = .match p branches := by
        apply checking_statement_fixed
        intro t ht
        exact (Finset.notMem_empty t (hsymbols ht)).elim
      rw [hmatch] at hbc
      cases hbc with
      | matchCons he hacc hn hgetn hbody hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T c τs υs b Out_b
          have hget : branches[c]? = some b := BC.PartialMap.getElem?_eq_some_iff.2 ⟨hn, hgetn⟩
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro t ht
            rw [hbsy] at ht
            exact (Finset.notMem_empty t ht).elim
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hplace := source_matchPlace_cons hinj hinv hacc_a hlayout
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
              hsig hw hinv (.inl hb) hv hsaved hbody hΦ hP3
          rcases hplace with ⟨cons, αs, τs', vs, π_v, ζ, φ, hplace⟩ | ⟨τs', vs, V, π_v, hplace⟩
          · refine sourceNoPrefix ⟨out, evalStmt_match_unhidden
              (branches := branches.map (BC.Block.subst σ))
              ?_ hplace ?_ (.refl rfl) hebody (simInvariant_variantsValid hinv),
              hresult.mono hout⟩
            · simp only [BC.Statement.subst, substCtorBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
          · refine sourceNoPrefix ⟨out, .matchVariants
              (branches := branches.map (BC.Block.subst σ))
              ?_ hplace ?_ (.refl rfl) hebody (simInvariant_variantsValid hinv),
              hresult.mono hout⟩
            · simp only [BC.Statement.subst, substCtorBranches_eq_map]
            · exact BC.PartialMap.getElem?_map_of_getElem? hget
      | matchAdt he hacc hdecl hbounds hcover hfresh hΓs hnoshared hσs hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d αs γs Γs σs Ωs outs
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_a hlayout
          have hαs : (αs.map BC.LftVar.ofOpt).map (Option.map (BC.LftVar.rename σ.applyLft)) =
              (αs.map (Option.map σ.applyLft)).map BC.LftVar.ofOpt := by
            simp only [List.map_map]
            apply List.map_congr_left
            intro a _
            exact BC.LftVar.map_rename_ofOpt _ a
          rw [hαs] at hlayout
          obtain ⟨ts_a, hlen, rfl, hargs⟩ := hlayout.adt_right
          obtain ⟨c, v_m, π_v, hc, hplace, hshape, hbranch⟩ :=
            source_match_folded (imported ∪ ∅) hD hinj hinv hv hacc_a hdecl
          have hcm : c ∈ branches := hcover c hc
          obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hcm
          have hbeq : branches[c]'hcm = b := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          have hwritec := hwrites c hcm
          rw [hσs c hcm] at hwritec
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbolicIds f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ := by
            apply BC.Ty.substSymbolicIds_congr
            intro s hs
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
              (Or.inr ⟨a, ha, hs⟩)
          by_cases hexc : T_d.ctorExists c = []
          swap
          · /- A reveal: as at the caller level (`Statement.lean`), the place enters no shared
               loan, so the callee reaches it with `mut`; the instantiated access and write are
               taken up to layout equivalence, `reveal_sim` performs the reveal as a
               reorganization prefix, and the branch runs in the runtime image of `Γs c`, from a
               pending subtyping to BC's field types. -/
            have hcons : Env.consAnonList [] E = E := by simp [Env.consAnonList]
            have hwfE : Env.WellFormedAndLive D Δ (liftContext Γ Ξ σ.applyLft) E :=
              hcons ▸ hinv.core.wellFormedAndLive
            have haccm := bcEnvAccess_mut_of_noShared hacc (hnoshared c hcm hexc)
            obtain ⟨τ_m, hacc_m, hlayout_m⟩ := source_access_layout ht hinj₀ hsig hw hb haccm
            simp only [substCapa, instantiateValueWithSymbolicIds] at hacc_m hlayout_m
            rw [hαs] at hlayout_m
            obtain ⟨ts_m, hlen_m, rfl, hargs_m⟩ := hlayout_m.adt_right
            have hwa_m := envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_m
            obtain ⟨Ω_r', hwrite_r, hlayout_r, hw'⟩ :=
              source_folded_branch (γs := (γs c).map some) ν₀ σ η himages hD
                (fun x _ => ht.closed x) hdecl hc hw hacc hwa_m hlen_m hargs_m hb
                hwritec
            have hγsl : ((γs c).map some).map (Option.map σ.applyLft) =
                ((γs c).map σ.applyLft).map some := by
              simp only [List.map_map, Function.comp_def, Option.map_some]
            rw [hγsl] at hwrite_r
            obtain ⟨η', hinput, hagreeη⟩ := runtime_namespace_permutation E hinj (imported ∪ ∅)
            have hwΩ' := actual_source_wellFormed hinv η'
            rw [← hinput] at hacc_m hwrite_r
            have hwr := Call.envWrite_wellFormed hD hwrite_r (Call.envAccess_read hacc_m) hwΩ'
              (unfold_cons_compat_exists hD hdecl hc (envAccess_wellFormed hwΩ' hacc_m))
            obtain ⟨i_r, Pi⟩ := π
            obtain ⟨i_l, c', θ₀, υs, ηs', φ', hc', hpl, hm, hu, hbot, hnd, hlenη⟩ :=
              unfold_transfer η' hinv hacc_m hdecl
            obtain ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, -⟩ | ⟨τs', vs, V, rfl⟩ := hshape
            swap
            · exact (Place.adt_variants_absurd hwfE.toWellFormed (Place.immut_of_mut hpl)
                hplace).elim
            obtain ⟨heqv, -⟩ := Place.adt_agree hwfE.toWellFormed (Place.immut_of_mut hpl) hplace
            injection heqv with _ hcc'
            subst hcc'
            have hfl := ht.reveal Ξ _ (γs c') hsig (hfresh c' hcm)
            obtain ⟨Ω₀, Ω₁, θ₁, τs₁, υs₀, φ₀, hr₀, -, hpl₀, hm₀, -, hw₁, hinv₁, hsub, hall,
              hvars, hframes, hk₁, hP3r, hNRm, hRRm, hSyR⟩ := reveal_sim_framed (Φ := Φ) hD hinv hacc_m hdecl hc' hpl hm hu hbot hnd
                (hlenη ▸ hfl) hwrite_r
            have hγΓ : ∀ γ ∈ (γs c').map σ.applyLft, γ ∉ (liftContext Γ Ξ σ.applyLft).lifetimes := by
              intro γ hγ hΓm
              have hm' : γ ∈ ((γs c').map σ.applyLft).toFinset ∩
                  (liftContext Γ Ξ σ.applyLft).lifetimes :=
                Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hΓm⟩
              rw [hfl.2.2] at hm'
              exact Finset.notMem_empty γ hm'
            have hγne : (γs c').map σ.applyLft ≠ [] := by
              intro h
              apply hexc
              apply List.eq_nil_of_length_eq_zero
              rw [← hfl.1, h, List.length_nil]
            have hΓc : liftContext Γ (Γs c') σ.applyLft =
                (liftContext Γ Ξ σ.applyLft).extend ((γs c').map σ.applyLft) [] := by
              rw [hΓs c' hcm]
              exact liftContext_extend_nil Γ Ξ σ.applyLft (γs c')
            have hsig' : ∀ α ∈ f_d.lifetimes, α ∈ (Γs c').frozen := by
              rw [hΓs c' hcm, BC.LftCtx.extend_nil_frozen]
              exact hsig
            have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ η' :=
              fun s hs => (hagreeη s hs).trans (hagree s hs)
            have hsubset : (Ωs c' hcm).symbolicIds ⊆ Ω_s.symbolicIds :=
              envWrite_symbolicIds_subset hwritec
                ((source_unfold_symbolicIds_subset hD hdecl hc).trans
                  (envRead_symbolicIds_subset (envAccess_read hacc)))
            have hp' : PreparedSourceNamespace (imported.image ν₀)
                ((∅ : Finset SymbolicId).image ν₀) (Ωs c' hcm) := by
              unfold PreparedSourceNamespace at hprepared ⊢
              exact hprepared.mono_left
                (Finset.union_subset_union hsubset (Finset.Subset.refl _))
            have hbsy : blockSymbolicIds b = ∅ :=
              Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
            have hbfixed : blockWithSymbolicIds ν₀ b = b := by
              apply checking_block_fixed
              intro s hs
              rw [hbsy] at hs
              exact (Finset.notMem_empty s hs).elim
            have hsmall : BC.Statement.blockRank b <
                BC.Statement.rank (BC.Statement.match p branches) :=
              BC.Statement.blockRank_lt_match_branch hget
            have hbody := hbodies c' hcm
            rw [hbeq, ← hbfixed] at hbody
            have hinv₁' : Env.SimInvariant D Δ (liftContext Γ (Γs c') σ.applyLft) [] Ω₁ := by
              rw [hΓc]
              exact hinv₁
            have hpend : EnvPendingLayout D Δ.toBC (liftContext Γ (Γs c') σ.applyLft)
                (Ω₁.toBCWithSymbolicIds η') (instantiateEnvWithSymbolicIds ν₀ σ (Ωs c' hcm)) := by
              rw [hΓc]
              exact ⟨Ω_r', hsub, fun _ => hall, hwr, hlayout_r⟩
            have hΓ₀ : ∀ a ∈ Γ₀.frozen, a ∈ (liftContext Γ Ξ σ.applyLft).lifetimes :=
              fun a ha => BC.LftCtx.live_sub_lifetimes _ a
                ((liftContext_live _ _ _ _).mpr (.inl (hf₀ ha)))
            obtain ⟨out, hebody, hresult⟩ :=
              hBlocks b hsmall (Φ := Φ) hinj₀ η'.injective hagree' himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
                hsig' hw' hinv₁' (.inr hpend) (hvars Γ₀ hΓ₀ hv) (hsaved.trans hframes.of_lift) hbody
                hΦ (hP3r _ _ (fun _ => hL) hP3)
            rw [hΓc] at hebody
            obtain ⟨root, hl₀, -⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
                Read root (BC.PathElems.toLLBCA Pi)
                  (.adt T c' false (some (αs.map (Option.map σ.applyLft), θ₁)) τs₁ υs₀
                    ((γs c').map σ.applyLft) none φ₀) := by
              cases place_envRead hpl₀ with
              | base hl hrd => exact ⟨_, hl, hrd⟩
            have hw₁' : EnvWrite (Ω₀.rename (renameMap ((γs c').map σ.applyLft)
                ((γs c').map σ.applyLft))) ⟨i_l, BC.PathElems.toLLBCA Pi⟩
                (.adt T c' true none τs₁ (υs₀.map (Value.rename (renameMap
                  ((γs c').map σ.applyLft) ((γs c').map σ.applyLft)))) [] none false) Ω₁ := by
              rw [Env.rename_renameMap_self, Values.rename_renameMap_self]
              exact hw₁
            have hroot := prepareCheckingMap_prepared hprepared
            simp only [Finset.image_empty, Finset.union_empty] at hroot
            have hfinal := SourceResult.recheck himported hroot
              (hresult.mono (hout c' hcm))
            have hst : EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) Ω₀ n
                ((BC.Statement.match p branches).subst σ) out := by
              simp only [BC.Statement.subst, substCtorBranches_eq_map]
              exact .match rfl (Place.immut_of_mut hpl₀)
                (BC.PartialMap.getElem?_map_of_getElem? hget)
                (fun _ => ⟨hm₀.noShared hl₀, .emptyDead rfl⟩) (fresh_self hfl.2.1 hγΓ) rfl rfl
                (fun h => absurd h hγne) (fun _ => hw₁') (.refl rfl) hebody
                (Env.VariantsValid.of_hidden hinv₁.core.wellFormedAndLive.allLive
                  hinv₁.hiddenWf.2.2.1)
            rw [hΓc] at hfinal
            exact ⟨Ω₀, out, hr₀, fun h => (h.1 p branches rfl).elim, hst,
              hfinal.prependOn hframes.of_lift
                ⟨fun _ hP3 => ⟨hk₁ _ (fun _ => hL) hP3, hP3r _ _ (fun _ => hL) hP3⟩, hNRm.mono hL,
                  hRRm.mono_m342 hL, hSyR.mono hL⟩⟩
          have hγ : γs c = [] := List.eq_nil_of_length_eq_zero (by
            have h := (hfresh c hcm).1
            rwa [hexc, List.length_nil] at h)
          have hΓc : Γs c = _ := hΓs c hcm
          rw [hγ, BC.LftCtx.extend_nil_nil] at hΓc
          have hwrite := hwritec
          rw [hγ, List.map_nil] at hwrite
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_folded_branch ν₀ σ η himages hD (fun x _ => ht.closed x) hdecl hc hw hacc
              (envAccess_wellFormed (actual_source_wellFormed hinv ν) hacc_a)
              hlen hargs hb hwrite
          simp only [List.map_nil, show ∀ n αs τs, T_d.fieldTypesExists n αs τs [] =
              T_d.fieldTypes n αs τs from fun n αs τs =>
            BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0] at hwrite_a
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf', hk', hRk'⟩ := hbranch Ω_a' hexc hwrite_a
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs c hcm).symbolicIds ⊆ Ω_s.symbolicIds :=
            envWrite_symbolicIds_subset hwrite
              ((source_unfold_symbolicIds_subset hD hdecl hc).trans
                (envRead_symbolicIds_subset (envAccess_read hacc)))
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) (Ωs c hcm) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          have hbody := hbodies c hcm
          rw [hΓc, hbeq] at hbody
          rw [← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (.inl (hb'.trans hlayout_a)) hv' (hsaved.trans (hf'.toOn _)) hbody
              hΦ (Env.TrackedUnexposed.refine_m258B href hP3)
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout c hcm))
          have hst : EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n
              ((BC.Statement.match p branches).subst σ) out := by
            rcases hshape with ⟨cons, αs', τs', vs, ηs, ζ, φ, rfl, hηs⟩ | ⟨τs', vs, V, rfl⟩
            · obtain rfl := hηs hexc
              refine evalStmt_match_unhidden (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
            · refine .matchVariants (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
          exact sourceNoPrefix ⟨out, hst,
            hfinal.prepend hf' (.of_carry (fun _ => hk' _ _ fun _ => hL) (fun hP =>
              Env.TrackedUnexposed.refine_m258B href hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.refine_m258B href h)
                (Refine.anchors_iff href hD)) (.ofF_m342 hRk')
              ((Refine.synStep_m372B href hD).toCarry _))⟩
      | matchVariants he hacc hdecl hbounds hcover hwrites hbodies hout =>
          injection he with hp hbranches
          subst hp
          subst hbranches
          rename_i π T ts T_d V Ωs outs
          obtain ⟨τ_a, hacc_a, hlayout⟩ :=
            source_access_layout ht hinj₀ hsig hw hb hacc
          simp only [substCapa] at hacc_a
          rw [instantiateValueWithSymbolicIds_variants] at hlayout
          obtain ⟨us, W, rfl, hlenτ, hτ, -, hnoneW, hlensW, hfieldsW⟩ := hlayout.variants_right
          obtain ⟨c, υs_a, v_m, π_v, hυa, hplace, hshape, hbranch⟩ :=
            source_match_variants (imported ∪ ∅) hD hinj hinv hv hacc_a hdecl
          obtain ⟨υs, hυ⟩ : ∃ υs, BC.Variants.lookup V c = some υs := by
            cases h' : BC.Variants.lookup V c with
            | none =>
                have hn : BC.Variants.lookup (V.map (Option.map (List.map
                    (instantiateValueWithSymbolicIds ν₀ σ)))) c = none := by
                  rw [BC.Variants.lookup_map_optMap, h']
                  rfl
                rw [(hnoneW c).mpr hn] at hυa
                cases hυa
            | some υs => exact ⟨υs, rfl⟩
          have hυi : BC.Variants.lookup (V.map (Option.map (List.map
              (instantiateValueWithSymbolicIds ν₀ σ)))) c =
              some (υs.map (instantiateValueWithSymbolicIds ν₀ σ)) := by
            rw [BC.Variants.lookup_map_optMap, hυ]
            rfl
          have hcm : c ∈ branches := hcover c υs hυ
          obtain ⟨b, hget⟩ := BC.PartialMap.mem_dom_iff.mp hcm
          have hbeq : branches[c]'hcm = b := by
            obtain ⟨_, he⟩ := BC.PartialMap.getElem?_eq_some_iff.1 hget
            exact he
          obtain ⟨η, hη⟩ := exists_namespace_permutation hinj₀
            (sourceCallerSymbolicIds f_d σ saved)
          have himages (a : String) (ha : a ∈ f_d.tyVarCtx.names) :
              (σ.applyTy a).substSymbolicIds η = (σ.applyTy a).substSymbolicIds ν₀ := by
            apply BC.Ty.substSymbolicIds_congr
            intro s hs
            apply hη
            apply Finset.mem_union_right
            exact (mem_foldl_union (fun a => (σ.applyTy a).symbolicIds) f_d.typeVars ∅ s).mpr
              (Or.inr ⟨a, ha, hs⟩)
          have hwrite := hwrites c hcm υs hυ
          have hl := hlensW c υs_a _ hυa hυi
          obtain ⟨Ω_a', hwrite_a, hlayout_a, hw'⟩ :=
            source_variants_branch ν₀ σ η himages hD hdecl hw hacc hυ
              (by simpa using hlenτ) (fun i hi hi' => hτ i hi (by simpa using hi'))
              hl (fun k hk hk' => hfieldsW c υs_a _ hυa hυi k hk hk') hb hwrite
          obtain ⟨E', ν', href, hi', hn', ha', hb', hv', hf', hk', hRk'⟩ := hbranch Ω_a' hwrite_a
          have hagree' : NamespaceAgrees (imported ∪ ∅) ν₀ ν' :=
            fun s hs => (ha' s hs).trans (hagree s hs)
          have hsubset : (Ωs c hcm).symbolicIds ⊆ Ω_s.symbolicIds := by
            refine envWrite_symbolicIds_subset hwrite ?_
            intro s hs
            apply envRead_symbolicIds_subset (envAccess_read hacc)
            rw [BC.Ty.mem_symbolicIds_variants]
            simp only [BC.Ty.symbolicIds] at hs
            obtain ⟨u, hu, hsu⟩ := ((mem_foldl_union BC.Ty.symbolicIds υs ∅ s).mp hs).resolve_left
              (Finset.notMem_empty s)
            exact ⟨υs, BC.Variants.lookup_mem hυ, u, hu, hsu⟩
          have hp' : PreparedSourceNamespace (imported.image ν₀)
              ((∅ : Finset SymbolicId).image ν₀) (Ωs c hcm) := by
            unfold PreparedSourceNamespace at hprepared ⊢
            exact hprepared.mono_left (Finset.union_subset_union hsubset (Finset.Subset.refl _))
          have hbsy : blockSymbolicIds b = ∅ :=
            Finset.subset_empty.mp ((constructor_branch_symbolicIds hget).trans hsymbols)
          have hbfixed : blockWithSymbolicIds ν₀ b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          have hbody := hbodies c hcm υs hυ
          rw [hbeq, ← hbfixed] at hbody
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall (Φ := Φ) hinj₀ hn' hagree' himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
              hsig hw' hi' (.inl (hb'.trans hlayout_a)) hv' (hsaved.trans (hf'.toOn _)) hbody
              hΦ (Env.TrackedUnexposed.refine_m258B href hP3)
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          have hfinal := SourceResult.recheck himported hroot
            (hresult.mono (hout c hcm υs hυ))
          have hst : EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) E n
              ((BC.Statement.match p branches).subst σ) out := by
            rcases hshape with ⟨cons, αs', τs', vs, φ, rfl⟩ | ⟨τs', vs, V', rfl⟩
            · refine evalStmt_match_unhidden (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
            · refine .matchVariants (branches := branches.map (BC.Block.subst σ))
                ?_ hplace ?_ (href.toRaw hD hinv) hebody (simInvariant_variantsValid hi')
              · simp only [BC.Statement.subst, substCtorBranches_eq_map]
              · exact BC.PartialMap.getElem?_map_of_getElem? hget
          exact sourceNoPrefix ⟨out, hst,
            hfinal.prepend hf' (.of_carry (fun _ => hk' _ _ fun _ => hL) (fun hP =>
              Env.TrackedUnexposed.refine_m258B href hP)
              (Env.NCarryR_m262B.of_anchorsEq_m262B
                (fun _ _ h => Env.TrackedUnexposed.refine_m258B href h)
                (Refine.anchors_iff href hD)) (.ofF_m342 hRk')
              ((Refine.synStep_m372B href hD).toCarry _))⟩
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
  | loop b =>
      cases n with
      | zero =>
          exact sourceNoPrefix ⟨.outOfFuel, .loopOutOfFuel rfl rfl rfl, _, hρ,
            trivial, trivial, trivial⟩
      | succ n' =>
          subst protectedSymbols
          have hbsy : blockSymbolicIds b = ∅ := Finset.subset_empty.mp hsymbols
          have hbfixed (η : SymbolicId → SymbolicId) : blockWithSymbolicIds η b = b := by
            apply checking_block_fixed
            intro s hs
            rw [hbsy] at hs
            exact (Finset.notMem_empty s hs).elim
          simp only [statementWithSymbolicIds, hbfixed] at hbc
          cases hbc with
          | loop he hle hsub hvalid hbody hloop hOut =>
              injection he with hb'
              subst hb'
              subst Out
              rename_i Ξf Ωf Out_b
              have hsigf : ∀ α ∈ f_d.lifetimes, α ∈ Ξf.frozen :=
                fun α ha => hle.2.1 α (hsig α ha)
              have hwf := envSubtype_wellFormed hD hsub hw
              obtain ⟨ρe, hρe, hsubSource, hsubActual, hp⟩ :=
                ht.subtype ν₀ imported ∅ Ξ Ω_s Ωf (E.toBCWithSymbolicIds ν)
                  hinj₀ himported hprepared hsig hw hsub (fun p hp => (hwf p hp).1.toLCv)
                  (actual_source_wellFormed hinv ν) hb
              have hleActual := ht.context Ξ Ξf hsig hle
              have hvalidActual := ht.valid ν₀ Ξf (Ωf.substSymbolicIds ρe) hinj₀
                (env_allValid_substSymbolicIds ρe hvalid)
              obtain ⟨E₁, ν₁, hentry, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁, hk₁⟩ :=
                source_loop_entry (imported ∪ ∅) hinv hinj hv hleActual hsubActual hvalidActual
              have hagree₁ : NamespaceAgrees (imported ∪ ∅) ν₀ ν₁ :=
                fun s hs => (ha₁ s hs).trans (hagree s hs)
              have hwρe := env_wellFormed_substSymbolicIds ρe hwf
              obtain ⟨C, hbodyρ, hC⟩ := (renamedCheckingBodyMap ρe hD hρe.1).block
                hD hbody hbsy hsigf hwf (Ωf.substSymbolicIds ρe) hwρe (.refl _)
              simp only [id_eq, hbfixed] at hbodyρ
              rw [← hbfixed ν₀] at hbodyρ
              obtain ⟨hstmtLower, hblockLower⟩ := hLower n' (by omega)
              obtain ⟨out, hebody, hresult⟩ := hblockLower b (Φ := Φ) hinj₀ hn₁ hagree₁ himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp ht hty hf₀ hcs₀
                hsigf hwρe hi₁ (.inl (hb₁ ▸ BC.Env.LayoutEquivalent.refl _)) hv₁
                (hsaved.trans (hf₁.toOn _)) hbodyρ hΦ ((hk₁.1 _ _).2 hP3)
              have hresult₀ := SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρe.1 hC hresult
              have hroot := prepareCheckingMap_prepared hprepared
              simp only [Finset.image_empty, Finset.union_empty] at hroot
              cases hlift : out.lift with
              | some out' =>
                  have hfinal := SourceResult.recheck himported hroot (hresult₀.lift hlift)
                  refine sourceNoPrefix ⟨out', .loopExit ?_ rfl hleActual hentry
                    hi₁.core.wellFormedAndLive.allLive hebody hlift
                    (Env.VariantsValid.of_hidden hi₁.core.wellFormedAndLive.allLive
                      hi₁.hiddenWf.2.2.1),
                    hfinal.prepend hf₁ ⟨fun _ hP => ⟨(hk₁.1 _ _).1, (hk₁.1 _ _).2 hP⟩,
                      hk₁.2.1 _, .ofF_m342 hk₁.2.2.1, hk₁.2.2.2 _⟩⟩
                  simp only [BC.Statement.subst]
              | none =>
                  cases out with
                  | abort => cases hlift
                  | outOfFuel => cases hlift
                  | state r Ξo Eo =>
                      obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe⟩ :=
                        hresult₀
                      cases o with
                      | state rs Ξs Ωs =>
                          obtain ⟨hr', hΞ, hΩ⟩ := hrel
                          subst rs
                          subst Ξo
                          obtain ⟨hsig', hw', hp'⟩ := hgood r Ξs Ωs rfl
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
                                  obtain ⟨hleBack, hsubBack⟩ := (hloop _ _ _ hmem).2 rfl
                                  have hloop : BC.EvalStmt D f_d.tyVarCtx Ξs Ωs (.loop b)
                                      {q | ∃ p ∈ Out_b, p.lift = some q} :=
                                    .loop rfl hleBack hsubBack hvalid hbody hloop rfl
                                  have hwρh := env_wellFormed_substSymbolicIds ρh hw'
                                  obtain ⟨Cloop, hloopρ, hCloop⟩ :=
                                    (renamedCheckingBodyMap ρh hD hρh.1).statement hD
                                      hloop (by simpa only [statementSymbolicIds] using hbsy) hsig' hw'
                                      (Ωs.substSymbolicIds ρh) hwρh (.refl _)
                                  simp only [id_eq, statementWithSymbolicIds, hbfixed] at hloopρ
                                  have hcheck : BC.EvalStmt D f_d.tyVarCtx Ξs
                                      (Ωs.substSymbolicIds ρh) (statementWithSymbolicIds ν₀ (.loop b)) Cloop := by
                                    simpa only [statementWithSymbolicIds, hbfixed] using hloopρ
                                  obtain ⟨E₀', out', -, hE₀', heloop, hloopResult⟩ :=
                                    hstmtLower (.loop b) (Φ := Φ) hinj₀ hμ hag himported
                                      (by simpa only [statementSymbolicIds, hbsy] using
                                        (Finset.empty_subset ∅ : (∅ : Finset SymbolicId) ⊆ ∅))
                                      rfl hp' ht hty hf₀ hcs₀ hsig' hwρh hisim.1
                                      (hΩ.resolve_right fun h => nomatch h.1) hframe.2.1
                                      ((hsaved.trans (hf₁.toOn _)).trans hframe.1) hcheck hΦ
                                      (hframe.2.2.1 hΦ ((hk₁.1 _ _).2 hP3)).2
                                  obtain rfl := hE₀' ⟨fun _ _ h => (nomatch h),
                                    fun _ _ _ _ _ h => (nomatch h), fun _ _ _ _ h => (nomatch h)⟩
                                  have hfinal := SourceResult.recheck himported hroot
                                    (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1
                                      hCloop hloopResult)
                                  refine sourceNoPrefix ⟨out', .loopContinue ?_ rfl hleActual
                                    hentry hi₁.core.wellFormedAndLive.allLive hebody heloop
                                    (Env.VariantsValid.of_hidden
                                      hi₁.core.wellFormedAndLive.allLive hi₁.hiddenWf.2.2.1),
                                    hfinal.prependOn ((hf₁.toOn _).trans hframe.1)
                                      (OutcomeCarry.trans ⟨fun _ hP =>
                                        ⟨(hk₁.1 _ _).1, (hk₁.1 _ _).2 hP⟩,
                                        hk₁.2.1 _, .ofF_m342 hk₁.2.2.1, hk₁.2.2.2 _⟩
                                        hframe.2.2)⟩
                                  simp only [BC.Statement.subst]
          | assign he | abort he | nop he | «return» he | «break» he | «continue» he
          | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | matchVariants he
          | call he | callPtr he =>
              cases he
  | call p f αs τs ops =>
      have hsempty : statementSymbolicIds (.call p f αs τs ops) = ∅ :=
        Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)
      have hsyntax (η : SymbolicId → SymbolicId) :
          statementWithSymbolicIds η (.call p f αs τs ops) = .call p f αs τs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.call p f αs τs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      rw [hsyntax ρ, source_call_namespace
        (fun s hs => hagree s (Finset.mem_union_left _ hs)) himported
        (source_call_arguments_wellFormed hbc) hsempty] at htarget
      have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
        fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : Γ₀.constraints ⊆ (liftContext Γ Ξ σ.applyLft).constraints :=
        fun c hc => Finset.mem_union_left _ (hcs₀ hc)
      simp only [BC.Statement.subst] at htarget ⊢
      have hτsym : ∀ τ ∈ τs.map (BC.Ty.subst σ), τ.symbolicIds = ∅ := by
        have hs₀ := hsempty
        simp only [statementSymbolicIds, Finset.union_eq_empty] at hs₀
        intro τ hτ
        obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
        exact value_subst_symbolicIds_empty ht.argsSymbolFree
          (((BC.Tys.foldl_symbolicIds_eq_empty τs ∅).mp hs₀.1).2 τ₀ h₀)
      /- The realization pass before a call (round m106I): a leading reorganization to a state
         `E'` with the caller's old landing clauses, the same BC view, hidden lifetimes, anchor
         pairs and frames below; the result is prepended back to `E`. Its target gives the
         caller's readiness `Env.CallReady` (round m407B). -/
      obtain ⟨E', hrE, hinv', hL', hP', hto, hhid, hanc, hout, hvarT, hN'⟩ :=
        hinv.callRealize_m106I
      have himg : E'.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto]
      rw [← himg] at htarget
      obtain ⟨out, he, hi, hn, hframe, -⟩ :=
        hcall (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (Φ := fun k => Φ k ∪ ((liftContext Γ Ξ σ.applyLft).frozen \ Γ.live))
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hτsym hty hf hcs hinv' ⟨hL', hP', Env.CallReady.ofPass_m407B hinv' hN'⟩
          (hvarT Γ₀ hv) htarget
          (fun k => (hΦ k).trans Finset.subset_union_left)
          (hP3.of_outFrames_eq hout).liftExempt_m262B
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E'' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      have hft : FrameTransport E.outFrames E'.outFrames := by
        rw [hout]
        exact FrameTransport.refl _
      exact ⟨E', out, hrE, fun h => absurd rfl (h.2.1 _ _ _ _ _), he,
        (SourceResult.of_sim hρ hi hC hn₀ (hframe.unlift_m239B hL)).prepend hft
          (OutcomeCarry.of_outFrames (fun _ => Env.KillCarry.of_outFrames_eq hout
            (fun a ha => hhid ▸ ha) fun q hq => hanc ▸ hq) hout
            (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
              fun p => by rw [hanc])
            (.ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [hhid])
              fun p => by rw [hanc])
            (Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [hhid])
              fun p => by rw [hanc]))⟩
  | callPtr p op αs ops =>
      have hsempty : statementSymbolicIds (.callPtr p op αs ops) = ∅ := by
        simp [statementSymbolicIds, operandSymbolicIds_empty]
      have hsyntax (η : SymbolicId → SymbolicId) :
          statementWithSymbolicIds η (.callPtr p op αs ops) = .callPtr p op αs ops := by
        apply checking_statement_fixed
        intro s hs
        rw [hsempty] at hs
        exact (Finset.notMem_empty s hs).elim
      rw [hsyntax ν₀] at hbc
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbolicIds ν) (.callPtr p op αs ops) Out hinj₀ himported rfl
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw
        (actual_source_wellFormed hinv ν) hb
      have hoperand : instantiateOperandWithSymbolicIds ν₀ σ = BC.Operand.subst σ :=
        funext (instantiateOperandWithSymbolicIds_eq_subst ν₀ σ)
      rw [hsyntax ρ] at htarget
      simp only [instantiateStatementWithSymbolicIds, hoperand] at htarget
      have hf : Γ₀.frozen ⊆ (liftContext Γ Ξ σ.applyLft).frozen :=
        fun α ha => liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : Γ₀.constraints ⊆ (liftContext Γ Ξ σ.applyLft).constraints :=
        fun c hc => Finset.mem_union_left _ (hcs₀ hc)
      simp only [BC.Statement.subst]
      /- The realization pass before a call (round m106I), as for `call`. -/
      obtain ⟨E', hrE, hinv', hL', hP', hto, hhid, hanc, hout, hvarT, hN'⟩ :=
        hinv.callRealize_m106I
      have himg : E'.toBCWithSymbolicIds ν = E.toBCWithSymbolicIds ν := by
        simp only [Env.toBCWithSymbolicIds, hto]
      rw [← himg] at htarget
      obtain ⟨out, he, hi, hn, hframe⟩ :=
        callPtr_frozen_induction_step hcall
          (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (Φ := fun k => Φ k ∪ ((liftContext Γ Ξ σ.applyLft).frozen \ Γ.live))
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hty hf hcs hinv' ⟨hL', hP', Env.CallReady.ofPass_m407B hinv' hN'⟩
          (hvarT Γ₀ hv) htarget
          (fun k => (hΦ k).trans Finset.subset_union_left)
          (hP3.of_outFrames_eq hout).liftExempt_m262B
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E'' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      have hft : FrameTransport E.outFrames E'.outFrames := by
        rw [hout]
        exact FrameTransport.refl _
      exact ⟨E', out, hrE, fun h => absurd rfl (h.2.2 _ _ _ _), he,
        (SourceResult.of_sim hρ hi hC hn₀ (hframe.unlift_m239B hL)).prepend hft
          (OutcomeCarry.of_outFrames (fun _ => Env.KillCarry.of_outFrames_eq hout
            (fun a ha => hhid ▸ ha) fun q hq => hanc ▸ hq) hout
            (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout)
              fun p => by rw [hanc])
            (.ofF_m342 fun _ => Env.RCarryF_m297A.of_hidAnc_m342 hout (fun a => by rw [hhid])
              fun p => by rw [hanc])
            (Env.SynCarry_m372B.of_outFramesIff_m372B hout (fun a => by rw [hhid])
              fun p => by rw [hanc]))⟩

/-- A pending subtyping of the actual environment is realized by a `Reorg-Subtype` step,
    after which the actual environment is layout equivalent to the target again. -/
private theorem source_pending_realization
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {E : Env} {ν : SymbolicId → SymbolicId} {Ω_t : BC.Env}
    (S : Finset SymbolicId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (h : BC.Env.LayoutEquivalent D (E.toBCWithSymbolicIds ν) Ω_t ∨
      EnvPendingLayout D Δ.toBC Γ (E.toBCWithSymbolicIds ν) Ω_t) :
    ∃ E' ν', Reorg D Δ Γ E Γ E' ∧ Env.SimInvariant D Δ Γ [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧
      BC.Env.LayoutEquivalent D (E'.toBCWithSymbolicIds ν') Ω_t ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames ∧ (∀ L Φ, Env.KillCarry D Δ L Φ Γ E Γ E' ∧
        (Env.TrackedUnexposed D L Φ E → Env.TrackedUnexposed D L Φ E')) ∧
      (∀ F, Env.NCarryR_m262B D F E E') ∧
      (∀ L : Finset Lifetime, Env.RCarryF_m297A D Δ L Γ E Γ E') ∧
      ∀ F, Env.SynCarry_m372B F E E' := by
  rcases h with h | ⟨Ω_m, hsub, hvalid, -, hl⟩
  · exact ⟨E, ν, .refl, hi, hν, fun _ _ => rfl, h, hv, .refl _, fun _ _ => ⟨.refl _ _, id⟩,
      fun _ => .refl _ _, fun _ => .refl _ _, fun _ => .refl _ _⟩
  · obtain ⟨E', ν', hs, hi', hν', ha, hb, hv', hf, hk⟩ :=
      source_loop_entry S hi hν hv ⟨fun _ h => h, fun _ h => h, fun _ _ h => h⟩ hsub
        (hvalid (Env.SimInvariant.image_allValid hi ν))
    refine ⟨E', ν', .single (.subtype rfl hs hi'.core.wellFormedAndLive.allLive
      (Env.VariantsValid.of_hidden hi'.core.wellFormedAndLive.allLive hi'.hiddenWf.2.2.1)), hi', hν',
      ha, ?_, hv', hf, hk⟩
    rw [hb]
    exact hl

private theorem evalBlock_prepend_reorg {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ₁ : BC.LftCtx} {E E₁ : Env} {n : Nat} {b : BC.Block} {o : Outcome}
    (hr : Reorg D Δ Γ E Γ₁ E₁) (h : EvalBlock D Δ Γ₁ E₁ n b o) :
    EvalBlock D Δ Γ E n b o := by
  cases h with
  | empty hb hr' ho => exact .empty hb (hr.trans hr') ho
  | seqContinue hb hr' hs ht => exact .seqContinue hb (hr.trans hr') hs ht
  | seqExit hb hr' hs hn => exact .seqExit hb (hr.trans hr') hs hn

/-- The source block chooses a prepared reorganization before its head; a pending
    subtyping left by the previous statement is realized first. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed)
    (b : BC.Block)
    (hStatements : ∀ s : BC.Statement, BC.Statement.rank s < BC.Statement.blockRank b →
      SourceStatementLayoutFor D Δ Γ₀ n s)
    (hBlocks : ∀ tail : BC.Block, BC.Statement.blockRank tail < BC.Statement.blockRank b →
      SourceBlockLayoutFor D Δ Γ₀ n tail) : SourceBlockLayoutFor D Δ Γ₀ n b := by
  intro Γ Ξ Φ f_d σ saved E₀ ν₀ ν imported protectedSymbols Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw
    hinv₀ hb₀ hv₀ hsaved₀ hbc hΦ hP3₀
  have hLc : ∀ Ξc, Γ.live ⊆ (liftContext Γ Ξc σ.applyLft).frozen :=
    fun Ξc α ha => liftContext_caller_frozen Γ Ξc σ.applyLft ha
  have hL := hLc Ξ
  obtain ⟨E, ν', hpre, hinv, hinj', hagree', hb, hv, hfpre, hkpre⟩ :=
    source_pending_realization (imported ∪ protectedSymbols) hinv₀ hinj hv₀ hb₀
  have hagreeE : NamespaceAgrees (imported ∪ protectedSymbols) ν₀ ν' :=
    fun s hs => (hagree' s hs).trans (hagree s hs)
  have hsaved : FrameTransportOn Γ.live saved E.outFrames := hsaved₀.trans (hfpre.toOn _)
  have hP3 : Env.TrackedUnexposed D (fun _ => Γ.live) Φ E := (hkpre.1 _ _).2 hP3₀
  suffices hcore : ∃ out,
      EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) E n (BC.Block.subst σ b) out ∧
      SourceResult D Δ Γ₀ Φ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbolicIds
        (liftContext Γ Ξ σ.applyLft) E Out out by
    obtain ⟨out, he, hresult⟩ := hcore
    exact ⟨out, evalBlock_prepend_reorg hpre he,
      hresult.prepend hfpre ⟨fun _ hP => ⟨(hkpre.1 _ _).1, (hkpre.1 _ _).2 hP⟩, hkpre.2.1 _,
        .ofF_m342 hkpre.2.2.1, hkpre.2.2.2 _⟩⟩
  clear hinv₀ hb₀ hv₀ hsaved₀ hagree' hagree hinj hP3₀
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, E', ν', hr, hi', hinj', hagree', hb', hv', hf', hk', hN', hR', hS'⟩,
            hs', hw', hp'⟩ :=
            ht.reorg ν₀ ν' imported protectedSymbols _ _ _ _ E hinj₀ hinj' hagreeE
              himported hprepared hprotectedEmpty hsig hw hinv hb hv hsaved hreorg
          have hresult := hlayout
          rw [← hb'] at hresult
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hi' hresult hv'
              (Set.mem_singleton _) hs' hw').prependOn hf'.of_lift (.of_prepared hk' hN' hR' hS' hL)⟩
      | seq he => cases he
  | cons s tail =>
      subst protectedSymbols
      have hs : statementSymbolicIds s = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_left hsymbols)
      have hbsy : blockSymbolicIds tail = ∅ := Finset.subset_empty.mp
        (Finset.Subset.trans Finset.subset_union_right hsymbols)
      have hsfixed (η : SymbolicId → SymbolicId) : statementWithSymbolicIds η s = s := by
        apply checking_statement_fixed
        intro t ht
        rw [hs] at ht
        exact (Finset.notMem_empty t ht).elim
      have hbfixed (η : SymbolicId → SymbolicId) : blockWithSymbolicIds η tail = tail := by
        apply checking_block_fixed
        intro t ht
        rw [hbsy] at ht
        exact (Finset.notMem_empty t ht).elim
      simp only [blockWithSymbolicIds, hsfixed, hbfixed] at hbc
      cases hbc with
      | empty he => cases he
      | seq he hreorg hhead htail hexit hOut =>
          injection he with heS heT
          subst heS
          subst heT
          subst Out
          rename_i Ξ₁ Ω₁ Out_s cont
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, E₁, ν₁, hr, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁, hk₁, hN₁, hR₁, hS₁⟩,
            hs₁, hw₁, hp₁⟩ :=
            ht.reorg ν₀ ν' imported ∅ _ _ _ _ E hinj₀ hinj' hagreeE
              himported hprepared rfl hsig hw hinv hb hv hsaved hreorg
          rw [← hb₁] at hlayout
          have hwρ := env_wellFormed_substSymbolicIds ρ hw₁
          obtain ⟨C, hheadρ, hC⟩ := (renamedCheckingBodyMap ρ hD hρ.1).statement
            hD hhead hs hs₁ hw₁ (Ω₁.substSymbolicIds ρ) hwρ (.refl _)
          simp only [id_eq, hsfixed] at hheadρ
          rw [← hsfixed ν₀] at hheadρ
          obtain ⟨E₂, out, hr₂, -, hehead, hresult⟩ :=
            hStatements s (BC.Statement.rank_lt_blockRank_cons s tail) (Φ := Φ) hinj₀ hn₁ ha₁ himported
              (by simp only [hs, Finset.empty_subset]) rfl hp₁ ht hty hf₀ hcs₀
              hs₁ hwρ hi₁ hlayout hv₁ (hsaved.trans hf₁.of_lift) hheadρ hΦ
              (((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).1 hΦ hP3).2)
          have hresult₀ := hresult.of_checkingFamily saved hD ht.closed hinj₀ hρ.1 hC
          have hroot := prepareCheckingMap_prepared hprepared
          simp only [Finset.image_empty, Finset.union_empty] at hroot
          by_cases hunit : out.isUnit
          · obtain ⟨Ξo, Eo, rfl⟩ := hunit
            obtain ⟨ρh, hρh, hisim, ⟨μ, hμ, hag, o, hmem, hrel, hgood⟩, hframe⟩ := hresult₀
            cases o with
            | state r Ξs Ωs =>
                obtain ⟨hr', hΞ, hΩ⟩ := hrel
                subst r
                subst Ξo
                obtain ⟨hsig', hw', hp'⟩ := hgood .unit Ξs Ωs rfl
                have htail₀ := htail _ hmem Ξs Ωs rfl
                have hwρh := env_wellFormed_substSymbolicIds ρh hw'
                obtain ⟨Ctail, htailρ, hCtail⟩ :=
                  (renamedCheckingBodyMap ρh hD hρh.1).block hD htail₀ hbsy hsig' hw'
                    (Ωs.substSymbolicIds ρh) hwρh (.refl _)
                simp only [id_eq, hbfixed] at htailρ
                rw [← hbfixed ν₀] at htailρ
                obtain ⟨out', hetail, htailResult⟩ :=
                  hBlocks tail (BC.Statement.blockRank_lt_blockRank_cons s tail) (Φ := Φ)
                    hinj₀ hμ hag himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
                    hsig' hwρh hisim.1 (hΩ.imp_right And.right) hframe.2.1
                    ((hsaved.trans hf₁.of_lift).trans hframe.1) htailρ hΦ
                    (hframe.2.2.1 hΦ ((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).1 hΦ hP3).2).2
                have hfinal := SourceResult.mono
                  (Out' := ⋃ (p) (hp : p ∈ Out_s), cont p hp)
                  (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1 hCtail htailResult)
                  (fun q hq => Set.mem_iUnion.mpr ⟨.state .unit Ξs Ωs,
                    Set.mem_iUnion.mpr ⟨hmem, hq⟩⟩)
                have hfixed := SourceResult.recheck himported hroot hfinal
                refine ⟨out', .seqContinue ?_ (hr.trans hr₂) hehead hetail,
                  hfixed.prependOn (hf₁.of_lift.trans hframe.1)
                    ((OutcomeCarry.of_prepared hk₁ hN₁ hR₁ hS₁ hL).trans hframe.2.2)⟩
                simp only [BC.Block.subst]
          · have hfinal := SourceResult.recheck himported hroot
              (SourceResult.sequence_exit hresult₀ hunit hexit)
            refine ⟨out, .seqExit (b_tail := BC.Block.subst σ tail) ?_ (hr.trans hr₂) hehead
              hunit,
              hfinal.prependOn hf₁.of_lift (.of_prepared hk₁ hN₁ hR₁ hS₁ hL)⟩
            simp only [BC.Block.subst]

private theorem source_at_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀) (n : Nat) :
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

theorem source_statement_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceStatementAt D Δ Γ₀ n :=
  SourceStatementLayoutAt.exact (source_at_with_calls hD hcall.frozen n).1

theorem source_block_with_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall.frozen n).2

theorem source_block_with_frozen_calls {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStepProt D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
