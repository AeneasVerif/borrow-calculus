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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.ExpandGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Saturate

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

theorem source_loop_entry
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γf : LftCtx}
    {E : Env} {ν : SymbolId → SymbolId} {Ωf : BC.Env}
    (S : Finset SymbolId) (hi : Env.SimInvariant D Δ Γ [] E)
    (hν : Function.Injective ν)
    (hv : ∀ b ∈ E.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hle : Γ.Le Γf) (hhc : Γf.hconstraints ⊆ Γ.hconstraints)
    (hsubBC : BC.EnvSubtype D Δ.toBC Γ.toBC (E.toBCWithSymbols ν) Ωf)
    (hvalid : BC.Env.AllValidLifetimes Γf.toBC Ωf) :
    ∃ E' ν', EnvSubtype D Δ (.ext Γ) E E' ∧ Env.SimInvariant D Δ Γf [] E' ∧
      Function.Injective ν' ∧ NamespaceAgrees S ν ν' ∧ E'.toBCWithSymbols ν' = Ωf ∧
      (∀ b ∈ E'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport E.outFrames E'.outFrames := by
  have hle' : (Γ.toBC).Le Γf.toBC := LftCtx.toBC_le hle
  have hliveΓ := LftCtxWellFormed.live_eq_of_le hle'
  have hvalidΓ : BC.Env.AllValidLifetimes Γ.toBC Ωf := fun p hp =>
    BC.Value.AllValidLifetimes.monoLive
      (fun α hα => by simpa only [BC.LftLive, hliveΓ] using hα) (hvalid p hp)
  have hsub : BC.EnvSubtype D Δ.toBC Γ (E.toBCWithSymbols ν) Ωf :=
    EnvSubtype.of_toBC hi hvalidΓ hsubBC
  obtain ⟨η, hinput, hagree⟩ := runtime_namespace_permutation E hν S
  rw [← hinput] at hsub
  have hs₀ := envSubtype_renameSymbols η.symm hi.core.wellFormedAndLive.declsWf
    (actual_source_wellFormed hi η) hsub
  rw [toBCWithSymbols_perm_pullback] at hs₀
  have hvalid₀ := env_allValid_substSymbols η.symm hvalid
  obtain ⟨E', hs, hi', hb, hout, hv'⟩ := loop_entry_realization hi hv hle hhc hs₀
    (fun p hp => BC.Value.AllValidLifetimes.mono (fun _ h => LftCtx.live_of_toBC_live h)
      (hvalid₀ p hp))
    (BCEnvHiddenFree.of_toBC (env_allValid_substSymbols η.symm hvalidΓ))
  refine ⟨E', η, hs, hi', η.injective, hagree, ?_, hv', ?_⟩
  · exact (congrArg (BC.Env.substSymbols η) hb).trans (env_substSymbols_perm_symm ..)
  · rw [hout]
    exact .refl _

theorem _root_.BorrowCheck.LLBCA.LftCtx.extendC_empty (Γ : LftCtx) :
    Γ.extendC ∅ = Γ.toLftCtx := by
  simp [LftCtx.extendC, BC.LftCtx.extend, BC.LftCtx.killSet]

/-- `InstExists` without instantiation: the view of the existential lifetimes, with no
    added constraint, keeps the context and the environment (whose hidden constraints are
    closed and valid). -/
theorem _root_.BorrowCheck.LLBCA.InstExists.self {Γ : LftCtx} {Ω : Env} {π : Path} {T : String}
    {n : Nat} {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime}
    (hr : EnvRead Ω π (.adt T n cons αs? τs υs ηs)) (hshc : ShcClosed Γ Ω)
    (hhcv : HiddenConstraintsValid Γ Ω) : InstExists Γ Ω π Γ Ω :=
  .view (C_H := ∅) (C'_H := ∅) hr (by simp) (by simp)
    ⟨by rw [Finset.empty_union]; exact (LftCtx.extendC_empty Γ).symm,
      (Finset.inter_eq_left.mpr Γ.hiddenLive).symm⟩ hshc hhcv rfl

/-- The LLBCα context of a loop: the BC loop context `Ξf` of `toBC(Γ)`, with the hidden
    lifetimes of `Γ`. -/
theorem _root_.BorrowCheck.LLBCA.LftCtx.loop_context {Γ : LftCtx} {Ξf : BC.LftCtx}
    (hle : Γ.toBC.Le Ξf) :
    ∃ Γf : LftCtx, Γ.Le Γf ∧ Γf.toBC = Ξf ∧ Γf.hconstraints ⊆ Γ.hconstraints := by
  -- `Γf` is `Ξf` with the hidden lifetimes of `Γ` and the constraints of `Γ` mentioning them;
  -- `toBC(Γ) ≤ Ξf` keeps the live lifetimes (`LftCtxWellFormed.live_eq_of_le`).
  classical
  have hlive : Ξf.live = Γ.live \ Γ.hidden := LftCtxWellFormed.live_eq_of_le hle
  have hbcFree : ∀ c ∈ Ξf.constraints, c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden := by
    intro c hc
    have h := Ξf.liveValid c hc
    rw [hlive] at h
    exact ⟨(Finset.mem_sdiff.mp h.1).2, (Finset.mem_sdiff.mp h.2).2⟩
  have hfrozenLive : ∀ {α}, α ∈ Ξf.frozen → α ∈ Γ.live \ Γ.hidden := fun hα => by
    rw [← hlive]
    exact Ξf.frozenLive hα
  let HC := Γ.constraints.filter (fun c => c.shorter ∈ Γ.hidden ∨ c.longer ∈ Γ.hidden)
  let Γf : LftCtx :=
    { live := Γ.live
      frozen := Ξf.frozen
      constraints := Ξf.constraints ∪ HC
      frozenLive := fun _ hα => (Finset.mem_sdiff.mp (hfrozenLive hα)).1
      liveValid := by
        intro c hc
        rcases Finset.mem_union.mp hc with hc | hc
        · have h := Ξf.liveValid c hc
          rw [hlive] at h
          exact ⟨(Finset.mem_sdiff.mp h.1).1, (Finset.mem_sdiff.mp h.2).1⟩
        · exact Γ.liveValid c (Finset.mem_filter.mp hc).1
      hidden := Γ.hidden
      hiddenLive := Γ.hiddenLive
      hiddenFrozen := by
        apply Finset.eq_empty_of_forall_notMem
        intro α hα
        obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hα
        exact (Finset.mem_sdiff.mp (hfrozenLive hf)).2 hh
      hiddenConstraints := by
        intro c hc hs
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hs (hbcFree c hc).1
        · exact Γ.hiddenConstraints c (Finset.mem_filter.mp hc).1 hs }
  have htoBC : Γf.toBC = Ξf := by
    apply BC.LftCtx.ext
    · exact hlive.symm
    · rfl
    · ext c
      constructor
      · intro hc
        obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp hc
        rcases Finset.mem_union.mp hc with hc | hc
        · exact hc
        · rcases (Finset.mem_filter.mp hc).2 with h | h
          · exact absurd h hs
          · exact absurd h hl
      · intro hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hbcFree c hc⟩
  have hctx : BC.Ctx.Le Γ Γf := by
    refine ⟨fun c hc => ?_, fun x hx => BC.LftDead.mem hx⟩
    by_cases hh : c.shorter ∈ Γ.hidden ∨ c.longer ∈ Γ.hidden
    · exact BC.LftLe.assum (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc, hh⟩))
    · have hcb : c ∈ Γ.toBC.constraints := Finset.mem_filter.mpr ⟨hc, not_or.mp hh⟩
      have h1 := hle.2.2 _ _ (BC.LftLe.assum hcb)
      rw [← htoBC] at h1
      exact LftLe.of_toBC_not_hidden (Γ := Γf) (not_or.mp hh).1 h1
  refine ⟨Γf, ⟨⟨fun _ h => h, fun _ h => hle.2.1 _ h, fun _ _ h => hctx.lftLe h⟩, rfl⟩, htoBC,
    fun c hc => ?_⟩
  obtain ⟨hc, hl⟩ := Finset.mem_filter.mp hc
  rcases Finset.mem_union.mp hc with hc | hc
  · exact absurd hl (hbcFree c hc).2
  · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, hl⟩

/-- The LLBCα context of a callee loop. -/
theorem liftContext_loop_context {Γ Ξ Ξf : BC.LftCtx} {σ : Lifetime → Lifetime}
    {Γc : LftCtx} (hΓc : Γc.toBC = liftContext Γ Ξ σ)
    (hle : (liftContext Γ Ξ σ).Le (liftContext Γ Ξf σ)) :
    ∃ Γcf : LftCtx, Γc.Le Γcf ∧ Γcf.toBC = liftContext Γ Ξf σ ∧
      Γcf.hconstraints ⊆ Γc.hconstraints :=
  LftCtx.loop_context (hΓc ▸ hle)

/-- Construct source statement executions with complete caller evidence.
The CALL interface can recurse only on strictly smaller runtime fuel. -/
private theorem source_statement_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀)
    (hLower : ∀ m, m < n → SourceStatementLayoutAt D Δ Γ₀ m ∧ SourceBlockLayoutAt D Δ Γ₀ m)
    (s : BC.Statement)
    (hBlocks : ∀ b : BC.Block, BC.Statement.blockRank b < BC.Statement.rank s →
      SourceBlockLayoutFor D Δ Γ₀ n b) : SourceStatementLayoutFor D Δ Γ₀ n s := by
  intro Γ Ξ Γc f_d σ saved E ν₀ ν imported protectedSymbols Hs Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw hvs
    hinv hsat hΓc hb hv hsaved hbc
  have hρ := prepareCheckingMap_prepared hprepared
  have hfixed := preparedCheckingMap_env hρ
    (Finset.subset_union_left : Ω_s.symbols ⊆ Ω_s.symbols ∪ protectedSymbols.image ν₀)
  have hstate (r : BC.Result) (hm : BC.Outcome.state r Ξ Ω_s ∈ Out) :
      SourceResult D Δ Γ₀ Γ f_d σ ν₀ imported protectedSymbols Ω_s.symbols Γc.hidden E Out
        (.state r Γc E) := by
    apply source_state_result (Ω_s := Ω_s) hρ hinj hagree
    · simpa only [hfixed] using hprepared
    · exact hinv
    · exact hΓc
    · simpa only [hfixed] using hb
    · exact hv
    · exact hm
    · exact hsig
    · exact hw
    · exact hvs
  cases s with
  | abort =>
      cases hbc with
      | abort he hOut =>
          subst Out
          exact ⟨.abort, .abort rfl rfl, _, hρ, trivial, trivial, trivial⟩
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
        Ξ Ω_s (E.toBCWithSymbols ν) (.assign p rv) Out hinj₀ himported
        (fun a ha => (Finset.notMem_empty a (hprotectedEmpty ▸ hsymbols ha)).elim)
        hprotectedEmpty hprepared
        (by simpa only [statementWithSymbols, rvalueWithSymbols_eq_self] using hbc) hsig hw hvs
        (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self,
        instantiateStatementWithSymbols, instantiateRvalueWithSymbols_eq_subst] at htarget
      have hf : Γ₀.frozen ⊆ Γc.frozen := fun α ha => by
        change α ∈ Γc.toBC.frozen
        rw [hΓc]
        exact liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : ∀ c ∈ Γ₀.constraints,
          BC.LftLe Γc (some c.shorter) (some c.longer) := fun c hc => by
        have h : c ∈ (liftContext Γ Ξ σ.applyLft).constraints :=
          Finset.mem_union_left _ (hcs₀ hc)
        rw [← hΓc] at h
        exact .assum (Finset.mem_filter.mp h).1
      have hrvsym : RvalueFnArgsSymbolFree (rv.subst σ) :=
        rvalueFnArgsSymbolFree_subst ht.argsSymbolFree
          (RvalueFnArgsSymbolFree.of_symbols (Finset.subset_empty.mp (hprotectedEmpty ▸ hsymbols)))
      rcases assign_sim_framed_extending_namespace hinj (imported ∪ protectedSymbols)
          hf hcs hty hrvsym hinv hv (hsat (fun _ h => by cases h))
          (by simpa only [statementWithSymbols, rvalueWithSymbols_eq_self, ← hΓc] using htarget) with
        ⟨η, Γ', E', hη, he, hΓ', hi, hm, hout, hv'⟩ | habort
      swap
      · exact ⟨.abort, habort, _, hρ, trivial, trivial, trivial⟩
      have hn : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C
          (.state .unit Γ' E') := by
        refine ⟨η, η.injective, ?_, by rw [hΓ']; exact hm⟩
        intro s hs
        exact (hη s hs).trans (hagree s hs)
      have hframe : OutcomeFrame Γ₀ Γc.hidden E
          (.state .unit Γ' E') :=
        ⟨HFrameTransport.of_plain_ctx hout
          (by have h := congrArg BC.LftCtx.frozen hΓ'; exact fun _ hx => h ▸ hx)
          hi.1.core.outerFrozen, payloads_frozen_transfer
          (by have h := congrArg BC.LftCtx.frozen hΓ'; exact h) hv'
          (var_payload_frozenValue hi.1)⟩
      exact ⟨_, he, SourceResult.of_sim hρ hi hC hn hframe⟩
  | free p =>
      obtain ⟨ρ, C, hρ, hsource, htarget, hC⟩ := ht.statement ν₀ imported protectedSymbols
        Ξ Ω_s (E.toBCWithSymbols ν) (.free p) Out hinj₀ himported
        (by simp only [statementSymbols, Finset.empty_subset])
        hprotectedEmpty hprepared hbc hsig hw hvs (actual_source_wellFormed hinv ν) hb
      simp only [statementWithSymbols, instantiateStatementWithSymbols] at htarget
      rw [← hΓc] at htarget
      suffices hrun : ∃ out,
          EvalStmt D Δ Γc E n (.free p) out ∧
          Outcome.Sim D Δ C out ∧
          Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out ∧
          OutcomeFrame Γ₀ Γc.hidden E out by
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
          have hmem : BC.Outcome.state .unit Γc.toBC
              (E'.toBCWithSymbols ν) ∈
              ({BC.Outcome.state .unit Γc.toBC Ω_r'} :
                Set BC.Outcome) := by
            simp only [Set.mem_singleton_iff, himage]
          refine ⟨_, heval, ⟨hinv', ν, hinj, hmem⟩,
            ⟨ν, hinj, hagree, hmem⟩, ?_, hv'⟩
          rw [hframes]
          exact HFrameTransport.refl _ _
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
          rw [← hΓc] at hacc_a
          obtain ⟨q, ⟨transparent, lv⟩, π_v, hplace, htype⟩ :=
            source_literalPlace_layout hinj hinv (hsat (fun _ h => by cases h)) hacc_a hlayout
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
                hsig hw hvs hinv hΓc hb hv hsaved hbody
            refine ⟨out, .switchBranch
              (branches := branches.map (BC.Block.subst σ))
              (fallback := BC.Statement.substFallback σ fallback)
              ?_ hplace rfl ?_ hebody, hresult.mono (houts lv b hget)⟩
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
                    hsig hw hvs hinv hΓc hb hv hsaved hbody
                refine ⟨out, .switchFallback
                  (branches := branches.map (BC.Block.subst σ))
                  ?_ hplace rfl ?_ hebody, hresult.mono (hfout b hfall)⟩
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
          rw [← hΓc] at hacc_a
          have hτ : τ_a = .symbolic s .bool := by
            cases hlayout with
            | refl he => exact he
            | tuple he he' | mutBorrow he he' | shrBorrow he he' | mutLoan he he'
            | shrLoan he he' | resBorrow he he' | resLoan he he' | box he he'
            | adt he he' | cons he he' | bot he he' | ifThenElse he he' | fnPtr he he' => cases he'
          subst hτ
          obtain ⟨s_r, vis, transparent, c, π_v, hguard, hrawAccess, hplace⟩ :=
            source_symbolicPlace_tagged hinj hinv (hsat (fun _ h => by cases h)) hacc_a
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
          have hsaved' : HFrameTransport Hs Γc.hidden saved (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            have hnot : ∀ q ∈ saved.bindings, s_r ∉ q.2.toBC.symbols :=
              fun q hq hm => hnotSaved (Env.symbols_of_mem hq
                (Value.toBC_symbols_subset q.2 hm))
            exact hsaved.expandFn hnot hguardsOut
          have hf' : FrameTransport E.outFrames (E.expandFn s_r c).outFrames := by
            rw [Env.expand_outFrames]
            exact (FrameTransport.refl _).expandFn hnotOut hguardsOut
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
              hsig hw' (hvs.expandFn s c) hi' hΓc hb' (hvars (payloadBase Γ₀ Γc.hidden) hv)
              hsaved' hbody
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
            ?_ ?_ ?_ ?_ (by
              have h := EnvAccess.of_toBC (σ := id) (k := .immut) hinv (fun _ hk => by cases hk)
                (by simpa only [Env.toBCWithSymbols_id] using hrawAccess)
              simpa only [Env.toBCWithSymbols_id] using h) hplace rfl
            (Env.Expand.expandFn _ _ E (fun q hq =>
              (hinv.core.wellFormedAndLive.toWellFormed.bindingsWf q
                (by simpa only [Env.consAnonList_nil] using hq)).weak hD))
            hebody, hfinal.prepend (HFrameTransport.of_plain hf' (subset_refl _))⟩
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
          rw [← hΓc] at hacc_a
          obtain ⟨cons, αs, τs', vs, ηs, π_v, hplace⟩ :=
            source_matchPlace_cons hinj hinv (hsat (fun _ h => by cases h)) hacc_a hlayout
          rw [← hbfixed] at hbody
          have hsmall : BC.Statement.blockRank b <
              BC.Statement.rank (BC.Statement.match p branches) :=
            BC.Statement.blockRank_lt_match_branch hget
          obtain ⟨out, hebody, hresult⟩ :=
            hBlocks b hsmall hinj₀ hinj hagree himported
              (by simp only [hbsy, Finset.empty_subset]) rfl hprepared ht hty hf₀ hcs₀
              hsig hw hvs hinv hΓc hb hv hsaved hbody
          refine ⟨out, .match
            (branches := branches.map (BC.Block.subst σ))
            ?_ hplace ?_ (InstExists.self hplace.read_at_output
              (by simpa [Env.consAnonList] using hinv.shcClosed)
              (by simpa [Env.consAnonList] using hinv.hiddenConstraintsValid)) (.refl rfl) hebody,
            hresult.mono hout⟩
          · simp only [BC.Statement.subst, substCtorBranches_eq_map]
          · exact BC.PartialMap.getElem?_map_of_getElem? hget
      | matchAdt he hacc hdecl hbounds hcover hinst hwrites hbodies hout =>
          -- TODO(exadt-w3): Match-Adt in the callee under the extended rules. The BC branch
          -- `k` instantiates the existential lifetimes of the constructor (`BC.InstExists`,
          -- `γs? k`, context `Γs k`) and writes `fieldTypes k αs τs (γs? k)`; the source
          -- side must realize this with an LLBCα `InstExists` on the folded value
          -- (`source_match_folded` at `γs? k`) and continue in a callee context `Γc_k` with
          -- `toBC(Γc_k) = liftContext Γ (Γs k) σ`, then apply `hBlocks` there (the previous
          -- proof, without existentials, is kept in `.exadt/SourceExecution_matchAdt_w19_before.lean`).
          exact sorry
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | loop he | call he | callPtr he => cases he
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
                  hinj₀ himported hprepared hsig hw hsub (fun p hp => (hwf p hp).1.toLCv)
                  (actual_source_wellFormed hinv ν) hb
              have hleActual := ht.context Ξ Ξf hsig hle
              have hvalidActual := ht.valid ν₀ Ξf (Ωf.substSymbols ρe) hinj₀
                (env_allValid_substSymbols ρe hvalid)
              obtain ⟨Γcf, hleC, hΓcf, hhcC⟩ := liftContext_loop_context hΓc hleActual
              obtain ⟨E₁, ν₁, hentry, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁⟩ :=
                source_loop_entry (imported ∪ ∅) hinv hinj hv hleC hhcC (hΓc ▸ hsubActual)
                  (hΓcf ▸ hvalidActual)
              replace hf₁ := HFrameTransport.of_plain hf₁ hleC.2.subset
              have hagree₁ : NamespaceAgrees (imported ∪ ∅) ν₀ ν₁ :=
                fun s hs => (ha₁ s hs).trans (hagree s hs)
              have hwρe := env_wellFormed_substSymbols ρe hwf
              obtain ⟨C, hbodyρ, hC⟩ := (renamedCheckingBodyMap ρe hD hρe.1).block
                hD hbody hbsy hsigf hwf hvalid (Ωf.substSymbols ρe) hwρe (.refl _)
              simp only [id_eq, hbfixed] at hbodyρ
              rw [← hbfixed ν₀] at hbodyρ
              obtain ⟨hstmtLower, hblockLower⟩ := hLower n' (by omega)
              obtain ⟨out, hebody, hresult⟩ := hblockLower b hinj₀ hn₁ hagree₁ himported
                (by simp only [hbsy, Finset.empty_subset]) rfl hp ht hty hf₀ hcs₀
                hsigf hwρe (env_allValid_substSymbols ρe hvalid) hi₁ hΓcf (hb₁ ▸ BC.Env.LayoutEquivalent.refl _)
                (payloads_frozen_hidden_mono hleC.2.subset hv₁)
                (hsaved.trans hf₁) hbodyρ
              have hresult₀ := SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρe.1 hC hresult
              have hroot := prepareCheckingMap_prepared hprepared
              simp only [Finset.image_empty, Finset.union_empty] at hroot
              cases hlift : out.lift with
              | some out' =>
                  have hfinal := SourceResult.recheck himported hroot (hresult₀.lift hlift)
                  refine ⟨out', .loopExit ?_ rfl hleC hentry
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
                      | state rs Ξs Ωs =>
                          obtain ⟨hr', hΞ, hΩ⟩ := hrel
                          subst rs
                          obtain ⟨hsig', hw', hp', hvs'⟩ := hgood r Ξs Ωs rfl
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
                                      hloop (by simpa only [statementSymbols] using hbsy) hsig' hw' hvs'
                                      (Ωs.substSymbols ρh) hwρh (.refl _)
                                  simp only [id_eq, statementWithSymbols, hbfixed] at hloopρ
                                  have hcheck : BC.EvalStmt D f_d.tyVarCtx Ξs
                                      (Ωs.substSymbols ρh) (statementWithSymbols ν₀ (.loop b)) Cloop := by
                                    simpa only [statementWithSymbols, hbfixed] using hloopρ
                                  obtain ⟨out', heloop, hloopResult⟩ :=
                                    hstmtLower (.loop b) hinj₀ hμ hag himported
                                      (by simpa only [statementSymbols, hbsy] using
                                        (Finset.empty_subset ∅ : (∅ : Finset SymbolId) ⊆ ∅))
                                      rfl hp' ht hty hf₀ hcs₀ hsig' hwρh
                                      (env_allValid_substSymbols ρh hvs') hisim.1
                                      (fun h => absurd rfl (h b)) hΞ hΩ hframe.2
                                      ((hsaved.trans hf₁).trans hframe.1) hcheck
                                  have hfinal := SourceResult.recheck himported hroot
                                    (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1
                                      hCloop hloopResult)
                                  refine ⟨out', .loopContinue ?_ rfl hleC hentry
                                    hi₁.core.wellFormedAndLive.allLive hebody heloop,
                                    hfinal.prepend (hf₁.trans hframe.1)⟩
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
        Ξ Ω_s (E.toBCWithSymbols ν) (.call p f αs τs ops) Out hinj₀ himported
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw hvs
        (actual_source_wellFormed hinv ν) hb
      rw [hsyntax ρ, source_call_namespace
        (fun s hs => hagree s (Finset.mem_union_left _ hs)) himported
        (source_call_arguments_wellFormed hbc) hsempty] at htarget
      have hf : Γ₀.frozen ⊆ Γc.frozen := fun α ha => by
        change α ∈ Γc.toBC.frozen
        rw [hΓc]
        exact liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : Γ₀.constraints ⊆ Γc.toBC.constraints := fun c hc => by
        have h : c ∈ (liftContext Γ Ξ σ.applyLft).constraints :=
          Finset.mem_union_left _ (hcs₀ hc)
        rwa [← hΓc] at h
      simp only [BC.Statement.subst] at htarget ⊢
      rw [← hΓc] at htarget
      have hτsym : ∀ τ ∈ τs.map (BC.Value.subst σ), τ.symbols = ∅ := by
        have hs₀ := hsempty
        simp only [statementSymbols, Finset.union_eq_empty] at hs₀
        intro τ hτ
        obtain ⟨τ₀, h₀, rfl⟩ := List.mem_map.mp hτ
        exact value_subst_symbols_empty ht.argsSymbolFree
          (((BC.Values.foldl_symbols_eq_empty τs ∅).mp hs₀.1).2 τ₀ h₀)
      obtain ⟨out, he, hi, hn, hframe, -⟩ :=
        hcall (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hτsym hty hf hcs hinv (hsat (fun _ h => by cases h)) hv htarget
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      exact ⟨out, he, SourceResult.of_sim hρ hi hC hn₀ hframe⟩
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
        Ξ Ω_s (E.toBCWithSymbols ν) (.callPtr p op αs ops) Out hinj₀ himported
        (by rw [hsempty]; exact Finset.empty_subset _) hprotectedEmpty hprepared hbc hsig hw hvs
        (actual_source_wellFormed hinv ν) hb
      have hoperand : instantiateOperandWithSymbols ν₀ σ = BC.Operand.subst σ :=
        funext (instantiateOperandWithSymbols_eq_subst ν₀ σ)
      rw [hsyntax ρ] at htarget
      simp only [instantiateStatementWithSymbols, hoperand] at htarget
      rw [← hΓc] at htarget
      have hf : Γ₀.frozen ⊆ Γc.frozen := fun α ha => by
        change α ∈ Γc.toBC.frozen
        rw [hΓc]
        exact liftContext_caller_frozen Γ Ξ σ.applyLft (hf₀ ha)
      have hcs : Γ₀.constraints ⊆ Γc.toBC.constraints := fun c hc => by
        have h : c ∈ (liftContext Γ Ξ σ.applyLft).constraints :=
          Finset.mem_union_left _ (hcs₀ hc)
        rwa [← hΓc] at h
      simp only [BC.Statement.subst]
      obtain ⟨out, he, hi, hn, hframe⟩ :=
        callPtr_frozen_induction_step hcall
          (fun m hm => SourceBlockLayoutAt.exact (hLower m hm).2)
          (protectedSymbols := imported ∪ protectedSymbols)
          hinj hty hf hcs hinv (hsat (fun _ h => by cases h)) hv htarget
      have hn₀ : Outcome.NamespaceResult ν₀ (imported ∪ protectedSymbols) C out := by
        cases out with
        | outOfFuel => trivial
        | abort => trivial
        | state r Ξ' E' =>
            obtain ⟨ν', hn', ha', hm⟩ := hn
            exact ⟨ν', hn', fun s hs => (ha' s hs).trans (hagree s hs), hm⟩
      exact ⟨out, he, SourceResult.of_sim hρ hi hC hn₀ hframe⟩

/-- The source block chooses a prepared reorganization before its head. -/
private theorem source_block_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {n : Nat}
    (hD : D.WellFormed)
    (b : BC.Block)
    (hStatements : ∀ s : BC.Statement, BC.Statement.rank s < BC.Statement.blockRank b →
      SourceStatementLayoutFor D Δ Γ₀ n s)
    (hBlocks : ∀ tail : BC.Block, BC.Statement.blockRank tail < BC.Statement.blockRank b →
      SourceBlockLayoutFor D Δ Γ₀ n tail) : SourceBlockLayoutFor D Δ Γ₀ n b := by
  intro Γ Ξ Γc f_d σ saved E ν₀ ν imported protectedSymbols Hs Ω_s Out
    hinj₀ hinj hagree himported hsymbols hprotectedEmpty hprepared ht hty hf₀ hcs₀ hsig hw hvs
    hinv hΓc hb hv hsaved hbc
  cases b with
  | nil =>
      cases hbc with
      | empty he hreorg hOut =>
          subst Out
          obtain ⟨ρ, hρ, hsource, hchecking,
            ⟨Ω_a', hactual, hlayout, Γc', E', ν', hΓc', hr, hi', hinj', hagree', hb', hv', hf'⟩,
            hs', hw', hp'⟩ :=
            ht.reorg ν₀ ν imported protectedSymbols _ _ _ _ E Γc Hs hinj₀ hinj hagree
              himported hprepared hprotectedEmpty hsig hw hinv hΓc hb hv hsaved hreorg
          have hresult := hlayout
          rw [← hb'] at hresult
          exact ⟨_, .empty rfl hr rfl,
            (source_state_result hρ hinj' hagree' hp' hi' hΓc' hresult hv'
              (Set.mem_singleton _) hs' hw' (hreorg.allValid hvs)).prepend hf'⟩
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
            ⟨Ω_a', hactual, hlayout, Γc₁, E₁, ν₁, hΓc₁, hr, hi₁, hn₁, ha₁, hb₁, hv₁, hf₁⟩,
            hs₁, hw₁, hp₁⟩ :=
            ht.reorg ν₀ ν imported ∅ _ _ _ _ E Γc Hs hinj₀ hinj hagree
              himported hprepared rfl hsig hw hinv hΓc hb hv hsaved hreorg
          rw [← hb₁] at hlayout
          -- Saturation of the hidden constraints before the statement (Lean-only).
          obtain ⟨Γs, hrs, hextS, hΓs, his, hsat⟩ := hi₁.saturate
          replace hf₁ := hf₁.trans
            (HFrameTransport.of_plain (FrameTransport.refl _) hextS.2.2.1.symm.subset)
          have hr := Reorg.trans hr hrs
          have hwρ := env_wellFormed_substSymbols ρ hw₁
          have hv₁s := hreorg.allValid hvs
          obtain ⟨C, hheadρ, hC⟩ := (renamedCheckingBodyMap ρ hD hρ.1).statement
            hD hhead hs hs₁ hw₁ hv₁s (Ω₁.substSymbols ρ) hwρ (.refl _)
          simp only [id_eq, hsfixed] at hheadρ
          rw [← hsfixed ν₀] at hheadρ
          obtain ⟨out, hehead, hresult⟩ :=
            hStatements s (BC.Statement.rank_lt_blockRank_cons s tail) hinj₀ hn₁ ha₁ himported
              (by simp only [hs, Finset.empty_subset]) rfl hp₁ ht hty hf₀ hcs₀
              hs₁ hwρ (env_allValid_substSymbols ρ hv₁s) his (fun _ => hsat) (hΓs.trans hΓc₁) hlayout
              (payloads_frozen_hidden_mono hextS.2.2.1.symm.subset hv₁) (hsaved.trans hf₁)
              hheadρ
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
                obtain ⟨hsig', hw', hp', hvs'⟩ := hgood .unit Ξs Ωs rfl
                have htail₀ := htail _ hmem Ξs Ωs rfl
                have hwρh := env_wellFormed_substSymbols ρh hw'
                obtain ⟨Ctail, htailρ, hCtail⟩ :=
                  (renamedCheckingBodyMap ρh hD hρh.1).block hD htail₀ hbsy hsig' hw' hvs'
                    (Ωs.substSymbols ρh) hwρh (.refl _)
                simp only [id_eq, hbfixed] at htailρ
                rw [← hbfixed ν₀] at htailρ
                obtain ⟨out', hetail, htailResult⟩ :=
                  hBlocks tail (BC.Statement.blockRank_lt_blockRank_cons s tail)
                    hinj₀ hμ hag himported
                    (by simp only [hbsy, Finset.empty_subset]) rfl hp' ht hty hf₀ hcs₀
                    hsig' hwρh (env_allValid_substSymbols ρh hvs') hisim.1 hΞ hΩ hframe.2
                    ((hsaved.trans hf₁).trans hframe.1) htailρ
                have hfinal := SourceResult.mono
                  (Out' := {q | ∃ p ∈ Out_s, q ∈ cont p})
                  (SourceResult.of_checkingFamily saved hD ht.closed hinj₀ hρh.1 hCtail htailResult)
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
    (hD : D.WellFormed) (hcall : CallFrozenInductionStep D Δ Γ₀) (n : Nat) :
    SourceBlockAt D Δ Γ₀ n :=
  SourceBlockLayoutAt.exact (source_at_with_calls hD hcall n).2

end BorrowCheck.LLBCA.Call
