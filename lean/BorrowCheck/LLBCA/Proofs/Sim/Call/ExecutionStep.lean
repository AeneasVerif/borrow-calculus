module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.LayoutBoundary
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceArguments
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.OutputFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.ReturnFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Destination
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.InputTyping
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem instantiateValue_id (σ : BC.Subst) (τ : BC.Value) :
    instantiateValueWithSymbols id σ τ = τ.subst σ := by
  revert σ
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ σ : BC.Subst, instantiateValueWithSymbols id σ τ = τ.subst σ)
    (motive_2 := fun τs => ∀ σ : BC.Subst,
      τs.map (instantiateValueWithSymbols id σ) = τs.map (BC.Value.subst σ))
    (t := τ)
  case lit | bot | symbolic =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.subst]
  case var =>
    intro a σ
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
      BC.Value.substSymbols_id (σ.applyTy a)
  case tuple =>
    intro τs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
  case fnPtr =>
    intro n C τs τ ihs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihs σ.shift, ih σ.shift]
    rfl
  case mutBorrow =>
    intro α τp τc ihp ihc σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihc σ]
    rfl
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
    rfl
  case resBorrow =>
    intro α τp β τf ihp ihf σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihf σ]
    rfl
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp σ, ihc σ, ihf σ]
    rfl
  case box =>
    intro τ ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
  case adt =>
    intro T αs τs ih σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih σ]
    rfl
  case cons =>
    intro T c τs υs iht ihv σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihv σ]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ σ
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih₀ σ, ih₁ σ]
  case nil => intro σ; rfl
  case cons =>
    intro τ τs ih ihs σ
    simp only [List.map_cons, ih σ, ihs σ]

private theorem lftVar_LC_map_rename {A : List Nat} {f : Lifetime → Lifetime}
    {a : Option BC.LftVar} (ha : BC.LftVar.ClosedIn A a) : BC.LftVar.ClosedIn A (a.map (BC.LftVar.rename f)) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · trivial
  · exact ha


/-- Instantiating with locally closed types preserves `LCv` (closedness outside layout positions). -/
private theorem instantiateValue_LCv (ν : SymbolId → SymbolId) (τ : BC.Value) :
    ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) → τ.LCv A →
      (instantiateValueWithSymbols ν σ τ).LCv A := by
  apply BC.Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) →
      τ.LCv A → (instantiateValueWithSymbols ν σ τ).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat) (σ : BC.Subst), (∀ a, (σ.applyTy a).ClosedIn A) →
      BC.Values.LCv A τs → BC.Values.LCv A (τs.map (instantiateValueWithSymbols ν σ)))
    (t := τ)
  case lit | symbolic =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
  case var =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry
  case tuple =>
    intro τs ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ih A σ hσ h
  case mutBorrow =>
    intro α τp τc ihp ihc A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ih A σ hσ h.2⟩
  case resBorrow =>
    intro α τp β τf ihp ihf A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1,
      lftVar_LC_map_rename h.2.2.1, ihf A σ hσ h.2.2.2⟩
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨lftVar_LC_map_rename h.1, ihp A σ hσ h.2.1, ihc A σ hσ h.2.2.1,
      lftVar_LC_map_rename h.2.2.2.1, ihf A σ hσ h.2.2.2.2⟩
  case box =>
    intro τ ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ih A σ hσ h
  case bot =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
  case adt =>
    intro T αs τs ih A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv, List.mem_map]
    refine ⟨?_, ih A σ hσ h.2⟩
    rintro _ ⟨b, hb, rfl⟩
    exact lftVar_LC_map_rename (h.1 b hb)
  case cons =>
    intro T c τs υs _ ihv A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ihv A σ hσ h
  case fnPtr =>
    intro n C τs τ ihs ih A σ hσ h
    have hσ' : ∀ a, (σ.shift.applyTy a).ClosedIn (n :: A) := fun a =>
      BC.Value.LC_shiftLft (σ.applyTy a) A 0 n (hσ a)
    simp only [instantiateValueWithSymbols, BC.Value.LCv, List.mem_map]
    refine ⟨?_, ihs (n :: A) σ.shift hσ' h.2.1, ih (n :: A) σ.shift hσ' h.2.2⟩
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨lftVar_LC_map_rename (h.1 c hc).1, lftVar_LC_map_rename (h.1 c hc).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A σ hσ h
    simp only [instantiateValueWithSymbols, BC.Value.LCv]
    exact ⟨ih₀ A σ hσ h.1, ih₁ A σ hσ h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A σ hσ h
    simp only [List.map_cons, BC.Values.LCv]
    exact ⟨ih A σ hσ h.1, ihs A σ hσ h.2⟩

private theorem instantiateEnv_id (σ : BC.Subst) (Ω : BC.Env) :
    instantiateEnvWithSymbols id σ Ω = substEnv σ Ω := by
  unfold instantiateEnvWithSymbols substEnv
  congr 1
  apply List.map_congr_left
  intro p hp
  exact congrArg (Prod.mk p.1) (instantiateValue_id σ p.2)

private theorem operandWithSymbols_identity (op : BC.Operand) :
    operandWithSymbols id op = op := by
  apply BC.Operand.rec
    (motive_1 := fun op => operandWithSymbols id op = op)
    (motive_2 := fun ops => ops.map (operandWithSymbols id) = ops)
    (t := op)
  case move | copy | lit => intros; simp only [operandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [operandWithSymbols, ih]
  case cons =>
    intro T c αs τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbols_identity (rv : BC.Rvalue) :
    rvalueWithSymbols id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | binOp op a b | fnPtr op =>
      simp only [rvalueWithSymbols, operandWithSymbols_identity]
  | mutBorrow | shrBorrow | resBorrow => rfl

mutual
private theorem statementWithSymbols_identity (s : BC.Statement) :
    statementWithSymbols id s = s := by
  cases s with
  | assign p rv => simp only [statementWithSymbols, rvalueWithSymbols_identity]
  | abort | free | «return» | «break» | «continue» | nop => rfl
  | call p f αs τs ops =>
      have htypes : BC.Value.substSymbols id = id := funext BC.Value.substSymbols_id
      have hops : operandWithSymbols id = id := funext operandWithSymbols_identity
      simp only [statementWithSymbols, htypes, hops, List.map_id]
  | callPtr p op ops =>
      have hops : operandWithSymbols id = id := funext operandWithSymbols_identity
      simp only [statementWithSymbols, hops, List.map_id, id_eq]
  | switch p bs fallback =>
      rw [statementWithSymbols, literalBranchesWithSymbols_identity bs,
        fallbackWithSymbols_identity fallback]
  | «match» p bs => rw [statementWithSymbols, constructorBranchesWithSymbols_identity bs]
  | loop b => rw [statementWithSymbols, blockWithSymbols_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

private theorem blockWithSymbols_identity (b : BC.Block) :
    blockWithSymbols id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbols, statementWithSymbols_identity s, blockWithSymbols_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem literalBranchesWithSymbols_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    literalBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem constructorBranchesWithSymbols_identity (bs : BC.PartialMap Nat BC.Block) :
    constructorBranchesWithSymbols id bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchesWithSymbols]
      congr
      funext k h
      exact blockWithSymbols_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem fallbackWithSymbols_identity (fallback : Option BC.Block) :
    fallbackWithSymbols id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbols, blockWithSymbols_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

/-- Actual CALL construction from a strictly smaller-fuel source-body IH.
Every framing premise is built from this call's clauses and held arguments. -/
theorem call_realization_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Ω : Env} {n : Nat}
    {s : BC.Statement} {p₀ : BC.Place} {f₀ : String}
    {αs₀ : List Lifetime} {τs₀ : List BC.Value} {ops₀ : List BC.Operand}
    {Out : Set BC.Outcome}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf)
    (hLower : ∀ m, m < n → SourceBlockAt D Δ Γ₀ m)
    (hShape : s = .call p₀ f₀ αs₀ τs₀ ops₀)
    (hτsym : ∀ τ ∈ τs₀, τ.symbols = ∅)
    (hty : TyVarCtx.WellFormed D Δ Γ₀)
    (hf₀ : Γ₀.frozen ⊆ Γ.frozen) (hcs₀ : Γ₀.constraints ⊆ Γ.constraints)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hvars : ∀ q ∈ Ω.bindings, ∀ {P name w}, Read q.2 P (.var name w) → w.Frozen Γ₀)
    (hbc : BC.EvalStmt D Δ.toBC Γ Ω.toBC s Out) :
    ∃ out, EvalStmt D Δ Γ Ω n s out ∧
      Outcome.Sim D Δ Out out ∧ OutcomeFrame Γ₀ Ω out := by
  cases hbc with
  | assign he => exact absurd (hShape.symm.trans he) (by simp)
  | abort he => exact absurd (hShape.symm.trans he) (by simp)
  | nop he => exact absurd (hShape.symm.trans he) (by simp)
  | «return» he => exact absurd (hShape.symm.trans he) (by simp)
  | «break» he => exact absurd (hShape.symm.trans he) (by simp)
  | «continue» he => exact absurd (hShape.symm.trans he) (by simp)
  | free he => exact absurd (hShape.symm.trans he) (by simp)
  | switch he => exact absurd (hShape.symm.trans he) (by simp)
  | switchSymbolic he => exact absurd (hShape.symm.trans he) (by simp)
  | matchCons he => exact absurd (hShape.symm.trans he) (by simp)
  | matchAdt he => exact absurd (hShape.symm.trans he) (by simp)
  | loop he => exact absurd (hShape.symm.trans he) (by simp)
  | callPtr he => exact absurd (hShape.symm.trans he) (by simp)
  | @call Γ Ω_bc s Out p f αs τs ops f_d m τ_out τ_dest π_dest Ω' Ωs υs
      hs hdecl hlenα hlenτ hmops hminputs hαs hτs hwargs hconstraints
      hmove hforget hcl hstart hops hargs hout hacc hdrop hcompat hwrite hOut =>
      cases n with
      | zero => exact ⟨.outOfFuel, .callOutOfFuel hs rfl rfl, trivial, trivial⟩
      | succ n' =>
          have hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ (Ωs k) op (υs k) (Ωs (k + 1)) := by
            simpa only [hmops] using hops
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes⟩ :=
            arguments_sim_framed hf₀ (fun c hc => .assum (hcs₀ hc)) hty
              hstart hsteps hinv hvars
          have hwf := hD.2 f f_d hdecl
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback⟩ :=
            exists_freshSubst_with_type_fallback f_d Γ αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτ
          have hcontext := callee_context_morphism hwf hσlft hconstraints hfresh
          have hcontextEq := callee_liftContext_equiv hwf hσlft hαs hcontext
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτ hσty hwargs
          have hinputTypes := arguments_have_instantiated_types hwf hσlft hσty htypes
            (by simpa only [hmops] using hargs)
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            apply input_hasType_subst hwf hσlft hσty hget
            change BC.Subtype D Δ.toBC Γ ∅ (values k).toBC _
            rw [htypes k hk]
            exact hargs k (by simpa only [hmops] using hk) x τ hget
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          obtain ⟨hresidual, hargInv, hargFrame, hargVars⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hentrySource : Env.SimInvariant D Δ Γ
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
            simpa only [hleninputs] using hargVars
          have hentry := callee_entry (f_d := f_d) (σ := σ) hentrySource hdeclared
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ.freeze ∅ (values k) (τ.subst σ) := by
            rw [← hleninputs]
            exact hinputTypes
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).AllValidLifetimes Γ.freeze := by
            intro τ hτ
            exact BC.Value.AllValidLifetimes.monoLive
              (Γ := Γ) (Γ' := Γ.freeze) (fun _ hα => hα)
              (signature_subst_allValid hwf hσlft hσty hαs (fun τ h => (hτs τ h).allValid) (List.mem_append_left _ hτ))
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ.live := fun α hα => Γ.frozenLive (hf₀ hα)
          have hτsym' : ∀ τ ∈ τs, τ.symbols = ∅ := by
            have hcall := hShape.symm.trans hs
            injection hcall with _ _ _ hτeq _
            rw [← hτeq]
            exact hτsym
          have htransport := callee_sourceTransport hD hwf hlenτ.symm hσlft hσty hfallback
            hfresh hwargs hτsym' hτs (BC.Values.AllLiveLifetimes.endable hwargs hτs) hmove
            hforget hcl hΓ₀
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          have hi_lift := hi_e.equiv hcontextEq.1 hcontextEq.2
          have hsaved : FrameTransport (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact FrameTransport.refl _
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk f f_d hdecl hwf
          have hprepared := htransport.entry id Ω_e ∅
          have himported : sourceCallerSymbols f_d σ (Ωls ops.length) ⊆
              sourceEntryImportedSymbols f_d σ (Ωls ops.length) Ω_e ∅ := by
            intro symbol hs
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
          have hentryPrepared : Ω_e.toBCWithSymbols id =
              instantiateEnvWithSymbols id σ f_d.env := by
            rw [Env.toBCWithSymbols_id, instantiateEnv_id]
            exact hentryImage
          have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
              (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbols id f_d.body) Out_b := by
            simpa only [blockWithSymbols_identity] using hbodyBC
          obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
            hLower n' (Nat.lt_succ_self _) Function.injective_id Function.injective_id
              (fun _ _ => rfl) himported Finset.subset_union_left
              (callee_source_symbols_empty hwf) hprepared
              htransport hty hΓ₀ hcs₀ hsig
              (fun p hp => (funDecl_env_wellFormed hwf p hp).toV) hi_lift hentryPrepared hv_e hsaved hbodyPrepared
          have hprefix : Reorg D Δ Γ.freeze Ω_e
              (liftContext Γ (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Ω_e :=
            Reorg.single (.equiv hcontextEq.1 hcontextEq.2 rfl)
          have hbodyExec := hbodyLift.reorg_prefix hprefix
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  hs rfl hdecl hlenα hlenτ hwargs rfl hleninputs hσlft hσty hlstart hchain
                  hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial, trivial⟩
          | abort =>
              refine ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  hs rfl hdecl hlenα hlenτ hwargs rfl hleninputs hσlft hσty hlstart hchain
                  hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort])), ?_, trivial⟩
              rw [hOut]
              exact Set.mem_insert _ _
          | state r Γ_b Ω_b =>
              obtain ⟨ρ, hρ, hsim_b, hnamespace_b, hf_b, hv_b⟩ :=
                hbodyResult
              have hi_b := hsim_b.1
              obtain ⟨ν_b, hinj_b, hagree_b, hsource_b⟩ := hnamespace_b
              obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b⟩ :=
                SourceOutcomeWithSymbols.preimage hsource_b
              rw [instantiateEnv_id] at hlayout_b
              rcases hbodyOut _ hmem_b with habort | ⟨Ξ, Ω', he, hbottoms, houtput, hle⟩
              · cases habort
              · -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
                sorry

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym hty hf hc hi hv hbc
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial, trivial⟩
  | succ n =>
    -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
    sorry

end BorrowCheck.LLBCA.Call
