module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceCalls
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.ArgumentsFraming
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
  apply BC.Value.rec
    (motive_1 := fun τ => instantiateValueWithSymbols id σ τ = τ.subst σ)
    (motive_2 := fun τs =>
      τs.map (instantiateValueWithSymbols id σ) = τs.map (BC.Value.subst σ))
    (t := τ)
  case lit | bot | symbolic =>
    intros
    simp only [instantiateValueWithSymbols, BC.Value.subst]
  case var =>
    intro a
    simpa only [instantiateValueWithSymbols, BC.Value.subst, BC.Subst.applyTy] using
      BC.Value.substSymbols_id (σ.applyTy a)
  case tuple =>
    intro τs ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih]
  case mutBorrow =>
    intro α τp τc ihp ihc
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp, ihc]
    rfl
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih]
    rfl
  case resBorrow =>
    intro α τp β τf ihp ihf
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp, ihf]
    rfl
  case resLoan =>
    intro α τp τc β τf ihp ihc ihf
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihp, ihc, ihf]
    rfl
  case box =>
    intro τ ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih]
  case adt =>
    intro T αs τs ih
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih]
    rfl
  case cons =>
    intro T c τs υs iht ihv
    simp only [instantiateValueWithSymbols, BC.Value.subst, ihv]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [instantiateValueWithSymbols, BC.Value.subst, ih₀, ih₁]
  case nil => rfl
  case cons =>
    intro τ τs ih ihs
    simp only [List.map_cons, ih, ihs]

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
  | op op | new op | unOp op a | binOp op a b =>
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
  | switch p bs fallback =>
      rw [statementWithSymbols, literalBranchesWithSymbols_identity bs,
        fallbackWithSymbols_identity fallback]
  | «match» p bs => rw [statementWithSymbols, constructorBranchesWithSymbols_identity bs]
  | loop b => rw [statementWithSymbols, blockWithSymbols_identity b]
termination_by sizeOf s

private theorem blockWithSymbols_identity (b : BC.Block) :
    blockWithSymbols id b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [blockWithSymbols, statementWithSymbols_identity s, blockWithSymbols_identity b]
termination_by sizeOf b

private theorem literalBranchesWithSymbols_identity (bs : List (BC.Literal.Val × BC.Block)) :
    literalBranchesWithSymbols id bs = bs := by
  cases bs with
  | nil => rfl
  | cons branch bs =>
      obtain ⟨lv, b⟩ := branch
      rw [literalBranchesWithSymbols, blockWithSymbols_identity b,
        literalBranchesWithSymbols_identity bs]
termination_by sizeOf bs

private theorem constructorBranchesWithSymbols_identity (bs : List (Nat × BC.Block)) :
    constructorBranchesWithSymbols id bs = bs := by
  cases bs with
  | nil => rfl
  | cons branch bs =>
      obtain ⟨c, b⟩ := branch
      rw [constructorBranchesWithSymbols, blockWithSymbols_identity b,
        constructorBranchesWithSymbols_identity bs]
termination_by sizeOf bs

private theorem fallbackWithSymbols_identity (fallback : Option BC.Block) :
    fallbackWithSymbols id fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b => rw [fallbackWithSymbols, blockWithSymbols_identity b]
termination_by sizeOf fallback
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
  | @call Γ Ω_bc s Out p f αs τs ops f_d m τ_out τ_dest π_dest Ω' Ωs υs
      hs hdecl hlenα hlenτ hmops hminputs hαs hτs hwargs heargs hconstraints
      hmove hforget hstart hops hargs hout hacc hdrop hcompat hwrite hOut =>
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
              (signature_subst_allValid hwf hσlft hσty hαs hτs (List.mem_append_left _ hτ))
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ.live := fun α hα => Γ.frozenLive (hf₀ hα)
          have htransport := callee_sourceTransport hD hwf hlenτ.symm hσlft hσty hfallback
            hfresh hwargs hτs heargs hmove hforget hΓ₀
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
              (fun _ _ => rfl) himported Finset.subset_union_left hprepared
              htransport hty hΓ₀ hcs₀ hsig
              (funDecl_env_wellFormed hwf) hi_lift hentryPrepared hv_e hsaved hbodyPrepared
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
              obtain ⟨ρ, hρ, ⟨hi_b, ν_b, hinj_b, hsource_b⟩, hnamespace_b, hf_b, hv_b⟩ :=
                hbodyResult
              /- The body has genuinely executed from the actual prepared
                 entry. Its result is represented by ν_b against the source
                 outcome renamed by ρ, not by the old raw substEnv equality.
                 Missing: namespace-aware output lookup/subtyping, cleanup and
                 return restoration retaining caller support agreement. The
                 raw widen_move_named_root_framed/return cleanup chain below
                 the old preimage step cannot consume this mapped image. -/
              sorry

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    (hD : D.WellFormed)
    (hbchk : ∀ f f_d, D.HasFunDecl f f_d →
      ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops ν protectedSymbols Out hinj hty hf hc hi hv hbc
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial⟩
  | succ n =>
      /- call_realization_step handles an exact raw checking input only.
         The reviewed handler quantifies arbitrary injective ν and must retain
         NamespaceResult ν protectedSymbols. arguments_sim_framed and the
         raw output/restoration chain do not yet carry that physical agreement.
         Applying the raw theorem with ν = id would change this obligation,
         so the successor handler remains admitted without weakening it. -/
      sorry

end BorrowCheck.LLBCA.Call
