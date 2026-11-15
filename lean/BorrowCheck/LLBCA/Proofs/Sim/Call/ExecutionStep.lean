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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrozenIntersection
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Retake
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.SourceUntwist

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
    intro a A σ hσ _
    simp only [instantiateValueWithSymbols]
    exact BC.Value.ClosedIn.toLCvIn _ A ((hσ a).substSymbols ν)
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
    intro T c τs ops ih
    simp only [operandWithSymbols, ih]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

private theorem rvalueWithSymbols_identity (rv : BC.Rvalue) :
    rvalueWithSymbols id rv = rv := by
  cases rv with
  | op op | new op | unOp op a | cast a τ | binOp op a b | fnPtr op =>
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

/-- Live lifetimes do not depend on symbol names. -/
private theorem allLiveLifetimes_of_substSymbols (ρ : SymbolId → SymbolId) :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, (τ.substSymbols ρ).AllLiveLifetimes Γ →
      τ.AllLiveLifetimes Γ := by
  intro τ
  induction τ using BC.Value.induct_open with
  | lit => intro _ _; exact .lit rfl
  | var => intro _ _; exact .var rfl
  | tuple τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | tuple he h =>
          injection he with he; subst he
          exact .tuple rfl fun i hi => ih _ (List.getElem_mem (by simpa using hi))
            (by have h' := h i (by simpa using hi); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | mutBorrow he hα hp hc =>
          injection he with hα' hp' hc'; subst hα' hp' hc'
          exact .mutBorrow rfl hα (ihp hp) (ihc hc)
      | _ => cases ‹_ = _›
  | shrBorrow α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | shrBorrow he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .shrBorrow rfl hα (ih h)
      | _ => cases ‹_ = _›
  | mutLoan α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | mutLoan he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .mutLoan rfl hα (ih h)
      | _ => cases ‹_ = _›
  | shrLoan α τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | shrLoan he hα h =>
          injection he with hα' h'; subst hα' h'
          exact .shrLoan rfl hα (ih h)
      | _ => cases ‹_ = _›
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | resLoan he hα hβ hp hc hf =>
          injection he with hα' hp' hc' hβ' hf'; subst hα' hp' hc' hβ' hf'
          exact .resLoan rfl hα hβ (ihp hp) (ihc hc) (ihf hf)
      | _ => cases ‹_ = _›
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | resBorrow he hα hβ hp hf =>
          injection he with hα' hp' hβ' hf'; subst hα' hp' hβ' hf'
          exact .resBorrow rfl hα hβ (ihp hp) (ihf hf)
      | _ => cases ‹_ = _›
  | box τ ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | box he h =>
          injection he with h'; subst h'
          exact .box rfl (ih h)
      | _ => cases ‹_ = _›
  | adt T αs τs ih =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | adt he hα h =>
          injection he with hT hα' hτ; subst hT hα' hτ
          exact .adt rfl hα fun j hj => ih _ (List.getElem_mem (by simpa using hj))
            (by have h' := h j (by simpa using hj); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | cons T n τs υs _ ihυ =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | cons he h =>
          injection he with hT hn hτ hυ; subst hT hn hτ hυ
          exact .cons rfl fun k hk => ihυ _ (List.getElem_mem (by simpa using hk))
            (by have h' := h k (by simpa using hk); rwa [List.getElem_map] at h')
      | _ => cases ‹_ = _›
  | bot τ _ => intro _ _; exact .bot rfl
  | fnPtr n C τs τ _ _ ihopen =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | fnPtr he hfr hC hτs hτ =>
          injection he with hn hC' hτs' hτ'; subst hn hC' hτs' hτ'
          rename_i βs
          have hfr' : BC.Fresh n βs (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).allLifetimes) := by
            have h := BC.Value.allLifetimes_substSymbols ρ (BC.Value.fnPtr n C τs τ)
            simp only [BC.Value.substSymbols] at h
            rwa [h] at hfr
          obtain ⟨ihs, ih⟩ := ihopen 0 (βs.map some)
          refine .fnPtr rfl hfr' hC (fun i hi => ?_) (ih ?_)
          · refine ihs _ (List.getElem_mem hi) ?_
            have := hτs i (by simpa using hi)
            simpa only [List.getElem_map, BC.Value.openBody, ← BC.Value.substSymbols_openLft]
              using this
          · simpa only [BC.Value.openBody, ← BC.Value.substSymbols_openLft] using hτ
      | _ => cases ‹_ = _›
  | symbolic => intro _ _; exact .symbolic rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Γ h
      simp only [BC.Value.substSymbols] at h
      cases h with
      | ifThenElse he h₀ h₁ =>
          injection he with hs h₀' h₁'; subst hs h₀' h₁'
          exact .ifThenElse rfl (ih₀ h₀) (ih₁ h₁)
      | _ => cases ‹_ = _›

/-- The argument evaluations of BC's Eval-Call in `toBC(Γ)` are argument evaluations in
    `Γ.toLftCtx`: every intermediate environment and every argument value avoids the
    hidden lifetimes. -/
theorem evalOps_toLftCtx {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    (hΓ : Γ.HiddenCtxWf) {ops : List BC.Operand} {f : BC.Operand → BC.Operand}
    {Ωs : Nat → BC.Env} {υs : Nat → BC.Value} (hstart : BCEnvAvoids Γ.hidden (Ωs 0))
    (hsteps : ∀ k < ops.length, ∀ op, ops[k]? = some op →
      BC.EvalOp D Δ Γ.toBC (Ωs k) (f op) (υs k) (Ωs (k + 1))) :
    (∀ k < ops.length, ∀ op, ops[k]? = some op →
      BC.EvalOp D Δ Γ.toLftCtx (Ωs k) (f op) (υs k) (Ωs (k + 1))) ∧
    (∀ k ≤ ops.length, BCEnvAvoids Γ.hidden (Ωs k)) ∧
    (∀ k < ops.length, BCAvoids Γ.hidden (υs k)) := by
  have havoid : ∀ k ≤ ops.length, BCEnvAvoids Γ.hidden (Ωs k) := by
    intro k hk
    induction k with
    | zero => exact hstart
    | succ k ih =>
        have hk' : k < ops.length := by omega
        exact (hΓ.evalOp (hsteps k hk' ops[k] (List.getElem?_eq_getElem hk'))
          (ih (by omega))).2.1
  refine ⟨fun k hk op hop => (hΓ.evalOp (hsteps k hk op hop) (havoid k (by omega))).1,
    havoid, fun k hk => ?_⟩
  exact (hΓ.evalOp (hsteps k hk ops[k] (List.getElem?_eq_getElem hk))
    (havoid k (by omega))).2.2

/-- Under the simulation invariant with held values, the BC view of the environment
    does not mention a hidden lifetime (third point of `hidden_wf`). -/
private theorem Env.SimInvariant.toBC_avoids_held {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {held : List Value} {Ω : Env} (hi : Env.SimInvariant D Δ Γ held Ω)
    (ν : SymbolId → SymbolId) : BCEnvAvoids Γ.hidden (Ω.toBCWithSymbols ν) := by
  intro p hp z hz hzl
  have h3 := hi.core.hiddenWf.2.2
  simp only [Env.toBCWithSymbols, Env.toBC, BC.Env.substSymbols] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      simp only [bcValue_lifetimes_substSymbols] at hzl
      have hdisj := h3 x v (by
        rw [Env.bindings_consAnonList]
        exact List.mem_append_right _ (Env.mem_bindings_of_mem_curFrame hm))
      have hmem : z ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨hzl, hz⟩
      rw [hdisj] at hmem
      exact Finset.notMem_empty z hmem

theorem call_frozen_induction_step
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    (hD : D.WellFormed)
    (hbchk : D.BorrowChecks) :
    CallFrozenInductionStep D Δ Γ₀ := by
  intro n hLower Γ Ω p f αs τs ops ν protectedSymbols Out hinj hτsym hty hf hc hseal hi hv
    hbc
  cases n with
  | zero =>
      exact ⟨.outOfFuel, .callOutOfFuel rfl rfl rfl, trivial, trivial, trivial, trivial, trivial⟩
  | succ n =>
      have hΓw : Γ.HiddenCtxWf := hi.hiddenCtxWf
      have hopid : operandWithSymbols ν = id := funext (operandWithSymbols_eq_self ν)
      simp only [statementWithSymbols, hopid, List.map_id] at hbc
      cases hbc with
      | call he hdecl hlenα hlenτ hmops hminputs hαs hτs hwargs hconstraints
          hmove hcopy hforget hstart hops hargs hout hacc hdrop hcompat hwrite hOut =>
          injection he with hp hf' hα ht' hop
          subst hp
          subst hf'
          subst hα
          subst ht'
          subst hop
          rename_i f_d m τ_out τ_dest π_dest Ω' Ωs υs
          have hstepsV : ∀ k < ops.length, ∀ op, ops[k]? = some op →
              BC.EvalOp D Δ.toBC Γ.toBC (Ωs k) (operandWithSymbols ν op) (υs k)
                (Ωs (k + 1)) := by
            simpa only [hmops, operandWithSymbols_eq_self] using hops
          obtain ⟨hsteps, hΩsAvoid, hυsAvoid⟩ :=
            evalOps_toLftCtx hΓw (by rw [hstart]; exact hi.toBC_avoids ν) hstepsV
          obtain ⟨Ωls, values, hlstart, hchain, hstages, htypes⟩ :=
            arguments_sim_framed_namespace hinj hf (fun c hc' => .assum (hc hc'))
              hty hstart hsteps hi hv
          have hwf := hD.funDecl hdecl
          have hlenτraw : τs.length = f_d.typeVars.length := by
            simpa only [List.length_map] using hlenτ
          have hwargsRaw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC := by
            intro τ hτ
            exact wellFormed_of_namespace hinj
              (hwargs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          obtain ⟨σ, hσlft, hσty, hfresh, hfallback, hσpool⟩ :=
            exists_freshSubst_with_type_fallback f_d Γ αs τs (Ωls ops.length)
              hwf.1 hwf.2.1 hlenα hlenτraw
          obtain ⟨hresidual, hargInv, hargFrame, hargVars⟩ :=
            hstages ops.length (Nat.le_refl _)
          have hwvalues (k : Nat) (hk : k < ops.length) :
              (values k).WellFormed D Δ Γ ∅ := by
            apply held_value_wellFormed hargInv
            exact List.mem_reverse.mpr
              (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
          have hlargsLiveV : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ.toBC := by
            intro τ hτ
            exact allLiveLifetimes_of_substSymbols ν τ
              (hτs _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩))
          have hlargsRawV : ∀ τ ∈ τs, τ.AllValidLifetimes Γ.toBC :=
            fun τ hτ => (hlargsLiveV τ hτ).allValid
          have hτsFixed : τs.map (BC.Value.substSymbols ν) = τs := by
            conv_rhs => rw [← List.map_id τs]
            exact List.map_congr_left fun τ hτ =>
              BC.Value.substSymbols_eq_self_of_symbols _ (hτsym τ hτ)
          have hsigAvoid : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
              BCAvoids Γ.hidden
                (BC.Value.substFunDecl f_d αs (τs.map (BC.Value.substSymbols ν)) τ) := by
            intro τ hτ
            rw [hτsFixed, ← subst_eq_substFunDecl_of_signature hwf hσlft hσty hτ]
            exact hΓw.avoids_of_allValid (signature_subst_allValid hwf hσlft hσty hαs
              hlargsRawV (fun τ hτ => (hwargsRaw τ hτ).closed) hτ)
          have hinputTypesCaller : ∀ k < ops.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hmem : (x, τ) ∈ f_d.inputs := List.mem_of_getElem? hget
            have hwτ : τ.WellFormed D f_d.tyVarCtx := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, hwdecl, _⟩ := hwf
              apply hwdecl
              exact List.mem_append_left _ (List.mem_map.mpr
                ⟨(x, τ), List.mem_append_left _ hmem, rfl⟩)
            have hsτ : τ.symbols = ∅ := by
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymbols, _⟩ := hwf
              exact hsymbols _ (List.mem_append_left _
                (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩))
            apply input_hasType_subst hwf hσlft hσty hget
            apply hasType_of_namespace_layout hD hinj (hwvalues k hk)
              (substFunDecl_wellFormed hD hlenτraw hwargsRaw hwτ)
              (substFunDecl_substSymbols_layout ν hD hlenτraw.symm hwargsRaw hwτ hsτ).symm
            have hclosed := ((hwvalues k hk).weak hD).toBC_closed
            have hwυ : (υs k).WellFormedL D Δ.toBC := by
              rw [← htypes k hk]
              exact (hwvalues k hk).toBC.substSymbols (BC.Value.ClosedIn.toLCv hclosed) ν
            have hcυ : (υs k).Closed := by
              rw [← htypes k hk]
              exact BC.Value.ClosedIn.substSymbols ν hclosed
            rw [htypes k hk]
            exact hΓw.subtype hD (hargs k (by simpa only [hmops] using hk) x τ hget) hwυ hcυ
              (hυsAvoid k hk)
              (hsigAvoid τ (List.mem_append_left _ (List.mem_map.mpr ⟨(x, τ), hmem, rfl⟩)))
              BC.LftSet.lifetimes_empty
          have hlargsLive : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ := fun τ hτ =>
            BC.Value.AllLiveLifetimes.mono (fun _ ha => hΓw.live ha) (hlargsLiveV τ hτ)
          have hlargsRaw : ∀ τ ∈ τs, τ.AllValidLifetimes Γ :=
            fun τ hτ => (hlargsLive τ hτ).allValid
          have heargsRaw : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ :=
            BC.Values.AllLiveLifetimes.endable hwargsRaw hlargsLive
          have heargsRawV : ∀ τ ∈ τs, τ.Endable D Δ.toBC Γ.toBC :=
            BC.Values.AllLiveLifetimes.endable hwargsRaw hlargsLiveV
          have hmoveRaw : ∀ j τ, τs[j]? = some τ → f_d.moveClause j = true →
              τ.isMoveable D Δ.toBC := by
            intro j τ hget hclause
            apply (BC.Value.isMoveable_substSymbols τ ν).mp
            exact hmove j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hcopyRaw : ∀ j τ, τs[j]? = some τ → f_d.copyClause j = true →
              BC.Copyable D Δ.toBC τ := by
            intro j τ hget hclause
            have h := hcopy j _ (by rw [List.getElem?_map, hget]; rfl) hclause
            rwa [BC.Value.substSymbols_eq_self_of_symbols _
              (hτsym τ (List.mem_of_getElem? hget))] at h
          have hforgetRawV : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
              BC.Forgettable D Δ.toBC Γ.toBC ∅ false τ := by
            intro j τ hget hclause
            apply forgettable_of_namespace hD hinj (hwargsRaw τ (List.mem_of_getElem? hget))
            exact hforget j _ (by rw [List.getElem?_map, hget]; rfl) hclause
          have hforgetRaw : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
              BC.Forgettable D Δ.toBC Γ ∅ false τ := by
            intro j τ hget hclause
            have hτ := List.mem_of_getElem? hget
            exact hΓw.forgettable hD (hforgetRawV j τ hget hclause) (hwargsRaw τ hτ).toL
              (hwargsRaw τ hτ).closed (hΓw.avoids_of_allValid (hlargsRawV τ hτ))
              BC.LftSet.lifetimes_empty
          have hleninputs : ops.length = f_d.inputs.length := hmops.symm.trans hminputs
          have hαsR : ∀ α ∈ αs, BC.LftLive Γ α := fun α hα => hΓw.live (hαs α hα)
          have hσhid : ∀ α, σ.applyLft α ∉ Γ.hidden := by
            intro α hαh
            by_cases ha : α ∈ f_d.lifetimes
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
              exact hΓw.not_hidden (hαs _ (List.mem_of_getElem?
                (hσlft i _ (List.getElem?_eq_getElem hi)))) hαh
            · exact (hfresh.2 α ha).1 (hΓw.1 hαh)
          have hcontextV := callee_context_morphism (Γ := LftCtx.ofBC Γ.toBC) hwf hσlft
            hconstraints hfresh.toBC
          have hsameV : SameLive (LftCtx.ofBC Γ.toBC).freeze.toLftCtx Γ.toBC := ⟨rfl, rfl⟩
          have hliveSig : ∀ α, BC.LftLive (f_d.lftCtx hwf.validLftCtx) α →
              BC.LftLive Γ.toBC (σ.applyLft α) := by
            intro α ha
            have hm : α ∈ f_d.lifetimes := List.mem_toFinset.mp ha
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
            exact hαs _ (List.mem_of_getElem? (hσlft i _ (List.getElem?_eq_getElem hi)))
          have hconsSig : ∀ c ∈ (f_d.lftCtx hwf.validLftCtx).constraints,
              BC.LftLe Γ.toBC (some (σ.applyLft c.shorter)) (some (σ.applyLft c.longer)) :=
            fun c hc => hsameV.lftLe.mp (hcontextV.le (.assum hc))
          obtain ⟨hliftLe, hliftGe⟩ := LftCtx.freeze_lift_equiv hΓw hσhid hliveSig hconsSig
          have hliftCons : ∀ a b, (⟨a, b⟩ : BC.LftConstraint) ∈
              (Γ.lift (f_d.lftCtx hwf.validLftCtx) σ.applyLft).constraints →
              a ∉ (Γ.lift (f_d.lftCtx hwf.validLftCtx) σ.applyLft).hidden ∧
                b ∉ (Γ.lift (f_d.lftCtx hwf.validLftCtx) σ.applyLft).hidden :=
            (LftCtx.lift_hiddenCtxWf hΓw hσhid _).2.2
          have hdeclared := declared_types_subst_wellFormed hD hwf hlenτraw hσty hwargsRaw
          have hentrySource : Env.SimInvariant D Δ Γ
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length) := by
            simpa only [hleninputs] using hargInv
          have hentryVars : ∀ b ∈ (Env.consAnonList
              ((List.range f_d.inputs.length).map values).reverse (Ωls ops.length)).bindings,
              ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue Γ₀ := by
            simpa only [hleninputs] using hargVars
          have hargsAvoid : ∀ k < f_d.inputs.length,
              (values k).toBC.lifetimes ∩ Γ.hidden = ∅ := by
            intro k hk
            have hk' : k < ops.length := by omega
            have hav := hυsAvoid k hk'
            rw [← htypes k hk', Value.toBCWithSymbols] at hav
            unfold BCAvoids at hav
            rw [bcValue_lifetimes_substSymbols] at hav
            apply Finset.eq_empty_of_forall_notMem
            intro z hz
            exact hav z (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
          have hres : Env.CallResidual Γ ((List.range f_d.inputs.length).map values).reverse
              (Ωls ops.length) := by
            /- TODO(selfref): `Env.CallResidual`, the current-frame requirement of
               `doc/Proofs/llbca.typ`, § Environments, at the call
               (`Env.CurFrameInitsKept.callResidual`). It fails in reachable states: a BC-dead
               mutable borrow below a live shared loan whose initial lifetime a fold hid cannot
               be ended by Reorg-EndDeadBorrow (`reports/shared-residual.md`). Repair (3) of that
               report (allow such a borrow in the frames, a callee kills it) is refuted
               (`reports/report-enddead.md` Checkpoint 7): after the fold BC Reorg-Subtype may
               weaken the borrow's current type below the shared loan (index
               `filter(Γ, ∅, Α) = ∅`), and the callee's ReorgEnd-MutableBorrow-Kill then lacks
               its kill-step. Owner decision: a BC change (repair (2), Rv-SharedBorrow adding
               the implied bound) or an LLBCα value form decoupling the view of such a borrow
               from its content. -/
            sorry
          have hentry := callee_entry (f_d := f_d) (σ := σ) hentrySource hdeclared hargsAvoid
            hres
          have hinputDeclared : ∀ k < f_d.inputs.length, ∀ x τ,
              f_d.inputs[k]? = some (x, τ) →
                HasType D Δ Γ.freeze ∅ (values k) (τ.subst σ) := by
            intro k hk x τ hget
            have hk' : k < ops.length := by omega
            exact (hinputTypesCaller k hk' x τ hget).mono
              (show BC.Ctx.Le Γ Γ.freeze from ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩)
          have hsignatureLive : ∀ τ ∈ f_d.inputs.map Prod.snd,
              (τ.subst σ).AllValidLifetimes Γ.freeze := by
            intro τ hτ
            exact BC.Value.AllValidLifetimes.monoLive
              (Γ := Γ) (Γ' := Γ.freeze) (fun _ hα => hα)
              (signature_subst_allValid hwf hσlft hσty hαsR hlargsRaw
                (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ))
          have hsignatureAvoid : ∀ τ ∈ f_d.inputs.map Prod.snd,
              ∀ z ∈ Γ.freeze.hidden, z ∉ (τ.subst σ).lifetimes := by
            intro τ hτ z hz hm
            exact hΓw.avoids_of_allValid
              (signature_subst_allValid hwf hσlft hσty hαs hlargsRawV
                (fun τ hτ => (hwargsRaw τ hτ).closed) (List.mem_append_left _ hτ)) z hz hm
          obtain ⟨Ω_c, Ω_e, hentrySubtype, hentryFrame, hi_e, hb_e, hf_e, hv_e⟩ :=
            declared_entry_framed hentry (callee_entry_held_var_frozen hentryVars)
              hinputDeclared hsignatureLive hsignatureAvoid
          have hentryImage : Ω_e.toBC = substEnv σ f_d.env :=
            hb_e.trans (declaredEnv_eq_substEnv f_d σ)
          have hΓ₀ : Γ₀.frozen ⊆ Γ.frozen := hf
          have htransport := callee_sourceTransport hD hwf hlenτraw.symm hσlft hσty hfallback
            hfresh hwargsRaw hτsym hlargsLiveV heargsRawV hmoveRaw hcopyRaw hforgetRawV
            hΓ₀ hΓw hσhid hσpool
          have hsig : ∀ α ∈ f_d.lifetimes,
              α ∈ (f_d.lftCtx hwf.validLftCtx).frozen :=
            fun α hα => List.mem_toFinset.mpr hα
          have hi_lift := hi_e.equiv hliftLe hliftGe hliftCons
          have hsaved : FrameTransport (Ωls ops.length) Ω_e.outFrames := by
            rw [hf_e]
            exact FrameTransport.refl _
          obtain ⟨Out_b, hbodyBC, hbodyOut⟩ := hbchk f f_d hdecl hwf
          have hprepared := htransport.entry ν Ω_e protectedSymbols
          have himported : sourceCallerSymbols f_d σ (Ωls ops.length) ⊆
              sourceEntryImportedSymbols f_d σ (Ωls ops.length) Ω_e protectedSymbols := by
            intro symbol hs
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hs)
          have hentryPrepared : Ω_e.toBCWithSymbols ν =
              instantiateEnvWithSymbols ν σ f_d.env := by
            rw [Env.toBCWithSymbols, hentryImage, callee_env_namespace hwf]
          have hbodyFixed : blockWithSymbols ν f_d.body = f_d.body := by
            apply checking_block_fixed
            intro s hs
            have he := callee_source_symbols_empty hwf
            have hm : s ∈ blockSymbols f_d.body ∪ f_d.output.symbols :=
              Finset.mem_union_left _ hs
            rw [he] at hm
            exact (Finset.notMem_empty s hm).elim
          have hbodyPrepared : BC.EvalBlock D f_d.tyVarCtx
              (f_d.lftCtx hwf.validLftCtx) f_d.env (blockWithSymbols ν f_d.body) Out_b := by
            rw [hbodyFixed]
            exact hbodyBC
          obtain ⟨o_b, hbodyLift, hbodyResult⟩ :=
            hLower n (Nat.lt_succ_self _) hinj hinj
              (fun _ _ => rfl) himported Finset.subset_union_left
              (callee_source_symbols_empty hwf) hprepared
              htransport hty hf hc hsig
              (fun p hp => (funDecl_env_wellFormed hwf p hp).toV) hi_lift hentryPrepared hv_e
              (show ∀ x ∈ Γ.hidden, x ∈ (↑Γ.hidden ∪ hidePool : Set Lifetime) from
                fun x hx => Or.inl hx)
              Set.subset_union_right (.of_transport hsaved) hbodyPrepared
          have hprefix : Reorg D Δ Γ.freeze Ω_e
              (Γ.lift (f_d.lftCtx hwf.validLftCtx) σ.applyLft) Ω_e :=
            Reorg.single (.equiv hliftLe hliftGe rfl)
          have hbodyExec := hbodyLift.reorg_prefix hprefix
          cases o_b with
          | outOfFuel =>
              exact ⟨.outOfFuel,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inr (by simp only [Outcome.isOutOfFuel])), trivial, trivial, trivial, trivial, trivial⟩
          | abort =>
              exact ⟨.abort,
                .callBodyStop (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs
                  hσlft hσty hlstart hchain hinputTypesCaller hfresh rfl
                  hentrySubtype hentryFrame hbodyExec
                  (Or.inl (by simp only [Outcome.isAbort])), trivial, trivial, trivial, trivial, trivial⟩
          | state r Γ_b₀ Ω_b₀ =>
              classical
              -- the undo of the twist of the saved caller frames (`SourceResult.untwist`)
              have hΓ₀B : ∀ α ∈ Γ₀.frozen, α ∈ Γ.toBC.live := by
                intro α ha
                refine hΓw.toBC_live_iff.mpr ⟨Γ.frozenLive (hf ha), fun hh => ?_⟩
                have hm : α ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hh, hf ha⟩
                rw [hΓw.2.1] at hm
                exact Finset.notMem_empty α hm
              have hpre_b := hbodyResult
              obtain ⟨ρ_b₀, -, -, ⟨ν_b₀, -, -, hsource_b₀⟩, -, -⟩ := hpre_b
              obtain ⟨Ξ_b₀, Ω_s₀, hmem_b₀, hcontext_b₀, -, -, -, -⟩ :=
                SourceOutcomeWithSymbols.preimage hsource_b₀ fun Ξ Ω hm hu => by
                  obtain ⟨_, _, he, -⟩ := hbodyOut _ hm
                  subst hu
                  cases he
              obtain ⟨Ξ₀, Ω'₀, he₀, -, -, hle₀⟩ := hbodyOut _ hmem_b₀
              cases he₀
              have hvis : ∀ x, BC.LftLive Γ_b₀.toBC x → x ∈ Γ.toBC.live := by
                intro x hx
                rw [hcontext_b₀] at hx
                have hlift : (liftContext Γ.toBC Ξ_b₀ σ.applyLft).Le
                    (liftContext Γ.toBC (f_d.lftCtx hwf.validLftCtx) σ.applyLft) :=
                  liftContext_le (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC
                    (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle₀
                have hback := (liftContext_initial_equiv (Γ := Γ.toBC) hliveSig hconsSig).2
                exact hback.1 x (hlift.1 x hx)
              obtain ⟨Γ_b, Ω_b, hbodyExec, hbodyResult, hf_exact⟩ :=
                SourceResult.untwist_exec hD hbodyExec hbodyResult (by intro h; cases h) hvis hΓ₀B
              obtain ⟨ρ, hρ, hsim_b, hnamespace_b, ⟨-, hv_b⟩, hhid_b⟩ := hbodyResult
              have hi_b := hsim_b.2.1
              obtain ⟨ν_b, hinj_b, hagree_b, hsource_b⟩ := hnamespace_b
              obtain ⟨Ξ_b, Ω_s, hmem_b, hcontext_b, hlayout_b, hsig_b, hw_s, hprepared_b⟩ :=
                SourceOutcomeWithSymbols.preimage hsource_b fun _ _ _ hu => by cases hu
              obtain ⟨Ξ, Ω', he, hbottoms, houtput, hle⟩ := hbodyOut _ hmem_b
              cases he
              have hwb : Γ_b.HiddenCtxWf := hi_b.hiddenCtxWf
              -- the hidden lifetimes of the callee's final context are not visible in the caller
              have hdisjB : ∀ z ∈ Γ_b.hidden, z ∉ Γ.toBC.live := by
                intro z hz hzl
                apply hwb.hidden_not_toBC_live z hz
                rw [hcontext_b]
                exact (liftContext_live _ _ _ _).mpr (Or.inl hzl)
              have hdisjV : ∀ z ∈ Γ_b.hidden, z ∉ Γ.live \ Γ.hidden := fun z hz hzl =>
                hdisjB z hz (by rw [hΓw.toBC_live]; exact hzl)
              -- the caller resumes in `Γ ◁ Γ_b`, whose BC view is `toBC(Γ)`
              have hΓtL := LftCtx.retake_sets Γ_b hΓw
              have hΓtw : (Γ.retake Γ_b).HiddenCtxWf := LftCtx.retake_hiddenCtxWf Γ_b hΓw hdisjV
              have hΓtBC : (Γ.retake Γ_b).toBC = Γ.toBC := LftCtx.retake_toBC Γ_b hΓw hdisjV
              have hvO : (f_d.output.subst σ).AllValidLifetimes Γ.toBC :=
                signature_subst_allValid hwf hσlft hσty hαs hlargsRawV
                  (fun τ hτ => (hwargsRaw τ hτ).closed)
                  (List.mem_append_right _ (List.mem_singleton_self _))
              obtain ⟨τ_s, hlookup_s, hsub_s⟩ := houtput
              have hwτ_s := lookupVar_wellFormed hw_s hlookup_s
              have houtputSymbols : f_d.output.symbols = ∅ := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hsymbols, _⟩ := hwf
                exact hsymbols _ (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputFixed : f_d.output.substSymbols ρ = f_d.output := by
                calc
                  f_d.output.substSymbols ρ = f_d.output.substSymbols id :=
                    BC.Value.substSymbols_congr _ (by simp [houtputSymbols])
                  _ = f_d.output := BC.Value.substSymbols_id _
              have hwout_s : f_d.output.WellFormed D f_d.tyVarCtx := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, hwty, _⟩ := hwf
                exact hwty _ (List.mem_append_right _ (List.mem_singleton_self _))
              have hsub_ρ := hsub_s.substSymbols_of_compatRec hD
                (fun hw hl => hw.compat_substSymbols hl ρ) hwτ_s.toL hwτ_s.1
                (BC.Value.WellFormed.closed _ hwout_s)
              rw [houtputFixed] at hsub_ρ
              have houtputNS : instantiateValueWithSymbols ν σ f_d.output =
                  (f_d.output.subst σ).substSymbols ν :=
                instantiate_source_value_namespace σ ν ν (fun _ _ => rfl)
                  f_d.output hwout_s.toL houtputSymbols
              have hsub_inst : BC.Subtype D Δ.toBC Γ_b.toBC ∅
                  (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ))
                  ((f_d.output.subst σ).substSymbols ν) := by
                rw [hcontext_b, ← houtputNS]
                exact callee_subtype_namespace (Γ := LftCtx.ofBC Γ.toBC) ν hinj hD hwf hlenτraw
                  hσlft hσty hfresh.toBC (fun α ha => Ξ_b.frozenLive (hsig_b α ha))
                  hwargsRaw hlargsRawV hforgetRawV (hwτ_s.substSymbols ρ) hwout_s hsub_ρ
              have hlookup_inst :
                  (instantiateEnvWithSymbols ν σ (Ω_s.substSymbols ρ)).lookupVar BC.outVar =
                    some (instantiateValueWithSymbols ν σ (τ_s.substSymbols ρ)) := by
                rw [instantiate_lookupVar, lookupVar_substSymbols, hlookup_s]
                rfl
              obtain ⟨τ_actual, hlookup_actual, hlayout_out⟩ :=
                layout_lookupVar hlayout_b hlookup_inst
              have hw_actual := lookupVar_wellFormed
                (actual_source_wellFormed hi_b ν_b) hlookup_actual
              have hσLC : ∀ a, (σ.applyTy a).ClosedIn [] := by
                intro a
                by_cases ha : a ∈ f_d.typeVars
                · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
                  exact BC.Value.WellFormed.closed _
                    (hwargsRaw _ (List.mem_of_getElem? (hσty j a hj)))
                · rw [hfallback a ha]
                  simp [BC.Value.ClosedIn]
              have hsub_actualB : BC.Subtype D Δ.toBC Γ_b.toBC ∅ τ_actual
                  ((f_d.output.subst σ).substSymbols ν) :=
                .trans (hlayout_out.symm.subtypeV hD Δ.toBC Γ_b.toBC ∅
                  (callee_instantiate_wellFormedV ν hinj hD hwf hlenτraw hσty hwargsRaw
                    (hwτ_s.substSymbols ρ))
                  hw_actual).2 hsub_inst
              -- both sides avoid the callee's hidden lifetimes
              obtain ⟨i_a, -, hg_a⟩ := bc_lookupVar_resolve hlookup_actual
              have hmem_a := List.mem_of_getElem? hg_a
              have hwc_a := hi_b.core.wellFormedAndLive.toBCWithSymbols_wellFormedL ν_b _ hmem_a
              have hsub_actual : BC.Subtype D Δ.toBC Γ_b ∅ τ_actual
                  ((f_d.output.subst σ).substSymbols ν) := by
                refine hwb.subtype hD hsub_actualB hwc_a.1 hwc_a.2 (hi_b.toBC_avoids ν_b _ hmem_a)
                  ?_ BC.LftSet.lifetimes_empty
                intro z hz hm
                rw [bcValue_lifetimes_substSymbols] at hm
                exact hdisjB z hz (BC.Value.AllValidLifetimes.live_of_mem _ hvO hm)
              have hsupport : (f_d.output.subst σ).symbols ⊆
                  sourceEntryImportedSymbols f_d σ (Ωls ops.length) Ω_e protectedSymbols ∪
                    (blockSymbols f_d.body ∪ f_d.output.symbols) := by
                intro symbol hs
                exact Finset.mem_union_left _
                  (himported (declared_subst_symbols (Ωls ops.length) hfallback houtputSymbols hs))
              obtain ⟨τ_raw, hlookup_raw, hsub_raw⟩ :=
                return_bound_pullback_namespace hD hi_b hinj_b hagree_b hsupport
                  (BC.Value.WellFormed.closed _
                    (callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s))
                  hlookup_actual hsub_actual
              obtain ⟨χ, hχ⟩ := hinj.hasLeftInverse
              have hid : χ ∘ ν = id := funext hχ
              have hdecl_out : f_d.output.subst σ = f_d.output.substFunDecl f_d αs τs :=
                subst_eq_substFunDecl_of_signature hwf hσlft hσty
                  (List.mem_append_right _ (List.mem_singleton_self _))
              have houtputLayout : BC.Value.LayoutEquivalent D
                  ((f_d.output.subst σ).substSymbols ν) τ_out := by
                rw [hdecl_out, hout]
                exact substFunDecl_substSymbols_layout ν hD hlenτraw.symm hwargsRaw
                  hwout_s houtputSymbols
              have hrawLayout := houtputLayout.substSymbols χ
              simp only [BC.Value.substSymbols_comp, hid, BC.Value.substSymbols_id] at hrawLayout
              have hwraw := callee_wellFormed_subst hD hwf.2.1 hlenτraw hσty hwargsRaw
                hwout_s
              have hwdesired := layout_wellFormed hD hrawLayout hwraw.toL
                (BC.Value.WellFormed.closed _ hwraw)
              have hsub_desired : BC.Subtype D Δ.toBC Γ_b ∅ τ_raw (τ_out.substSymbols χ) :=
                .trans hsub_raw (hrawLayout.subtypeRecCS hD .regular Δ.toBC Γ_b ∅
                  (BC.Value.WellFormed.closed _ hwraw)
                  ((hrawLayout.closed_iff hD).mp (BC.Value.WellFormed.closed _ hwraw)) hwraw.toL
                  hwdesired).1
              have hvalid_out : (f_d.output.subst σ).AllValidLifetimes Γ_b :=
                BC.Value.AllValidLifetimes.monoLive (fun α ha => hwb.live (by
                  rw [hcontext_b]
                  exact (liftContext_live _ _ _ _).mpr (Or.inl ha))) hvO
              have hmove_out : (f_d.output.subst σ).isMoveable D Δ.toBC := by
                obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hmove_s, _⟩ := hwf
                exact callee_moveable_subst hσty hmoveRaw hmove_s
              have hvalid_desired := (hrawLayout.allValidLifetimes Γ_b).mp hvalid_out
              have hmove_desired := (hrawLayout.isMoveable Δ.toBC).mp hmove_out
              obtain ⟨i_o, j_o, old_out, v_out, Ω_w, Ω_r,
                hget_out, hplace_out, hwiden_out, htype_out, hwrite_out,
                hmove_out_rt, hi_r, himage_r, hframes_r, hv_r, hi_w, hlook_w, hΩ_r⟩ :=
                widen_move_named_root_framed hi_b hv_b hlookup_raw hsub_desired
                  hvalid_desired hmove_desired (fun z hz hm => hdisjB z hz
                    (BC.Value.AllValidLifetimes.live_of_mem _
                      ((hrawLayout.allValidLifetimes Γ.toBC).mp hvO) hm))
              have hreturned : v_out.toBCWithSymbols ν = τ_out := by
                rw [Value.toBCWithSymbols, htype_out]
                exact namespace_image_of_layout hχ houtputLayout
              have hbottoms_raw : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
                  ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ') := by
                intro x τ hmem
                obtain ⟨τ', hl⟩ := hbottoms x τ hmem
                exact return_bottom_lookup_namespace hlayout_b hl
              obtain ⟨hd_r, hi_pop, hpop_image, hpop_values, hpop_scope⟩ :=
                return_frame_cleanup_held hwf hentrySubtype hbodyExec hwrite_out
                  hmove_out_rt hi_r hbottoms_raw hget_out himage_r
              have hover_frame : ∀ bv ∈ Ω_w.curFrame.bindings, Overwritable Ω_w bv.2 :=
                hi_w.curFrame_overwritable_of_move hlook_w hmove_out_rt.moveable_of_move
                  (by rw [← hΩ_r]; exact hd_r)
              have hle_toBC : BC.LftCtx.Le Γ_b.toBC Γ.freeze.toBC := by
                rw [hcontext_b, LftCtx.freeze_toBC hΓw]
                have hlift : (liftContext Γ.toBC Ξ_b σ.applyLft).Le
                    (liftContext Γ.toBC (f_d.lftCtx hwf.validLftCtx) σ.applyLft) :=
                  liftContext_le (Γ := LftCtx.ofBC Γ.toBC) hσlft hfresh.toBC
                    (fun α ha => (f_d.lftCtx hwf.validLftCtx).frozenLive (hsig α ha)) hle
                have hback := (liftContext_initial_equiv (Γ := Γ.toBC) hliveSig hconsSig).2
                exact ⟨fun α ha => hback.1 α (hlift.1 α ha),
                  fun α ha => hback.2.1 α (hlift.2.1 α ha),
                  fun α β hab => hback.2.2 α β (hlift.2.2 α β hab)⟩
              have hle_b : Γ_b.Le (Γ.retake Γ_b).freeze := by
                refine LftCtx.le_of_toBC_le hwb hΓtw.freeze rfl ?_
                rw [LftCtx.freeze_toBC hΓtw, hΓtBC, ← LftCtx.freeze_toBC hΓw]
                exact hle_toBC
              have hcon_b : ∀ c ∈ (Γ.retake Γ_b).constraints,
                  BC.LftLe Γ_b (some c.shorter) (some c.longer) := by
                rw [hΓtL.2.2]
                intro c hc
                refine .assum ?_
                have h1 : c ∈ (liftContext Γ.toBC Ξ_b σ.applyLft).constraints :=
                  Finset.mem_union_left _ (by rw [hΓw.toBC_constraints]; exact hc)
                rw [← hcontext_b, hwb.toBC_constraints] at h1
                exact h1
              have hframe_r : FrameTransport (Ωls ops.length) Ω_r.outFrames := by
                rw [hframes_r]
                exact hf_exact
              -- a lifetime live after the call is hidden in `Γ_b` or visible in `Γ`
              have hliveB : ∀ x, BC.LftLive Γ_b x → x ∈ Γ_b.hidden ∨ x ∈ Γ.live \ Γ.hidden := by
                intro x hx
                by_cases hxh : x ∈ Γ_b.hidden
                · exact Or.inl hxh
                · refine Or.inr ?_
                  have h1 := hle_toBC.1 x (hwb.toBC_live_iff.mpr ⟨hx, hxh⟩)
                  rw [LftCtx.freeze_toBC hΓw] at h1
                  change x ∈ Γ.toBC.live at h1
                  rwa [hΓw.toBC_live] at h1
              have hfrozenMap : ∀ x ∈ Γ.hiddenFrozen.frozen, BC.LftLive Γ_b x →
                  x ∈ (Γ.retake Γ_b).hiddenFrozen.frozen := by
                intro x hx hl
                change x ∈ Γ.frozen ∪ Γ.hidden at hx
                change x ∈ (Γ.retake Γ_b).frozen ∪ Γ_b.hidden
                rw [hΓtL.2.1]
                rcases Finset.mem_union.mp hx with h | h
                · exact Finset.mem_union_left _ h
                · rcases hliveB x hl with hb | hv
                  · exact Finset.mem_union_right _ hb
                  · exact absurd h (Finset.mem_sdiff.mp hv).2
              have hipop := popFrame_invariant_held hi_r hd_r
              /- the frozen provenance of the opaque payloads at `Γ ◁ Γ_b`: a payload is valid
                 after the call, where the hidden lifetimes of `Γ` revealed by the callee are
                 no longer live -/
              have hvΓt : ∀ b ∈ (Env.consAnonList [v_out] Ω_r.popFrame).bindings,
                  ∀ {P name w}, Read b.2 P (.var name w) → w.FrozenValue (Γ.retake Γ_b) := by
                intro b hb P name w hr
                have hvw : (Value.var name w).AllValidLifetimes Γ_b :=
                  (hipop.core.wellFormedAndLive.allLive b hb).read hr
                have hw₀ := popFrame_var_frozen_held hv_r b hb hr
                refine Value.FrozenValue.of_frozenIn hw₀.2.2.1
                  (Value.FrozenIn.of_valid ?_ w hw₀.2.2.2 hvw)
                intro x hx _
                rw [hΓtL.2.1]
                exact hf hx
              -- the framing rule at `Γ ◁ Γ_b` for the caller's outer frames
              have hhid_r := hi_r.core.hiddenWf
              have hframeOut : FrameTransport
                  (Env.consAnonList (List.map values (List.range ops.length)).reverse
                    (Ωls ops.length)).outFrames
                  (Env.consAnonList [v_out] Ω_r.popFrame).outFrames := by
                rw [Env.outFrames_consAnonList, Env.outFrames_consAnonList, popFrame_outFrames]
                exact hframe_r.outFrames
              have hsubB : ∀ (x : String) (w : Value),
                  (.named x, w) ∈ (Env.consAnonList [v_out] Ω_r.popFrame).outFrames.bindings →
                  (.named x, w) ∈ (Env.consAnonList [v_out] Ω_r).outFrames.bindings := by
                intro x w hm
                rw [Env.outFrames_consAnonList, popFrame_outFrames] at hm
                rw [Env.outFrames_consAnonList, Env.bindings_eq_curFrame_append (Ω := Ω_r.outFrames)]
                exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
              have hdisX : (Γ.hidden \ (Env.consAnonList (List.map values (List.range ops.length)).reverse
                  (Ωls ops.length)).hiddenLists) ∩ Γ_b.frozen = ∅ := by
                apply Finset.eq_empty_of_forall_notMem
                intro x hx
                obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
                have hxh' := (Finset.mem_sdiff.mp hxh).1
                have hxl : x ∈ Γ_b.live \ Γ_b.hidden := hwb.record.1 hxf
                rcases hliveB x (Finset.mem_sdiff.mp hxl).1 with hb | hv
                · exact (Finset.mem_sdiff.mp hxl).2 hb
                · exact (Finset.mem_sdiff.mp hv).2 hxh'
              have hdisL : ∀ (x : String) (w : Value),
                  (.named x, w) ∈ (Env.consAnonList [v_out] Ω_r).outFrames.bindings →
                  w.hiddenLists ∩ Γ_b.frozen = ∅ := by
                intro x w hm
                have hmem : (BC.Binder.named x, w) ∈ (Env.consAnonList [v_out] Ω_r).bindings := by
                  rw [Env.bindings_eq_curFrame_append]
                  exact List.mem_append_right _ (by rwa [← Env.outFrames_bindings])
                have hsub := hhid_r.hiddenLists_subset_of_mem hmem
                apply Finset.eq_empty_of_forall_notMem
                intro y hy
                obtain ⟨hy₁, hy₂⟩ := Finset.mem_inter.mp hy
                have hm' : y ∈ Γ_b.hidden ∩ Γ_b.frozen := Finset.mem_inter.mpr ⟨hsub hy₁, hy₂⟩
                rw [hhid_r.1.2.1] at hm'
                exact Finset.notMem_empty y hm'
              have hXt : Γ_b.hidden \ (Env.consAnonList [v_out] Ω_r).hiddenLists ⊆
                  (Γ.retake Γ_b).hidden \ (Env.consAnonList [v_out] Ω_r.popFrame).hiddenLists := by
                refine Finset.sdiff_subset_sdiff (subset_refl _) ?_
                intro η hη
                rcases Env.mem_hiddenLists_consAnonList.mp hη with ⟨w, hw, hηw⟩ | hηΩ
                · exact Env.mem_hiddenLists_consAnonList.mpr (Or.inl ⟨w, hw, hηw⟩)
                · exact Env.mem_hiddenLists_consAnonList.mpr
                    (Or.inr (Env.hiddenLists_popFrame_subset Ω_r hηΩ))
              obtain ⟨hviewT, hkeptT⟩ := Env.OuterFrames.return_framing
                hargInv.core.outerView hargInv.core.outerKept hi_r.core.outerView
                hi_r.core.outerKept hframeOut hsubB hΓtL.2.1 hdisX hdisL hXt
              have htyT : TyVarCtx.WellFormed D Δ (Γ.retake Γ_b) := by
                have hty₀ := hi.core.wellFormedAndLive.tyVarsWf
                refine hty₀.withLifetimes (fun ht => BC.Value.AllFrozen.mono ?_ (hty₀.frozen ht))
                  (fun hc => ?_)
                · intro x hx
                  rw [hΓtL.2.1]
                  exact hx
                · rw [LftCtx.retake_frozenOnly Γ_b hΓw hdisjV]
                  exact hty₀.forget hc
              obtain ⟨hi_return, hreturn_image, hreturn_frame, hv_return⟩ :=
                restore_call_return_framed_of hle_b hcon_b htyT hv_r hvΓt hframe_r hviewT hkeptT hi_r hd_r
                  (hipop.core.hiddenWf.ctx hΓtw rfl)
              have hcaller_image : Ω_r.popFrame.toBCWithSymbols ν = Ωs m := by
                rw [Env.toBCWithSymbols, hreturn_image]
                simpa only [Env.toBCWithSymbols, hmops] using hresidual
              have hwcm : ∀ q ∈ (Ωs m).bindings, q.2.WellFormedL D Δ.toBC ∧ q.2.Closed := by
                rw [hmops, ← hresidual]
                simpa only [Env.toBCWithSymbols, Env.toBC_consAnonList] using
                  hargInv.core.wellFormedAndLive.toBCWithSymbols_wellFormedL ν
              have hΩtAvoid : BCEnvAvoids (Γ.retake Γ_b).hidden (Ωs m) := by
                rw [← hcaller_image]
                exact Env.SimInvariant.toBC_avoids_held hi_return ν
              rw [← hΓtBC] at hacc hdrop
              obtain ⟨haccR, hdestAvoid⟩ := hΓtw.envAccess hacc hΩtAvoid
                (CapaAvoids.of_ne_deref (by simp))
              have hτdwc := bcEnvAccess_wellFormedL_closed hwcm haccR
              have hdropR := hΓtw.forgettable hD hdrop hτdwc.1 hτdwc.2 hdestAvoid
                BC.LftSet.lifetimes_empty
              have hacc_return : BC.EnvAccess (Γ.retake Γ_b) (Ω_r.popFrame.toBCWithSymbols ν)
                  p .mut τ_dest π_dest := by
                rw [hcaller_image]
                exact haccR
              have hvH : v_out.toBC.lifetimes ∩ (Γ.retake Γ_b).hidden = ∅ := by
                have hav : BCAvoids Γ_b.hidden
                    (BC.Value.substFunDecl f_d αs (τs.map (BC.Value.substSymbols ν)) f_d.output) := by
                  rw [hτsFixed, ← subst_eq_substFunDecl_of_signature hwf hσlft hσty
                    (List.mem_append_right _ (List.mem_singleton_self _))]
                  exact fun z hz hm => hdisjB z hz (BC.Value.AllValidLifetimes.live_of_mem _ hvO hm)
                rw [← hout, ← hreturned, Value.toBCWithSymbols] at hav
                unfold BCAvoids at hav
                rw [bcValue_lifetimes_substSymbols] at hav
                apply Finset.eq_empty_of_forall_notMem
                intro z hz
                exact hav z (Finset.mem_inter.mp hz).2 (Finset.mem_inter.mp hz).1
              have hwrite_return : BC.EnvWrite (Ω_r.popFrame.toBCWithSymbols ν)
                  π_dest τ_out Ω' := by
                rw [hcaller_image]
                exact hwrite
              have hmoved : v_out.toBC.isMoveable D Δ.toBC := by
                rw [htype_out]
                exact hmove_desired
              obtain ⟨v_dest, π_runtime, Ω_dest, hplace_dest, hforget_dest,
                hcompat_dest, hwrite_dest, hi_final, himage_final, hframes_final, hv_final⟩ :=
                store_held_result_namespace hinj hi_return
                  hvH hv_return hreturned hmoved
                  hacc_return hdropR hcompat hwrite_return
              have hover_dest := hi_return.overwritable_held_place hplace_dest hforget_dest
              have hmember : BC.Outcome.state .unit (Γ.retake Γ_b).toBC
                  ((Ω_dest.pushAnon v_dest).toBCWithSymbols ν) ∈ Out := by
                rw [hΓtBC, himage_final, hOut]
                exact Set.mem_singleton _
              refine ⟨.state .unit (Γ.retake Γ_b) (Ω_dest.pushAnon v_dest),
                .callBodyReturn (σ := σ) (Ωs := Ωls) (υs := values) (m := ops.length)
                  (Ω_c := Ω_c) (Ω_e := Ω_e)
                  rfl rfl hdecl hlenα hlenτraw hwargsRaw rfl hleninputs hσlft hσty hlstart
                  hchain hinputTypesCaller hfresh rfl hentrySubtype hentryFrame hbodyExec
                  hle_toBC hplace_out hwiden_out hwrite_out hover_frame hmove_out_rt hd_r rfl
                  hplace_dest hcompat_dest hforget_dest hover_dest hwrite_dest rfl rfl,
                ⟨rfl, hi_final, ν, hinj, hmember⟩,
                ⟨ν, hinj, fun _ _ => rfl, hmember⟩, ⟨?_, hv_final⟩, ?_, hhid_b⟩
              · rw [hframes_final]
                simpa only [hargFrame] using hreturn_frame
              · have hargsCaller : CallerTransport Ω (Ωls ops.length) := by
                  rw [← hlstart]
                  exact CallerTransport.of_chain (fun k hk =>
                    EvalOp.callerTransport (hchain k hk ops[k] (List.getElem?_eq_getElem hk)))
                have hout_mem : (BC.Binder.anon, v_out) ∈
                    (Env.consAnonList [v_out] Ω_r.popFrame).bindings := by
                  rw [Env.bindings_consAnonList]
                  exact List.mem_append_left _ (by simp)
                have hPv : CallOutputValue D Δ ν f αs τs v_out := by
                  refine ⟨⟨Γ.retake Γ_b, held_value_wellFormed hi_return (List.mem_singleton_self _),
                    hi_return.core.wellFormedAndLive.allLive _ hout_mem⟩, ?_⟩
                  intro f_d' hdecl'
                  obtain rfl := hdecl.unique hdecl'
                  rw [hreturned, hout]
                intro x u' hmem
                exact OutcomeCallerFrame.of_return_mem hargsCaller hframe_r hwrite_dest hPv hmem
      | assign he | abort he | nop he | «return» he | «break» he | «continue» he
      | free he | switch he | switchSymbolic he | matchCons he | matchAdt he | loop he
      | callPtr he =>
          cases he

end BorrowCheck.LLBCA.Call
