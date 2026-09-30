module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyBlockComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyLoopComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodySwitchComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyMatchComposition
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem bc_reorg_prefix {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Ξ Ξ' : BC.LftCtx} {Ω Ω' : BC.Env} {b : BC.Block} {Out : Set BC.Outcome}
    (hpre : BC.Reorg D Δ Ξ Ω Ξ' Ω') (h : BC.EvalBlock D Δ Ξ' Ω' b Out) :
    BC.EvalBlock D Δ Ξ Ω b Out := by
  cases h with
  | empty he hr ho => exact .empty he (hpre.trans hr) ho
  | seq he hr hs ht hx ho => exact .seq he (hpre.trans hr) hs ht hx ho

section

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
  {f_d : BC.FunDecl} {σ : BC.Subst}

mutual

/-- Instantiate the actual source derivation. Primitive transports are supplied
by the proved call-site interfaces; control flow recursively transports only
real source subderivations and returns witnessed, possibly pruned outcomes. -/
theorem callee_evalStmt_subst
  (hD : D.WellFormed)
  (hm : ∀ Ξ : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
  (hop : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Operand.subst σ op) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
    BC.EvalRv D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Rvalue.subst σ rv) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
    (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
    BC.Forgettable D Δ (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ))
  (henvsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    BC.EnvSubtype D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω'))
  (hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft))
  (hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω))
  (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)

    {Ξ : BC.LftCtx} {Ω : BC.Env}
    {s : BC.Statement} {Out : Set BC.Outcome}
    (h : BC.EvalStmt D f_d.tyVarCtx Ξ Ω s Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) :
    ∃ Out', BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (s.subst σ) Out' ∧ ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  have hsource := h
  have hL : σ.lft = σ.applyLft := by rfl
  cases h with
  | assign he heval ha hf hc hwrite hOut =>
      subst he; subst hOut
      rename_i p rv τ_rv Ω₁ τ_dest π_dest Ω₂
      obtain ⟨heval', hτ, hw₁⟩ := hrv Ξ Ω Ω₁ rv τ_rv hsig hw heval
      have hwdest := envAccess_wellFormed hw₁ ha
      have hw₂ := envWrite_wellFormed hD hwrite (envAccess_read ha) hw₁ hc
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa] at ha'
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω₂)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .assign rfl heval' ha' (hforget Ξ τ_dest false hsig hwdest.arityOk hf)
          (compat_subst hD hτ.arityOk hc) (envWrite_subst hwrite) rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw₂
  | abort he hOut =>
      subst he; subst hOut
      refine ⟨{.abort}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .abort rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .abort (Set.mem_singleton _)
  | nop he hOut =>
      subst he; subst hOut
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .nop rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «return» he hOut =>
      subst he; subst hOut
      refine ⟨{.state .return (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .return rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «break» he hOut =>
      subst he; subst hOut
      rename_i n
      refine ⟨{.state (.break n) (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .break rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | «continue» he hOut =>
      subst he; subst hOut
      rename_i n
      refine ⟨{.state (.continue n) (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        exact .continue rfl rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw
  | free he ha hf hc hwrite hOut =>
      subst he; subst hOut
      rename_i p τ π τ_b Ω'
      have hwbox := envAccess_wellFormed hw ha
      have hwτ : τ.WellFormed D f_d.tyVarCtx := by
        simpa only [BC.Value.WellFormed] using hwbox
      have hwb := (BC.Compat.wellFormed_iff hD hc).mpr hwbox
      have hw' := envWrite_wellFormed hD hwrite (envAccess_read ha) hw (.bot rfl hc)
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa, BC.Value.subst] at ha'
      refine ⟨{.state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')}, ?_, ?_⟩
      · simp only [BC.Statement.subst]
        refine .free (τ_b := τ_b.subst σ) rfl ha'
          (hforget Ξ τ false hsig hwτ.arityOk hf) ?_ ?_ rfl
        · simpa only [BC.Value.subst] using compat_subst hD hwb.arityOk hc
        · simpa only [BC.Value.subst] using envWrite_subst hwrite
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig hw'
  | @switch Ξ Ω s Out op τ_lit Ω' branches fallback outs out_other
      he heval hlit hcover hbranches hsubsets hfallback hfsubset =>
      subst s
      obtain ⟨hop', hτ, hw'⟩ := hop Ξ Ω Ω' op τ_lit hsig hw heval
      rw [isLitType_subst_eq hlit] at hop'
      simp only [BC.Statement.subst]
      apply switch_subst hop' hlit hcover
      · intro i br hget
        obtain ⟨lv, b_i⟩ := br
        obtain ⟨C, he, hwC⟩ := callee_evalBlock_subst
          hD hm hop hrv hcall hforget henvsub hle hvalid hreorg
          (hbranches i (lv, b_i) hget) hsig hw'
        exact ⟨C, he, fun o ho => (hwC o ho).mono (hsubsets i (lv, b_i) hget)⟩
      · intro b hf
        obtain ⟨C, he, hwC⟩ := callee_evalBlock_subst
          hD hm hop hrv hcall hforget henvsub hle hvalid hreorg (hfallback b hf) hsig hw'
        exact ⟨C, he, fun o ho => (hwC o ho).mono (hfsubset b hf)⟩
  | @matchCons Ξ Ω s Out p π T n τs υs branches b_l l Out_l
      he ha hget hbody hsubset =>
      subst s
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hforget henvsub hle hvalid hreorg hbody hsig hw
      have ha' := envAccess_subst_lift (hm Ξ hsig) ha
      simp only [substCapa, BC.Value.subst] at ha'
      refine ⟨C, ?_, fun o ho => (hwC o ho).mono hsubset⟩
      simp only [BC.Statement.subst]
      refine .matchCons (l := l) rfl ha' ?_ heval (fun _ ho => ho)
      rw [substCtorBranches_eq_map, List.getElem?_map, hget]
      rfl
  | @matchAdt Ξ Ω s Out p π T αs τs T_d branches Ωs outs
      he ha hd hbounds hcover hwrites hbranches hsubsets =>
      subst s
      simp only [BC.Statement.subst]
      apply matchAdt_subst hD (hm Ξ hsig) hw ha hd hbounds hcover hwrites
      intro k br hget hwk
      obtain ⟨n, b_k⟩ := br
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hforget henvsub hle hvalid hreorg
        (hbranches k (n, b_k) hget) hsig hwk
      exact ⟨C, heval, fun o ho => (hwC o ho).mono (hsubsets k (n, b_k) hget)⟩
  | @loop Ξ Ω s Out b Ξ_f Ω_f Out_b he hctx hsub hall hbody hnonunit hback hOut =>
      subst s; subst Out
      have hsig_f : ∀ α ∈ f_d.lifetimes, α ∈ Ξ_f.frozen :=
        fun α ha => hctx.2.1 α (hsig α ha)
      have hw_f := envSubtype_wellFormed hD hsub hw
      obtain ⟨C, heval, hwC⟩ := callee_evalBlock_subst
        hD hm hop hrv hcall hforget henvsub hle hvalid hreorg hbody hsig_f hw_f
      simp only [BC.Statement.subst]
      apply loop_subst (hle Ξ Ξ_f hsig hctx) (henvsub Ξ Ω Ω_f hsig hw hsub)
        (hvalid Ξ_f Ω_f hall) heval hwC hnonunit
      intro Ξ₀ Ω₀ hmem hsig₀ hw₀
      obtain ⟨hl, hs⟩ := hback _ hmem Ξ₀ Ω₀ rfl
      exact ⟨hle Ξ₀ Ξ_f hsig₀ hl, henvsub Ξ₀ Ω₀ Ω_f hsig₀ hw₀ hs⟩
  | @call Ξ Ω s Out p g βs υs ops g_d m τ_out τ_dest π_dest Ω' Ωs values
      he hd hα hτ hlen hinputs hαlive hτlive hwargs heargs hconstraints hmove hfg
      hzero hops hargs hout ha hdrop hc hwrite hOut =>
      subst s
      obtain ⟨Ω₁, hOut₁, heval, hw₁⟩ := hcall Ξ Ω p g βs υs ops Out hsig hw hsource
      refine ⟨{.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω₁)}, ?_, ?_⟩
      · simpa only [BC.Statement.subst, hL] using heval
      · intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (by simp [hOut₁])
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (by simp [hOut₁]) hsig hw₁
termination_by sizeOf s
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | (have hmem := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
         simp only [BC.Statement.switch.sizeOf_spec, BC.Statement.«match».sizeOf_spec,
           Prod.mk.sizeOf_spec] at hmem ⊢
         omega)

theorem callee_evalBlock_subst
  (hD : D.WellFormed)
  (hm : ∀ Ξ : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (liftContext Γ Ξ σ.applyLft))
  (hop : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (op : BC.Operand) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalOp D f_d.tyVarCtx Ξ Ω op τ Ω' →
    BC.EvalOp D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Operand.subst σ op) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hrv : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env) (rv : BC.Rvalue) (τ : BC.Value),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalRv D f_d.tyVarCtx Ξ Ω rv τ Ω' →
    BC.EvalRv D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Rvalue.subst σ rv) (τ.subst σ) (substEnv σ Ω') ∧
    τ.WellFormed D f_d.tyVarCtx ∧ ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hcall : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env) (p : BC.Place) (g : String)
    (βs : List Lifetime) (υs : List BC.Value) (ops : List BC.Operand) (Out : Set BC.Outcome),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EvalStmt D f_d.tyVarCtx Ξ Ω (.call p g βs υs ops) Out →
    ∃ Ω', Out = {.abort, .state .unit Ξ Ω'} ∧
      BC.EvalStmt D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
        (.call p g (βs.map σ.applyLft) (υs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω')} ∧
      ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
  (hforget : ∀ (Ξ : BC.LftCtx) (τ : BC.Value) (inside : Bool),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    τ.ArityOk D → BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside τ →
    BC.Forgettable D Δ (liftContext Γ Ξ σ.applyLft) ∅ inside (τ.subst σ))
  (henvsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' →
    BC.EnvSubtype D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω) (substEnv σ Ω'))
  (hle : ∀ Ξ Ξ' : BC.LftCtx, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) → Ξ.Le Ξ' →
    (liftContext Γ Ξ σ.applyLft).Le (liftContext Γ Ξ' σ.applyLft))
  (hvalid : ∀ (Ξ : BC.LftCtx) (Ω : BC.Env), BC.Env.AllValidLifetimes Ξ Ω →
    BC.Env.AllValidLifetimes (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω))
  (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
    (∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) →
    BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω') ∧
    (∀ α ∈ f_d.lifetimes, α ∈ Ξ'.frozen) ∧
    ∀ p ∈ Ω'.bindings, p.2.WellFormed D f_d.tyVarCtx)
    {Ξ : BC.LftCtx} {Ω : BC.Env}
    {b : BC.Block} {Out : Set BC.Outcome}
    (h : BC.EvalBlock D f_d.tyVarCtx Ξ Ω b Out)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D f_d.tyVarCtx) :
    ∃ Out', BC.EvalBlock D Δ (liftContext Γ Ξ σ.applyLft) (substEnv σ Ω)
      (BC.Block.subst σ b) Out' ∧ ∀ o ∈ Out', SourceOutcome D f_d Γ σ Out o := by
  cases h with
  | empty he hr hOut =>
      subst he; subst hOut
      rename_i Ξ' Ω'
      obtain ⟨hr', hsig', hw'⟩ := hreorg Ξ Ξ' Ω Ω' hsig hw hr
      refine ⟨{.state .unit (liftContext Γ Ξ' σ.applyLft) (substEnv σ Ω')}, ?_, ?_⟩
      · simp only [BC.Block.subst]
        exact .empty rfl hr' rfl
      · intro o ho
        obtain rfl := Set.mem_singleton_iff.mp ho
        exact .state (Set.mem_singleton _) hsig' hw'
  | @seq Ξ Ω b Out s b_tail Ξ_h Ω_h Out_s cont he hr hs ht hx hOut =>
      subst b; subst Out
      obtain ⟨hr', hsig_h, hw_h⟩ := hreorg Ξ Ξ_h Ω Ω_h hsig hw hr
      obtain ⟨Out_s', hs', hw_s⟩ := callee_evalStmt_subst
        hD hm hop hrv hcall hforget henvsub hle hvalid hreorg hs hsig_h hw_h
      apply blockSeq_subst hr' hs' hw_s ?_ hx
      intro Ξ₀ Ω₀ hmem hsig₀ hw₀
      exact callee_evalBlock_subst hD hm hop hrv hcall hforget henvsub hle hvalid hreorg
        (ht (.state .unit Ξ₀ Ω₀) hmem Ξ₀ Ω₀ rfl) hsig₀ hw₀
termination_by sizeOf b
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    decreasing_tactic

end

end

end BorrowCheck.LLBCA.Call

end
