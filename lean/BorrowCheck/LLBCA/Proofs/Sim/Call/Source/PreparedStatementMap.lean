module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementComposition
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Source.PreparedStatementBranches

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem instantiatedCheckingBodyMap
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {f_d : BC.FunDecl}
    (κ : BC.LftCtx → BC.LftCtx) (ν ρ : SymbolId → SymbolId)
    (σ : BC.Subst) (η : Equiv.Perm SymbolId)
    (hD : D.WellFormed) (hρ : Function.Injective ρ)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (hσsym : ∀ a, (σ.applyTy a).symbols = ∅)
    (hσ : ∀ v : BC.Value, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hm : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      FrozenForget.LftMorphism (Option.map σ.applyLft) Ξ (κ Ξ))
    (hlive : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ α, BC.LftLive Ξ α → BC.LftLive (κ Ξ) (σ.applyLft α))
    (hrv : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {rv : BC.Rvalue} {τ : BC.Value},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalRv D f_d.tyVarCtx Ξ E rv τ E' →
      BC.EvalRv D Δ (κ Ξ) (substEnv σ E) (rv.subst σ) (τ.subst σ) (substEnv σ E'))
    (hcall : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {f : String}
        {αs : List Lifetime} {τs : List BC.Value} {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.call p f αs τs ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.call p f (αs.map σ.applyLft) (τs.map (BC.Value.subst σ))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (κ Ξ) (substEnv σ E')})
    (hcallPtr : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ {E E' : BC.Env} {p : BC.Place} {op : BC.Operand} {αs : List (Option Lifetime)}
        {ops : List BC.Operand},
      (∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EvalStmt D f_d.tyVarCtx Ξ E (.callPtr p op αs ops) {.abort, .state .unit Ξ E'} →
      BC.EvalStmt D Δ (κ Ξ) (substEnv σ E)
        (.callPtr p (op.subst σ) (αs.map (Option.map σ.applyLft))
          (ops.map (BC.Operand.subst σ)))
        {.abort, .state .unit (κ Ξ) (substEnv σ E')})
    (hforget : ∀ Ξ, (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      ∀ v : BC.Value, ∀ inside, v.WellFormedV D f_d.tyVarCtx →
      BC.Forgettable D f_d.tyVarCtx Ξ ∅ inside v →
      BC.Forgettable D Δ (κ Ξ) ∅ inside (v.subst σ))
    (hreorg : ∀ (Ξ Ξ' : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω' →
      BC.Reorg D Δ (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (κ Ξ') (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)))
    (hsub : ∀ (Ξ : BC.LftCtx) (Ω Ω' : BC.Env),
      (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      (∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) →
      BC.EnvSubtype D f_d.tyVarCtx Ξ Ω Ω' → (∀ p ∈ Ω'.bindings, p.2.LCv []) →
      BC.EnvSubtype D Δ (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
        (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)))
    (hle : ∀ Ξ Ξ', (∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen) →
      Ξ.Le Ξ' → (κ Ξ).Le (κ Ξ'))
    (hvalid : ∀ Ξ Ω, BC.Env.AllValidLifetimes Ξ Ω →
      BC.Env.AllValidLifetimes (κ Ξ) (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))) :
    CheckingBodyMap D Δ f_d κ
      (fun Ω => instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (fun s => instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s))
      (fun b => instantiateBlockWithSymbols ν σ (blockWithSymbols ρ b)) := by
  let Φ := fun Ω : BC.Env => instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ)
  let S := fun s => instantiateStatementWithSymbols ν σ (statementWithSymbols ρ s)
  let B := fun b => instantiateBlockWithSymbols ν σ (blockWithSymbols ρ b)
  change CheckingBodyMap D Δ f_d κ Φ S B
  have hΦwf (Ω : BC.Env) (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx) :
      ∀ p ∈ (Φ Ω).bindings, p.2.WellFormedV D Δ := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact instantiateValueWithSymbols_wellFormed ν σ η hη hσ hD ((hw r hr).substSymbols ρ)
  have hLit (bs : BC.PartialMap BC.Literal.Val BC.Block) :
      instantiateLiteralBranchesWithSymbols ν σ (literalBranchesWithSymbols ρ bs) =
        bs.map B := by
    cases bs
    rfl
  have hCtor (bs : BC.PartialMap Nat BC.Block) :
      instantiateConstructorBranchesWithSymbols ν σ (constructorBranchesWithSymbols ρ bs) =
        bs.map B := by
    cases bs
    rfl
  refine {
    block_nil := by simp only [B, blockWithSymbols, instantiateBlockWithSymbols]
    block_cons := by
      intros
      simp only [B, S, blockWithSymbols, instantiateBlockWithSymbols]
    switch_eq := ?_
    match_eq := ?_
    loop_eq := by
      intros
      simp only [S, B, statementWithSymbols, instantiateStatementWithSymbols]
    wellFormed := hΦwf
    atomic := ?_
    reorg := ?_
    subtype := ?_
    context := hle
    valid := hvalid
    literal := ?_
    constructor := ?_
    folded := ?_
    symbolic := ?_ }
  · intro p bs fallback
    simp only [S, statementWithSymbols, instantiateStatementWithSymbols, hLit]
    cases fallback with
    | none => rfl
    | some b => rfl
  · intro p bs
    simp only [S, statementWithSymbols, instantiateStatementWithSymbols, hCtor]
  · intro Ξ Ω Ω_a s Out hatomic hsymS he hsig hw hwa hr
    have hsource := he
    have single (r : BC.Result) (E E_a : BC.Env)
        (hOut : Out = {.state r Ξ E})
        (heval : BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) {.state r (κ Ξ) E_a})
        (hrel : BC.Env.LayoutEquivalent D E_a (Φ E))
        (hwE : ∀ p ∈ E.bindings, p.2.WellFormedV D f_d.tyVarCtx)
        (hwE_a : ∀ p ∈ E_a.bindings, p.2.WellFormedV D Δ) :
        ∃ C, BC.EvalStmt D Δ (κ Ξ) Ω_a (S s) C ∧
          ∀ o ∈ C, MappedSourceOutcome D Δ f_d κ Φ Out o := by
      refine ⟨_, heval, ?_⟩
      intro o ho
      obtain rfl := Set.mem_singleton_iff.mp ho
      exact .state (hOut ▸ Set.mem_singleton _) hrel hsig hwE hwE_a
    cases he with
    | assign hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalAssign_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
            (hlive Ξ hsig) hσ (hrv Ξ hsig) (hforget Ξ hsig) hsource
            (RvalueFnArgsSymbolFree.of_symbols (by simpa only [statementSymbols] using hsymS))
            hσsym hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | free hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalFree_instantiateRenamed_layout ν ρ σ η hη hD (hm Ξ hsig)
            (hlive Ξ hsig) hσ (hforget Ξ hsig) hsource hw Ω_a hwa hr
        exact single .unit E E_a hOut he hrel hwE hwE_a
    | call hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCall_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcall Ξ hsig)
            hsource hw Ω_a hwa hr
        refine ⟨_, he, ?_⟩
        intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (hOut ▸ Set.mem_insert _ _)
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (hOut ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            hrel hsig hwE hwE_a
    | abort hs hOut =>
        subst s; subst Out
        refine ⟨{.abort}, ?_, ?_⟩
        · simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
          exact .abort rfl rfl
        · intro o ho
          obtain rfl := Set.mem_singleton_iff.mp ho
          exact .abort (Set.mem_singleton _)
    | nop hs hOut =>
        subst s
        apply single .unit Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .nop rfl rfl
    | «return» hs hOut =>
        subst s
        apply single .return Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .return rfl rfl
    | «break» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .break rfl rfl
    | «continue» hs hOut =>
        subst s
        apply single _ Ω Ω_a hOut ?_ hr hw hwa
        simp only [S, statementWithSymbols, instantiateStatementWithSymbols]
        exact .continue rfl rfl
    | callPtr hs =>
        subst s
        obtain ⟨E, E_a, hOut, he, hrel, hwE, hwE_a⟩ :=
          evalCallPtr_instantiateRenamed_layout ν ρ σ η hη hD hσ (hcallPtr Ξ hsig)
            hsource hw Ω_a hwa hr
        refine ⟨_, he, ?_⟩
        intro o ho
        rcases Set.mem_insert_iff.mp ho with rfl | ho
        · exact .abort (hOut ▸ Set.mem_insert _ _)
        · obtain rfl := Set.mem_singleton_iff.mp ho
          exact .state (hOut ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
            hrel hsig hwE hwE_a
    | switch hs | matchCons hs | matchAdt hs | loop hs | switchSymbolic hs =>
        subst s
        cases hatomic
  · intro Ξ Ξ' Ω Ω' Ω_a he hsig hw hwa hr
    have hcanonical := hreorg Ξ Ξ' Ω Ω' hsig hw he
    obtain ⟨E, he_a, hr_a, hw_a⟩ := hcanonical.layoutEquivalent hD (hΦwf Ω hw) hwa hr
    obtain ⟨hrenamed, hfrozen, hw'⟩ :=
      reorg_renameSymbols (ρ := id) (fun _ _ h => h) hD hw he
    refine ⟨E, he_a, hr_a, hw_a, ?_, hw'⟩
    intro α ha
    rw [hfrozen]
    exact hsig α ha
  · intro Ξ Ω Ω' Ω_a he hv' hsig hw hwa hr
    exact hr.subtype_leftV hD (fun p hp => (hwa p hp).toRec) (hΦwf Ω hw)
      (hsub Ξ Ω Ω' hsig hw he hv')
  · intro Ξ Ω Ω_a p π τ ha hlit hsig hw hwa hr
    cases τ with
    | lit l =>
        have ha_i := envAccess_instantiateWithSymbols ν σ η hη
          (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
        simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
        obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
        obtain rfl := hv.eq_of_lit_right
        exact ha_a
    | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
    | resLoan | box | adt | cons | bot | symbolic | ifThenElse | fnPtr => cases hlit
  · intro Ξ Ω Ω_a p π T n ts vs ha hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain ⟨us, ws, rfl⟩ := hv.cons_head
    exact ⟨us, ws, ha_a⟩
  · intro Ξ Ω Ω_a p π T αs ts T_d branches Ωs ha hd hbounds hwrites hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols,
      List.map_map, Function.comp_def] at ha_i
    let V := fun n => instantiateValueWithSymbols ν σ
      ((BC.Value.cons T n ts (T_d.fieldTypes n αs ts)).substSymbols ρ)
    have hbridge (n : Nat) (hn : n < T_d.constructors.length) :
        BC.Value.LayoutEquivalent D
          (.cons T n (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))
            (T_d.fieldTypes n (αs.map (Option.map (BC.LftVar.rename σ.applyLft)))
              (ts.map (fun v => instantiateValueWithSymbols ν σ (v.substSymbols ρ)))))
          (V n) :=
      unfold_cons_instantiateRenamed_layout ν ρ σ η hη hD hσ hd hn
        (envAccess_wellFormed hw ha)
    have hwrite_i (k : Nat) (b : BC.Block) (hget : branches[k]? = some b) :
        BC.EnvWrite (Φ Ω) π (V k) (Φ (Ωs k)) :=
      envWrite_instantiateWithSymbols ν σ η hη ((hwrites k b hget).substSymbols ρ)
    obtain ⟨us, Es, ha_a, hEs⟩ := folded_layout_front Φ V hD hd ha ha_i hbounds
      hwrites hwrite_i hbridge hw (hΦwf Ω hw) hwa hr
    exact ⟨_, us, Es, ha_a, hEs⟩
  · intro Ξ Ω Ω_a p π symbol ha hsig hw hwa hr
    have ha_i := envAccess_instantiateWithSymbols ν σ η hη
      (hm Ξ hsig) (hlive Ξ hsig) (ha.substSymbols ρ)
    simp only [substCapa, BC.Value.substSymbols, instantiateValueWithSymbols] at ha_i
    obtain ⟨v, ha_a, hv⟩ := hr.access ha_i
    obtain rfl := hv.eq_of_symbolic_right
    refine ⟨ρ symbol, ha_a, fun b => ⟨?_,
      BC.Env.expand_wellFormed hD _ _ hwa,
      BC.Env.expand_wellFormed hD _ _ hw⟩⟩
    simpa only [Φ, instantiateRenamedEnv_expand ν ρ σ hρ havoid] using
      hr.expand (ρ symbol) b

theorem instantiateValue_identity (v : BC.Value) :
    instantiateValueWithSymbols id ⟨id, BC.Value.var⟩ v = v := by
  have hη : ∀ a, ((BC.Subst.mk id BC.Value.var).applyTy a).substSymbols (Equiv.refl SymbolId) =
      ((BC.Subst.mk id BC.Value.var).applyTy a).substSymbols id := by
    intro a
    simp only [BC.Subst.applyTy, BC.Value.substSymbols]
  rw [← instantiateValueWithSymbols_conjugate id ⟨id, BC.Value.var⟩ (Equiv.refl SymbolId) hη v]
  change ((v.substSymbols id).subst ⟨id, BC.Value.var⟩).substSymbols id = v
  simp only [BC.Value.substSymbols_id, value_subst_identity]

theorem instantiateEnv_identity (Ω : BC.Env) :
    instantiateEnvWithSymbols id ⟨id, BC.Value.var⟩ Ω = Ω := by
  cases Ω with
  | mk ps =>
      simp [instantiateEnvWithSymbols, instantiateValue_identity]

theorem substEnv_identity (Ω : BC.Env) : substEnv ⟨id, BC.Value.var⟩ Ω = Ω := by
  cases Ω with
  | mk ps =>
      simp [substEnv, value_subst_identity]

theorem instantiateOperand_identity (op : BC.Operand) :
    instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ op = op := by
  have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
    funext α
    simp only [BC.Subst.applyLft]
  have hv : BC.Value.subst ⟨id, BC.Value.var⟩ = id := funext value_subst_identity
  apply BC.Operand.rec
    (motive_1 := fun op => instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ op = op)
    (motive_2 := fun ops =>
      ops.map (instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩) = ops)
    (t := op)
  case move | copy | lit =>
    intros
    simp only [instantiateOperandWithSymbols]
  case tuple =>
    intro ops ih
    simp only [instantiateOperandWithSymbols, ih]
  case cons =>
    intro T n αs ts ops ih
    simp only [instantiateOperandWithSymbols, ih, hl, hv, List.map_id]
  case nil => rfl
  case cons =>
    intro op ops ih ihs
    simp only [List.map_cons, ih, ihs]

theorem instantiateRvalue_identity (rv : BC.Rvalue) :
    instantiateRvalueWithSymbols id ⟨id, BC.Value.var⟩ rv = rv := by
  cases rv with
  | op op | unOp u op | new op =>
      simp only [instantiateRvalueWithSymbols, instantiateOperand_identity]
  | fnPtr f αs τs =>
      have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := rfl
      have hv : BC.Value.subst ⟨id, BC.Value.var⟩ = id := funext value_subst_identity
      have hr : BC.LftVar.rename id = id := by
        funext v
        cases v with
        | free α => rfl
        | bound b => rfl
      simp only [instantiateRvalueWithSymbols, hl, hv, hr, List.map_id]
  | binOp o a b =>
      simp only [instantiateRvalueWithSymbols, instantiateOperand_identity]
  | mutBorrow p | shrBorrow p | resBorrow p => rfl

mutual
theorem instantiateStatement_identity (s : BC.Statement) :
    instantiateStatementWithSymbols id ⟨id, BC.Value.var⟩ s = s := by
  cases s with
  | assign p rv =>
      simp only [instantiateStatementWithSymbols, instantiateRvalue_identity]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
        funext α
        simp only [BC.Subst.applyLft]
      have hv : instantiateValueWithSymbols id ⟨id, BC.Value.var⟩ = id :=
        funext instantiateValue_identity
      have ho : instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ = id :=
        funext instantiateOperand_identity
      simp only [instantiateStatementWithSymbols, hl, hv, ho, List.map_id]
  | callPtr p op αs ops =>
      have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
        funext α
        simp only [BC.Subst.applyLft]
      have ho : instantiateOperandWithSymbols id ⟨id, BC.Value.var⟩ = id :=
        funext instantiateOperand_identity
      simp only [instantiateStatementWithSymbols, hl, ho, Option.map_id, id_eq, List.map_id, List.map_id']
  | switch p bs fallback =>
      rw [instantiateStatementWithSymbols, instantiateLiteralBranches_identity bs,
        instantiateFallback_identity fallback]
  | «match» p bs =>
      rw [instantiateStatementWithSymbols, instantiateConstructorBranches_identity bs]
  | loop b =>
      rw [instantiateStatementWithSymbols, instantiateBlock_identity b]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem instantiateBlock_identity (b : BC.Block) :
    instantiateBlockWithSymbols id ⟨id, BC.Value.var⟩ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      rw [instantiateBlockWithSymbols, instantiateStatement_identity s, instantiateBlock_identity b]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem instantiateLiteralBranches_identity (bs : BC.PartialMap BC.Literal.Val BC.Block) :
    instantiateLiteralBranchesWithSymbols id ⟨id, BC.Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [instantiateLiteralBranchesWithSymbols]
      congr
      funext k h
      exact instantiateBlock_identity (get k h)
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem instantiateConstructorBranches_identity (bs : BC.PartialMap Nat BC.Block) :
    instantiateConstructorBranchesWithSymbols id ⟨id, BC.Value.var⟩ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [instantiateConstructorBranchesWithSymbols]
      congr
      funext k h
      exact instantiateBlock_identity (get k h)
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem instantiateFallback_identity (fallback : Option BC.Block) :
    instantiateFallbackWithSymbols id ⟨id, BC.Value.var⟩ fallback = fallback := by
  cases fallback with
  | none => rfl
  | some b =>
      rw [instantiateFallbackWithSymbols, instantiateBlock_identity b]
termination_by BC.Statement.fallbackRank fallback
decreasing_by statement_rank_decreasing
end

theorem renamedCheckingBodyMap
    {D : BC.DeclCtx} {f_d : BC.FunDecl}
    (ρ : SymbolId → SymbolId) (hD : D.WellFormed) (hρ : Function.Injective ρ) :
    CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => Ω.substSymbols ρ) (statementWithSymbols ρ) (blockWithSymbols ρ) := by
  have hl : (BC.Subst.mk id BC.Value.var).applyLft = id := by
    funext α
    simp only [BC.Subst.applyLft]
  have hv : BC.Value.subst ⟨id, BC.Value.var⟩ = id := funext value_subst_identity
  have hop : BC.Operand.subst ⟨id, BC.Value.var⟩ = id := by
    funext op
    rw [← instantiateOperandWithSymbols_eq_subst id]
    exact instantiateOperand_identity op
  have hrv (rv : BC.Rvalue) : rv.subst ⟨id, BC.Value.var⟩ = rv := by
    rw [← instantiateRvalueWithSymbols_eq_subst id]
    exact instantiateRvalue_identity rv
  have hm (Ξ : BC.LftCtx) :
      FrozenForget.LftMorphism (Option.map (BC.Subst.mk id BC.Value.var).applyLft) Ξ Ξ := by
    have hmf : BC.LftVar.mapFree id = id := BC.LftVar.mapFree_id_fun
    rw [hl]
    refine ⟨rfl, ?_, ?_⟩
    · intro α β he
      simpa only [Option.map_id, hmf, id_eq] using he
    · intro α he
      simpa only [Option.map_id, hmf, id_eq] using he
  have M : CheckingBodyMap D f_d.tyVarCtx f_d id
      (fun Ω => instantiateEnvWithSymbols id ⟨id, BC.Value.var⟩ (Ω.substSymbols ρ))
      (fun s => instantiateStatementWithSymbols id ⟨id, BC.Value.var⟩ (statementWithSymbols ρ s))
      (fun b => instantiateBlockWithSymbols id ⟨id, BC.Value.var⟩ (blockWithSymbols ρ b)) := by
    apply instantiatedCheckingBodyMap id id ρ ⟨id, BC.Value.var⟩ (Equiv.refl SymbolId) hD hρ
    · intro a
      simp only [BC.Subst.applyTy, BC.Value.substSymbols]
    · intro s a
      simp [BC.Subst.applyTy, BC.Value.symbols]
    · intro a
      simp only [BC.Subst.applyTy, BC.Value.symbols]
    · intro v hw
      simpa only [value_subst_identity] using hw
    · intro Ξ hs
      exact hm Ξ
    · intro Ξ hs α ha
      change BC.LftLive Ξ α
      exact ha
    · intro Ξ hs E E' rv τ hw he
      simpa only [substEnv_identity, hrv, value_subst_identity, id_eq] using he
    · intro Ξ hs E E' p f αs ts ops hw he
      simpa only [substEnv_identity, hl, hv, hop, List.map_id, id_eq] using he
    · intro Ξ hs E E' p o αs ops hw he
      simpa only [substEnv_identity, hl, hop, Option.map_id, List.map_id, id_eq] using he
    · intro Ξ hs v inside hw he
      simpa only [value_subst_identity, id_eq] using he
    · intro Ξ Ξ' Ω Ω' hs hw he
      simpa only [instantiateEnv_identity, id_eq] using (reorg_renameSymbols hρ hD hw he).1
    · intro Ξ Ω Ω' hs hw he hv'
      simpa only [instantiateEnv_identity, id_eq] using
        envSubtype_renameSymbols ρ hD hw hv' he
    · intro Ξ Ξ' hs he
      exact he
    · intro Ξ Ω he
      simpa only [instantiateEnv_identity, id_eq] using env_allValid_substSymbols ρ he
  simpa only [instantiateEnv_identity, instantiateStatement_identity, instantiateBlock_identity] using M

theorem envSubtype_instantiateRenamed
    {D : BC.DeclCtx} {Δ_s Δ : BC.TyVarCtx} {Ξ Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (ν ρ : SymbolId → SymbolId) (σ : BC.Subst)
    (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D Δ_s → (v.subst σ).WellFormed D Δ)
    (hraw : ∀ E E', (∀ p ∈ E.bindings, p.2.WellFormedV D Δ_s) →
      BC.EnvSubtype D Δ_s Ξ E E' → BC.EnvSubtype D Δ Γ (substEnv σ E) (substEnv σ E'))
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedV D Δ_s)
    (he : BC.EnvSubtype D Δ_s Ξ Ω Ω') (hc' : ∀ p ∈ Ω'.bindings, p.2.LCv []) :
    BC.EnvSubtype D Δ Γ (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hwθ := env_wellFormed_substSymbols θ hw
  have hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormedV D Δ_s := fun q hq =>
    ⟨hc' q hq, envSubtype_wellFormed hD he (fun p hp => (hw p hp).2) q hq⟩
  have heθ := envSubtype_renameSymbols θ hD hw (fun p hp => (hw' p hp).1) he
  have heσ := hraw _ _ hwθ heθ
  have heη := envSubtype_renameSymbols η hD (env_wellFormed_subst hD hσ hwθ)
    (fun p hp => (env_wellFormed_subst hD hσ (env_wellFormed_substSymbols θ hw') p hp).1) heσ
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using heη

theorem callee_reorg_instantiateRenamed
    {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Ξ Ξ' : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {αs : List Lifetime} {τs : List BC.Value}
    {saved : Env} {Ω Ω' : BC.Env}
    (ν ρ : SymbolId → SymbolId) (η : Equiv.Perm SymbolId)
    (hη : ∀ a, (σ.applyTy a).substSymbols η = (σ.applyTy a).substSymbols ν)
    (hρ : Function.Injective ρ)
    (havoid : ∀ s a, ρ s ∉ ((σ.applyTy a).substSymbols ν).symbols)
    (hD : D.WellFormed)
    (hσ : ∀ v : BC.Value, v.WellFormed D f_d.tyVarCtx → (v.subst σ).WellFormed D Δ)
    (hσlft : ∀ (i : Nat) α, f_d.lifetimes[i]? = some α → αs[i]? = some (σ.applyLft α))
    (hσty : ∀ (j : Nat) a, f_d.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hfallback : ∀ a, a ∉ f_d.typeVars → σ.applyTy a = .var a)
    (hfresh : SubstFresh σ f_d Γ αs τs saved)
    (hsig : ∀ α ∈ f_d.lifetimes, α ∈ Ξ.frozen)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hl : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (heargs : ∀ τ ∈ τs, τ.Endable D Δ Γ)
    (hf : ∀ j τ, τs[j]? = some τ → f_d.forgetClause j = true →
      BC.Forgettable D Δ Γ ∅ false τ)
    (hwΩ : ∀ p ∈ Ω.bindings, p.2.WellFormedV D f_d.tyVarCtx)
    (he : BC.Reorg D f_d.tyVarCtx Ξ Ω Ξ' Ω') :
    BC.Reorg D Δ (liftContext Γ Ξ σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω.substSymbols ρ))
      (liftContext Γ Ξ' σ.applyLft)
      (instantiateEnvWithSymbols ν σ (Ω'.substSymbols ρ)) := by
  let θ : SymbolId → SymbolId := η.symm ∘ ρ
  have hθ : Function.Injective θ := η.symm.injective.comp hρ
  have havoidθ : ∀ s a, θ s ∉ (σ.applyTy a).symbols := by
    intro s a hs
    have hmem : ρ s ∈ ((σ.applyTy a).substSymbols η).symbols := by
      rw [BC.Value.symbols_substSymbols]
      exact Finset.mem_image.mpr ⟨θ s, hs, η.apply_symm_apply (ρ s)⟩
    rw [hη a] at hmem
    exact havoid s a hmem
  have hraw := callee_reorg_checking hD hσlft hσty hfallback hfresh hsig
    hw hl heargs hf hθ havoidθ hwΩ he
  have hwraw := env_wellFormed_subst hD hσ (env_wellFormed_substSymbols θ hwΩ)
  have hinst := (reorg_renameSymbols η.injective hD hwraw hraw).1
  have hconj (E : BC.Env) :
      (substEnv σ (E.substSymbols θ)).substSymbols η =
        instantiateEnvWithSymbols ν σ (E.substSymbols ρ) := by
    rw [← BC.Env.substSymbols_comp]
    exact instantiateEnvWithSymbols_conjugate ν σ η hη (E.substSymbols ρ)
  simpa only [hconj] using hinst

mutual
theorem checking_statement_fixed (ρ : SymbolId → SymbolId) (s : BC.Statement)
    (h : ∀ a ∈ statementSymbols s, ρ a = a) : statementWithSymbols ρ s = s := by
  cases s with
  | assign p rv =>
      simp only [statementWithSymbols, rvalueWithSymbols_eq_self]
  | abort | free p | «return» | «break» n | «continue» n | nop => rfl
  | call p f αs ts ops =>
      have hv : ∀ v ∈ ts, v.substSymbols ρ = v := by
        intro v hv
        calc
          v.substSymbols ρ = v.substSymbols id := v.substSymbols_congr (fun a ha => h a
            (Finset.mem_union_left _ ((mem_foldl_union BC.Value.symbols ts ∅ a).mpr
              (Or.inr ⟨v, hv, ha⟩))))
          _ = v := BC.Value.substSymbols_id v
      have hvs : ts.map (BC.Value.substSymbols ρ) = ts := by
        calc
          ts.map (BC.Value.substSymbols ρ) = ts.map id := List.map_congr_left hv
          _ = ts := List.map_id ts
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, hvs, ho, List.map_id]
  | callPtr p op αs ops =>
      have ho : operandWithSymbols ρ = id := funext (operandWithSymbols_eq_self ρ)
      simp only [statementWithSymbols, ho, List.map_id, id_eq]
  | switch p bs fallback =>
      have hb := checking_literalBranches_fixed ρ bs
        (fun a ha => h a (Finset.mem_union_left _ ha))
      have hf := checking_fallback_fixed ρ fallback
        (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [statementWithSymbols, hb, hf]
  | «match» p bs =>
      simp only [statementWithSymbols, checking_constructorBranches_fixed ρ bs h]
  | loop b => simp only [statementWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.rank s
decreasing_by
  all_goals statement_rank_decreasing

theorem checking_block_fixed (ρ : SymbolId → SymbolId) (b : BC.Block)
    (h : ∀ a ∈ blockSymbols b, ρ a = a) : blockWithSymbols ρ b = b := by
  cases b with
  | nil => rfl
  | cons s b =>
      have hs := checking_statement_fixed ρ s (fun a ha => h a (Finset.mem_union_left _ ha))
      have hb := checking_block_fixed ρ b (fun a ha => h a (Finset.mem_union_right _ ha))
      simp only [blockWithSymbols, hs, hb]
termination_by BC.Statement.blockRank b
decreasing_by
  all_goals statement_rank_decreasing

private theorem checking_literalBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap BC.Literal.Val BC.Block)
    (h : ∀ a ∈ literalBranchSymbols bs, ρ a = a) : literalBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [literalBranchSymbols] at h
      rw [literalBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.litBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_constructorBranches_fixed (ρ : SymbolId → SymbolId)
    (bs : BC.PartialMap Nat BC.Block)
    (h : ∀ a ∈ constructorBranchSymbols bs, ρ a = a) :
    constructorBranchesWithSymbols ρ bs = bs := by
  cases bs with
  | mk dom get =>
      rw [constructorBranchSymbols] at h
      rw [constructorBranchesWithSymbols]
      congr
      funext k hk
      exact checking_block_fixed ρ (get k hk)
        (fun a ha => h a (Finset.mem_sup.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, ha⟩))
termination_by BC.Statement.ctorBranchesRank bs
decreasing_by statement_rank_decreasing

private theorem checking_fallback_fixed (ρ : SymbolId → SymbolId) (b : Option BC.Block)
    (h : ∀ a ∈ fallbackSymbols b, ρ a = a) : fallbackWithSymbols ρ b = b := by
  cases b with
  | none => rfl
  | some b => simp only [fallbackWithSymbols, checking_block_fixed ρ b h]
termination_by BC.Statement.fallbackRank b
decreasing_by statement_rank_decreasing
end

end BorrowCheck.LLBCA.Call
